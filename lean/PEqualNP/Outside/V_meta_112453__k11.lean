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

namespace PEqualNP.Outside.V_meta_112453__k11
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
def goal_63 : Nat := 0xfff8f000c0000000fff8f000c0000000fff8f000c0000000fff8f000c0000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(12, 44), (13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (19, 51), (20, 52), (21, 53), (22, 30), (22, 54), (23, 31), (23, 55), (24, 56), (25, 57), (26, 30), (26, 58), (27, 31), (27, 59), (28, 30), (28, 60), (29, 31), (29, 61), (35, 51), (36, 44), (36, 52), (37, 45), (37, 53), (38, 46), (38, 54), (39, 47), (39, 55), (40, 44), (40, 56), (41, 45), (41, 57), (42, 46), (42, 58), (43, 47), (43, 59), (48, 52), (48, 56), (49, 51), (49, 53), (49, 57), (50, 51), (50, 54), (50, 58)]
def r1sG : List Nat := [12, 13, 14, 14, 15, 15, 19, 20, 21, 22, 22, 23, 23, 24, 25, 26, 26, 27, 27, 28, 28, 29, 29, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 48, 48, 49, 49, 49, 50, 50, 50]
def r2sG : List Nat := [44, 45, 30, 46, 31, 47, 51, 52, 53, 30, 54, 31, 55, 56, 57, 30, 58, 31, 59, 30, 60, 31, 61, 51, 44, 52, 45, 53, 46, 54, 47, 55, 44, 56, 45, 57, 46, 58, 47, 59, 52, 56, 51, 53, 57, 51, 54, 58]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [47490110600248, 29897757302323, 16660565996588, 16609363307550, 32100973425464, 29786423964702, 54044298259508, 42979991366708, 29786440741918, 32101040534324, 16592115872798, 54001011667768, 47494405567288, 29811857438776, 47395218660920, 47404396262444, 47344082170675, 32070975763244, 32071361640492, 25354034228254, 54044062922804, 29871751179315, 32101411336990, 53975343963699, 16703617769011, 55161107526700, 47464525345587, 43048945724460, 32053829443102, 25354017388574, 16661020685100, 47378273672755, 55074855853619, 53975578327092, 43091897097779, 43005761170488, 32002643604254, 29751896452126, 16609464300574, 55074820601908, 16609480750110]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 28
  | 5 => 669
  | 6 => 2486
  | 7 => 1140
  | 8 => 49
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf67847eaf0ba73d4eb6538b6d5cfddb0d3b90eb2d07aa292cef29b38ce2d5d95cda50c50c99d601abd33bb29b2c17ce5ad6c41c7acfced88a65817759644f65f90efbb41853aea8a83bcc4456414c45c5ebf893e561dbd2b54973b8b4dbc1252320dc55f2d21f79e18e388ca062172be
  | 5, 0 => 0x170a0ac61671937e16495c8415eadde715558334154d757c14a2360b148bfdaf1486e6f913a7b7b6139bfd3c1398d523136866511300803e12c7a71512246b1111d0c51f119c794110d76d9510c7e8c1104f0ba21036926c100d79e5100048160f8ce9d20ea774440ea49ce70e9df5f90e7033040e132b330e00de190d5e81ed0bff98820bf6c5410bae0b5b0b408b8c0b38a19509f0259d09c1d963095fc77f086b73e907d859bd07cbc40906f23005067b6c1605b94eff0524cb0404d69da904bcc705041930c10394f2be0380b80703555fc7033fc855032f1d90031730cd0300865902da66d202d6f5a702830c2e02776ca30208b0e3007c54ae0052daac
  | 5, 1 => 0x2d0184192ca2b3902c95beb22c893deb2c888ce32c818f872c6bad7a2bf2aa552bb4b6482b55b8d52aeb53242ac42d612aad74c62a8dbb5e2a31fc6c2984259d291d4eae28b831c82890ae42282de18527fd001927d74021274d7872274743d52726855e2713e1de26e92e2926a35389265f7b2a25d4eb1125a085b3254ffd512510226d232089102252272f2249b8ef215c1829215aa34421394d8b210111c11fe7a92a1fcacef91fc611111fbae74f1f7198d31f44884e1f139f521f0b50fb1f0623c61f0469a91e3777221dcb4df21cfb5dff1cd4221d1caa710f1c6103031bc6ce9c1bba37bb1b4019051ab028a81a36c6fe18b1984c175942a5173c77e5
  | 5, 2 => 0x4528ad5b44610e394447ae564416e4e3435c582b430e43e6422ca1dc41fd308641e2b31e41d6e34e4198673a418de9ad3ff599c13ef548d63ed759563e400e993dfececd3dde6c553dd729ca3dc192583d8453353d6a6bde3cfdcc773cb5d4a63cb47fc93c753dcd3c432c1c3c27ee9f3b8cae763b821b443b56d3a53b5110143b1850a93a036d1d38427c88383a252737a891593793813f377a8edf372fb34436e9301936a9106835db30d335d607e035c6986c34259e873399f1e53398e6dd3353a4ad31ddc80131d7d84f31d6caa531b9002331b5bc2b310f3ee430c6c2943042c21130380ba03002afe42f729eae2ef8c5682ec0c2ff2ebf08e22e297513
  | 5, 3 => 0x5ee568345e56b7345dbc62575d5acc5a5c93c4e35c840ffe5c36b1ee5c2431835c1272175a08481d5a059aa659f2b0ab59bb9ca259310fea589738bc57f3774557bccbeb56e176d056987cb955be84e455aa3b41555c754555250ee854f9218154e34c9453bf8522533a929253347a8f5316f7645217a5bb51e7411551e385ac5199be9651918287515079bc50c09e044ffaa5d14fc661674fa1e92a4f920fea4f7574344f6ffb2c4f29cdb14e8535de4e3a741d4d8fa97d4d3ef26e4d210b184c3512d84c327fe44bf9d5084b474daf4ab73cbe4a024668497670b14973567e48ea7d8247b03981479de19f478f9a8e470625e44663afa145faefe0457fa444
  | 5, 4 => 0x77c853b076ccc8be767ce2347659f05b760a77db75b954b775b752827553cf2f753c8239752b526674beaeaf74a4e1b77477ff10745090b974401c767412e5217329c24672f998d472ef28e572764bc67225cbc471e4ba1271ca0cdb71804790716b9161706284686fadb39e6f753b236f24aa5f6f0007fd6e58276b6e46cef06e19c7546df84b996d674df76d549dde6b51d38b6b49ab276a5ac1df69c7373b697fa73d69149763679d8cc8668dba196685013465fc986d65fb5b5765d6d855657de4fc65487912649e20bc63bcfe7063a4d82d63a402236360339462ebf46e62cb9b5762531cc86122c75c60e58a955ffc1b8f5fed3bff5fd9e9c25f32447a
  | 5, 5 => 0x8dc53b978da8cb6c8d28d6da8d278fcb8d05c2fe8c4b3e8e8b9f027f8b96e5d58af9d3748a88da658a149f2689ecb51d897ffa2f8937f5958935fe10892ac3c687fc2b3587d89f7886d63f0e8689582f863276ba86279a8f8571f1bb855c78f3842f73f9842abf1183afc83583ac1cfc83aa817683a25af78380e6fe832b96588315fee68280e4ab824907a881c241ed818b0f3381341d117ffbe5a27f8887167ee3caaf7e1ba2617db3c38c7d8ab5bc7d1c29eb7cd768cc7c35d4157c0305897bd020b97bba89477bad87de7b58e3de7b3a32957b2ec8017b1469487aed95b07a808d847a7976237a3215e479e8363f796bce827957b428792ece67784ed3f2
  | 5, 6 => 0xaa53b7aba9143743a905a175a8e7009da84ab352a7e98492a7d19724a701ed9ea6c021c2a674f9eaa643b7a5a60f40c1a47a057da41a7673a3d99987a3925c28a2f6bfa1a2af5d85a2331f7fa2159d55a1fa3688a1e9aa97a17a1a09a15245d9a0a37847a01e5fe09fab93599e7145bc9e3a9e1d9e0413409da184839cc062379c09e4919bd41ab89a0a53c69953bb5b98e562ff98bfb2a3988437a5987eaefd982ee55996ed152b96259f82954f349794e4b36b94d46b3a947346c793fb258a9394c0cf939088fa932efc8792dad6f5927e11f8925afe1c9203a6e190ec20f3908f6ba7900f6cdb8fa3744b8ea2524a8e7ffee48e7d33538e3f85b18e03bdc3
  | 5, 7 => 0xc013becebfce1562bfc252c4bf8e2b51bf542590bf02c991be9de222be8d7509be4bd42dbd649c74bc506f0ebc38bf96bbfe2530bbeb1777bb718156bb02e401bac2e2eabaace1f9ba63c861b98afda2b948a704b8b13ff0b812e3b7b800434bb7bd4aaeb78fdd08b721c3dfb6986852b5d4e474b56da7ccb4e83a35b439fcb7b3a6881eb39dcc72b34fd4f2b31f0247b31d5154b2fdf919b2cc4cb8b257cc1ab2550fa1b1b0b315b1724779b17194ffb1350fe3b11e5234b11d0ac5b0b68054b05e1780afa7c44faf663292af500badaf4c5beeadc3ff7cadbeb279ad27ea52acffd483acc089faac7c239fabdfd4c5abc483caab732be0ab5e8411aad3709d
  | 5, 8 => 0xd7dbc63cd769ce4bd75bc975d6fce44fd6ef9de8d6b13c92d6368ad2d62faa67d5c28e2bd54ead33d45f7492d4362b4dd3967038d2ef9e5cd28c9502d25b8b9ad20766e8d170deead0da6f49d0395319cfbf702bcfaf8a81cf781fbbcf0a3974ce96fd6fce886296ce0f8486ce0dc844cc9b4939cbc8e274cb31db76cada43f5cabbfe37ca6a350dca5a4f63ca53a30dca46f746ca45f9f5ca446d56c9cb2d52c8fe6ac3c8fa235ec8ba4968c8413774c77cdcc6c6f91501c6a01f0dc6681cd9c62aa338c531e4d1c50eb80fc4ec3df3c4379ff6c41aee8cc4017f5bc3692a89c3158424c297858ec222749dc1fcfe9bc1fc2c79c1b63fb1c14d293ec0d8f16d
  | 5, 9 => 0xf2e7a792f2c86cf5f2749860f263cc81f23f14b1f21f2f77f1aa10fff1845793f0db5012efa20614ef2a7141ef102f1ceeff971deed7433feeaf24f5edc3e402ed7d433cecbf8b98ecaa66b7eca1ccbaec6eb446ec52ad14eb8abd9dea80d5c6ea5cd62cea35b7e4e93fc7fee8e1ae46e8a37288e88ffc9ae85cf4d3e7fa00c7e775ea3be727e803e7186c38e6b78388e5bb8fa4e4478808e3f03aa7e3933501e3853d8fe35017d9e2cb61ace264903ee1528627e0e7cd68e0c80878dfb835c9df7359c4df5d2034df1b6b03de871f75dd7eb01fdd6172b9dd61363add5ca2e8db6a616bdb4010d8daf61de1dae25cd2d9a248efd8b909fcd8a39134d80fe3e4
  | 5, 10 => 0xfff02a8bfeb922d9feaef001fe9ceb73fe9c6d6bfd6ea8f9fcbe428afc740ff7fc29537ffb8dfc69fa9aef6df914554ff88d6bccf7ee2170f78597d3f78387c6f764e76cf709db77f64b208ff5aa5404f5843991f56d78e5f5414ec9f52fc760f407a750f31c566ef30ff2c3f2f2f485f2f2dc26
  | 6, 0 => 0x6a0f18c06945a980684ede70683a34e067c6af705f6320805a0c98105963a69058487900580c1a10578b83005460e0d052083e7050c0dc4050bcd9904c8704804bcc70504b2f78004acf974048465f5047b5291045c690e0431f85c0425e6190411e6180404033803f7a40b03cc4e7a036480d70328857a02fce9d102de112f02cf3d8b02830c2e0282d72b0268e32c026202660254242a024e54cf024772a9023a8346021bc785020c9175020885bc0207778201d7fe9c01d6a31f01d1a7a201cfc98501cb6eda01b052b501915bcb015e878b015474d60148469b00f5e29e00f0f7d200e6083400d2cec200cd2517008169d6005fda4900454ffe00094a57
  | 6, 1 => 0xde3c6b80ddef9b40dd920b80dd434d80dd09ea60dbe9d660dbc8ad60dbc86a40db7a00a0dafa35b0d9470d50d8c2bd40d8980780d28bfdc0ceed2df0cd3b9220cb26ec30ca0bc180c8aade10c8129690c7471170c6a680a0c4cfba40c2ff2a20c2fce510be45d6c0be385490bcb394a0bc915af0bbfb28e0babf0350bab00b30ba466aa0b9658c30b7c4e350aa967960a9ed4870a70a2520a52c0180a0feb1309db0e560982a50a096438660935e1c2090fb46408df58de08cea775088fc13e088388f50871fc6c084b23b00813f2c107f238ae07e8fdfb07958bad07441a2a072d39ba072c6d1f070a282406fc084b06b8d5dc06b688fe06aa428206a973f7
  | 6, 2 => 0x1495a71414800fa2147ca21714732e6c1444ffe61440bb0014390a691412610513f3a23013ef796e13bea2711388ab8e1357029e1333d47013100d8c130097a71300680312d941cb12ba0a5b12a296b9128804cf125b452f125b39d112572066125299281248da5b123d7664123aa32011e323be11d6648711bb5fe5119f051411912a05118661c7116e904711647fb0113b3a1310db8f9d10b4450410b0d6d410a58d34108d6dfb10583fa8102c0afa100d79e5100048160fc14e350fabb6c30fa4b9670f86ef6d0f85ffeb0f7157fb0f4cb4460f3882430f2d224d0f25242b0f1d4f220ed4a1ab0ec96f1a0e7799c10e62efad0e38b01a0dff27980dfd394e
  | 6, 3 => 0x1ad5622d1acbbb391ac90d1a1ab036231a82105d1a7543dd1a6b01df1a5449fd1a502ac51a2642291a1cb9dd1a00182819f2dac819e5543e19dd43561995abc919801457197916fb195fc4ba195d11de195ba19d1939724f190f85b218f7901a18dea1dc18c5e19418a57000186c07e2181fff1e17e84e8417b01df217a4fc3a1791da42177036be1766b2a617616bc01759970b17442904173201d6172fbdb5172c9edc1727de7d16f2b71316efbd3c16b599cd169a44a516764e001658483c1642b0ca1641baa5163e42871617db901602441e15ffde3c15ad42331574543815558334153f610f1536d47715231f5a1501900414d9ca7014ba439b14b67c2e
  | 6, 4 => 0x202873352012dee1200c28941ffca32d1fec9ea41fe8adaf1fc37ff61fbae74f1face0891fa9db7a1f87832b1f7bed6e1f7949a41f6674a61f6655fc1f1208151f06bf6b1f0469a91ef4fbe41ee2fa5f1eb9a3c41eaa6db41ea40c521e94d6421e19118e1da53df11d9b67cf1d9998ed1d93bedd1d91fb121d8ed4111d7e276b1d795b491d793c9f1d70ab011d6b01561d6ac6a41d5b138f1d5569e41d5416331d53c7651d2a2b4e1d1bb8261d1a58771d0bcbe01ce715601cc7c1721cc442fa1cabdc391c7d199b1c6863f71c3e218e1c1389a81c01cdd81bd772991bba37bb1b722db31b4b35f61b3496431af864b31ae4c6e51ae32a391adea48c1ade1e52
  | 6, 5 => 0x27717422271c0af9271b938827032040270041c426b7adad26a25b94266c06c02651e843264d853d262c23dc262c0010262ab56025d5c2eb25bfb28025a9f5f8259b48f425939c4725826ef3256163b2254a09ad2532ea6b252797422510226d250324b124ac957624a018cd247d35e923c3623923b7c92e2399e48a239759de2391042423844d182375c7d92375690e23657fba235393d422ff1e5d22ed074d22cbf1f52253b8b02219ec76220ed72c22094a8b220256a921971085217ca1b7217c906121664c87215bed4a2150b51521394d8b2117784220fcad2520f75b5a20f4f61620e6cb1820cce047209e212c2092e6042083005a2080b2b82079e931
  | 6, 6 => 0x2ec5bb312ebf08e22e8a1c342e6cbbee2e6976b92e63948d2e5ce8c32e30d4252e15aeb62dd3b0c72daa50022d6cede02d5221432d40990a2d2b4a3a2d15d1722d15b2c82cd8b91f2cd656902cd4fb9f2c8e72332c6fcbe02c4ad57d2befc6e02be61b3c2bdc6d1a2bce28e12ba593ef2b97994e2b7aafee2b42859f2b1576002affde8e2afed15f2aeeebb52add4adb2ab420572a75b3bc2a5da1ce2a3e78f42a25a1182a24ac592a10d2a929e98c4a29d6dfe129b13d062986c81e29504b02294ee5ba294708c5293ab3902908444928fcdfcd28f2acd728dd2c2b28d0247728cdaa9028752437286fd6452860e3f2282edca627f4bb4c27b20afd27afed9f
  | 6, 7 => 0x3575707e356c8890355a3f8f353d4759350e620b34ff4d9c34ecdbd434ce342b34cd8b4b346b24743468c8f334659ec23460a2d134477e94344749bd343038db341c488833bb87563387ccc5337434283360491b3334e2be332e550833201ef332f5c88c32dc1ec632c6875432905c9632631be53245b80f323f48cf321213ce31d2140731cb3db931c97665319c0e4f316f0b9b3146f4573116856b310fd6f030fbee6230cfeb0c30cbe07c309c702a3098a7a1308dc9bb308c36d730843acc305a5ddd3058c0653052c7e93048ec602fc59a5b2fbb95322fb5b4b12f9ed5c62f8549e32f7745ae2f5a073d2f53ef9a2f3a0f482f3723002f2376372edb52a3
  | 6, 8 => 0x3c4bc4c33c4abcc83c432c1c3c4054493c370faf3c1f58bf3c0eb80e3c075b133c04323b3bfa7f9b3bc31e663b7b2a7d3b1828e53ae911df3ac1c3ae3aa9cdd53aa243643a9a58ff3a8420063a7849183a1718de3a0d2d5f3a04a0b039f1db9939efcfc439d94ba639d715a539d5d0ac39b2701b399f79f5397c2e2339506fb638f790d138b582173882791f387ed2f33850ba8d384ab5163832889c381b16713817875338167ae63812bc173804c23c37e0ef8137414d9037334e0e372ec033372947ae3708de1e3700066336f346ac36eb192b36db236936b918a3369cb653369a03a83660e84d3635d497363250b43626a5f935bdf35535bd609135a90238
  | 6, 9 => 0x42ed2b9342d7453842c2df3042692cb741d18d9441d0b38c41c98fc741ac7d96419aab8e4198673a4195fe3641676f02414f5b9b413175d0411f39114114b4ca40ff4cb940e4399240d5c5d340bc2a0240af2504409922bb405800653fb6e1623fa6ae2d3f9183323f8917d63f7734563f6dc2573f5920d93f4d2ac13f4716b73f325a5c3eb96c723e92487b3e84cd0d3e652c663e606ae23e3740d13e34a48a3e3495853e275b273e1787fc3e13f52c3ddade863d6abc863d6a6bde3d59fd5a3d5525143d52f1643d45870e3d362a9f3d1019ec3d0964093d03a79b3cd194b33cb0bb203ca52f1e3c9b23ae3c998df33c88317d3c87552c3c6abdee3c585c8b
  | 6, 10 => 0x4a1351524a1021ad49b38f0749aa6efd4979c319491fc24d491b744b490e86ad490a157348f4880a48dc2ce348cc563d4866a60f48052aaa47c02e2247bcc7f547a13865476781d1475281cd4737352d4732a8f0472d29ea4712f20746edc15146e95f6c46e501f346d93eaa46c37d5746c276fb46ade5e5469a77254684d0d546687ce34663afa14661748a4633b86d4618114d45ecefed45d88fcf45d1d18145aa191f4572d42b455c568f455665ca45492157453ecfa4452dd6fb44f15a0144bc1bd744a77b0d44a5e0ed4492024544809a33447fdc73445a1ada4447ae5643f18ef843c6392d43bb798643b9e73843a44fc6439109f4436c826a430e43e6
  | 6, 11 => 0x4fe716894fbdfb324fb45ece4fa863c04f9097724f6cd6a04f5a5bb44f4bea294f4337e44f2ad7144efc39e04e9551954e93893b4e6752a44e51bb324e4335134e376b654e24dc4f4def34be4d9404604d931f394d7f81104d69bcbb4d6835ec4d54c2514d5425494d4ed8184d4e38404d3ef26e4d0e54054d0522bd4cf69ca44cf673834ce105324cc978274cc142e74c973cc44c90df3d4c8c33ec4c5b9c684c4a26764c41a5474c18075c4be88e4d4bd88e9d4bd252364bc1fa4c4bb48a4d4b6f44bd4b3cfb964b367c5a4b213aa84b1234654affe19c4afac5024aee035f4ae52d904ae1a1674ade30344aba525d4a718d064a5c6c2d4a5bf5944a423f4b
  | 6, 12 => 0x55b4877655a7928455956d10557ba261555a0b965545d1d3550abdec54e34c9454dbb4e454d6aa0e54d31b0054b5fefb549e8582549a0f15548d40e65485cacc546fa0ed5448f617542fa9575415a57f53d9e84553bb596f53b3228f5378ffa853639fec5346aa805325a30953129b2952f41fe152e5fe1d52c4823852aeeac6529b351c52916cdf5285bee1525db64c5247eb045230681b5205b3f851fdb54b51d9883e51b6349851918287518c9852517f29dc515e6cf951554ac751042cd050ff354a50ef708950e9533d50cf540350cb2b7950c3a06450ae1bbf50a658f45076c93b50723bfc504e3f0150434ebe502fe964501ff7e950198a9250163172
  | 6, 13 => 0x5b4466685b2f8bbf5ad51d105ac537665abdb0d15ab5643b5ab1d16b5aaf9ff45a9feb735a9fccc95a82c9205a73293c5a67f1405a4a35135a4a293e5a4708c05a3ab9d05a38db5f5a204a2959d783b559d5a08d597009a05951222e593d2fc459310fea592e034459261f815925316b5918e54758df139658c3bd3f58b8db0a589f88a7589808915890fe335888a78f587984ba585cb54c584e7c4657d2d9175799dad357936a2d578abe425789e5ae577cfc8c5756148757501667574c2fc15722f9d856e6c65f56cf1f1956a15ecf56934c7f567eff6f5672e7af56664db5566162e956547068563d902e561cc2b4561c13c35605320655fa001055d8b483
  | 6, 14 => 0x63767e4c6371a4396343286f62fb132762d7517862d0424562c19303628acc2c627534ba626a2d9461dad32161878c31615ffae8614757af6145574c61313ef8612fbfda61104d2d610b916260d32b006093b9946082eddc607ba0fd606e855d604e749d604a91e86023d3335ffbac6b5ff654bb5ff46bb55ff120485fe5ca5e5fdfc4e75fdd95825fc9a70c5fb4ab965f7c0a1b5f7521775f58fdf55f5887305f4090245f32447a5f23304a5efa38285ee713255ec9a9675e4e28745df0df425dda99f75dc0b3195d9e1a625d70589f5d6be4985d6b6dd35d4538305c8091a95c7be4695c6f92b05c6c3a955c67da545c52ff2c5c0acb265c04c5af5b96b3fb
  | 6, 15 => 0x6ad09ef86a937e0a6a8d10fd6a7784b66a77798b6a60d4496a5b304c6a4084ac69ed79d169b78ab96981d8ec696691be695fe4d2695f1f26692ce4c4692a102b691478b9690ea34068d3848068b085336899b2cf68719e19685fd68b6858d30f684a3f196846f5ca6814ae6b681424566806c50167ade17b67ab0e37679aee0e676a468367569af6674de8f1671e27a76710b3c066b12d91668dba19667ef5c86659dae1664c1a9c66484b3c6632b3ca662d86e86628f90d65ce415265acf12965ab14d86581a1616564cbee6560cf946552e9ed6550e78965116b2264cf1649648dba39645746f1644cb14364498495643bdc2a6403955063e127f563cc1f80
  | 6, 16 => 0x703d8d157028ecde6fe7ae656fde726c6fbd4e816fa29ee66f8047b06f8014116f7596346f67b9d36f51d7c66f4b82346f42b4ef6f34e2816f1a40de6eba0fb56eb14b5a6eab58dc6ea7c7856e75901b6e67fb316e5ee75d6e3f9ba66e3bd3816e0726606de9794b6de88ffb6ddd8f946dc4ff846db550806db1567c6d8d4cc86d58b99b6d4340d36d34ec576d14a57a6d07e3fc6d047c6a6cff0e086cd739f56cccf6586cbeb6886cb350c06c9a44756c4deda66c2d9e096c204b5c6c18dd1c6c138ede6c08eb346be2a0816bb9c79b6baead9e6b9577d26b76d88e6b748c796b6be00d6b618d8e6b50fa1b6b3c3e996b324e146b00f3086ae6f6f26ae11152
  | 6, 17 => 0x767f7a3976522667763d4b5e763d172c763409bb7601fb9d75f2bfc275f1962675e3984675db4fb375a19d7d75940a09758349f8757b05b3756cde6375609659755bad6475465be6752df171752b5266752839b475105a4374fd45bd74ec588574dc2a3674cc0a5b74c3104074bcf4f1747d759a7477a4a874650d0a73ba601973abece1737d9e1e736e908173464fa372ff3f2872e4e7ad72b5b26072a45890728fab81722597be7206a3bd71fdff9971f2036e71df85a371a325ef7162af91715b5fcd715731eb715462717152866a70e8ab1970caec6670c6309b70bec37d70a518357094e46870924b2e70778bd6704c00ba704b9525703eceeb703d8e66
  | 6, 18 => 0x7c882c217c7b64437c7748d37c696c817c442eb87c3273c77c0f114a7c088cdf7bf8be907bccf8cc7b77141a7b62bf067b4643357b370d257b12a20e7af0adf17aec04b37ad66d417a873ff27a8400097a808d847a7ef0867a33a75f7a3223ef7a2ddffc7a205e4e7a1b738279fd4a7279f7a0c779dcfad579cbbf4879baccb27991bc05797bc0af79715e36793c7825792834457925960078ef740f78eaae9c78c8c11178ba4529789a8bc178926094788e6d49788d0a7c785926347810c3237801950377c33c61779c4eed779a4ce6776f804177473e8c773da9087730f7cf771adf5077062fd076ed538b76e3448f76d552d276bfe6e576a6f2ed7697a14d
  | 6, 19 => 0x82f7012a82e5648582d5c4b682cb632782c6d54c82c5e5ca82b5cbb582b13dda82aa407e8256b78f824b88f581f8d22381f7e2f181e036f781cdeb3081a6c24881759f608125456e8115ff0681029ce380dfe25880d625bd80d5da4680afb8a5809fa5f5808bda1d8088678d807962b6804f83a1804b21bb802683fb8011cfdf800976317ff96e247fe38c177fb6138e7f960c2f7f8ce1837f5baad87f4815917f42f07e7eb3c24b7eada4507e5fea447e598b9a7e4c1a387e3159a27e30c5427e2239197e0f80477dfc55fd7df672ba7df2ebf87de4a6ad7dd29fff7dd0ce477dd081e77dc42c327d7b298e7d7629697d36d36a7d24f7ed7cd2d2eb7c8c7610
  | 6, 20 => 0x88f5397488a54dd58884cad28847cad287fd623e87e214c487cc16fc87bb583487a21571878245b7876e7b3787609559875f9e6c875f26c0875c9fc48756ee26870e083b86f4177c86ee53f286e0010a86d24f40864adbad863c4b93862db6e0861b183485e4d3c685d23bc385c92b7c85b2a79685add12885a6dfa285972e5d8594e3ba8587a68e857c14ea8571f1bb857160bf855bc94d854ea94285378f0e8521f79c85164c9d84f91ec584d4a58184bd39b484bd147584b6e1fc84a4658f8478f1b38459391a8441b93e840ede8d83cd53da83c2ec5183bd106a83aec6b883ae8fff8399e02a8398f88d83441bde833fd516833ea1778326b340831ffd5a
  | 6, 21 => 0x8f42f14c8f3ff0668f3df72d8f02fea58efd8fb78ee7445a8ed6d17a8ebfe1518eaf431b8eaa0ce78e92e91f8e8b1bd58e747c228e35e5068e2fcaea8e24b6c48dfdd90d8df2e4368dd4abe98dd142508dc931968db529bc8d9d670a8d7fb78a8d7d9de38d6c58bf8d69dee88d68c8a58d5c9fbc8d5331338d50bbf48d32c0a78d1d29358d162bd98d15e5488cd3e4698ca8ddc08c7c4eab8c6e553a8c66b7398c278a5e8c22ca0a8bce3e3c8bbae0788b7d14a98b67f2148b4211188b2a03508b0d9f6e8b05d7708af03ffe8ae92c2b8acaaaa68a71e7b58a480fa58a3e9f4289ecb51d89e0fe6889dbd34189b7e9ab896fe2f28950959a8921a23c88f8e668
  | 6, 22 => 0x96a3b84f962ced2c961a90139601fc7395f5585f95f2c4f695e8083995da546495c4bcf29569885d95687061952d84f894d22807949861fc94649efa945f04c8945ed843944c28d9944b4dba9432c4619426b0f793a3241d9397c63e93957d8f938889679387f3139352764a9343bd6f930eec5892f8097f92e3794a92c07c2892817485928085039279eafa926bfbbd926bdd13924d9c7592478988923b4d4391f989a391e3f23191dcf4d591c45f66919d30bc919859b6916aa19a9169e69a9156398191544f2890fc084890df4fc79093fc129075958f90571a8c90539ba6903c9a429022fe639008da148ffae1398fd048e28f68be378f538e9f8f4780bc
  | 6, 23 => 0x9dc023059d7976ce9d6fc8f59d173ef59d098c519d03f6a79d01c62d9d01a7839d0005a59ced5fe09ce920829cd7e7189cd7c86e9cc062379cbc28c69ca689659c974a639c81b2f19c8168569c79a0d59c6bd0e49c64f7779c3e1d799bbafde49bb8ef629b8b010e9b5d5b049b41a0529b3daacc9b3834b99b1a84369ac7bd519a9475c89a944ef99a91fdfd9a7eb7879a6137be9a472ff39a2c86ee9a2763259a17e62499f75bf799f1054a9970388c993d5a91992b6b7b98e562ff98a6691e9890d1ac98465a7d983d2dab97eb23e597c7473897a3bd98979dde0e97707cc7976ccea89758a7fa972b49bc970ee74596da11df96bfc6b296b94fc196ae3d1d
  | 6, 24 => 0xa41f11b2a3f4ca65a3e15030a3df32f3a3a02f6ca3711472a35f9fd5a3501cc8a34e9104a34ccabba2f7c798a2effbcfa2dded46a2c27d31a2959dd3a2875fbea2845312a2822732a25f8e54a258083ca237b7a3a236900aa2159d55a210f606a2035ab6a1fc9f03a1ec8581a1d6ee0fa1b428dca19eb014a19e916aa1550e8fa14762f5a137312ea1326563a10df591a107b81fa0c89a53a07a0ca7a074ef02a06b3019a055b751a05598a7a04e9b4ba04686a99ffcced99fb6a0c19fb483449fb2a57e9f9f510f9f90bdbe9f8abb5c9f5933989f1ada149f1280a39eaceaa39e96ae629e7e13369e7a808a9e687bc49e45bb0e9e3a9e1d9e2f1b5b9dd25b2f
  | 6, 25 => 0xab954ab2ab905fe6ab857787ab759d1dab6263abab326613aaf4a897aaf3f215aae738dcaad92bafaacf6b57aabbbd70aab80fb7aa90e061aa08b27ea9f65c2ca9f38682a9f059eba9d900c1a93f0c6fa8b9a03ea8b72938a83fa4ada7d8973ba7b44508a7af5e17a7a8aed2a7876473a780d10ba76714d6a76625afa74832bda7352ac6a72b1c00a71550b8a70a29ada6fe2c77a6f23cd6a6dc7b81a6d91a4fa6d4cbb2a6cf7934a6c6e40fa6a23676a6a02efaa6927e36a688a08aa66945c9a655c5eaa640d54ca6402e78a5f45598a5f068aaa5eb7ddea5e78c65a5e73452a58a7978a5894032a5860be7a53c8a08a52d92a2a51a4290a45b54b6a42185e1
  | 6, 26 => 0xb1c4b2ecb1acf4cfb197cf92b19242abb18b9d34b179608bb0fce107b094842fb0819fafb075012cb06b085db05185b0b04949e8b043c4f8b04049f7b03a8612b025cf52b02599dbb010568ab01037e0b0101bebaff18c23afbdf924af663292af5121a9af455a95af09b952af08c9d0aecef14daebf4213ae761a3eae5f5ab6ae40e6dbae335bf7ae1a46bfadfd30f1adf117d8ade0c491add15b64adbeb279ada1eb12ad8d5eedad84b975ad7d7943ad63e25cad5e3b4dad0a27c7acf762b0acf558c4acf202e9accb79afacb904a5ac9ed1a0ac9c265eac905595ac79d0f8ac532d11ac4a9aa3ac37cd3bac11f89babf5954babdd7348abcfc589aba04590
  | 6, 27 => 0xb99f83c2b975a4adb9740067b96f96bfb933f46fb8f9d63bb8c2e8eab8ad7f39b86f268ab8391510b837cc71b81345dbb7ec09bbb7cc6bbeb7b86075b7a2c903b78887c6b7761322b7634e0bb755253db74203acb709cdf7b7055a36b6ca632db6ac6849b68a4ec4b65ace33b645556bb6043ba0b5d55331b5c86647b5a724e5b587f407b53933beb521d369b5058be7b4e96069b4de47eeb4aa6688b4a9ac4fb4a888c2b4903fcdb47a33c7b46aa33fb3fd9929b37d0259b3629e77b34f48c2b3487eb5b32c20e1b31d9618b30c88fab3082e40b3057632b2f9fbd7b2e55436b2c9f5a5b2ac420db24e74b2b24c9dceb23e9c82b22d6354b2107fccb1d0095c
  | 6, 28 => 0xbfd3961bbfcef5f8bfbd9318bf8d17f3bf8cf89ebf818b26bf3f03b7bf2582a5bf176b9dbed20191bebda37ebe521a44be4b7f02be43ef97be3c6da9be251f1ebe0a1de6bde87088bde7287ebdd1f6bdbdab24b3bda445c1bd50df20bd336f56bd1e8435bd17e8e6bcf785dabcf374e6bcec778abcdb4307bcb88929bcb6816ebca2df68bc811ed7bc73d320bc526b07bc4af4cebc3cdc1ebc2a1707bc254964bc03baedbbaeac0dbb9df1ffbb77577ebb764819bb2cd60fbb1e73e5bb1d02e4bb185cc9bb0ab1c1baee5013bae3974dbae11e44bacdffdbbaccf79abab76028ba7213bfba3e9b87ba0da534b9f80dc2b9e99bd0b9e573e4b9cd3d68b9cb3344
  | 6, 29 => 0xc785151bc719b06ec6e5a80bc6c5dee2c6afe9e5c69b0de9c69134bfc6670782c6656fcec6522c07c63b577dc606effbc5e4f8b0c5de68a4c5b6af9cc5a0bc33c59c8622c57a8edcc5769d1cc56ca22bc558135dc54edd83c535ef32c4fb1a9ec4f8b4ddc4ec75fcc4c7e97ac4bce472c4573584c444b9b7c4300942c429391cc3eeda54c3d86648c3b221dbc3a8b046c386462ec34afc7cc33d36f0c3005fd1c2f26ad5c2d4eaadc28568a4c26fd132c23c1fbfc21fe8aec1d53774c1b0f6e7c17f5225c1775144c155cd02c10baab8c10a2653c0ed9045c0d8f16dc0ca83e9c094a830c06994fdc0365962c03451a2c013db1cc003e921c002d83fbfe29452
  | 6, 30 => 0xced4ccbfceace33cce989f5cce88e505ce5ac5afce0cb97dcdfd96b0cde81a04cdd72715cd9eb74acd7c4423cd283049cd1aeffccd19dcd5ccefe047ccae141fcc989b57cc5fb16fcc5a1f5acc42b6dbcbe336d4cbd0e412cbcd9f62cbb96a99cb72cf32cb6d6a53cb674dedcb5c7530cb5ae3cbcb57fdbbcb54035dcb50eaf2caf4afa6cae25581cac03323caaf166ccaae8294ca9bbd7dca8ab1a8ca7fc677ca3d6618ca0f04f8c9e53fd7c9a144ebc99bbc36c991aed4c96dca6ec965b441c93e8e89c92249cbc9189a62c8fd91fbc8f46d55c8e55ee7c8d6c0e0c8c77534c875a366c861adecc85313d9c83b68bac813795cc7fde1eac7f3b449c7af3e81
  | 6, 31 => 0xd5259e2bd5218509d503021ed4fd6b31d4f76b57d4d3708ad48eede0d468a389d459d9bfd44a694dd42d2643d3eb92d8d3e3d855d3dfdfebd3dd6a0ad3ca4879d3bb1c89d3a02b02d38e3526d38df0dcd38a77c7d36cc114d325b03dd3218eabd31faac6d312589bd3011eefd2f8aa72d2f3f268d2e31300d2ce36d3d2a19f05d28c9502d25e850cd25e0e47d24421bfd2422f7ad2098f46d1fba9c4d1f6bef8d1d895e8d1d2ec3dd19883dbd18fd6add18e0e53d18dd6c1d1678902d15bca1bd131f07dd12e1c0cd123383dd0747275d06f74abd069b8bfd04f4769d036affcd0280ac1d00ca78ecff0f89bcfadc700cfa1da8dcf468f73cf3c2a5fcedb11a2
  | 6, 32 => 0xdac1be5adabf1459daaec096da86b7b4da85435ada7cb18ada7b5f73da6b1fe8da5e0d86da537008da499a3bd9fc28ebd9c9a431d9b42b69d99fdf10d99b76ead90a4097d8f1df62d8e8d10dd8d3c869d8d3399bd8b909fcd8af0c8ed884ce16d87318dbd85cf002d854fe22d801cf71d7ecf578d7badf23d7b0afd5d7a547b1d7a3211ed794942dd7896a74d7884408d7871233d778a424d7766248d775e161d75cce08d737eff4d70c055fd6f7dcf9d6e311dfd6c76f17d6aea236d6ae20bad6859cf8d62b9a69d61a96fad6169237d5ff7197d5e9cdcdd5ce376ed5c17eb9d5bfeeb8d5becfc7d5ad3c63d59a6537d581b7a4d569d93bd54b856ed542e5c5
  | 6, 33 => 0xe2da49ffe291bda5e28aa149e24d6482e21c3aa4e1fe0030e1cac5ece1c8b963e1c42e7fe1bf96cce19ee6d7e1933521e1913963e190c29ee150b729e148ad8ce1396bbce11ef245e1091038e0f07366e0c609b9e07e4a0ce0580566e04e7595e047c9dbe0468c85e03b2f70e00a5c20dfd113afdfaf0a59dfa97178df7d60e7df65826edf580298df5374bddf332520df0a453fde0796f2ddfb9ed0ddf8d860ddbe194dddb835e9dd780f48dd702f30dd5061ecdd2e1100dcec86b1dcd025a5dcca7067dcc9f9a2dcaed7b7dc8c2deedc4da938dc078996dc02d297dbe3fdbfdbd0fff0db8b834bdb756b32db7409d2db70220adb6c606cdb07e93fdae18d5d
  | 6, 34 => 0xe83f6d4fe83d2b9ce83b3bdfe8067cc0e7f1df9ce788c630e77d2bbfe74c5ed3e74409ade73ffacae731a210e724024ae720010ae6c6a498e6bd83fde6b78388e68f825fe683354be6742d63e5d8ff68e5c42ea4e5c296c6e5b07890e5b06b86e59f57d4e59f2db7e59b290ae598f35be597b23ee572c578e55cd9d3e546899ce52e107de51949cbe50bb6ebe50916fee4f96956e4e2f30fe4d0671ae4bf5b63e4b7ebd3e4aedbe5e49990a6e471e99fe46836a8e44ecd9ae4162ea8e3cd2715e3a85ddfe39bb774e35187d1e3489015e3451700e3433d8ae33fb3c4e33301d0e32f9e38e32e73f5e321e133e3120e08e304e3c1e2ef4c4fe2e04f76e2ddd790
  | 6, 35 => 0xee00b23fedf6860bedef1a14edd0674eedcfccbcedc88810edbd732cedba53f4edba354aedb37799ed9a5f50ed8f72eded6e989ded28660eed1ce0b4ecfa83f3ecf0a546eced23a8ece3ed54ecd78c36ec793d68ec469e9cec2b8227ec084871ebe02e10ebdac57bebc46f2ceb955f74eb7d0f68eb735b7feb70c905eb6d7619eb60b92eeb44a89aeaaa95bcea94fe4aea87845bea7c7150ea5e3483ea2b3bf2ea18acbfea04092de9ffccc4e9ff0eade9f56816e9f4eed3e9e711a8e9e5e0c2e9cf6fdfe9bf6018e99f107be986245fe958e648e957ad7ee939e943e908ee1ce8f85e2ae8ee5800e8d026c5e8ce7151e8b6f010e8b1101ce8726d9be8657f3a
  | 6, 36 => 0xf305966ef2ef1263f2ecd598f2e9132ef2e0340cf296c63cf287aa0cf2843c28f27da12cf26d34e9f266f3d5f261284cf25dcaf7f251f23cf24c5cdef21f2f77f219efbff1d2a76df1d18543f1ba14d8f19d343af14485cff13b4365f1385405f1365899f1365513f1300099f118a607f11285def0f24b23f0cc9062f0c0b67ef0bf849cf08aef4df07cd72df06c1d22f054d6b3f002dfd9f0026914eff505e1efeea7d8efd04255efbb2d48efa6f7aeef9cf205ef924ed6ef493bb6ef370ff6ef102f1cef102adcef0e13f6eed98017eed42203eec1b166ee8e859cee862914ee7f03c5ee67069fee65d977ee2db2ecee2561e3ee1892baee181b7aee086729
  | 6, 37 => 0xf9d33f3ef9ba6bfdf9a3de66f994bd5ef979ff51f951bb47f94828d2f923e9d4f90e07c7f8ce71c0f8c33da4f8abbd26f88d4e8ff88a61d5f821d21ff81fc89cf813c818f811e611f7fc4e9ff7fb6bf1f7f7cad5f7de6ad3f7ab0a5ff7a7a401f7517551f72493f3f720ee6af70d7b72f6cc3b44f6cbef38f69be126f6846db8f6782336f66d5357f6678070f641f30df630161df61a9dc8f60e5294f5d89c47f5bf0662f5aafe1cf5a03fa2f582fd0ff57115daf50dd10ff50128d5f500f331f4da5d5ff4bea045f496cb4af4919c33f48d1ed8f486daccf4289207f4170662f3eaeba1f3c398d9f3b62625f39f8672f39aeafff3521ca4f347af54f32371f6
  | 6, 38 => 0xffe989c2ffcd5bcdffc422c2ff7150baff689443ff63f199ff62afe9ff628eccff50ff55fee8feb7fedd8bbafed977edfec096f5febcfa88fe9d9ed8fe7924f2fe620abefe4c734cfe46eaa6fe40c84dfe3620d5fe1b79eefe0fd99afe08e54afdff2131fde689cbfdd331f3fdd0f259fdcf0599fd7edd9efd54fe89fd37faa6fd1cb711fcfee90cfcf7cf8afcd77fedfcb0857bfcafc8d1fc93b9f8fc7258b5fc606629fc29537ffc194883fc0b271dfb57f77cfb3d5542fb2b683efad88e56fac1ce00fab7042cfab1533cfa407ab6f9f555b6f9ecece6
  | 7, 0 => 0xdf434990d8bff020cfc97570cb26ec30cb0c0710c6db15d0c6a680a0c5108db0c1f0e000bbdcae60b8506bb0b1211600ab417a50a4423ee0a376628092efea209252d2c090f95ba089f33cb0889bb03086460ee07fa652907ca88f70758a4b0072cc77206fc084b06edc883068b880005fd5b9805963a690580a2f705314f570521868c04d5ab2904c8704804b5c5ac04971f27048961b6041fd705041f65f1040f9ee5032f527402de112f0298d1d7027df79d025ceb71024753ff0232bda8021bc785020c917501f2afb10143c50101423917010f494e00fce9f100f5e29e00f0f7d200d2cec200cd251700bf5a2e00ab104000a9b6ee0028900600276699
  | 7, 1 => 0x1d8ed4111d793c9f1cbeb3591ca116c71c4d369a1babc2941b75ba961b27ec1c1abf489a1ab8ea191a8c5d501a6b01df1a44c5b71a3cac251a0e430b19421b8b18fbccf4188fb27018723762182129ae17a1d4e0173d374316be2ba416a993be16a299131660a9ab163e4287162b8936157dfcbb14ba5037148099ea145efc6a145da40e13d3d5aa13d2224a13b45aae137a88fd1318f67212718a341252c7fe12518a1a123d766411f189ee11cf33d111bc967a1162bb26110e5d161109cf3b10ba07d310a735d6108d6dfb107e9cd91073d4a310645627104edd5f0f1d4f220ee46b7e0ec8db060ec4739d0eaedc2b0e9dd9ce0e7799c10e6bec110e239eb2
  | 7, 2 => 0x299687c829504b02293ab3902939234628f9ea3a28d748e828b66c2d28a752cd2844556e27f476ae27bd9fd727b687b82783a867271c0af926e9630d26c4925a269d98d625f1c52f25d677f7255e3d8d253d100a252778982510226d24fc49b024de895924b442f72484a3232458c7552452cdc42427675d241d4e53241544ca23c7684123625cbf233e2fb223068a01228477082264100421bdd8fa21bd913e21929846216351582151742e20cce04720c46e7420bdcc17209774912061d50f20426ff6203d2ca4203c839220349f49201eedab2012dee11fe5ed231fd30aa21fbae74f1face0891f7bed6e1f6655fc1e3fc1051e268b4a1dc4750a1d96888e
  | 7, 3 => 0x36a436823686c9cc3635668a3626a5f9361062af35ee7aef35a0434c35847f2a3542839335092c4e3499b06f347634cc34225f2a33efb1fa33cfe40333c0338b33ab47e9337bd49d335c07e333476ffd332af0ac33201ef332fa1c9832dbd39832b9f64d328c7aad3237c454323545cd3222731331fb38f831c9766531b123d5317830773155c7bc30f9371a30cbe07c30ad9865305e65283058c06530426352302f7f702ff722cb2f7ab1342e5ce8c32e33539c2dfc90ef2dd3b0c72da2f9af2d2b4a3a2d15b2c82cec9af42c7a8afd2b60b1d12b5a38e42b3059cf2addca162ada44522ac462452aac4f872a9081922a7002102a25a11829a703d029999734
  | 7, 4 => 0x45ecefed45dd3277455ae2854554486c453eb0fa45315ed044a77b0d443626984421c37643839dd5437ad2c443511705431ed64b4318d0d442d74538425f623e422a5d574203767241f7bc0441d1bbf641b38e97416bc30e4136a7ba4131bcee40cf7f42405b27603faa0f863f904bf93f594dd23f3fdaf63f08f0b43ef8d7bc3e3740d13e325e973e275b273e1787fc3e0563833df6bcbe3dc3e2e03d96b8da3d624ab33d4cb3413d37f9163c87552c3c118eb43bca0a203bb48dc83b4b41b53b2f7a493b2b78583aca590b3ab4eac63a8189a339084ce838f8099238ed936338a530ae3882791f3800e7bd37f376e33747a33c3728610b3726a6e336e93c0f
  | 7, 5 => 0x5153fc53513ad29951362ac950ce331750c8629350b4682e509dca56507949fc5076c93b506dc042505828d05040efe9500fc61b5004196a4fed32064f161cee4ec2265e4ea184244e2b8c134e160cb64e0334ef4e0075444def34be4dbd02604d10a3b14cf333df4ce293504c94ff0a4c8c33ec4c7f67984c6f61cd4c2c42b44c06b8254bc1fa4c4b238a544a3abaf44a1f669f4a13515249f6935349f314bd49d7509b49aa6efd49a63be6496505ac4964c3174926913c490ff18948f3301948509f2348476cbe47f8152347ce360e47cd49bb47b89e9c47970275478290824769b00847262b3a470a126f46e95f6c46e268c946aad186468a39f0467a5793
  | 7, 6 => 0x613ba46160f571d2608d6d446059882c6058469f60507374603a407f6018af03600317915fa7d13f5f8f9c1d5ee98ae25ecc520e5ea5d7675e6e6bde5e4e28745e0f9ee25e099f4d5df407db5d1606c25cf912485c9d32895c64ad2c5c5f41475c5e339a5c49674a5c04c5af5bfab1675bdd6f095acdc93c5ac0007d5ab5643b5a9fccc95a2630c359f055ac59cc82f1598009fc591f854a58f343c758c48c98584e7c465800af935795b1c456e5014556d2657456b6aa0b56a42bcf566162e9561c13c355e5e1475597d1b05547b9d855152d4e54ebfe0954d31b0053d9c15753c9293d53a382e3532813f1528ae3b35283cb5c51f3fa1b51940cc751554ac7
  | 7, 7 => 0x70caec667094e468709395f4704d82d870300dc96fde726c6fbc80dc6f5bd5f76f2c12466f222de16f1dcb1d6efccbdb6e67fb316e1475e36dba8b396d58b99b6d508f746d2c97716d1adc806d15c5bb6c6028536bd916aa6b528ff76b51130e6a7a24be6a154a566a10869769f57920698ccbd569312ed568d384806899b2cf685cfb2868085fc3673363ea672bcafc6710b3c066c328366645b3a5662d86e86628f90d65fdd91265ea6b2765d4c13e65cf800f65b5203965b1cc9d65440bea6503916164de2bae648dba396424cfef6403955063e804d862ec02f962c48a1a62a9da60626c9aee624424396222d9da61f8bec461e3275261ae9954617cb57a
  | 7, 8 => 0x7e584d187e26d7447df672ba7dcd5ae67d934e117d7db69f7d483bb77ced3f907ce1ccf97cd795267c8343cb7c70acdb7c4e6ee57c45ad7e7c30160c7c12c6ab7c088cdf7bbdec157baac2f97ba446cd7b3afd9f7b301d977ae1cc027a3f5b7a7a3e34e07a1b738279a3ccf5793c7825793b9221793b0ec87925775678ed8fab78e5caf77826769477f551e777c869c377bc7acf77a4d5ec7733446677255e1c77161f997634d98b7608388a75e3984675a50a60758f9198755bad64753e177d751d4ba074cc0a5b73c9d6b47333f1ae7306f3a572b5b260724ed3ca7235adef7220167d720dae277202970771dc8eb771c040997189da48717442d67147ddb0
  | 7, 9 => 0x8dc125a48d69d10f8d5e72bd8d13ca228ca504ad8c2ce74c8c2983ba8c0f4c408b9539878b5ee6068b5e8acf8af4ea418a778e518a3e9f4289b7e9ab899b077d89917c1f898ed1d7896d46be89404f1a88a54dd5884a1a7e87a82f6b8756ee26871e73af871cce6686e89b8e86a194a1868fea9e865812738654e00085a4aeb3856bdd2585678de2854ea9428533794e851cbea085164c9d850f19b084b43a9184a986b683cd53da83b40fc983af4c968285997581e036f781c9af7b81a360e581914977812502fb8115ff0680b8d94280a0c4e6807962b6804f83a1804e352d800c08e37ff96e247fe38c177fc9e4ab7fba74437ed86a567ec4ae837e682043
  | 7, 10 => 0x9cb62c479c467e799c296cd39c172ec79b1a84369afd85b69acb4d9c9ac7edde9ab8b7ce9ab057009a8677eb9a2c86ee99eeea2499a208f7997ef51b9949cbf999330d2b98eb3ddb98c33da398c0fff498995e8e98758bd39847b04f983672d6980c8a49978f8c23977fb57d9716e5d696dc2e2596d76d9f96a2744c961f70ec960124e295fd810195267c5e94f982ed94f7acee94f0857b94c9b8e994664602945f04c893dd017f93d864889387f3139306df0192f177299286e5ae9281748592808503926bdd139242e69f922d4f2d9224dfdb9186531290d6153c904ea41b901a8c90900c538b8f8d1c798f4780bc8ee8e5178eab8a668e2d73338dc45a80
  | 7, 11 => 0xa9399454a9219e7ba835d4b7a7fcc245a7e72ad3a792c680a77d2f0ea727e641a6efb4ada68f712fa66b02e7a60b22fda5e78c65a5bbe715a592cf41a547fd17a52eefeda4ce7f55a49b422ba4656b12a45ad57fa3e15030a34c9010a33b3f73a326021fa2c412e4a264a4c8a2421a9da228bd1ea1e0e7dda1b428dca19e916aa1537116a13c7f5ea138e8c2a137a000a0da3fd3a0ce4e93a08bd44aa06b3019a05598a7a04e9b4b9fa82ea49f58456f9f4d40e79f47bbb29ee135369e7a808a9e45bb0e9e2f1b5b9e0905099e0448249dcdfd5f9dc9e95c9d6fc8f59d60278a9d3c54cf9d2d330c9d173ef59ced5fe09cec116c9cd7c86e9cd679fa9cc9eb91
  | 7, 12 => 0xba963ebeba26f742b9fe2550b9cdc7a0b990d910b9586fefb917a88ab8bf053ab8a9277db8660fa5b7f033fdb7760c77b7634e0bb74b3e38b74203acb6c4d658b665dce9b65ace33b65a9a98b6245d62b5eea7e8b5183c56b511a1d5b4b100a1b43a8cbdb4368c92b3f83c3eb3df80e7b32ec8b4b2d0f0e0b2c3e744b20d9da0b1ce9eb1b193d19cb1928328b1679528b151fdb6b0e3d783b0d55eebb0c1e12ab025cf52b01eb719b010568ab01037e0afa94676af969bdaaf455a95aed4c7cdaec04cbbae9f33ceae7dab5fadbee75dacfc9db3acfa5fb3abd1ce00abadfb45ab759d1dab083cc7aaca9169aab824efaaa2ac27aa5c6920a98c50e3a9578f43
  | 7, 13 => 0xc8261d77c81ab465c756012ec74e1866c74069bcc730abb0c71353fdc6a6a991c6670782c60e06e4c5dfd410c5d77093c5c1d921c5906acac5622e4dc55711b9c54ce7a6c54bd80dc5475b0fc532d206c4edefccc4cc410ec4421c25c40e18f6c3f5a761c3c4d2fec32c5e84c3210f03c300d66fc2605d6dc25502c8c216fef1c200fca8c18aba8dc17f5225c167c752c11f18b5c0913df2c09048bdc0804dacc05c9a54c021465fc0162ac8c003e921bf8b44f0be855e35be713df6bdc03678bdb3e450bd8d1813bd27e8bbbd1e4c92bd158983bca54e74bc4af4cebc434c84bc2d8309bc1b571dbbe6bb7ebbe597f1bbd0007fbb8024b6bb1d02e4baf3eb10
  | 7, 14 => 0xd6046ff9d5ca0780d5c7ae39d5bfeeb8d5bea044d541c232d5067746d4d32304d4c31f21d4a036c4d4823c91d3e3d855d3c8b82fd37a265ed36cc114d3460116d29d4c98d295d5b1d2869fc0d1fce127d1f6bef8d1f178f1d18fd6add14559c6d131f07dd0bfbff8d04f4769d04b8feecffc5625cff0f89bcfcea77fcfab6502cf48df1fcf3c2a5fcf14380ccefdef5bcee2f620cec24d60ce5e7691ce1679b9ce0cb97dcdffe65ccd974070cd10d5feccae141fcc35c40ccbf350a5cba5222acb54035dcb157577cafd6bbdcaf3b50fcaae8294ca9bbd7dca821623ca5cc39cca472c2aca3c7572ca063748c927175ac9202378c880bef6c86faa3fc85a12cd
  | 7, 15 => 0xe3ce87efe3b8f07de3b4f0e8e36a6108e34b1fe9e3451700e334c597e30e0f1fe2e04f76e2da49ffe27d7739e26bf825e1c42e7fe1933521e16a1d4de15485dbe148ad8ce1470e65e1077c27e0cf511de09dfbcce08f6067e0655558deee27ecde5f78ecde15aa77de00f521ddfaecbadde2ecacddba8595ddb835e9ddb3449cdd53a166dcfb0037dcccb1b4dcc7593ddcad4c27dcaa4c93dc657821dc2d1153dc07c560dbacb6aadbab524fdb8b834bdb7409d2db44c7a0db399693dafbf2fedab80af6da86b7b4da1fed82d9c9a431d9a4faf1d9a2ad71d94ee17bd93dbef1d8e0665fd8d3399bd8d24cefd8b486f5d8af0c8ed74d68bcd70322bed62ae13d
  | 7, 16 => 0xf365d986f32371f6f2efe03bf2e9132ef2bffb5af2bf0bd8f2b3260af2aa8548f24db3b8f24c5cdef226975ef2184e9af1ca359af1365899f101ad9ef0e60ae7f0cdc61bf066946ef050fcfcf002dfd9f0026914efee9e34efea776eefa6e514efa45349ef860791ef0e13f6ef0811efeecf8610ee4d150fee2bd2d8ee0a67adedb739eced80b709ed750da2ed66da21ec8750edec2db48eebfb57f7eba48d01eafad8feeae4bbcbeaddbe6fea3a2400ea351cafea18acbfe9e711a8e97bcb6ae909a3aee8f85e2ae8e3d4aae8937318e766eb92e74409ade6c6a498e6a496e0e64adac5e5e68811e5c8a6d5e5bf0f32e5a9966ae4fb287ce4bbaa12e4716d0f
  | 7, 17 => 0xffd2a1d6ffc22430ffbd0a64ff9b4bc7ff7b92f2ff63f199fea9ff6bfe40c84dfd55c5cafd54fe89fd53b015fd2be6b5fcf7cf8afcd77fedfc3620f5fbdf5e92fbb216adfb75c936fb579f69fab50422fa9f5b04fa8d6fedfa5861d4fa4b085dfa42ca62fa2d8d55fa0a7bdbfa0265aef9bc3353f9ba6bfdf979ff51f978b0ddf91bc0fbf8e49492f8d00aecf8c7eac5f85def00f7f7cad5f7d55f41f78bea83f76d0a1af6fa4ecdf6a2d07af6782336f672b767f62e76c6f5aafe1cf566c459f50128d5f4f42780f4b826c9f48b452b
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410eb025cf52b01037e0adbee75dabd1ce00aab824efa93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4185164c9d83cd53da804f83a1804e352d75e3984675a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb02de112f00f0f7d2
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000cccccccc00000000aaaaaaaa00000000555555550000000033333333000000000f0f0f0f0000000000ff00ff000000000000ffff
  | 0, 1 => 0xf0f00000f0f000000ffffffffff000000ff000000ff00000000ffffffff00000000ffffff0000000000fffff0f000000000ffff000000000000ff00ff00
  | 0, 2 => 0xff000000ff000000f0f00000f0f00000cccc0000cccc0000aaaa0000aaaa00005555555555550000555500005555000033330000333300000f0fffffffff
  | 0, 3 => 0xffff3333ffff0000ffff0f0fffff0000ffff00ffffff0000ffff0000ffff0000ffff0000ff000000ffff0000f0f00000ffff0000cccc0000ffff00000000
  | 0, 4 => 0x33003300330033000f000f000f000f000a000a000a000a0005ffff0005ffff00050005ffffffff00050005000500050000ffffffffffff0000ffffffff0000
  | 0, 5 => 0x550055ffffffff00550055555555550055005500ff00ff00550055005500550055005500000000005500000055000000440044004400440033003333333333
  | 0, 6 => 0xaa00aa00aa00aa00aa00aa0000000000aa000000aa0000008800880088008800770077007700770055ffff0055ffff0055555500555555005500ff005500ff
  | 0, 7 => 0xff00f000ff00f000ff000000ff000000fa00fa00fa00fa00f000f000f000f000cc00cccccccccc00cc00cc00cc00cc00aaaaaa00aaaaaa00aa00aaaaaaaaaa
  | 0, 8 => 0xff00ff33ff33ff00ff00ff0fff0fff00ff00ff00ffffff00ff00ff00ff00ff00ff00ff00ff000000ff00ff00f000f000ff00ff00cc00cc00ff00ff00000000
  | 0, 9 => 0x4040404040404040303030333333333030303030303030300ffffff00ffffff00ffff0000ffff0000ff0fff00ff0fff00ff00ffffffffff00ff00ffff00ff00
  | 0, 10 => 0x50555550505555505050f0f05050f0f05050505ffffffff0505050555555555050505050f0f0f0f050505050505050505050505000000000505000005050000
  | 0, 11 => 0xa0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0a000000000a0a00000a0a00000808080808080808070707070707070705550555055505550505ffff0505ffff
  | 0, 12 => 0xf0f0f000f0f0f000f0f00000f0f00000f0a0f0a0f0a0f0a0f000f000f000f000c0c0c0ccccccccc0c0c0c0c0c0c0c0c0aaa0aaa0aaa0aaa0a0aaaaa0a0aaaaa
  | 0, 13 => 0xf0f0f0f3f3f3f3f0f0f0f0f0fff0fff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0f0f0f000f000f0f0f0f0c0c0c0c0f0f0f0f00000000
  | 0, 14 => 0x11111111000000000fff0fff0fff0fff0ff00ff00ff00ff00f0fffff0f0fffff0f0ff0f00f0ff0f00f0f0fff0f0f0fff0f0f0f0fffffffff0f0f0f0ff0f0f0f0
  | 0, 15 => 0x22222222222222221515151515151515115511551155115511115555111155551111333311113333111111115555555511111111333333331111111111111111
  | 1, 0 => 0x3333222233332222333300003333000033223322332233223300330033003300323232323232323230303030303030302a2a2a2a2a2a2a2a22aa22aa22aa22aa
  | 1, 1 => 0x333333333333ffff3333333333333333333333333333000033333333330033003333333330303030333333330000000033333300333333003333303033333030
  | 1, 2 => 0x3333cccc3333cccc333377773333777733333f3f33333f3f333333ff333333ff33333333ffffffff33333333cccccccc333333333f3f3f3f3333333333ff33ff
  | 1, 3 => 0x3377ffff3377ffff3377777733777777337733ff337733ff3377337733ff33ff3377337733773377337700003377000033373337333733373333ffff3333ffff
  | 1, 4 => 0x3737ffff3737ffff373777773737777737373f3f37373f3f373737373f3f3f3f3737373737373737373700003737000033ff33ff33ff33ff33cc33cc33cc33cc
  | 1, 5 => 0x4444cccc4444cccc44444444cccccccc4444444444444444444444440000000044440000444400003f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c3777377737773777
  | 1, 6 => 0x55550000555500005555000000000000555055505550555055445544554455445500550055005500545454545454545450505050505050505000500050005000
  | 1, 7 => 0x555555555500550055555555505050505555555544444444555555550000000055555500555555005555505055555050555544445555444455550000ffff0000
  | 1, 8 => 0x55555555ffffffff55555555aaaaaaaa5555555577777777555555555f5f5f5f5555555555ff55ff555555555555ffff55555555555555555555555555550000
  | 1, 9 => 0x555f555f555f555f5555ffffffffffff5555ffff5555ffff5555ffff000000005555aaaa5555aaaa555577775555777755555f5f55555f5f555555ff555555ff
  | 1, 10 => 0x707070707070707066666666666666665f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a575757575757575755ff55ff55ff55ff55aa55aa55aa55aa5577557755775577
  | 1, 11 => 0x7777ffff7777ffff77777777ffffffff777777777777777777777777444444447777777733333333777777770000000077770000777700007700770077007700
  | 1, 12 => 0x8888880088888800888880808888808088880000cccccccc88880000cccc00008888000088880000888800000000000088008800880088008080808080808080
  | 1, 13 => 0x88888888cc88cc8888888888c8c8c8c888888888aaaaaaaa88888888888888888888888888880000888888888800880088888888808080808888888800000000
  | 1, 14 => 0x88aa88aa88aa88aa8888ffff8888ffff8888cccccccccccc8888cccc8888cccc8888aaaa8888aaaa88888888ffffffff88888888cccccccc88888888cccc8888
  | 1, 15 => 0xa5a5a5a5a5a5a5a5a0aaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a0a0a0a000000000a0a00000a0a00000a000a000a000a00099999999999999998a8a8a8a8a8a8a8a
  | 2, 0 => 0xa8a8a8a8a8a8a8a8a8a8a8a8a0a0a0a0a8a8a8a888888888a8a8a8a800000000a8a8a0a0a8a8a0a0a8a88888a8a88888a8a80000a8a80000a888a888a888a888
  | 2, 1 => 0xaa88aa00aa88aa00aa888888aa888888aa880000aa880000aa55aa55aa55aa55aa0aaa0aaa0aaa0aaa00aa00aa00aa00aa00aa0000000000aa000000aa000000
  | 2, 2 => 0xaaaa000088880000aaaa000000000000aaa8aaa8aaa8aaa8aaa0aaa0aaa0aaa0aa88aa88aa88aa88aa88aa88aa00aa00aa88aa8888888888aa88aa8800000000
  | 2, 3 => 0xaaaa0a0aaaaa0a0aaaaa00aaaaaa00aaaaaa0000ffffffffaaaa0000ffff0000aaaa0000aaaaaaaaaaaa0000aaaa0000aaaa0000aa000000aaaa0000a0a00000
  | 2, 4 => 0xaaaa8888aaaa8888aaaa8888aaaa0000aaaa888888888888aaaa888800000000aaaa8800aaaa8800aaaa8080aaaa8080aaaa5555aaaa5555aaaa2222aaaa2222
  | 2, 5 => 0xaaaaaa00aa00aa00aaaaaa0000000000aaaaa8a8aaaaa8a8aaaaa0a0aaaaa0a0aaaaa0a0aaaa0000aaaaa0a0a0a0a0a0aaaaa0a000000000aaaaa000aaaaa000
  | 2, 6 => 0xaaaaaaaa0a0a0a0aaaaaaaaa00aa00aaaaaaaaaa0000aaaaaaaaaaaa00000000aaaaaaa0aaaaaaa0aaaaaa88aaaaaa88aaaaaa00aaaaaa00aaaaaa00aaaa0000
  | 2, 7 => 0xaaaaaaaaa0a00000aaaaaaaaa000a000aaaaaaaa88888888aaaaaaaa88880000aaaaaaaa88008800aaaaaaaa80808080aaaaaaaa55555555aaaaaaaa22222222
  | 2, 8 => 0xaaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaaaa0aaa0aaaaaaaaaa88aa88aaaaaaaaaa00aa00aaaaaaaaaa000000aaaaaaaaa8a8a8a8aaaaaaaaa0a0a0a0
  | 2, 9 => 0xaaaaaaaaeeeeeeeeaaaaaaaabbbbbbbbaaaaaaaaafafafafaaaaaaaaaaffaaffaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0
  | 2, 10 => 0xaaaaeeeeaaaaeeeeaaaabbbbaaaabbbbaaaaafafaaaaafafaaaaaaffaaaaaaffaaaaaaaaffffffffaaaaaaaaffffaaaaaaaaaaaaffaaffaaaaaaaaaafafafafa
  | 2, 11 => 0xaabbaabbaabbaabbaaaaffffffffffffaaaaffffaaaaffffaaaaffffaaaaaaaaaaaaffff0000ffffaaaaffff00000000aaaaffaaaaaaffaaaaaafafaaaaafafa
  | 2, 12 => 0xbbbb0000bbbb0000bbaabbaabbaabbaababababababababaafafafafafafafafafaaafaaafaaafaaababababababababaaffaaffaaffaaffaafaaafaaafaaafa
  | 2, 13 => 0xbbbbffffbbbbffffbbbbbbbbffffffffbbbbbbbbbbbbbbbbbbbbbbbbaaaaaaaabbbbbbbb33333333bbbbbbbb00000000bbbbaaaabbbbaaaabbbb3333bbbb3333
  | 2, 14 => 0xc3c3c3c3c3c3c3c3c0ccc0ccc0ccc0ccc0c8c0c8c0c8c0c8c0c0c0c0c0c0c0c0c0c0c0c000000000c0c00000c0c00000c080c080c080c080c000c000c000c000
  | 2, 15 => 0xc8c80000c0c00000c888c888c888c888c888c888c000c000c888c000c888c000c8888888c8888888c8880000c8880000c800c800c800c800c4c4c4c4c4c4c4c4
  | 3, 0 => 0xc8c8c8c0c8c8c8c0c8c8c888c8c8c888c8c8c800c8c8c800c8c8c0c0c8c8c0c0c8c8c0c0c0c0c0c0c8c88888c8c88888c8c88888c0c00000c8c80000c8c80000
  | 3, 1 => 0xc8c8c8c8c8c88888c8c8c8c8c8c80000c8c8c8c8c8c0c8c0c8c8c8c8c888c888c8c8c8c8c800c800c8c8c8c8c0c0c0c0c8c8c8c888888888c8c8c8c800000000
  | 3, 2 => 0xcc00cc0000000000cc000000cc000000c8c8ffffc8c8ffffc8c8fafac8c8fafac8c8ccccc8c8ccccc8c8c8c8ccccccccc8c8c8c8c8c8c8c8c8c8c8c8c8c8c0c0
  | 3, 3 => 0xcc888888cc000000cc880000cc880000cc880000cc000000cc44cc44cc44cc44cc33cc33cc33cc33cc0ccc0ccc0ccc0ccc08cc08cc08cc08cc00cc00cc00cc00
  | 3, 4 => 0xcc88cc8888888888cc88cc8800000000cc88cc80cc88cc80cc88cc00cc88cc00cc88cc00cc00cc00cc88c888cc88c888cc88c080cc88c080cc888888cc888888
  | 3, 5 => 0xcc88cc88cc88cc88cc88cc88cc88cc00cc88cc88cc888888cc88cc88cc880000cc88cc88cc80cc80cc88cc88cc00cc00cc88cc88c888c888cc88cc88c080c080
  | 3, 6 => 0xccc8c0c0ccc8c0c0ccc88888ccc88888ccc80000ccc80000ccc0ccc0ccc0ccc0cc88ffffcc88ffffcc88ffaacc88ffaacc88cccccc88cccccc88cc88cccccccc
  | 3, 7 => 0xccc8ccc8cc88cc88ccc8ccc8cc00cc00ccc8ccc8c8c8c8c8ccc8ccc8c0c0c0c0ccc8ccc0ccc8ccc0ccc8cc88ccc8cc88ccc8cc00ccc8cc00ccc8c8c8ccc8c8c8
  | 3, 8 => 0xcccc00cccccc00cccccc0000cccccccccccc0000cccc0000cccc0000cc000000cccc0000c0c00000cccc000000000000ccc8ccc8ccc8ccc8ccc8ccc8ccc0ccc0
  | 3, 9 => 0xccccc000ccccc000cccc8888cccc8888cccc8888cccc0000cccc8800cccc8800cccc8080cccc8080cccc4444cccc4444cccc3333cccc3333cccc0c0ccccc0c0c
  | 3, 10 => 0xcccccc88cccccc88cccccc00cccccc00cccccc00cccc0000cccccc00cc00cc00ccccc8c8ccccc8c8ccccc0c0ccccc0c0ccccc0c0cccc0000ccccc0c0c0c0c0c0
  | 3, 11 => 0xccccccccc8c8c8c8ccccccccc0c0c0c0ccccccccc0c00000ccccccccc000c000cccccccc88888888cccccccc33333333cccccccc00000000ccccccc0ccccccc0
  | 3, 12 => 0xcccccccccccccc00ccccccccccccc0c0cccccccccccc8888cccccccccccc0000ccccccccccc0ccc0cccccccccc88cc88cccccccccc00cc00cccccccccc000000
  | 3, 13 => 0xccccddddccccddddcccccfcfcccccfcfccccccffccccccffccccccccffffffffcccccccccfcfcfcfccccccccccffccffccccccccccccffffcccccccccccccccc
  | 3, 14 => 0xccffccffccffccffccfcccfcccfcccfcccddccddccddccddccccffffccccffffccccffffccccccccccccffccccccffccccccfcfcccccfcfccccceeeecccceeee
  | 3, 15 => 0xe0e0e0e0e0e0e0e0ddddddddddddddddddddddddccccccccdd55dd55dd55dd55d5d5d5d5d5d5d5d5cfcfcfcfcfcfcfcfcfcccfcccfcccfcccdcdcdcdcdcdcdcd
  | 4, 0 => 0xeaeaeaeaeaeaeaeaeaeaeaeac0c0c0c0eaeaeaeaaaaaaaaaeaeaeaea00000000eaeac0c0eaeac0c0eaeaaaaaeaeaaaaaeaea0000eaea0000eaaaeaaaeaaaeaaa
  | 4, 1 => 0xeeaaeeaaaaaaaaaaeeaaeeaa00000000eeaacc00eeaacc00eeaaaaaaeeaaaaaaeeaa0000eeaa0000ee00ee00ee00ee00ececececececececececececcccccccc
  | 4, 2 => 0xeeeecccceeeecccceeeeaaaaeeeeaaaaeeee0000eeee0000eeeaeeeaeeeaeeeaeecceecceecceecceecceecccccccccceeaaeeaaeeaaeeaaeeaaeeaacc00cc00
  | 4, 3 => 0xf00ff00ff00ff00ff000f000f000f000f000f00000000000f0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeee00000000
  | 4, 4 => 0xf0f0f000f000f000f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f00f0ff0f00f0ff0f00000f0f00000f0f0000000000000f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0
  | 4, 5 => 0xf0f0f0f0c000c000f0f0f0f0a0a0a0a0f0f0f0f00f0f0f0ff0f0f0f000000000f0f0f0c0f0f0f0c0f0f0f0a0f0f0f0a0f0f0f000f0f0f000f0f0f000f0f00000
  | 4, 6 => 0xf0f0f0f0f0c0f0c0f0f0f0f0f0a0f0a0f0f0f0f0f000f000f0f0f0f0f0000000f0f0f0f0e0e0e0e0f0f0f0f0c0c0c0c0f0f0f0f0c0c00000f0f0f0f0c080c080
  | 4, 7 => 0xf0f0f0f0f3f3f3f3f0f0f0f0f0fff0fff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f0f0f0f0c0c0f0f0f0f0f0f0a0a0f0f0f0f0f0f00000
  | 4, 8 => 0xf3f3f3f333333333f0fff0fff0fff0fff0faf0faf0faf0faf0f8f0f8f0f8f0f8f0f5f0f5f0f5f0f5f0f0fffff0f0fffff0f0f0fff0f0f0fff0f0f0f0ffffffff
  | 4, 9 => 0xf5f5f5f555555555f5f5f5f500000000f5f5f0f0f5f5f0f0f5f55555f5f55555f5f50000f5f50000f555f555f555f555f4f4f4f4f4f4f4f4f3f3f3f3f3f3f3f3
  | 4, 10 => 0xf8f88888f8f88888f8f80000f8f80000f888f888f888f888f7f7f7f7f7f7f7f7f5f5fffff5f5fffff5f5f5f5fffffffff5f5f5f5f5f5f5f5f5f5f5f5f0f0f0f0
  | 4, 11 => 0xfa00fa00fa00fa00f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0f8f8f8f8c8c8c8c8f8f8f8f888888888f8f8f8f800000000f8f8f0f0f8f8f0f0f8f8f0f0f0f0f0f0
  | 4, 12 => 0xfac8fac8c8c8c8c8faaafaaafaaafaaafaaafaaaf000f000faaafaaaaaaaaaaafaaafaaa00000000faaaf000faaaf000faaaaaaafaaaaaaafaaa0000faaa0000
  | 4, 13 => 0xfafa0000fafa0000fafa0000f0f00000fafa0000aaaa0000fafa000000000000faf8faf8faf8faf8faf0faf0faf0faf0faeafaeafaeafaeafac8fac8fac8fac8
  | 4, 14 => 0xfafaf0f0aaaa0000fafaf0f000000000fafaeaeafafaeaeafafac8c8fafac8c8fafaaaaafafaaaaafafaaaaaf0f00000fafaaaaaaaaaaaaafafaaaaa00000000
  | 4, 15 => 0xfafafafaaaaaaaaafafafafa00000000fafafaf0fafafaf0fafafaaafafafaaafafafa00fafafa00fafaf8f8fafaf8f8fafaf0f0fafaf0f0fafaf0f0f0f0f0f0
  | 5, 0 => 0xfafafafafafa0000fafafafafaf0faf0fafafafafaaafaaafafafafafa00fa00fafafafaf8f8f8f8fafafafaf0f0f0f0fafafafaeaeaeaeafafafafac8c8c8c8
  | 5, 1 => 0xfca8fca8cc88cc88fc00fc00fc00fc00fbfbfbfbfbfbfbfbfafafffffafafffffafafafafffffffffafafafafafafafafafafafafafaf0f0fafafafafafaaaaa
  | 5, 2 => 0xfcfc0000fcfc0000fcfc0000cccc0000fcf8fcf8fcf8fcf8fcf8fcf8cc88cc88fcf0fcf0fcf0fcf0fcccfcccfcccfcccfcccfcccccccccccfca8fca8fca8fca8
  | 5, 3 => 0xfcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcccccccccfcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcf0f0cccc0000fcfcccccfcfcccccfcfccccccccccccc
  | 5, 4 => 0xff00cc00ff00cc00ff00aa00ff00aa00ff0000ffff0000ffff000000ff000000ff00000000000000fefefefefefefefefefafefafefafefafeaafeaafeaafeaa
  | 5, 5 => 0xff00ff00aa00aa00ff00ff0000ff00ffff00ff0000000000ff00fc00ff00fc00ff00fa00ff00fa00ff00f000ff00f000ff00f000ff000000ff00f000f000f000
  | 5, 6 => 0xff00ff00fa00fa00ff00ff00f000f000ff00ff00f0000000ff00ff00ee00ee00ff00ff00cc00cc00ff00ff00cc000000ff00ff00c800c800ff00ff00c000c000
  | 5, 7 => 0xff00ff00ff0fff0fff00ff00ff00ffffff00ff00ff00ff00ff00ff00ff00f000ff00ff00ff00cc00ff00ff00ff00aa00ff00ff00ff000000ff00ff00fc00fc00
  | 5, 8 => 0xff0fff0fff0fff0fff0aff0aff0aff0aff08ff08ff08ff08ff05ff05ff05ff05ff00ffffff00ffffff00ff0fff00ff0fff00ff00ffffffffff00ff00ff33ff33
  | 5, 9 => 0xff55ff5555555555ff55ff5500000000ff55ff00ff55ff00ff555555ff555555ff550000ff550000ff44ff44ff44ff44ff33ff33ff33ff33ff33ff3333333333
  | 5, 10 => 0xff88ff0000000000ff888888ff888888ff880000ff880000ff77ff77ff77ff77ff55ffffff55ffffff55ff55ffffffffff55ff55ff55ff55ff55ff55ff00ff00
  | 5, 11 => 0xffa0ffa0ffa0ffa0ff88ff88ff88ff88ff88ff88ff00ff00ff88ff88cc88cc88ff88ff8888888888ff88ff8800000000ff88ff00ff88ff00ff88ff00ff00ff00
  | 5, 12 => 0xffaaaaaaff000000ffaaaaaaaaaaaaaaffaaaaaa00000000ffaa0000ffaa0000ffaa0000ff000000ffaa0000aaaa0000ffaa000000000000ffa8ffa8ffa8ffa8
  | 5, 13 => 0xffaaff00ff00ff00ffaaff00aaaa0000ffaaff0000000000ffaafaaaffaafaaaffaaf0a0ffaaf0a0ffaaeeaaffaaeeaaffaacc88ffaacc88ffaaaaaaffaaaaaa
  | 5, 14 => 0xffaaffaaf0a0f0a0ffaaffaaeeaaeeaaffaaffaacc88cc88ffaaffaaaaaaaaaaffaaffaa00000000ffaaffa0ffaaffa0ffaaff88ffaaff88ffaaff00ffaaff00
  | 5, 15 => 0xffaaffaaffaaffaaffaaffaaffaaff00ffaaffaaffaaaaaaffaaffaaffaa0000ffaaffaaffa0ffa0ffaaffaaff88ff88ffaaffaaff00ff00ffaaffaafaaafaaa
  | 6, 0 => 0xffcc0000ffcc0000ffcc0000cccc0000ffc8ffc8ffc8ffc8ffc8ffc8c8c8c8c8ffc0ffc0ffc0ffc0ffbbffbbffbbffbbffaaffffffaaffffffaaffaaffffffff
  | 6, 1 => 0xffccffccffccffccffccffccff00ff00ffccffccccccccccffccffcc00000000ffccff00ffccff00ffccff00cccc0000ffccccccffccccccffcccccccccccccc
  | 6, 2 => 0xfff0fff000000000fff0ff00fff0ff00fff0ff00ff00ff00fff0f0f0fff0f0f0fff0f0f0f0f0f0f0fff00000fff00000ffeeffeeffeeffeeffeaffeaffeaffea
  | 6, 3 => 0xfffa0000f0f00000fff8fff8fff8fff8fff8fff800000000fff80000fff80000fff5fff5fff5fff5fff0fff0fff0fff0fff0fff0ff00ff00fff0fff0f0f0f0f0
  | 6, 4 => 0xfffaf0f0fffaf0f0fffaf0f000000000fffaaaaafffaaaaafffa0000fffa0000fffa0000fff00000fffa0000ffaa0000fffa0000ff000000fffa0000fafa0000
  | 6, 5 => 0xfffafff0fffafff0fffafff000000000fffaffaafffaffaafffaffaa00000000fffaff00fffaff00fffaff0000000000fffafafafffafafafffafafa00000000
  | 6, 6 => 0xfffafffafffafffafffafffafff0fff0fffafffaffaaffaafffafffaff00ff00fffafffafafafafafffafffaf0f0f0f0fffafffaaaaaaaaafffafffa00000000
  | 6, 7 => 0xffff000055550000ffff00000000ffffffff000000000000fffcfffcfffcfffcfffcfffcccccccccfffcfffc00000000fffc0000fffc0000fffc0000cccc0000
  | 6, 8 => 0xffff0000f0000000ffff0000eeee0000ffff0000cccc0000ffff0000cc880000ffff0000cc000000ffff0000c8c80000ffff0000c0c00000ffff0000aaaa0000
  | 6, 9 => 0xffff0000ffff0000ffff0000fff00000ffff0000ffcc0000ffff0000ffaa0000ffff0000ff000000ffff0000fcfc0000ffff0000fafa0000ffff0000f0f00000
  | 6, 10 => 0xffff555555555555ffff3333ffff3333ffff0f0fffff0f0fffff00ffffff00ffffff0000ffffffffffff0000ffff3333ffff0000ffff0f0fffff0000ffff00ff
  | 6, 11 => 0xffffaaaaffffaaaaffffaaaaffff0000ffffaaaaaaaaaaaaffffaaaa00000000ffffaa00ffffaa00ffffa0a0ffffa0a0ffff8888ffff8888ffff5555ffff5555
  | 6, 12 => 0xffffccccffffccccffffccccffff0000ffffccccccccccccffffcccc00000000ffffcc88ffffcc88ffffcc00ffffcc00ffffc8c8ffffc8c8ffffc0c0ffffc0c0
  | 6, 13 => 0xfffff0f0ffff0000fffff0f0f0f0f0f0fffff0f000000000fffff000fffff000fffff000ffff0000fffff000f000f000fffff00000000000ffffeeeeffffeeee
  | 6, 14 => 0xffffff00ffff0000ffffff00ff00ff00ffffff0000000000fffffcfcfffffcfcfffffcfc00000000fffffafafffffafafffffafa00000000fffff0f0fffff0f0
  | 6, 15 => 0xffffffff00000000fffffff0fffffff0fffffff000000000ffffffccffffffccffffffcc00000000ffffffaaffffffaaffffffaa00000000ffffff00ffffff00
  | 7, 0 => 0xffffffff88888888ffffffff55555555ffffffff33333333ffffffff0f0f0f0fffffffff00ff00ffffffffff0000ffffffffffff00000f0fffffffff000000ff
  | 7, 1 => 0xffffffffcc88cc88ffffffffcc00cc00ffffffffc8c8c8c8ffffffffc0c0c0c0ffffffffaaaaaaaaffffffffaaaa0000ffffffffaa00aa00ffffffffa0a0a0a0
  | 7, 2 => 0xfffffffffcfcfcfcfffffffffafafafafffffffff0f0f0f0fffffffff0f00000fffffffff000f000ffffffffeeeeeeeeffffffffccccccccffffffffcccc0000
  | 7, 3 => 0xffffffffffffccccffffffffffffaaaaffffffffffff0000fffffffffff0fff0ffffffffffccffccffffffffffaaffaaffffffffff00ff00ffffffffff000000
  | 7, 4 => 0xffffffffffffff00fffffffffffff0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xd2ead8f1914cf6bd8e18f4c9abd88de84db6bd88daf4db6bd88d914c7ebd8b1e84cf6b28f0e34cf6bd8e1af4cf6bd8e1914cf6bd8c4ec4d0ead8f0ec4cf6b98f1ad4db6bd88d824d3f1d879e84c86ad8f1e84cf6b28f0ec4
  | 4, 0, 1 => 0xcaaa48f1e84dd6a48f1af4dd6a48f1914d22bd8b1af4cf6bd8c4e34d22bd8b1914cf6b98f1af4dd6a48f1a04d06bd8b0ec4cf6b98f1914dff1c879e84d2ead8f1af4
  | 5, 0, 0 => 0x36daf6237a14a50034fada2c7794a50034bab63c7a13450034fcc25f8f1e850037fc92bd8f1c550037fc92bd7a06c5dff4faf63c5f8c160037faf63c6901c50037fd3ebd7a0d45dff4face3c3b0dd60037fd3ebd8f1b050037fd3ebd8f1a050037fd3e3c6004450034faba3c7a14a50036daf6237494a50034face3c3b00c5
  | 5, 0, 1 => 0x34faf63c28c0c50033dad63c7a14a5dfebd8f1c5468b760037fc72bd8f1e85d3ebd9fa3c7a0bc60038cd3ebd8b0ec500375a923c7a0c150037fc92bd881e850037fd32bd8f1af50037fd3eb68f1a950034faf63c7a02350037fd3e3c6904450037fd3ebd8f17550037fd3ebd8f19350037fd3ebd7a0ff5dff4faf6323b0c16
  | 5, 0, 2 => 0x34fc5e1e7a1345002bd8b1e85281e50037faaa237494a50037fd16bd8f0e8500345ace3c7654a50033daf6387a11650037fd3eb38f0ec50034faf63c6440c50037fd3ebd8f18c50037fd3ebd6286c50036daf67388de850037fd3ebd8f18550033dae63c5288e50037fde2a48f19150034bab68a8f1e850037fd3eb28f0ec5
  | 5, 0, 3 => 0x347ab63c7a14a50037fd22bd8f1915dff4faf63c608c160037f8f1911101c50034faf63c6bc0c500348af62c5288e500379b92bd8f1e850037fd3ed88f1c550037fd3ed98f19850033daca3c7154a50037fd06bd8f0ec50037fd3ebd8c90750037fde2a48f1af50037fd3eda8f19850034bbfead8f1e85dff4faf659879c56
  | 5, 0, 4 => 0x34faf63c3bc0c50034faf63c3c40c50037faf63c7156750037fc92bd8f19150037fd3ebd8ccec50037fd3eb38c8ec50036daaa237a14a500369a923c7a14a50037fd22bd8f1af50037fd3ebd8f0a350037f8f1af1101c50037fd16bd8f1135002bd88de85281050037fd3ebd6106c50034faf63c3900c50037fd3ebd8f1bc5
  | 5, 0, 5 => 0x37fd3ebd8f1af50037fc92bd8f1af50037fdc2bd88d8250033daf6387914a50037fd3ebd8f19050036daf6237154a50034bab63c7a14a50037faf63c7a12150036daf66f8f1e850037fd3ebd8f0d650033dae63c7a13450037fd3ebd8f19150034fcd2ad8f1e850037fd3e1f7a14a50037fd3ebd8f0f950037fd3ebd6806c5
  | 5, 0, 6 => 0x33daf6387a1465dff3db66bd8f1c560037faf6323b01c50037fd3ebd8f0a75cf6bd8e1e8528c160037fd3e3c528a050036dd3ebd8f1915dff4fb6abd8f1c560033d8f1e85284550037fd3ebd8f0e450037faf63c5f81c500348af62c7a13450037fd3ebd8a59150037fd16bd8f0dd50037fd3ebd8f1875dff4fb663c879c56
  | 5, 0, 7 => 0x37fd3ebd8c8e350036dd3ebd8f1af50037fd3eb33b06c50037faf63c714f650034faf5911b00c50037fd3ebd8c99150037fd3e323b04450037fd3ede8f0a150037fd3ebd8a5af50037fd0ebd8f0ec5dff3dc4ebd7154a60037fd3e3c5f84450037fd3f1a8799150037fc4a1e7154a50033dae68a8f1e8500345af69c8f14a5
  | 5, 0, 8 => 0x34faf65e5d00c50034faf5af1b00c500375ba2a48f1e850037fd3ebd8c9af50037fd3eb78f19150037faaa237154a500348af68a8b1e850037fd3eb38f11150037faaa6f8f1e8500375a923c5288e50037fd3f1a879af50034fbcebd8d9e850033dbfeb98f1e850037fd3ebd8f0ef50037fd3ebd8f0f15dff4faf63c678c16
  | 5, 0, 9 => 0x37fd3ebd8f1ae50037faf63c6081c50037fd3ebd28c6c50033daf69a8f14a50037fd3eaa8f19150034fcc2bd8f08e50037fd3edd8f19850037fd3ede8f17050037fd3ebd8f1b650034faf63c6a80c5dff4faf65e5d0dd600348bfebd8b1e850033daf6287a14a50037fc8ebd8f1e850037fd3f1e879e850034bbd2ad8f1e85
  | 5, 0, 10 => 0x37fce2bd8f14a50037fd3e3c6084450034bab63c7154a50034bab5e85286c500345af63c3b00c50033dae63c7a14a50037fd3eaa8f1af50034fc9abd8f1e850033daf6347a14a500375a923c7a13150037fd3ebd6446c5dff24af63c7a0c160034faf4f11b00c50037fa92297594a50037fc82bd8f1e8500348af67e8f1e85
  | 5, 0, 11 => 0x34fb7a3c6600c50037fd3ebd8f17c500348af62c7a14a50038ed3ead8f0ec50034faf63c3940c50037fd3ebd9797450034faf63c36c0c50037fd3ebd8a9af50033daf6387a0ec50034faf63c7040c50037fd3ebd6bc6c500375a923c7a13450033daf6387a11a50037fd3f058f17950034fcb2bd8f1e850037faf63c7a0cb5
  | 5, 0, 12 => 0x37fd3ebd8f17d50034fca2bd8f1e8500375a928a8f1e850037fd3ebd3c46c50037fd3ebd97a3250037fd3ebd8f0a850034faf63c26c0c50037fc9ebd88de850037fd3de8528755dff4fb7a3c660dd600369af6237a14a5dff4faf63c628c160033daf6317a14a50037fd3ebd8f1aa50037fa92297a11a500343ab63c7a14a5
  | 5, 0, 13 => 0xdff4faf63c610c160037fd3ebd8f1c150037fa963c7a14a500375bfea48f1e850034b8f1e85284950037fd3ebd9657450037fc92bd8f1c150033d8e1e85284450037fd3eb18f19150037fd3ebd8f18150037faf63c5289750036daf6237a12950037fd3ebd8f1bf5dff4faf63c7a0d460037fd16bd8f0ec5dff3daf6277154a6
  | 5, 0, 14 => 0x37f8f1e85284b5dff4faf63c644b360034fade7e8f1e850037fd3e3c6784450037fd3ebd99e3c50037fd3ec58f1e850037fd3ebd9657250037fd3eb98f1ad50037fd3ede8f1985002b98f1e8528215dff4fc5e1e7154a60034fccabd8b1e850037fd3ebd8f0e550037fd3ebd8b99150037fd3ebd8f0db50037faf63c6781c5
  | 5, 0, 15 => 0x37fd3ebd8f1b25002bd8f1e8528205d3ef3af63c7a0bc60037fd3ebd8c4ec500369af63c7154a50037fd3f1a879c15dff4faf63c6bcb360037fd3ebd8f1945dff4f8f1983b0d860033dae63c7154a50037fd16bd8c8ec50033dae5e85286c50037fd3edeace3c50037fd3ebd8f09b50037fd3ebda523c5dff4faf63c680c16
  | 5, 1, 0 => 0xdff4face3c3b0c160037fd3ebd8f17b500330c92bd8f1e850037fc923c7a04450037fd1abd8f0ec50033daf6317154a50037faf63c6cc1c50037fd3ebd6a86c50037fd3ebd8d58c50037faf6247a14a50033daf67e8f1c5500348af62c7154a5dff4faf63c3b0dc6dff4fcf6bd8f18360034faf63c52892500375a923c7a14a5
  | 5, 1, 1 => 0x37fd3ebd7046c50037fd3ebd8f18f50037fb92bd8a5e850037fd3ebd8c1af50037fd3ebd8e1af50037faf63c6281c50037fd3ebd8f1b150037fd16bd3b06c50037fd3ebd8c9055dff3db7abd8f1c560037fd3ebd8f19550034fcc2bd8f1e850037fd3ebd8f09d50037fd3ebd8e19150037fd3edcace3c500375a92297a14a5
  | 5, 1, 2 => 0xdff3dbbebd8f1c560037fd3ebd8d59150037fd3ebd8c8e850034face327654a50036daf6237a11a50037fd3ec57a06c5dff3daf66e8f1e860034fcc31a879e850037fd3ede6606c500371af66f8f1e850037fd3e3c660335cf6ada923c7a11660037fd3e3c6284450033daa63c7a14a50037fd3eb08f0ec50037fd3ebd8f1bb5
  | 5, 1, 3 => 0x371d3ebd8f19150037fd3ead8f1aa50034fada2c7a14050034faf63c7a0c650037fd3ebd911e850037fd3ebd26c6c50034faf63c6000c50037faf63c6101c50038fd3ebd8f1a65dff4faf63c644c160037fd3ebd8f0a650037fd3ebd8f09950034bab6357a14a50037fd3ebd8f1ba50037fd3eb38f10750036daf6237a0ec5
  | 5, 1, 4 => 0x375a923c7154a500375a91e85286c50037faf63c6801c50037fc4a1e7a11a500345c32bd8f14a50034fc76bd8f1e850033dae63c7a1165002a48f1e85280e5dff4faf63c6bcc160034cbcebd8f1e850034faf63c6900c500390cf6bd8f0ec50037fd3ebd9723c50034fab6357854a50037fd3e3c6104450037fd3ebd8d5af5
  | 5, 1, 5 => 0x34fcc2bd7a06c50037faaa237a11a50034faf63c3c00c50036d88de8528445dff4faf63c6bcd560037fdc2bd88d91500348af69d8b14a50037fd3e3c6804450037faf63c64c1c50037fd3ebd8f09a50034bc36ad8f14a50037fd3ebd8f0f550033daf6387a0c150037fd3ebd8c9135dff4faf63c644d560037fd3edb8f1985
  | 5, 1, 6 => 0x37fd3ebd8c8dd50037fd3ebd8f18650037fd3ebd8f18b50037fdc2bd88daf50037fd3ebd972325dff4fb7a3c6608e60037fd3ebd8f18050037fcf6bd8f1805dff4faf63c3c4c160037fd2ebd8f19150037fb92bd8a9e850033dae6387a14a50037fc925f8f1e850037fbaebd88de850037fd3e3c5d44450034fcc2bd8f1c55
  | 5, 1, 7 => 0x37faf63c3b01f50037fd3eb38f0e350037fd3eb38f19150033dae63c7914a50034f8f1911100c500348af62c7794a5dff4faf63c7a0d1600395d3ebd8b19150037fd3eb28f0e350034bab63c7854a50038dd3ebd8f18850037fd3ebd8f1a450037fd2ebd8f1af50037face3c3b01c50034fcc2bd881e85002bd8f1910700c5
  | 5, 1, 8 => 0x37fd3eb68f1af50037fd3eb48f0ec500399d3ead8f1915cf6b98f1e8528c160037fd3eb38f1af50034f8f1af1100c50037fd3ebd8f0f0500395d3ebd8b1af50034bab63c7a0ec5dff4fcf6bd8f18a60034fbdebd8b1e850034bab63c7a11a5002bd8f1af0700c50037fd3ebd8a58650037fd3eb68f19150037fd3ebd8f18e5
  | 5, 1, 9 => 0x34f8f0f11100c5dff4faf63c6a8c16cf717af63c7154a60037fd3ebd8f1a950037faf63c6441c50037fd3e3c28c44500399d3ead8f1af5dff4faf65e5d0c16002bd8f0f10700c50037fd16deaf63c50037fd3ebd8bcec50037fd3ebd8f0a550037faf63c28c1c50037fd3ebd961e850037fd3ebd8f0a250033dae63c7a1465
  | 5, 1, 10 => 0x34fcc2bd8f1af5dff45af63c3b0c16dff4faf6323b0dd60037fd3e3c6bc4450037fd3ebd6006c50037fd3ebd8f1ab50033daf5e85286d50034fab6848f1e850034faf63c3b80c50037fd3f058f19850034faf6323b00c50034fada2c7a13450037faf63c6bc1c50034faf63c5f80c50034fcc2bd8f19150037fd3e3c644445
  | 5, 1, 11 => 0xdff4fb7a3c660c160037fd3ebd8f09e50037fd3e3c66d4a50037fc8abd8f1e850037fd3ebd5dd4a50037faf63c3c41c500347af62c7a14a5dff4faf63c704c160033dc2abd8f14a50037fd3ebd6906c500348af5e85287150037fd3ebd8f1995dfebd9be3c7a0b760036daf5e85287450037fd3ebd8f1ad50033daf6385288e5
  | 5, 1, 12 => 0x37fd3ebd8f0ee500345af6327654a50037fd3ebd8c8ec50034faf63c7694a50036daf6237a0c150037fd0abd8f19150037fd3ebd8f17e50037fd26bd8f191500375d3ebd8f19150033dae63c7a0ec50037fd3ebd8f09f5dff4faf63c644b760037fd3e3c3c44450033eaf63c7a14a50037fd3eb397a3c50033dae63c7a11a5
  | 5, 1, 13 => 0x33dbcebd8f1c5500348af62c7a0ec50037fd3ebd8b18a50034fada7e8f1e850037fd3f04af63c50037faae6f8f1e8500348ada2c7a14a50037fd3ebd8f1b8500375d3ebd8f1af500348af62c7a11a50037fd3ebd961c550037fd16bd8f1075dff4faf63c6bcb760034faf63c6080c50037fd3ebd8f1a550034f8f1e8528485
  | 5, 1, 14 => 0x37faf5af1b01c50037fd16b38f0ec50037fd3eab8f19150037fd3ebd8f18d50037fd3d911b04450037fd3f1a8797e50034fcaabd8f1e850037fd3ebd8f0a450037fc92bd8f08e50034faf63c3c80650036daf6237a12c50037fd3e3c3b04750037fa92297a13150037faf5911b01c50033daf6387a13450037fd3ebd8e18f5
  | 5, 1, 15 => 0x37fd3e5e5d04450037faf63c7a02450037fd3ebda557450037faf63c6a81c50033daf68a8e1e850037fd86bd8f18050037fd3daf1b044500341af62c7a14a50037fd3ebd8f1b950037fd3ebd8d9af5002ad8f1e85281d50037faf65e5d01c5d3f30af63c7a0c160037faf63c714d950037fd3ebd8f1a15dff3dc6a1e7154a6
  | 5, 2, 0 => 0x34fab6357a14350037fd3ebd8f1a350037fd3ebd528a950037fd3ebd8f1be500375a923c7a12e50033dbfebd8e1e850037fd3ebd8f1ac50037fd3e3c6a84450034faf63c7a13950037fd3ebd6646c500375a923c7594a50037fd3ebd8f18350037fd3eaf8f1af50034faf63c6480c5003488b1e85284450037fd3ebd8f1825
  | 5, 2, 1 => 0x37faf63c7041c5dff4faf63c6447860037fd16bd8f19150037fd3ebd978aa50037fd3ebd5f86c50037fd12bd8f1af50037fd163c3b04450037fd3ebd8f1c050034faf63c6780c50037fd3ebd8f1a25dff4faf63c644d260037fa927b8f1e850037faaa237a12c50037fd3ebd96d7450037fd3ebd3b06f50037fd3ebda55715
  | 5, 2, 2 => 0x349af67e8f1e850037fd3ebd8f19250037fd3eb98f19150033daf6878f1e85dff4faf63c6bc7860037fd16bd8f1af50034fcc2bd8f1c15dff4faf63c644b160037fd3e3c70444500375a923c7a0ec5dff4faf63c6bcd260037fb7a3c6601c500375a923c7a11a50034bab63c7a0c150037fc7ebd8f1e850037fd16bd8f0e35
  | 5, 2, 3 => 0x348af67f8b1e850037faf5e85287350034bab63c7a143500324af63c7a00c50037fd3ebd9797050037fd3ebd5d05a50037fd3e3c26c4450037fd3eb98f1af50036daf6235288e50037faf63c6501c5dff4faf63c6bcb160034bab63c7a11950037fd3eb38f0e8500379d3ebd8f1af50033daf6387a14a50037faf63c26c1c5
  | 5, 2, 4 => 0x37fcaea48f1e85dff4faf63c690c160037fd3ebd8f19d50033dbf2bd8f1e850037fd3eb38f11350034fc32bd8c94a50037fd3ebd6086c5cf6bd8b2237a11660037faf63c59c985dff4faf5743b0d760037fd3ebd8c4e35dff4faf63c600c16dff4faf63c3b0bd60037fd3ebd8f19e50037fcf6bd8f19e50037faf63c6c81c5
  | 5, 2, 5 => 0x37fd3ebd8f19f50037faf63c7254a50036daf6237a13450037fc92bd8f1e850037fd3ebd8f09c500348af62c70d4a50037fd3ebd8f1b750034fcc23c7a04450037faf63c6c41c500348af62c7a11850037fd8ebd8f19e50034faf63c6280c50037fd3e3c7a10c50037fd3eaa8f1a250037faf63c6541c500330af63c7a01c5
  | 5, 2, 6 => 0xd3ef3af62c879e860037fc92bd8f1b550037fd3ebda3e3c50037fd3ebd8f17f50034faf63c6100c50034face9c8f14a5003758f1e85284c50037fd3ebd8f1bd50034fbcebd8d5e850037fd3ebd8f1b35cf6f3af63c88de86002bd8e1e85282150037fd3eb38f0dd50037fd16bd97a3c5dff3daf6568f1e860033dae63c7a0c15
  | 5, 2, 7 => 0xdfee4af63c7a0b760034faf63c6800c50037fd3ebd8f1a850034fab6357a13450034bab63c5288e50037fd3ebd8f18a50037fc931a879e850036daf68a88de850037fde2a48f1a050037fc86bd8f1e850033daf6387154a5dfebd8f1e8468b760034fcbabd8f1e8500348af62c7a0c150037fd3ebd8f1b550033daf6888e1e85
  | 5, 2, 8 => 0x37fd3ed88f1e850037fd3ed98f196500390cf6bd8f0e350037fd3ebd9757450033daca3c7a14a50036dbfebd88de850037fd3ebd969745d3ead8b21e7a1346dff6aaf63c7154a60037fd3ebd6786c50037fa92297154a500375b92bd8f1e850034faf63c6c00c50037fd3e447a04450034faf5e85287050037fd3e3c7a0d15
  | 5, 2, 9 => 0x39dcf6bd8f1af50033dbf6b98f1e8500348af62c7a14050037fd3ebd8f17a50037faf63c6001c50034bab63c7114a50034faf62d7a14a5dff4fb5ebd8f1c560037fd3ebd8f18450034bbcebd8f1e850039dcf6bd8f19150037fd3edeaf63250037fd3edcaf63c5
  | 6, 0, 0 => 0x37fc3e3c6614a071800dff4faf64e8f1e860037fd3ebd9c23c7a1800dff4faf5c85286c60037fd7ebd8f11a239800dff4faf68c8f1e86dff4faf63c7a14a1edc00dff4face3c7a14a60037fd3ebd8f1e8469b7fd3eaa8f1e8528c170034f8f1e852844031800dff4fcdebd8f1e860037faf63c7a0ad071800dff4faf63c7a03060037fd3e458f1e8111800dff4faf63c7a13f6
  | 6, 0, 1 => 0x37fd3ebd8f0cd2398000037fd3ebd8f1a050034faf63c7a127031800dff4faf63c7a13c60037fd3f0dbd2bd8f1800dff4f8f1e86bc4460037fd3ebd8f1c5601b7fcf6bd8f2237154a7dff4faf63c7a14330dc00dff4fbfe3c7a04460037fd3eb68f1e8529b7fd3ebd8f1e84d0b770037fd3ebd8f0ec209800e777fd3ebd8f19160037fd3ebd8f0ec219800e2f4faf63c4d08e6
  | 6, 0, 2 => 0xdb6bd88de8529400dff3db92bd8f1e860037fd3f1a99a1e7a1800dff41af63c7a14a60037fd3ebd8f19638d800dff4f8f1e82b4446dff4faf63c7a14a2d1c00dff4faf63c31c8e60037fd3ebd8f14a26d800d4ebd8f1c55280c60037fd3ebd8f1e8595800dff4faf56d2386c60037fd3ebd8d5c5529800dd74faf63c7a13460034fcc2ffaf63c7a1800dff4faf63c7a0ec6
  | 6, 0, 3 => 0x37fd3ebd7a1461b1800dfebd8f1f43041c6dff4faf62c879c5529c00d3ebd8f1e85b40c60037fd3ebd8f1cc529800dff4fbf6b98f1e860037fd3ebd8f1e8329b7fd3ebd8f1c5528c170037fd3ebd9423c7a1b7fcf6bd8f1c5528c170037fddaa48f1e8529800dff4faf63c7dcec60037fd3ebd8f191149b7fcf6a48f21e7a14a70037fd3ef6ace3c7a1800dff4fb92bd8f1e86
  | 6, 0, 4 => 0x36dd3ebd8f1e8469800dfebd8f1d25281c60037fd3ebd8f1f3529800dff4faf63c6610760037fd3ebd8f1e8405800dff4faf5e858c6c60037fd3ebd8a5e8469800dff488f1e85284460039ddff4faf63c6bd800dff4faf63c2382c60037fd3ec4af63c7a1800e674fab63c7a14a60037fd3ebd8f1e8369800dff4faf63c7154660038bd3ebd9fa3c7a1800dff4faf63c528636
  | 6, 0, 5 => 0x37faf63c7a15b071800dfebd7a1341b01c60037fd3ebd8f1cb529800dff4fb6abd8f1e860037fd3ebda0e3c7a1800db74faf63c7a0ec60037fd3ebd979e8381800dff4faf63c7a04f6dff4faf63c7f54a305c00dff4faf6297a0ec60037fd3ebda29e8179800dff4fbc23c7a1086dff3dc6abd8f1c5529c00dff4faf63c7a13660037faf63c7a14a06d800dff4faf6918f14a6
  | 6, 0, 6 => 0x37faf63c7a14a071b7fd3ebd8f1c5528d570037fd3f0daf54a1b1800dff4fc3ebd8f1916dff4faf68a8f1e82ddc00dff4faf6798f1e860037fd3e3c7494a111800dff4faf6327654a60037fd3ed9af63c7a1800dff6daf6237a14a60037fd3f1a879e8469b7fd3ebd9be3c7a0c170037fd3f1baf63c7a1800dff4fcdf1a879e860037faf63c71534071800dfebd8f14a2181c6
  | 6, 0, 7 => 0x37fd3ebd8cde8529800d3ebd8f1c65280c60037fd3e3c7a1610dd800d3ebd8f1c54680c60037fd3f1a879e83b1800d3ebd7a11a1b00c60037fd3eb38c9e8529800dff49af68a8f1e860037fd3ebd8c9e8469800d3ebdab67e8f1e8600375d3ebda2a3c7a1800dff4faf6517a05260037faf68a7a0fd071800dff4faf67d8f1e860037fdc2aa88de8529b7fd3ebda2a3c644c17
  | 6, 0, 8 => 0x37fd3ebd8c9e83b1800dff4f8f1c54d04460037fd3e3c52886111800dff4f7a1341b04460037fd3ebd8f1e857d800dff4faf63c85ce360037fd16bd8f14a239800de375a923c7a14a60037fd3ebd8f0c1239800dff4faf5743b06c60037fd3ebd8f1de3a5800dff4fb46bd8f1e860037fd3f13af5e8529800dff788f1e85284c60037fd3ebd8f1e81f9800dff4faf63c7a17e6
  | 6, 0, 9 => 0x37fd3ee5af63c7a1800dff4fb5abd8f1e860034fcc2bd8f1e8529800dff4fa29e83f4446dff4fbfebd8f1e82ddc00e474fc32bd8f14a60037fd3ebd8f2027a1800dff4faf59a5286c6dff4faf6638f21e7a1c00dff4f8f1e85284460034fbfe3c7a10a031800dff70af66f8f1e8600000dff4face3c3b14000034faf63c6440c50034faf63c714ec031800d3ebd7a0ec1b00c6
  | 6, 0, 10 => 0x37fd3ebd7594a1b1800e3f7fd3ebd8f1af6dff4faf623879e84d1c00dff4faf63c7a16a60037fd3ee3af63c7a1800dff4faf63c7a156600375d3effaf63c7a1800dff4faf63c7a94a60037fd62bd8f1e82ddb7fd3ebd8f1c53b0dd70037fd3ebd8f1e849d800dff4fbfed18f1e860037fd3ebd8f1e8565800dff4fc3ebd8f1af6dff4faf63c7a0c1179c00dff70af6237154a6
  | 6, 0, 11 => 0x37fd2ebd8f1c5529800dff4baf5e85286c60037fd3ebd8f1e8181800dff4faf63c6111a60036daf63c7a14a071b7fd3ebd8f1e8528c070037fd3ef08f1e8429800dff4faf67988de860037fd3ebda363c7a1b7fd3ebd8f1e8528b970037fd4ebd8f1c5529800dff62af63c7154a60037faf6297a14a071800dff4fad63c7a14a60037fd3ebd8f223609b7fd3f3daf6788f1e87
  | 6, 0, 12 => 0x37fd3ebd999e81b1800dfebd8f1c538c1c60037fd3ebd8f1e85b5800dfebda2a3c7141c60037faf68a7a06c071800dff4fb86bd8f1e860037fd3eb98f14a239b7fd9ebd8f1c5528c1700000d3ebd8f1af03177fd3ebda2a517a0c170037fd3ebd8f16d219800dff4faea3c7a14a60037fd3ec8af63c529800dff4faf6698f1e860037fd3ec28f1e8529800dff55af5e8528666
  | 6, 0, 13 => 0x37fdc34faf63c645800dfef3af63c7a01c60037fd3e3c7a0fe111800d3ebd9fe3c7a00c60037faf65e8f1e8071b7fd5f4faf63c7a14a70037fd3e297a14a111800dff4fab6357a14a60037fd3ebd8f1e83cd800dff4faf63c6440c60037fd3ebd8f12c239b7fd3effaf63c6bcc170037fde2e4af63c7a1800dfebd9ce3c7a01c6dff4faf63c7a14a34dc00dff4faf6668f1c56
  | 6, 0, 14 => 0x2bd7a14a1b01c031800dfebd8c9e85281c60037fd3ebd7854a1b1800dff4faf63c7a12d600399d3ef4ab63c7a1800e234faf63c7a13460037fd3ebd8f1d5529800e773daf63c7a0c160037fd3eaa8f1e8469b7fd3ebd8f1e83545e700386d3ebd8f1e82f1b4fcf6bd8f22c7a13470036dd3e3c7a14a111800dff4faf63c3049860037fd3e3c7a14a0fd800dff1a879e85281c6
  | 6, 0, 15 => 0x38edff4faf63c3b1800dff4faaa3c7a0ec60037fbfebd7a06c071800dff4faf63c50c8e60037fd3ef0af63c691800dff4f9ce3c7a04460034faf63c7a153031b7fd3ebd8f1e8458cd7dff4fab62c879e8529c00e533daf63c7a14a60037fd3e3c714e3111800dff4fbaebd8f1e860037fd3e8a8f1c5111800dff4faf63c374ad60037fd3e8a7a06c111800af63c7154a0700c6
  | 6, 1, 0 => 0x37fd3ebd8f1e80bd800dff4faf63c6bc0c60037fd3ebd92e3c7a1800dff43af63c7a14a60034faf63c7a151031800e574faf62c7154a6dff4faf63c7a0e8305c000037fd3ebd8f0a35d3f3dc5ebd8f1e8529c00dff4fbce3c7a04460037fd3e5e8f1e8111800dff4faae8a8f1e860037fd3eb28f1c5529800dff4faf6958f1e860037fbfebd8f1c5071800e474faf63c765346
  | 6, 1, 1 => 0x37fcf6bd8f1c5469800dff4faf5e84686c60034f8f1c552844031800dff4fcdebd8f1c560037fd3effaf6367a1800d3de85286c1100c60037fd3f37af5e81b1800dff4f8c9e85284460037fd3ebda2a3c20d800dff4fb1abd8f1e860033daf63c8e1e8529800dff4faf68a8f18060037faf63c660ec071800dff70d3ebd8f1af60037fd3ebd9fa3c239800dff4faf63c645806
  | 6, 1, 2 => 0x37fd3ebd8f1c54f18000034faf63c3c40c50037fd3ebd8f140239b7fd3ebd8f1e84d0d270037fd3eff8f1c5111800dff4fada3c7154a60037fd3eff7a06c111800dff4fad9e85286c60034faf63c7a13d031800dff4faf63c790eb60037fd3ebd8f1e8555800dff4faf63c7194a60037fd3eb38f1c5529800dff4fb7abd8f08e60037fd3ebd8f1c5469800dff4facde85286c6
  | 6, 1, 3 => 0x37fd3efbaf63c7a1800dff4fbfe3c7a10a6dff4faf63c6454a305c00dff4faf23c7a14a60037fd3ebd9e63c611800dfebd8f1e8334b760037fd3ebd8f1e81958000037fd3ebd8f1915dff4faf63c7a14a2ddc00dff4faf63c7a0bd60039dcf6b98f1e8529800dff4faf63c714ec60037fd3ebd8f191621800dff3daf63c714ec60037fd3ebd7a0ec1b1800dfef4af63c7a01c6
  | 6, 1, 4 => 0x37fd3ef9af63c239800dff4fb92bd8f1c560037fd3ebd8e9e8529800dff4fb92bd7a06c600000d2ead8f1e8529400dff4faf63c7a18260037fd3ebd8f198645800dff5eaf63c7a11a60037fd26bd8f1e8529800dff4f8f1983b044600375d3ebd8f1e8529800d7ebd8f1e84680c6dff4faf63c7a1341e1c00dff45af63c7a13460037fd3ebd94a3c7a1800dff4faf6797a0fd6
  | 6, 1, 5 => 0x37fd3ebd8f1e8599800e674fab5e85286c60037fd3ebd8f169219800dff4fcdebd881e860034faf63c7a0c7031b7fcf6bd8f2237a11670037fd3ebd8f1e84e9800dff4fbd23c7a04460037fd3ebd8f2113b1800dff4faf63c7d94a60037fd3ebd96e3c7a1800d3ebd8f1e83340c60037fd3eff97e3c7a1800dff4fbfeaf8f1e860037fdcabd9be3c7a1800dff4faf63c660e36
  | 6, 1, 6 => 0xdff4faf69d8b21e529c00dff4faf63c7a0ba60037fd3ebd8f1e84d5b7fd3ebd8f1af528c1700391d3ebda2a3c765b7fd3ebd8f1e84d0b17dff3daf6a48f1c5529c000037fd3ebd8f1af50037fd3ebd8f1e8535b7fd3ebda763c528c170037faaa3c7a14a071800dff4faf63c7a16960037fd3ebd8f14a0a1800dff4faf63c728c1600399d3ead8f1c5529800dff4faf63c7a1116
  | 6, 1, 7 => 0x375d3ebd8a5e8529800dff4faf67f8f1e860037faf63c7a0f6071800dff4fae63c7a1346dff4faf6828f1e8305c00dff4faf63c7a0be6dff4faf63c7a116305c00d3ebd8f1e80b00c60037fd3ebd8f1af661800d3ebd8f1e854c0560037fd3ebd8f1e8515800dff4faf63c3c40c60037fd3ebd8f1e8339800dff4faf63c858ec6dff4faf63c7a113305c00dff4faf6778f1e86
  | 6, 1, 8 => 0xdff4faf68a8f1e8349c00dff48af63c7a11860037faf5e85286c071800dff4faf6798f1c560037fdcb4faf63c645800dff4faf6797a06c6dff4faf63c7394a305c00e377fd3ebd8f19160037fd3ed9af63c715800dff4faf63c5b47f60037faf63c7a0bc071800dff4bab63c7a14a6dff48cf6bd8f1e8529c00dff4faf63c7414a60037fd3ebd8f2124d1b7fd3ebd8f21e715347
  | 6, 1, 9 => 0x37fd3ed1af5e81b1b7fd3ebda2a3c7a07870037fd16bda2a3c7a1800dff4faf63c5b08e60037fd3ebd8f1e8579800dff4faf63c7a15a60037fd3ebd8f14a139800dff48af63c70d4a60037fd3ebd8f1e854d800dff4fafe3c7a14a600391d3effaf63c765800d3ebd901e85280760037fd3ebd8f2073b1800dff4faf63c7a12060037fd3ebd8e1e4529800dfebd8f1c55281c6
  | 6, 1, 10 => 0x37fd3de85286c111b7fd3ebd8f1e8528c470037fd3f0faf632529800dff4fc661e7a14a600391dff4fb7abd8f1800dff78a923c7a0c160037fd3e3c7a0bc111800dff4faf63c7a0f460037fdb2a48f1e8529800dff4faf6367a14a60037fd3ebd8f1e8545800dff4faf4c12386c60037fd3ebd8f1f50b1800dff4faf63c8b19160037fd3ebd8f1af699800dff4fb46bd8f1c56
  | 6, 1, 11 => 0x37fd3ebd7a1271b18000037fd3ebd8f0f150037faf63c52898219800d16bd8f1e85280c60037fd3ebd8f14a221800dff4f8f1e85284560034faf63c7a0c1031800dff4faae3c7a14a6dff4fbfebd8f1e8349c00dff4faf63c7a13d60037fd3f01af63c7a1800dff67af63c7151a60037fd3ebd8f202715800dff4fab63c7854a60037fd3e3c7154a111800dff3d8f1c5528446
  | 6, 1, 12 => 0x37fd3ebd8e1e8519800dff5faf63c7a11a60037fd3ebd8f180529b7fcf6bd88e1e7a14a7dff4fbfebd8f1e81e1c00dff5baf63c7a11a60037fd16ffaf63c7a1b7fd3ebda2a3c7a0b170037faf66f8f1e8071800dff4fb023c7a14a60037fd9ebd8f1c53b1800dff4f8f08e110376dff4faf6387a14a305f7fd3ebd8f1e849cca70037fd3eddaf63c7a1800dff4faf63c715276
  | 6, 1, 13 => 0x37fd3ebd8f1e8169800cf6ada923c7a14a60037fd3ebd8f1e8335800dff4faf63c7fcec60037fd3eb9a2a3c7a1800dff4fb9ebd8f1e860037faf63c7d15d071b4fcf6bdab63c7a1167dff4faf63c7794a305c00dff4faf63c8b1af60038bd3ebd8f1e84d1800dff4faf63c7a11e60037fd3ebd89de8529800dfebda2a3c6441c60037fd3ebd8f14a20d800dff4faf6858f1e86
  | 6, 1, 14 => 0xdff4faf63c3b0dd2b5c00dff4fcc6bd8f1e860037fd3ebd8f1c3529b7fd3ef3af63c879e870037fd3e6f8f1e8111800dff4fc3e3c660c160037fd3ebd8f14a23d800dff4faf63c7a0c7600379d3effaf63c7a1800dff4faf63c7156d60037fd3ebd7a16d1b1800dff4faf63c7a1186dff4faf63c7a14a2fdf7fd3ebd8f21e714e370037fd3ebd8f20b7a1800dff4fb263c528846
  | 6, 1, 15 => 0x37faf63c7a05e071800dff4faf63c6444460034faf63c7a1342f1800dff4f8f1e81103460034fcf6f3af63c7a1800e3b4fab63c7a14a60034fae63c7a14a031800dff48af63c7a0c160037fd3ebd8f1a4529800dff4fbb6bd8f1e860037fd3e8a8f191111b7fd3effaf63c7a0b170037fd3ebd8f2147a1800dfe3c7a0c11101c60037fd3ebd8f1e8145800dff5fb92bd8f1e86
  | 6, 2, 0 => 0x353af63c7a14a025800d3ebd8f1c554c0c6dff4fcfebd8f1e8529c00d3ebd7a1531b00c60037fd3ebd8f191071800dff4faf63c7a0e26dff4faf63c7a0c10ddc00dff4fc5e1e7a14a60037fd3ebd8f1e845db7fd3ebd8f1e83b0d770037fd3effae63c7a1800d3ebd8f1e84b00c60037fd3ebd8f1e80b1800dff4fbfabd8f1e8600399d3e3c7a14a125800dff5aaf63c7a11a6
  | 6, 2, 1 => 0x37fd3ebd8f1e8679b7fd3ebd8f1e4528c1700391d3ebd8f1d9529800dff7ab92bd8f1e86e477fd3ebd8f0ec305f7fd3ebd8f1f4528c17dfebd8f1e8468cd2ddc00dff4f919e85283c6dff4faf63c7a11a2cdc00dff4faf63c41c8e60034fceabd8f1e8529800dff4faf63c6451a60037fd3f37af63c645b7fcf6bda8e3c7154a70037fd3ee8af63c239800d3ebd8f1342380c6
  | 6, 2, 2 => 0x37fd3ebda263c7a1800dff4faf6327a13d60037fd3ebd8f1e82bd800dff4faf63c824ec60037fd3ebd7151a1b1800dff4faf6a08f1e86dff4faf63c7a0ec2cdc00dff4faf63c644ec60034faf63c7a143031800dff4faf63c8448e60037fd3ebd8f1d2305800dff4faf63c7914660037fd3ec6af5e81b1800dff4faf63c5748e60037fd3ebd8f1e8409800dff4f8f1e8178446
  | 6, 2, 3 => 0x37fd3ebd7a06c195b7fd3ebd8f1c5528b7700000dff4faf5911b1400dff4faf63c6bc1c6dff4faf6357a14a305f7fd3f3daf65e8f1e870037fd3ebd8f1f0529800d3ebd9fa3c7a00c60037fd3ebd714ec1b1800dff4fb7abd8f17460037fd3e3c7a0440f5b7fd3ead8f21e7a134700395d3ebda762c529800dff4fb9abd8f1e860037fd3ebd8f1af111800dfeffaf63c6bc1c6
  | 6, 2, 4 => 0x375d3ebd7a14a1b1800dff4faf63c7a0d960037fd3ebd9da3c7a1800dff4fcdebd8f1af60037fd3ebd8f0c1219800dff678f1c55284460037fd3ebd8a1e8529800d3edeaf63c7a00c60037fd3eff8f1c5429800dff4faf69d8f11a60037fd3eff7a10a1b1800dff4faf63c86cdd60034faf63c7a14a039b7fd3ebd8f1e8528d27dff4fcf71a879e8529c00dff64af63c7154a6
  | 6, 2, 5 => 0x37fd3ebd97a3c661800dff67af63c7152760037fd3ebda763c3b1800dff4fbfe3c6bc446dff4fcf6bd8f1d4529c00dfebd8f1f44d01c6dff4faf63c7a14a1e1c00e034faf63c7a14a60034faf63c7a140031800dff45af63c7a14a60037fd3ebd8f1e8305800dff4faf63c7a10f60037fd3ebd8f1f2529800dd74faf63c7154a600000cf6b98f1e8529400dff4faf63c6bd1a6
  | 6, 2, 6 => 0x37fd3eb3a7e3c529800dff4faf63c81c8e60037fd3ebd8f1ce469800d3ef9af63c7a00c60037fd9abd8f1c5529800dfebd8f1c55281860037fd3f0c8f198529800dff24c6abd8f1e860037fd3ebd93e3c7a1800dfebd8f1e83a01c6dff4faf63c7a146305c00dff4faf69a8f14a60039dcf6bd8f14a239b7fd3edeaf63c7a0dd70033daf63c7a14a001800dff4faf63c6bcec6
  | 6, 2, 7 => 0x37fd3ebd8f21e5f9b7fd3ebd8f1e8528b170037fd3ebd8f1ce3b1800dbf3daf63c7a14a6dff4fcf6bd8f1983b1c00dff4faf63c4c48e60037fd3ebd8f1e85e1800dff4faf63c7492c60034faf68a8f08e0318000037fd3ebd6bc6c50037fd3ef2af63c7a1800de74faf63c7a14a60037fd3ebd8f0ec2b5800dff4fb92bd8f1af60034faf63c7654a00d800d3ebd8f1e83c80c6
  | 6, 2, 8 => 0x37fd3ebd8a5e8305800dff4fae63c7a14a60037fd22bd8f1e8501800dff3dae63c7a14a6dfebd8f1e8468c12ddc00dff4fbe63c7a10960037fd3ebd8f20a3b180000348af62c7a14a50037fd3ebd8d1e8529800dfebd8f1915281c60037fd3ebd9463c239800dff4faf67f8f1c560037fd3ebd9fde81b1b4faf6ad8f22c7a13470037fd3e3c7a0e81118000037fd3ebd979745
  | 6, 2, 9 => 0x37fd3ebd9363c7a18000037fd3ebd8f1aa50034fbfebd8f08e031b7fcf6bda923c7a11670037fd3ebda7d74469800dff4faf63c7a12c60037faf5c55286c071800dff4faf63c2dc8e60036dd3ebd8f1e8305b7fd3f0daf63c528c170037fd3ebd8f1ef529800dff4faf63c8494a600391d3ebd8c9d9529b7fcf6bd8f21e7154a70037fd3ebd8f1e8489800dff4faf63c7a0ea6
  | 6, 2, 10 => 0x37fd3e3c6454a111800e574faf62c7794a60037fd3ebda09e83f1800dfebd8f1e81481c60037fd3ebd8e1e8469800dff4faf6578f1e8600391dff4faf63c41db7fd3ebda2a3c7a0bc70037fd3ebd8f134239800dff4faf63c7454a60037fd3ebd8f1e8325800dff4faf63c7155360037fd3abd8f1e8529800dff4faf5e854c6c60037fd3ebd8f14a22d800dff4faf63c7a1196
  | 6, 2, 11 => 0xdff4faf63c7a11a335c00dff4fada3c7794a60037fd3dc55286c111800dff4faf63c7a14360037faf63c7a113071800dff4faf6387a0ec60037faf63c6bd4a071800dff4fb7a3c879e860037fd3f1a879e8305800dff4faf63c7791a60037faf63c7d14a055800dfebda2a3c7d01c60037faf69d8f14a071800dff4faf69f5d0ec60037fd3ea88f1e8529b7fd3ebd8f1743b0c17
  | 6, 2, 12 => 0x37fd22bd8b1e8529800dff4fc5a1e7a14a60037fd2ebd8d5e8529800dfebd8f11a2381c60037fd3e3c7a052111800e6b4fbcebd8f1e860034faf63c714c1031800dff45af6327a14a60034faf5e83046c031800dff4faf63c778ec60037fd3ebd8c9e8305800dfebda0a3c7a01c60037fd3ebd8f1c54f5800dfebd8f1e84581c60037fd3ebd7a13d1b1800dff4fbc2bd8f08e6
  | 6, 2, 13 => 0x37fd3e3c6bd4a111800dff5faf5e84686c60037bd3ebd8f1e8529800dff4faf63c7a0df60037faf63c7394a071800dff4faf63c7a54a60037fd3edeaf63c7a1800dff4faf63c7a0226002bd8f1f45281c031800dff4fa763c528446dff4faf63c7a14a30df7fd3ebd8f1d6528c170037fd3effaf63c75d800dff4fbbabd8f1e860037fd3ebd9fa3c7a1b7fd3effaf63c7a0bc7
  | 6, 2, 14 => 0x37fd3e3c7a116111800dff4faf63c7814a60037fd3ebd8f1e8501800dff4faf63c7a06160037fbfebd8f1f4071800db74faf63c7a12c60038bd3ebd8f1c54d1b7fd2ebd8f1e8528c170037fd3e3c7a113111800e2f4faf5e84d06c60037fd3ebd8f0ec1e1800dff4faf63c7a130600000dff45af63c3b1400dfebd8f0ec2381c60037fd3ebd8f9e8529800dff5faf63c7151a6
  | 6, 2, 15 => 0x38cdff4faf63c3b1800dff4faf63c714c760037fd3ebd8f134261800dff4faf5e831c6c60037fd3ebd8f14a255800dff4faf63c7a14460037fd3ebd8f1f9529800db6bd8f2237a14a60037fd3eeaaf63c7a1b7fd3ebd99a3c7a0c170037fd3e3c4688e111800dff4fa0a3c7a04460034f8f1e811037031800dff4faf63c714cd60037fd3ebd7a0cd1b1800dff4faf6317a14a6
  | 6, 3, 0 => 0x37fd3ebd8f191239b7fd3ebd8f1e85287c70037fd3e3c3b08e111800dff4faf63c7a0f260037fd3ebd96a3c7a1800e773daf63c7a13460037fd3ebd8f1e4469800dff4faf64a8f1e860037fd3ef9af63c7a1800dff4f8f1ce52844600391dff4face3c3b1800dff4faf63c7d11a60037fd3ebd8f1eb529800dff4fb4ebd8f1e86dff4faf6668b21e7a1c00dff4faf6357854a6
  | 6, 3, 1 => 0x37fd3ebd8f1e43b1800dff4faf6688f1e860037fd3ebd9763c7a1800dff4faf63c7a18a6dff4faf63c7854a305c00dff4faf63c7d0ec60037fd3ebd8f1e84ed800dfebd7a06c1781c60037faf69f5d14a071800ddf3daf63c7a14a600000dff4faf63c705400dff4faf63c7a08160037fd3ebd8f0e3239800dff4faf63c7a10660037fd3ebda2a3c239800dff4daf63c7a14a6
  | 6, 3, 2 => 0x38ad3ebd8f1e84d1800d3ebd8f21b3b00c60037fd3ebd8d5e8469800e474faf63c5289360037faf63c7154a045b7fd3ebd8f1e83b0d870037fd3e3c7a14a109800dff4faf63c714e260037fd3ebd8f191429800dff4faf62b7a14a60037fd3ebd9be3c601b7fcf6bd8f2237a11a70037faf6387a14a071800dff78a923c5288e60037fd3ebd8f1c50b1800dff4faf5e81b02c6
  | 6, 3, 3 => 0x37fd3e9f5d14a111800dff4fbc2a48f1e860037fd3ebd8f1c5679800dff4faf63c7a03960037fd3ebd97e3c645800dff4faf6758f1e8600391d3ebd7654a1b18000037fd3ede8f19850037fd3ebda2a3c77d800dff4fbf6bd8f1e860034faf63c5288e031800dfebd8f1de5281c60037faf63c7a0dd071800dff4f8f1765284460037fd1abd8f1e8529800dff78ba2a48f1e86
  | 6, 3, 4 => 0x37fdb2bd88de8529b7fd3ebd7a14a3f4b170037fd3e387a14a111800dff4fbbebd8f1e860037fd3ebd8f14a245800dff4faf63c5d10760034fba2bd8f1e8031b7fd3eb38f1e8528c17dff4faf63c7a11a305c00dff4faf63c6bc8e6dff4fcdebd8f1e8305c00dff4faf6357a0ec60037fd3effaf63c239800dff4faaa3c7a0c160037fd974faf63c3b1800dff4f7a06c178446
  | 6, 3, 5 => 0x37fd3ebd8f17e529800dff4fc363c6614a60037fd3e3c7794a111800dff4fbe2b68f1e860037fd3e3c7a0dd111800dff4faf63c2b48e6dff4faf63c7a0ec305f7fd3ed18f1e8528b37dff4faf63c7a14a2edc00dfebd8f1e85281e60037fd3e3c7a0f7111b7fd3ebd8f1e83b0d97dff4fada3c7a14a305c00d3ebd8f1e841c0c6dff4faf62c879e8469c00dff4faf6958f1af6
  | 6, 3, 6 => 0x399d3ead8d5e8529b7fd3ee4af63c7a0c170037fd3ebda2a3c261800dff4faf63c7a16c60037fd3e3c7a0440d5800dff4faf63c5289660037fd3ebd8f1e82d1b7fd3ebd8b21e7a0ec700000dff4faf63c26d400e2f4fbcebd8f1e860037fd3ebd8f1c7529b7fd3ebd8f1c5528d270034faf63c845e8031800d3ebd8f1e85740c60037fd3eb88f1e8529800dff4faf63c6bd0a6
  | 6, 3, 7 => 0x37fd22bd8f14a239800e773daf68a8f1e86dff4faf63c7154a1e1c00dff45af63c7154a60037f8f14a23844071800dff4faf63c714c160037fd3ebd8f1c543d800dff45af5e85286c60037fcf6bd8f1c5305800dff4faf5e83046c60037fd3ebd8f1e8581800dfebd8f1e80dc1c6dff4faf63c7a131321c00dff4faf63c75d4a60037fd3ebd8f0e3261800dff4faf632528ec6
  | 6, 3, 8 => 0x37fd3eaa8f1e84b1800dff4faf6618f1e860034faf63c52898031800dff4fc36b38f14a6dff4faf63c7a11a355c00dff4fc36bd8f11a60037fd3ebd979743b1800dff4faf63c7a12860037fd3eff8f1af429800dfebd8f1e45281c60037fd3ebd8f1e8491800dff4faf63c7a18460037fd3ebd9d23c7a1800e477faf63c3b01c60037faf63c7d14a071b7fd3ebdab63c715347
  | 6, 3, 9 => 0x37fd3e3c7d14a111800d3f17af63c7a13460037fd3ebd8f1e815d800dff4fc3e3c528a160037fd3ecdaf63c7a1b7fd3ebd8f1c5528b17dff4faf63c7a0ec355c00dff4fc36bd8f0ec60037fd3eb08f1e852980000375a923c7a14a50037fde2a48f1e84c5800dff4faf63c7f4c160037fd3effaf63c261800dfe3c7a15d1101c60037fd3e3c7a0440dd800dff4fc3e3c845986
  | 6, 3, 10 => 0x37fd3eb97a14a1b1800d3ebd8f1e84c40c60034faf63c3b00c019800e5b7fd3ebd8f19160037faf63c7a14a065800d3ebd8f1533c40c600391dff4faf63c38d800dfebd8f16d2381c60037fd66bd8f1e838d800dff4f8f1e45284460034faf63c81de8031800e477fd3ebd8f19160039dcf6ffaf63c7a1800dff4faf69f528aa60037faf6357a14a071800e477fd3e3c3b0446
  | 6, 3, 11 => 0x399d3f0dab63c529800dff4faf5342386c60037faf63c7a146071800d3ebd9463c7a00c60037fd3ebd7e94a189800dff4faf69d9fe3c60037fd3ebd8f1e8681800dff4faf63c7152c60037fd3ebd7a12c1b1800dff70af6237a11a6dff4faf6798f1e8305c00dff4faf63c7a110600395d3ebd7a14a1c5800dff4baf63c7854a60037fd3eb98f1c5529800dff5faf63c7a0cd6
  | 6, 3, 12 => 0xdff4f8f1e85290a2cdc00dfebd88de85280f60037fd3ebda28fd239800dff4baf63c7a11a6dff4faf63c7a14a2c9c00e477fd3ebd8f1af60034faf63c7a0b7031800d3ebd8f1e84d00460037fd3ebd8f14a239800dff70af6237a0ec60037fd3ebd8f1e84ad800dff4f8f16d2384460037fde2a48f1e84d1800dff4faf63c86cec60037fd3ebd8f1d6469800dff4f8d5e8528446
  | 6, 3, 13 => 0x37fd3ebd8f1983a1800dff4faf63c7a03360037fd2ebd8f1e83b1800dff4f8f1e85184460037fd3ebd8f1e841db7fd3ebd8f1c5468cd700000d3f30af63c7a1400dff4faf63c7d0f360037fdd6a48f1e8529800dff4faf63c7a0c560037fd3ebd8f1c550d800dff4faf5e850c6c60037fd3ee8af63c7a1800d3ebd8f1e84d00c60037fd3ebd8f1d63b1800dff4faf63c5288c6
  | 6, 3, 14 => 0x37fd3edeaf5e81b1800dff4faf63c7a0b960037fd3ebd8f2117a1b7fd3ebd8f1e84d0dd70037fd3ebd8f1e8575800dff4cbfebd8f1e860037fd3ebd9fa3c715800dff4faf63c7a02a60037fd3ebd9f9e81b1800d3ebd8f1e846c0c60037fd3ebd8f138239800dff4faf63c77d4a60037fd3ebd9f23c7a1b7fd3ebd8f1e849cc17dff4fbfed18f1e8305c00dff4faf63c7994a6
  | 6, 3, 15 => 0x390cf6bd8f1e8529800dff67af63c714c160037fd3ebd8f1c5501800d3ebd8f1e85400c60037fd3ebd7a1401b1800af63c7a11a0700c60037fd3ebd8dde8529800dff4faf63c7851a600399dff4faf63c645800dff4fcdebd8f1c160034fbc2bd8f1e8031800dff4faf67a8f1e860037fd3ebd8f1e8301800dff4faf63c714df60037fc36bd8f14a071800dff4fb7abd8f1c56
  | 6, 4, 0 => 0x37f8f1e84d044071800dff4f8f1e85284360037fd3ebd7e54a1b1800dff4faf63c6094a6dff4faf63c7a16d305c00dff4faf63c7a0d360037faf63c5d0ec071800dff4faf5e852867600399d2ead8f1e8529800e474faf63c764e860037fd3ebd8f1e8151800dff4fbeabd8f1e860037fd3ebd8a54a239800dff4fc3e3c6613460037fd3ebd8f1e839d800dff4faf6317154a6
  | 6, 4, 1 => 0x37fd3ebd8f14a261800dff3daf63c5289860037fd3ebd9523c7a1800dff4fbe6bd8f1c560037fd3f0d8f14a111800dff4faf63c7a03260037fd3ef9af5e81b1800dff4face3c7654a600395d3ebd8b1e8469800dff4faf63c5a08e60037fd3ebd8f1e80ad800dff48af63c7a1346002bd8f1e83b01c031800dff4faf63c784ec60036dd3ebd8f14a239800dff6caf63c7154a6
  | 6, 4, 2 => 0xdff4faf63c7a11a1edc00dff4faf67c8a5e860037fde2a4a2a3c7a1800dff4faf6738f08e60039dcf6bd8f1e8529800dff4face3c7a11a600393d3ebd8b1e8529800d3e3c7a11a1100c60037fd3ebd8f1e8571800dff4faf6538f1e8600395d3eb68b1e8529800dff4faf68a2386c60037fd3e3c7a0440d9800dff4fcc2bd8f1e860037faf63c7a158071b7fd3ebd8f1c55287c7
  | 6, 4, 3 => 0x37fd3ebd8f1533c5800d3e3c7a0ec1100c60037fd3ebd8f17438d800dff4faf63c81de860037fd3ebd8f1c4529800dfebd8f1d65281c60037fd3f1a8794a239b7fd3f3daf6828f1e870037fd3eb68f1e8469800dff4faf63c6457460037fd3e3c5d0ec111800dff4fbcebd8f08e600399dff4faf63c6bd800dff4faf65e8f08e60037fd3ede8f1983b1800e574faf62c7a0ec6
  | 6, 4, 4 => 0x34faf54a2386c031800dfebd8f1c55288660037fd3ebd8c94a239800dff4faf63c6611360037fd3ebd8f1e8455800dff4faf63c7a13160037fd3ebd8f0ec019800d3ebd8f1e838c0c60037fd3ebd8f167239800d3ebda2a3c7a00c60034fcf6bd8e1e8529800e3b4faf63c7654a60037fd3eb38f1e83b1800e674fab63c7854a60034faf63c7a191031800dff5faf63c7391a6
  | 6, 4, 5 => 0x37fd3edbaf63c7a1800dff4f8f1d65284460037fde2ffa923c7a1b7fd3ebd8f1e838cdd7dff4faf63c7151a305c00dfebd99a3c7a01c60037fd3ebd9463c7a1800dff4fbfebd2386c60037fd3ebd8f1af0b1800de2a48f1e85280c60037fdc2237a14a111800cf6bdab63c7154a60037fd3ebd8f223645800dff4faf66e8f1e860037fd3ebd8f1d24d1800dff4fada3c7a0ec6
  | 6, 4, 6 => 0x34fbfebd8f1e8031800dff4faf63c5c8e360037fd3ebd8f1e82b9800dff4faf63c644c160037fd3effaf63c679800dff4faf6788f1e860037fd2e3c7a14a111b7fd3ebd8f1c53b0c170037fd3ebd8f134219800dff4faf63c7a0b760037fd3f0b8f196529800dff4faf63c6bd7460037fd3f36af63c7a1b7fd3ea48f21e7a0ec700399d3ead8f1e8469b4fcf6bd8f22c7a1167
  | 6, 4, 7 => 0x37fa2a3c7a044071800e674fab63c7a0ec6dd74faf63c7a14a305c00dff4faa63c7a14a6dff4faf63c7a134211c00dfebd8f1e15281c6dff3daf6a48f1e8469c00dff4faee3c7a14a60037fd3ebd8f1e84d1800dff4faf63c7a12360037fd3ebd9ce3c609800d3ebd8f1e86bc0c6dff4fbfe3c7a10a305c00dfebd8f1e85281a60037fd3f0fa2a3c661800dff4faf63c6bd9e6
  | 6, 4, 8 => 0x37fd3ebd8f1e846d800dff4faf63c7a14260034faf63c7a0ad031800dff4faf6a48f1a060037fd3ebd8a5e84c5800dff4faf63c88daf60037fd3ebd714c11b1800d3ebd8b1e85280260037fd3ebd8f1e847d800dff48af68a8f1e860037fd3ef4af63c239800dff4caf63c7a14a6dff6ad3ebd8f1e8529c00dff4f99a3c7a04460037fd3ebd8f1cd4d1800dff4fa92297a14a6
  | 6, 4, 9 => 0x37fd3ebd8f0ec2a9b7fd3f3daf63c7794a70037fd3ebd8f2107a1800dff4fbc2bd8f1e860037fd3ebd8f1ca529b7fcf6bdab63c7154a70037fd3ebd8f1f1529800d3f0f8f1985280c60037fd3f25af63c7a1800dff4fc6abd8f19160037fc4abd8f1c5529800dff4faf63c748e6600395af62c7a14a071800dfebd7d14a1b01c6dff4fd2ebd8f1e84d1c00dff4faf6848f1e86
  | 6, 4, 10 => 0x37fd3e3c714440dd800dff4f7a06c1103760037fd3effaf63c7d5800d22bd8f1e85280c60037fd3ebd8f1af305800dfebda323c7a01c60037fd3f0fbfe3c661800dff4faf63c7a15060037faf63c7a11a049800dfeb38f1e85281c60037faf63c7a11a0718008f1e8528440700c60037fcdebd8f1e8071800dff4f8f1e15284460037fd3ebda763c305800d3ead8f1e8528016
  | 6, 4, 11 => 0x37fd3ebd8a5e84d1800dff4faaa3c5288e60037fd3ebd8f198375800e574f8b1e852844600385dff4faf63c3b1b7fd3ebd8f1983b0a170037fd3ebda2a3c749800dfebd8f1e83b01c60037fd3ebd8f1e828d800dff48bfebd8f1e860037fd3ebd98e3c7a1800dff4faf63c6bd7160037fbfe3c7a044071800dfeb68f1e85281c60037fd3ecbaf63c7a1800dff4faf63c3b0a16
  | 6, 4, 12 => 0x37fd3ebd8f1e8439800dff4fc6abd8f1af60037fd3ebd8f1ce305800dff4f8f1e84684460037fb92bd8f1e8071800dff4faf63c7a03160037fd3f378f1e8111800dff4faf63c7a02d6dff4fb7abd8f1e8239c00dff4faf63c7b94a6dff4faf67f8b21e7a1c00db74faf63c7a13460037fd9ebd8f14a261b7fd3ebd8f1e8528c870037fd3ebd8f1e8399b7fd3ebd9fe3c7a0c17
  | 6, 4, 13 => 0x37fd3ee8af63c681800dff4faf63c7a19160037fd3e3c7a0ec111800dff4fbb2bd8f1e86dff4faf63c7a153305c00d3ebd8f1d25280c60037fd3ebd8f18a4d1800dff4faf68a8f08660034faf63c7a0f1031800d3f37cc2bd8f1e860037faf63c7a14a07d800dff24af68a8f1e860037fd3ebd8f1913f5b7fd3ef4af63c7a02e700391dff4faf65e8f1800dff45af69f8f14a6
  | 6, 4, 14 => 0x37faf63c7cd4a071800e437fd3ebd8f0ec60037fd3ebd5288e1b1800dfebd8f1e85741460037fd3ef9ab63c7a1800dff4fc6a1e7a13460037fd3effaf63c749b4fcf6bd8b21e7a14a7dff4fb3ebd8f1e8529c00dff4faf61b3b06c60037fd3ef5af63c7a1800dff4faf63c7a0e360037fd3ebda2a3c7a1800dff4faf63c2f08e600399ab63c7a14a071800dff4fc36bd8f1116
  | 6, 4, 15 => 0xdff47af63c879e8529c00e134faf5e85286860037fd3ebd9fa3c645800dff4fba2bd8f1c560034faf63c71534031800d3ebd8f14a2180c60037fd3ee8af5e81b1800d3ebd7a1341b00c60037fd3ebd8c9e84d1b7fd3ebd945e8528b170037fd3e3c7dcec111800dff4faf63c831e860037fd3ebd8f1e8311800dff78a923c7a14a60037fd3ee48f1e8111800dff4fc7abd8f1e86
  | 6, 5, 0 => 0x37fd3eb48f1e8529800dff4faf6387a0c160037fd3f33af63c7a1800dff4fbfebd8f08660034faf63c7a14a031800dff4faf6858d5e8600375d3ebd8f1d6529800dff4faf63c6bcfd60037fd3ebd8f1c541d800dff4faf63c6794a60037fd3ebd7a1071b1b7fd3ebd8f1e84f4c170037fd3ebd9163c7a1800dff4faf69f5d0c160037fc92ffaf63c7a1800dff4faf6a18f1e86
  | 6, 5, 1 => 0x37faf6798f1e8071800dff4faf6988f14a60037fd3ebd8f1e81418000037fd3ebd8f18050037fd3ebd8f211715800dff4faf6117a06c60037fd3ebd8f1e86bd800dff4faf63c7155d60037fd3ebd7a15d1b1800dff4fbfebd8f1e860037fd3ebd8f14a225800dff4faf63c7a15760037fd3f24af63c7a1800e76bd8f1e8528216dff4fcf6bd8d5e8529c00d3ebda29e83f40c6
  | 6, 5, 2 => 0x37fd3ebd8bde8529800dff4faf68a8a5e8600383d3e3c7a14a101800dff4faf63c658ec60037fd3ebd8f1911b1800dff4faf63c84cec6e2f4faf63c7a134305c00dff4faf63c5c0ec60037fd3ebd8f1de305800dff4f8f1e84d844600375d3ebd8f1e84b9b7fd7ebd8f1e8468c1700396d3ebd9fa3c7a1800d3ebd8f1e85480c60037fd3ebd9c63c7a1800dff4faf63c83de86
  | 6, 5, 3 => 0x37fd3edeaf63c6bd800dff4fc3e3c6614a60037fde2a48a5e8529800dfebd8f0c12381c600392dff4faf63c3b1800db74faf68a8f1e860037fd3ebd8f20d7a1800dff4faf63c7a08060037fb46bd8f1e8071800dff4faf63c7a0bf600390cf6bd8f1c5529800dff4faf66f8f08e60037fd3f35af63c7a1800dff4faf5e85286b60037fd3ebd5d14a135800dff4faf63c7a0ad6
  | 6, 5, 4 => 0x37faf63c7a159071800e773daf63c7154a60039dcf6bd7a14a1b1800dff4fae6387a14a6d3ebd8f1e84d0c12f1c00d3ebd8a5e85280c6dff4faf63c7a0d20ddc00dff48af63c7a14a600000dff4faf63c691400dff4faf54a2606c60037fd3ebd9ee3c7a1800dfe3c7a14a1101c60037fd3e798f1e8111800dff4faf69b5d14a60037fd3ebd8f1e8531800dff4faf63c7d54a6
  | 6, 5, 5 => 0x34faf68a7a06c031800dff4faf68a8c9e86dff4faf63c7a11a2ddc00dff4faf6558f1e860036dd3effaf63c7a1800dff4faf63c81dc560037fd3ebd8f21a3a1800dff4faf6077a06c60037fd3ebd8f1af1b1800dff4f8f0c1238446dff4fd1ebd8f1e8529c00dff4fbfebd8a5e860037fd3ed18f1e8111800dfebd8f1e849c1c60037fd3f1aa2a1e7a1800dff4faf69c5d14a6
  | 6, 5, 6 => 0x37fd3ecaaf63c7a1b91d3ebd8f1d9528c170037fd3ebd8f1e4305800dff4faaa3c7a134600390d3ebd8f1c2529800d3ebd9ce3c7a00c60037fd3ebd97a3c5d1800e477fd16bd8f0ec60037fd3f0face3c529800dfebda926f8f1e860037fd3ebd8f1f4305800dff4faf63c7153160034faf63c714e3031800dff4faf5e84c46c60037fd3ebd8f08e179800d3ebda2a3c7140c6
  | 6, 5, 7 => 0x37fd3e3c7a127111b7fd3ebd8f1e85287770037fd3ebd945e81b1b7fd3ebd8f1e83b0b770037fd3ebd8f1e83c5800dff6baf63c7a14a600348af63c8b1e8529800d3f1a879e85280c60037fd3ebda6d72529800dff4faf63c5ac8e60037fd3ebd8f1e8159800d3ef3af63c7a00c60034faf65e8f1e8031800dd74faf63c7a11a60037fd3ebd8f1e816d800dff4fbfe3c829e86
  | 6, 5, 8 => 0x37fd3ebd8d5e8305800dff4faf5e82dc6c6dff4faf65e8f1e8375f7fd3f3dc563c7a14a70034faf6327a14a031800dff4fbc6bd8f1e860037faf63c7a0f3071b7fd3ebd8f1e8528d07dff4fcf6bd8f1743b1c00dd74faf63c7a0ec60037fd3f1abfe1e7a1800dff59af63c7154a60037fd3ebda1a3c7a1800dfebd8f1e85b41c60037fd3ebd9463c715800dff4faf63c7494a6
  | 6, 5, 9 => 0x37fd3ebd8f1c54d1800dff4faf63c5288660037fd3ebd8f1e856d800dff3daf63c7153460037fd3ebd7a1341b1800dff4fade8a8f1e860037fd3ebd8f2206bd800dff4faf68a7a0d560034fbfebd8f1c5031800d3effaf5e81b00c60037fd3effaf6327a1800dff4fc2e3c6614a60037fd3ebd8f2173b1800dff24af63c7a14a6dff4faf63c7a14a04dc00dff4faf63c714b76
  | 6, 5, 10 => 0x37fdc2bd7a14a1d1800dff4faf64c8f1e860037fd3ebd8f1cd529800dff6eaf6237a14a60034faf63c660ec031800dff4faf5e847c6c6dff45af63c7a14a305c00af63c7a1530700c60037fd3f1a7a14a1d9800dff4faf63c7a14a60037fd02bd8f1c5529800dff4f8f1e85b44460037faf63c7a14a075800e574faf67f8b1e860037fd3ec77a14a191800dff4faf6828b1e86
  | 6, 5, 11 => 0x37faf5e84686c071800d3ef4af63c7a00c60037fd46bd8f1e8529800dff4faf63c7b54a60037fd3ebd9963c7a1800dff4faf63c779406dff4bcf6bd8f1e8529c00dff4fbc2bd8f1c560037fd3ef0af5e81b1800dff4fbfe3c7a0d260037fd3ebd8f1e8549800dff4faf6648f1e860037fd3ebda923c645800dff4fc22bd8f14a60037fd3eb98f1e4529800dff4faf68a7a0fd6
  | 6, 5, 12 => 0x37faf5e83b06c071800dcf4faf63c7a14a60037fd3eaaa2a3c7a1800dff4fbfea68f1e860037fd3f05af63c7a1800dff4fbb2aa8f1e860037fd3ef6af63c7a1800d3e3c7a1531100c60037fd3ebd8f0e8239800dff77a923c7a14a60037fd42bd8f1e8529800dff4faf63c7a13860036dd3ebd8f1d2529b7fd3ebd8f0ec304ad70037faf63c7151a071b7fd3ebd8f1983b0dd7
  | 6, 5, 13 => 0x37fd3ebd8f14a251800dff4f8f1c54684460037fd3f0daf63c305800dff4f7a11a1b04460037fd3ebd8f1e83f9b7fd3ebdab63c7a11670037fd3ebd8a5e8529800dff4faf6a48f1af6dff4fae63c7a14a305c00dd6bd8f1e85281c6dfebd8f1e85291a2ddc00dff4faf63c7a03860037fbfe3c7a10a071800dff4fccabd8f1e8600000dfebd8f191071400dfebd8f1c53b01c6
  | 6, 5, 14 => 0x37fd3ebd8f1c5645800dff4faf5e86446c60037fd3e3c714ec111800dff4faf63c7a12f60037fd3de83b06c111800dff4faf63c7a14760037fd5abd8f14a219800d3eaa8f1e85280c60037fd3ebd8f1e85a1800dff4faf63c7a05c6dff4faf63c7a12c305c00dff4face3c7a13d60037fd3ebda2a3c74d800dff4fae63c7a14660036dd3ebd8f1e8529b7fd3f3daf63c7854a7
  | 6, 5, 15 => 0x37fd3f3797e3c7a1800dff4faf63c5bc9860037fd3ebd9ce3c7a1800dff4faf63c714e360037fd3ebd9823c7a1800dff4fbfeaa8f1e860037fcf6bd8f1c538d800dff4faf5e838c6c60037fd3ebd8f18a529800dff4faf68a8f1c560037fd3ebd8d5e850d800dff3daf68a8f1c560037fd3ebda29e81b18000037fd3e3c6444450037fd3ebd8b1de529800dff4fb7a3c7a0e16
  | 6, 6, 0 => 0x33daf62c88de8529800dff4faf63c7a16760037fdc2bd88de8305800d3ebd8f1e82f00c60037fd3e3c7d94a111b7fd3ebd8f1e850cc170037fd3ebd8f08e149800dfebd8f1e84d41c60037fd3ebd8f20c715800dff78a923c7154a60037fd3f1a879e8529800dff78a91e85286c60037fd3ef3af63c7a18000037faf63c6bc1c50037fd3ebd97a3c7a1800dd74f8f1e8528446
  | 6, 6, 1 => 0xdff4fc5ebd8f1c5529c00dff4faf63c7a0c36dff4faf67e8f1e8305c00dff4fcaebd8f1e860037fd3ebd8f1d6305800dff4faf63c7a13760037fd3ebd8f1e840d800dff4faf63c7514a60034faf63c7154a031800cf6bd8f1c55280c60034faf5e85286c031800dff4faf6327a14a60037faf67f8f1e8071b7fd3f3dada3c7a14a70037fd3ebd8f1e8671b7fd3ebd88e1e7a0ec7
  | 6, 6, 2 => 0x37fd3ebd8f14a0ed800e1f4faf63c7a13460037fd9ebd8f1c54d1800dff4faf6397a14a60037fd3ebd8f116239800dff4faf63c6911a600000dff4f8f1af111400dff4fafa3c7a14a60037fd3effaf62a7a1b7fd3edeaf63c7a0c170037fd3ebd8f1c56bd800dff4faf5e86bc6c60037fd3effaf63c715800dff3dbfebd8f1c560037fd3effaf5e81b1800dff4faf63c44c8e6
  | 6, 6, 3 => 0xdff4faf63c7a12c325c00dff4faf63c714ad60037fd3ebd8f1983b1800dff4faf5e82b46c60037faf63c7a15a071800dff4faf63c858e36dff4faf63c7a140305c00dfebd8f1e854c1c60037fd3ebd8f1fb7a1800dff4faf65e7a17460037fd3ebda2a207a1800dff4faf63c3b08460034fbcebd8f22c7a1800db74faf6237a14a60037fd3ebda0a3c239800dff4baf63c7a0c16
  | 6, 6, 4 => 0x37f8f1c552844071800dff4faf6808f1e860037f7a14a1b044071800dff4fb3abd8f1e8600391d3eb38f1d9529800e474faf63c7651a60037fd3ef4af63c7a1b7fd3ef9af63c7a0c170037fd3ebda2a3c7e1800e334faf63c7654a60037fd3eb78f1e8529800dff4faf63c845af60037fd3f0f6614a1b1800dfebd8f1e83d01c60037fd3f2faf63c7a1800dff4f9fe3c7a0446
  | 6, 6, 5 => 0x37fd3eaa8f1d2529800dff4f8f1e854c4460037fd3eac8f1e8529800dff4faf63c6114a60037faf63c7a13d071800dff4faf63c81d9160037fd22bd8f1c5529800dff4faf63c815e860037fc06bd8f1e8071800dff4faf63c7714a60037fd22bd7a14a1b1800dff4faf63c7a1aa60034faf66f8f1e8031800dff4faf63c7a10d60037fd3ebda063c7a1800e477fd3ebd8f0e86
  | 6, 6, 6 => 0x395d3ebd8b1e8305b7fd3ebd8f1e8468d270037fd3ebd2386c179800dff4faf63c7a0c260037fd3ebdace3c3b1800dff4faf5e85286d60037fd3ebd8f1e8175800e474faf63c764ec60037fd3ebd8f1e8155800dff4fc3a3c6614a60034faf68a8f191031800af63c7a0c10700c60037fd3e3c7a14a11d800dff4faf63c784c160037fdc2bd88de84b1800dff4aaf63c7a14a6
  | 6, 6, 7 => 0x37fd16b38f1e8529800dff45af63c7a11a60037fd3eb38f1e8305800dff4faaa3c7a14a60034f8f1e830444031800dff4faf63c8213460037fd2ebd8f1e8465800dfebd8f1e83341c60037fd3ebd9663c7a1800dff4f8f1e84f44460037fd3ebd8e14a239800dff4f8f1985282760037fd3ebd7a06c16d800dff4fc6abd8f1c160037fd16bd8f1d9529800e2ebd8f1e84d01c6
  | 6, 6, 8 => 0x37fd9ebd8f1c538d800dff4fb463c7a0b360037fd9ebda2a3c715800dff4faf63c7a0bb60037fd3ebd8f1e81f5800dff4fada3c7a0c160034faf63c7a05e031800dff4faf63c3748e6dff4fcf713af5e8529c00dfebd8f1e831c1c60037fd3ebda7d7441d800e773daf63c7a11660037fd3f12879e8529b7fd3ebd8f1e83b0d270037fd3ebd7494a1b1b7fd3ebd8f1e8468787
  | 6, 6, 9 => 0x37fd3ebd8f1e13a9800dff4fbe6bd8f1aa60037fd2ebd8f1e850d800dff4fc2abd8f14a60037fd3ebd8f1e83d9800dff4fbfebd8f08560038bd3e3c7a1341118000037fd3ebd8f17e50037fd3e3c7a11e111b7fd3ebd8f1e83b07870037fd3ebd9ca3c7a1800dff45af63c7a0ec60037fd3ebd8f1a0529800dff5f8f1e8468446dff4faf63c7a1342cdc00dff4faf63c645346
  | 6, 6, 10 => 0x37fd3ebd8f1c5529800dff4f8f1e831c4460037fcf6bd8f1c5529800dff4faf5e85286c60037fd3ebd8f1e8095800dff4faf63c7a16260038ad3ebd8f1e84598000037fd3ebd8c8ec50037faf63c7a02c071800dff4faf63c7a0bc60037fd3ebd715341b1800dff4faf54a2186c60037fd3e3c7a0cd111800dff4faf6888f1e860037fd3ebd8f1d3529800dff4faf6797a0fb6
  | 6, 6, 11 => 0x34fbfebd8f1af031800e46bd8f1d95281c60037fd3ebda763c4d1800dff67bfebd8f1c5600399d3ead8f1e8305800e074faf63c7a14a60037fd3ebda29c53f5800d3ebd8f1e8528106dff4faf63c7a14a329c00dff4faf62a7a14a60037fd3ebd8f1b43b1800e477fd3ebd8f113600367af63c7154a031800dff4faf63c78d4a6dff4faf63c7a11a2c5c00d3ebd8f1e854d346
  | 6, 6, 12 => 0x37fdbebd88de8529800dff4f8f1e81102c60037fd3eaa88de8529800dff4faf63c644a360036dd3eaa8f1e8529800dff4fb42bd8f1e860037fd3ebd8f1e150d800e0abd8f1e85281860037faf63c5748e071800dff4faf68a8b9e860037fd3ebd8f08e0dd800dff4faf63c6bd3460037fd3ebd979e83f5b7fd3ebd8f1e83b0b170037fd3eb98f1e8469800dff4faf63c7a1c16
  | 6, 6, 13 => 0x391d3e3c7654a111800dfebd8f1f05281c60037fd3ede8f1e8661800dff4faf69f81d7460037fd3ebd8f21e645800e633daf63c7a14a6dff4faf63c879c53b1c00e773daf6387a14a60033daf63c8b1c5529800dff4faf63c7a0ab60037fd3ebd905e8529800dff4faf63c7f54a60037fd3eb98f1e83b1800dff4faf62c5d0ec60037fd3ebda2a3c28d800dff4faf6818c9e86
  | 6, 6, 14 => 0x37fd3ebd7a14a1bdb7fd3ebda2a3c7a0b370037fd3ebda2a3c645800dff4faf63c7a0f860037faf63c7a0c1071800dff4faf5e85286e60037faf63c7c94a071800dff4faf6297154a60034faf63c7a0e8031800dff4fc621e7a14a60037fd3ebd9be3c7a1800dff3daf66f8f1e860037fd3eccaf63c7a1800dff4faf63c5d0e860037fd3ebd8f1ce4d1800df74faf63c7a14a6
  | 6, 6, 15 => 0x37fd3ebd714e31b1800dff4faf68a7146c6dff4faf63c86cec305c00dff4faf63c7a09b6dff4faf63c7a0e8375c00dfee4af63c88de860037fd3ebd8f1f8529800dff4faf6a28f19160037fd3ebd8f1fa3b1800d3ebd8f1e853c0c60037fd3ebd8f1e80d1800dff4faf5e81b05c60037fd3ebd8f1f4575800dff4faf6355288e60036dd3ebd8f1c5529800db74faf5e85286c6
  | 6, 7, 0 => 0x37fd3f1a879c5529800dff4faf69f5d13460037fd3eb38f14a3b1800dff4fbcebd8f1c560034faf63c6454a031800dff4fbcebd7a06c60037fd3ebd97a3c715800dff4faf65e7a06c60037fd3ebd8f1e82c9800dff4faf63c879af60037fd3ebd9ce3c715800dff4faf6737a06c6dff4fc3e3c6614a239c00d2ebdab63c7a14a60037fd3ebd8f2067a1800e574faf62c7a1406
  | 6, 7, 1 => 0x37fd3ebd8f1e84cdb7fd3ebd8f1e841cc170037fd3eb68f1e8501800dff4faf63c5288560037fd3ebd8f1e8179b7fd3effaf63c7a0b370037fd3effaf63c645800dff4faf6387a13460037fd3ebda768a8f1800dff4faf66b8f1e86dff4fba2bd8f1e8305c00d3ebd8f1e85280b600391dff4faf63c375800dff458f1e85284460037fd3ebd8f146239800dff4f8f1e8304446
  | 6, 7, 2 => 0xdff4faf63c7a15d305c00dff4faf63c7a11260037fd3ebd8f1de4d1800dfeb98f1e85281c60037fd3f3daf63c645800dff4faf63c7a16b60037fd3ebd7a1371b1b7fd62bd8f1e8528b7700399d3ead8f1e850d800dff4faf63c7150360037fd3ebd8f1e8415800d3ebd7154a1b00c60037fd3ebd8c9c5529800dff4faf63c7a1a760037fd3ebda2a3c6bd800dff4faf63c80de86
  | 6, 7, 3 => 0x37fd3ebd8f1915e5800dff4faf68a945e860037fd3ebd8f17444d800d3f30c6abd8f1e860037fd4abd8f1e8529800d3ebda763c5280c60034fd2ead8f1e8529800e474faf69c8f14a60037faf63c7a12c071800dff4faf6668f17e60037fd3ebd8f1e80f5800d3ebd8f1e81480c60034fb063c7a14a021b7fd3ebd8f2117a0c170037fd3effaf5c51b1800e773daf63c7914a6
  | 6, 7, 4 => 0x37fd3effaf63c6bd800d3ebd8f1e84580c60037fd3ee9af63c7a1800dff4faf63c7a02e6dff4faf63c7a14a2c1f7fd3ebd8f1e85b478700000dff4faf63c609400dff4fbfebda763c60034faf63c7a113031800dff4faf5983b06c60034faf63c6bd4a031800dff4faf68a8f1ce60037faf63c4d08e071800dff67af63c7154a60037fd3ebda7e3c645800dff4faf63c7a0cc6
  | 6, 7, 5 => 0x37fd3e3c4d08e111b9dcf6bd8f1e8528c170034faf63c7394a031800dff4faf63c7a16f6e1b4faf63c7a14a2f1c00dff4fb463c7a02c60037fd3eb68b1e8529800dff4fcf6bd8f1af60037fd3e3c7a12c111800dfebd8f1e850c1c60037fd3ef4af63c715800dff4fbd2bd7a06c60034faf63c4688e031800dff4faf6968f14a60034faf6828f1e8031800dfebd8f1f47154a6
  | 6, 7, 6 => 0x37fd3ebd8f1e84f9800dff65af63c7154a60037fd3ebda7e8a5d1800dff4fc3e3c6611360037fd3ebda7e3c6bdb7fd3ebd8f2077a0c170037fd3ebd8f1f44d1800dff4fbfebd8f1ce60039dcf6bd8f1e8519800dfebd9fa3c7a01c60037fd3ebd7a06c175800dff4faf68a7fde860037fd3ebd8f1e8525800dff4f879e85282660037fd3f3baf63c529800d3ebd8f0ec2380c6
  | 6, 7, 7 => 0x37fd3ebd9663c715800dfebd8f1e85001c60037fd3e3c7a14a119800dff4faf63c7a0e960037fd3e3c7a143111800dff4faf63c528a360037fd3ebda2a387a1800dff4faf63c7a0e860037faf63c7154a085b7fd3ea48b21e7a14a7dff4faf63c7a131305c00dff70af6235288e6dff4fcf6bd8f1d0529c00dff4faf5e85287260037fb7abd8f1e8071800dff4faf63c791346
  | 6, 7, 8 => 0xdff4faf63c5d0ec2a9c00dff4faf6357a13460034faf5e81b05e031800dff4baf63c5288e60034faf69f5d14a031800dff4faf63c868ec60037fd3ebd8f208529800dff4f9fa3c7a0446dff4fab63c879e83b1c00dff4f8f1f75283a60037fd3ebda2a3c779800dff4faf63c811e860037fd3eaa8f1c5529800dff4faa9e85286c60037fd3ebd8f1e853d800dff4faf63c7a1486
  | 6, 7, 9 => 0x37fd3e3c7a140111800dff4faf63c5d0dd60037fd3ebd99a3c239800dff45c3ebd8f14a6dff4faf63c7a14a2cdc00dff4faf63c6454a6dff4faf63c7a14a2f5c00dfebda2a3c2381c60037fd3effaf69f5d1800d3ebd8e1e85280c60034faf63c528f1031800dfef9af63c7a01c6dff4faf63c7a0e3335c00dff4fb7a3c7a04460037faf63c7d11a071800dff12af63c7a11a6
  | 6, 7, 10 => 0x37fcf6bd7154a1b1800dff4faf5e85905e60037fd3ebd7a14a1a9b7fd3ebd8b21e7a13470037fd3ebd8f1c52f1800d3ebd8f1de5280c60037fd3ebd7a0bc1b1800d3ebd8f1e83740c60037fd3ebda29913f5800dfebd909e85281660034faf63c7a14a029800dd74faf63c7a0c160037faf63c7d0ec071800dff4fbfebd8e1e86dff4faf63c7a134305c00dff4fc1abd8f14a6
  | 6, 7, 11 => 0x37fd3f02af63c239b7fd3ef0af63c7a0c17dff4faf63c7294a305f7fd3f3daf6277a14a70037fd3e8a8f08e111800dff4faf63c7a0526002bd8f14a2381c031800dff4faf63c7a0eb60037fd3ebd8f1d639d800dff67d3ebd8f19160037fd3ef98f1e8111800dff63d3ebd8f1af6dff4faf63c7a113341c00dff4fbfebd8f1de60037fd3ebd8f1e8401800dff4faf5c55286c6
  | 6, 7, 12 => 0x37fd3ebd8f1e8459800dff4faf63c714ab60037fd3e3c7a10a0b1b7fd3ebd8f1e8528ba70037fd3ebd8f1e80a5800e574faf62c5288e60037fd3ebd8f1e844d800dff4faf63c5b4ec60037fd3ebd8f1fd2f1800dff4faf68a8f1e460037fd3ebd8f1af529800dff78d3ebd8f19160037fd3ebda2a3c7d1800dfeffaf63c2381c60037fd3ebda763c529800dff4fc16bd8f1916
  | 6, 7, 13 => 0xcf6bd8e1e852977fd3ebd8f1e84d0d570037fd3f0daf63c4d1800dff4faf63c7a0c860037fd22bd8f1de529800af63c7a15d0700c60037fd3eb38f14a239800dff4faf63c4688e60034f8f14a23844031800dff4fcdebd8f08e6dff4faf63c7a14a2f9c00dff4faf6828f1e860034faf63c7a037031800e577fd3ebd8f1916dff4faf63c7a14a2d5c00dff4faf63c7a1326
  | 6, 7, 14 => 0x37fd3ebd8f1d64c5800dff4faf63c6a93460037fd3ebda2a357a1800d3ebda2e3c7a00c60034faf63c7914a031800dff4faf63c7394a600391d3ebd8f0ec031800dff4fbfe3c2384460034faf63c7d14a031800dff4fada3c5288e60037fd3ebd8ede8529800dff4faf66f8f1c560037fd9f4faf63c6bd800dff4faf66f7a06c600391d3ebd8f1d94f5800dff4faf63c7a1416
  | 6, 7, 15 => 0xdff4faf63c660ec239c00dff4faf63c7a05f60037fde34faf63c6bd800dff4faf63c5948e60037fd3ebd7e8ec1b1800dff4fbfebd8f1e460037fd3ebd8f1e5529800dff4fbfebd8f1f460037fd3ebda7574529800dff4fab63c660ec60037fd2ebd8f1c4529800dff4faf68a6446c60037fd3ebd8f0ec239800dfebd8f1c53041c60037fd3ebd7a0f81b1800dfebd7a0c11b01c6
  | 6, 8, 0 => 0x37fd3ebd8f14a21d800dff4f8f1c75284460037fd3f14879e8529800cf6bdae63c7a14a60037fd3e3c7a14a129b7fd3ebd8f1e838cc170037fd3ee4af63c239b4fcf6bdab63c7a1347dff4faf68a8f1e8305c00dff4fb3ebd8f1e86e477fd3ebd8f0ec375c00dff4fbdebd8f1e860037fd3f2daf63c7a1b7fd3ebd8f1e8644c17dff4faf63c7a134209c00dff4faf65e8f1916
  | 6, 8, 1 => 0x37fd3ebd8f1e8411800dff4faf63c5d94a60034faf63c5b48e031800dff4f8f1e85804460037fd3ebd8f1e82b1800dfe3c7a0440dc1c60037fd3ebda1e3c7a1800dff4faf6517a0b160037fdc2bd88de84d1b7fcf6ffaf63c88de870034faf6357a14a031b7fd3ebd8f1e85287a700395dff4faf63c6bd800e434faf63c7654a6dff4faf68a8b21e7a1c00dff4faf66d8f1e86
  | 6, 8, 2 => 0x37f8f1f452844071800e6b7fd3ebd8f1af60037fd3ebd8f1c5179800dff4faf63c7593460037fd3ebd7a06c1798000037fd3ebd8f19e50037fd3ebda7d74529800d3ebd8f1e84740c60037fd16bd8f1e84f5800dc74faf68a8f1e860037fd3effaf6357a1800e674fab63c5288e60037fb0e3c7a14a05d800dff4f8f1c53044460037fd3ebd8f1e8539800dff4f7a0c11b0446
  | 6, 8, 3 => 0x37fd3ebd8f11a261b7fd3ebd8f1e86bcc170037fd3ef3af63c6bdb7fd3effaf63c7a0c170037fd3ebd8f1e83dd800dff4fbfebd8f1e260037fd3f11af63c6bd800dff4faf66c8f1e860034faf63c7a146031800dff4baf63c7a13460037fd3ebd8f1e84a9800dff4faf63c7a10b60037fd3ebd8e1e8529800dff3daf6387a14a60037fd3ebd8f14a3c5800dff4faf63c7f1e86
  | 6, 8, 4 => 0xdff4faf68a8f1e8355c00dff4fc36bda2a3c60037fd3ebd8f0ec261800dff67af5c55286c60034faf63c7a11c031800dff4faf69e5d14a60037fd3ebda7632529800dff4faf63c7a0de60039dcf6bd8f1e8469800dff4faf63c7794a6dff4fbfebd8b21e7a1c00dff4faf63c7a0dd60034fcf6b98f1e8529800e534faf62c7a14a60037fd3ebda0a3c629800dff60af63c7154a6
  | 6, 8, 5 => 0xdff4faf63c7a1341e5c00dfee8af63c7a01c6002bd8f1e84d01c031800dff4faf63c7853460037fd3ebd9214a209800dff4fbfebd6bc6c600369d3ebd8f1e8529800d3f00af63c7a00c60039dcf6bd8f1e83b1800dfebd8f14a2381c600393d3ead8f1e8529800dff4faf6798f08e60037fd3ebd8f1e84a5800dfebd8f21b3b01c60037fd3ebd8f1e82d9800dff4faf63c7a0356
  | 6, 8, 6 => 0x37fd16bd8f1e845d800dff4faf63c86d9160037fd3e3c86cec111b7fd3ebd9fa3c879e870037fd66bd8f1e8469800dff4faf63c5288d60037fd3ebda7e32529800dff4faf63c7a12560034fc36bd8f14a031800dff4faf63c7156f60037faf63c7a107071800dff4faf63c7a0b860037fd3f27af63c7a1b7fd22bd8f1e8528c170037faf63c7d0f3071800dff4fb46bd8f08e6
  | 6, 8, 7 => 0x37fd3ebd8f1f4529800d3ebd8f1743b00c60034fcf6bd9fa3c7a1800d3f48af62c7a14a60037fd3ebd7a0fd149800dfebd8f2117a01c60038bdff4faf63c645800dff70af68a88de860037faf63c7a15d071800e574faf62c7a13460037fd3ebd8f21b38d800dff4f8f14a238446dff4fbfebd8f1e8355c00dff4fc36ffaf63c600399d3ef3af63c7a1800dff4faf63c7a0376
  | 6, 8, 8 => 0x37fd3ebd8f16a239b7fddb3daf63c7154a70037fd3eb38f1e84d1800dff4faf68b8f1e860037fd3ebd8f1e4529800dff4faf63c49c8e60037fd3ebda2a3c759800dff4fba23c7a04460037fcf6bd8f1e4529800d3e3c7a1341100c600391d16bd8f1d9529800e474faf63c764c160037fd3ebd8f1c53a1800dff4faf5e83a06c600391dff4faf63c3b1800dfebd8f1e85751a6
  | 6, 8, 9 => 0x37fd3ebd8f1e8625b7fd3ebd8f1743b0dd70037fd3eff8f1e80dd800dff4faf63c7214a60037fd3ebda363c239800db74faf63c7a12960037fde2a48f1d6529800dff4baf68a8f1e86dff4faf63c7494a305c00dff4fb82bd8f1e860036ed3ebd8b1e8529800dff4fb52bd8f1e860037fd3eb68f1e84d1800dff4faf6438f1e860037fd3e3c7a107111800dff4faf6628f1e86
  | 6, 8, 10 => 0x37fdc2ffaf6237a1800dfebd8f14a2601c60037fd3ebd8f21b6bd800dff4f8f2117a04460037fd3efcaf63c7a1800dff5faf66f8f1e860037fd3ebd8f1e8601b7fd3f3daa23c7a14a70037fd3ebda09e83f5800dff4f8f1e85744460037fd3ed5af63c7a1800d3ebd8f1ec5280660037fd3ebd8fde8529800dff4faf63c7a0d0600398d3ead8f1e8529800dc2bd88de85280c6
  | 6, 8, 11 => 0x37fd3ebd8f1e8475800d2ebd8f1e85280c60037fd3ebd8f20e7a1800dff4fbfebd8f1d66dff4faf63c71534305c00dff4fb7a3c7a10a6dff4fa923c879e84d1f7fd3ebd8f1c5528b370037fd3ebd8f16d239b7fd3ebd8f1e8500c470037faf63c7a15c071800dff4faf5915286c60038bdff4faf63c6bd800dff4faf6357a14a60034faf63c7594a0318000037fc92bd8f1e85
  | 6, 8, 12 => 0xdff4faf68a7a0fd305c00af68a8f1e80700c60037fd3ebda2a3c785800dff4bbfebd8f1e860037fd3ed2af63c7a1800e674fab63c7a13460037fd3ebda2a3c705800dfebd8f2077a01c6dff4faf63c7a14a305c00dff4faf63c7894a60037fd3ebdab63c645800dff4faf65e879e860037fd16bd8f1e8305800dff4faf63c73d4a60037fd3ebd95a3c7a1800dff4faf63c7a1886
  | 6, 8, 13 => 0x37fd3ebd8f1e858d800dff4fd16bd8f0ec60037fd3ebd8f1c5149800dff4faf5e81b0526dff4faf64f8f1e8529f7fd3f3db7abd8f1e870037fd3e3c52898111800dff4faf63c7a1a460037fd3ebd8f1e8519800dff4fbe2bd8f1e860034faf6668f1e8031b7fd3ebd8f1e841cd370037faf63c7a131071800dff4faf63c805e86dff4faf62c879e8529c00dff4faf63c7a0536
  | 6, 8, 14 => 0x389d3ebd8f1e84d1800dff4faf63c7151360037fd3e3c81de8111800dff4faf5e844c6c60037fd3ebd6bd4a1b1800dff4f8f1e852841600395d3ebda2a2c7a1800dff4faf63c7a11c60037faf6518f1e8071800dff4faf63c7659160037fd3ebda754a1b1800dc74faf63c7a14a60037fd3ebd8f0ec00d800dff4fbe63c7a10a60034faf63c54c8e031800e773d8f1e8528446
  | 6, 8, 15 => 0x37fd3effaf63c705800dfebd8f1e82dc1c60037fd3ebd97974529800dff4f8f1e84c44460037fd3ebd8f1c5459800dff47af63c7a14a60037fd3eb3a2a3c7a1800dff3daf63c7151660037fd3ebd7a1161b1800dff4fc02bd8f1e860034fa2a3c7a044031800dff4fb7abd8f19860037fd3ebd9be3c645800dff5fd3ebd8f19160034faf63c7854a031800dff4faf63c854ec6
  | 6, 9, 0 => 0x37faf63c7a11a2dd800dff4faf63c7a12660037faf63c7a134071800dff4faf63c7a1a660037fd3eb6a2a3c7a1800dff4faf6478f14a60037fd3ebda423c7a1800bfebd8f1e80700c60037fd3ebd4688e1b1b7fd3f3dbe6bd8f1e870037fd3effaf63c785800dff4faf6828f1c560037fd3ebdab63c6bd800d3ebd8f1e83b40c60037fd3ebda09e81b1800e2f4faf63c7a0c76
  | 6, 9, 1 => 0x37fd3ebd8f1e80d9b6dd3ebd8f1e8528c17dff4fbcebd8f2237a1c00dff4faf4ec2386c600376d3ead8f1e8529b7fd3ebd8f1e8528d570037fd3f0daf63c529800dff4faf5ce5286c60037fd3ebd8f1fe2b5800dff4faf63c5289060037fd3e518f1e8111800e477fd3ebd8c8ec6dff4faf6297a14a305c00dff4faf63c801e860037fde2a48f1e8469800dff4fae63c7a0c16
  | 6, 9, 2 => 0x37faf63c7c54a071800dd74faf63c5288e60037fd3e3c7a0b7111b7fd3ebd8f1e8528c970037fd3ebd8f1e8551800dff4faf63c6a94a60034face3c7a14a031800dff5eaf63c7a11660034faf63c7a11a031800dff78a923c7a0ec60037fd3ebd8f1d96bd800dff4fbfe3c4288e60034fcdebd8f1e8031800e574fbfebd8b1e860037fd3f29af63c7a1800dff70af6237494a6
  | 6, 9, 3 => 0x387d3ebd8f1e83a1800dff4fc563c7a14a60037fd3ebda2a257a1800dff4f8f1e84d0446dff4faf6738f1e8305c00d3ebd8f1e831cbc6dff4faf63c714e3305c00dff4fbfeb38f1e860037fd7f4faf63c6bd800dff4faf63c7754a60037fbc2bd8f1e8071800d3eff8f1e81100c6dff4faf68a8f1c5305c00d3eb68f1e85280c60037fd3ebd8f1743b18000037fd3ebd8f18a5
  | 6, 9, 4 => 0x37fd3ee4af63c679b7fd3ebd8f1e8574b770037fd3ebd8f166239b7fd3f3dbbebd8f1e870037fd523c7a14a0f9800dff4faf63c7a15860037fd3ebd8f19a529b7fd3ebd8f1e8528cf7dff4fc6a1e7a14a305c00e674fab68a8f1e86dff4fbcebd8f1e8305f7fd3ebd97a3c7a0c170037fd3effada3c7a1800dff4faf63c7614a60037fd3ebd8f1f8149800d3ebd8f1e83b00c6
  | 6, 9, 5 => 0x37fd3ebd8f1d6529800e574faf67e8f1e860037fd3ebd8e1c5529800dff4fbc23c7a04460037fd3f34af63c7a1800e5748af62c7a14a60037fd3f0f8f198469800dff4faf63c6bc9b6dff4faf6327a14a305f7fd3ebd8f1e83b0dd70037fd3effaf63c26d800dff4faf63c5a48e60037fd3ebd7146c179800d3ee4af63c7a00c60037fdc2bd88de8529800dff4faf6888e1e86
  | 6, 9, 6 => 0x37fd3ebd7794a1b1800dff4faf63c714dd60037fd3ebd7a0dd1b1800dff4fc3e3c660ec60037fd2ebd8f1e8529800dd6bda923c7a14a60037fd3ebd8f1723b1800dff48af63c7a11a60037fd874faf63c645b7fd3effaf63c714c170037f8f1e846844071800dff4faf5e85286960037fdeb4faf63c6bd800dff4faf63d7a14a60037fd3ee2af63c7a1800dff4faf5e842c6c6
  | 6, 9, 7 => 0x37fd3ebd8f1e85b9800dff4faf6668f1e860037faf63c7a0e3071800dff48af63c7a0ec60037faf68a8f1e8071b7fd3ebd8f1983b0c17dff4faf63c7154a335c00dfebd8f1e86441c60037f8f1e83b044071800e174faf63c5288a60037fd22b68f1e8529800dff4faf69d8f10560037fd3ebd8f1e84b9800e674fbfead8f1e860037fd3ebd9fe3c239800dff45af63c528ec6
  | 6, 9, 8 => 0x370db6bd88de8529800dff4faf63c7054a60037fd3ebd8f1e81658000037fd3ebd8f18450037fa923c7a14a035800dff4fc42bd8f1e86dff4fbd2bd8f1e8305c00dff4faf63c7a05860037fd3ebd8f153239800e334faf62c7a14a60037fd3ebd8f1e852d800dff4faf63c4808e60037fd3ebd9263c7a1800dfebd5288e1b01c60037fd3ebd8f2323b1b7fcf712af63c7a14a7
  | 6, 9, 9 => 0x375d3ebd8f1e84c5800dff4faf63c79d4a60037faf63c7a157071800dff4faf63c7143760037fd3ebd8f1e83b5800dff4faf5e81b03760037fd3f02af63c7a1800dff4f8f1e838c4460037fd3e8a8f1e8111800dd74fa923c7a14a60037fd3ebd8a5d6529800dff4f8f1e8644446002bd8f1e85281c031800dff4faf63c7854a60037fd3ebd8f1d2469800d3ebd9e63c7a00c6
  | 6, 9, 10 => 0x34faf63c3048e031800dff4faf5f45286c60037fd66bd8f1c53b1800dff70af67388de860037fcdf24af63c7a1800dff4faf63c4f48e600390dff4faf63c38d800d3ed1af63c7a00c60037fd3ebd8f1d23b1800dfebd8f1e86bc1c60037faf63c7155d071800dfebd7a15d1b01c60037fd3eb28f1e8529800dfeffaf63c7a01c60034fcc2bda2a3c7a1800dff4f5288e1b0446
  | 6, 9, 11 => 0x37fd3ebd8f11a219800dff4faf5e45286c60037fd3ede8f198529800dff39af63c7a14a600391dff4faf4ec1b1800e574faf62c7a14a6
  | 7, 0, 0 => 0xdff4fbfe3c7a044600000dff4fada3c7a14a60037fd3effaf63c7a1c570037fd3ebd8f1e8528717dff4faf63c7a14a468c180037fd3ebda6e3c7154a70037fd3effaf63c5288e700000dff4face3c7a14a600000dff4faf63c7a11a600000d3e3c7a14a1100c600000dff4fcdebd8f1e860037fd3ebd8f2207a14a70037fd3ebd8f1d96614a70034faf63c7a1c55280c7dff4faf63c7a14a3041c80038bdff4faf63c7a0c17
  | 7, 0, 1 => 0x37fd3ea48f21e7a14a70037fd3ebda7e3c5288e700000dff4fb92bd8f1e860037fd3ebd8f1e8304bc70037fd3f18af63c7a14a70037fdc2bd8f1e85281c70037fd3ebd8f1e8660ec70037faf63c7a14a0700c700386dff4faf63c7a14a7dff4faf63c7a14a3b0c1800000dff4faf63c7a0ec60037fd3ebd8f1e84d10970037fd3f3daf63c5288e70037fd3ebd8f2237154a70037fd3ebd88de85286c70037fd3ebd8f1e86611a7
  | 7, 0, 2 => 0x37fd3f1aaf63c7154a70037fd3f1aaf5e85286c70037fd3ebda923c7a14a70037fcf6bda923c7a14a70037fdc34f8f1e85284470037fd3e3c7a14a1100c70037fd3ebd8f1e85286870037fd3ebda7e3c7a10770037fd3ebdab63c7a0c1700000e674fab63c7a14a60037fd3ebd8f1fe7a0c1700395dff4faf62c7a14a70037fd3ebd8f1e85287f70037fd3ebd8f1c5528c170037fd3ebd7a14a3046c70037fd3ebd8f1c55c94a7
  | 7, 0, 3 => 0x37faf63c7a1985281c70037fd3ebda2a3c7a13470037fd3ebd8f2267a14a700000dfebd8f1e85281c60037fd3ebd8f22c7a11a70039dd3f3daf63c7a14a700000dff4faf6798f1e860037fd5b4faf63c5288e70037fd3ebd8f1e85286670038edff4faf63c7a14a70037fd7f4faf63c7a0c170037fd3ebd8f21e7a13470037fd3ebd7a1645286c70037fd3ebd8f2197a14a70037fd3ebd8f1e8764c170037fd3e3c7a14a110377
  | 7, 0, 4 => 0x37faf63c7a14a0701570034fb06bd8f1e85280c700000dff4f8f1e85284460037fd3ebda9e3c7a14a70037fd3ebd8f22e7a14a70037fd3ebd8f1e87154a70037fcf6bd8f1e87154a700000dff4faf63c3048e60037fd3ebd8f21b528ec7dff4fb46bd8f1e8528c180037fd3ebd8f1c5528fd70037fd3ebd7a14a3f46c70037fd3ebd8f22c7a0ec700000dff4fb46bd8f1e860034faf63c7a14a03007700399dff4fab63c7a14a7
  | 7, 0, 5 => 0x37fd3ebd7a14a1b06270037fd3f3daf63c7a134700391dff4faf69f8f14a70037fd3ebd8f2117a14a70037fd3ebd8f1e85754a70037fd3ebd8f1e8528fa70037fd9f4faf63c5288e70037fd3effaf63c7a13470037fd3ebd8f1e852826700000dff4faf63c7a12760037fd3ebd8f1e85290770037fd3e3c7a19852844700389dff4faf63c7a14a70037fd674faf63c7a14a70037fd3ee8af63c7a14a70034faf63c7a14a4d00c7
  | 7, 0, 6 => 0x34faf63c879e85280c70037fd3ebd8f1e83b04470037faf63c8b1e85281c70037fd3ebd8f1e84681c70037fd3ebda2a3c7a19170037fd3ebd8f1c55286c70037fd3ebd8f2167a14a70037fd3ebd8f1e87094a70037fd3ebd8f1e846844700395dff4faf63c5288e700000dff4faf63c7a16d60037fd3ebda7e3c7a13470037fd3ebda2a3c879e870037fd3f40af63c7a14a70037fde34faf63c5288e7dff4faf6a48f22c7a14a8
  | 7, 0, 7 => 0xdff4faf63c7151a600000dff4faf5e84686c60037fd3effaf68a8f1e87dff4faf63c7a14a428c180037fd3e3c8b1e85284470037fd3ebd8f1e85293170034faf68a8f1e85280c70037fd3ebd8f1e8468ec70037fd3ebd8f2077a14a70037fd3ebda8e3c7a14a70037fde2bda923c7a14a700000d3ebd8f1e854c0c60037fd3effaf63c879e87dff4faf63c7a14a3048e80037fd3ebd8f1e83b01c70037fd3ebda8a8a8f1e87
  | 7, 0, 8 => 0x37fd9ebd8f1e87154a70037fd3ebd8f1e85290970034fbfebd8f1e85280c70039ddff4faf63c7a0c17dff4faf63c7a14a304b3800000dff4fbfe3c7a10a60037fde34fa923c7a14a70039edff4faf63c7a14a7000000037fd3ebd8f19150037fd3ebd8f1e8528b7700000dff4faf63c714ec600000dff4faf5e83b06c60037fd3f3daf68a8f1e870037fd3ebd8f1e85280770037fd3ebd8f1e85287670037fd3ebd9463c7a14a7
  | 7, 0, 9 => 0x37fd9f4faf63c7a13470037fd3ebd8f1e81b05e70037fd3ebda7e3c5d14a70037fd3f3dbfebd8f1e870037fd3ebd8f1ff7a14a70037faf63c7a14a1101c70037fd3effaf63c7a1af70034fcf6bd8f1e85280c70037fd3ebd8f1e854c0c700394dff4faf63c7a14a70037fd3f0faf63c6614a700000dd74faf63c7a14a60037fd3ebd8f1e85293470037fde34faf63c7a13170037fd3ebda7e8a8f1e870037fd3ec1af63c7a14a7
  | 7, 0, 10 => 0x38bdff4faf63c5288e70037fd3ebd8f21b5288e70037fde34faf63c7a13470037fd3effaf69f8f1e870037fd3ebda923c7154a70037fd3ebda91e85286c7000000037fd3ebd8f1af50037faf63c7a14a4681c70037fd3ec3af63c7a14a70037fd3ebd9e63c7a11a7dff58d3ebd8f1e8528c180037fd3ebd8f2387a14a70037fd3ebd7a14a1b06870037fd3f14af63c7a14a70037fd3ef0af63c7a14a70034faf69f8f1e85280c7
  | 7, 0, 11 => 0x37fd3ebd8f1e846908700000dfebd8f1c55281c600000dfebd7a14a1b01c6e477fd3ebd8f1e8528c180037fd3ebda5e3c7a14a70037fd3e3c7a14a4684470037fd3ebd8f21e7a14a70037fd3ebd7a14a1b06670037fd3f48af63c7a14a70037fdd74faf63c7a14a70037fd3e3c7a14a1101c700395dff4faf63c7a13470037fdfb4faf63c7a14a700000dff4faf67f8f1e860037faf63c7a14a3b01c70039ddff4fae63c7a14a7
  | 7, 0, 12 => 0xdff4f8f1c552844600000dff4f7a14a1b04460037fd3ebd7a1c55286c70037fd3ebda8a3c7a14a70037fd3ebd8f2097a14a70037fd3ebd8f1e8528e370037fd3ebda2a3c7a14a70037fd3f0faf63c7a0c170037fd3ebd8f1e86454a70037fd3e3c7a14a3b04470037fd3ec9af63c7a14a70037fdbb4faf63c7a14a70037fd3ebd9223c7a14a700000dff4faf63c7a15360037fd3edfaf63c7a14a700382dff4faf63c7a14a7
  | 7, 0, 13 => 0x37fd3f3daf63c7a14a70037fd3ebd8f2357a14a700399dff4faf6357a14a700000e2f4faf63c7a13460037fd3ebd8f1d95288e70037fd3ebd88e1e7a14a700000dff5faf63c7a11a60037fde34faf68a8f1e870037fd3ebd8f1e86bd4a70037fd3effaf63c7a14a70037fd3ebda763c7a14a700000d3ebd8f1e83040c60037fd9f4faf68a8f1e87dff4fcf6bd8f2227a14a800000dff4faf63c7a13d60037fd3ebdab63c5288e7
  | 7, 0, 14 => 0x37fd3ebd8f1e87394a70037fd3ec7af63c7a14a70037fd3ebd8f2167154a70037fd3ebd8f1c57094a7e677fd3ebd8f1e8528c1800000dff4faf63c7a0c760037fd9f4fbfebd8f1e870037fd3ebd9fe3c8b1e87dff4fcf6bd8f1e86614a80037fd3f03af63c7a14a70037fd3ebd8f1e8528ad70037fd3ebd8f1e84688e700395dff4faf68a8f1e870037fd7f4faf63c5288e700000dff4faf63c7a0cd600367d3ebd8f1e85280c7
  | 7, 0, 15 => 0x387dff4faf63c7a0ec70037fd3ebd8f1e8428ec70037fd3ebd8f1e84d0fc700000dff4faf63c7a02c60034fcf6bd8f22c7a14a70037fdc34faf63c7a0c1700395d3ebd8f1e85280c70037fd3ebd8f1e83040c70037fd3ebd8f20a7a14a70037fde34fbfebd8f1e870037fd3ebd8f1e84690a7dff4faf63c8b21e7a14a80037fd3ebd8f1e83b08e70037fd7b4faf63c7a13470037fd3ebda7e3c7a14a700378d3ebd8f1e85280c7
  | 7, 1, 0 => 0xdff4faf63c88de8528c180037faf63c7a14a0701870037fd3ebd8f1e865d4a70037fd3effbcebd8f1e870037fd3f11bfebd8f1e870037fd3eada923c7a14a70039adff4fbfebd8f1e870037fd3ebda7de85d14a7dff4faf63c7a174528c1800000e474faf63c7654a60037fd3f0caf63c7a14a70038bdff4faf63c7a13470037fd3ebd8f21b7a13470037fd3ebda7a3c7a14a70037fd3f1aaf61e7a14a700395dff4fbfebd8f1e87
  | 7, 1, 1 => 0x37fd3ebd8f1e852878700385dff4faf63c5288e700000dff45af63c7a14a600000dff4faf63c7a0c1600388dff4faf63c7a14a70037faf63c7a14a2381c70037fdc34faf63c7a12c70037fd3e3c7a14a1103c70037fd3ebd8f1c55293470037fd3ebd7a14a4d06c7dff4fcf6bd8f22c7a14a80037fd3ebd8f1e8528d2700395dff48af63c7a14a70037fd3ebd8f1e87794a7003a0dff4faf63c7a14a70037fd5b4faf63c7a14a7
  | 7, 1, 2 => 0x399dff4baf63c7a14a70037fd3ebd8f1e8765347dff4fc6abd8f1e8528c180037fd3e3c7a14a2384470037fd3ebda2a3c86de870037fd9f4faf63c7a14a700391dff4face3c7a14a700391dff4faf63c7a11a70038cdff4faf63c7a14a70037faf63c7a14a4281c700391dff4faf63c7654a70037fdc2bd8f2237a14a70037fd3ebd8f1e8660c170037fd3ebda29e8528fd70037fd3ebda9a3c7a14a70037fd3ebdab63c7a1347
  | 7, 1, 3 => 0xdff4faf63c7a12c60038bd3ebd8f1e85280c700395dff4faf63c7a14a70037fd3ebd8f21e7154a70037fd3ebd879e85286c70034faf63c86de85280c700000dff4fae63c7a14a60037fd3e3c7a14a4284470037fd3ebdaaa3c7a14a70037fd3ebd8f1e87914a70037fde34faf63c7a14a70037fd7f4faf63c7a134700391dff4faf63c7a0ec70037fd3ebd8f1f47a14a70037fd3ebd8f1e8528b170038bdff4faf68a8f1e87
  | 7, 1, 4 => 0x37fd3ebd9ce3c7a14a70037fd3ebd8f1e85284070037fd3ebd8f1c5528e370037fd3ebda2a3c7154a70037fd3ebd8f1e85282170037fd3ebda29e85286c7dff4faf63c7a14a3f4c180037fd3ebd8f1e85b48e70039adff4faf63c7a14a70038bdff4fbfebd8f1e8700399dff4faf63c7854a700000dff4faf63c4d08e60037fd974faf63c7a14a70039ddff4faf63c5288e70037fd3ebd8f1e85280070037fd3effaf63c86de87
  | 7, 1, 5 => 0x397dff4faf63c7a14a700000dff4faf67e8f1e8600399dff4faf63c7a11a70037fd3ebd8f1e8528e070037fde34faf6297a14a70037fd3ebd8f1e8468cd70037fd3ebd8f1e852814700395d3ebd8f22c7a14a70037fd3ebd8f22c7a0c1700000dff4faf63c7a14360037fdbf4faf63c7a14a7e4f7fd3ebd8f21e7a14a80037fd3ebdab68a8f1e870037fd3ef3af63c7a14a70037fd3ebd97a3c7a14a70037fd3f11af63c7a14a7
  | 7, 1, 6 => 0x37fd3ebd8f198528ec7dff4faf63c7a14a3f4d580037fd3effaf6ad8f1e870037fd3f3daf63c7154a70037fd3ebda2a6f8f1e870037fd3f3daf5e85286c700000dff4faf63c7a14060037fd7f4faf68a8f1e8700399dff4faf63c7a0ec700391dfebd8f1e85281c70034faf6ad8f1e85280c70037fd3effaf63c7154a700000dff4fb7abd8f1e860037fd3effaf5e85286c70037fd3ebda2a3c7a1d970037fd3f09af63c7a14a7
  | 7, 1, 7 => 0x37fd3f0faf63c5288e70035fd3ebd8f1e85280c70037fd3effaf63c7a1d9700391dff4f8f1e85284470037fd3ef4af63c7a14a70037fd3ebd8f2257a14a70037fd3ebd8f1e85d11a70037fd3ebd8f1e852801700000dff4fbe6bd8f1e860037fd3ebda7e3c7154a70037fd3ebda7de85286c70037fd3f0daf63c7a14a7dff4faf63c7a14a3046c80037fd3ec7af5e85286c70034faf63c7a1d95280c70037fd3ebd8f1d95d14a7
  | 7, 1, 8 => 0xdff4fbfebd8f08e60037fd3e3c7a14a1103e70038bdff4faf63c7a14a70037fd3ebd8f1e83041c70037fd3ebd8f2237a0ec70037fd3ebd8f21b7a14a700000d3ebd8f14a2380c60037fd3ebd8f1e8528fc70037fd3ebd8f1e83044470037fd3ebd8f1e84d0e870037fd3ebd8f2237a11a70037fd3ebd8f1e85d0ec70037fd7f4fbfebd8f1e870034faf63c7a14a0300670037fd7b4faf63c7a14a700000dff4faf68a8f08e6
  | 7, 1, 9 => 0xdff4faf5e83046c60037fd3ebd8f1e8528bc70037fd3f1aaf63c7a11a70037fd3f37c6abd8f1e87e1b7fd3ebd8f1e8528c180037fd3ead8f21e7a14a70037fddf4faf63c7a14a70037fd3ebd8f1e85854a70037fd3ebd8f1e83b0c170039ddff4faf63c7a13470037fd3ebd8f14a2388a700399dfebd8f1e85281c70037fdeb4fbfebd8f1e870037fd3ebd8f1e87594a70037fd3ebd8f1e85281670037fd3ebd8f1e8468c17
  | 7, 1, 10 => 0xdff4faf6a48f1e8528c180037fd9f4faf63c7154a70037fd9f4faf5e85286c70037fd3ebd8f1e87854a7003a1dff4faf63c7a14a70037fd3ebdab63c7a14a70037fdc34faf63c5288e70037faf63c7a1745281c70037fd3ebd8f1fe7a14a70037fd834faf63c7a14a700000dfebd8f1f45281c60037fd3ebd8f14a2380c70037fd3f1aaf63c7a0ec70037fd3ebda4e3c7a14a700399dff4f8f1e852844700000dff4faf63c714c16
  | 7, 1, 11 => 0x37fd3ebd9be3c7a14a70037fd7f4faf63c7a14a70037fd734faf63c7a14a700384dff4faf63c7a14a70037fd6f4faf63c7a14a700391dff4fc3ebd8f14a70037fd3e3c7a1745284470037fde34faf63c7154a70037fde34faf5e85286c70037fd3ebd8f1e87654a70037fd3ebd8f1e8468fd70037faf63c88de85281c70037fd3ebda0a3c7a13470037fd3ebd8f1e85283a70037fd3ebd8f1e84d116700000dff4f8f1e8110376
  | 7, 1, 12 => 0xdff76d3f3daf63c7a14a80037fd3ebd8f14a23884700000dff4faf63c5288e60037fd3ebd8f2217a14a700000dff4faf63c86cec60037fd3ed1af63c7a0c170037fd534f8f1e85284470037fd3e3c88de85284470037fd3f0faf63c7a13470039ddff4faf68a8f1e870037fd3ebda2a3c6454a70037faf63c7a14a3041c700395dff4faf63c7154a700395dff4faf5e85286c70037fd3ebd8f1e85280670037fd3ebd8f1e83f4ec7
  | 7, 1, 13 => 0xdff4faf6ad8f22c7a14a80037fd3ebd8f1e84686c70039ddff4fbfebd8f1e870037fd3ebd8f1e85285e700000dff4faf63c7a10760037fd3edeaf63c7a0ec70037fd6b4faf63c7a14a700000dff4fba2bd8f1e8600000d3ebd8f1e84d00c60037fd3e3c7a14a3044470039dd3ebd8f1e85280c7dff4faf63c7a1c5528c180037fd3ebd8f1985288e70037fd3ebda2a3c7a05270037fc6abd8f1e85281c70037fdeb4faf63c7a14a7
  | 7, 1, 14 => 0x37fd3ebd8f1e84d00c700385dff4faf63c7a14a7dff4faf63c7a198528a180037fd3f0faf68a8f1e870037fd3effaf63c6bd4a70037fd3ebd8f1e8528a170037fd3e468f1e85284470037faf63c7a14a3f41c70037fd3ebd8f1e8528aa70037fd3ebd8f2117a19870037faf6428f1e85281c70037fd3ebd8f1e83b06c70037fd3f1a8f1e85284470037fda34faf63c7a14a700000dff4faf63c845e8600000dff4faf63c7a15d6
  | 7, 1, 15 => 0xdff4faf63c7a131600000d3ebda2a3c7a00c60034fc3ebd8f1e85280c70037fd3ebd8f22c5288e7dff4faf63c7a14a428d2800000dff4faf63c81de860037fd3f0faf63c5d14a70037fd3ebd8f1e83048e70037fd3e3c7a14a3f44470037fd3f3daf63c7a11670034faf63c7b1e85280c70037fd3ef4af6ad8f1e8700000e773daf63c7a14a600391dff4faf63c7a13d70037fdc34faf63c7a134700000dff4faf63c528986
  | 7, 2, 0 => 0xdff4faf63c7a14a304b7800000dff4faf63c7a0b760037faf63c7a14a1b01c70037fd3e3c7dde8528447dff4faf6518f1e8528c1800000dff4faf6518f1e86dff4faf6ad8f1e85284480038bdff4faf63c7154a70038bdff4faf5e85286c700390dff4faf63c7a14a700383dff4faf63c7a14a70037fd3f0fbfebd8f1e870037fd3ebd8f1e8428c170037fd3ebd8f21b7154a70037fd3ebd86de85286c70037fd3ebd8f1e8528e87
  | 7, 2, 1 => 0x392dff4faf63c7a14a70037fdc34faf68a8f1e870037fd3ebda923c7a0ec70037fd3ebd8f1e86594a70037fd3ebda2a3c7a00c70037fd3e3c7a14a1b04470037fd3ebd8f2137a14a70037fd3ebd8f1e86613470037fd3ebd8f1e85c14a7dff4faf63c7a14a4d0c180037fd3ebda923c7a11a700000dff4faf63c7a13460039ddff4faf63c7a14a70039ddff3daf63c7a14a700000d3effaf63c7a00c60037fd3ebd8f1e8304b37
  | 7, 2, 2 => 0xdfebd8f1e83b01c60037fd3ebd8f14a2381c7e677fd3f3daf63c7a14a800370d3ebd8f1e85280c70037fd3ebd8f1e85289370037fd3ebd8f1e85291370037fd3f19af63c7a14a70037fd3ebd8f14a2384470037fd3ebda4a3c7a14a700000dfebd8f1e84681c60037fd634faf63c7a0c1700000dff4fbc2bd8f1e860038adff4faf63c7a14a70037fd3ebdab63c7154a70037fd3ebdab5e85286c70037fd3ebd8f1e8528527
  | 7, 2, 3 => 0x391dff4faf63c7a0c17dff4faf63c879e8528c1800000dff4f8f1e84684460037fd3ebd8f1e87151a70037fd7f4faf63c7154a70037fd7f4faf5e85286c70037fd3ebd8f1e85281770037fdc34fbfebd8f1e8700384dff4faf5e85286c70037fd3ebd8f14a4688e70037fd3effaf63c7a00c70037fd3ebda0a3c7a14a70037fd3ebd8f1e8528e170037fd3ebd8f1d97154a70037fd3ebd7a1d95286c70037fd3ebd8f1e8529167
  | 7, 2, 4 => 0x37fd3ebda2a3c7a1987dff4fcf6bd8f1e85d14a800000dff4faf54a2386c60037fd674faf63c7a0ec7dff4faf68a8f1e8528c1800000dff4faf63c7a0e3600000dff4faf68a8f1e860037fd3f0faf63c7a14a70037fd3ebd8f1e8528fb700000dff4faf63c7a191600000dff4f8f1e83b04460037fd3ebd8f1e85741c70037fd3ebd8f1e8714ec70037fd3ebd8f1ec7a14a70037fd3ebd8f14a3b08e700391dff45af63c7a14a7
  | 7, 2, 5 => 0x353d3ebd8f1e85280c7dff4fbfebd8f1e8528c1800000dff4faf63c7a1af60037fdd34faf63c7a14a70037fd3ebd8f1e852874700000dff4fbfebd8f1e860034faf63c7a1985280c70037fd574faf63c7a14a70037fd3f17af63c7a14a700000d3ebd8f1e85280c60037fd3ebd7a14a1b05e7dff4fcf6bd8f2237a14a80037fd3ebd8f2177a14a700000dff78a923c7a14a60037faf6a48f1e85281c70037fd3ebd8f22c7a1347
  | 7, 2, 6 => 0x37fdcb4faf68a8f1e870037faf63c7a1c55281c70037fd3f0baf63c7a14a7dff4faf69f8f1e8528c1800000dff4fc3e3c6614a600399dff4faf63c7a0c17dff4faf63c7a14a304ad800000dff4faf63c7a0ad60037fdc34faf63c7494a70034faf63c7a14a030057dff4fcf6bd8f1e8528c18dff4fc66bd8f22c7a14a80037fd3ebd8f1e85288a70037fd3effaf63c7a19870037fd3ebd8f1e8528dd70037fd3ea48f1e8528447
  | 7, 2, 7 => 0x391dff4faf63c528ec70037fd3e3c7a1c552844700395dff4faf63c7794a70037fd3ebd8f1e84d01c70037faf63c7a15d5281c70037fd3ebd8f21d7a14a70037fd3ebd8f1e85283770037fd3ebda2a3c8b1e870037fd3ebd8f1e84d04470037fdc34faf63c7a14a70037fd3ebd8f1e85284970037fd3ebd8f1e85280c7dff4fcf71aaf63c7a14a800000dff48af63c7a14a600000dfe3c7a14a1101c60037fd3ebd8f1e8528047
  | 7, 2, 8 => 0xdff4faf63c52886600000dff4faf5e84d06c60039ddff4faf63c7154a70039ddff4faf5e85286c70037fd3ebd8f16d5288e70037fd3ef0af63c7a11a70037fd3effaf63c8b1e870037fd3ebd8f2237a0c170037fd3ebd8f1e84d0ec70037fd3ebd8f2227a14a70034faf63c8b1e85280c700000dff4faf63c7494a60037fd3ebd99a3c879e8700390dff4faf63c7154a70037fd3ebd8f1e84d11a70037fd3ebd8f1e85d0c17
  | 7, 2, 9 => 0x37fd3ebda2a3c7a04470037fd3f4baf63c7a14a70037fd4f4faf63c7a14a70037fd3ebd8f1e85294670037fd3ebd8f1e85284c70037fd8b4faf63c7a14a70037fd3ebd8f1e86614a70037fd3ebd8f1c56594a700000dff4faf68a7a0fd600399dff4faf63c7a14370037fd3ebd8f1e852884700000dff4faf63c7a14a60037fdc34faf6237a14a700370db74faf63c7a14a70037fd3ebd8f1e8764e8700000dff4faf63c715346
  | 7, 2, 10 => 0x37fd3ebd8f1e85cd4a7dff78d3ebd8f1e8528c180037fd3ebd8f1e8468e3700391d3ebd8f1e87654a70037fd3ebda2a3c7a11a70037fd3f37af68a8f1e87dff4faf63c7a14a304b180037fd3ebd8f14a4288e70037fd3ebd8f21e7a0ec70037fd3ebd8f1e85281570037fd3ebda2a3c7a01c70037fd3f1aaf63c7a0c17dff67d3ebd8f1e8528c180037fd3ebd8f1e85280570037fd3f3caf63c7a14a70037fd3ebd8f21e7a11a7
  | 7, 2, 11 => 0x37fd3ebd8f1e83f4c170037fd3effaf63c7a01c70037fd3ebd8f21a7a13470034faf63c7a14a4680c700000db74faf63c7a14a60034faf63c7a14a0700c7e577fd3ebd8f1e8528c180037fd3effaf63c7a04470037fd3ebdada3c7a14a70037fd3ebd8f1e83b0e370037fd3ebda2a3c7a0ec700000dff4faf6297a14a60037faf63c7a14a4d01c70037fd3ebdace3c7a14a70034faf63c7a14a1100c70037fd3f16af63c7a14a7
  | 7, 2, 12 => 0xdff4fbcebd8f1e8600000dff4faf65e8f1e860037fb0ebd8f1e85281c70034faf63c7a14a3b00c70037fdf34faf63c7a14a70037fd3e3c7a14a4d044700000dff4faf6738f1e860037fd3effaf63c7a11a70037fd3f37bfebd8f1e870037fd3ebd8f174528ec700000dff4faf63c714e3600000dff4faf68a8f1c560037fd3f0faf63c7154a700000dff4faf68a7a06c60037fd3f0faf5e85286c70037fdcb4faf63c7a14a7
  | 7, 2, 13 => 0x37fd3ebd8f1e86d14a70037fd574faf5e85286c70037fd3ebda7e3c7a11a70037fd3effb92bd8f1e870037fd7f4faf63c7394a70037fd3f3daf63c7a0ec7dff4faf63c7a14a3b0dd800000d3ebd8f1c55280c600000d3ebd7a14a1b00c600000dff4faf6327a14a600399d3ebdab63c7a14a70037fd3f0eaf63c7a14a70037fd3effaf63c7a0ec70037fd3ebd8f22c7a14a70037fd3f3daf63c7a11a700000dff4fc6a1e7a14a6
  | 7, 2, 14 => 0x37fd3ebd8f1e83046c700391dff4faf63c5288e70037fd3ebd99a3c7a14a70037fd3ebd8b1e85d14a70037faf68a8f1e85281c700000dff4faf63c660ec60037fdc34faaa3c7a14a70037fd3ebda3a3c7a14a70037fd3ebda7e3c7a0ec700382dfebd8f1e85281c70037fd3ebd8f1e85282770037fdb74faf63c7a14a70037fd3f07af63c7a14a70037faf63c879e85281c700000dff4fbfebd8f1c5600000dff4fbfebd7a06c6
  | 7, 2, 15 => 0x37fd3ebd8f1e85284470037fbfebd8f1e85281c70037fd3e8a8f1e85284470037fdc34faf63c7154a70037fdc34faf5e85286c70037fd3ebd8f1c55280c70037fd3ebd7a14a1b00c70037fd3ebd8f1e84d08e70037fd3ebd8b2237a14a7dff4fcf6bda923c7a14a80037fde34faf63c7594a70037fd3f0baf63c7154a700000dff4fbd2bd8f1e860037fd3e3c879e8528447dff4faf63c879e87154a80037fd3ebd8f1e876d4a7
  | 7, 3, 0 => 0x399dff4faf63c5288e700386dff4faf63c7a0c170037fd3f3d8f1e85284470037fd3ebd8f1e8528ec70037fd3eff8f1e85284470037faf69f8f1e85281c70037fd3ebd8f1e85291a70037fd3f37af63c7a14a700000dff4faaa3c7a14a6e2f7fd3ebd8f1e8528c180037fd3ebd8f1e85281270037fd3ebd8f1e85281c70037fcf6bd8f1e85281c7dff4faf63c86de8528c180037fd3ebd8f1e84d10a70037fd3ebd8f1fa7a14a7
  | 7, 3, 1 => 0xdff4faf63c7f9e8528c180037fd3ebda2a3c7a08e7dff4fc3ebd8f1e85288e80037fd3ebd8f1c56614a70037fd3ebd7a1985286c70037fde34faf63c7a11a70037fd3e9f8f1e85284470037fd9f4faf63c7a0ec700000dff4faf63c7154a60037fd3ebd8f1e852914700000dff3daf63c7154a600000dff4faf5e85286c60037fd3ee4af63c7a14a7dff4faf63c7a14a304bc800000dff4faf63c7a0bc60037fd9f4faf63c7a11a7
  | 7, 3, 2 => 0xdff5fd3ebd8f1e8528c1800000dff4faf66f8f1e860037fd3effaf63c7a08e700391dff4faf63c7a13470037fd3ebda2a5f8f1e87dff4faf63c7a1d9528c180034faf63c7a14a2380c700395dff4faf63c7a0ec70037fd3ebd8f1745288e700393dff4faf63c7a14a70037fd3ebda2a3c7a10a700395dff4fada3c7a14a70037fd3ebda923c7a0c170037fde34faf63c7a0ec700395dff4faf63c7a11a7dff4faf6ad8f1e8528c18
  | 7, 3, 3 => 0x37fd9ebd8f1e85281c7dff4faf63c7a174528aa80037fd3ebd8f14a3048e70037fd3ebd8f21a7a14a70037fd3ebd8f1e83b0e070037fd3ed1af63c7a14a70037fd3f0daf6ad8f14a70037fd3effaf63c7a10a7dff4fcf6bda8e3c7a14a80037fd3ebd97a3c7a0ec70037fd3ebd8f21c7a14a70034faf63c7a14a4280c700000dff4faf68a8f19160037fd3ebd9e63c7a14a700000dfebd8f1e83041c60037fd3ebd8f2235288e7
  | 7, 3, 4 => 0x37fd3ebd8f1e85280d70037fd3f1aaf63c5288e70037fd3ebd8f1e85280270037fd3ebd8f1e85292770037fd3f0faf63c7a11370037fde2bd8f1e85281c700000dff4faf63c7a05e60037faf63c7d1e85281c70037fd3ebd8f1e852908700398dff4faf63c7a14a70039ddff4faf6387a14a70037fd3ebd8f22c7154a70037fd3ebd8b1e85286c70037fd3ebda663c7a14a700000dff4f8f1e83044460037fd3ebd8f1e8714c17
  | 7, 3, 5 => 0x37fd3ebd8f1e85281870034faf63c7a14a03008700000dff4fbfebd8f1af600396dff4faf68a8f1e870037fd3ebd8f1e85b54a70037fd3ebd8f1e85283c700391dff4faf68a8f1e870037fde34f8f1e85284470037fd3ebd8f1e84d0c770037fd9f4faf63c7a127700399dff4faf63c7a134700000dff67af63c7154a60037fd3ebd8f2077a174700395dfebd8f1e85281c70037fd9f4f8f1e85284470037fd934faf63c7a14a7
  | 7, 3, 6 => 0x37fd3e3c7a14a1104070034faf63c7a1535280c70039bdff4faf63c7a14a70037fd3ead8f1e86614a70038bdff4faf63c7a0ec70037fd3ebd8f1e85288e70037fd3ebd8f21b7a0ec700391d3ebd8f1e85280c70037fd3ebd8f14a2388270037fd3ebd8f14a2388670037fd3ebd8f14a3f48e70037faf63c7a14a0701470038bdff4faf63c7a11a700395dff4f8f1e85284470037fd3ebd8f21b7a11a70037fd9b4faf63c7a14a7
  | 7, 3, 7 => 0x37fd3ebd9463c7a0c170037fd3ebd8f2237a13470037fd3ebd8f1c55281c700387dff4faf63c7a14a70037fd3ebd7a14a1b01c70037fd3ebd8f1e85290a70037fddb4faf63c7a14a7dff4fcf6bd8f21e7a14a800000dff4faf63c7a0e86dff4faf63c7a1985288e80037fd3ebd7e9e85286c70037fd3ebd8f1c55284470037fd3ebd7a14a1b04470037fd3ebd8f1e85d13470039ddff4faf63c7914a700391dff4fbfebd8f1e87
  | 7, 3, 8 => 0x37fd3ebd8f1e84d0c17e777fd3ebd8f1e8528c180034faf63c7a14a0300970037fd3eff8f1e85290a70037fd3ebd8f1e8528b3700000dff4faf63c6454a600399dff4faf68a8f1e870037fd3ebd8f1c5528ec70037fd3ebd7a14a3b06c70037fd3ebd8f1e8304b770037fd3ebdab63c7a11a70037fd3ebd97e3c7a14a70037fd3ebdabe3c7a14a7dff6ed3f3daf63c7a14a80037fd3ebd8f1c55291a70037fd3ebd7a14a4686c7
  | 7, 3, 9 => 0x399dff4fbfebd8f1e8700000dff4faf69d8f14a60037fd634faf63c7a14a70037fd3ebd8f1e8764ec70037fd3f1aaf63c7a13470038bdfebd8f1e85281c70037fd7f4faf63c7a11a70037faf63c86de85281c700000dff4faf63c7a052600399d3ebd8f1e85280c70037fd3ebd8f1e85289870037fd3ebd8f1e87651a700000dff4faf5c55286c60039ddff4faf63c7a14670037fd3ebdab63c7a0ec70037fd3ebd8f14a2386c7
  | 7, 3, 10 => 0x38bdff4f8f1e85284470037fd3effaf63c7a02c70037fd3ebda2a3c88de870037fd3ebd9fe3c7a14a700000dff4faf63c4688e60037fd3e3c86de852844700000dff4faf6828f1e860037fd3ebd8f1e852808700000dff4faf63c7a116600378dd74faf63c7a14a700000dff4faf63c7a11360037fd7f4faf63c7a0ec70037fd3ebda2a3c7a174700000dff4faf63c6bd4a60037faf63c7a14a0701670037fd3ebd8f2187a14a7
  | 7, 3, 11 => 0x34faf63c88de85280c70037fd3e3c7a1615284470037faf6ad8f1e85281c70037fd3ebda2a3c7a0c17dff4fc3ebd8f1e8528c180037fd3ebd8f1e85281170037fd3ebd8f1e854d4a70037fd3ebda7e3c6614a70037fd3effaf63c7a174700396dff4faf63c7a14a70037fd3ebd8f1e84d0fd700000dff4faf63c3b08e600391dff4faf63c7a14a70034faf63c7a1745280c700000dff4faf63c7394a60037fd3ebd8f21e7a0c17
  | 7, 3, 12 => 0x37fd3ebd8f1e85280970037fd3effaf63c7a0c170037fd7ebd8f1e85281c700000dff4faf6387a14a60037fd3ebda923c5288e70037fd3ead8f1e85284470037fd3f1aaf68a8f1e870034faf63c7a14a3040c70037fd3ebd8f1e85283e700000dff4faf5e81b05e60037faf63c7a1d95281c70037fd3ebd8f1e85293d700000dff4faf69f5d14a60037fd3effaf63c88de870037fd3ebd8f14a2387f70037fd3ebd8f1e8528647
  | 7, 3, 13 => 0x37fd3ebdae63c7a14a70037fd3ebd8f1e84d06c70034fc6abd8f1e85280c70037fd3ebd8f1e8304ad70037fd3e3c7a1d95284470037fd3ebd8f1e8528cd70037fd3ebd8f1e85280370037fd3f45af63c7a14a70037fd3f3daf63c7a0c170038bd3ebd8f1e85293470037fd3e3c7a14a1103a700000dff4faf63c7794a600000dff4faf63c7a0dd60037fd3ee8af6a48f1e870037fd7ebd8f1e85291a70037fd3ebda763c8b14a7
  | 7, 3, 14 => 0xdff4faf63c7a03760034faf6408f1e85280c70037fd3ebd8f1e85282c7dff70d3ebd8f1e8528c180037fd3ebd8f1e83b0e8700391dff4faf6327a14a7dff4faf63c7a14a3040c80037fd3ebda2a3c7a0fd70037fd3ebda7e3c7a0c170037fd3f1abfebd8f1e870037fd3ebd8f1e8528c770037fd7f4f8f1e85284470037fd3ebd8f2157a14a700399dff4faf63c7a14a700000dfebd8f14a2381c60037fd3ef9af63c7a1347
  | 7, 3, 15 => 0x37fd3ebd8f1c55290a70037fd3ebd7a14a4286c70037fd3effaf63c7a0fd70037fd3ebda2a7e8f1e87e577fd3f3daf63c7a14a800000dff4faf63c7914a60037fd3ebd8f1e85d14a70039ddff4faf63c7a11a700000e477fd3ebd8f0ec600000dff4faf63c7d14a60037fd3ebd8f1e85284d70034faf63c7a14a3f40c700000dfebd8f1e85741c600000dff4f8f14a2384460037fd3ebd8f1c55288e70037fd3ebd7a14a2386c7
  | 7, 4, 0 => 0x37fd3f1a8f21e7a14a70037fd3ebd8f1e8528c170037fd3f0f8f1e86614a70037fd3ebd8f1e85c94a70037fd3ebda2a3c7a06c700000dff4faf63c5b48e600000dff4faf6357a14a60038adff4faf63c7a11a70037fd3ebda723c7a14a70037fd534faf63c7a14a70037fd774faf63c7a14a70037fd3ebd8f2237a14a70037fcf6bd8f2237a14a70039ddff4faf63c7a0ec70037fd3ebd8f2297a14a70037fd3ebda6e3c7a14a7
  | 7, 4, 1 => 0x37fd3f0faf63c7a11a70037fdb34faf63c7a14a70037fd3ebd8f1e8468fb70037fd3ebd8f1e8304b170037fd3f1aaf63c7a14a70037fd3effaf63c7a06c70037fd9f4faf63c7a0c170037fd3ebd8f1e83b0e170037fd3ebda923c7a13470034faf63c7a14a1b00c70037fd3ebd8f2327a14a7dff4faf63c7a198528c180037fd3ebd8f1c552898700000dff4faf63c7a14660037fd3ebd8b21e7a14a70037fd3ebd8f1e8469167
  | 7, 4, 2 => 0x37fd3ebd8f1e85292c700391dff4faf63c7154a700391dff4faf5e85286c70037fd3ebd8f1e8528d5700000dff4fc36bd8f14a60037fd3ebd8f2177a11a700395dff4faf63c7a0c170037fd3ebd9ce3c88de870037fd3f0faf63c7a0ec70037fd3ebd8f1e87494a700000dfebd8f1e84d01c600383dff4f8f1e85284470039ddfebd8f1e85281c70037fd3ebd91a3c7a14a70037fd3ebd8f1e85914a70037fde34faf63c7a0c17
  | 7, 4, 3 => 0x34fcf6bdab63c7a14a700000d3ebd8f1e83b00c60037fd3ebd8f1e852882700000dff4f8f1e84d04460037fd3ebd8f1e87153470037fd3ebd8f1e85288670037fd3ebd7a14a1b06470039ddff4f8f1e85284470037fd3effaf63c881e8700000dff4faf63c5d0ec60037fd3ebd8f1e8528fd70039cdff4faf63c7a14a70037fd3ebd8f14a4d08e700000d3ebd8f1e84680c60037fd3ebd9023c7a14a70037fd3ebd90a3c7a14a7
  | 7, 4, 4 => 0x37fd3ebd8f1e84680c700000dff4baf63c7a14a60037fd3ebd8f1e85286270039fdff4faf63c7a14a70037fd3edeaf63c7a14a70037fd3ebd8f1e81103770037fd3ebd9fa3c7a14a700000dff4faf63c7594a60037faf63c7a14a0701770037fd3ebd8f1f77a14a70037fd3ebd8f1e83b0dd70037fd3ebda928a8f1e8700000dff70af6237a14a6dff4faf63c7a14a468cd8dff4faf63c8b1e8528c180037fd3ebd8f1e8529437
  | 7, 4, 5 => 0x37fd3ebd8f1e85286c7dff4fcf6bdab63c7a14a800399dff4faf63c7154a70037fd3ebd8f1e83b00c700399dff4faf5e85286c70037fd3effaf6a48f1e870037fd3ebd8f1f45281c70037fd3f12af63c7a14a70037fd3ebd8f21e5288e700000dff4faf6668f1e8600000dfebda2a3c7a01c60037fc3ebd8f1e85281c70037fd3ebd9aa3c7a14a70034faf6a48f1e85280c70037fd3ebd8f1e85294070037fdc34faf63c7a11a7
  | 7, 4, 6 => 0x37fd3ebd8f21b7a0c1700000e574faf62c7a14a6dff4faf63c7a14a30444800000dfeffaf63c7a01c60037fd3ebd8f1e8714e3700000dff4fa2a3c7a04460037fd3f0f8f1e85284470037fd3ebda2a3c7a1c5700000af63c7a14a0700c600000dff4faf63c7854a60037fd3ebda2a3c5288e70037fd3ebd8f1e85280f70037fd3ec9af63c5288e70037fd3ebd9223c5288e70037fd3ef9af63c7a14a70037fdc34faf63c7a0ec7
  | 7, 4, 7 => 0x37fd3ebd8f1c55d14a700395dff4faf63c7a14070037fd3ebd7a1745286c7dff4faf63c86de8528788
  | 8, 0, 0 => 0xe577fd3ebd8f1e8529f7fde34faf63c7a14a7dff67d3ebd8f1e8529c00dff4faf63c7a0c16dff4faf69f8f1e8529f7fd3f3daf63c7a14a7dff4fbfebd8f1e8529f7fd3ebda2a3c7a14a7dff4faf63c879e8529f7fd3ebd8f1e85293470037fd3e3c7a14a111b7fd3ebd8f1e87154a70037faf63c7a14a071b7fd3ebda923c7a14a70037fd3ebd8f1e83b1800dff4faf63c7a11a6
  | 8, 0, 1 => 0xdff4faf63c7a198529c00dff4faf63c7a14a6dff70d3ebd8f1e8529f7fd3ebd8f1e85280c70037fd3effaf63c7a1800d3ebd8f1e85280c60037fd3ebda2a3c7a1b7fd3f0faf63c7a14a70037fd3ebd8f1e84d1b9ddff4faf63c7a14a70037fd3ebd8f14a239b7fd7f4faf63c7a14a7dff4faf63c7a1d9529f7fd3ebdab63c7a14a7e2f7fd3ebd8f1e8529f7fd3ebd8f21b7a14a7
  | 8, 0, 2 => 0xdff4faf63c7a14a3f5f7fd3f1aaf63c7a14a7dff4faf63c7a14a305f7fd3ebd8f2237a14a7dff4faf63c7a174529f99dff4faf63c7a14a7e477fd3ebd8f1e8529f7fd3ebd8f1e85290a7dff4faf63c7a14a239c00dff4faf63c7154a60037fd3ebd7a14a1b1b7fd3ebd8f1e8528ec7dff4faf63c7a14a469f7fd3ebd8f1e85281c7dff4faf63c7a14a111f7fd3ebd8f22c7a14a7
  | 8, 0, 3 => 0x37fd3ebd8f1e85286c7
  | 9, 0, 0 => 0xdff4faf63c7a14a6
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x781fbf000000079e7c00000066597200000019a68d00000078618300000007e040000000001fc000000000003f
  | 0, 1 => 0xff008000000000ffffffff0000ff8000000000007fffff0000007fffff0000007fffff0000007fffc00000007fe03f
  | 0, 2 => 0xff0000003f0000ff00003f00f0f080003c00cccc80003200333319a68d00333300000d000f0f00000300ff00ffffff
  | 0, 3 => 0xfffff861bf00ffff87e07f00ffff801fff00ffff80003f00ffff80003f00ffff80003f00ffff80003c00ffff800000
  | 0, 4 => 0x1f000f000180ff00008000401c0000800040e3ffff80003fe300007fffffe3000000000000ffffffffff00ffffffffc0
  | 0, 5 => 0xe300337fffffe3003319a68de30033001fc0e30033000680e30033000000e30000000680e000300006001f000f786183
  | 0, 6 => 0x1c00cc8019401c00cc8000001c00000019400000c0801840ff003f000780e3ffff8006bfe3333300068de300ff800680
  | 0, 7 => 0xff00ff001fc0ff0000001fc01c00ff801fc00000ff001f80e000f0879e7ce000f0801e401ccccc8019721c00cce65972
  | 0, 8 => 0xff00fff87fc3ff00ff87ffc0ff00ff801fffff00ff801fc0ff00ff801fc0ff00ff801f80ff00ff801e40ff00ff800000
  | 0, 9 => 0xe030000180001f0f007861831f0f00006000ffffff801fffffff00001fffffffff801fc0ff00ffffffffff00ffffe03f
  | 0, 10 => 0xe3333301a00de3ff0081a000e333007fffffe3330019a68de3330007e040e3330001a000e33300000000e3000001a000
  | 0, 11 => 0x1ccc00e659721ccc008640401ccc008000001c000006404000c000860040ff3f0001e000e3333301a680e3ffff81a03f
  | 0, 12 => 0xffff0007e040ff000007e0401cff0087e04000ff0007e000e0f000879e7ce0f0008780401ccccc8659401ccccc864072
  | 0, 13 => 0xffff00ffe1c3ffff0087ffc0ffff0087e07fffff0087e040ffff0087e040ffff0087e000ffff00878040ffff00800000
  | 0, 14 => 0x30303000000ffffff87ffc000ffff07ff80ffffff87e07fff00ff07e07fffffff87e040ffff00ffffffffff00f81fbf
  | 0, 15 => 0x1c0c0c604102e3330319a081e3033318268103333318208d030f0f18208303030319a68d030303786183030303182081
  | 1, 0 => 0x1f0c0c7861821f00007861801c0f0c786103000f007860031c0c0f78418300000f7801831ccc0ce641421c0ccce05942
  | 1, 1 => 0x1f0f0f7861bf1f0f0f7861831f0f0f7861801f0f0f7860031f0f0f7801831f0f0f0000001f0f007861831f000f786183
  | 1, 2 => 0x1ff0f0f861bc1f3f3f78618f1fff0ff861831f0ffff861831f0f0f7fffff1f0f0f079e7c1f0f0f7fe1c31f0f0f787fc3
  | 1, 3 => 0xfffffff867bfff3f3f78678fff0ffff86783ff0f3f787fc3ff0f3f786783ff0000786780ff0f0f7861831ffffff861bf
  | 1, 4 => 0xfffffff9e1bfff3f3f79e18fffff0ff9e183ff3f0f7fe1c3ff3f0f79e183ff000079e180ff0ffff87fc3e00ff0f87e43
  | 1, 5 => 0xe0f0f081863ce03030079e7ce0303001860ce03030000000e00000018600ffff0fffe1c3e0f00fff81c3ff3f3f79e783
  | 1, 6 => 0xe3000019a680e3000000000000333319a68de0333019a60d00330019a00de0303319868d00003318068d00000018000d
  | 1, 7 => 0xe3333319a00de3333318068de3333301860ce33333000000e3330019a68de3003319a68de3303019a68ce300007fffc0
  | 1, 8 => 0xe333337fffffe33333665972e3333379e78fe333331fe6cde3333319bfcde3333319a6bfe3333319a68de3333319a680
  | 1, 9 => 0xff333399a6cde3ffffffffffe3ffff99a6bfe3ffff800000e3cccc99a6b2e33f3f19a68fe3ff3399a68de333ff99a68d
  | 1, 10 => 0x3f78078ffc3c3c61c70effff339fe6cd1ccc339e46cdff3f3319e68dff33ff99bfcd1c33cc99b94dff333f19a78d
  | 1, 11 => 0xfffffff9e7bfff3f3f7fffffff3f3f79e78fff3f3f01860cff3f3f786183ff3f3f000000ff000079e780003f0079e00f
  | 1, 12 => 0xc0000618700000c0061870000000079e7c000000079e4000000006184000000000000000c0000600300000c0001830
  | 1, 13 => 0xc0c087987c00c0c0861e7c00c0c0e6597200c0c086187000c0c086184000c0c086003000c0c080183000c0c0800000
  | 1, 14 => 0x1cc0cc86197000ffff86187f00f0f0879e7c00f0f086187c00cccc86187200c0c0ffffff00c0c0879e7c00c0c0879e70
  | 1, 15 => 0xe333cc61b9321c00cce019720000cc6019320000cc00000000000060190000000060003203c3c39e38f11cccc0865870
  | 2, 0 => 0xc0cce6197200c0cce0193200c0cc86187000c0cc8000000000cc66197200c0c0e6197000000066194000c0c0e61872
  | 2, 1 => 0xcc0066587200c0c0e65870000000665840e3cc336646b21ccc00e6407200cc0066403200cc00000000000000664000
  | 2, 2 => 0x1c00000618401c000000000000cccce6597200cccc66593200ccc0e6587200ccc0e6403200ccc086187000ccc0800000
  | 2, 3 => 0x1ccc00e659401c00cce659401c00007fffff1c00007fffc01c00006659721c00006659401c00006640001c0000601900
  | 2, 4 => 0x1cc0c0e659701cc0c0e659401cc0c08618701cc0c08000001cc0006659701c00c06659701c333366594d1c0c0c665942
  | 2, 5 => 0x1ccc006640321ccc000000001cc0cce659721c00cc6659721c00cc6659401c00cc6019321c00cc0000001c0000665972
  | 2, 6 => 0x1ccccc8640401ccccc8019401ccccc8000321ccccc8000001ccccc6659721cccc0e659721ccc006659721ccc00665940
  | 2, 7 => 0x1ccccce019001ccccce000321ccccc8618701ccccc8618401ccccc8600301ccccc8018301ccccc99a68d1ccccce04102
  | 2, 8 => 0x1ccccce659701ccccce659401ccccce659321ccccce658721ccccce640321ccccce640001ccccce619721ccccce01932
  | 2, 9 => 0x1ccccce7df7e1cccccfe79f31ccccce7f9721ccccce65ff21ccccce6597f1ccccce659721ccccce659721ccccce65972
  | 2, 10 => 0x1cfcfce6597e1ccfcfe659731cffcce659721cccffe659721cccccffffff1cccccfffff21cccccfff97f1cccccfe5fff
  | 2, 11 => 0x1fcccfe659f21cffffffffff1cffffe6597f1cffffe659721cffff80003f1cffff8000001cffcce6597f1cccffe6597f
  | 2, 12 => 0x1f00007e79c01ccfccfe79731ccccffe59f3ffffcce7f9721cffcce7f9721fcfcce67972ffccffe65ff21cccffe65ff2
  | 2, 13 => 0x1ffffffe79ff1fcfcfffffff1fcfcffe79f31fcfcfe659721fcfcff861831fcfcf8000001fccccfe79f21f0f0f7e79c3
  | 2, 14 => 0x1f0ff0007e3ce000f0801e7c0000f0801e7c0000f0001e3c0000f0000000000000001e000000c000183c00000000003c
  | 2, 15 => 0x1e0000c0c086187c00c0c080003c00000006187c00c0c086187000000006184000c00006003ce030f0019e3c
  | 3, 0 => 0xc0f0061e7c00c0c0861e7c00c000061e7c0000f0061e7c0000f0001e3c00c0c0861e7000c0c0801e00000000061e40
  | 3, 1 => 0xc0f0861e7000c0f0861e4000c0f0861e3c00c0f086187c00c0f086003c00c0f0801e3c00c0f086187000c0f0800000
  | 3, 2 => 0xf00000000000000007800000ffff861e7f00ccff861e7f00f0f0861e7c00c0f0879e7c00c0f0861e7c00c0f0861e7c
  | 3, 3 => 0xc0c0878000000000079840000000078000e0f03007863c1ff00f0781bce0f00087807c00f00087807c00f00007803c
  | 3, 4 => 0xf0c086187000f0c080000000f0c007987c00f00007987c00f00007803c00c0c087987c0000c007987c00c0c0879870
  | 3, 5 => 0xf0c087987c00f0c087987c00f0c087987000f0c087984000f0c087983c00f0c087803c00f0c086187c00f0c080183c
  | 3, 6 => 0xf0079e7c00c0c0879e70000000079e4000f0f0079e3c00ffff87987f00ffcc87987f00f0f087987c00f0c0879e7c
  | 3, 7 => 0xf0f087987c00f0f087803c00f0f0861e7c00f0f0801e3c00f0f0079e7c00f0c0879e7c00f000079e7c00c0f0879e7c
  | 3, 8 => 0xe000f0879e40e00000079e7ce00000079e40e00000078000e00000001e00e0000000000000f0f0879e7c00f0f0879e3c
  | 3, 9 => 0xe00000079e7ce0c0c0879e70e0c0c0879e40e0c000079e70e000c0079e70e03030079e4ce00f0f079e43e0f000879e40
  | 3, 10 => 0xe0f0c0879e7ce0f000079e7ce0f000079e40e0f00007803ce0c0f0879e7ce000f0079e7ce000f0079e40e000f0001e3c
  | 3, 11 => 0xe0f0f0861e7ce0f0f0801e3ce0f0f0801e00e0f0f080003ce0f0f0861870e0f0f0f86183e0f0f0800000e0f0f0079e7c
  | 3, 12 => 0xe0f0f0879e7ce0f0f0879e7ce0f0f0879e70e0f0f0879e40e0f0f0879e3ce0f0f087987ce0f0f087803ce0f0f0878000
  | 3, 13 => 0xe0f3f3879e7de0fff0879e7ce0f0ff879e7ce0f0f0ffffffe0f0f087fe7ce0f0f0879ffce0f0f0879e7fe0f0f0879e7c
  | 3, 14 => 0xfff0ff879ffce0f0ff879ffce3f0f3879efce0ffff879e7fe0ffff879e7ce0fff0879e7fe0f0ff879e7fe0fcfc879e7e
  | 3, 15 => 0xfc601f3ee3f3f39fbefde3f3f3879e7ce3f3331fa6bde333f319bebdfffff087fe7ce0fff087fe7ce3f3f087be7c
  | 4, 0 => 0x1cccfce65f7e1cccfc801e3c1cccfce659721cccfc8000001c00f0665f7c1ccccce65f721c0000665f401ccccce6597e
  | 4, 1 => 0x1cfccce659721cfccc8000001cf00067d97c1ccccce7d9721c000067d94000fc0067c03ee0f0fce79f7ee0f0fc879e7c
  | 4, 2 => 0xfcf0f0e7df7cfccccce7df72fc000067df401cfcfce7df7ee0fcf0e7de7ee0fcf0879e7c1cfccce7d97e1cfccc87803c
  | 4, 3 => 0xff0000f8007f00000078003f000000000000000000780000fcfcfce7df7efcfcfc879e7cfcfcfce65972fcfcfc800000
  | 4, 4 => 0x78003f0000f0781fbc0000cc781fb200ff00f81f80000000781f800000000000000000f0781e3f0000cc78193f
  | 4, 5 => 0xff00003c0000ff6019320000ff07e0400000ff0000000000f0781fbf0000cc781fbf000000781fbf000000781f80
  | 4, 6 => 0xff781e3f0000ff78193f0000ff78003f0000ff7800000000ff601f3e0000ff001e3c0000ff001e000000ff00183c
  | 4, 7 => 0xff787fbf0000ff781fff0000ff781fbf0000ff781fbf0000ff781fbf0000ff781fbc0000ff781fb20000ff781f80
  | 4, 8 => 0x1f0fff786183ff00fff81fff1c00fff81fff0000fff81fffe300ff781fbf00fffff81fbf0000fff81fbf0000ff7fffff
  | 4, 9 => 0xe333ff19a68de333ff000000e300ff79bfbfe3333379bf8de3000079bf80e3333379a6bfe030ff799fbf1f0fff787fbf
  | 4, 10 => 0xc0c0fe1ff00000007e1fc000c0c0fe187fff3fff79ffbfe3fffff9bfbfe333ff7fffffe333ff79bfbfe333ff781fbf
  | 4, 11 => 0xcc007e403f00c0fffe1fff00c0fff81fbf00c0ff861e7c00c0ff86187000c0ff8000000000ff7e1fff0000ff781fbf
  | 4, 12 => 0xccf0861e7c1cccccfe597f1cccccf8003f1ccccce659721ccccc8000001c00007e597f1cccccfe59721c00007e5940
  | 4, 13 => 0x1c00007e5fc01c0000781f801c00006659401c000000000000ccfffe5fff00ccff7e5fbf1cccfcfe5f7f00ccf0fe5e7f
  | 4, 14 => 0x1c00ff6659401c00ff0000001cccfcfe5ffe1cc0f0fe5ffc1cccccfe5ff21cccccf81f801ccccce659721ccccc800000
  | 4, 15 => 0x1cccffe659721cccff8000001cccff7e5fff1cccccfe5fff1ccc007e5fff1cc0fffe5fff1c00ff7e5fff1c00ff781fbf
  | 5, 0 => 0x1cccfffe5fc01cccfffe5fbf1cccfffe597f1cccfffe403f1cccfffe1fff1cccfff81fbf1cccffe65f7e1cccff861e7c
  | 5, 1 => 0xf0cc87987c00f0007f803f1fcffffe7fff1cfffffe5fff1cccffffffff1cccfffe5fff1cccfffe5fff1cccfffe5ff2
  | 5, 2 => 0xe000007f9fc0e00000079e4000f0ffff9fff00f0ff87987c00f0ff7f9fbfe0f0f0ff9e7fe0f0f0879e7c00f0ccff997f
  | 5, 3 => 0xe0f0ffff9fffe0f0fff81fbfe0f0ff879e7ce0f0ff800000e000ff7f9fffe000ff079e40e0f0f0ff9ffce0f0f0879e7c
  | 5, 4 => 0xf0007fe03c00cc007fe0320000ffffe0000000007fe000000000000000fcfcffffdfff1cfcffffdfff1cfcccffd97f
  | 5, 5 => 0xff0066403200ff00001fc000ff0000000000f0007fe03f00cc007fe03f0000007fe03f0000007fe00000000078003f
  | 5, 6 => 0xff007e403f00ff0078003f00ff0078000000ff0067c03e00ff0007803c00ff0007800000ff0006003c00ff0000003c
  | 5, 7 => 0xff007fe07f00ff007fe03f00ff007fe03f00ff007fe03f00ff007fe03c00ff007fe03200ff007fe00000ff007f803f
  | 5, 8 => 0xffff00ffe07f1cff00ffe07f00ff00ffe07fe3ff007fe03f00ffffffe03f00ff00ffe03f00ff007fffff00ff007fe1bf
  | 5, 9 => 0xe3ff3319a68de3ff33000000e3ff007fe6bfe333337fe68de300007fe680e0ff307fe63f1fff0f7fe1bf1fff0f786183
  | 5, 10 => 0xff0000000000c0c0fff8700000007ff840ffff3f7fe7bfe3ffffffe6bfe3ff337fffffe3ff337fe6bfe3ff337fe03f
  | 5, 11 => 0xffcc7ff93f00ffc0fff87f00ffc0ffe03f00ffc087987c00ffc086187000ffc080000000ff007ff87f00ff007fe03f
  | 5, 12 => 0x1cccccffe0001ccccce659721ccccc8000001c00007ff9401c00007fe0001c00006659401c000000000000ffccfff97f
  | 5, 13 => 0x1cff007fe03f1cff006659401cff000000001cccccfff97f1c00cc7ff97f1cfcccfff97e1cf0c0fff97c1cccccfff972
  | 5, 14 => 0x1cffccf8193f1cffcce7d97e1cffcc87987c1cffcce659721cffcc8000001cffcc7ff97f1cffc0fff97f1cff007ff97f
  | 5, 15 => 0x1cffccfff97f1cffccfff97f1cffccfff9721cffccfff9401cffccfff93f1cffccfff87f1cffccffe03f1cffccfe597f
  | 6, 0 => 0xe000007ffe40e00000079e4000fff0fffe7f00fff0861e7c00fff07ffe3f1fffcffff9ff1cfffffff97f1cffccffffff
  | 6, 1 => 0xe0fff0fffe7fe0fff0ffe03fe0fff0879e7ce0fff0800000e0ff007ffe7fe0ff00079e40e0f0f0fffe7ce0f0f0879e7c
  | 6, 2 => 0xffff00000000ff007fffbf00ff007fe03f0000ff7fffbf0000ff781fbf0000007fff80fcfffcffff7f1cfffcffff7f
  | 6, 3 => 0x1c0000781f8000ffffffffff00ffff8000000000007fffc0e3ffff7fffbf00ffff7fffbf00ffff7fe03f00ffff781fbf
  | 6, 4 => 0x1c00ff7fffff1c00ff0000001cccccfffff21c00007fffc01c00007fff801c00007ff9401c00007fe0001c00007e5fc0
  | 6, 5 => 0x1cffff7fffff1cffff0000001cffccffffff1cffcc8000001cff007fffff1cff000000001cccffffffff1cccff800000
  | 6, 6 => 0x1cffffffffff1cffffffffbf1cfffffff97f1cffffffe03f1cfffffe5fff1cfffff81fbf1cffffe659721cffff800000
  | 6, 7 => 0xff000019a680ff000000003fff0000000000e0ffffffffffe0ffff879e7ce0ffff800000e000007fffc0e00000079e40
  | 6, 8 => 0xff0000780000ff000067df40ff0000079e40ff0000079840ff0000078000ff0000061e40ff0000001e00ff0000665940
  | 6, 9 => 0xff00007fffc0ff00007fff80ff00007ffe40ff00007ff940ff00007fe000ff00007f9fc0ff00007e5fc0ff0000781f80
  | 6, 10 => 0xff333319a68dff0f0f7fffc3ffff00ffffc0ff00ffffffc0ff00007fffffff00007fffc3ff00007fffc0ff00007fffc0
  | 6, 11 => 0xffccccfffff2ffccccffffc0ffcccce65972ffcccc800000ffcc007ffff2ff00cc7ffff2ffc0c0fffff0ff33337fffcd
  | 6, 12 => 0xfff0f0fffffcfff0f0ffffc0fff0f0879e7cfff0f0800000fff0c0fffffcfff0007ffffcffc0f0fffffcff00f07ffffc
  | 6, 13 => 0xff00ff7fffc0ff00ff781fbfff00ff000000ff00007fffffff00007fffc0ff000078003fff0000000000fffcfcfffffe
  | 6, 14 => 0xffff007fffc0ffff007fe03fffff00000000fff0fffffffffff0ff800000ffccffffffffffccff800000ff00ff7fffff
  | 6, 15 => 0xffffff800000ffffff7fffffffffff000000fffff0fffffffffff0800000ffffccffffffffffcc800000ffff007fffff
  | 7, 0 => 0xffffff861870ffffff99a68dfffffff86183ffffff87e040ffffff801fc0ffffff80003fffffff800000ffffff800000
  | 7, 1 => 0xffffff87987cffffff87803cffffff861e7cffffff801e3cffffffe65972ffffffe65940ffffffe64032ffffffe01932
  | 7, 2 => 0xffffffff9ffffffffffe5ffffffffff81fbffffffff81f80fffffff8003fffffffe7df7effffff879e7cffffff879e40
  | 7, 3 => 0xfffffffffffcfffffffffff2ffffffffffc0ffffffffffbffffffffffe7ffffffffff97fffffffffe03fffffffffe000
  | 7, 4 => 0xffffffffffffffffffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2a8a140000002a8a14000000220810000000088204000000000000000000000000000000000000000000000000
  | 0, 1 => 0x2a8a140000000000000000002a8a140000002a8a140000002a8a140000002a8a140000002a8a14
  | 0, 2 => 0x555500002b00555500002b00505000002800444400002200111108820d0011110000090005050000030000002a8a14
  | 0, 3 => 0x555500002b00555500002b00555500002b00555500002b00555500002b00555500002b00555500002b00555500002b
  | 0, 4 => 0x9000a00018024000080004024000080004000555500002b0000002a8a140000000000000055552a8a3f0055552a8a3f
  | 0, 5 => 0x4100222a8e9441002208868441002200048041002200048041002200048041002200048040002000040009000a000180
  | 0, 6 => 0x2c00888011402c00888011402c008880114024008080104049002a0005804155770004ab411133000489410022000480
  | 0, 7 => 0x6d00aa8015c06d00aa8015c06d00aa8015c04900aa0015806400a0aa9e546400a08014402c44cc8011622c0088a21950
  | 0, 8 => 0x6d00aa8015c06d00aa8015c06d00aa8015c06d00aa8015c06d00aa8015c06d00aa8015c06d00aa8015c06d00aa8015c0
  | 0, 9 => 0x802000010000120a00006000120a000060006d55ff8015eb6d55ff8015eb6d00aa8015c06d00aaaa9fd46d00aaaa9fd4
  | 0, 10 => 0x8233110120098222000120008222002baa1482220009a204822200012000822200012000822200012000822200012000
  | 0, 11 => 0x348800a64850348800844040348800844040348800844040248000840040922a00016000c3222201248082775501202b
  | 0, 12 => 0xb6aa00856040b6aa00856040b6aa0085604092aa00056000a4a000af8a54a4a0008500403c888884514034cc44844062
  | 0, 13 => 0xb6aa00856040b6aa00856040b6aa00856040b6aa00856040b6aa00856040b6aa00856040b6aa00856040b6aa00856040
  | 0, 14 => 0x30303102081ffaaaa8575c0dbaaaa057580b6ff5585606bb6ff5585606bb6aa00856040b6aa00afea54b6aa00afea54
  | 0, 15 => 0x180c0c40410283230311208143032310248103131310208903070710208303030318a285030303102081030303102081
  | 1, 0 => 0x1b0e0e5061821b0a0a5061801a0f0d506103120f05506003190d0f50418309050f5001833c8c0cc441423c0c8cc05142
  | 1, 1 => 0x1b0f0f5061831b0f0f5061831b0f0f5061831b0f0f5061831b0f0f5061831b0f0f5061831b0f0f5061831b0f0f506183
  | 1, 2 => 0x1b5a5a5061a81b1f1f50618b1b0f0f5061831b0f0f5061831b0f0f7aeb971b0f0f7aeb971b0f0f5061831b0f0f506183
  | 1, 3 => 0x5b5f7f5065ab5b1f3f50658b5b0f2f5065835b0f2f5065835b0f2f5065835b0a2a5065801b0f0f5061831b5f5f5061ab
  | 1, 4 => 0x9b7f5f5161ab9b3f1f51618b9b2f0f5161839b2f0f5161839b2f0f5161839b2a0a5161807f0fafd075c3760fa5d07443
  | 1, 5 => 0xc0707009862cc030302b8e1cc0303009860cc03030010408c02020098604bfaf0fd561c3ada50fd501c3db2f2f516583
  | 1, 6 => 0xc3222219a684c32222112480c3333319a68dc2333119a60d82331119a20dc1313319868d41113318868d00111118820d
  | 1, 7 => 0xc3333319a68dc3333319a68dc3333319a68dc33333112489c3333319a68dc3333319a68dc3323219a68cc322223bae94
  | 1, 8 => 0xc333333bae9dc33333332c99c3333319a68dc3333319a68dc3333319a68dc3333319a68dc3333319a68dc3333319a68d
  | 1, 9 => 0xe7333399a6cdc377773baebfc3777719a6afc377771124abc3666619a6a6c3373719a68fc3333319a68dc3333319a68d
  | 1, 10 => 0x49153f58878fd83c3c49c70ef7bb339de6cd7599339cc6cdd33b3319e68def33bb99b7cdae339999b34dcb333b19a78d
  | 1, 11 => 0xdb7f7f59e7afdb3f3f7bef9fdb3f3f59e78fdb3f3f59e78fdb3f3f51658bdb3f3f51658bdb2a2a59e784923f1559e20f
  | 1, 12 => 0x24c0c0a6187024c0c0a61870248080ae9a54248080ae9a54248080a6185024808084104000c0402608300040c0221830
  | 1, 13 => 0x24c0c0ae9a7424c0c0ae9a7424c0c0a6187024c0c0a6187024c0c0a6187024c0c0a6187024c0c0a6187024c0c0841060
  | 1, 14 => 0x2cc0c8a6197024d5d5a6187b24d0d0ae9a7c24d0d0a6187824c4c4a6187224c0c0ae9a7424c0c0ae9a7424c0c0ae9a74
  | 1, 15 => 0x8a66cc6339322c44cce219720844cc6219320844cc40112208008862191000444462083227c3c3b638f134c8c0a65870
  | 2, 0 => 0x2cc4cce619722cc4cce619722cc4cce619722cc4ccc411622cc4cce619722cc0c8e619702c8088e6195024c4c4e61872
  | 2, 1 => 0x34ccc4e6587234c8c0e65870348880e6585051cc66664cb234cc44e6487210cc4466483210cc44444022108800664810
  | 2, 2 => 0x3c8888e659503c8888c451403ccccce6597218cccc66593234ccc4e6587234ccc4e6587234ccc4e6587234ccc4c45062
  | 2, 3 => 0x3c8888e659503c8888e659503c8888eedb543c8888eedb543c8888e659503c8888e659503c8888e659503c8888e65950
  | 2, 4 => 0x3cc8c8e659703cc8c8e659703cc8c8e659703cc8c8c451603cc8c8e659703cc8c8e659703c9999e659593c8c8ce65952
  | 2, 5 => 0x3ccccce659723cccccc451623ccccce659723ccccce659723ccccce659723ccccce659723cccccc451623ccccce65972
  | 2, 6 => 0x3cccccc451623cccccc451623cccccc451623cccccc451623ccccce659723ccccce659723ccccce659723ccccce65972
  | 2, 7 => 0x3ccccce659723ccccce659723ccccce659723ccccce659723ccccce659723ccccce659723cccccccd3663cccccc45162
  | 2, 8 => 0x3ccccce659723ccccce659723ccccce659723ccccce659723ccccce659723ccccce659723ccccce659723ccccce65972
  | 2, 9 => 0x3ccccceedb763ccccce659723ccccce659723ccccce659723ccccce659723ccccce659723ccccce659723ccccce65972
  | 2, 10 => 0x3cdcdce6597a3ccdcde659733ccccce659723ccccce659723ccccceedb763ccccceedb763ccccceedb763ccccceedb76
  | 2, 11 => 0x3dcccee659f23cddddeedb7f3cdddde6597b3cdddde6597b3cddddc4516b3cddddc4516b3cdddde6597b3cdddde6597b
  | 2, 12 => 0x3f8a8af679d03ecfcdf679733dcdcff659f3beeecce77972beeecce779723ececce679727dcceee65df27dcceee65df2
  | 2, 13 => 0x3fdfdff679fb3fcfcffefbf73fcfcff679f33fcfcff679f33fcfcfd471e33fcfcfd471e33fcecef679f23f8f8ff679d3
  | 2, 14 => 0x525af02afe3c6450f0aa9e7c6450f0aa9e7c4050f02a9e3c4050f00014284000a02a9e140050d02a9a3c0050502a8a3c
  | 2, 15 => 0x6480a0ae9e5424d0d0ae9a7c24d0d0ae9a7c24d0d0ae9a7c24c0c0ae9a74248080ae9a5400d0502e8a3cc070f02b9e3c
  | 3, 0 => 0x64d0f0ae9e7c64d0f0ae9e7c64d0f0ae9e7c64d0f0ae9e7c64d0f0ae9e7c64c0e0ae9e7464c0e0ae9e746480a0ae9e54
  | 3, 1 => 0x64d0f0ae9e7c64d0f0ae9e7c64d0f0ae9e7c64d0f0ae9e7c64d0f0ae9e7c64d0f0ae9e7c64d0f0a61c7864d0f0841468
  | 3, 2 => 0x80f05005002880a0002f8a1464d5f5ae9e7f64d5f5ae9e7f64d0f0ae9e7c64d0f0ae9e7c64d0f0ae9e7c64d0f0ae9e7c
  | 3, 3 => 0xa4e0c0af9a74a4a080af9a54a4a080af9a54c0f0702f8e3c89f05a2f8bbca4f050af8a7ca4f050af8a7c80f0502f8a3c
  | 3, 4 => 0xa4f0d0a71878a4f0d0851068a4f0d0af9a7ca4f0d0af9a7ca4f0d0af9a7ca4f0d0af9a7ca4f0d0af9a7ca4e0c0af9a74
  | 3, 5 => 0xa4f0d0af9a7ca4f0d0af9a7ca4f0d0af9a7ca4f0d0af9a7ca4f0d0af9a7ca4f0d0af9a7ca4f0d0af9a7ca4f0d0af9a7c
  | 3, 6 => 0xe4f0f0af9e7ce4e0e0af9e74e4a0a0af9e54c0f0f02f9e3ca4f5d5af9a7fa4f5d5af9a7fa4f0d0af9a7ca4f0d0af9a7c
  | 3, 7 => 0xe4f0f0af9e7ce4f0f0af9e7ce4f0f0af9e7ce4f0f0af9e7ce4f0f0af9e7ce4f0f0af9e7ce4f0f0af9e7ce4f0f0af9e7c
  | 3, 8 => 0xe4a0a0af9e54e4a0a0af9e54e4a0a0af9e54e4a0a0af9e54e4a0a0af9e54e4a0a0851440e4f0f0af9e7ce4f0f0af9e7c
  | 3, 9 => 0xe4f0f0af9e7ce4e0e0af9e74e4e0e0af9e74e4e0e0af9e74e4e0e0af9e74e4b0b0af9e5ce4a5a5af9e57e4a0a0af9e54
  | 3, 10 => 0xe4f0f0af9e7ce4f0f0af9e7ce4f0f0af9e7ce4f0f0af9e7ce4f0f0af9e7ce4f0f0af9e7ce4f0f0af9e7ce4f0f0af9e7c
  | 3, 11 => 0xe4f0f0af9e7ce4f0f0af9e7ce4f0f0af9e7ce4f0f0af9e7ce4f0f0a71c78e4f0f0851468e4f0f0851468e4f0f0af9e7c
  | 3, 12 => 0xe4f0f0af9e7ce4f0f0af9e7ce4f0f0af9e7ce4f0f0af9e7ce4f0f0af9e7ce4f0f0af9e7ce4f0f0af9e7ce4f0f0af9e7c
  | 3, 13 => 0xe4f1f1af9e7de4f0f0af9e7ce4f0f0af9e7ce4f0f0af9e7ce4f0f0af9e7ce4f0f0af9e7ce4f0f0af9e7ce4f0f0af9e7c
  | 3, 14 => 0xedf0faaf9ffcedf0faaf9ffce5f0f2af9efce4f5f5af9e7fe4f5f5af9e7fe4f5f5af9e7fe4f5f5af9e7fe4f4f4af9e7e
  | 3, 15 => 0x4854fc6a9f3ee7f3f3bfbefde7f3f3bfbefdc3f3733faebdc373f33bbebdf6faf0affe7cf6faf0affe7ce6f2f0afbe7c
  | 4, 0 => 0x7cdcfceedf7e7cdcfceedf7e7cdcfce65d7a7cdcfcc4556a7cd8f8eedf7c7ccceceedf767c88a8eedf543cdcdceedb7e
  | 4, 1 => 0xbcfcdce7597abcfcdcc5516abcf8d8efdb7cbcecccefdb76bca888efdb5490fc546fca3eecf4fcef9f7eecf4fcef9f7e
  | 4, 2 => 0xfcf8f8efdf7cfcececefdf76fca8a8efdf54fcfcfcefdf7ef4fcf4efde7ef4fcf4efde7ebcfcdcefdb7ebcfcdcefdb7e
  | 4, 3 => 0x245555fa8a7f0055557a8a3f00555550002b0000007a8a14fcfcfcefdf7efcfcfcefdf7efcfcfce75d7afcfcfcc5556a
  | 4, 4 => 0x4955ff7a9fbf4950fa7a9fbc4944ee7a9fb64900aa7a9f944900aa7a9f944900aa5015804055f57a9e3f0855dd7a9b3f
  | 4, 5 => 0x4955ff7a9fbf4955ff721dbb4955ff5015ab4955ff5015ab4955ff7a9fbf4955ff7a9fbf4955ff7a9fbf4955ff7a9fbf
  | 4, 6 => 0x4955ff7a9fbf4955ff7a9fbf4955ff7a9fbf4955ff7a9fbf4955ff7a9fbf4955ff7a9fbf4955ff7a9fbf4955ff7a9fbf
  | 4, 7 => 0x4955ff7a9fbf4955ff7a9fbf4955ff7a9fbf4955ff7a9fbf4955ff7a9fbf4955ff7a9fbf4955ff7a9fbf4955ff7a9fbf
  | 4, 8 => 0x5b5fff5075ab6d55fffa9fff6d55fffa9fff6d55fffa9fff4955ff7a9fbf4955ff7a9fbf4955ff7a9fbf4955ff7a9fbf
  | 4, 9 => 0xcb77ff59b7afcb77ff5135abcb77ff7bbfbfcb33bb7bbf9dcb22aa7bbf94c377777baebfc975ff7b9fbf5b5fff7affbf
  | 4, 10 => 0x6dc0eafe9ff46d80aafe9fd424d5d5fe9a7fdb7fff7bffbfcb77ff7bbfbfcb77ff7bbfbfcb77ff7bbfbfcb77ff7bbfbf
  | 4, 11 => 0x10dd557eca3f6dd5fffe9fff6dd5fffe9fff6dd5fffe9fff6dd5fff61dfb6dd5ffd415eb6dd5fffe9fff6dd5fffe9fff
  | 4, 12 => 0x74ddf5fede7f3cddddfedb7f3cddddfedb7f3cddddf6597b3cddddd4516b3cddddfedb7f3cccccfedb763c8888fedb54
  | 4, 13 => 0x7d88aafedfd47d88aafedfd47d88aaf65dd07d88aad455c07dddfffedfff59ddff7edfbf7cddfdfedf7f74ddf5fede7f
  | 4, 14 => 0x7dddfff65dfb7dddffd455eb7ddcfefedffe7dd8fafedffc7dcceefedff67dcceefedff67dcceef65df27dcceed455e2
  | 4, 15 => 0x7dddfff65dfb7dddffd455eb7dddfffedfff7dddfffedfff7dddfffedfff7dddfffedfff7dddfffedfff7dddfffedfff
  | 5, 0 => 0x7dddfffedfff7dddfffedfff7dddfffedfff7dddfffedfff7dddfffedfff7dddfffedfff7dddfffedfff7dddfffedfff
  | 5, 1 => 0xacf5ddff9b7f80f5557f8a3f7fdffffeffff7dddfffedfff7dddfffedfff7dddfffedfff7dddfffedfff7dddfffedfff
  | 5, 2 => 0xeda0aaff9fd4eda0aaff9fd4edf5ffff9fffedf5ffff9fffc9f5ff7f9fbfe4f5f5ff9e7fe4f5f5ff9e7facf5ddff9b7f
  | 5, 3 => 0xedf5ffff9fffedf5ffff9fffedf5ffff9fffedf5ffd515ebedf5ffff9fffedf5ffff9fffedf0faff9ffcedf0faff9ffc
  | 5, 4 => 0x92fa507fea3c92ee447fea3692aa007fea1492aa007fea1492aa00556000fdfdffffdffffdfdffffdfffbcfdddffdb7f
  | 5, 5 => 0x92ff5577683b92ff5555602b92ff5555602b92ff557fea3f92ff557fea3f92ff557fea3f92ff557fea3f92ff557fea3f
  | 5, 6 => 0x92ff557fea3f92ff557fea3f92ff557fea3f92ff557fea3f92ff557fea3f92ff557fea3f92ff557fea3f92ff557fea3f
  | 5, 7 => 0x92ff557fea3f92ff557fea3f92ff557fea3f92ff557fea3f92ff557fea3f92ff557fea3f92ff557fea3f92ff557fea3f
  | 5, 8 => 0xb6ff55ffea7fb6ff55ffea7fb6ff55ffea7f92ff557fea3f92ff557fea3f92ff557fea3f92ff557fea3f92ff557fea3f
  | 5, 9 => 0xd3ff775de6afd3ff775564abd3ff777feebfd3bb337fee9dd3aa227fee94d2ff757fee3f9bff5f7febbf9bff5f5561ab
  | 5, 10 => 0xb6ffd5d5706bb6eac0fffa74b6aa80fffa54dbff7f7fefbfd3ff777feebfd3ff777feebfd3ff777feebfd3ff777feebf
  | 5, 11 => 0x9affdd7ffb3fb6ffd5fffa7fb6ffd5fffa7fb6ffd5fffa7fb6ffd5f7787bb6ffd5d5706bb6ffd5fffa7fb6ffd5fffa7f
  | 5, 12 => 0xbeeeccfffb76beeeccf77972beeeccd57162beaa88fffb54beaa88fffb54beaa88f77950beaa88d57140beffddfffb7f
  | 5, 13 => 0xbeffddfffb7fbeffddf7797bbeffddd5716bbeffddfffb7fbeffddfffb7fbefedcfffb7ebefad8fffb7cbeeeccfffb76
  | 5, 14 => 0xbeffddfffb7fbeffddfffb7fbeffddfffb7fbeffddf7797bbeffddd5716bbeffddfffb7fbeffddfffb7fbeffddfffb7f
  | 5, 15 => 0xbeffddfffb7fbeffddfffb7fbeffddfffb7fbeffddfffb7fbeffddfffb7fbeffddfffb7fbeffddfffb7fbeffddfffb7f
  | 6, 0 => 0xf6aaa0fffe54f6aaa0fffe54f6fff5fffe7ff6fff5fffe7fd2fff57ffe3fbfffdffffbffbeffddfffb7fbeffddfffb7f
  | 6, 1 => 0xf6fff5fffe7ff6fff5fffe7ff6fff5fffe7ff6fff5d5746bf6fff5fffe7ff6fff5fffe7ff6faf0fffe7cf6faf0fffe7c
  | 6, 2 => 0xdbffff5575abdbffff7fffbfdbffff7fffbfdbffff7fffbfdbffff7fffbfdbaaaa7fff94fefffdffff7ffefffdffff7f
  | 6, 3 => 0xffaaaaffffd4ffffffffffffffffffd575ebffaaaaffffd4dbffff7fffbfdbffff7fffbfdbffff7fffbfdbffff7fffbf
  | 6, 4 => 0xffffffffffffffffffd575ebffeeeefffff6ffaaaaffffd4ffaaaaffffd4ffaaaaffffd4ffaaaaffffd4ffaaaaffffd4
  | 6, 5 => 0xffffffffffffffffffd575ebffffffffffffffffffd575ebffffffffffffffffffd575ebffffffffffffffffffd575eb
  | 6, 6 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff77dfbffffffd575eb
  | 6, 7 => 0xffaaaaddf7c4ffaaaad575c0ffaaaad575c0ffffffffffffffffffffffffffffffd575ebffaaaaffffd4ffaaaaffffd4
  | 6, 8 => 0xffaaaaffffd4ffaaaaffffd4ffaaaaffffd4ffaaaaffffd4ffaaaaffffd4ffaaaaffffd4ffaaaaffffd4ffaaaaf77dd0
  | 6, 9 => 0xffaaaaffffd4ffaaaaffffd4ffaaaaffffd4ffaaaaffffd4ffaaaaffffd4ffaaaaffffd4ffaaaaffffd4ffaaaaffffd4
  | 6, 10 => 0xffbbbbddf7cdffafafffffd7ffaaaaffffd4ffaaaaffffd4ffaaaaffffd4ffaaaaffffd4ffaaaaffffd4ffaaaaffffd4
  | 6, 11 => 0xffeeeefffff6ffeeeefffff6ffeeeef77df2ffeeeed575e2ffeeeefffff6ffeeeefffff6ffeaeafffff4ffbbbbffffdd
  | 6, 12 => 0xfffafafffffcfffafafffffcfffafafffffcfffafad575e8fffafafffffcfffafafffffcfffafafffffcfffafafffffc
  | 6, 13 => 0xffffffffffffffffffffffffffffffd575ebffffffffffffffffffffffffffffffffffffffffffd575ebfffefefffffe
  | 6, 14 => 0xffffffffffffffffffffffffffffffd575ebffffffffffffffffffd575ebffffffffffffffffffd575ebffffffffffff
  | 6, 15 => 0xffffffd575ebffffffffffffffffffd575ebffffffffffffffffffd575ebffffffffffffffffffd575ebffffffffffff
  | 7, 0 => 0xfffffff77dfbffffffddf7efffffffd575ebffffffd575ebffffffd575ebffffffd575ebffffffd575ebffffffd575eb
  | 7, 1 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff77dfbfffffff77dfbfffffff77dfbfffffff77dfb
  | 7, 2 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 7, 3 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 7, 4 => 0xffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 930 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_792 : ∀ i, 792 ≤ i → i < 816 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_816 : ∀ i, 816 ≤ i → i < 840 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_840 : ∀ i, 840 ≤ i → i < 864 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_864 : ∀ i, 864 ≤ i → i < 888 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_888 : ∀ i, 888 ≤ i → i < 912 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_912 : ∀ i, 912 ≤ i → i < 930 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 18 912 = true)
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
private theorem wjoin_768_816 : ∀ i, 768 ≤ i → i < 816 → wireDOK i = true := range_split wcheck_768 wcheck_792
private theorem wjoin_816_864 : ∀ i, 816 ≤ i → i < 864 → wireDOK i = true := range_split wcheck_816 wcheck_840
private theorem wjoin_864_912 : ∀ i, 864 ≤ i → i < 912 → wireDOK i = true := range_split wcheck_864 wcheck_888
private theorem wjoin_0_96 : ∀ i, 0 ≤ i → i < 96 → wireDOK i = true := range_split wjoin_0_48 wjoin_48_96
private theorem wjoin_96_192 : ∀ i, 96 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_96_144 wjoin_144_192
private theorem wjoin_192_288 : ∀ i, 192 ≤ i → i < 288 → wireDOK i = true := range_split wjoin_192_240 wjoin_240_288
private theorem wjoin_288_384 : ∀ i, 288 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_288_336 wjoin_336_384
private theorem wjoin_384_480 : ∀ i, 384 ≤ i → i < 480 → wireDOK i = true := range_split wjoin_384_432 wjoin_432_480
private theorem wjoin_480_576 : ∀ i, 480 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_480_528 wjoin_528_576
private theorem wjoin_576_672 : ∀ i, 576 ≤ i → i < 672 → wireDOK i = true := range_split wjoin_576_624 wjoin_624_672
private theorem wjoin_672_768 : ∀ i, 672 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_672_720 wjoin_720_768
private theorem wjoin_768_864 : ∀ i, 768 ≤ i → i < 864 → wireDOK i = true := range_split wjoin_768_816 wjoin_816_864
private theorem wjoin_864_930 : ∀ i, 864 ≤ i → i < 930 → wireDOK i = true := range_split wjoin_864_912 wcheck_912
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_576 : ∀ i, 384 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_576
private theorem wjoin_576_768 : ∀ i, 576 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_576_672 wjoin_672_768
private theorem wjoin_768_930 : ∀ i, 768 ≤ i → i < 930 → wireDOK i = true := range_split wjoin_768_864 wjoin_864_930
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_384_768 : ∀ i, 384 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_768
private theorem wjoin_0_768 : ∀ i, 0 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_768
private theorem wjoin_0_930 : ∀ i, 0 ≤ i → i < 930 → wireDOK i = true := range_split wjoin_0_768 wjoin_768_930
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 930 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_930 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 930 then wireAt i else 0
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
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c0 : span (Z 4) 28 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 28 → Z 4 i = true := span_ok z4_c0
private theorem z4 : ∀ i, 0 ≤ i → i < 28 → Z 4 i = true := z4_b0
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
private theorem z5_c20 : span (Z 5) 29 640 = true := by decide +kernel
private theorem z5_b20 : ∀ i, 640 ≤ i → i < 669 → Z 5 i = true := span_ok z5_c20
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
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 5 i = true := range_split z5_m0_2 z5_m0_3
private theorem z5_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 5 i = true := range_split z5_m0_4 z5_m0_5
private theorem z5_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 5 i = true := range_split z5_m0_6 z5_m0_7
private theorem z5_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 5 i = true := range_split z5_m0_8 z5_m0_9
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 5 i = true := range_split z5_m1_2 z5_m1_3
private theorem z5_m2_2 : ∀ i, 512 ≤ i → i < 669 → Z 5 i = true := range_split z5_m1_4 z5_b20
private theorem z5_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 5 i = true := range_split z5_m2_0 z5_m2_1
private theorem z5_m4_0 : ∀ i, 0 ≤ i → i < 669 → Z 5 i = true := range_split z5_m3_0 z5_m2_2
private theorem z5 : ∀ i, 0 ≤ i → i < 669 → Z 5 i = true := z5_m4_0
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
private theorem z6_c67 : span (Z 6) 32 2144 = true := by decide +kernel
private theorem z6_b67 : ∀ i, 2144 ≤ i → i < 2176 → Z 6 i = true := span_ok z6_c67
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c68 : span (Z 6) 32 2176 = true := by decide +kernel
private theorem z6_b68 : ∀ i, 2176 ≤ i → i < 2208 → Z 6 i = true := span_ok z6_c68
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c69 : span (Z 6) 32 2208 = true := by decide +kernel
private theorem z6_b69 : ∀ i, 2208 ≤ i → i < 2240 → Z 6 i = true := span_ok z6_c69
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c70 : span (Z 6) 32 2240 = true := by decide +kernel
private theorem z6_b70 : ∀ i, 2240 ≤ i → i < 2272 → Z 6 i = true := span_ok z6_c70
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c71 : span (Z 6) 32 2272 = true := by decide +kernel
private theorem z6_b71 : ∀ i, 2272 ≤ i → i < 2304 → Z 6 i = true := span_ok z6_c71
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c72 : span (Z 6) 32 2304 = true := by decide +kernel
private theorem z6_b72 : ∀ i, 2304 ≤ i → i < 2336 → Z 6 i = true := span_ok z6_c72
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c73 : span (Z 6) 32 2336 = true := by decide +kernel
private theorem z6_b73 : ∀ i, 2336 ≤ i → i < 2368 → Z 6 i = true := span_ok z6_c73
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c74 : span (Z 6) 32 2368 = true := by decide +kernel
private theorem z6_b74 : ∀ i, 2368 ≤ i → i < 2400 → Z 6 i = true := span_ok z6_c74
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c75 : span (Z 6) 32 2400 = true := by decide +kernel
private theorem z6_b75 : ∀ i, 2400 ≤ i → i < 2432 → Z 6 i = true := span_ok z6_c75
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c76 : span (Z 6) 32 2432 = true := by decide +kernel
private theorem z6_b76 : ∀ i, 2432 ≤ i → i < 2464 → Z 6 i = true := span_ok z6_c76
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c77 : span (Z 6) 22 2464 = true := by decide +kernel
private theorem z6_b77 : ∀ i, 2464 ≤ i → i < 2486 → Z 6 i = true := span_ok z6_c77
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
private theorem z6_m0_33 : ∀ i, 2112 ≤ i → i < 2176 → Z 6 i = true := range_split z6_b66 z6_b67
private theorem z6_m0_34 : ∀ i, 2176 ≤ i → i < 2240 → Z 6 i = true := range_split z6_b68 z6_b69
private theorem z6_m0_35 : ∀ i, 2240 ≤ i → i < 2304 → Z 6 i = true := range_split z6_b70 z6_b71
private theorem z6_m0_36 : ∀ i, 2304 ≤ i → i < 2368 → Z 6 i = true := range_split z6_b72 z6_b73
private theorem z6_m0_37 : ∀ i, 2368 ≤ i → i < 2432 → Z 6 i = true := range_split z6_b74 z6_b75
private theorem z6_m0_38 : ∀ i, 2432 ≤ i → i < 2486 → Z 6 i = true := range_split z6_b76 z6_b77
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
private theorem z6_m1_16 : ∀ i, 2048 ≤ i → i < 2176 → Z 6 i = true := range_split z6_m0_32 z6_m0_33
private theorem z6_m1_17 : ∀ i, 2176 ≤ i → i < 2304 → Z 6 i = true := range_split z6_m0_34 z6_m0_35
private theorem z6_m1_18 : ∀ i, 2304 ≤ i → i < 2432 → Z 6 i = true := range_split z6_m0_36 z6_m0_37
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 6 i = true := range_split z6_m1_8 z6_m1_9
private theorem z6_m2_5 : ∀ i, 1280 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m1_10 z6_m1_11
private theorem z6_m2_6 : ∀ i, 1536 ≤ i → i < 1792 → Z 6 i = true := range_split z6_m1_12 z6_m1_13
private theorem z6_m2_7 : ∀ i, 1792 ≤ i → i < 2048 → Z 6 i = true := range_split z6_m1_14 z6_m1_15
private theorem z6_m2_8 : ∀ i, 2048 ≤ i → i < 2304 → Z 6 i = true := range_split z6_m1_16 z6_m1_17
private theorem z6_m2_9 : ∀ i, 2304 ≤ i → i < 2486 → Z 6 i = true := range_split z6_m1_18 z6_m0_38
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m3_2 : ∀ i, 1024 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m2_4 z6_m2_5
private theorem z6_m3_3 : ∀ i, 1536 ≤ i → i < 2048 → Z 6 i = true := range_split z6_m2_6 z6_m2_7
private theorem z6_m3_4 : ∀ i, 2048 ≤ i → i < 2486 → Z 6 i = true := range_split z6_m2_8 z6_m2_9
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m4_1 : ∀ i, 1024 ≤ i → i < 2048 → Z 6 i = true := range_split z6_m3_2 z6_m3_3
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 2048 → Z 6 i = true := range_split z6_m4_0 z6_m4_1
private theorem z6_m6_0 : ∀ i, 0 ≤ i → i < 2486 → Z 6 i = true := range_split z6_m5_0 z6_m3_4
private theorem z6 : ∀ i, 0 ≤ i → i < 2486 → Z 6 i = true := z6_m6_0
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
private theorem z7_c34 : span (Z 7) 32 1088 = true := by decide +kernel
private theorem z7_b34 : ∀ i, 1088 ≤ i → i < 1120 → Z 7 i = true := span_ok z7_c34
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c35 : span (Z 7) 20 1120 = true := by decide +kernel
private theorem z7_b35 : ∀ i, 1120 ≤ i → i < 1140 → Z 7 i = true := span_ok z7_c35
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
private theorem z7_m0_17 : ∀ i, 1088 ≤ i → i < 1140 → Z 7 i = true := range_split z7_b34 z7_b35
private theorem z7_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 7 i = true := range_split z7_m0_0 z7_m0_1
private theorem z7_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 7 i = true := range_split z7_m0_2 z7_m0_3
private theorem z7_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 7 i = true := range_split z7_m0_4 z7_m0_5
private theorem z7_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 7 i = true := range_split z7_m0_6 z7_m0_7
private theorem z7_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 7 i = true := range_split z7_m0_8 z7_m0_9
private theorem z7_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 7 i = true := range_split z7_m0_10 z7_m0_11
private theorem z7_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 7 i = true := range_split z7_m0_12 z7_m0_13
private theorem z7_m1_7 : ∀ i, 896 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m0_14 z7_m0_15
private theorem z7_m1_8 : ∀ i, 1024 ≤ i → i < 1140 → Z 7 i = true := range_split z7_m0_16 z7_m0_17
private theorem z7_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 7 i = true := range_split z7_m1_0 z7_m1_1
private theorem z7_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 7 i = true := range_split z7_m1_2 z7_m1_3
private theorem z7_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 7 i = true := range_split z7_m1_4 z7_m1_5
private theorem z7_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m1_6 z7_m1_7
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m2_2 z7_m2_3
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7_m5_0 : ∀ i, 0 ≤ i → i < 1140 → Z 7 i = true := range_split z7_m4_0 z7_m1_8
private theorem z7 : ∀ i, 0 ≤ i → i < 1140 → Z 7 i = true := z7_m5_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18444756159907758080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18444756159907758080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18444756159907758080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [7, 13]⟩, ⟨.and, [6, 14]⟩, ⟨.and, [12, 15]⟩, ⟨.and, [10, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340245696383796183128946363996601057280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340245696383796183128946363996601057280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340245696383796183128946363996601057280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340245696383796183128946363996601057280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_112453__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340245696383796183128946363996601057280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (30 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y true) ≠ renamed (Fin.snoc y' true) :=
    ⟨fun i => (30 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_112453__k11.GateElim.gate_elim 6 renamed true u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18444756159907758080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18444756159907758080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_112453__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_112453__k11

theorem PEqualNP.Outside.V_meta_112453__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340245696383796183128946363996601057280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340245696383796183128946363996601057280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_112453__k11.Seven.upper, PEqualNP.Outside.V_meta_112453__k11.Seven.lower⟩
