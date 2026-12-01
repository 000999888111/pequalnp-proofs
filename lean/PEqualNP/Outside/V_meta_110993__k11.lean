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

namespace PEqualNP.Outside.V_meta_110993__k11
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
def goal_63 : Nat := 0xffffffc0eca0c000ffffffc0eca0c000ffffffc0eca0c000ffffffc0eca0c000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(5, 21), (6, 14), (6, 38), (7, 15), (7, 23), (7, 39), (8, 40), (9, 41), (10, 14), (10, 26), (10, 42), (11, 15), (11, 27), (11, 43), (12, 14), (12, 44), (13, 15), (13, 29), (13, 45), (16, 48), (17, 21), (17, 49), (18, 26), (18, 50), (19, 23), (19, 27), (19, 51), (20, 21), (20, 52), (22, 23), (22, 30), (22, 54), (24, 26), (24, 56), (25, 27), (25, 29), (25, 57), (28, 29), (28, 30), (28, 60), (32, 40), (32, 48), (33, 41), (33, 49), (34, 38), (34, 42), (34, 50), (35, 39), (35, 43), (35, 51), (36, 38), (36, 44), (36, 52), (37, 39), (37, 45), (37, 53)]
def r1sG : List Nat := [5, 6, 6, 7, 7, 7, 8, 9, 10, 10, 10, 11, 11, 11, 12, 12, 13, 13, 13, 16, 17, 17, 18, 18, 19, 19, 19, 20, 20, 22, 22, 22, 24, 24, 25, 25, 25, 28, 28, 28, 32, 32, 33, 33, 34, 34, 34, 35, 35, 35, 36, 36, 36, 37, 37, 37]
def r2sG : List Nat := [21, 14, 38, 15, 23, 39, 40, 41, 14, 26, 42, 15, 27, 43, 14, 44, 15, 29, 45, 48, 21, 49, 26, 50, 23, 27, 51, 21, 52, 23, 30, 54, 26, 56, 27, 29, 57, 29, 30, 60, 40, 48, 41, 49, 38, 42, 50, 39, 43, 51, 38, 44, 52, 39, 45, 53]
def mpG : Nat := 0xffffffffffffff
def pool6G : List Nat := [12245272244264, 14324339189774, 12215308129550, 40802408802352, 20920971955733, 40776892422694, 12189707019790, 7847092424230, 12202624230938, 14444346609192, 12176351110704, 40776606685744, 20985580695573, 38590603074088, 30894172149013, 12215106473498, 7847225399822, 24309884921392, 12202120451354, 30937020248104, 7727118428181, 24297219827221, 24297219698709, 40789490667029, 12150883293710, 27543812446741, 7817463866894, 14375442714133, 40737884738856, 38590468332080, 40712465690662]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 4
  | 5 => 119
  | 6 => 1178
  | 7 => 906
  | 8 => 46
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x9455b41b9267b9f8498f18651a92e803
  | 5, 0 => 0x8156d1007c8731197c2e14667659f05b757ba69d73c90b1871a0a76570e72c426f49b9b86e802cde697d833e69627d7e682ea306645ac18e62531cc85fd9e9c25e56b7345cee7ac55992d946583977d657bccbeb552090cf515079bc4f29cdb14de696cc4d278c124c275b4848ea7d824454f7da441038564296a57f41e2af283e400e993b6f09c73a6844a439457bb631020d6730b4fb2c2f677b792c7b33482b2709222a00d64527d74021256a0d53210111c11fcacef91f44884e1f139f5217a4c53716c368fa16aa4d4d13ac90e712be37ef10b2a5060f6d983b0cce5572090d3fc608ee2e870524cb040432cec1030398b6030086590215714e0208b0e3
  | 5, 1 => 0xff1f9f43fcbe428af8762bb5f6527430f2f2f485f2f2dc26f17046c8e8bb8c7ce727e803e667f866e58d2c81e3c3ff15e28cf92ee1528627df0efc26dd497245d769ce4bd740fb35cf9cdce9cbf7d74ccadbb340c7935186c50eb80fc3c808c7c3158424c1c6d95ec0e147c6bf8cce42bf06c7edbed2e895be72e73fbcb6d387bc2cd059b8bf426bb557cd9cb0b68054afdc8761af500badab732be0a9df76dca905a175a84ab352a753399396431c8b95cac022934fa8ae90ec31d78fc3b2d78e7f1f428be8b39f8b90f41c865b9d3a85eac24b85c62bdf821d2be8
  | 6, 0 => 0xf1d4f220e62efad0e38b01a0e35ce700de3c6b80dd920b80dbe9d660d8980780ce0e7820cb26ec30c8aade10c4f09050c4e1af20c4cfba40c3031440bed97cd0be385490bdb49890bb5193e0aaa7d3a0a9a601f09e33d1b09b87a77094735c20935e1c208aec0ce0890e91d088fc13e087edc3e0871fc6c084de90c07f238ae07e8fdfb07b397130731718306fc084b06d8340c06b19df906aa83e806aa428206a0f18c05f8968a05a0c981053de0eb050bcd99045dd3cc0431f85c032c26c1032bb4cc02cf3d8b0282d72b02620266025e508401d1a7a201cfc98501765b48015e878b00f5e29e00f0f7d200d2cec20083fc0b00276699001d606f00094a57
  | 6, 1 => 0x1d5b138f1c57ee821b3ea75419c2bfe619801457195fc4ba195d11de195ba19d1939724f18f7901a18a57000184b8856183396281824eb0d1801d73117dddf4a17b577ad17a4fc3a1768039c1766b2a617616bc01744290416f2b71316c82cb91692fa081682720416764e001627d0d115c7d8c51578b0061501900414fbe9f214b67c2e1450c3d0144353ac1440bb0014390a691426d7f9141e3945141710ed1406885c1358862012f4feb712dace4412be37ef125b452f1257206612529928123d766411e323be117c6c9f11647fb0112cf0ca1120eaba10db8f9d108d6dfb107ccc2b105df8b210583fa810306e62102a083d0f78671a0f3e842d0f388243
  | 6, 2 => 0x2a348fdd29ee69cb29e98c4a29b13d06293ab39028c57cdb28b09942287f88be287524372856925a27bc766a27a7444d279c61fa277100c22747c8d4271c0af926c3059626b7adad2686b2d4264d853d262c23dc25a9f5f825939c47254d64432512cf27250324b124fc642623e1773223cb270a23c3623923844d1823832d182332c8b52304843e22ed074d22c9969a227d76022251ff682225c94e220ed72c220256a921c625b821bff3c4219f9151215bed4a213a9b19212a005b20f75b5a209e212c2079e93120232cb22012dee11ffca32d1fe8adaf1f5043851f1208151f01a0ae1ef4fbe41eac8e6b1e2b10ba1d9b67cf1d7e276b1d793c9f1d6937b6
  | 6, 3 => 0x372947ae370d76eb36c989cd36a75b3736a468773698c59b363250b43629ec0a35c9ccf035bd609135a90238359e05143571c98535676a72355c5a49353ea5f834ff4d9c34d3cd2334477e9433bb875633905d713334e2be333277b3331d4d4f32ce7636329bd6c532905c9632631be5323f48cf321213ce31c97665316ac360315a4b08313e190830d9089d30cbe07c309c702a306914e63058c0652fd678f22fbb95322f7745ae2ec5bb312e6976b92e672da42e61a2d32e5ce8c32d7c113b2d6cede02d65befb2d40990a2d15b2c82cab5dc82c6fcbe02c65aed72c1706cb2bdc6d1a2bacb5dd2ba593ef2b2d316e2ae09e972add4adb2a9b9dcc2a7ad02c
  | 6, 4 => 0x45e940e345d1d1814596361345846c294572d42b455e58a3455665ca452dd6fb452209ab44809a334444bb3743a44fc6434afcaa430b758943054ed942cb120c41f6af7241d0b38c41ac7d96416702884122f784411f39114114ea4140eb0495406c5d244069bbff405800653fa6ae2d3f8917d63f72ef1b3f6dc2573f4d2ac13f2cff073eb96c723e3495853e2197f13e1787fc3d75b7c83d0964093ca8d1573c9b23ae3c998df33c7d3ccb3c631bf23c144d0b3b97efe33ae911df3ae7d0a73ae393553adf412f3a78491839d94ba639d715a5399f79f5397c2e233974e3e638fd527838ca7f2e3882791f381b167138167ae637f30883378b21f737866f11
  | 6, 5 => 0x53d9e8455358e49b5346aa80530ce41e52e5fe1d5247eb0452384ea75230ad9d51d9883e515e6cf95149c4d6511fcf9450ef70895018a23e4ffd24aa4fbb12c84fb1818e4fa8ae874f9097724f56bb034efc39e04e9b2bc44e55ae654e51bb324e2f67324e2b86574def34be4da018084d6a632d4d5425494d4ed8184d4e38404d2cfd6a4ce105324cc978274c6370904c4ec5324c18075c4c0777b84bd252364b6036db4b213aa84aef72714ae52d904a7193ec4a3fb90b49fdfc164974297e4966ccc349363034490a157348dc2ce348b026f1481a46ba47abf32c478537a34768e364474b72004745c13046d93eaa46c276fb4618114d45f655d745ecefed
  | 6, 6 => 0x60dfba3a605f4d415ff46bb55fd341775fce5da45fb4ab965f634dc05f23304a5ee1a3815ec9a9675e885f865df0df425d9d2f0e5d70589f5d6b6dd35d69a1635d4d5b135d06d9565c8091a95c1c1f025bbfac375b8cab0a5b50cbe55abdb0d15aae4c025a9fccc95a1edad059d783b559417320592ec8b7592e0344592bda1e5918e547591381dd58df139658c3bd3f58b4b28a589808915843f2b0581edb6c57e4acff57d2d91757701574575a7dd1575614875694a49256664db5566162e955e6934e55d85f3c55b48776556673e8550abdec54facecc54d31b00548d40e6546fa0ed544c680f5448f61754454ddb5415a57f541366c4540ce6b3540c6968
  | 6, 7 => 0x6b50fa1b6ab0add56a937e0a6a77798b6a60d4496a4084ac69d97a0969877c0469627d7e695fe4d2692d3cc6692ce4c4690ea34069014ccf68fc363068fc125968d60ea468d384806899b2cf6846f5ca67ade17b679aee0e671e27a76710b3c065acf12965ab0aa865a6801c6592fe756581a161657d22846564cbee6560cf94652362f06521132165116b22650e098b64e4416864cf164964a4742f649790ec648dba39644cb143642a547b6403955063ce05fd63a95cdc63767e4c6370b3346361f6766343286f62d7517862c92c53627534ba626a2d94624a6bf461aa4e7861a79a54615ffae8615a6a8f61313ef861104d2d61040a3a60f263af60e511ce
  | 6, 8 => 0x7a2ddffc7a205e4e7a1b738279fd4a7279dcfad579baccb27926cfa5790614fe78f0a02378ed8fab78eaae9c788e6d49780195037730f7cf771adf5076ed538b76e3448f762b42507601fb9d75f1962675db4fb375b70d8474fb71a574cc0a5b74b3d2c874650d0a745cc01a73c1b73e737be103727e8ec5722597be7206a3bd71f8f1c771930be7715b5fcd70e8ab1970caec667094df4c708a13e570778bd6704b95256f8047b06f7dafcd6eab5bb86e9c42ba6e67fb316e5ee75d6e3bd3816e3690cf6e1a0e3b6e0726606dc5ca206db80caf6db1567c6d07e3fc6cfd091c6cd739f56cccf6586c73f9c46c6352d66c2e63206c02236f6bbc49556b9577d2
  | 6, 9 => 0x89867d528950959a88a54dd58847cad2883bcfd187fe473587cc16fc87bb583487613c02875c9fc48759805b86ee53f28661bed6863c4b9385c92b7c85a6dfa285972e5d859703a08587a68e855bc94d8521f79c84d4a58184bd147584a4658f8478f1b383fda87983edf39383d798bb83cd53da8398f88d8369ee1c833ea17782e5648582d206298284e8cd8273028482435bd3821b434281f8d22381f7e2f181e036f781ac586b81831c858115ff0681029ce380fb55b9809fa5f5808bda1d802683fb7fdc51257f8ce1837f8677f87f3d059f7e685c9b7df672ba7dc42c327d36d36a7d08a3037c8c76107c696c817beb928d7bbcc2a87ae098ff7a74ad4e
  | 6, 10 => 0x96a3b84f969ade58968555589667176a962ced2c9569885d9551033e952d84f8950aceae949861fc9466532b945f04c8945ed843940a0bbf9408ef4b93bf2c8b93a3241d939ead09938889679387f31393733b5993248d5592f8097f92e3794a92b0cdd9923b4d4391fee71291d02bb9919d30bc9183b67291760406916aa19a91544f28913376dd90dff35d90583bbe9054a369901c981a8f867e048f4ff6308f4780bc8f42f14c8ee7445a8ebfe1518e24b6c48e124cfe8e03bf888d7d9de38d5612568d5331338c6cdaab8c22ca0a8c1f30358bf354c18be8b39f8bcca44d8bb322018b67f2148b0dc3298b0d9f6e8af03ffe8a90f35789e2b31789b7e9ab
  | 6, 11 => 0xa6dedfa7a6d91a4fa6ba2feda676892ba6402e78a630f9dba6251607a5f068aaa5eb7ddea5e78c65a52d92a2a42185e1a4105ff6a3c03731a35f9fd5a35701e3a343322fa2845312a26fb27aa252df2ba1d3dba7a1520cffa0e6f21aa0ca0feca07a0ca7a05598a7a04686a99fd456449fa9cfbd9f90bdbe9f6083199f5d440c9e7a808a9e687bc49dc063eb9d83e86f9d07c8ca9cb62c479c64f7779c3e1d799bd032639ba7fa229b7ebdf09b5d5b049afc5c499a9a17399a91fdfd9a8472b59a7eb7879a61b0119a6137be9970388c996f2f4d9941429c993d5a91990f3f6698bb67c19845077598423cb59838bfd697f66f0a97bcbf8d979dde0e96ef79b7
  | 6, 12 => 0xb2c8d210b2b2d4fab2ac420db23e9c82b1acf4cfb18b9d34b1072594b0c28d96b0b59da7b0954e0ab04949e8b043c4f8b032546bb01037e0aff18c23afbff875afbdf924afacd222af855c3aaecef14dae7def00ae761a3eae5f5ab6ae388401adf0db2aadd15b64ada1eb12ad5e3b4dad41bf5ead1a4d52acf202e9acb904a5ac9ed1a0ac37cd3bac0ec2d1ac05f031abcfc589ab905fe6ab857787ab6263abab32ee62aaf3f215aaca9169aabbbd70aab6fb82aa4d5ccaa9f65c2ca9f38682a9e238aca93f0c6fa8fb1b0aa8bef6f2a870f621a858b68fa7af5e17a791a954a7876473a780d10ba76714d6a76625afa74832bda7413c57a7402b2ea6f02346
  | 6, 13 => 0xc188e344c183ea12c13dd85fc10baab8c07d2ccfc07bd4b1c0703ce0c0507792c003e921bfd2d6c8bf7b9903bf49e520bf176b9dbea01cbabe4c855bbe4b7f02be43ef97be1a6529be0a1de6bd9f0e1dbd336f56bcff705abcfc5e97bce4059cbca2df68bc82cd3abc811ed7bc75785abc3b625abbdb6806bb99999dbb1e73e5bb1d02e4bb03698cbaed8d9bbae1668cbab9d668ba7213bfba3f65f1ba07fc03b9cb3344b8d98466b8b723fbb8139d58b7ed4b8fb7d870d8b7b29f24b784a116b74203acb5a988f9b5a724e5b587f407b4ff49ecb4d3b8d7b4b3b0bbb4909cdfb47eb3d7b4124c57b321bfb6b2ef5c37b2e91516b2e55436b2cad819b2c9f5a5
  | 6, 14 => 0xd2098f46d1fba9c4d1f6bef8d1d895e8d19883dbd189894dd1678902d15bca1bd1370472d123383dd0fec72ed069b8bfd046bf35d03fda5ccf14380cceff9216ce64c7f7ce5abbf3cdfd96b0cdd912c5cd537ae8cd4d26edccd6cac3cccbda27cc679555cc5fb16fcb6d6a53caf4afa6ca8ab1a8ca4b97b1ca30b0e2c983ad6ec968eb78c8f46d55c861adecc83ab4abc826c13ac80121c9c7af3e81c73f404fc7261422c719b06ec709aed7c63b577dc606effbc5ebaa19c5938cacc5935825c58dec40c5781243c570937cc4f8b4ddc462f2bcc4573584c44b3c18c444b9b7c3aab6d0c386462ec2f26ad5c26fd132c26d7433c23c1fbfc2278493c1f999d8
  | 6, 15 => 0xdfb2d70adf0b5072df0a453fdebd7a25deba314fde32a814de15b8ecddb835e9dd3e035ddd2e1100dcf881addcd8bc5fdca9a128dc8c2deedc68c8a8dc3bf838dbd0fff0db15c103db126eefdae18d5dda80909dda5e0d86da499a3bda48e215d99c7ca2d99b76ead8fdbd27d8f6c28dd8af0c8ed88dc970d833f3e3d801cf71d7f553e4d7ecf578d7a547b1d775e161d775d268d732f190d6f41cafd6e9ac51d6e942bbd6ae20bad677d6c3d66030a0d643a811d63f1363d634439fd62dfe99d5c70b38d5becfc7d5620d4dd52b32b5d5218509d49a26f2d3ca4879d3b30d2cd3a8cfb7d3988779d3011eefd2a19f05d2594467d2534c70d24421bfd21c960a
  | 6, 16 => 0xee1892baee086729edf6860bede2e58aedd0674eed66af91ed1ce0b4ec469e9cec40473cebf69771eba47f2aeb6d7619eb60b92eeb2b5246eae300c0ead0603cea18acbfe9ff0eade9f56816e9cf6fdfe92ff9f7e8f85e2ae8ee5800e894f86ce73ffacae731a210e6def4f1e6dc491ce6b34bcce6a3e1f4e689cb6ce6742d63e656946ae643407be632b7aee5d8ff68e59f57d4e59f2db7e598f35be546899ce4d2f1c6e4c5bc9de4b7ebd3e4162ea8e3433d8ae3120e08e303f5b9e2ddd790e2d15fd9e298795de28233c5e224fbc1e21c3aa4e1fe0030e1dd8b03e1c42e7fe1933521e16d968be1091038e0d380e5e0c609b9e047c9dbe03b2f70e0015e6e
  | 6, 17 => 0xfb2c1695fac1ce00fab7042cfa407ab6fa0ed644f9aafcbff945d08bf8f42195f8ea9930f8e35ce1f8ce71c0f8c43d05f8c23d90f8b6e0daf8aaeed9f8867918f8762bb5f821d21ff73066ddf720ee6af719df12f69be126f68b4d0af6561caff60e5294f58341b2f55a79e4f50128d5f4e73e58f4d2b85ef48d90fff48d1ed8f486daccf3521ca4f2ef1263f2d60a2cf269d97af21db613f1d18543f1b37782f19d343af16f0b5cf13b4365f1365899f118a607f0e5e0b0f0c0b67ef09f9de4f0642e4df04d1ea8f0354225f027d362f0026914efeea7d8efde14fdefd04255ef924ed6ef493bb6ef492c0bef245c53ef102f1cef102adceee96a41ee7f03c5
  | 6, 18 => 0xffbed04cffacf1c7ff6cf4caff67ebd1ff63f199ff62afe9fe7c009ffe4c734cfe1b79eefe08e54afdff2131fdd331f3fdd2ea63fd4ca64bfcf7cf8afcd77fedfcb0857bfc9d3e49fc7258b5fc2a9b04fc194883fb872f22fb607e87fb57f77cfb42761cfb37048d
  | 7, 0 => 0x10a735d61095f667108d6dfb107e9cd91073d4a310645627105b00a60f1d4f220ee46b7e0ec8db060eaedc2b0e6bec110e239eb20df434990cfc97570cb26ec30cb0c0710c6db15d0c5108db0c1f0e000bbdcae60b8506bb0ab417a50a4423ee0a37662809559fcd092efea2090f95ba08a9cc26089f33cb086460ee07fa652907ca88f707978f740758a4b0072cc77206fc084b06edc883068b880005fd5b980580a2f7053de0eb04d5ab2904b5c5ac04971f27048961b6041f65f1040f9ee503b6595c032f5274027df79d024753ff0232bda80143c5010142391700fce9f100f5e29e00f0f7d200d2cec200bf5a2e00ab104000a9b6ee0028900600276699
  | 7, 1 => 0x241d4e53241544ca23e17732233e2fb2228477082264100421bd913e216e0155216351582151742e20c46e7420bdcc172061d50f20426ff6203d2ca4203c839220349f49201eedab2012dee11fe5ed231fd30aa21fce3c3a1face0891e268b4a1dc4750a1d96888e1d793c9f1ca116c71c4d369a1babc2941b75ba961b27ec1c1abf489a1ab8ea191a8c5d501a3cac251a0381c218fbccf418723762184b8856182129ae16be2ba416a993be16a299131660a9ab14ba503714b33fef148099ea145da40e13b45aae137a88fd13659f5c1318f67212718a3412518a1a123d766411f189ee11cf33d111ce637311bc967a1162bb26110e5d161109cf3b10ba07d3
  | 7, 2 => 0x337bd49d332af0ac32dbd398328c7aad3237c454323545cd31fb38f831c9766531b123d5317830773155c7bc30cbe07c30ad98653058c065302f7f702ff722cb2f7ab1342e672da42e5ce8c32da2f9af2d15b2c82cec9af42c7a8afd2be958a62b832bec2b60b1d12b5a38e42b3059cf2addca162ada44522ac462452aac4f872a9081922a70021029a703d029999734299687c82962d87d293ab3902939234628f9ea3a28d748e828b66c2d28a752cd2844556e27f476ae27bd9fd727bc766a27a2dd1227935e962783a86727624ed4271c0af926e9630d269d98d625f1c52f2527789824fc49b024de895924b442f72484a3232458c7552452cdc42427675d
  | 7, 3 => 0x45dd3277455ae285453eb0fa45315ed0452209ab443626984421c37643839dd5437ad2c4434afcaa4318d0d442d74538425f623e41f7bc0441d1bbf6416bc30e4136a7ba4131bcee4114ea4140cf7f42405b27603fe5749c3faa0f863f904bf93f594dd23f3fdaf63f1cb4233f08f0b43eb2b85e3e3740d13e325e973e1787fc3e0563833df6bcbe3dc3e2e03d96b8da3d4cb3413c87552c3bca0a203bb48dc83b4b41b53b2f7a493b2b78583ae7d0a73aca590b38ed936338a530ae3882791f3800e7bd37f376e3378b21f73728610b3726a6e33702131135ee7aef35a0434c35847f2a354283933499b06f340c034a33cfe40333c9d70033c0338b33ab47e9
  | 7, 4 => 0x56b6aa0b56a42bcf566162e955e5e1475597d1b05547b9d854ebfe0954d31b0053d9c15753cb1d3b53c9293d532813f1530589cf51f3fa1b51940cc75153fc53513ad29950ce331750c8629350b4682e509dca56507949fc505828d05040efe9500fc61b5004196a4fed32064e0075444def34be4cf333df4ce293504c7f67984c6370904c2c42b44c06b8254baae61a4b238a544afeec724a7891e54a3abaf44a13515249f6935349f314bd49d7509b49a63be64926913c490ff18948f3301948a738e64887870648509f2348476cbe47cd49bb47b89e9c479702754769b0084745c13047262b3a470a126f46e268c946aad186468a39f0467a579345ecefed
  | 7, 5 => 0x6645b3a565fdd91265ea6b2765d4c13e65cf800f65b1cc9d6592fe7565440bea64de2bae648dba396424cfef6403955063e804d863ce05fd62ec02f962c48a1a6222d9da61e3275261ae9954617cb57a613ba46160f571d2608d6d446059882c6058469f60507374603a407f600317915fd341775fa7d13f5f8f9c1d5f634dc05ee98ae25ea5d7675e98b8775e75f30c5e3d3ec55e0f9ee25e099f4d5df407db5d1606c25cf912485cf762715c9d32895c89eaf45c64ad2c5c5f41475c5e339a5c49674a5bfab1675acdc93c5ac0007d5aa9db335a9fccc95a2630c359f055ac598009fc592ec8b758f343c758c48c98589acb7d584e7c465795b1c456e50145
  | 7, 6 => 0x7ba446cd7b3afd9f7b301d977aee79cd7ae1cc027a3f5b7a7a3e34e07a1b738279a3ccf5793b92217925775678ed8fab78e5caf7788a0f2b7838102878247a4177c869c377a4d5ec7733446677161f9976e6d03676d6d9ae7634d98b7608388a75a50a60758f9198753e177d751d4ba074cc0a5b73cc3af873c9d6b47333f1ae7306f3a57220167d720dae277202970771c04099717442d67147ddb070caec66709395f47051442e704d82d86f5bd5f76f2c12466f1dcb1d6efccbdb6e67fb316d2c97716c1b06786bd916aa6b528ff76b51130e6a7a24be6a154a566a10869769d97a09698ccbd569312ed568d384806899b2cf68085fc3672bcafc6710b3c0
  | 7, 7 => 0x8dc45a808d69d10f8cd412cf8ca504ad8c2ce74c8c2983ba8b5ee6068b5e8acf8af4ea4189b7e9ab899b077d898ed1d7896d46be89404f1a88a54dd5884a1a7e87a82f6b879233e58786864c871e73af871cce6686e89b8e868fea9e8654e00085a4aeb3859ba7a1856bdd2585678de28533794e851cbea0850f19b084b43a9184a986b684941f58843804988402cd1183cd53da83b40fc9831d3b798285997581e036f781c9af7b8115ff0680a0c4e6804e352d800c08e37fc9e4ab7ed86a567ec4ae837e584d187e26d7447df672ba7df19bd27dcd5ae67d7db69f7d483bb77ce1ccf97cd795267c70acdb7c4e6ee57c30160c7c12c6ab7bbdec157bbcc2a8
  | 7, 8 => 0x9f6e672d9f58456f9f47bbb29ee135369e7a808a9e0905099e0448249dcdfd5f9dc9e95c9d60278a9cd679fa9cc9eb919cb62c479c172ec79afd85b69afc5c499acb4d9c9ab8b7ce9a14481b99eeea2499a208f7997ef51b997cdd4f99595eda9949cbf999330d2b98eb3ddb98c33da398c0fff498995e8e9847b04f983672d697f66f0a978f8c23977d3d9c9716e5d696f293b496dc2e2596d76d9f96a2744c961f70ec95fd810195267c5e94f982ed94f7acee94f0857b94c9b8e9945f04c893d864889387f3139327a54893248d559306df01922d4f2d9224dfdb91865312917853b2907c51c6904ea41b9014d366900c538b8f8d1c798f4780bc8e2d7333
  | 7, 9 => 0xb5183c56b511a1d5b43a8cbdb4368c92b32ec8b4b2c3e744b20d9da0b1ce9eb1b151fdb6b0e3d783b0d55eebb01eb719b01037e0afa94676af969bdaaed4c7cdaec04cbbae9f33ceae7dab5fae5d2921adbee75dacfc9db3acfa5fb3ac4a050dac107241abf8c158abd1ce00abadfb45ab083cc7aaca9169aab824efaab6fb82aaa2ac27aa62649baa5c6920a9578f43a9399454a9219e7ba835d4b7a7e72ad3a77d2f0ea5e78c65a5bbe715a547fd17a52eefeda4ce7f55a49b422ba45ad57fa3c0adf6a33b3f73a2c412e4a28dee75a264a4c8a2421a9da228bd1ea223f2b0a1e0e7dda1537116a13c7f5ea138e8c2a0ca0feca05598a7a0451f0a9fa82ea4
  | 7, 10 => 0xc5dfd410c5c1d921c54ce7a6c54bd80dc5475b0fc532d206c4edefccc4cc410ec44b3c18c4421c25c4222444c40e18f6c3f5a761c3c4d2fec33703dec32c5e84c3210f03c300d66fc26d7433c2605d6dc25502c8c216fef1c200fca8c1e72d5ec18aba8dc11f18b5c0913df2c0804dacc0703ce0c0689cc3c021465fc003e921be855e35be713df6bdc03678bdb3e450bd8d1813bd27e8bbbd1e4c92bca54e74bc770586bc5d01e8bc434c84bc2d8309bc1b571dbbd0007fbb8024b6bb1d02e4baf3eb10baed8d9bba963ebeba07fc03b9fe2550b9cdc7a0b9586fefb917a88ab8bf053ab7f033fdb7760c77b74b3e38b74203acb6c4d658b676c421b665dce9
  | 7, 11 => 0xdb399693dab80af6da86b7b4da1fed82d9a4faf1d9a2ad71d93dbef1d8e0665fd8d80e0bd8d24cefd8b486f5d8af0c8ed7f553e4d70322bed62ae13dd6046ff9d5ca0780d5c7ae39d5bfeeb8d5bea044d541c232d52b32b5d5067746d4a036c4d4823c91d3c8b82fd37a265ed3460116d29d4c98d1fce127d1f6bef8d1f178f1d14559c6cfcea77fcfab6502cf14380ccec24d60ce5e7691ce5abbf3ce1679b9cdffe65ccd974070cd10d5fecc576b08cc35c40ccba5222acb54035dcb157577cafd6bbdcaf3b50fcaae8294ca472c2aca3c7572ca063748c927175ac9202378c85a12cdc8261d77c74e1866c74069bcc73f404fc730abb0c71353fdc6d6c48f
  | 7, 12 => 0xebcf3f33eaf7c09eeae4bbcbeaddbe6feadcbe92ea3a2400ea18acbfe97bcb6ae909a3aee8f85e2ae8e3d4aae8937318e78db220e6a496e0e6a3e1f4e64adac5e5e68811e5c8a6d5e5bf0f32e535fe94e4bbaa12e4716d0fe3b8f07de3b4f0e8e3638e9fe334c597e30e0f1fe27d7739e26f020fe26bf825e1c42e7fe1933521e16a1d4de15485dbe1470e65e1077c27e0cf511de0655558e04f2be7e0015e6edf1e7feedeee27ecdeba314fde5fb41fde5f78ecde00f521ddfaecbadde2ecacddba8595ddb835e9dd64d1eddd53a166dcccb1b4dcc7593ddcad4c27dcaa4c93dc743a4adc657821dc3bf838dc2d1153dc07c560dbfb497ddbacb6aadbab524f
  | 7, 13 => 0xfcd77fedfc3620f5fbdf5e92fbb216adfb75c936fb579f69fa9f5b04fa63ce06fa42ca62fa0265aef9bc3353f978b0ddf91bc0fbf918b0a2f8e49492f8d00aecf8c7eac5f85def00f7d55f41f78bea83f76d0a1af74446bef738a0e1f6a2d07af672b767f62e76c6f529912bf5013eedf50128d5f4e98e04f4b826c9f48d90fff48b452bf2efe03bf2bf0bd8f2b3260af2aa8548f2a2b254f226975ef2184e9af1ca359af1c331a0f1365899f101ad9ef0e60ae7f0cdc61bf050fcfcf002dfd9f0026914efee9e34efea776eef860791ef0811efeecf8610ee4d150fee2bd2d8ee0a67adedb739eced80b709ed750da2ed66da21ec8750edebfb57f7ebf69771
  | 7, 14 => 0xffd2a1d6ffc22430ffbd0a64ff7b92f2ff63f199fea9ff6bfdf88911fd53b015fcf7cf8afcee17a1
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410eb01037e0adbee75dabd1ce00aab824efaab6fb82a93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804e352d75a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe094745c130455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb00f0f7d2
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x555500000000000055005500000000005050505000000000444444440000000033333333000000000f0f0f0f0000000000ff00ff000000000000ffff
  | 0, 1 => 0xcccccccc00000000aaaaaaaa00000000aaaa000000000000a0a0a0a0000000005f5fffff000000005f5f5f5f000000005555ffff0000000055555555
  | 0, 2 => 0xf0f00000f0f000000ff00ff00ff000000ff0000ffff000000ff000000ff00000000ffffffff00000000ffff000000000000ff00ff0000000000f0f0f0f0
  | 0, 3 => 0xcccc0000cccc0000aaaaaaaaaaaa0000aaaa0000aaaa000055555555555500005555000055550000333333333333000033330000333300000f0f0f0f0f0f
  | 0, 4 => 0xffff5555ffff0000ffff0000ffff0000ffff000000000000ff00ff00ff000000ff000000ff000000f0f0f0f0f0f00000f0f00000f0f00000cccccccccccc
  | 0, 5 => 0x55005555555555005500550055005500330033333333330033003300330033000f000f0f0f0f0f000f000f000f000f0000ffffffffffff0000ffffffff0000
  | 0, 6 => 0xff000000ff000000f000f0f0f0f0f000f000f000f000f000cc00cccccccccc00cc00cc00cc00cc00aa00aaaaaaaaaa00aa00aa00aa00aa0055555500555555
  | 0, 7 => 0xffff0000ffff0000ff00ffffffffff00ff00ffff00ff0000ff00ff33ff33ff00ff00ff00ff00ff00ff00ff00cc00cc00ff00ff0000000000ff0000ffff0000
  | 0, 8 => 0xa0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a0555055505550555050555550505555505050505555555550505050505050505030303030303030300ffffff00ffffff
  | 0, 9 => 0xf0f0f0f5f5f5f5f0f0f0f0f0f0f0f0f0f0f0f0f000000000f0f0c0c0f0f0c0c0f0f00000f0f00000f000f000f000f000e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c
  | 0, 10 => 0x11111111111111110fff0fff0fff0fff0ff00ff00ff00ff00f0fffff0f0fffff0f0ff0f00f0ff0f00f0f3f3f0f0f3f3f0f0f0f0fffffffff0f0f0f0ff0f0f0f0
  | 0, 11 => 0x303030303030303022aa22aa22aa22aa22222222aaaaaaaa22222222222222221f1f1f1f1f1f1f1f115511551155115511115555111155551111111155555555
  | 0, 12 => 0x3333333333ff33ff3333333333333333333333333300330033333333000000003333303033333030333300003333000033303330333033303300330033003300
  | 0, 13 => 0x33cc33cc33cc33cc333f333f333f333f3333ffff3333ffff3333cccc3333cccc33333f3f33333f3f33333333ffffffff33333333cccccccc3333333377777777
  | 0, 14 => 0x54545454545454545050f0f05050f0f05050505050505050505000005050000044444444444444443f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c33ff33ff33ff33ff
  | 0, 15 => 0x55555555000000005555550055555500555550505555505055554444555544445555000055550000555055505550555055445544554455445500550055005500
  | 1, 0 => 0x555555555f5f5f5f5555555555ff55ff555555555555ffff55555555555555555555555555550000555555555500550055555555505050505555555544444444
  | 1, 1 => 0x5555ffff5555ffff5555aaaa5555aaaa555577775555777755555f5f55555f5f555555ff555555ff55555555ffffffff55555555aaaaaaaa5555555577777777
  | 1, 2 => 0x5f5f5f5f5f5f5f5f5f5f0f0f5f5f0f0f5f5f00005f5f00005a5a5a5a5a5a5a5a575757575757575755ff55ff55ff55ff55aa55aa55aa55aa555f555f555f555f
  | 1, 3 => 0x88888888888888888888888800000000888800008888000088008800880088008080808080808080777777777777777766666666666666665f5fffff5f5fffff
  | 1, 4 => 0xa0a0a0a0a0a00000a0a0a0a000000000a0a0a000a0a0a000a0a08080a0a08080a0a00000a0a00000a000a000a000a000999999999999999988888888aaaaaaaa
  | 1, 5 => 0xa2a2a2a2a2a2a2a2a0aaa0aaa0aaa0aaa0a0ffffa0a0ffffa0a0f0f0a0a0f0f0a0a0e0e0a0a0e0e0a0a0aaaaa0a0aaaaa0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0
  | 1, 6 => 0xaa000000aa000000a8a8a8a8a8a8a8a8a8a8a8a8a0a0a0a0a8a8a0a0a8a8a0a0a8a88888a8a88888a8a80000a8a80000a8a0a8a0a8a0a8a0a5a5a5a5a5a5a5a5
  | 1, 7 => 0xaaa0aa00aaa0aa00aaa0a0a0aaa0a0a0aaa00000aaa00000aa88aa88aa88aa88aa55aa55aa55aa55aa00aa00aaaaaaaaaa00aa00aa00aa00aa00aa0000000000
  | 1, 8 => 0xaaaa00aaaaaa00aaaaaa0000aaaaaaaaaaaa0000aaaa0000aaaa0000a0a00000aaaa000000000000aaa8aaa8aaa8aaa8aaa0aaa0aaa0aaa0aaa0aaa0a0a0a0a0
  | 1, 9 => 0xaaaaa000aaaaa000aaaa8888aaaa8888aaaa8888aaaa0000aaaa8800aaaa8800aaaa8080aaaa8080aaaa5555aaaa5555aaaa2222aaaa2222aaaa0a0aaaaa0a0a
  | 1, 10 => 0xaaaaaaa0aaaaaaa0aaaaaa88aaaaaa88aaaaaa00aaaaaa00aaaaaa00aaaa0000aaaaa8a8aaaaa8a8aaaaa0a0aaaaa0a0aaaaa0a0aaaa0000aaaaa0a0a0a0a0a0
  | 1, 11 => 0xaaaaaaaaaaa0aaa0aaaaaaaaaa00aa00aaaaaaaaa8a8a8a8aaaaaaaaa0a0a0a0aaaaaaaaa0a00000aaaaaaaa88888888aaaaaaaa55555555aaaaaaaa00000000
  | 1, 12 => 0xaaaaaaaaffffffffaaaaaaaaafafafafaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0aaaaaaaaaaaa8888aaaaaaaaaaaa0000
  | 1, 13 => 0xaaaaffffaaaaffffaaaaffffaaaaaaaaaaaaffaaaaaaffaaaaaafafaaaaafafaaaaaeeeeaaaaeeeeaaaabbbbaaaabbbbaaaaafafaaaaafafaaaaaaffaaaaaaff
  | 1, 14 => 0xafaf0f0fafaf0f0fafaf0000afaf0000afaaafaaafaaafaaaeaeaeaeaeaeaeaeababababababababaaffaaffaaffaaffaaffaaffaaaaaaaaaaafaaafaaafaaaf
  | 1, 15 => 0xc0c00000c0c00000c000c000c000c000bbbbbbbbbbbbbbbbbbbbbbbbaaaaaaaaafafffffafafffffafafafafafafafafafafafafaaaaaaaaafafaaaaafafaaaa
  | 2, 0 => 0xcc00cc0000000000cc000000cc000000c8c8c8c8c8c8c8c8c3c3c3c3c3c3c3c3c0c0c0c0f0f0f0f0c0c0c0c0ccccccccc0c0c0c0c0c0c0c0c0c0c0c000000000
  | 2, 1 => 0xccc0ccc0ccc0ccc0ccc0ccc0cc00cc00ccc0c0c0ccc0c0c0cc88cc88cc88cc88cc33cc33cc33cc33cc00ff00cc00ff00cc00cccccc00cccccc00cc00cc00cc00
  | 2, 2 => 0xcccccc00cccccc00ccccc8c8ccccc8c8ccccc0c0ccccc0c0cccc8888cccc8888cccc3333cccc3333cccc0000cccc0000cccc000000000000ccc8ccc8ccc8ccc8
  | 2, 3 => 0xccccccccccc0ccc0cccccccccc88cc88cccccccccc00cc00ccccccccc0c0c0c0cccccccc88888888cccccccc33333333cccccccc00000000ccccccc0ccccccc0
  | 2, 4 => 0xccccffffccccffffcccccfcfcccccfcfccccccccffffffffccccccccccffccffcccccccccccccccccccccccccccccc00ccccccccccccc0c0cccccccccccc0000
  | 2, 5 => 0xdddd5555dddd5555dd55dd55dd55dd55d5d5d5d5d5d5d5d5cfcfcfcfcfcfcfcfcfcfcfcfccccccccccffccffccffccffccffccccccffcccccccfcccfcccfcccf
  | 2, 6 => 0xeaaaeaaaeaaaeaaae0e0e0e0e0e0e0e0e0e0e0e0e0a0e0a0e0e0e0e0a0a0a0a0e0e0c0c0e0e0c0c0e0a0e0a0e0a0e0a0dddddddddddddddddddddddd55555555
  | 2, 7 => 0xeeaa0000eeaa0000ee00ee00ee00ee00ececececececececececececa0a0a0a0ececccccececcccceca0eca0eca0eca0eaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaa
  | 2, 8 => 0xeeee0000eeee0000eeee0000aaaa0000eecceecceecceecceecceecccccccccceeaaeeaaeeaaeeaaeeaaeeaaaaaaaaaaeeaacc00eeaacc00eeaaaaaaeeaaaaaa
  | 2, 9 => 0xeeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeee00000000eeeecccceeeecccceeeecccccccccccceeeeccccaaaa0000eeeeaaaaeeeeaaaaeeeeaaaaaaaaaaaa
  | 2, 10 => 0xf0a0f0a0f0a0f0a0f0a0f0a0a0a0a0a0f00ff00ff00ff00ff000f000f000f000f000f00000000000f0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeeeeaaeeaa
  | 2, 11 => 0xf0f0a0a0f0f0a0a0f0f0a0a0a0a0a0a0f0f00f0ff0f00f0ff0f00000f0f00000f0f00000a0a00000f0f0000000000000f0e0f0e0f0e0f0e0f0c0f0c0f0c0f0c0
  | 2, 12 => 0xf0f0f0f0a0a00000f0f0f0f050505050f0f0f0f00f0f0f0ff0f0f0f000000000f0f0f0c0f0f0f0c0f0f0f000f0f0f000f0f0e0e0f0f0e0e0f0f0c0c0f0f0c0c0
  | 2, 13 => 0xf0f0f0f0f0f00000f0f0f0f0f0a0f0a0f0f0f0f0f000f000f0f0f0f0e0e0e0e0f0f0f0f0e0a0e0a0f0f0f0f0c0c0c0c0f0f0f0f0a0a0f0f0f0f0f0f0a0a0a0a0
  | 2, 14 => 0xf1f1f1f1f1f1f1f1f0fff0fff0fff0fff0f0fffff0f0fffff0f0f3f3f0f0f3f3f0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f0f0f0f0c0c0
  | 2, 15 => 0xf8f8f8f8f8f8f8f8f5f5f5f5f5f5f5f5f5f5f5f555555555f5f5f0f0f5f5f0f0f5f55555f5f55555f555f555f555f555f3f3f3f3f3f3f3f3f3f3f3f3f0f0f0f0
  | 3, 0 => 0xfafaaaaaaaaaaaaafafa0000fafa0000fafa0000aaaa0000faf0faf0faf0faf0faf0faf0f0f0f0f0faaafaaafaaafaaafaaafaaaaaaaaaaafa00fa00fa00fa00
  | 3, 1 => 0xfafafafafafafafafafafafaf0f0f0f0fafafafaaaaaaaaafafafafa00000000fafaf0f0fafaf0f0fafaf0f0f0f0f0f0fafaf0f0aaaa0000fafaaaaafafaaaaa
  | 3, 2 => 0xfcfcccccccccccccfcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0fcf0f0f0fcf0f0f0fcccfcccfcccfcccfcccfcccccccccccfc00fc00fc00fc00
  | 3, 3 => 0xfcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcccccccccfcfcfcfca8a8a8a8fcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0fcfcccccfcfccccc
  | 3, 4 => 0xff00f000ff00f000ff00cc00ff00cc00ff00aa00ff00aa00ff0000ffff0000ffff000000ff000000ff00000000000000fefefefefefefefefefefefeaaaaaaaa
  | 3, 5 => 0xff00ff00fc00fc00ff00ff00f000f000ff00ff00ee00ee00ff00ff00cc00cc00ff00ff00cc00c000ff00ff00aa00aa00ff00ff0000ff00ffff00ff0000000000
  | 3, 6 => 0xff00ffffff00ffffff00ffff0000ffffff00ff00ffffffffff00ff00ff33ff33ff00ff00ff00ff00ff00ff00ff00f000ff00ff00ff00cc00ff00ff00ff000000
  | 3, 7 => 0xff55ff55ff55ff55ff55ff5555555555ff555555ff555555ff33ff33ff33ff33ff33ff3333333333ff33ff00ff33ff00ff0fff0fff0fff0fff0fff0f0f0f0f0f
  | 3, 8 => 0xffaaaaaaffaaaaaaffaaaaaaaaaaaaaaffaa0000ffaa0000ffaa0000aaaa0000ffa0ffa0ffa0ffa0ffa0ffa0a0a0a0a0ffa0ff00ffa0ff00ff88ff88ff88ff88
  | 3, 9 => 0xffaaffaaffaaffaaffaaffaaff00ff00ffaaffaaeeaaeeaaffaaffaaaaaaaaaaffaaffaa00000000ffaaff00ffaaff00ffaaff00ff00ff00ffaaff00aaaa0000
  | 3, 10 => 0xffccff00ffccff00ffccff00ff00ff00ffccccccffccccccffccccccccccccccffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ffc0ffc0c0c0c0c0
  | 3, 11 => 0xfff0f0f0f0f0f0f0fff00000fff00000ffeeffeeffeeffeeffeeffeeaaaaaaaaffccffccffccffccffccffccff00ff00ffccffccccccccccffccffcc00000000
  | 3, 12 => 0xfff0fff0fff0fff0fff0fff0ff00ff00fff0fff0f0f0f0f0fff0fff0aaa0aaa0fff0fff000000000fff0ff00fff0ff00fff0ff00ff00ff00fff0f0f0fff0f0f0
  | 3, 13 => 0xffff0000aaaa0000ffff0000a0a00000ffff000055550000ffff00000000ffffffff000000000000fffcfffcfffcfffcfffafffafffafffafffafffaaaaaaaaa
  | 3, 14 => 0xffff0000ffaa0000ffff0000ff000000ffff0000fcfc0000ffff0000f0f00000ffff0000eeee0000ffff0000eeaa0000ffff0000cccc0000ffff0000afaf0000
  | 3, 15 => 0xffff333333333333ffff0f0fffff0f0fffff0f0f0f0f0f0fffff00ffffff00ffffff00ff00ff00ffffff0000ffffffffffff0000ffff0000ffff0000fff00000
  | 4, 0 => 0xffffaa00ffffaa00ffffaa00ffff0000ffffa0a0ffffa0a0ffffa0a0a0a0a0a0ffff8888ffff8888ffff5555ffff5555ffff555555555555ffff3333ffff3333
  | 4, 1 => 0xffffcc00ffff0000ffffc0c0ffffc0c0ffffc0c0ffff0000ffffc000ffffc000ffffaaaaffffaaaaffffaaaaffff0000ffffaaaaaaaaaaaaffffaaaa00000000
  | 4, 2 => 0xffffeeeeffffeeeeffffeeeeaaaaaaaaffffccccffffccccffffccccffff0000ffffccccccccccccffffccccaaaa8888ffffcccc00000000ffffcc00ffffcc00
  | 4, 3 => 0xfffffafaaaaaaaaafffff0f0fffff0f0fffff0f0ffff0000fffff0f0f0f0f0f0fffff0f0aaaaa0a0fffff0f000000000fffff000fffff000fffff000ffff0000
  | 4, 4 => 0xffffffaaaaaaaaaaffffff00ffffff00ffffff00ffff0000ffffff00ff00ff00ffffff00aaaaaa00ffffff0000000000fffffcfcfffffcfcfffffafafffffafa
  | 4, 5 => 0xffffffff00000000fffffff0fffffff0fffffff0f0f0f0f0fffffff000000000ffffffccffffffccffffffccccccccccffffffcc00000000ffffffaaffffffaa
  | 4, 6 => 0xffffffff55550000ffffffff55005500ffffffff50505050ffffffff44444444ffffffff33333333ffffffff0f0f0f0fffffffff00ff00ffffffffff0000ffff
  | 4, 7 => 0xffffffffaa00aa00ffffffffa8a8a8a8ffffffffa0a0a0a0ffffffffa0a00000ffffffff88888888ffffffff5f5f5f5fffffffff5555ffffffffffff55555555
  | 4, 8 => 0xffffffffafafafafffffffffaaaaffffffffffffaaaaaaaaffffffffaaaaaa00ffffffffaaaaa0a0ffffffffaaaa8888ffffffffaaaa0000ffffffffaaa0aaa0
  | 4, 9 => 0xffffffffeeaaeeaaffffffffccccccccffffffffccccc0c0ffffffffcccc0000ffffffffcc00cc00ffffffffcc000000ffffffffc0c0c0c0ffffffffc000c000
  | 4, 10 => 0xffffffffff00ff00ffffffffff000000fffffffffcfcfcfcfffffffffafafafafffffffff0f0f0f0fffffffff0f00000fffffffff000f000ffffffffeeeeeeee
  | 4, 11 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffaaaaffffffffffff0000fffffffffff0fff0ffffffffffccffccffffffffffaaffaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x8bdf96ad152a14008bdee6cd1540023c839b348d0008f1f96cd154
  | 5, 0, 0 => 0x22f7e5b3458a850022f7e5b35a11550023c879f96cd23500241871f96cd2350022f7e5b348cac50022f7e5b35ad2350022f6cd232ac2650022f7c5b3580e45002417e5b36292350022f48cac0ec2650022f7e5b348cb0592e3d7e5b35c9236001f96cd232b01350022f7e5b348c9450022f7c1b348c4e5001f96a57248ce45
  | 5, 0, 1 => 0x22f6cd7248c8e50022f7d1b3454e450023c7e5b35c86658f62f7e5b34210160022f879b356d2350022f7e5b35a52358bdf96ad7248ce460022f7e5b34d52358bdf96ad72454e468bdf96cd232b01b60022f7e5723906f59362f7e5b3454a860022f6cd7248cca50022f7e5b35c89950022f7e55548ce450022f7e5b35c8a15
  | 5, 0, 2 => 0x1b35c9233902850022f6ccac1982650022f7e5ac404a850022f6cd232582650022f5c9233903f5002297e572420e450022f6917248ce450022f6cd723906c58bdf96cd152a0846001f96cd7248c0b50022f7d5b3404e450022f7e5233905550023d8bdf96cd1550022f839b3448a850023c7e5b362d2350022f7e5c15c93b5
  | 5, 0, 3 => 0x2537e5b359d2358bdf9741b348ca86001b348cac098135001f96cd7248c8950022f7e5152a03b58be256cd23404a860022f6cd152a0265916367e5b35c92360023c7e5b35c93b50023c7e5b348d0150022f7e5b34d90c50023c7e5b35c92358bdf96cd232b084692e2f7e5b3404a860022f6cd5d48ce45001f96cd72390695
  | 5, 0, 4 => 0x22f6cd6948c2650022f7e57242ce450022f7e5b3410e450022f6cd232b42150022f7e5b348cab50022f7e5b34d51d50024b8957248ce458be255c923420c560022f7e5232b03b50022f879ee6cd2350022f6cd232b02650022f89572474e450022f7e5b3454a350023c7e5b348c4e5002537e5b36252350022f7e5b34e9015
  | 5, 0, 5 => 0x2117e5ac5c8e45001f96cd7248cd9500257895d95c8e45002577e5e5764e45916347e5b35c92368bdf96cd7248cca68f1f96cd7248c8460025b892135c8e450023c7e5c15c92350025b7b9b35c92350022f7e5b32a06b50022f839b348ca35001f95c9233903d50022f7c9b35c9235001f96cd72468e45001ec6cd7248ce45
  | 5, 0, 6 => 0x1f96cd152a01350022f6cd7244ce450023c7e57248c3b50022f7c1b35c92350022f7e5b32b06650023c6cd7248c2650022f7e57248cbb50022f7e5b348c9658be255c923420d460022f6cd233905358be255c923420a860022f7e5ac580e450022f7e5b3434a850023c879b35712350022f7bdb35c91550022f7e5b3390715
  | 5, 0, 7 => 0x22f7e5b3454dc5001f96cd6548ce450022f7e5b3454a850022f7e5b3454975001f96cd233905050022f7e57248c915002227e572474e45
  | 6, 0, 0 => 0x22f849f96cd7248d8008bdf96cd7223c666001f96cd7248cce04d8008bdf9765cc6cd72600253869f96cd23391800915f96cd723606660022f76d72420e4099a2f7e5b348ca82107570022f82db35c8c51998008bdf96b17248ce460022f7e5b35c9233158007e57248ce40ec1360022f6cd72424e4099a458bdf96cd7248c847002458bdf96cd724798008bdf96cd7248cdb6
  | 6, 0, 1 => 0x22f7e5b348cf513980091e2f7e5b348c4e6002458bdf9765b35c980095df96a17248ce460022f7e5b35c93b3158008bdf96cd5948ce460022f7e5b35c9233d1800915f96cd8c5c92360022f7e5b348ce01398008be207e5b348ca860022f7e5b35c9232358008bdf96cd7248cc160022f7e5cd6b17248d800939f96cd725391968bdf96cd7248ce41e5c008be137e5b33904e6
  | 6, 0, 2 => 0x22f7e5e7551233158008bdb348cef2b0266002448bdf96cd7248da2f7e5b35c9233904478be256cd7248d01391c008be056cd7248ca360022f7e5b35c94648d80096e247ad7248ce460022f7e5ca5c9232dd8008bdf96cd7248c0d6001f96cd722a06604d8008bdf96cd915c8e460022f7e5b348c4e0398008bdb35c9153902660022f8a9f96cd723918008bdf96cd7248cb26
  | 6, 0, 3 => 0x22f7e5b35c8841998008bdf977db348ce460022f8997248ce4101a2f7e5b35c92f48ce470022f7e5b35b1233918008bdf95c9233c8316001f96cd233144e04d8008bdb363d232a02660022f7e5b35c94848d8008bdb35c9233902660022f7e5d96cce41398008f62f6cd7248c266002438bdf96cd7248d8008bdf95c9153903b6002458be1e6cd5c48d8008be097e5b35c8666
  | 6, 0, 4 => 0x22f7e5b35c9233398008bdf96cd7248ced60022f7e5b35c9232bd8008bdf963d232a03b68bdf96cd7248ce4221c008bdb35c9231d42660024e7e5d86cd723918008bdf95c9233903b60022f7e5e76b923391a2f895b35c923390847001f973d7248cb904d8008bdf979d5448cc160023d8bdf95c9230eda2f7e5e56cd233908470022f899f65c9233918008bdf96cd725309d6
  | 6, 0, 5 => 0x22f7f9b348ce412d8008bdf96cd723e86660023c7e5b35c923391a2f7e5b35c9233908370022f7e5ca5c9232e5800915b35c9230981360022f899f95c91d391800916387e5b35c9236002458bdf96cd72475a2f7e5d06cd7248ce47002398bdf96cd7248d8008be1e7e5b35a1236000008bdf96cd232b14008bdf96cd7248cea60022f7e5b35c9243918008be026cd7248c7b6
  | 6, 0, 6 => 0x22f7e5b35c9232a98008bde7551233902660022f895d96cd723918008bdf95c9232b83b6001f96cd8d5c92304da2f805f96cd7248ce470022f7e5b35c8d21998008be066cd7248ce4600253915f96cd6448d8008bdf9795d96cce468bdf96cd7248ce424dc008bdf96cd7225c6660025b825eb6cd7248da2f7e5b36a123404a870022f7e5bb6cd723918008bdf95c9231d43b6
  | 6, 0, 7 => 0x1f948ce41383b04d8008bdf96cd7248cbd6916388bdf96cd7248dc008bdf970d7248cb96001b348ce41382604d8008bdf96cd1d3904e60022f7e5b35c92334d80095df9731a85c92360023d7e5b35c92336180096deb6cd7248c846002387e5b35c9231fd8008bdf96cd722a06668bdf96cd7248cc506dc009162f7e5ac5c9236002457e57248c3b04da2f7e5b358123390847
  | 6, 0, 8 => 0x20b6cd7248cc504d8008bdf96cd8b48ca860022f7e5b3585233918008bdf973d7248cb960022f7e5b25c9233918008bdb35c92323c7b60022f6d9b35c9233918008bdcc6cd7248c2660022f835b35c9233918008bdf96cd72370666002247e57248ce404d80095e457e5a85c92360022f7e5b35c9233a58008bdf96b1233904e60022f7e5b348cc51398008bdf96cd012a0666
  | 6, 0, 9 => 0x22f7e5b348cf4139a4b8be267e57248ce470022f7e5cc5c9230ed8008bdf96cd724d12360022f7e5b360d233918008bdf96cd233903660025b7adb35c9232a18007e5b35c92323c1360022f7e5cf6a97248d8008bdf96cd233044e60022f7e5b35c95b48da518bdf96cd7248cc570022f7e5b35c1233918008bdf96cd7259d2369162f7e5b35c923019c008be0a6cd7248cc56
  | 6, 0, 10 => 0x22f871f96cd233418008bdf96cd7248c8160022f7e5b35c9231e98007e5b35c92339c0e60022f7e5b35c92337d8008bdf96cd895c92360022f7e5b35c9231f58008bdf96cd7248cf16002458bdf96cd6c48d8008bdf96cd7248ce660022f7e5b35c9230158009162f6cd7248c2669062f7e5b35c923211c008bdf96cd723902d6002577e5a848ce41398008be255c923420e46
  | 6, 0, 11 => 0x2388bdf96cd721998008bdf96cd232b0266001f96cd7348ce40418008bdf96cd7248cc960022f6cd233904e099a2f7e5b35c9233903078bdf96cd7248cfa109c008bdf97057248ca360022f7e5b35c8fd1718008be256cd7248cc56002458bdf95c9230ed8008bdf96cd7248cfb60022f7e5b3581232918008bdf9795b348cc560022f7e5c26cd7248d8008bdf96cd8d5c9236
  | 6, 0, 12 => 0x22f855b35c912315a2f7e5b34d9233908470022f7e5a85c91d3918008bdf948ce41383b68bdf96cd7248ca8109c008be2668d7248c8460024e8bdf96cd012a18008bdf96cd7248c5860022f7e5b35b9233918008be0e6cd7248cc560022f7e5b321066139800825f96cd7248c1360022f7e5b35c9233e18008bdf96cd723f06668bdf96cd7248ca3211e5393a2f7e5b3404e47
  | 6, 0, 13 => 0x1f96cd7243ce404d80091a2f6cd7248c2660022f7e5b33e866139800915f96cd7248cd860022f7e5b35c92331d8008bdf96cd725386660022f82db35c9233158008bdf96cd6048cc560022f81db35c9233158008bdf96d17248ce460022f7e5b348cce1398008bdf96cd723906360022f891f95c92339180095e256a17248ce46001f96cd7248c8404d80095df9795a848ce46
  | 6, 0, 14 => 0x24b7e5a85c9233918008bdf96cca81984e60022f5c9232103b0998008bdf97a1b35c9236001f96cd7248cfa04d8008bdf976d724208460022f795b348ce40998008be1c84df96cce460022f7e5b35c9233d9a2f7e5a85c923420c570022f7e5b35c923311a2f7e5b35c9233908270022f7e5b35c93f48d8008bdf96f1723906060022f7e5b35c92323d80094a457e5b35c9236
  | 6, 0, 15 => 0x1fa6cd7248ce40498008bdf9795233903b60022f6cd23390ac0998008bdf96cd7252ce460022f879b35712328d8008bdf96cd725a0666001f96cd7248cd204d8008bd7248d0a390266001f96cd2340ce404d80095df95c9233903e60022f815b35c9233158008be2668d7248ca868be1c7e5b348ce4211c007e5b35c92325c136002568be265c9233918008bdfd7e5b348ce46
  | 6, 1, 0 => 0x22f7e5d25c9083918008bdf97bdb35c86660022f7e5b35c93d27d8008bdf96cd7250c6660022f7e5b35c9152118008bdf96cd723bc6660022f7e5b35c9232cd8009622f7e5aa5c92360022f6cd232a026085a2f825f96cd7248c1c70024e7e5b35c9193918008bdf95d9233903560022f7e5b35c8b61998008be255c9233903b6001f96cd7248ca804d8008be1e7d1b348ce46
  | 6, 1, 1 => 0x8bdf96cd7b5c923391c008be156cd72448ce6001f96cd7248cdc04d8008bdf96cd723901a60022f7e5b35c9232118008bd7248ca80ec2660022f85572448e40ed8007e5b348d012a01360022f7e5cf48cb91398008bdf96cd725449a68be027e5b35c923315c008bdf976d72420a868be137e5b35c8e4211c008bdb3581233902660022f7e5c66cd7248d8008be097e5b35c9236
  | 6, 1, 2 => 0x22f6cd7248ce40558008bdf96cd723546660022f7e5b35c915349a2f7e5b35c9232100e70022f7e5b3581233398007e5b35c9193900360022f7e5b35c90f3918008bdef6cda35c92360023d8be1e7e5b348d8009162f6cd231382660022f7e5d85c9083918008bdf96cd7d5c92368bdf96cd7248ce0211c008bdf9581233903b60025b7adb35c8e41998007adb35c923390006
  | 6, 1, 3 => 0x8bdf96c17248d08391c008bdf96cd721ec666002458be247e57248d8008bdf96cd2340ce468bdf9765b35c8e4211c008bdf96cd3648cc560022f7e5b35c9443918008bdf96cd7248ccb60022f7e5b35c92325da2f6cd7248cc52107b7002458bdf948c4e0ed8008bdf96cd8d48c4e60022f7e5b35c9233e98009162f7e5b35b92360022f7e5b35c9152a18008bdf96cd8a48cc56
  | 6, 1, 4 => 0x9162f7e5b35c9231cdc008bdf96cd7248c9060022f7e5e7551232118008bdb35c9273901f60022f7bdb35c9234498008e1f96cd7248c0860022f7e5dc6cd7248d8009062f6cd7248c2660022f7e5b348cf81398008bdf96cd3648c9f60022f7e5b35c9232a18008bdf96cd7248c8c60022f7e1b35c9233918008bdf96cd9f404c560022f6cd7248cad0998008bdf96cd7248cd26
  | 6, 1, 5 => 0x22f7e5b35c93b2a18008be0b6cd233144e6002297e5b35c9233918008bdf96cd23404a860023d7e5b35c923299a2f7e5b35c9233908670022f7e5e75510f3918008bdf9721b35c9236002418bdf95c9230ed8008bdb35c8c51982660022f891f948ce41398007e5b348c841381368be1e6cd5c48ce4211c008bdf96cd234049768be1e7e5b348ca8211c008e1f96cd7248c136
  | 6, 1, 6 => 0x24e915f96cd724658007e5b35c94e48c1360022f7e5b35c8e41ad8008bdf96cd233d84e60022f7e572314660ed8008be157e5ac5c8e460022f6cd7248ca30998008bdf96cd2323c4e68bdf96cd724b523391c008bdf96cd7248c7460022f7e5b35c9233718008bdf96cd9a48ca860022f871f96cd23315800915f96cd233604e60022f7e5b35c89f15d8008bdf96cd7248cd46
  | 6, 1, 7 => 0x22f6cd72448e40658008bdf96cd7248c0960022f7e5b358d233918008bdf96cd23404dc60022f899a35c8e4199a2f7e5b35c91d3908470022f7e5e7551232a18008bdf95c92328c3b60022f6cd9f404e40998008bdf96cd7248cb560022f7e5b35f1232118008bdb34d9233902668bdf96cd7248ce4165c007e5b348cfa1381360022f7e5b36717248d8008bdf96cd7248cf06
  | 6, 1, 8 => 0x23c7e5b35c92328d8007e5b35c96848c1360022f7e59f404e40ed8006cd7248c2604c0e60024e7e5b3464e41398008bdf94d9233903b6001f96cd723906604d8008bdf36cd7248ce46002417e5b35c9233618008bdf96cd7748ce46001f96cd725449f04d8008bdf97057248cc560024e7e5b35c8e41a98007e5b348ca81381360022f84df96cd723158008bdf96cd6a48ca86
  | 6, 1, 9 => 0x1f96cd7250d2304d800929f96cd7248ce46001f96cd7248cef04d8008bdf96bd7248ce460022f7e5b348d152a18008bdf976572420e46002458bdf96cd7243d8009722f7bdb35c92360022f6cd7248c26021a2f7e5bf5c9233907870022f825f96cd231398008bdf96cd233e8a86001f96cd7248cb604d8008be266c17248ce468bdf96b17248ce4211e2f7e5b35c923314847
  | 6, 1, 10 => 0x22f7e5b35c9232b18008be1c7e5233903b60022f7e5b35c92333d8009522f7e5b35a12360022f7e57248c3b0218008bdf96cd725451b69162f7e5b369d7248dc008bd72390660ec2668bdf96cd7248cc1211c008bdf96cd232104e6001f97bdb35c92304d8008bdf96cd7248cfc6001f95c9230ec130398008e22f7e5b35c9236002457e5cb6cd7248d8008be1c6cd23390266
  | 6, 1, 11 => 0x8da2f7e5b35c923391c008bdf96cd98404e460022f7e5b367ce41c98008bdf96cd233e84e60022f84db35c8e40998008bdf976d723907060022f7e5b35c94e48d8008be2668d7248cd56001f96cd7248ca904d8008bd7248cef0ec2668bdf96cd7248ca806dc008bdf976d7250d0860022f7e5b343ce41398008bdf9765ac5c8e460022f7e5d96cd723158008bdf96cd72529236
  | 6, 1, 12 => 0x22f89df96cd7248d8008bdb35c9233802660022f7e5b34b0e41218008bdf96cd72434e460022f7e5b348cd21398008be1e6cd5c48cc560022f7e5b3611232a18008bdf96cd2325c4e694e458bdf96cd23405c0094df96cd233905160022f7e5ba5c8e41998008be0b6cd7248c8f6001f96cd7248cd504d8008bdf96cd232a04860022f7e5b348ce4125a2f7e5bd6cd7248ce47
  | 6, 1, 13 => 0x2417e5eb6cd7248d8008bdb35c9230980e6001f96cd7248c7b04d8008bdf96cd232a01760025b889b35c9233918007e5b35c9233600860022f7e5b35e4a81998008bdf9795b348c8460022f7e5b35c8e41998008bdf96cd7248cd160023d8bdf96cd721998008bdf96cd725449f60022f7e5b348ca81398008be137e5723903b6002577e5d96a1723918008bdf96cd60420e46
  | 6, 1, 14 => 0x22f7e5c95c9233918008bdf96cd7250d2360022f7e5b35c9233bd8007e5b35c9233181368bdf96cd7248cce211c008bdf96cd72484e460022f7e57248ce00ed8008bdf96cd7248cb660022f7e5b35c8e41958008bdf970d7248ca26002487e5b35c9233918008bdf96cd725a12360022f6cd5c48ce405d8008be256cd7248c8460022f7e5b363ca81998008bdf66cd7248cc56
  | 6, 1, 15 => 0x22f7e5b35c92310d8008bdf96cd6848d0160022f855b35c9122118008bdf96cd233704e6001b35c9233142604d8008bdf96cd72474c560022f7e5ef6cd7248da458e1f96cd7248c847000008f1f96cd7248d4008bdf96cd7248c8360022f7e5b35c9293918008bdd96cd723902660022f7e5b35c9231f18008bdf96cd12404a860022f7e5b35c8751998008bdf95c9230ec0e6
  | 6, 2, 0 => 0x8be26839b35c923391c0096e3d7e5b35c92360022f7e5b35c9233b98008bdf9795b348ca860022f879b348ca80998008bdb35c9233b02660022f7e5d95c8e40ed8008bdf96cd6048c8460022f7e5ac5c91939180094df96cd6448cc56002578be255c9233918008be017e5b35c92360022f7e5b348d012d9800915f96cd72198136002458bdf36cd7248d8008bdf96cd7248c936
  | 6, 2, 1 => 0x2408bdf96cd7248d8008be1e7e5232a03b6001f96cce41984e04d8008bdf96cd7248cc260022f7e5b35c923355800916087e5b35c92360023c8bdf96cd7248d80092df96cd72464e46002577e5a85c91d3918008bdf979d543906660022f7e5e46cd7248d8008be256cd7248ca860022f7e5b35c9232a580096deb6cd7248ce460022f7e5ac5c9233158007e57248cc50ec136
  | 6, 2, 2 => 0x22f7ddb35c9233918008bdf96cd6048ca860022f6cd72474e40998008bdf96c57248ce460022f7e5b35c9233318008e22f7e5b348c4e60022f7e5b35c9233e58008bdf96cd7248c7b60022f895b35c92335180095df96a17248cc568be267e57248d1d391c008be156cd72448a860022f859f96cd7248d80096e2f8917248ce460022668d7248ce404d8008be1e571233903b6
  | 6, 2, 3 => 0x22f6cd7248cc506d8008bdac5c9233902660022f6cd7248cc50998005c9233903b0981360022f7e572474e40ed8007e5a85c92339001692e2f7e5b35c923315c0094e417e5b35c92368bdf96a17248d082a1e2f7e5b35c923390427001f976d72420e404d80094db3591233902660022f7e5b35c9233198007e5b3591233900260022f7e5b35c9233218008bdf9731b35c8666
  | 6, 2, 4 => 0x2576a17248ce4099a2f7e5b35c9233bc1b7001f96cd72454e404d8009422f7e5b35c91b60022f7e5ee6cd7248d8008bdb35c9233042660022f7e57248cc50ed8008bdf96cd72498e460022f855b35c8e41b58008bdf96cd233905268bdf96cd8d5c923211c0094df9591233903b60022f7e5b3539231398009162f7e5b35c86660022f8921c7e52339180093e2f7e5b35c9236
  | 6, 2, 5 => 0x2327e5b348ce4135a2f809f96cd7248ca870022f7e5b34d9232118008be1e7e5b348ca360022f7e57248cc10ed8008bdf96cd6848c4e60022f7e5b35c94048d8008bdf96cd7248c8760022f899a35c9233918008f1f96cd7248cc560022f892137e5723918008bdf96cce41984e60022f6cd7248cef0758008be237e5b35c92368bdf96f9b35c923391c008bdf96cd5127c4e6
  | 6, 2, 6 => 0x22f7e5b35c94248d80096e457adb35c92360022f7e5b365d723918008bdf96cd4348c4e60022f7e5b348cef1398008bdf96cd7248ceb60025b6cd7248ce40a58007e5b363d232a01360022f7e5ad5c9233918008bdf96cd3d404a860022f7e5b34e5232a1a2f891f95c923390847001f96cd7248ce404d8008bdf96cd232d84e60023d7e5b35c92304d8008bdf96cd9f404846
  | 6, 2, 7 => 0x22f7e5b35c95048d8008bdf96cd9a404e460022f7e5db5c9083918008bdb35c884198266001f96cd7248c7504d8008bdf96cd7c48c7b60022f7e5b35c94148d8008bdf96cd7248c5e60022f872097e5b348d8008bdf96cd013904160022f7e5b35c9093918008c5f95c9233903960022f7e5ef6cd23139a457e5b35c9233608478be0b6cd7248cc5211c008bdf96cd875c9236
  | 6, 2, 8 => 0x22f7e5e06cd232a18008bdf96cd233544e60022f7e5b367d012a18008bdf95c8841983b60022f7e5ed6cd7248d8008be256cd72390666000008bdb348cac0994008be157c5b35c8e460022f7e5b34d9232a18008bdb35c9233382660022f7e5e56cce41998008bdb35c9233b42660025b7adb348ce41398008be1c7e5b348c8460022f7e5d15c9233918008bd7248ce40ec266
  | 6, 2, 9 => 0x22f7e5b348c7b1398008be137e5b35c88460022f6cd7248caa099a2f825f96cd7248c8470022f7e5ba5c923391a458bdf96cd7248c4270022f7e5b35c92b3918008bdf96cd725592360022f7e5b35c9153918008bdf95c9233383b60022f861b35c9233918007e5e7551233901360022f7e5cf5c93e48d8009162f7ddb35c92360022f84e097e5b35c98008bdf976dac5c8e46
  | 6, 2, 10 => 0x22f7e5b348cc81398008bdf96cd7948ca860022f7e5e748ce41598008bdf96cd7248ce460022f7e5b3580e41998008f62f7e5b35c9236002537e5b36356448d8008bdf96e5233904a60022f7e5b348cef2b18008bdf96cd8f48c9760022f7e5b34cd233918008bdf95c9233902460022f7e5b35c94c27d8008bdf96cd233e44e60022f6cd722a066099a2f7e5b35c9233901c7
  | 6, 2, 11 => 0x22f6cd233144e09980093a117e5b35c8e468bdf96cd7243ce4211c008bdf96cd7248cf76001f9731b35c92304d8008bdf973d7248c9260022f7e5722a0660ed8008bdf96cd815c92369162f7e5b35c9231a1c008bdf9751b35c8e468f62f7e5b35c923421c008bdf96cd8f48ca860022f879b348ce41518008bdf96cd725792360022f7e5b348d052a18008be1c7e5b348ca86
  | 6, 2, 12 => 0x22f7e5233144e0ed8008be137e5b35c8a860022f7e5b35c9232b98008bdf96cd7248c3260022f7e5b35c93b3918008be0b7bdb35c92360022f73d7248cb90998009162f899a35c92368bdf96cd7248cfa211c009162f7e5b31984e60023d8bdf96cd234058008bdf96cd233901860022f7e5b35c9231d58008f5f96cd725912360022f7e5cd6cd7248d8008bdf96cd5c454e46
  | 6, 2, 13 => 0x22f7e5e7551233918008be2668d233904e60022f7e5b35c92313da458bdf96cd7248c9a70022f7e5b35c9232fda2f7e5b35c9232a08470022f7e5b35c9233858008be006cd723906260022f891f95c9233158009162f7e5ad5c92368be267e57242101391e2f7e5b35c923348847002457e5b35c92304d8008bdf97057248ca860022f7e5d96cd722118008bdf96cd6d48ca86
  | 6, 2, 14 => 0x22f7e5b348ce41318008bdf96cd723903460024e8bdf96cd603918008bdf95c9233c43b68bdf96cd23404a8211c008bdf96cd7248c276002458bd7248c3b099a458bdf96cd7248c0870022f7e5b35c9232d18007e5b348ce41381360022f6cd8d5c9230998009162f7e5db5c90860022f7e5b348ce416d8008be1e6cd5c48c846002418bdf96cd721998008bdf97597248ce46
  | 6, 2, 15 => 0x2457e5b35c9230398008bdf96cd724e12360022f7e5b35f1233918009162f7e5b35c91560022f48ce41383b0998008bdf96cd7228c6660022f8adf95c908391800939f96b172464e460024e7e5b35c9193158008bdf9731b35c92360022f7e5db420e41398008bdf96357248c3b60022f7e5b35c94b3158008bdf9765b35c8a868bdf96cd7248cdc211c008bdf96cd15390a86
  | 6, 3, 0 => 0x22f7e5b348c971d58008bdf96cd7248c8560022f7e5b34d8e41998008be1e6cd5c48ca860022f7e5b35453627d80094e2f7e5b343ce460022f7e5da5c9083918008be245c923390266001b35c9232102604d8008bdf95c9233903c60022f7e5b35c91d2118008be1e6cd5c48cd260022f7d5b35c923391a2f7e5b35c9233904570022f7e5b3665233918008bdf96e1b348ce46
  | 6, 3, 1 => 0x22f7e5b35c9231698008bdf96cd9f404b660022f7e5b34ace41398008bdf96cd232a07560022f7e5b3454e41398008bdf16cd7248cc560022f7e5ac5c9232118007e57248c840ec136002256cd7248ce404d8008bdb35c92323c2668bdf96cd7248ce406dc008bdf95c9083902c6002458bdf96cd7248d8007e5e56cd23390136002456cd7248cd809980094df96cd6448c846
  | 6, 3, 2 => 0x2417e5b35c92330d8008f62f7e5b348c4e68d22f7e5b35c923391c008bdf95c92323c3b60022f7e5b35c90f3158008bdf96cd72458e460022f7e5b362d2328da498bdf96cd7248cc570025b8bdef6cd7248d800915f95c9233603b60022f7e57248cc70ed8008be0b5c9233143b6001f96cd72198130398008bdf96cd725992360022f7e5bf5c9231e18008bdf96cd7248c7e6
  | 6, 3, 3 => 0x94e2f7e5ac5c923391c007e5b3581233901360022f7e5b363d6848d8008bdf96cd7f48ca860024e6cd72464e409980095df96a17248c8460022f871f96cce41998007e5b35c9232e8136001b35c9232a02604d8008bdf96cd72474a86002156cd72448e404d8008bdf96cd7247ce460022f7e5b35a15448d8008bdf96cd233904e60022f7e5b35c9233cd8008bdf96cd72198086
  | 6, 3, 4 => 0x22f6cd7248c840998009162f7e5e75512360022c7e5b35c923391800939f95c9193903b60022f86df96cd7248da2f7e5b35c94e48c8470022f7e5ac5c9232a18007e57248ca80ec1360022f7e5b348c751398008be096cd7248c266002537e5b3591232a18008bdf96cd233dc4e69162f7e5b35c923011c008c1b35c9233902560022f7e5b35c90f3058008bdb35c8ef198266
  | 6, 3, 5 => 0x22f7e57248c840eda2f7e5b35c96848c8470022f895b35c92339180096e1c7adb348ce46002577e5a85c9232a18008bdf96cd7248c7760022f6cd7243ce40998008bdf9795b348ce46002537e5b3591233718008bdf96cd723902060022f6cd7248ce40e180091a2f7e5b35c92360022f825f95c9230ed8008bdfb7e57248ce460022f7e5b35c923301800915f96cd23138136
  | 6, 3, 6 => 0x8bdf96cd7250d23211c008bdf95c90f3903b68bdf96cd7248cef211c008bdf96cd23390ac68be026cd7248ce41edc008bdf95c923428e460022f7e5b35c8660398008be196cd7248cc560022f7e5b35c92335d8008bdf96cd7248cbe68bdf96cd7248cb6211c008bdb35c9233e82669362f7e5b35c915391c0090a2f7e5b35c92360023c7e5b35c95c48d8008bdf96cd72380666
  | 6, 3, 7 => 0x8be257e57248d08391c0096e137adb35c8e460022f7e5b35c93248d8008bdf96cd7248c2f60022f7e5b35c9232e9a4d8bdf96cd7248ce470022f6cd7248ca80998008bdf95c9233e83b60022f855b35c9123918008bdf96cd232a021692e2f7e5b35c9232a1e2f7e5ef6cd7248c8470022f6cd7248cd2099800905f96cd7248c1360022f6cd7248c970998007e5b55c923390116
  | 6, 3, 8 => 0x22f6cd23404a80998008be0e7e5b348ca86001f96cd7248ca304d80096deb6cd7248ce060022f7e5b35c9232958008bdf96cd7248ce360022f7e57248ca80ed8008bdf9551233902a60022f879ef6cd7248da387e5b35c9233907f70022f7e57248cd20ed8008bdf9731b348c4e60022f7e5b3581233918007e5b35c8c51981360022f7e57248c970eda458bdf96cd7248c1b7
  | 6, 3, 9 => 0x22f7e523404a80ed8007e5b367d013901360022f7e5724a8e40cd8007e5b34d9233901360022f7e5b35c9231d98008f1f96cd7248ca860022f7e5b35c9233898009162f7e5b348c4e60023e8bdf96cd7248d8008bdb35c9233702660022f831b35c923391a2f7e5b35c9233548470022f879b3570e41998008be0e6cd5c48ce460022f7e5b35c9230798008be1e7e5b32a0666
  | 6, 3, 10 => 0x22f811f96cd7248d8009062f7e5b35c9236001b35c8e41982604d8008bdf96cd96404e460022f7e5b3561232a18008be25731b35c9236002538bdf96cd6848d8008bdf96cd7248cad60022f7e5e5731b348d8008bdf96cd233e84660022f6cd7548ce40858008bdf95c9233703b68bdf96cd7248ce4201c008bdf96cd783906660022f7e5b35c8e41858008bdf973db34d9236
  | 6, 3, 11 => 0x1b35c9233bc2604d8008bdf96b1723906660022f7e5b35c8c51998007e572390660ec1368bdf96cd7248ce4205c008de2f7e5b35c92368bdf96cd7248ce41e9c008bdf96cd7248cd66002458bdf9795b348d8008bdf95c9232e42e60022f7e5b364d2339180094df96cd643906660021c7e5b348ce404d8008bdf96cd3d404e468be027e5b35c923391c007e5b35c92304c086
  | 6, 3, 12 => 0x22f892097e57248d8008bdf96f9b35c92360022f7e5b3629233918008bdf96cd7248ca360022f7e5b35c92311d8008bdf96cd7248cb160022f6cd232104e0998008be1f7e5b35c92360022f7e5b348ca81c98008bdf96cd9448ce460022f7e5b35c5233918008bdf96cd7248cdd6002388bdb35c92309980095e227e57248ce460022f7e5b35c92322d8009162f895b35c9236
  | 6, 3, 13 => 0x22f7e5b34d9233918008bdb75c9233902360022f7e5232104e0ed8008bdf96cd7e48c7560022f895b348ce41398009162f855b35c91260022f7e5b35c93d26d8008bdf96cd7248ca76002137e5b35c8e404d8008bdf96cd855c92360022f6cd7248cac0998008bdf96cd7248c0a60022f7e5b35c8c11998008bdf97257248cc56002388bdf95c9230ed8008bdf96cd7248c5d6
  | 6, 3, 14 => 0x25b7adb35c9233158007e5b35c9023901360022f7e5b35c93b28d8008be0e6cd72448e460022f7e5b35c9283918007e5b35c9233801360022f7e5b35c9233418008bdf96cd23404a36002458bdf96cd6048d8008bdf96cd724b92360022f6cd233e84e0998008be247e57248c8460022f7e5b367d013918008bdb35c94e48c2660022f8b5f96cd2339180095df96a172390666
  | 6, 3, 15 => 0x2457e5b35c94d48d8008bdf96cd60448e460022f7e5b35e4e417d8008bdb35c96848c2660022f7e5b35c9230218008bdf9795b348cc068bdf976d72420e4211c008bdb35c8e41982660022f7e5b35c93a48d8008bdb35c95127c2660022f6cd232a04e0998008bdf948cfa1383b60022f7e5b35c8e41b98008be156cd123904e60022f7e572539230ed8007e5b35c92304c0e6
  | 6, 4, 0 => 0x8f62f7e5b35c923405c008bdf95c96848c3b60022f7e5b35c8af1998008be247e57248ca860022f7e5b348ca81098008bdb35c94348c2669162f7e5b35c9231e1c008bdb35c9233bc2660022f7e572390660ed8008be25795b348ce460022f7e5725449f0ed8008bdf948ca81383b60022f80db35c9233158007e5d96cd723901360022f6cd7248cb60998008be1c7e5b348ce46
  | 6, 4, 1 => 0x8bdf96cd7248cc5109e458be027e5b35c92370022f7e5724a4e40ed8008bdf95c94348c3b60022f7e5b3639232a18008bdf95c9233bc3b6001f96cd72494e403d800879b3571233901360021e7e5b348ca804d80094df978db348ce468bdf96cd72454e4211c008bdf95c9232d83b60022f7e5b35c8ce199800939f96cd724648460022f7bdb35c9230998008bdb35c9233bcc56
  | 6, 4, 2 => 0x22f7e5b35c923381a2f7e5b35c9232d89370022f6cd7248cd5099a2f7e5b363d232a0847001f96cd7248c13031a2f7e5b35c9233908470022f7e5b35c91e391a3d8bdf96cd7248c8478bdf96cd7248cdc21dc008bdb35c9233b82660022f7e5ef5c9230ed8008bdf97057248ce4696e4b7e5b35c923391c008be137e5b35c8e460022f7e5b35c9230718008bdf96cd725450c6
  | 6, 4, 3 => 0x1f96cd7248ca004d800915f96cd7248c8a60022f6cd7248c7b0998008bdfe7e5b348ca860022f7e57248cd50ed8008bdf96cd08404a86001f96cd72474e404d8008bdf95c9233903a60024e7e5b35c9192a18008bdf96cd7248c0e60022f7e5b35c90f21180096deb5c9233903b60022f7e5b35c9233d580091e2f7e5b35c9236002418bdf96cd231398008bdf96cd72408e46
  | 6, 4, 4 => 0x22f7e5ac5c9013918008be1e7e5b3454a860022f7e5b35c90e391a5b8be265c923420e470022f7e5d96cd723918008bdf96cd724c4736002458bdf96cd9f4058008bdf96cd723906760022f7e5b35c93748d8008be2668d7248cc560022f7e5b35d1233918009162f7e5b34d92360022f6cd7248cc51ed8008bdf96cd7248ccd60022f855b3581123918008bdf96ccc51984e6
  | 6, 4, 5 => 0x22f7e5b35c9233b18008bdf96cd72460e460022f7e5e15c9233918008bdf96cd725411d60022f879f96cd2325d8008bdf96cd7248c9860022f7e57248c7b0ed8008bdf96cd2328c4e60022f7e5b35c9233a18008bdf96cd724c1236001f96b17248ce404d8007e5b35c9233141360022f7e5cf5c8b91998009562f7e5b3404e460022f879b3571153918008bdf96cd7248c956
  | 6, 4, 6 => 0x8bdf96cd152a14008bdf96cd8d5c8666002458be1c7e5b348d8008bd7248cc50ec2660022f7fdf96cd723918008bdf9711b35c9236002538bdf96cd153918008bdf96cd233902260022f7e5db5c9083158007e5b35c9233041360022f83db35c9233918008be1e6cd5c48ce46002458bdb35c8660998008bdf96cd7243ca860022f879f96cd232a18008bdfc5c923390376
  | 6, 4, 7 => 0x92e2f7e5b35c901391c008bdf96cd7248ce560022f7e5b35c8c91998008bdb3390661382660022f7e5b35c93c48da498bdf96cd23404a870022f7e5b35e1233918007e5b35c92304c0d60022f7e5b35c9230318008bdf96cd233902b6002337e5b35c8e41918007e5b348c4e04c0e6002458bdf95c8660ed8008bdf96cd7248ca460022f7e5b35c92301d8008ea2f7e5b35c9236
  | 6, 4, 8 => 0x22f6cd7248ceb0998008bdf96cd7248ca06002458be137e5b35c9a2f839f96cd72420e47001b35c9233902604d8008bdf96cd72474e460022f7e5b35c9153158008bdf96cda05c92360022f7e5b35c910391a2f7e5b35f1233908470022f68d7248ce4051a2f7e5b35e97248ce47002358bdf96cd7248da2f7e5cc6cd7248c8470022f7e5b348c4e0218008be1e7e5b348cdc6
  | 6, 4, 9 => 0x22f7e57248ce40598008bdf96cd95404e460022f891f95c8e41998008bdf96cd3348cc56002537e5b3591233918007e5b35c8841981368be0b809b35c923391c008bdb348cef1382660022f7e4e41984e0ed8008bdf96cd72488e46
  | 7, 0, 0 => 0x2458bdf979db35c92378bdf96cd7248ce427c8480022f7e5eb6cd723906670022f7e5b3571233904e70022f7e5b35c923420c570022f7e5b35c9233905178bdf96cd7248ce43148480022f7e5cf6cd72390667000008bdf96b17248ce46000008bdf96cd7248cc56000007e57248ce40ec1360022f7e5b35c95748ce470022f7e5b35c919420e47001f96cd7248d123901378bdf96cd7248ce4210268002458bdf96cd7248c847
  | 7, 0, 1 => 0x22f7e5b35c9233904d70022f7e5b35c9232a0a670022f7e5b367d7248cb670022f7e5b36a17248c8470000095df96a17248ce460022f7e5b35c93148c847002538bdf96cd6448ce470022f7e5b35c9233905c70022f7e5b348ce42104e7000008bdf96cd7248cc160022f7e5b367d723906670022f7e5b35c9232107f70022f7e5e56cd7248ce470022f879b35c9233902670022f6cd7248ce4098137002388bdf96cd7248ce47
  | 7, 0, 2 => 0x22f7e5b35c96448cc570025b7e5eb6cd7248ce470022f801f96cd723906670022f7e5b35c9233904b70024b8bdf96cd7248ce470022f82df96cd7248c8470022f7e5b348cfa3904e70022f7e5b35c94e48ce470022f7e5b35c923464847002458bdf96cd7248ca870022f7e57248ce40ec3170022f7e5e76cd233904e70022f7e5b35c95148ca870022f7e5b368d7248ce470022f879f95c9233903b70022f7e57248ce40ec137
  | 7, 0, 3 => 0x1f96d5b35c9233901378bdf96cd8f5c923390428000008bdf95c9233903b60022f7e5b36997248ce470022f7e5b35c96848ce470022f7e5b35c923448e470022f7e5b36a17248ca87000008bdf96cd722106660022f7e5b35c9513909f78bdf96fdb35c9233908480022f7e5b348ce42a04e7001f96cd7248ce404c107002578bdf96a17248ce470022f6cd7248d083902670022f7e5b35c96048ce47000008bdb35c923390266
  | 7, 0, 4 => 0x22f7e5b348ce41384870022f7e5b35c94348ce470022f7e5b35c9233bce470022f7e5b35c923464a870022f7e5b35c923390a270022f855f96cd723906670022f7e5b35c9233902a7000008bdf96cd7248cce60022f7e5b35c923390b670022f7e57248d083903b7002458bdf96cd7248c4e70023f8bdf96cd7248ce470022f80df96cd7248ce470022f7e5c76cd7248ce47001f96cd7248ce43601370022f6cd7248ce40981f7
  | 7, 0, 5 => 0x22f7e5b35c93948ce470022f7e5b36897248ce470022f899b368d7248ce478bdf96cd7248ce42106680022f815f96cd7248ca87001f96cd72551233901370022f6cd7259123390267000008bdf96cd722a06660022f7e5b35c9233142670022f7e5b35c94948ce470022f7e5b35c923444e470022f7e5b35c9233143b7002538bdf96cd723906670022f7e5ef6cd7248ce470022f82df96cd7248ca870022f899f96cd72390667
  | 7, 0, 6 => 0x25b8bdf96cd7248c8478bdf96cd7248ce4210788000008bdf973d7248cb960022f899f968d7248ce470025c8bdf96cd7248ce47002458bdf96cda35c92370022f7e5b35c9233907b70022f7e5b35c9233901070022f7e5b35c9233905670022f7e5b35f97248ce47000008bdf96cd233144e68bdf96cd7248ce42e48480022f7e572591233903b70022f7e5b35c923390d57001f96cd8f5c9233901370022f7e5b35c9233149f7
  | 7, 0, 7 => 0x22f7e5ca6cd7248ce47001f96cd9f5c923390137000009162f6cd7248c2660022f7e5b367d72404e470022f7e5b35c93648ce470022f6cd7248ce40ec267001f97adb35c9233901370024e8be157e5b35c8e47002528bdf96cd7248ce470022f7e5db6cd72420e470022f7e5b35c923390d870022f899f96cd7248cd570022f7e5b56cd7248ce470022f855b35c923448e470022f7e5b35c923390b87001f973db35c923390137
  | 7, 0, 8 => 0x2458bdf96cd725a1237002458bdf96cd7248d1270022f8b9f96cd7248ce470022f7e5b35c95c48ca37000008bdf96cd8d5c92360022f6cd7248ce427c267002458bdf96cd723906670022f7e5b35c9513906670022f7e5b368d233904e70022f6cd7248ce43142670022f7e5b76cd7248ce470022f7e5b362d7248cc578be027e5b35c9233908480022f7e5b35c96f48ce470022f7e5b348ce41384d70022f7e5e06cd7248ce47
  | 7, 0, 9 => 0x22f871f96cd7248ce470022f7e5b35e57248ce470022f7e5c36cd7248ce47002308bdf96cd7248ce470022f7e5b35c923314b770025b8bdf96cd7248ca87000008bdb348ce413826693a2f7e5b35c9233908480022f7e5b36597248ce470022f7e57248ce43143b70022f7e5b35c95448ce470022f7e5b348ce41384b70022f7e5f46cd7248ce470022f889f96cd7248ce470022f7e57248ce40ec267000009162f7e57248c3b6
  | 7, 0, 10 => 0x22f7e5b36757248ce47000008be247e57248ce46000007e5b35c9232101360022f7e5b36a172390667000008bdf948ce41383b60022f7e5b348d123904e70022f7e5b36857248ce47002458bdf97bdb35c92370022f7e5b35c94e48d1970022f7e5b35c93d48ce470022f7e5b35c9233909d70022f7e5b363d7248ce470022f7e5db6cd7248c8470022f7e5b35c923414e470022f7e57248ce427c3b70022f7e5bc6cd7248ce47
  | 7, 0, 11 => 0x22f7e5b96cd7248ce4795e2f7e5b35c9233908480022f7e5b3635725912370022f7e5d26cd7248ce470022f7e5b35c9233907370022f7e5b35c9233146670022f82df96cd72390667000008bdf96cd7248c8f6002157e5b35c9233901370022f7e5eb6cd7248ce470022f7e5b35c96d48ce4700000915f96cd7248cd860022f7e5b35c919390667000008be0b6cd7248cc560022f7e5b35c923430e470022f7e5cf6cd7248ce47
  | 7, 0, 12 => 0x22f7e5d86cd7248ce47002458bdf96cd7248cd87000007e5b35c9232a01360022f7e5b36797248ce470022f7e5e76cd5448ce470025c9162f7e5b35c92370022f879f96cd7248c847002537e5b35c9233901370022f7e5b35c9232101370022f7e5b35c93e48ce470022f7e5b35c923314b970022f7e5db6cd7248ca870022f7e5b367d7248ce470022f7e5b35c9232a0a37002267e5b35c9233901370022f7e5b35c923450e47
  | 7, 0, 13 => 0x23d8bdf96cd7248ce470022f6cd7248ce41982670022f879f96cd7248cd270022f7e57248ce40ec3570022f7e5b348ce43604e70022f7e5b35c9233909270022f7e5b35c923470e470025e8bdf96cd7248ce470022f801f96cd7248ce478bdf96cd72571233908480022f6cd7248ce4098257000008be097e5b35c92360022f7e5b35c92341ce470022f7e5b367d23404e478bdf96cd7248d0139084800000939f96cd72464e46
  | 7, 0, 14 => 0x24e8bdf96b17248ce470024e8bdf96cd7248cc57000008bdf96cd7243ce46002498bdf96cd7248ce470022f6cd7248ce42e4267002458bdf96cd725512370024e8bdf96cd72464e470022f879b35c95c48ce470022f7e5b35c9234208470022f7e5b363d23390a870022f879f96cd7248ca870022f7e5b36957248ce470022f7e5b35c9232a01370022f7e5b35c923390577002338bdf96cd72390667000008bdf96cd7248c846
  | 7, 0, 15 => 0x2457e5b35c923390137002538bdf96cd7248ce470022f7e5b3551233904e7001f96cd7254523390137000008bdf96cd7248c9760022f7e57248ce42e43b70022f7e5b369d7248ce470022f7e5b35c923480e470022f899f96cd7248ce47000008bdf96cd7248cfa60022f7e5b35c92748ce470022f7e5b35c923390757002458bdf96cd8f5c92378bdf979db35c9233908480022f7e57248ce41983b70022f855f96cd7248ce47
  | 7, 1, 0 => 0x2458bdf97adb35c92370022f7e5b35c923420a870022f7e5b36217248ce470022f7e5b35c9233903970022f7e5b35c9233902970022f7e5b363d233904e78bdf96cd7248ce42a0848002588bdf96cd7248ce47000008bdf96cd7248ca86002458bdf973db35c9237002578bdf96cd72474e470022f84df96cd7248ce470025b8bdf96cd723906670022f7e5b35c9233900070022f7e5cf6cd72545237000008bdf96cd7248cd26
  | 7, 1, 1 => 0x8bdf96cd23404a860022f7e5d56cd7248ce47002558bdf96cd7248ce479162f7e5b35c923390088002578bdf96cd7248cc57002458bdf96cd9f5c9237002538bdf96cd23404e470022f7e5b35c9233909b70022f7e5b35c9233148f70022f7e5b35c9233901d7002537e5b35c96448ce470022f7e5b35c96448c8470022f875f96cd7248ce470022f7e5cb6cd7248ce470022f7e5b35fd7248ce470022f7e5dd6cd7248ce47
  | 7, 1, 2 => 0x20b7e5b35c9233901370024e8bdf95c9233903b70022f7e5cc6cd7248ce470022f7e5b35c95f48ce470022f7e5b35c923404c570022f7e5b35c9233900170022f7e5b367d233904e70022f7e5d96cd7248ce478bdf96cd7248ce42104e80022f7e5b96cd233904e7001f96cd7248d193901370022f7e5eb6cd233904e7000008bdf96cd7248cdc60024e8bdb35c923390267001f96cda85c9233901370022f7e5cf6cd233904e7
  | 7, 1, 3 => 0x22f7e5b35c92345ce470022f7e5b35c9233902170022f7e5b35c9233148470022f7e57248ce40ec377002458bdf96cd7248ce470022f7e5b35c9232102670022f7e5b35c95148ce47000007e5b35c8e41981360022f7e5b35c923390a67002538bdf979db348ce470022f7e5b35c9232103b70022f7e5b35c95c48cc570022f7e5b35c96448ca87001f96cd7248ce404c0f70022f829f96cd7248ce470022f7e5db6cd72390667
  | 7, 1, 4 => 0x22f839f96cd7248ce470022f7e5b35c8e41981370022f7e5b36557248ce47002578bdf95c9233903b7002458be267e5b35c9237000008bdf96cd232104e60022f7e5b35c9233907f70022f7e5e76cd7248cc578e22f7e5b35c923390848000008e22f7e5b35c92360022f895f96cd7248ce470022f7e5b35c9233c8e47002458be157e5b35c92370022f7e5b35c92327c8470022f7e5b35c8e4198647002578bdb35c923390267
  | 7, 1, 5 => 0x22f6cd72571233902670022f7e5b35c923390337002589162f7e5b35c92370022f7e5b35c9232a02670022f7e5e76cd7248cc178bdf96cda35c9233908480022f855f96cd72448e470022f855f96cd233904e70022f7e5b35c923474e470025f8bdf96cd7248ce470022f7e5b35c9232a03b70022f7e5b36a17248ce47002539162f7e5b35c92370022f879f96cd723906670022f6cd7248d013902670022f7e5b35c93148ce47
  | 7, 1, 6 => 0x22f6cd7248ce4210267002538bdf96cd233904e70022f7e5b35c9233900f70022f7e5b35c9232a09f70022f7e5b36197248ce470022f82df96cd7248ce470022f821f96cd7248ce47002328bdf96cd7248ce470022f81df96cd7248ce470024e8bdf976db35c8e470022f7e57248d013903b70022f899f96cd233904e7000008bdf96cd233e84e60022f7e5b35c923464e470022f7e5b35c923314a87000008bdf96cd72539236
  | 7, 1, 7 => 0x22f815f96cd7248ce470022f7e57248ce42103b70025b7e5b35c9233901378bdf96cd7248d123908480022f7e5b35c9083906670022f79db35c923390267000008bdf96cd725a12360022f8a1f96cd7248ce470022f7e5b35c8e4198607000008bdf96cd723906660022f7e5b35c95848ce47000008bdf96cd725449f60022f7e5bf6cd7248c847000008bdf96cd232a04e60022f7f1f95c9233903b70022f7e572571233903b7
  | 7, 1, 8 => 0x2338bdf96cd7248ce47002458bdf96cd725452370022f7e5b35c9233907070022f7e5765c9233903b70022f6cd7248ce42a02670022f7e5b35c9233907270022f7e5b35c94348d0870022f6cd755c923390267000008bdf97bdb35c92360022f7e5e75c9233903b70022f85df96cd7248ce47000008bdf96cd7250d236000008bdf96cd7248cef60022f7e5b35c9233144e70022f7e5b35c923390467000008bdf96cd7248cb66
  | 7, 1, 9 => 0x8bdf96cd7e5c923390848002458bdf96cd233904e70024c8bdf96cd7248ce47002318bdf96cd7248ce470022f7e5b35c9232e48470022f7e5b3545233904e70022f7e5b35c9233909e7000008bdf96cd7248cd56001f976db35c9233901370022f855f96cd6048ce470022f7e5b35c9643906670022f7e5b35c9232106670022f7e57248ce42a03b7001f96cd72495233901370022f7e5cc6cda85c92370000096deb6cd7248ce46
  | 7, 1, 10 => 0x22f7e5b35c923418e470022f7e57248ce41383b70022f7e5b35c94548ce470022f7e5b35c9233f8e4796e2f7e5b35c923420e48002458bdf96cd7248d1978bdf96cd7248ce43608480022f7e5b368d7248cc570025b8bdf96cd7248ce470025b8bdeb6cd7248ce470022f7e5b35c9232107878bdf96cd7248ce42107b8000008bdf96cd7248c7b6002458bdf96cda85c92370022f6cd7248ce41382670022f7e5724a9233903b7
  | 7, 1, 11 => 0x21e7e5b35c9233901370022f7e5b35c9233906a70022f7e5b35c923390bc70022f7e5b35c9232e4a870022f7e5e66cd7248ce470022f7e5b35c8e41983b70022f7e5b36497248ce47000008bdb35c9233142660022f809f96cd7248c847002418bdf96cd7248ce470022f7e5b36a1233904e70022f7e5b35c923390427002508bdf96cd7248ce470022f7e5b35c9232a06678be0b7e5b35c9233901b8002458be0b7e5b35c9237
  | 7, 1, 12 => 0x22f7e5b35c8e427c6670024e8bdf96cd7248c8478bdf96cd7255123390848000008bdf95c9233143b60022f871f97adb348ce470022f7e5b35c923448c570022f82df96cd233904e70022f7e5b35c923390237002328bdf96cd233904e70022f7e5b35c8e43146670022f7e5b36397248ce470022f7e5b35c9233909c70022f7e5b348d193904e70022f7e5b35c923390c370022f7e5b35c8e4198267000009162f7e5b35c8666
  | 7, 1, 13 => 0x22f7e5e36cd7248ce470022f84df97adb35c8e470022f7e5b35c908404e470022f895b36a17248ce47000007e5b35c9233901360022f7e5b348ce41384670022f7e5e56cda848ce470022f7e5b35c94c48ce47000008be2668d7248ce460022f6cda35c923390267000008bdf96cce41984e68bdf96cd8f5c9233908480022f7e5db6cd7248ce470022f7e5b35c923390a370022f7e5b35c9233bc2670022f7e5b35c92548ce47
  | 7, 1, 14 => 0x8bdf96cd7248ce42107380025b8be266cd7248ce470024e8bdf96cd7248ca870022f879f96cd72454e47001f96cd7248ce404c0e78bdf97adb35c9233908480022f7e5b35c9233906470022f7e5b35c9233909a70022f7e5a35c9233903b794e4e8bdf96cd7248ce48001fa7e5b35c9233901378bdf973db35c9233908480022f885f96cd7248ce470022f7e5b35c923390547001f96cd7248d083901370022f7f9f96cd7248ce47
  | 7, 1, 15 => 0x22f7e5b35c9234048470022f7e57248d123903b70025b9162f7e5b35c92370022f6cd7248cef3902670022f7e5b35c95348ce470022f7e5b35c9233903170022f879f96cd7248ce470022f7e5b35c9233903e70022f7e5b35c923390137000008bd7248ce40ec2660022f7e5b35c9233900870022f6cd7248d123902670022f7e5d76cd7248ce478bdf96cd9f5c923390848000008bdf976d72420e46002578bdf96cd7248c847
  | 7, 2, 0 => 0x22f7e5b35c923390607000008bdf96cd7248ce468be267e5b35c923404e48000008f62f7e5b35c92360022f879f96cd5c48ce470025b8bdf96cd233904e70022f7e5b35c8fd3906670022f7e5ca6cd7248cc57002578bdf96cd7248ca879262f7e5b35c923404e480022f7e5b35c95c48c847002509162f7e5b35c92370022f7e5b35c95a48ce47001f96cd7259123390137000008bdf96cd72454e460022f7e5b35c923360c57
  | 7, 2, 1 => 0x8bdf96cd7248c7560022f7e5b35c9233901f7002458bdf976db35c92370022f7e5e76cd7248c8470022f7e5b35c923404a878be157e5b35c9233908480022f7e5b35c9233900e70022f7e5ea6cd7248ce470022f7e5b35c95448cc570022f7e5f66cd7248ce470022f7e9f96cd7248ce470022f7e5b35c923390e070022f7e5b35c9233904070022f841f96cd7248ce470022f7e5b35c923420e47000008bdf96cd8f48ca86
  | 7, 2, 2 => 0x94e2f7e5b35c9233908480022f7e5b36b97248ce470022f7e5e76cd7243ce470022f6cd7248ce43602670022f7e5b36b17248ce47001f96cd7248ce40ec1370022f7e5b35c95c48ca870022f7e5b35453648ce470022f7e5e26cd7248ce470022f7e5b35c923400e478be267e5b35c9233908480022f7e5b35c9233149d70024e7e5b35c923464e470022f7e5b363d7248cc578bdf96cd7248ce42107580022f7e5b35c8e42e4667
  | 7, 2, 3 => 0x22f879f96cd23390a870022f7e5da6cd7248ce470022f7e5b35c96448ce470022f7e5eb6cd7248cc57000008bdf979d5448ce460022f6ddb35c923390267001f96cd7248ce427c1370022f8adf96cd7248ce470022f7e57248ce43603b70022f7e5cf6cd7248cc570022f7e5db6cd233904e70022f881f96cd7248ce470022f7e5b35c9232a0847001f96cd7248ce4314137001f96cd7248ce409813700000915f96cd7248c136
  | 7, 2, 4 => 0x22f7e5b35c9232a09770022f7e5b36417248ce47002308bdb35c923390267002458be1e7e5b35c92370022f7e5b35c9233902c70022f869f96cd7248ce470022f7e5d36cd7248ce47002458bdf96cd7248c1370022f6cd72551233902670022f7e5b35c92343ce470022f7f9f96cd233904e70022f7e5b367d7248cc57002458bdf96cd7248c087000007e5b348ce41381360022f7e5e76cd7248ca87002577e5b36a17248ce47
  | 7, 2, 5 => 0x22f7adb35c9233902670022f7e5b35c9233e84e78bdf96cd72545233908480022f7e5b35c92c48ce470022f7e5b35c9233903b70022f73db35c9233902670022f7e58f5c9233903b70022f879f96cd233904e70022f7e5b348ce4138137000008bdf9731b35c92360022f7e572551233903b70022f7e5b35c92346ce470022f7e5b35c9232104e70024e8bdf96cd723906670022f7e5b36097248ce470022f6cd8f5c923390267
  | 7, 2, 6 => 0x2578bdf96cd72390667002388bdf96cd7248c8470022f7e5eb5c9233903b70022f7e5b35c9232a04e70022f7e5b35c9233909f70022f7e5cf5c9233903b70022f6cd9f5c9233902678bdf96cda85c923404e480022f899f95c923420e47002458bdf96cd7248d0870022f7e5b35c923390c570022f7e5e96cd7248ce479162f7e5b35c9233908480022f7e5b35c9233901b70022f7e5b35c923390267000009162f7e5b35c9236
  | 7, 2, 7 => 0x8bdf96cd7248d19390848001f96cd7248ce41981370022f7e5b35c901390667002518bdf96cd7248ce470022f7e5b368d7248c847002538bdf96cd7248cc578bdf96cda85c9233908488bdf96cd724c5233908480022f7e5b348d083904e70022f899f96cd7248cc570022f7e59f5c9233903b70022f7e5b35c923390c17000008bdf96cd233904e60022f7e5c56cd7248ce478bdf96cd7248ce42107f80022f855f96cd7248cc57
  | 7, 2, 8 => 0x22f7e5b35c923448847000008be256cd7248ce460022f855b35c923390267000008bdf9795b348ce460022f7e5b35c8e42106670022f7e5b35c94f48ce470022f7e5bf6cd7248ce470022f7e5d96cda85c8e470022f7e5cf6cd7248cb970022f7e5b35c95248ce47001f96cd7248ce42e41370022f7e5b362d7248ce47000008bdb35c9232102660022f7e5b35c95c390667002458bdf96cd725912378be0b7e5b35c923390848
  | 7, 2, 9 => 0x2538bdb35c9233902670022f855f95c9233903b70022f845f96cd7248ce470022f7e5b35c9233901470022f7e5e76cd723906670022f7e5b35c9233900270022f7e5b35c923390ce70022f899b35c923390267002458bdf96cd7248d1b70022f7e5b368d7248ca870022f6cd7249d233902670022f7e5b35c923390b77002568bdf96cd7248ce470022f7e5b3591233904e70022f7e5b36617248ce47000008bdf95c9232103b6
  | 7, 2, 10 => 0x22f6cd7248ce40981d7002458bdf96cd7248cc57000008bdf96cd6048ce46002538bdf95c9233903b70022f7e5b35c95148cc570022f851f96cd7248ce470022f7e5b35c923390257002458bdf96cd7248c267001f96cd7248ce404c1170022f7e5b35c9233f4e470022f7e5b35c9233903570022f899f95c9233903b7000008bdb35c9232a0266002458bdf96cd7248c3b70022f855f96cd7248cce7000008be156cd72448e46
  | 7, 2, 11 => 0x22f7e5b34b1233904e70022f7e5b348ce41383b70022f7e57248ce40ec397001f96cd7248ce7390137002598bdf96cd7248ce470022f7e5a85c923420e47002458bdf96cd7248c9f70022f7e5b35c923390667000008bdf95c9232a03b60022f7e5b35c95148c9f70022f7e5b35c923448a870024e7e5b35c9233901370022f7e5b35c8e41985f70022f7e5b35c8e41986270024e8bdf96cd72404e470022f7e5b35c8e42a0667
  | 7, 2, 12 => 0x1f96cd7248ce404c1270022f7e5cf5c923390b970022f7e5b35c9233907870022f7e5b348ce427c4e70022f7e5b35c9232107b70022f7e5b36a17248cc570022f7e5b36017248ce470022f7e5b36a97248ce470022f7e5b348ce43144e70022f7e5b35f97248c8470023b8bdf96cd7248ce470022f7e5b348ce4138267000009162f7e5b348c4e60022f7e5b35c923390b970022f891f96cd7248ce470022f7e5b35c9232a0a27
  | 7, 2, 13 => 0x22f7e5b35c9233901170022f6cd7248ce40982170022f7e5b35c94d48ce470022f809f96cd7248ce47002458bdb35c9233902670022f82df96cd7248cc57000009062f7e5b35c92360022f6cd7254523390267002577e5b35c9233901370022f7e5b35c9233906d70022f7e5b35c923464c570022f891f97ad7248ce470025b8bdf96cd7248ce070022f7e5b35c8e41984e70022f7e5b35c92336084796e2f7e5b35c923390848
  | 7, 2, 14 => 0x22f7e57248cf23903b70022f6cda85c9233902670022f7e5b363d7248c8478bdf976db35c9233908480022f7e5b35c923390197000008bdf96cd7248ca360022f7e5b35c92339ce47002548bdf96cd7248ce470022f7e5b35c923360a870024e8bdf96cd7248ce47001f96cd7248d013901370022f7e5b35c95448c847002458bdf95c9233903b70022f7e5b36357248ce47000008bdf96cd723146660022f7e572545233903b7
  | 7, 2, 15 => 0x22f82db35c923390c570022f7e5b35c9233901270022f7e5cf6cd7248c8470022f82db35c9233902670022f7e5b368d723906670022f7e5a85c9233903b7001f96cd7248ce42101370022f7e5b35c9233903770022f825f97adb35c92370022f6cd7248d193902670022f7e5b35c923390da7000008bdf96cd9f404e46000008bdf96cd3648ce460022f7e5b35c8e41985c70022f7e5b35c9233904a7001f96cd7257123390137
  | 7, 3, 0 => 0x2578bdf96cd7248ce47000008bdb35c8e41982660022f7e5c36cd7248ca870022f7e5b36c17248ce47001f979db35c9233901370022f7e5b35c9232107370022f7e57248d193903b70022f7e5b35c9233908f70022f7e5b35c95448ca870022f7e5b35c923390037000007e5b35c92304c0e60022f7e5f16cd7248ce470022f7e5eb6cd7248c847002458bdf96cd7248c667002457e5b35c923390d870022f7e57248ce40ec337
  | 7, 3, 1 => 0x22f7e5b35c9123906670022f7e5b348ce41984e7001f96cd735c9233901370022f7e5b35c9233902e78be1e7e5b35c9233908488bdf96cd7248ce4210138002458bdf96cdaa5c9237000008be1c7e5b348ce460022f7e5b35c93d48ca870022f7e5b363d7248ca87000008bdf96cd7248c086002458bdf96cd7248cb970022f7e5b367d7248c8470022f7e5b35c9233908a70022f82df95c9233903b70022f7e5b35c94748ce47
  | 7, 3, 2 => 0x22f7f1f96cd7248ce470022f825f96cd7248ce470022f7e5b35c95c48ce470022f7e5eb6cd7248ca870022f7e5b35c96248ce470022f7e5b36697248ce470022f7e5b348ce42e44e70022f7e5cf6cd7248ca870022f7e5b35c92304c0e70022f7e5b35c923404e470025b8bdf96cd7248cc570022f7e5b35c9233904170022f855f96cd72420e47001f96cd7248ce42a0137000008bdb35c9233bc266000008bdf95c8e41983b6
  | 7, 3, 3 => 0x2549162f7e5b35c92370024e9162f7e5b35c9237001f96cd7248ce41381370022f7e5b35c96a48ce470022f7e5b357123404e478bdf96cd7248d08390848000008bdf96cd7248ce060022f7e5b35c923314c370022f7e5e75c95448ce470022f7e5b35c9233908470022f7e5db5c923420e470022f7e5b35c9233fce470022f7e5b367d7248ca87002418bdf96cd7248cc57000008be137e5b35c8e460022f7e5b366d7248ce47
  | 7, 3, 4 => 0x8bdf9765b35c8e460022f7e5b35c94c48cc57002538bdf96cd7248c8470022f7e5b35c923454e47002318bdf95c9233903b70025b8bdb35c9233902670022f7e5b35d97248ce470022f7e5b35c9233e8e470022f899f96cd7248c8470022f7e5db6cd7248cc570022f865f96cd7248ce470022f7e5b35c923314a370022f7e5b35c9232107570022f7e5e76cd7248ce470022f855f96cd7248c847000008bdf96cd7248c0e6
  | 7, 3, 5 => 0x22f7e5b35c923390de70022f7e5b35c9233905f70022f7e5b35c9233906270022f7e5b348ce41384a70025b8bdf95c9233903b7002538be1e7e5b348ce470022f7e5b35c923390a870025a8bdf96cd7248ce470022f7e5b35c8e43606670023d8bdf96cd7248ca87000007e5b35c9233141360022f7e5b35cd7248ce470022f7e5b35d57248ce470022f7e5b35c923390d270024e8bdf96cd233904e70022f7e5b35c923390977
  | 7, 3, 6 => 0x22f879f96cd7248cc570022f7e5b35c9233141370022f7e5b35c9233904870025d8bdf96cd7248ce470022f7e5c06cd7248ce470022f7e5b348d01390a870022f899f96cd7248ca870022f7e5b36317248ce470022f6cd7248ce40982370022f7e5b35c92a48ce470022f855f96cd7248ca87002578be267e57248ce47000008be1e6cd5c48ce46002579162f7e5b35c92378bdf96cd7259123390848000008be1e7e5b348ca86
  | 7, 3, 7 => 0x8bdf96cd72474e460022f7e5b363d723906670022f7e5b35c9233901770022f7e5bc6cd723906670022f7e5b35e5723906670022f7e5ce6cd7248ce470022f7e5b35c9233904e7002458bdf96cd7248d017002578bdf96cd233904e70022f7e5de6cd7248ce470022f7e5b35c9543906670022f76db35c9233902670022f7e5b36117248ce47002538bdf96cd7248ca87001f96cda35c9233901370022f7e5b35c923390dc7
  | 7, 3, 8 => 0x22f7e5b35c912404e47002538bdf96cd7248cdc70022f7e5b348d013904e70022f7e5b35c95148c8470000094df96cd6448ce468bdf96cd7248ce42103b80022f7e5b35c9232a09b70022f7e5db5c9233903b7000006cd7248ce4098136002458bdf96cd72571237
  | 8, 0, 0 => 0x22f7e5b35c9232a1a538bdf96cd7248ce478be267e5b35c923391e2f855f96cd7248ce470022f7e5b35c923211a2f7e5b367d7248ce478bdf97adb35c923391e2f7e5cf6cd7248ce478bdf96cd8f5c923391e2f7e5b35c95448ce478bdf96cd7248ce4361c008bdf95c9233903b68bdf96cd7248d12391c008bdb35c9233902668bdf96cda35c923391c008bdf96cd7248cc56
  | 8, 0, 1 => 0x2458bdf96cd7248da2f7e5b35c9233903b78bdf96cd7259123391e2f7e5b35c923420e470022f7e5b35c923391a2f879f96cd7248ce478bdf96cd7248ce404dc007e5b35c9233901368bdf976db35c923391e5b8bdf96cd7248ce470022f7e5b35c8e4199a2f82df96cd7248ce478bdf96cd7248d19391e2f7e5b36a17248ce479162f7e5b35c923391e2f7e5b35c95148ce47
  | 8, 0, 2 => 0x8bdf96cd7248ce4139e2f7e5b35c923390a878bdf979db35c923391e2f7e5b35c9233908478bdf96cd7257123391e2f7e5b35c923404e4795e2f7e5b35c923391e4e8bdf96cd7248ce478bdf96cd7248ce42e5e2f7e5b35c9233906670022f7e5b348ce4139a2f7e5b35c9233909f78bdf96cd7248ce4315e2f7e5b35c923390267
  | 9, 0, 0 => 0x8bdf96cd7248ce46
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xe3f8c800000000e30000c7400000e0f800c006000000e0c007060000ff183fc0c100001f07f83fc0000000fff8003f0000000007ffff
  | 0, 1 => 0xe7c03f3e00001c073738b900001c07300000000000000700390000ffffffffff0000fffff8ffc60000e3f8cfffff0000e3f8c8c746
  | 0, 2 => 0x3ff0000003fc0ffff00fff8003fffff000007ffffffff000000003f0000ffffffffff0000fffff800000000ff0007ffc00000e0f807c03f
  | 0, 3 => 0x3f00000003f3ee38c1c073738b9e38c00000738b91c73e3f8c8c7461c73000000c746fc0fff183fc0c1fc0f000007c0c103ff1f07f83fc0
  | 0, 4 => 0xffffe3f8cfffffffff000007ffffffff00000000000000ff0007ffc00000000007ffc0fc00e0f807c03ffc00000007c03f03f000e7c03f3e
  | 0, 5 => 0x1c73e3f8c8c7461c7300f8c80006fc0fff183fc0c1fc0f001838000103ff1f07f83fc003ff0007f80000fffffffffffffffffffffff80000
  | 0, 6 => 0xfff80000fc00e0f807c03ffc0000f800003f03f000e7c03f3e03f000e7c0003ee38c1c073738b9e38c00073000391c7300f8c8c746
  | 0, 7 => 0xffffffc0ffffffffffffffffffff0007ffc0ffffffffffc0ffffff00fff8003fffff00e7c0003effff00000000000000fffff80000
  | 0, 8 => 0x38c1c073738b9038c1c073038801c7303f8c807461c730300c8c7460073e3f8c8c74600730300c80740000f1f003800c0ffff00ffffffff
  | 0, 9 => 0x3fffffff8ffc603ff1f07f83fc003ff000000000003f01f07f83f0000001f07f8000000001f00003fc003fc1c07f03f8003f00007c03f00
  | 0, 10 => 0x1c03e31808c040ffff1ffff83ffffc001ff8003fffffff1f07fffffffc001f07ffc03fffff1f07ffffc103ffffffffffff03ffe0f807c03f
  | 0, 11 => 0xfc00e01807c001e38c1c073700b9e00c1c073738b9e00c1c003700811fffff1ff8ffc01c73e3f8c8c0461c73e31808c7461c03e3f8c8c746
  | 0, 12 => 0xfc0fffffffc0fffc0fff183fc0c1fc0fff0007c0c0fc0f0000000000fc00ff183fc0010000ff18380000fc00ff1807c0c10000ff0007c0c0
  | 0, 13 => 0x3f0ffe7c7c0feffffff1fffc0c1ffffff183fffff03f0ff18383f3effffff183fffc1fc0ffffffffffffc0f00e7c03f3efc0ffff8ffc7c7
  | 0, 14 => 0x1c70e0f8c0c706fc00e0f807c03f1c00e0f800c0060000e0f8000000007000e0c00706ffffff1fffffc1fff0e01fc7ff01ffffffffffc0ff
  | 0, 15 => 0x1c7300000000000000e3f8c8c7401c00e3f8c8c0060070e3f8c807060000e3f8c800001c00e3f800c7460070e3e0c0c7460000e30000c740
  | 1, 0 => 0x1c73fffff8ffc61c73e3fff8c77f1c73e3f8cfffff1c73e3f8c8c7461c73e3f8c800001c73e30000c7401c73e0f800c0061c7300e0c00706
  | 1, 1 => 0xffffe3f8cfffffe38ce3f8cf38b9fc7fe3f8cfc7c71fffe3f8c8ffc6ffffe3f8c8c77f1c73ffffffffff1c731c073738b91c73fff8ffc7c7
  | 1, 2 => 0x1ffffffff8ffc603fffffff83fc00000fffff800001f8cfcff30f8861c7ffff8f8c7c6ffffe3fff8c77fe38ce30730c7791fffe3fff8c746
  | 1, 3 => 0x380000700383803800000000000000000070000000000000000380000000000000038fc7ffff8ffc7c7e07c1ce0f70787ffffffffffffff
  | 1, 4 => 0xe0000000000000e0000000000000000000000700000000000000003800000000000000000000000700001f83e31f08f87803801c073738b9
  | 1, 5 => 0xe00c1c003700b9e38c0007370039ffff000007fffffc00000007c03fe000000007003fe38c00000738b9e0001c073738b9e0000000070039
  | 1, 6 => 0x1c00000000e3800007073839e3800000070039e00000070700390380000700383800000007000000e0000000073839e0730300cf0779
  | 1, 7 => 0x1c00073880e0001c0007003900001c0000000003801c070738b81c731cf8cf388600001c073738b900001c0007388000000000000000
  | 1, 8 => 0xe38c1c0730003900001c073738b900001c073000000000000000000000000000000000e3801c070738b9e0001c000738b9e0000000070039
  | 1, 9 => 0x1c0737000003801c0730383803801c0730000000001c0730380000001c073000381c731c0730c746e00c1c07370081038c1c07303880
  | 1, 10 => 0xe0001c073738b903801c073738b800001c0737388000001c07300000e3801c07373839e0001c07370039e0001c07300000e0000000070039
  | 1, 11 => 0xe38c1c000738b9e38c1c00073880e38c0007073839e38c0000070039e38c0000000000e38c0007003838e38ce3f8c8c746e38c0000000000
  | 1, 12 => 0xe38cffffffffffe38c1f07ff3ff9e38c1c0737ffffe38c1c073738b9e38c1c07373880e38c1c07370039e38c1c07303838e38c1c07300000
  | 1, 13 => 0xffff1c0737ffffffff1c073738b9e38c1c0737fff9ff8c1c0737f8bfe3fc1c07373fbfff8f1c0737f8f9e3ff1c07373ff9ffff1c073738bf
  | 1, 14 => 0x3ff1f07f83fc000001f07f80000e38c1f07373ff9e3fc1c07f73fb9e38f1f073f38f9ffff1cffff38bfffff1c073738b9e3ff1c07ff38b9
  | 1, 15 => 0xe000000000000000000000ff8fff1f3ff8f9ff8f1c073738b9ffff1f07ffffffe3ff1f07ff3ff9e3ff1c073738b9e38c1f07ff38b9
  | 2, 0 => 0x38000e700383e000f1fe03800fe0000e0f807c03f000000e7c03f3e000000e000003e00000000000000
  | 2, 1 => 0xe0003f3e00000000003f00000000e000003e03800007003f38fc0f0018383f010000000007ffc003f00000003f3e00000000003f00
  | 2, 2 => 0xe7c03f00038000e7c0383e000000e7c0003e038000e7c03838fc0f00e7c7c0c1000000e7c0000000000000000000038000e7003f3e
  | 2, 3 => 0x3f000e0003f3e03f00007003f3803f00000003f0003f000e000003e03f0000700383803f0ff183fc0c103f00000000000000000e7c03f3e
  | 2, 4 => 0xffff00e7c7ffff03ff00e7c03ffe03f0ffffffffff03f000fff83f3f03f000e7c03f3e03f000e7c03f0003f000e7c0003e03f000e7c00000
  | 2, 5 => 0x1c73e3ffc8c7461c73e3f8c8ff461c73e3f8c8c77e03ff1fe7f83ffe03ff00e7c03f3effff00fff83f3f03f000fff83f3e03ff00e7f83f3e
  | 2, 6 => 0xe38c1c073738b9e00000e007003fe0000000070039e0000000070039000000e000003ee00000000700391ff3e3ffc8ff7e1ff3e3f8c8c746
  | 2, 7 => 0x1c0730000000001c00073f80e3f000e7c73f3fe3f0000007003903f000e7c03f3ee0000000073f39e38c1ce73738bfe38c1c073738b9
  | 2, 8 => 0x1ce7f0000000001c0730000003f01ce7c73fbe03f000e7c03f3ee38c1c07373fb9e38c1c073738b900001c07303f00e38c1c073738b9
  | 2, 9 => 0xe3fc00e7c03f3ee3fc1c073738b9e3fc000000000003f01ce7f03f3e03f000e7c03f3e03f01c07300000e38c1ce7f738b9e38c1c073738b9
  | 2, 10 => 0xe000e00007c039e000000007003903ffe007ffc0000000e00007c000000000000000000000e000000000e3fc1ce7f73fbfe3fc1c07373fb9
  | 2, 11 => 0xe000e0f8070039e000000007003903ffe0f8003fc00000e0f80000000000000000000000000000000000e000e0e007c03f0000e0e007c03e
  | 2, 12 => 0xfc000000000000fc00e0f800c006fc001f07f83fc0fc0000000000000000e0f807c03e0000e0f807c000e000e0f807003f0000e0f800003e
  | 2, 13 => 0xfc00e0f8000000fc00e00007c039fc00e00007c000fc0000e007003ffc000000070039fc0000e000003efc00000007c03ffc000000070039
  | 2, 14 => 0xfc03e3f80fc07fffffe0ffffc03fffffe0f807fffffc0fe0f807c0fffc00fffffffffffc00e0f807c03ffc00e0f807c000fc00e0f800003e
  | 2, 15 => 0xff80e0ff07f83ffc73e3f8cfc77ffc73e3f8c8c746fc00e3f8cfc03f1c73e3f8c8c7461c73e3f8cfc746fc0ffff83fc0fffc0fe0f807c03f
  | 3, 0 => 0xe38c1c073738b90000fcff30000000001c07300000fc00fcf807f8bffc00e0f807c03fe38cfc0737f8b9e38c1c073738b90000fc0007f880
  | 3, 1 => 0xff8cfcff37f8bfff8ce0f807c03fff8c1c073738b9ff8c0000000000fc00fcff37c03ffc00e0f807c03ffc001c07300000e38cfcff3738b9
  | 3, 2 => 0x3f000e7c03f3e0000e0ffc00000fc00e0f807ff3ffc00e0f807c03ffc00e0f807c03f03f0e0e7c7ff3e03f000e7c03f3e0000e00007ff00
  | 3, 3 => 0xfff0e0ffc7ff3ffff0e0f807c03ffff000e7c03f3efff00007073839fff00000000000fc00e0ffc7c03ffc00e0f807c03f03f0e0ffc03f3e
  | 3, 4 => 0xff0007c0000000ff00003f000000ff00073880ffffff0000003f0000ff0000000000000000000000fffcfcfff7ffbffffc1c073738b9
  | 3, 5 => 0xe00007ff000000e00007c00000001c00073f8000000000003f000000000000000000001c00073880000000fff8003f00000000000000
  | 3, 6 => 0xffffff0007ffffffff000007ffff0000ffffffffff0000ff183fffc10000ff0007ffc00000ff0007c0000000ff00003f000000ff00000000
  | 3, 7 => 0x1c73fff8cfffc61c73e3f8c8c7461c73fff8c8c746fc0fff183fffc1fc0fff183fc0c10000ff183fffc003ffff07ffffc003ff1f07f83fc0
  | 3, 8 => 0xe38cff073738b9e38c1c073738b90000ff0730000000001c07300000e000ff0007fff9e00000000700390000ff0007ffc00380ff0707fff8
  | 3, 9 => 0xe38cff0737fff9e38cff0007ffc0e38c1c07373fb9e38c1c073738b9e38c00000000000000ff0737ffc00000ff0007ffc000001c07300000
  | 3, 10 => 0xffe7c7ffc00000ff0007ffc003f0ffe7c03f3e03f000e7c03f3e0000ffe7c000000000ffe007fffe0000ff0007ffc0000000e000003e
  | 3, 11 => 0xfc00e0f807c03f0000fff8000000e3fcffe7f7ffffe3fc1c073738b903f0ffe7c7fffe03f0ff0007ffc003f000e7c03f3e03f00000000000
  | 3, 12 => 0xfc00fff807fffffc00ff0007ffc0fc00e0f807c03ffc001c000738b9fc0000000000000000fff807ffc00000ff0007ffc0fc00fff807c03f
  | 3, 13 => 0x1c07300000000000000000000000e3f8c800000000000007ffff00000000000000fff0ffffc7ffffff8cffff37ffffff8c1c073738b9
  | 3, 14 => 0xff073000000000ff000000000000e0ffc000000000e0f800000000001ce7f0000000001c07300000000000e7c0000000001f07f80000
  | 3, 15 => 0xfc0fff183fc0c103fffffff83fc003ff1f07f83fc0fffffffff8003fffff00fff8003f0000ffffffffff0000fffff800000000fff8000000
  | 4, 0 => 0xffffff38800000fffff80000e000ffffff0039e00000000700390380fffff838381c73fffff8c7461c73e3f8c8c746fc0fffffffc0c1
  | 4, 1 => 0xfffff800000000fffff8003e0000fffff800000000fffff80000e38cffffff38b9e38cfffff80000e38c1c073738b9e38c0000000000
  | 4, 2 => 0xe3fcffffff3fbfe3fc1c073738b903f0fffff83f3e03f0fffff8000003f000e7c03f3e03f01c0730383803f000000000000000fffff83f00
  | 4, 3 => 0xff8c1c073738b9fc00ffffffc03ffc00fffff80000fc00e0f807c03ffc001c07370039fc0000000000000000ffffffc0000000fffff80000
  | 4, 4 => 0xe38c1c073738b90000ffffffffc00000fffff800000000ff0007ffc000001c0737388000000000000000fff0ffffffff3fff8cfffffff8bf
  | 4, 5 => 0xffff0000000000fc00fffffffffffc00e0f807c03ffc00000000000003f0fffffffffe03f000e7c03f3e03f00000000000e38cfffffffff9
  | 4, 6 => 0xffffe3f8c80000ffffe30000c740ffffe0f800c006ffff00e0c00706ffffff183fc0c1ffff1f07f83fc0ffff00fff8003fffff000007ffff
  | 4, 7 => 0xffff1c00073880ffff0007073839ffff0000070039ffff0000000000ffff0007003838fffffffff8ffc6ffffe3f8cfffffffffe3f8c8c746
  | 4, 8 => 0xffff1f07ff3ff9ffff1c0737ffffffff1c073738b9ffff1c07373880ffff1c07370039ffff1c07303838ffff1c07300000ffff1c000738b9
  | 4, 9 => 0xffff1c07373fb9ffff00e7c03f3effff00e7c0003effff00e7c00000ffff0000003f00ffff0000000000ffff00e000003effff0000000000
  | 4, 10 => 0xffffff0007ffc0ffffff00000000ffffe0ffc7ff3ffffffcff37f8bfffffe0f807c03fffffe0f8000000ffffe00007c000ffff1ce7f73fbf
  | 4, 11 => 0xffffffffffffc0ffffffffffc03ffffffffff83f3effffffffff38b9fffffffff80000fffffff807ffffffffffe7c7fffeffffff0737fff9
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x41404002000000414040430200004040004102000041404043020000280812000100000502401200000000291000110000000001490a
  | 0, 1 => 0x4563415b1a00002c2b13181900002c2b1210110000282913081900004542415b0a0000454240530200004140414b0a00004140404302
  | 0, 2 => 0x12500000024c0249000291000352490000001492e2490000000002400006d6b535b1b00006d6b52121100006d42435b0a0000686913491b
  | 0, 3 => 0x25b00000016d2e61842c2b1738b9618400000528a80c31414040c7460c31000000c546480528081680c1480500000480c0012505024036c0
  | 0, 4 => 0x6db5414045efee6db5000005edee6db5000004a4e449256d4247ffca4925000005edca6c90686917c93f6c90000005c92e25b04563417f3e
  | 0, 5 => 0x145241d0c8430614520090880004900a28183a0001900a0018380001024a0506e81200024a0004a800006db56d6b57ffff6db56d6b56b6f5
  | 0, 6 => 0x924a00bdb80011b49068f913493fb49000b910003526d045e7c15b3e26d000a5800034a2882c2f331839a288002d3000311c73009088c546
  | 0, 7 => 0xdb6f00bdbdeddbb6da6dfffb5b3fb6da6dd6eb5b2eb6da28bdba0035b6da00bdb80035b6da00b5a80034b6da0094a80024924a6dfffa1211
  | 0, 8 => 0x30c3c2f333899030c140620308014730390c806440c730300c8c74600634340c8474200630300c80640000f12002800c0ffff00bdbdedff
  | 0, 9 => 0x36f5746e877c2036f1706e836c0036f1204a824c0036a1706e83600024a1706e81200012517024036c0036c1506e0368003600506c03600
  | 0, 10 => 0x18038210088040b7ff17bff836f5b5b517bb5036f56fff1706edffee6eda1706eddb2e4b6f1706ecb6c0036f7f6ffb7fdb036f7a6dbb6ddb
  | 0, 11 => 0xd800a818168001e28c382d3600b1c00c3c2b371899c00c38083600811b6f9716e8b6c01c5382908880441c33821008c5461803c35048c342
  | 0, 12 => 0xd80fba393e80d1d80fba183e80c1d80fba102e80c0d80f92102c80c0d80aba183e8001900aba183a0001d805ba181680c14805ba000680c0
  | 0, 13 => 0x6ed5baa58680f4da4fba1cbe80c1fdbfba183fedefb5baba183b6d2fd92fba183ea4c1d80fff7b7fdbdbd80fd7736ddbdad80ffb587ec3c3
  | 0, 14 => 0x1c70c1d0c0c7067c90c0d005c92e1c10c0d000c1061000c0d0000000047041c0c04706db6fbf1efeb6c1db60ad1ed6b601fedfbabdbe80f5
  | 0, 15 => 0x1c7382908884441863c3d0c8c7421c52c3d0c8c3061472c3d0c847061042c3d0c802001c31c3d040c7460c71c3c0c0c7460821c34040c742
  | 1, 0 => 0x1c73c7d2c8d7461c73c3f9d8c7571c73c3d0c9cf4e1c73c3d0c8c7461c73c3d0c886441c73c3d0c8c7461c73c2d088c5461c73c3d0c8c746
  | 1, 1 => 0x7df7c3d0cdefee71c6c3d0cd2aa85c77c3d0ccc7c61d77c3d0c8e7c63cf3c3d0c8c7661c73effbdbdf5f1c73aebb9b9c5d1c73ebd8dac747
  | 1, 2 => 0x1f7fd7d6e8f7c6136fd7d6e836c0124ad7d6e812001f1cd4d620f1861c7fd3d0e8c7c6befbc3fdf8c777aaa9c36d70c7731e7bc3d4e8c746
  | 1, 3 => 0x2380042701383823800004002020020004270010100100040201380820800021010838dc7ffbd8fec7c7c47c79c8f647877fffd7d6edffee
  | 1, 4 => 0xe0802829160031e0800000040020c0002829170819a080282913083980002829120011400028000708083b83863709b87823802c2f133839
  | 1, 5 => 0xe08c38293708b9e288282d370839edb5282917edffec90282917c93fe490282917493fe18428291728b9e0802c2b171839e0802829170839
  | 1, 6 => 0x3c02021000e3802c2f173839e380282d172839e2802c2f171839a3802c2f13383982002c2f121011e1802c2b173839e0e32b29df0e79
  | 1, 7 => 0xc1043c2b173899e0803c2b17183980003c2b12101163843c270738b855563c928f388c41043c2b17389941043c0207388841041000042080
  | 1, 8 => 0xa2883c2f32103182083c2f33181982083c2f3210118208382d32001182081004200000e3843c2f1738b9e1843c2b1738b9e18438291728b9
  | 1, 9 => 0xc2083c2f371819a3883c2f333839a3883c2f32303183083c2f333819a2883c2f3318398e393c2f32d557c20c3c2f361091830c3c2f323091
  | 1, 10 => 0xe38c3c2f3738b9e38c3c2f3738b9c30c3c2f373899c30c3c2f363091e3883c2f373839e2883c2f371839e2883c2f361031e288382d370839
  | 1, 11 => 0xe38c3c2f3738b9e38c3c062738a8e38c3c2f3738b9e38c382d3728b9e38c382d3620b1e38c14272538b8e38c51446463a2e38c10042420a0
  | 1, 12 => 0xe38c7d6f777bbbe38c3d2f773ab9e38c3c2f3779bbe38c3c2f3738b9e38c3c2f3738b9e38c3c2f3738b9e38c3c2f3738b9e38c3c2f3630b1
  | 1, 13 => 0xefbd3c2f37fdffefbd3c2f37bcfdebad3c2f37fdfbef9c3c2f37f9bfe7bc3c2f377dbfeb8d3c2f37b8f9e3ad3c2f373cf9e79c3c2f3738bd
  | 1, 14 => 0x836f3f2ffa36d1824a3f2ffa1211e3ad3f2f773ef9e3ec3d2ff73eb9e38f3e2f3f38f9f7de3cbfbf38bdf7de3cbfbf38bde3ce3c2fbf38b9
  | 1, 15 => 0x40e10000100000404001490afb8fbe3f3fb8f9fb8fbe3f3fb8f9efff3f2fffffffe3ef3f2fff3ef9e3ef3e2fbf3cf9e3ce3f2fff3ab9
  | 2, 0 => 0x120000000240000004542401200279044e701793e249f52e12949fe249068e913493f249045e3415b3e249040e101493e24900080000024
  | 2, 1 => 0x25b045e3417f3e25b045c2417f2e249045e3415b3e23a04567417f3a912a455a797f0b4925454245ffca25b04542417f2e01204542417f0a
  | 2, 2 => 0x36045e7c17f1a27d045e7c17b3e26d045e7c15b3e23c045e7c13a384a4545e7c492d0024045e7c012100240008480000027b045e7417f3e
  | 2, 3 => 0x27f045e7c17f3e27f045e7c17f3e27f045c6c17f2e27f040e5816d3e27f004a7813c3c27f0288c92242527f0008480242427f045e7c17f3e
  | 2, 4 => 0x6ff545e7c5fffe27f545e7c17ffe27f06defd37f3f27f045efd17f3f27f045e7c17f3e27f045e7c17f3e27f045e7c17f3e27f045e7c03634
  | 2, 5 => 0x1e73c7f7c8d7561d73c7d2c9ff4e3cf3c3f1c9cf7e27ff57e7e97ffe27ff57e7e97ffeb7fa45fff97f3fb7fa45fff97f3f27fa45e7e97f3e
  | 2, 6 => 0xe38c7c6f3779bbe49068e917493fe49068e917493fe49028a917083da49068e913493fe080686917493b3ff3c7f7c9ff7e3ff3c3d4c8e766
  | 2, 7 => 0x82087d6f72121141247d42477f8ae7f06defd77f3fe7f028ad972c3da7f06defd37f3fe1a06d6b577f3be79c7cef3779bfe79c3caf3738bd
  | 2, 8 => 0x82487deff2121182483cafb2101167f47de7c77fbe67f455e7c57fbee3ac7d6f777fbbe3ac3c2f373cb983287d6f737f1be38c7d6f773ab9
  | 2, 9 => 0xe7fc55e7e57fbee7fc3cafb73cbde7fc1084a424a4a7f87deff37f3fa7f855e7e17f3ea7f83cafb23435e3cc7deff73ab9e3cc3cafb738b9
  | 2, 10 => 0xe880e86917c93be880a8291788394a4ae844afc90a4800e84007c90a480080000480000000e840020000e7fc7deff77fbfe7fc7deff77fbf
  | 2, 11 => 0xf080e8f9170839f080a8b91708399125e8f91224d19000e8f91200119000a8b912001190008090000000ec90e8e917c93f6c90e8e107c93e
  | 2, 12 => 0xfc90a8b9168035fc90c0d004c126fc908592449224fc908090048024fc90e8f917c93fd800e8f917c91bf490e8f917493fb490e8f913493f
  | 2, 13 => 0xfc90e8f9168035fc90e8f917c93ffc90e8d007c92efc90e8f917c93ffc90e8f917c93ffc90c0f105c93efc90a8b917c93ffc90a8b917883d
  | 2, 14 => 0xfc93eaf91fc97ffedae8fdbfc93ffdb5e8f917edfffc95e8f917c9fffc90edfb57db3ffc90e8f917c93ffc90e8f917c93ffc90e8f917c93f
  | 2, 15 => 0xff90ecff17f93ffcf3ebf9dfcf7ffcf3c3d0ccc766fcd2ebf9dfcb3f9c73ebf9dac7575c73ebd0cfcf4efc9ffaf93fc9fffc9ffaf93fc9ff
  | 3, 0 => 0xf38cbcbf3738b99208fcff3210119208bcbf321011fd94fcfb17f9bffd94f8f917e9bfeb8cfc6f37f9bbeb8cbc2f37b8b94904fc4207f98a
  | 3, 1 => 0xff9cfcff37f9bfff9cf8fd37e9bfff9cbcbf37b8bdff9c909424a0a4fe98fcff37d93ffe98f8fd37c93ffe98bcbf369035f38cfcff3738b9
  | 3, 2 => 0xb7f0c5f7c17f3e9240edffd21211fdb0edfb57ff3ffdb0e8f917ed3ffc90edfb57db3f6ff0ede7c7ff3e6ff0c5e7c5ff3e4920ed4247ff0a
  | 3, 3 => 0xfff0edffd7ff3ffff0e8fd97ed3ffff0c5f7c5ff3efff0acbf97bc3dfff0809484a424fed0edffd7db3ffed0e8fd97c93fb7f0edffd37f3f
  | 3, 4 => 0x4800ff4247db0a0120ff42437f0a4104ff42473a882490ff424212240000ff4242120000009200000000fffcfdfff7ffbffffcbcbfb7bcbd
  | 3, 5 => 0x4925ff4247ffca4925fa4007edca4925ff4247ffca4925d74245ffca4925d74245ffca4925be0207bcc84925922914a4d14925920004a4c0
  | 3, 6 => 0x6db5ff4247ffee6db5920005edee4925ff6b57ffdb4925ff4a57ffcb4925ff4247ffca4925ff4247ffca4925ff4247ffca4925ff4246b6c0
  | 3, 7 => 0x5d77ffd2cfffce5d77d3d0cce7c61c73ffd2cad746d92fff5a7fffcbd92fba183ea4c1d92fff5a7fffcb4b6fff46efffca4b6f9706ecb6c0
  | 3, 8 => 0xe38cff6f773ab9e38cbe2f3738b98208ff6f7212118208be2f321011e9a5ff6b57fffbe9a5ba2917acf9c925ff6b57ffdb6ba5ff6747fffa
  | 3, 9 => 0xebadff6f77fffbebadff4667ffeaebadff6f77fffbebadbe2f37bcf9ebad920424a4e0cb2dff6f77ffdbcb2dff4667ffcacb2dbe2f36b4d1
  | 3, 10 => 0x4b65ffe7c7ffda4b65ffc6c7ffca27f0ffe7c37f3e27f0d7e7c17f3e0240ffe7c212106db5ffe347fffe6db5ffc247ffee6db5d2e105edfe
  | 3, 11 => 0xfc90faf917c93f9000fffb521211effdffeff7ffffeffdbeafb7bcfd6ff5ffe7c7fffe6ff5ffc6c7ffee6ff5d7e7c5fffe6ff5928484a4e4
  | 3, 12 => 0xfdb5fffb57fffffdb5ffd247ffeefdb5faf917edfffdb5bebb17bcfdfdb5929004a4e4d925fffb57ffdbd925ffd247ffcafc90fffb57db3f
  | 3, 13 => 0x924abebfba1011924ababdba0011924ad3d4e80200924a9294a9490a924a9294a80000fff5ffffd7ffffffbdffff77ffffffbdbebf37bcfd
  | 3, 14 => 0x924afffffa1211924affd6ea1200924afffffa1211924afafdba0011924afffffa1211924afffffa1211924ad7f7e81210924abfbffa1211
  | 3, 15 => 0xda4fba9cbe80c1936ffffffa36d1936f9796e836c0b6dafffffa1235b6da92bdb80035924afffffb5b1b924afffffa1211924afffffa1211
  | 4, 0 => 0xd34effffff3a99d34efffffe3291f2caffffff1a39f2cababdbf0839b3cafffffb3a399e7bfffffad7579e7bd3d4e8c746da4ffffffe92d1
  | 4, 1 => 0x936afffffa3611b6dafffffb5b3fb6dafffffa1235924afffffb5b1bf3ceffffff3ab9f3cefffffe32b1f3cebebfbf38b9f3ce9294ac20a0
  | 4, 2 => 0xf7feffffff7fbff7febebfbf3cbdb7fafffffb7f3fb7fafffffa3635b7fad7f7e97f3eb7fabebfbb3c3db7fa9294a82424936afffffb7f1b
  | 4, 3 => 0xffdebebfbfb8bdfedaffffffdb3ffedafffffe9235fedafafdbfc93ffedabebfbf983dfeda9294ac8024da4affffffdb1bda4afffffe9211
  | 4, 4 => 0xfbefbebfbfbcf9db6fffffffffdbdb6ffffffeb6d1db6fffd6efffcadb6fbebfbfbcd9db6f9294aca4c0fffaffffffff3fffdefffffffbbf
  | 4, 5 => 0xffff9294aca4e4fffffffffffffffffffafdbfedffffff9294aca4e4ffffffffffffffffffd7f7edfffeffff9294aca4e4fbeffffffffffb
  | 4, 6 => 0xffffd3d4eca6e4ffffd3d4ece7e6ffffd2d4ace5e6ffffd3d4ece7e6ffffba9cbea4e5ffff9796ecb6e4ffff92bdbca4f5ffff9294adedee
  | 4, 7 => 0xffffbe96afbcecffffbebfbfbcfdffffbabdbfacfdffffbabdbea4f5ffff96b7adbcfcffffd7d6ecf7e6ffffd3d4edefeeffffd3d4ece7e6
  | 4, 8 => 0xffffbfbfffbefdffffbebfbffdffffffbebfbfbcfdffffbebfbfbcfdffffbebfbfbcfdffffbebfbfbcfdffffbebfbeb4f5ffffbebfbfbcfd
  | 4, 9 => 0xffffffffffffffffffd7f7edfffeffffd7f7edfffeffffd7f7ecb6f4ffffd7d6edffeeffffd7d6ecb6e4ffffd2f5adedfeffffd2d4adedee
  | 4, 10 => 0xffffffd6efffeeffffffd6eeb6e4fffffffffffffffffffeffbffdfffffffafdbfedfffffffafdbea4f5fffffad4afedeeffffffffffffff
  | 4, 11 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffbefdfffffffffeb6f5fffffffffffffffffffff7effffeffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 56 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 56 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 608 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_600 : ∀ i, 600 ≤ i → i < 608 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 8 600 = true)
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
private theorem wjoin_576_608 : ∀ i, 576 ≤ i → i < 608 → wireDOK i = true := range_split wcheck_576 wcheck_600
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
private theorem wjoin_384_608 : ∀ i, 384 ≤ i → i < 608 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_608
private theorem wjoin_0_608 : ∀ i, 0 ≤ i → i < 608 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_608
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 608 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_608 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 608 then wireAt i else 0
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
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c0 : span (Z 4) 4 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok z4_c0
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := z4_b0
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
private theorem z5_c3 : span (Z 5) 23 96 = true := by decide +kernel
private theorem z5_b3 : ∀ i, 96 ≤ i → i < 119 → Z 5 i = true := span_ok z5_c3
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 119 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 119 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5 : ∀ i, 0 ≤ i → i < 119 → Z 5 i = true := z5_m1_0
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
private theorem z6_c36 : span (Z 6) 26 1152 = true := by decide +kernel
private theorem z6_b36 : ∀ i, 1152 ≤ i → i < 1178 → Z 6 i = true := span_ok z6_c36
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
private theorem z6_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 6 i = true := range_split z6_m0_0 z6_m0_1
private theorem z6_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 6 i = true := range_split z6_m0_2 z6_m0_3
private theorem z6_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 6 i = true := range_split z6_m0_4 z6_m0_5
private theorem z6_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 6 i = true := range_split z6_m0_6 z6_m0_7
private theorem z6_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 6 i = true := range_split z6_m0_8 z6_m0_9
private theorem z6_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 6 i = true := range_split z6_m0_10 z6_m0_11
private theorem z6_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 6 i = true := range_split z6_m0_12 z6_m0_13
private theorem z6_m1_7 : ∀ i, 896 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m0_14 z6_m0_15
private theorem z6_m1_8 : ∀ i, 1024 ≤ i → i < 1152 → Z 6 i = true := range_split z6_m0_16 z6_m0_17
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m2_4 : ∀ i, 1024 ≤ i → i < 1178 → Z 6 i = true := range_split z6_m1_8 z6_b36
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 1178 → Z 6 i = true := range_split z6_m4_0 z6_m2_4
private theorem z6 : ∀ i, 0 ≤ i → i < 1178 → Z 6 i = true := z6_m5_0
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
private theorem z7_c28 : span (Z 7) 10 896 = true := by decide +kernel
private theorem z7_b28 : ∀ i, 896 ≤ i → i < 906 → Z 7 i = true := span_ok z7_c28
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
private theorem z7_m2_3 : ∀ i, 768 ≤ i → i < 906 → Z 7 i = true := range_split z7_m1_6 z7_b28
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 906 → Z 7 i = true := range_split z7_m2_2 z7_m2_3
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 906 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7 : ∀ i, 0 ≤ i → i < 906 → Z 7 i = true := z7_m4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c0 : span (Z 8) 32 0 = true := by decide +kernel
private theorem z8_b0 : ∀ i, 0 ≤ i → i < 32 → Z 8 i = true := span_ok z8_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c1 : span (Z 8) 14 32 = true := by decide +kernel
private theorem z8_b1 : ∀ i, 32 ≤ i → i < 46 → Z 8 i = true := span_ok z8_c1
private theorem z8_m0_0 : ∀ i, 0 ≤ i → i < 46 → Z 8 i = true := range_split z8_b0 z8_b1
private theorem z8 : ∀ i, 0 ≤ i → i < 46 → Z 8 i = true := z8_m0_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446743802801602560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743802801602560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446743802801602560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [1, 9]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [5, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [10, 15]⟩, ⟨.and, [6, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282361923568859693797489303837736960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340282361923568859693797489303837736960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282361923568859693797489303837736960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282361923568859693797489303837736960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_110993__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340282361923568859693797489303837736960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (14 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y true) ≠ renamed (Fin.snoc y' true) :=
    ⟨fun i => (14 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_110993__k11.GateElim.gate_elim 6 renamed true u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18446743802801602560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18446743802801602560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_110993__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_110993__k11

theorem PEqualNP.Outside.V_meta_110993__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282361923568859693797489303837736960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282361923568859693797489303837736960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_110993__k11.Seven.upper, PEqualNP.Outside.V_meta_110993__k11.Seven.lower⟩
