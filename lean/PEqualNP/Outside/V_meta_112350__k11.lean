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

namespace PEqualNP.Outside.V_meta_112350__k11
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
def goal_63 : Nat := 0xffffeeeefff0e880ffffeeeefff0e880ffffeeeefff0e880ffffeeeefff0e880
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(1, 33), (2, 34), (3, 7), (3, 11), (3, 35), (4, 20), (5, 7), (5, 13), (5, 21), (5, 37), (6, 7), (6, 14), (6, 22), (6, 38), (8, 24), (9, 11), (9, 13), (9, 25), (9, 41), (10, 11), (10, 14), (10, 26), (10, 42), (12, 13), (12, 14), (12, 28), (16, 20), (16, 24), (16, 48), (17, 21), (17, 25), (17, 49), (18, 22), (18, 26), (18, 50), (19, 23), (19, 27), (19, 51), (32, 33), (32, 34), (32, 48), (36, 37), (36, 38), (36, 52), (40, 41), (40, 42), (40, 56), (44, 45), (44, 46), (44, 60)]
def r1sG : List Nat := [1, 2, 3, 3, 3, 4, 5, 5, 5, 5, 6, 6, 6, 6, 8, 9, 9, 9, 9, 10, 10, 10, 10, 12, 12, 12, 16, 16, 16, 17, 17, 17, 18, 18, 18, 19, 19, 19, 32, 32, 32, 36, 36, 36, 40, 40, 40, 44, 44, 44]
def r2sG : List Nat := [33, 34, 7, 11, 35, 20, 7, 13, 21, 37, 7, 14, 22, 38, 24, 11, 13, 25, 41, 11, 14, 26, 42, 13, 14, 28, 20, 24, 48, 21, 25, 49, 22, 26, 50, 23, 27, 51, 33, 34, 48, 37, 38, 52, 41, 42, 56, 45, 46, 60]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [48417334824461, 11184246563106, 5579314370580, 48400089351969, 11021205571342, 20933755343896, 21079785542704, 11034511412491, 11021205578254, 9917399831565, 48460267853844, 21079801471536, 5686705201697, 9939294691864, 6678844148487, 5524067459335, 48421547345698, 21079867990320, 9939294760971, 11034512335115, 6786134381582, 11034510101771, 6786132684834]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 11
  | 5 => 361
  | 6 => 1423
  | 7 => 918
  | 8 => 47
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf4ff4613ef23d6e4ea159515c12bf045b870a7157756d0ae3b4454fd36930d502d1f8a80147e171b0b2ccfd2
  | 5, 0 => 0x295e078a2868540b2864083527f19c1b27d74021267806a82590b22b257edb3a2572e60b23d37fed2353de6f22d30a882237a6dc2172b569210111c120bff1321fe052c81fcacef91fbb8dfc1f44884e1f36aec91f139f521e5510d31e44b70a1cfb19101cf79b591b7ce8701b1d1efc19e713b419c795251936d265185bdf5817e9598a174996ee173a9ac716cd1a831612728f155c86da1425fa5413993f361357a2b612ecf5b512e45e6012b6d5f2118c5d4b1002f7070ef666ae0e11d1530bce9ed50bc249370b8f509f0ac56ef807f04977077ffb8e06721d000524cb04040dc5420300865902664e290208b0e3015c69a400da57b70093692f005d0fb0
  | 5, 1 => 0x5791d49a564602d1563a558355fd3b7955f98f6555b88eda55ae2d555321afd952ddbb3c515079bc50c16c7350534e354fba2a0c4f29cdb14ebaa7d84d260d7b4c8a72b74c0a7d2549fd75d448f3a75e48ea7d82489d43b54828d31f4629f7ba455fb3194508035b44c50122435f4d59426237834251db9041fb627540e1b964402eebcc3f8443ea3f7dd1b93ee503113e400e993de6e3b93d9878993a76021b38ba38d038052d3d37cec5ec36e73f6a360db7c835d603ee35b3ead5356c98eb354d642234d7b49b33e9b4b033c2df943365aa76326c67d4324012c52ff0682a2e4964322cff558d2c8ec91d2b4df9d22b2d623c2ad994f129e2dae529a1b2ed
  | 5, 2 => 0x82a13cb78292c9a5823c736b81c9770880a28298804bf9877f3b31b67e7e67157d7ff7867cd79ffe7c53ff687bda0d087a33080579b6c66679418c4377d028f87756d0ae77231dba768fa8aa7659f05b76305c49760a266975a63760759099ad757002177565eff6751c34cc7281d4327105efd070a6bc15707853ae70101ca8700d18096ce43ff16bfa59f96b31e2db6a9ce47f6a96724e689b92dc6880fbd9685639f165b42e9e658ea2b064de84216466d1c5642fbcf36379724062531cc861ef5f47610fba5e610f78b060cdfa10608ab4bc5fd9e9c25e56b7345ddeba6d5d8508695a4832ac596204c7590937c35865190b5854712e5817f62257bccbeb
  | 5, 3 => 0xb0b85f35b0b68054af894e35af52e794af500badaf126b05ae725cceabc47fc4ab82ac39ab732be0ab6221a3ab3f1031ab1099eba905a175a84ab352a8215a48a7ed7bd2a7d8ed6da6ce0505a6a72dd5a660ec5ca5c3a3b1a52a9523a48ad287a41d5243a3dbf447a3d09d60a34232a3a088a2aca07e908ba07cf55e9fceaefc9f81c1ee9d5f73329bfd863898bd04da988263589822f12297aec9cc971365cc962217099609047894bd352692b94ea0923aec95914f40749113d53a90e57f3b8ff724b68fb65fc08de3a0ef8c34378e8ad778fc8ad68c4789f95f2e88d8f99887d90bee871ffc4186f37a5686a5dd6d869a8cae8560d34184ffa70a82c0b4be
  | 5, 4 => 0xe1528627e0f5bae2df1b67afddaefc40dd914d75db281f16daa5199ad9fde2b8d92843d6d8d85aa1d86165fed7996a11d7955783d769ce4bd74dad94d725962cd5902c28d51a18d7d3654274d2ff0a4dd2c9e12bd21538e2d1a68b31d1902d24d0da7f21cfa3731ccd629f71cd035499ccf7faeccc119302cc0c16e3c9a42390c8e4a5bcc7b73db4c7873042c57c224fc530f8abc50eb80fc4fc3b80c45106bcc3f828f4c35649d2c32799e2c3158424c278ee73c21e230ec1e66708c1e5f3d2c1131754c09528e6c03b6517bfaac3d9bec57972be72e73fbd3d5bb3bcebf885bb7c5740bad89b5fba1ee1c6b8fc4184b461e134b2f1ac83b22d99f9b20c1aeb
  | 5, 5 => 0xff41ee53fd905deffd2dd977fcbe428afb0acfbffa90fa10f98a2dc2f8468404f606f777f5de0b87f5a671b1f3d9fafbf3d8d1aef2f2f485f2f2dc26f2cfde49f24f683df2301badf1377f62f0a3249cef5ad7f9eed72b0dee5ff21eedfd627fed433ec3ece17079ecaf5cf0ec67f67cec2bb7e9eb9a2cbbeaed3aeaea6fab38e9cf8e89e9c461c9e8ef20b0e7f6a093e7cbbdcbe727e803e4444115e2d72f06e2b9a986
  | 6, 0 => 0xa857b820a72acfc099efa93095cae8a094735c209447f5109308a8508d010fd08c24c0a0892d6c10885999c087600ac0864c5f20846951a07ad4529070c8bda06fc084b06ac1f160659897306598729062de73b060fc5cf05fc1f8e05d7837405d132ca05726cc9052908da04e74cd204c24e3a04b39543045dd3cc045a31c5041fddb2041ed5b40413870c03c9396e03baf0aa03b9e4ca03a46c02038203d603521989032c26c102e750dd029909dc028e06ff0276de4e025e508402235e5601f6967501d1a7a201cfc985015e878b01339fc101050fb400f342c900da659300d3b8d000d2cec2009da5a00083fc0b0081e951006e7ed50044de7a003333de
  | 6, 1 => 0x173a9ac7172c9edc16c82cb916b44192169a44a516142662160dc9d815edf08215e5469f15dc8f5515ca650815c7d8c515a70e4f158a01791589fe21156585c314b67c2e147ca2171478c2a51456a98c1452c279144353ac139bfebd133c75d6128d22c3128c736712529928124660d81182121311647fb011352c3f10e9b9e910b44504109504cc108d6dfb107ccc2b1065cf8310583fa8103642c10ff7d9990fc7d50a0f3e842d0f25e6780f1d4f220edc82a20ec97f570e7a64700e62efad0e38b01a0dd920b80d9dc8b90d8980780d5989820d3b0df90d024bcf0ce0e7820cc80a0a0cb26ec30c41fd140c2638f20bed97cd0bde24120b3908650b15acf4
  | 6, 2 => 0x227d76022260cf322251ff68224712a02226ea7e221d328f2206f83721f09a2a21d9f9f721ad4121213cb14c20ee334f209e212c2087576820864cb12042299720232cb22012dee12003e0222001fb171fee675a1f92d0461f84781b1f10eff11f01a0ae1eac8e6b1e85cffa1e5510d31e2da6641dec99e31d63c19f1d5b138f1d5867f21d285a801d25ea6d1d2094811cf79b591c7200081c6c83e91c616cc91c37c9811c378d041c1b380d1b7ce8701ad222e91a7543dd1a41d5db1a3bbaf11a0490961980755219801457197777e018f7901a18c8c42018a57000184038d517e9598a17bf4d4c17b577ad17b3f31117a4fc3a178dd1661787914617871e10
  | 6, 3 => 0x2f3f17542f085c782ec96e142e672da42e5ce8c32e30d4252e1e3c662df5eb342da6a7942d80fbe62d7c113b2d3681c12d1d49992d15b2c82c6fcbe02c1706cb2bc607db2ba593ef2b2d316e2b0586a02ae09e972abb43152a5e4fbe2a14711329faa0ef29e98c4a29a1b2ed2988b0dc293ab3902938c7a728de943428bcc3b128b2c6c82875243727c40d3b27966615276a4e4d2747b56f273d8d5f2718399426fbb9d42689a786264d853d263971db262c23dc25826ef3257ca73a25691d8d25449d5a24e37123247d35e9243361de242390d3241f31c0241148c5239a67e323844d182366896d235f7753233463e3232a4e3122e0a3b922d30a8822a8c3ab
  | 6, 4 => 0x3cc863823c9b23ae3c998df33c8c24ef3b5d6a603b4da7f03ae911df3ae7d0a73ad0183e3a590e3d3a3ec4f93a3e870d39e6f77e39e56b533963151438b6694e38a0cef33899336d3882791f38570d993842c449381b167137866f11377047753751054e37334e0e372947ae370d76eb36c3ffbe36a75b3735c9ccf035bd60913553c003353ea5f834c87da234477e94343038db33b140363334e2be333277b333292e07331d4d4f331a168c32b9a8cf329c6b2f326710843214d910321213ce31fe0d0531f93b9e31edca9031e189b731d40cca315627e83144511730f79f5330cf848730cbe07c3093d183306914e63058c0652fe1f9f12fdaeecf2fc79ae9
  | 6, 5 => 0x4871088748554a58484bc56347e41fba47d145eb4768e364476695b3472f1f1d46c276fb469df156466710ac45e570f145846c29457286134566d901455665ca454a8f0c451d312b45178d90450e5f3c44fc023744d3bb314478554b4462cc2044011c5c43d8a73743ce69ec439e8cbd431ad28742f869cc42f8305b42decf6042afd54342a671fb429088b34251db904250872e4243662041cce22741a53ef74199c4db4158260c411f391140e243d540bba6ab409a3cfc40998d923f8552203f6dc2573f658c073f4d2ac13ecf576d3e5889e93e2197f13e1787fc3dd6bb7c3d5f016d3d433d4b3d36f8e03d192f863d0964093d07449d3ce31c9c3cd2fbdf
  | 6, 6 => 0x539b2a715346aa805331882d530e651e52f0d9d752e5fe1d52d83cd952c6bb2f52c2bfe95295d8ff5290449e5280ec5e527a70b851fe055951e7ed3f51dc04d051d9883e51c8501851aedb3350f3d63550f19bae50d2440450bd7cb6509ce30e509c294e4fba2a0c4fa8ae874fa780704fa25b594f845e224f6cd6a04f6ba8b54f4d4ca74ef6351e4eebbbf74e7817e84e42eec64e11a42f4de7ae424d8f04614d8e467d4d6d785c4d6cac304d572fd84d5425494d4ed8184d093abf4ce105324cc1e3d64bc75c214b86fea84b6b3cc54b6a24814aef72714ae52d904a9d18b04a3793cc4a2e116649d4a192497b2539497971f7490a157348dc2ce348d7016f
  | 6, 7 => 0x5f61dfa05f3efd5b5e9562545e32b7215e1deb845dc0b3195da95a355d8b21915d2125cc5d06d9565c6ec87d5c22b63d5be77e025b8cab0a5b6021595b419de15b25dbfe5b0f21b05b0b15e75abdb0d15a9fccc95a7fbe6f5a6a24635a57b7e95a4832ac59ddaddf59c8b497598f40cb5979cd845948ee2a592bda1e591381dd590c5218581235c857e06894579e8b145782090f57701574575fb4d956e1c07356d28a0656bf066156b8adc2569dbf215672e7af55f98f6555d024dc55b48776557ba2615521783a551d74d4550abdec54d31b0054c1ab9c54a151715485cacc546e32485451683c5448f617543736905415a57f53da739953d9e84553d94a1b
  | 6, 8 => 0x68bc4c5e684f997568169b106814245667e171ee67e10417679b07cd6786be7d673a73c0672d878966f5f474668ea019667a2cdf662d86e865e581fb65d63a9a65c3b99765b42e9e65a6801c6581a1616564cbee65489c2465342028652973c36518378f6514c2c464e0059964cf1649649790ec648dba396486675a646c6487646784596466d1c5643b9bd86403955063a95cdc63a265c1636fae2e6354f8426344cb6662de265e62d7517862ab791062787cae6269df1162697a54625cb88c621bec0c6216db626201ed2761ca31216196a409616fc913615ffae861313ef86063640d5ff46bb55fce5da45fc9a70c5fbd69ea5fb4ab965f83559f5f634dc0
  | 6, 9 => 0x76305c4976178598760d33a87573f64175633516750a9f4875033b5d749da26373f63b11737be1037362fa85735d04fa734368da729c434e7298c597729813e2722597be7207a96e7206a3bd71d8cc6171d8ab0471b691eb71acee28718a554a7173f73d715b5fcd71571922714a734f70be493a7094df4c705b80cb701b844b6ffa38ea6fc9baf06f8047b06ef6271c6eb8a8d26ea524106e9bb4586e75901b6e6c5dd66e67fb316e3fd4996defeb646dc875d86db828076da929486d622dac6c6352d66c5fd26a6bdd55766bda00cd6b8e682c6afdb1186aed17256a937e0a69e439ed699eb8cf692d3cc668f336c768ee094768e433f768d60ea468c86fd5
  | 6, 10 => 0x7f86d2dd7f8405237f33bddd7eff31c87ec0d3d37e8958137e7129a27e5c28fa7e42c1317e26fd0f7e14bd517dfe098b7de4a6ad7dce46727d92c6597d57f2b07d36d36a7d2293997cf6ccf47cef36237ce4607a7c696c817c1be95c7c12dce87c0c76ca7c0231e97bf70c3d7beb928d7bbb6f457bb4f0b37ba42f887b65cfdf7ae098ff7abafbee7a9cfeb77a2ddffc7a0d9b967a0a3ac479fd4a7279dc086c79c8215079baccb27995a453791436eb78eaae9c78c8c11178a8a880788e6d497875334a7848c61c77d8d11a77d13a4977c9e2ae7785fd287779219c775fc3917745fe3d773177ad7730f7cf7713dfa776dffcb6769216397683dd5a76611b70
  | 6, 11 => 0x88659a438847cad287be881287b7621e87b2772887a82b518799548b87613c02875c9fc48759805b8756ab2f87516d7e8747ac7087409c61871a62ca87085e3a86ee53f2863e7c9385f987dc85d58be585add12885a6dfa285a0a7a9859c4fc985972e5d8587a68e8560d341853821a185266f5f851dd44f84f622e584bd147584a4658f84941dc18474fd3c8473b7e48427d92284234c9a84134c9c83e6059783cd53da833ea17782f9092982e5648582baf91f82b5cbb582b1dc9882a07fcb823c736b81f8d22381e036f781831c85817f873f8115ff0681029ce380bf5fb2808bda1d8082700e807e0af68050d530802683fb7feb22e87fd69ac67fc909d5
  | 6, 12 => 0x945f04c8945ed843944c28d9938889679387f313936636a19339a2d792e3794a92cfdff092c2a48992b3a862923b4d4391f0d73d91d02bb99193c3f3918b802a9187ca979171fda3913376dd90f4a3c290dff35d90571a8c9022608290057e1c8fec72038fe549c78f5b1dec8f4a881d8f3ea2128f2031308f1b5b5b8f124cd18ef934e88ef4e0b88eee96fb8ebfe1518e03bf888db529bc8d9a7fb48d827fa68d6ff02a8ce0feb48cc53a928c9327098c8869a88c22ca0a8bcca44d8bbcd1228b7c04a28b772e2c8b5515138b1eb0628b0dc3298af03ffe8a90f3578a579df08a3578b789e2b31789e039c289b7e9ab898adeee88d2eac988a54dd5888d19cd
  | 6, 13 => 0x9f5d440c9f550afc9f4c8d889f15bd259eccec0a9eaceaa39e94d19c9e7a808a9e687bc49e1faa109d7d37fe9d7428089d704a089d6fc8f59d5ddd8e9d204a039d0188169ccb56669c978c519c3e1d799b718e509b6083609b5960639b47ae3f9b349b979b0878569af2fc579aafbc649a74c4299a5de2da9a494d309a11fa26996f2f4d995ce73b9941429c993d5a91992e5bd298594b849838bfd6982a4e1d980facca97eb23e5979c8cb3978fe3ee974135d9973574c89728d2d096f87c99969ade589682e3a2967d50c89629fe669628989995eac19095e9ad8b95aaf9f295a0b5119569885d956870619545b3bd9526b55495256e2894e29013949861fc
  | 6, 14 => 0xab31f666ab2d3a89ab0c0567aabbbd70aa9e0b5faa5c37d4aa4d5ccaa9f65c2ca9f38682a9c271cda9a1f8a8a8860ce2a863a2a5a84515efa812846aa7a02311a791a954a7876473a76dfdbda7402b2ea73a148fa719dc19a71550b8a70facd2a6f02346a6d91a4fa6ce0505a6c7076da6a9c46ca6a66fd7a68794fea66c5af9a659fc6ba6402e78a60e9a5ba5f4f3baa5a348c3a55b544aa52d92a2a52a9523a4d755d0a49d2f4ca48ad287a46cdf88a46b03f0a40b7e37a3d3b762a3a2a797a38efe62a34c049aa31ed355a24a1842a22b9cf5a2090fe4a14033bda138dcc6a116c3ada109bfc6a0ebf3a6a0c0e1c5a05598a79fdcffbb9fc6456d9f90bdbe
  | 6, 15 => 0xb74203acb701372cb638163ab626798fb6149ba4b6043ba0b5a3c1b2b587f407b5610122b54050f3b4f3c0b6b4a5707ab4568036b4124c57b3d2d00eb38e569bb33b6ccfb2e55436b2d771ebb256e4e9b2295eb9b1c3af1db1acf4cfb18b9d34b184f7d2b1702764b13bb3ffb1072594b0ea5dc2b0b3f24bb0957fe3b07b80feb075012cb0651da6b050c236b04949e8b043c4f8b01037e0b00776ebafe6c120af8d2de0af894e35af3bed2faef5f4e9aee7049faeaa6201ae7e3bb3ae208999ae064349ade5756fadd15b64adb92060ad5e3b4dad0ef62bad0896e6acf202e9acaad9c6ac5b59deac522b8aac44923cac3dd80eabb268eeaba6a522ab6263ab
  | 6, 16 => 0xc452d2e9c444b9b7c3dcc8edc396b020c31a1bf7c2e24138c290f99bc2856a2fc267f43ec21b70f5c19b8437c183ea12c1212a29c107291bc1024e20c0d30d19c0bf7f6dc0a3bb4bc075be13c059f9f1c03e0ebdc009e08fc003e921bffae932bfd040cabf61896dbf17dff2bec5d55dbeb38c78be934fb4be4b8b82be4b7f02be38daecbd9f050dbd747010bd15482fbcbad3a3bc5ac6ffbc16e74ebc0d4457bc094b10bb9e01f2bb7f30e1bb3aff1fbb2499b5bb1d02e4baf6df54bae1668cbadc3664bacc37daba5e10acba07fc03b9f80dc2b9e5d7d3b9829e9cb91a9c7eb8d98466b8b6a6f7b8749894b80183a2b7ed4b8fb7eb4abdb7d870d8b7cd23a3
  | 6, 17 => 0xcf4c7383cf257720ceded41bceca8acbceb1a386cea0ddaece9abd74ce7d85b8ce2d2e4bcdfd96b0cdbf8c0bcd715336cd380d04cd03c5cbccf7faecccd6a789cccb968fcc77ec76cc5fb16fcc3a7a0ecbd6fda2cbd18687cbc2271acb6d6a53cb521ba7cb47619ecb31c3ebcb112c55cabd5f0aca93750bca6ad76fca4b97b1c9ef455ec9ed3531c9dda500c9d7e03fc9c6a4fec9b8260ec99bd175c9973af8c90bced1c8f46d55c8d6c0e0c8ce6585c861adecc857506ec7f0881dc7b73db4c7a76919c79fc339c7838ac0c750d131c71c2625c709aed7c6a71a0ec65dbe9ec606effbc5f2b573c5d92ea2c5cbebe2c5938cacc576836fc53a2607c4cb4fda
  | 6, 18 => 0xd8af0c8ed8997d34d88dc970d84718c9d833f3e3d801cf71d7ecf578d7b29005d7b1e63cd7a547b1d7806947d775e161d75d32d1d6e9fd1fd6e942bbd6cb0983d694bbb3d66ee31ed62dfe99d61aff2cd5c70b38d5c14047d5b9ce07d5abc77fd597b4eed5620d4dd482891bd46c1991d4556870d3cd7ec9d3ca4879d3988779d3976826d36e291dd32121c4d308298fd301a9bdd2ed4bbbd2b9bc7bd2a19f05d29ce071d28779c3d27b0670d2534c70d229e40ed1d895e8d1a36cc6d17c0583d1729d00d1348cf6d123383dd0fec72ed0ef8261d069b8bfd046bf35d0169b68cfeff665cfd43243cfb5886bcfa3731ccf9b9ebccf85801dcf729d9ccf57f0a4
  | 6, 19 => 0xe59f5a16e598f35be58a4e1ae56b5a3fe546899ce507d126e4c5bc9de38ef6b1e367f5e0e34adae3e33301d0e328c856e3120e08e2b9a986e2aad864e29091b2e27afa40e25fbd7fe2524ca5e235a5a9e21c3aa4e2044deee1f565bfe1e09a37e1df2c8ee1933521e12d3c39e1091038e0d059afe0c5837de077b685e0015e6edfe354ecdfb2d70adf580298df28d2e2df0a453fddee4a8cddb835e9dd7a362cdd2e1100dcde9eaedc94a494dc8c2deedc711ea0dc68c8a8dc4707abdc404a56dc331ca6dbd5f4c0db0cbae0dafe01e9dacb6f56dac11fb9daa0d148da84dd0dda59cc34da45ffc3d9984439d957c808d95670aed9392a2ed8f6c28dd8d34dc0
  | 6, 20 => 0xf16f0b5cf123be55f118a607f109a748f0fbb5f9f0e90fb2f0e30667f0defd91f0c74a18f07894a5f0627fe2f037184ef02f1c02efeea7d8efeca372efe91a23efcc3f19efbc91e9efb9b847ef9e407fef9df425ef924ed6ee9e71f1ee5e2f18ee2db70dee086729edfae1cdece57c22ecbb064becb21760ec993de7ec6e3cd0ec1fc9b0ebedbbdfebc34147eb6d7619eb44d4bdeb418217eb2e5504eb15121beb112028eaead4afea715d8cea08e548e9eff5dce945fffbe9240345e8ee5800e8e2d05ee8d77177e8ac5fd4e8665065e8643945e7dc16d3e6dc491ce6d02c2ee6a3e1f4e689cb6ce669717ee65b3ebbe642d8d4e632b7aee613638ae5c296c6
  | 6, 21 => 0xfd47ac96fd12f81efcf7cf8afce9afccfccb5bb4fc24eccafc194883fbe3193ffb7326b3fb3bb51ffb0411dcfaff73f6fae2a7b8facbbf61fab43f51fab00132fa9b003afa407ab6fa2bfcc5f9f774b0f9e45b5af98a2dc2f97d1e85f971c79ef945d08bf945cee0f8e35ce1f8ce71c0f84de8d8f848e324f7e8d76ff794ffadf786a4aaf777e805f7759eb3f761b142f719df12f6f17fddf6d32e34f6561caff629cceaf62410b7f61e1f9cf5deb57bf582fd0ff55a79e4f542b245f5392904f5170febf50128d5f4d767a7f4ba99def48d1ed8f3ff4591f38dfe05f38566fef32330cff3009d70f2f0a9fff2ef1263f2ecd598f2cfde49f208b645f1ff462d
  | 6, 22 => 0xffef6679ffe9bb3bffbed04cff6cf4caff63f199ff62afe9fee8feb7febdea76fe3526a8fe29f2fdfe1b79eefdc28486fdb58106fd996371fd5c955a
  | 7, 0 => 0x109504cc108d6dfb107e9cd9107d60a21073d4a3106456270f1d4f220f13f97e0ee46b7e0eaedc2b0e9c72eb0e7f7e710e6bec110e239eb20df434990cfc97570cb26ec30c6db15d0c5108db0c1f0e000bbdcae60b8506bb0b657f9e0ac395b80ab417a50a4423ee0a376628092efea2090f95ba089f33cb086460ee084bb7c307fa652907ca88f7072cc772071e3dd906fc084b06edc88306ac1f16068b880006726a3205fd5b9805c16e280580a2f704d5ab2904b5c5ac04971f27048961b6041f65f1040f9ee503ce0a4503b9e4ca027df79d024753ff01ffb62501fc841c0143c50100fce9f100d2cec200bf5a2e00a9b6ee009da5a000472e2600276699
  | 7, 1 => 0x2284770822641004224712a021bd913e216e0155216351582151742e20c46e742061d50f2050636b20426ff6203d2ca4203c839220349f492012dee12003e0221fe5ed231fd30aa21face0891e268b4a1dc4750a1d96888e1d5867f21d2c03951c4d369a1babc2941b75ba961abf489a1ab8ea191a8c5d501a3bbaf118fbccf418723762184038d516be2ba416a993be1660a9ab1614266215ca65081502b3ab14d5f4d614ba503714b33fef148099ea145da40e13b45aae137a88fd1318f67213159a4e12c86144127bddfb12718a3412518a1a11fbf13d11f189ee11cf33d111bc967a1162bb26112e3d68110e5d161109cf3b10ba07d310a735d61095f667
  | 7, 2 => 0x31d4a15631b123d5317830773155c7bc30da0ebd30cbe07c30ad98653058c065302f7f7030062a9b2ff722cb2f7ab1342f3f17542e7477fe2e672da42e5ce8c32da2f9af2d15b2c82cec9af42c7a8afd2c100d5c2b832bec2b60b1d12b5fcebb2b5a38e42b3059cf2b2bdc5c2addca162ada44522ac462452aac4f872a9081922a7002102a0b016e29a703d029999734293ab39028f9ea3a28de943428d748e828b66c2d28a752cd2844556e27f476ae27bd9fd72783a867272b768926e9630d269d98d625f1c52f25449d5a2527789824fc49b024de8959246bb5092458c7552452cdc4243361de2427675d241d4e53241544ca241148c5233e2fb222e70b58
  | 7, 3 => 0x437ad2c4435117054318d0d442d74538425fb333423d6f4541d1bbf6416bc30e40cf7f4240cad1fc405b27603fcbe0843faa0f863f904bf93f594dd23f3fdaf63f08f0b43e3740d13e325e973e1787fc3e0563833df6bcbe3dd6bb7c3d96b8da3d4cb3413ce5522f3c87552c3c7b566a3be403123bca0a203bb48dc83b4b41b53b2b78583b0c847d3ae7d0a73aca590b3a90ed8d3a2c9a1338ed93633899336d3882791f3800e7bd37f376e33751054e3728610b3726a6e3369da75035ee7aef35a0434c35847f2a3553c0033542839334ee3c5033cfe40333c0338b33ab47e9337bd49d33645858331a168c32f0feb8328c7aad3237c45431fb38f831e189b7
  | 7, 4 => 0x54ebfe0954d31b005404d90853d9c15753cb1d3b53c9293d52d4c1bf5283cb5c51f3fa1b51940cc75153fc53513ad29950ce331750ce27db50c8629350b4682e507949fc505828d05040efe9503c2a785004196a4fed32064eaf84f14e81372a4e0075444dbd02604d02db804cf333df4ce293504c7f67984c2c42b44c06b8254b4314be4a7891e54a3abaf449f6935349f314bd49d7509b49a63be64926913c490ff18948f330194871088748509f2348476cbe4844a42a47cd49bb47b89e9c4783ed2a4769b00846e268c946aad186468a39f04650251245dd3277455ae285453eb0fa45315ed0453133a9450e5f3c44fe51e3443626984421c37643839dd5
  | 7, 5 => 0x6424cfef6403955063f86b9f63e804d862ec02f962c48a1a62ab79106222d9da61e3275261ae99546196a40961959945613ba4616104fc9760f571d2608d6d446059882c6058469f603a407f6013d73a600317915fa7d13f5f634dc05f4553865ee98ae25ea5d7675e32b7215e23e5ff5e099f4d5df407db5d583a295d1606c25cf912485c9d32895c64ad2c5c5f41475c5e339a5c49674a5c3e91185bfab1675b419de15acdc93c5ac0007d5aa1e07d5a9fccc95a57b7e95a2630c3598f40cb596a63ac595c1ae858f343c758c48c98584e7c465795b1c456e5014556b6aa0b56a42bcf566162e9565c8c9456447cf15637f07a55e5e1475597d1b05547b9d8
  | 7, 6 => 0x78e5caf778d5a2f578b717d978247a4177d13a4977c869c377a8227577a4d5ec7778a69a7733446677161f9976cdc738765bb5537652ad3775a50a60758f9198753e177d75033b5d73f63b1173c9d6b4735d04fa734110bf7333f1ae7298c5977220167d720dae277202970771c04099717442d67147ddb070d38ba1709395f4704d82d86fe300196f5bd5f76f2c12466f1dcb1d6e69b79a6e67fb316d2c97716c72d7106c1b06786bdd55766bd916aa6b528ff76b51130e6a7a24be6a108697698ccbd569312ed567e78b16679b07cd672bcafc6645b3a5662d86e866077b5565fdd91265ea6b2765cf800f65b42e9e65b1cc9d65440bea64de2bae648dba39
  | 7, 7 => 0x8b5e8acf8af4ea4189b7e9ab899b077d898ed1d7896d46be88a54dd58865dea0884a1a7e88083ac287d0b47b871cce66871a62ca868fea9e8654e00085a4aeb38583242f856bdd25854f24588533794e851cbea0850f19b084b43a9184a986b684941f5883cd53da83b40fc9831d3b79831a15d582859975823479d081e036f781c9af7b81752d298115ff06804e352d800c08e37f29db1a7f1d799d7ed86a567ec4ae837e584d187e0276857df19bd27d9c6bf17d7db69f7d483bb77ce1ccf97cd795267c70acdb7c4e6ee57c30160c7c12c6ab7bbdec157ba446cd7b3afd9f7b301d977ae1cc027a3f5b7a7a3e34e079a3ccf5793b92217925775678ed8fab
  | 7, 8 => 0x9f47bbb29f15bd259e7a808a9e0dbd169e0905099e0448249dcdfd5f9dc9e95c9d6fc8f59cd679fa9cc9eb919cb62c479c172ec79b13b0519afd85b69ab8b7ce9a7eca5399eeea2499cf20bc99a208f7997ef51b9949cbf999330d2b98c0fff498bbfcc5983672d69831b2f1978f8c2397457b5b973aef199716e5d696d76d9f96a2744c95fd810195267c5e94f982ed94f7acee94f0857b94c9b8e994bb31c0945f04c893d864889387f3139306df0193002bab92b3a8629274261d922d4f2d9224dfdb91201bea904ea41b900c538b8ffa387b8f8d1c798f8821bc8dc45a808d93f9448d69d10f8ca504ad8c2ce74c8c2983ba8bbdd7668bbcd1228b5ee606
  | 7, 9 => 0xb151fdb6b0d55eebb07b80feb01eb719b01037e0afa94676aec04cbbae9f33ceae9abaf8ae7dab5fadeb8e97adbee75dad8192d2ad78ba00ad4d1a65ad0ef62bacfc9db3acfa5fb3ac522b8aac25c72dabd1ce00abadfb45aaca9169aabe9f12aab824efaaa2ac27aa427bafa9578f43a94dc2fda9399454a9219e7ba8af8f5ca835d4b7a7e72ad3a77d2f0ea659fc6ba611b154a5bbe715a55b544aa547fd17a52eefeda52a9523a50cd2f3a4ce7f55a49b422ba45ad57fa3ad0387a39ebac3a33d1ad6a33b3f73a30dd66ea2f85a16a2daddbea2c412e4a291472fa264a4c8a2421a9da228bd1ea1e0e7dda1537116a13c7f5ea05598a79fa82ea49f58456f
  | 7, 10 => 0xc40e18f6c3f5a761c3e0fed7c3dcc8edc3c4d2fec34a5386c32c5e84c3210f03c2605d6dc216fef1c200fca8c1eac250c1d46443c18aba8dc11f18b5c0913df2c0804dacc003e921bf569422bf1e0518be855e35be713df6be38daecbdc03678bdb3e450bd8d1813bd27e8bbbd1e4c92bcdb9dfebca54e74bc434c84bc2fca57bc2d8309bc1b571dbbd0007fbb8024b6bb1d02e4baf3eb10ba963ebeba259ff4ba07fc03b9fe2550b9cdc7a0b9586fefb8bf053ab8b91c13b8b0067bb7f033fdb7cd23a3b7760c77b756617ab74b3e38b74203acb6d677fbb6c4d658b645ef01b6149ba4b511a1d5b4f3c0b6b43a8cbdb4368c92b38e569bb34a8473b32ec8b4
  | 7, 11 => 0xd62ae13dd6046ff9d5ca0780d5c7ae39d5c14047d5bfeeb8d541c232d5067746d4a036c4d443aeabd3c8b82fd3976826d37a265ed3460116d2d8c274d2cbfd42d29d4c98d29ce071d24ada9dd1fce127d1f178f1d1729d00d14559c6d04b8feecfcea77fcfab6502cf14380ccec24d60ce5e7691ce1679b9cdffe65ccdf37e53cd974070cd5739facd44cd80cc576b08cbd18687cbc63ce5cba5222acb54035dcb045f54cafd6bbdcaf3b50fcaae8294ca472c2aca3c7572c927175ac9202378c85a12cdc8393e20c8261d77c74e1866c74069bcc730abb0c71353fdc6eb9d8dc5f2b573c5dfd410c5c1d921c54ce7a6c54bd80dc5475b0fc4cc410ec4421c25
  | 7, 12 => 0xe6cbbc2ce6a3e1f4e64adac5e5e68811e5c8a6d5e5bf0f32e556502ce4bbaa12e4716d0fe3b8f07de334c597e2fe9ca0e2dc33e5e27d7739e26f020fe26bf825e235a5a9e1933521e17d8ef4e16a1d4de15485dbe1470e65e12d3c39e1077c27e0015e6edeee27ecde5f78ecde00f521ddfaecbadde2ecacddba8595ddb835e9dd53a166dce8d6aedcccb1b4dcc7593ddcb6c5f8dcad4c27dcaa4c93dc657821dc2d1153dc07c560dbacb6aadbab524fdb44c7a0db399693db0cbae0dab80af6da86b7b4da3cd856da1fed82d9a4faf1d9a2ad71d9984439d95670aed93dbef1d9042f2cd8e0665fd8d80e0bd8d24cefd8b486f5d8af0c8ed89a3367d70322be
  | 7, 13 => 0xf91bc0fbf8f01c31f8e49492f8d00aecf85d6e15f7d55f41f78bea83f76d0a1af6e14eaef6dedd7af6a2d07af672b767f65560c0f62e76c6f5013eedf50128d5f48b452bf2f22f37f2efe03bf2bf0bd8f2b3260af2aa8548f2a2b254f238b68ff226975ef2184e9af1ca359af101ad9ef0e60ae7f0cdc61bf050fcfcf03126f1f002dfd9efea776eefe7f471efb9b847efa6e514ef9df425ef860791ef0811efeecf8610ee4d150fee2bd2d8ee0a67adedf56e48ed80b709ed66da21eced04d8ec993de7ec8750edebfb57f7ebedbbdfeb734685eb112028eae4bbcbeaddbe6fe9bd5441e909a3aee8f85e2ae8e3d4aae8b9b88ae8937318e792017be758e99f
  | 7, 14 => 0xffe9bb3bffbd0a64ff7b92f2ff63f199fdb58106fd53b015fcf7cf8afc3620f5fc0d8537fbdf5e92fbb216adfb75c936fb643083fb579f69facbbf61fa9f5b04fa42ca62fa2bfcc5fa0265aef9bc3353f978b0ddf9771726
  | 8, 0 => 0xfacbbf61fa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597e12d3c39ddba8595d3c8b82fc730abb0c4cc410eb6149ba4b01037e0adbee75dabd1ce00aab824efa93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804e352d75a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285450e5f3c437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x555555550000000033333333000000000fff0fff000000000f0fffff000000000f0f0f0f0000000000ffffff0000000000ff00ff000000000000ffff
  | 0, 1 => 0xff00ff00ff000000ff000000ff00000000ffffffff00000000ffff000000000000ff00ff0000000000f0f0f0f000000000cccccccc00000000aaaaaaaa
  | 0, 2 => 0x555555555555000055550000ffff00005555000055550000333333333333000033330000ffff000033330000333300000f0f0f0f0f0f00000f0f00000f0f
  | 0, 3 => 0xff000000ff000000f0f0f0f0f0f00000f0f00000f0f00000cccccccccccc0000cccc0000cccc0000aaaaaaaaaaaa0000aaaa0000aaaa0000777700007777
  | 0, 4 => 0xf000f0f0f0f0f000f000f00ff00ff000f000f000f000f0000ffffffffffff0000ffffffff00000000ffff0000ffff0000ffff000000000000ff00ff00ff00
  | 0, 5 => 0x555555005555550055005500ff00ff005500550055005500333333003333330033003300ff00ff0033003300330033000f0f0f000f0f0f000f00ff000f00ff
  | 0, 6 => 0xff000000ff000000f0f0f000f0f0f000f000f0f0f0f0f000f000f000f000f000cccccc00cccccc00cc00cc00cc00cc00aaaaaa00aaaaaa00aa00aa00aa00aa
  | 0, 7 => 0x30303030303030300ffffff00ffffff00ffffff0000000000ffff0000ffff0000ff00ffffffffff00ff00ffff00ff0000ff00ff00ff00ff00ff00ff00000000
  | 0, 8 => 0xc0c0c0c0c0c0c0c0a0aaaaa0a0aaaaa0a0a0a0a0a0a0a0a0505555505055555050505050f0f0f0f05050505050505050303333303033333030303030f0f0f0f
  | 0, 9 => 0xf0f0f0ff0f0f0f00f0f0f0f0f0f0f0f0f0f0f0f000000000f0f00000f0f00000f00ff000f00ff000f000f00ff00ff000f000f000f000f000c0ccccc0c0ccccc
  | 0, 10 => 0x11111111111111110fff0fff0fff0fff0fff0fff000000000ff00ff00ff00ff00f0fffff0f0fffff0f0fffff000000000f0ff0f00f0ff0f00f0f0f0fffffffff
  | 0, 11 => 0x30303030303030302222aaaa2222aaaa22222222aaaaaaaa22222222222222221111555511115555111133331111333311111111555555551111111133333333
  | 0, 12 => 0x33333333cccccccc3333333333333333333333330000000033330000ffff0000333300003333000033003300ff00ff00330033003300330030303030f0f0f0f0
  | 0, 13 => 0x44444444444444443f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c33ff33ff33ff33ff33cc33cc33cc33cc3333ffff3333ffff3333cccc3333cccc33333333ffffffff
  | 0, 14 => 0x55550000ffff0000555500005555000055005500ff00ff00550055005500550050505050f0f0f0f050505050505050504444cccc4444cccc44444444cccccccc
  | 0, 15 => 0x55ff55ff55ff55ff55aa55aa55aa55aa5555ffff5555ffff5555aaaa5555aaaa55555555ffffffff55555555aaaaaaaa55555555555555555555555500000000
  | 1, 0 => 0x8888000088880000880088008800880080808080808080807777777777777777777700007777000066666666666666665f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a
  | 1, 1 => 0xa0a00000a0a00000a000a000a000a00099999999999999998888ffff8888ffff8888cccc8888cccc8888aaaa8888aaaa88888888888888888888888800000000
  | 1, 2 => 0xaa00aa0000000000aa000000aa000000a8a8a8a8a8a8a8a8a5a5a5a5a5a5a5a5a0a0aaaaa0a0aaaaa0a0a0a0f0f0f0f0a0a0a0a0a0a0a0a0a0a0a0a000000000
  | 1, 3 => 0xaaaa0000aaaa0000aaaa000000000000aaa0aaa0aaa0aaa0aa88aa88aa88aa88aa55aa55aa55aa55aa00aaaaaa00aaaaaa00aa00ff00ff00aa00aa00aa00aa00
  | 1, 4 => 0xaaaaaaaa88888888aaaaaaaa55555555aaaaaaaa0000aaaaaaaaaaaa00000000aaaaaa00aaaaaa00aaaaa0a0aaaaa0a0aaaa8888aaaa8888aaaa5555aaaa5555
  | 1, 5 => 0xaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000aaaaaaaaaaa0aaa0aaaaaaaaaa88aa88aaaaaaaaaa00aa00aaaaaaaaa8a8a8a8aaaaaaaaa0a0a0a0
  | 1, 6 => 0xafafafaf0f0f0f0fafafaaaaafafaaaaaaffaaffaaffaaffaaffaaff00ff00ffaaffaaaaaaffaaaaaaaaffffaaaaffffaaaaffff0000ffffaaaaaaaaffffffff
  | 1, 7 => 0xc0c0c0c000000000c0c00000c0c00000c000c000c000c000bbbbbbbbbbbbbbbbbbbbbbbb33333333bbbbaaaabbbbaaaabbbb3333bbbb3333afafafafafafafaf
  | 1, 8 => 0xcc00cc00cc00cc00cc00cc0000000000cc000000cc000000c8c8c8c8c8c8c8c8c3c3c3c3c3c3c3c3c0c0ccccc0c0ccccc0c0c0c0f0f0f0f0c0c0c0c0c0c0c0c0
  | 1, 9 => 0xcccc3333cccc3333cccc0000cccc0000cccc000000000000ccc0ccc0ccc0ccc0cc88cc88cc88cc88cc33cc33cc33cc33cc00cccccc00cccccc00cc00ff00ff00
  | 1, 10 => 0xccccccccc0c0c0c0cccccccc88888888cccccccc33333333cccccccc0000cccccccccccc00000000cccccc00cccccc00ccccc0c0ccccc0c0cccc8888cccc8888
  | 1, 11 => 0xccccccccffffffffccccccccffffcccccccccccccccccccccccccccccccc0000ccccccccccc0ccc0cccccccccc88cc88cccccccccc00cc00ccccccccc8c8c8c8
  | 1, 12 => 0xcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcfcccccfcfccccccffccffccffccffccffccff00ff00ffccffccccccffccccccccffffccccffffccccffff0000ffff
  | 1, 13 => 0xeaeaeaeaaaaaaaaaeaeaaaaaeaeaaaaaeaaaeaaaeaaaeaaae0e0e0e0e0e0e0e0dddddddddddddddddddddddd55555555ddddccccddddccccdddd5555dddd5555
  | 1, 14 => 0xeeaaeeaaaaaaaaaaeeaaaaaaeeaaaaaaee00ee00ee00ee00ececececececececececececccccccccececccccececcccceccceccceccceccceaeaeaeaeaeaeaea
  | 1, 15 => 0xeeeecccccccccccceeeeaaaaeeeeaaaaeeeeaaaaaaaaaaaaeeee0000eeee0000eecceecceecceecceecceecccccccccceecccccceecccccceeaaeeaaeeaaeeaa
  | 2, 0 => 0xf0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeeeeeecccceeeeeeeeeeeeaaaaeeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeee00000000eeeecccceeeecccc
  | 2, 1 => 0xf0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f00ff00ff00ff00ff000f000fffffffff000f000ff00ff00f000f000f0f0f0f0f000f000f000f000f000f00000000000
  | 2, 2 => 0xf0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f08080f0f08080f0f00f0ff0f00f0ff0f00000fffffffff0f00000f0f0f0f0f0f00000f0f00000f0f0000000000000
  | 2, 3 => 0xf0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f00f0f0f0ff0f0f0f000000000f0f0f0c0f0f0f0c0f0f0f0a0f0f0f0a0f0f0f000f0f0f000f0f0e0e0f0f0e0e0
  | 2, 4 => 0xf0fff0ff00ff00fff0ff00fff0ff00fff0f0fffff0f0fffff0f0fffff0f0f0f0f0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0f0f0f000f000
  | 2, 5 => 0xf5f5f5f5f5f5f5f5f5f5f5f5f0f0f0f0f5f55555f5f55555f3f3f3f3f3f3f3f3f3f3f3f3f0f0f0f0f3f33333f3f33333f0fff0fff0fff0fff0fff0fff0f0f0f0
  | 2, 6 => 0xfaf0faf0f0f0f0f0faf0f0f0faf0f0f0faaafaaafaaafaaafaaaaaaafaaaaaaafa00fa00fa00fa00f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0f8f0f8f0f8f0f8f0
  | 2, 7 => 0xfafafafaaaaaaaaafafafafa00000000fafaf0f0fafaf0f0fafaf0f0f0f0f0f0fafaaaaafafaaaaafafaaaaaaaaaaaaafafa0000fafa0000faf0faf0faf0faf0
  | 2, 8 => 0xfcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0fcf0f0f0fcf0f0f0fcccfcccfcccfcccfcccccccfcccccccfc00fc00fc00fc00fafafafafafafafafafafafaf0f0f0f0
  | 2, 9 => 0xfcfcfcfcf0f0f0f0fcfcfcfcccccccccfcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0fcfcccccfcfcccccfcfcccccccccccccfcfc0000fcfc0000
  | 2, 10 => 0xff000000ff000000ff00000000000000fefefefefefefefefefefefef0f0f0f0fefeccccfefeccccfefeaaaafefeaaaafcfcfcfcfcfcfcfcfcfcfcfcfc00fc00
  | 2, 11 => 0xff00fa00ff00fa00ff00f000ff00f000ff00ee00ff00ee00ff00cc00ff00cc00ff00aa00ff00aa00ff0000ffff0000ffff000000ffffffffff000000ff00ff00
  | 2, 12 => 0xff00ff00ff00ff00ff00ff00ff000000ff00ff00f000f000ff00ff00cc00cc00ff00ff00aa00aa00ff00ff0000ff00ffff00ff0000000000ff00fc00ff00fc00
  | 2, 13 => 0xff333333ff333333ff0fff0fff0fff0fff0fff0fff00ff00ff0fff0f0f0f0f0fff0f0f0fff0f0f0fff00ffffff00ffffff00ffffff00ff00ff00ff00ffffffff
  | 2, 14 => 0xff88ff88ff88ff88ff88ff88ff00ff00ff80ff80ff80ff80ff55ff55ff55ff55ff55ff55ff00ff00ff555555ff555555ff33ff33ff33ff33ff33ff33ff00ff00
  | 2, 15 => 0xffaaff00ffaaff00ffaaff00ff00ff00ffaaaaaaffaaaaaaffaaaaaaaaaaaaaaffaa0000ffaa0000ffa0ffa0ffa0ffa0ffa0ffa0ff00ff00ffa0ff00ffa0ff00
  | 3, 0 => 0xffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ffc0ff00ffc0ff00ffaaffaaffaaffaaffaaffaaff00ff00ffaaffaaaaaaaaaaffaaffaa00000000
  | 3, 1 => 0xffccffccffccffccffccffccff00ff00ffccffccccccccccffccffcc00000000ffccff00ffccff00ffccff00ff00ff00ffccccccffccccccffcccccccccccccc
  | 3, 2 => 0xfff0ff00ff00ff00fff0f0f0fff0f0f0fff0f0f0f0f0f0f0fff00000fff00000ffeeffeeffeeffeeffeeffeeff00ff00ffeeccccffeeccccffeeaaaaffeeaaaa
  | 3, 3 => 0xfff0fff0fff0fff0fff0fff0fff0ff00fff0fff0fff0f0f0fff0fff0ff00ff00fff0fff0f0f0f0f0fff0fff000000000fff0ff80fff0ff80fff0ff00fff0ff00
  | 3, 4 => 0xfffcfffcfffcfffcfffcfffcff00ff00fffcfffcf0f0f0f0fffcccccfffcccccfffafffafffafffafffafffaff00ff00fffafffaf0f0f0f0fffaaaaafffaaaaa
  | 3, 5 => 0xffff0000ffff0000ffff0000fff00000ffff0000ff000000ffff0000f0f00000ffff0000cccc0000ffff0000aaaa0000ffff00000000ffffffff000000000000
  | 3, 6 => 0xffff555555555555ffff3333ffff3333ffff333333333333ffff0f0fffff0f0fffff0f0f0f0f0f0fffff00ffffff00ffffff00ff00ff00ffffff0000ffffffff
  | 3, 7 => 0xffffa0a0ffffa0a0ffffa0a0ffff0000ffffa000ffffa000ffff8888ffff8888ffff8888ffff0000ffff8800ffff8800ffff8080ffff8080ffff5555ffff5555
  | 3, 8 => 0xffffaaaaffaaaaaaffffaaaafafaaaaaffffaaaaf0f0a0a0ffffaaaaeeeeaaaaffffaaaaaaaaaaaaffffaaaa00000000ffffaa00ffffaa00ffffaa00ffff0000
  | 3, 9 => 0xffffcc00ffffcc00ffffcc00ffff0000ffffc0c0ffffc0c0ffffc0c0ffff0000ffffc000ffffc000ffffaaaaffffaaaaffffaaaaffff8888ffffaaaaffff0000
  | 3, 10 => 0xffffccccffffccccffffccccffff8888ffffccccffff0000ffffccccffccccccffffccccfcfcccccffffcccceeeeccccffffccccccccccccffffcccc00000000
  | 3, 11 => 0xfffff000fffff000ffffeeeeffffeeeeffffeeeeffffccccffffeeeeffffaaaaffffeeeeffff0000ffffeeeeccccccccffffeeeeaaaaaaaaffffeeee00000000
  | 3, 12 => 0xfffffcfcf0f0f0f0fffffafafffffafafffffafaf0f0f0f0fffff0f0fffff0f0fffff0f0ffff0000fffff0f0fff0f0f0fffff0f0f0f0f0f0fffff0f000000000
  | 3, 13 => 0xffffffaaffffffaaffffffaaff00ff00ffffff00ffffff00ffffff00ffff0000ffffff00fff0ff00ffffff00ff00ff00ffffff0000000000fffffcfcfffffcfc
  | 3, 14 => 0xffffffff00ff00ffffffffff0000ffffffffffff00000000fffffff0fffffff0fffffff0ff00ff00fffffff0f0f0f0f0ffffffccffffffccffffffccff00ff00
  | 3, 15 => 0xffffffffa0a00000ffffffffa000a000ffffffff88888888ffffffff88008800ffffffff80808080ffffffff55555555ffffffff33333333ffffffff0f0f0f0f
  | 4, 0 => 0xffffffffc0c0c0c0ffffffffc0c00000ffffffffc000c000ffffffffaaaaaaaaffffffffaaaa0000ffffffffaa00aa00ffffffffaa000000ffffffffa0a0a0a0
  | 4, 1 => 0xfffffffff0f00000fffffffff000f000fffffffff0000000ffffffffeeeeeeeeffffffffccccccccffffffffcccc0000ffffffffcc00cc00ffffffffcc000000
  | 4, 2 => 0xffffffffff00f000ffffffffff000000fffffffffcfcfcfcfffffffffc00fc00fffffffffafafafafffffffff0f0f0f0fffffffff0f0f000fffffffff0f08080
  | 4, 3 => 0xffffffffffff0000fffffffffff0fff0fffffffffff0ff00fffffffffff0f0f0fffffffffff00000ffffffffffccffccffffffffffaaffaaffffffffff00ff00
  | 4, 4 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x839d77299f4861d7728034849d77280148621275c154862127290048621275dca4862126f1064861d77299b48621275cfe4849d77299c486212728124
  | 5, 0, 0 => 0x21f86212728dd5001d759d223f80d5001f579dd7729675001f575dca4880b5002046bd675010350021875dca4880d5001f575d67489045001f56bd67374945001f575dca59d405001f56bd673748050021f849d72b8395001af58922374ae5002126bd92374ae5002167b57d488dd5001f57a9d7729225001f575dca57d225
  | 5, 0, 1 => 0x2126bcdd2b80150021f72922374015002187d5d7729225002127d5d759c155001f57296713812500218849d7729af5001f5799d759d165001ca59d223780d5002126bd9c2b8665001f56f167488575001f577dd767cae50021f7a9c3488dd500218849af37415500218849d7729675002186bd9b374795002127d5ca59d005
  | 5, 0, 2 => 0x1f57299159d225001f56bd67488825001f5775ca59d225001f56bd0d374ae5001f5729a459d225001f56bd674888d500218848dd2b8225001f575d9059d22500218490dd2b8225002186bcdd2b8035001f575d67488fe500218811af489035001bc59d224180d5001f5791984ecdd50021f849672b81250021b75d67488ae5
  | 5, 0, 3 => 0x21f861c3488dd5001f575da059d2250021e839af374ae5002187f5af489065001f56bd222b86b5002116bd9f374ae5001f5729674885a5001f57b5965f4dd5001f575dca59d1b5001f572922400395001f572967488de50020e6bd9f374ae500218849d7728ae5002186bd54374ae5001f559d22374a0500218849af1e4665
  | 5, 0, 4 => 0x1d759d222bc0d5001f575dca60922500218849af400ae5002187d5d77284e50020f791674ecdd5001f5791ca660dd5849f575dca59ca860021f849d759c7950021278dca59cdd586212729af374a86001f575d220e41550021f849ca59c665002127296737400500212811c859cdd500218848dd088195001f56f167489065
  | 5, 0, 5 => 0x2176bd9f374ae500218729af3740350021f785ca59cdd500221741ca59d225001f559d223747c5001f5779bc59d2250021c861af374ae500212729af374015002046bd82489035001f575d673f84e500218849af374ac50021f8621275cae5001f559d2241818500218849b86bcdd500218849d5374ae5002186bd9b2b8665
  | 5, 0, 6 => 0x218849c36bcdd50020f791ca59cdd5002127d5d772839500218849af2b81b5001f56bcdd2b85450020e6bcdd2b82550021f795ca59cdd5001f56f1674184e50020e729af67cdd5001f575d67488af5001f575dca59c035001f559d220541250021f75d222b8015002126bd9c374ae500218849ca3749f500218849ca374225
  | 5, 0, 7 => 0x2126bcdd2b82650021275d672b80050021276d67374ae50020b7556753cae5001d7729674880d50021f849c659cdd5001f575d674885b5001f5749ca59d2250021f861c7488dd5001f556922374ae5002167b5ca488dd5002126bda6374ae500218849af374795001f559d222b8695002125a4dd2b82250021f7c1d7488ae5
  | 5, 0, 8 => 0x20472167500dd5002187d5d748815500218849af374ab5002127d5ca59c125002126bd9e374ae5001af59d222b867500167488dd2b82350021280dca59cdd5001f5791d7660ae50021f849ca59cdd50021278dd759cae500218849d36bcae500218849ae374ae5002187d5ca4890058621275daf2b8a86001f5488dd2b83c5
  | 5, 0, 9 => 0x21f785d159cae500218849af528ae500218849d72b822500218849af40cae50021875daf2b80350021f785d759cae5001f575967489065002126bda2374ae5001f57b9d7729225001f575dca59d2250021275daf2b801500212729af670dd5002186bd9b374ae50021282dd559cae50021f861222b8125001f559d14374ae5
  | 5, 0, 10 => 0x8621275dca40020f791d759cae5001f5729220e4125001af59d223747a500218849af2b866500218849c76bcdd500218849af4188950021f861ca4886650021872922374005001f57b5ca658dd500218811c8488dd5001d7729671380d500218849af408dd5001f575dca67d0950020e75daf67cae50020b7558e488ae5
  | 5, 0, 11 => 0x1f575dca59d1a5002187c9af374ae5001f575dca59c4e500212829d759cae50021d849af374ae57d5bc66522374ae60020e75dca59d22500218849f575dca500218849af3f8dd5001f57bdd756d225002127cdaf374ae5002167b5d7488ae50021f861d748879500218849af360ae5001f575dca58122500218849af5f4dd5
  | 5, 0, 12 => 0x21275daf670ae5001af374ae00c0150021f7a9ca488dd5001f575dca66d6750021f849d159cae5002186bda5374ae5001f575dca48801500223849ad374ae5002187b1ca488dd50021675dca59d22500218729af66cdd500218849af2b8125002167b589488ae50021f849d759cae500218849bc374ae5002127d5d759cfe5
  | 5, 0, 13 => 0x21282daf59d02500218849d76bc7950020e67cdd2b822500218849ca6bc665001f575d223f8395001f572967489055841bc59d22374ae6001ca59d224000d500218374ae088035001d7729670340a5001f57c1d77292250020472182488dd500222861ac374ae50020b6bd6753d02500212374ae088015002127d5bc59d065
  | 5, 0, 14 => 0x21f849d7729675001af67cdd2b8055001f572967489005001f56f122418395001f57c5ca571225001f575dca59c0a500218849af374ae50021f861ca488dd50021f84967374155002186bda1374ae5002186bd24374ae5002186bcdd2b82750021875d222b8005001f57b5d7658ae50021876d22374ae5001d759d220540d5
  | 5, 0, 15 => 0x218849af374195001af488dd2b83a5001f575d67488155001f559d223f8125001af59d22354ae500218849af4ecdd50021882dd5488ae5001f575dca659675001f77d5d7729225001a959d22374ae50020b6bd8e489025001f57b596624ae5002187d5ca488125001f56bd22328ae5001f56bd6730cae50021880dca488dd5
  | 5, 1, 0 => 0x21f861ca3744e5862126bcdd2a8a8686212729c56bcdd60021f861d4488ae5001f575dca59d4f50021f7a9d1488ae50021275dca59c0d5002186bd9d374ae500212670dd2b8225001f5795d7729675001af670dd2b80350021f7a9d7488ae5001f575dca671225002187b1d7488ae5001f5785d77296750021875daf66cae5
  | 5, 1, 1 => 0x218848dd1e422500218849ca6bcdd5002186bcdd1e4035849f575dca71567600218849c8374ae5001f56bd672b86d500219849af374aa50021f785c359cdd50021f79dd759cae5001f5729674004e500218849c66bcdd5001af59d22374a65002126bcdd1e401500218848ae0881b500218849af36cae500218849d7729225
  | 5, 1, 2 => 0x2126bd69374ae50021f861d1488ae5001f572567489065001d7729220e40d5001f575dca6612250021f7296737403500218849d7338ae50021275dca59d1c500212811af59d0350021f861d7488ae50020e6bd9f374795002187d5d7488fe5002127d5d7729675001f575d6713815500218829d7488ae5001d875dca59d225
  | 5, 1, 3 => 0x1f56bd223749b5001f575dca5752250021f849c359cdd5002127f5af59d0650021866cdd2b8225002187d5bc489065001f575d67549225001f575dc459d2250021875dca585225001f575dca639225001f57a1ca59d175001f579198528ae500218849d7728dd5001f559cdd2b85150021f849ca374395001af66cdd2b8015
  | 5, 1, 4 => 0x2126bd9c37479500218849b66bcae50020f75dca59d2250021f861d72b84e50021f849d359cae5001f5771d759d2250022075dc259d225001ca59d220480d50021882daf489025002126bcae198015001f87d5d7729675001f577dca67cdd5001f559d2233cae500218849af374a9500218849d46bcae5001f575dca488395
  | 5, 1, 5 => 0x1f57296754d2250021f7b9ca488dd500218855af35cae50020e6bd9f2b8665001af59cdd2b84f5001f56bd223747e500218849d76bcae5001f575dca59d1850021f861d77292250020f79167528ae5001f559d2240015500218848ae1982250021884daf374a850021f86122374155002186bcae1980350021b72967488dd5
  | 5, 1, 6 => 0x1f575dca13839500218849af624ae50021f75d672b8035001af59d1d374ae5001d7729220340b500218849af368ae5001f57296748812500218849d16bcae50021a849af364ae5
  | 6, 0, 0 => 0x1fc6bd67488dd2b9800811af59d22290666001f563d2231cae0898007d5ca59d2227c666001f575dc859d222b98007d5af60940374ae6002187d5af488dd2ad80075dca59d222b80d6002187d5e26bcdd2b98006bd22374ae0e40d6001f56bd98488dd2b98007d567488c92b8226001f56bd67374ae2498007d5af67922374ae6001f572967488660898007d5af4890b374ae6
  | 6, 0, 1 => 0x1f5729af488660e58007d5af59d2240c7960020b7d5d559d222b9800862126bcdd2b89160021e862126bcdd2b98007d5d7729af59d226001f575dca6a1674898007d5af59cdd2dcae6002187b1af488dd2b98007d5d16bd672b84e6001f56bd67500ae199800859d76bd67488ae6001f5785ca6bd673758007d5af59d5145cae600212781af59cdd2b98007d5d77298359d226
  | 6, 0, 2 => 0x2186bd61488dd2b98007d5af63922374ae6002127d5af59cdd065800861af488ae1980d600218849af374ae2a98007e1af59cdd2b80d6001f575dca59d514898007d5d772967488d06001f56bd67529221e58007d5d76bd222b80160021f849ca59cdd2b98007d5d759d221e4226001f5729af67122375800849f56bd674ecdd60020b6bd674890234d8007d5af63d5c488ae6
  | 6, 0, 3 => 0x1f56bd984ed22375800862126bcdd2b8a86001f56bd222b86602d80087dea6bd22374ae60021f7a9a8488dd2b98007d5e465167374ae6001f5745ca6bd674898007d5af59d22374b36001f575daf488790e58007d5ec75d67488ae600167488dd088190358007d5af625672b84e6001f56bda2488dd2b98007d5af59d222ecae6001f575daf66d672b98007d5ca59d22400dd6
  | 6, 0, 4 => 0x1f57b522374ae0f98007d5af488dd2d430600212729af59cdd0358007d567504dd244226002166bd8959d222b98007d5af60922374796001f56bd67428dd2b98007d5af59d223f4dd6002187d5af529222b98007d567488dd2b822600218849af374ae139800861f56bcdd1e44e6001f570daf59d22199800861f575d222b8226001f5795ca6bd67375800861f56bd2240cae6
  | 6, 0, 5 => 0x1f56bd67488ee3758007d5d772967488ae6001f56bd22374ae0e58007d5af67d65374ae6001f56bd674b8dd1e58006bd83488dd2600d6001f57c1d76bd222b98007d5d770567488ae6001f575d67488dd0558007d5ed6b522374ae6001f5729af59d4f3758007d5af59d221e466600218849af59cae1998007d5af57522374ae6001f5729af625674898007d5af65567374ae6
  | 6, 0, 6 => 0x1f56d167374ae1318007d5af59d22374466001b86bd67488dd03580075567488dd2b80d600212839af59cdd2b98007fdaf59d22374ae6001f56bd67489052b98007d567488c22b8226001f56bd9d59cdd2b98006bd67489002b80d6001f56e167488dd1d980086212729af488dd6001d76bd672b80d0298007d5af504dd244396001f575dca59d5b489800861f56bd22408dd6
  | 6, 0, 7 => 0x861f575dca4894007d5af59d223748a6001f570167488dd2b980087df5729673744e6001f559d3b488dd089800861f56bd222b86660021e7d5af594dd2b9800861f571daf488dd6001f575dbf59d222b9a127d5ca715af59cdd7001f87d5af59cdd2b980087dc36a167488dd6001f57b5d772967489800861f56bd224188960021f75d67488ae0358007d5af59d22394ae6
  | 6, 0, 8 => 0x1d8729af59d223758007d5ca59d22374ad600167374ae138220358007d5cf72967488dd60021f6a167488dd1e5800849f5719af59cdd6001fa6bd67488dd1e18007d567488dd08819600000849af374ae005400849f559cae0881b6001f56bd67488dd24d800861f56bd7d488dd6001f567d09374ae0898007d5e472967444dd6002127d5af59cdb2b9800849f575dca59d226
  | 6, 0, 9 => 0x2127d5ca6bd673758007d5af59cdd1e4036001f56bd98374ae1398007d5c959d22374ae600000861af374ae00d4007d5af59cdd13815600218829af488dd2b9800861f76bd22374ae6001f57cdaf488dd2b980085a126bd67374ae6001f56bd2237439065800001f575d67488fe5002127d5c859cdd2b98007d5af4ed2237439600218849af55cdd2b980083daf59d22374ae6
  | 6, 0, 10 => 0x1f56bd67460dd2b98007d5af60d223749860021f861af488dd2b98007d5be59d22374ae60021f861a8488dd2b98007d5af59d221e4126001ca59d2237422035800849f56bcdd2b8016001f573167488dd2b98007a9af488dd2b80d6002127d5673747908980000218848dd2b8225001f56e967488dd2b98007d5bc59d22374796002187d5af488fe3758006bcdd2b84e0e40d6
  | 6, 0, 11 => 0x1f56bd674dcdd2b9800849f56bcdd1e4396001f56bd67374ae0d58007d5af59d22400ae6001af59d40374ae035800849af59cdd2b821600218849af374ce2b9800849ca6bd67470dd6001f57c5af571222b9800829f575d67488ae6001f575daf59cae0298007d5af59d223e4ae6001ca59d223749f0358007d5af488dd2b84a60021d7d5af488dd2b98007d5d7729af59c4e6
  | 6, 0, 12 => 0x21f7d5d759d222b9800861f56f122374ae6001f56bd67488dd2e98007d5b86bd67488dd60020f6bd674ed22375800861f56bcdd2b8036001f575567488dd2b9800862036bd22374ae6002186bd61374ae13980087e1275daf59cae6001ca6bd22374390358007d5af638dd2b84e6001f5729af661223758007d5d77296748916600000839af67cdd2b94007d5af4a0dd2b8396
  | 6, 0, 13 => 0x1f56bd82489032b98007d5af59d222f05c6002047d5d7729674898006bd67488ae06c0d6002127f5af59cdd2b9800849f575d67338ae6001f575daf659672b98007d5d772967489066001f77d5d76bd222b9800861f56bd222b8126001af59d22374b002180083967488dd2b8226001f56bd67488dd2b18007d5af59d22374a5600218849f5374ae089800849af374ae0e4386
  | 6, 0, 14 => 0x1f56bd84488dd2b98007d5af59c791984e6001c36bd67488dd0358007d5af59d52488dd6001f56bd67488dd2d980087df574567488ae6001f5711af59d22375800839af488dd2b83960020e7d5af67cdd2b98006bd6748cdd2b80a6000007d5bc59d22419400861ca6bd61488dd6001f559cdd2b84e0898007d5ca6bd8e488dd6001af488dd2b80d02d80088df56b522374ae6
  | 6, 0, 15 => 0x1f572967488dd089800861af66922374ae6001f575dca59d614898007d5ea6bd22374ae6001af59d22374790358007d5af57d22374ae60021659d22374ae089800819af59d22374ae6001f5785d76bd672b98007d5222b8390881b6002186bd9b584dd2b9800849f575dca59cdd6001f575dca59cae1398007d5af374ae138396001f57b557488dd1e58007d5af59d22374596
  | 6, 1, 0 => 0x1f56bd96625672b9800859af488dd2b8396001f56bd67394ae1398007d5af59d40374ae6001f575dca59d2234d8007d5ca6bd5d488dd6001f56bd67544d72b98007d522374ae088016001f56bd674d8dd2b9800811af59d22374a46001f572122374ae0e58007d5af59d22408666001f572967488dd27d80087e1875d22374ae6001f575daf671222b9800849af59d01374ae6
  | 6, 1, 1 => 0x2186bd22374ae0358007d5b36bd67374ae6001f559cdd138220658007d522374790e4226001f57297b59d223758007d5af609222b8666001f56bd8f488c71e58007d59b59cdd2b8226001f56bd79488dd2b98007d5e1745af59cae6001f5729af488dd0e58007d5d7729c259d226002187d5af2b866139800862126bcdd2b8a46001af59d22374ae0158007d5af5c5222b8616
  | 6, 1, 2 => 0x2187d5ca6bd221998007d5af488dd2b80b60020b6bd67488d32b98007e1f5729af59cdd6001f86bd67374ae00d8007d5af4a4dd2b8346001f5791ac59cdd2b98007d5ef75dca59d226001f56bd67488ae06d8007d5af5f567488666001b059d22374ae0318007d5af66cdd2b83960020f6bd67374ae1398007d5af59d223fcae6001af59cdd304ae035800861af488dd2b83b6
  | 6, 1, 3 => 0x20f729af59d223758007d5af60cdd2604e6001f56bd674890621180087e186bcdd2b84e6001f5779d7729674898007d5dc6bd67488dd6001f56bd7c59d223758007d5c36bd67488dd600220709af59d22375800862126bd09374ae6001f56bd67488dd1798007d5d76bd6753cae600218849af6b0dd2b9800849f56bd67374a96001f579daf59cdd2b9800849d76bd672b80d6
  | 6, 1, 4 => 0x21f6a167488ae19980082df56bd67489026001a859d22374ae0018007d5af59d002b84e6001f56bd67488ae1218007d5af59d222b8146001f56bd67488dd1e5800862126bd67374ae600218849d76bd222b9800861f575daf4887960021f861ca59d223758007d5af488dd2b8626001f575d22338ae0e580059cdd2b8220340a6001f56bd67488fe199800862126bd41374ae6
  | 6, 1, 5 => 0x1f5729af59d183758007d5e475d67444ae60021f861ca6bd22375800002126bd9c374ae5002127d5b66bd672b98006bd58488dd2b80d60021f7d5d759cae1398007d5ca59d22374a1600218849af60cdd2b98007d5af5d922374ae6001af59d2234cae0198006bcdd2b8390340a6001f56e1af59cdd139800849f77d5af374ae6001f575567374ae139800861b06bd22374ae6
  | 6, 1, 6 => 0x1fe6bd67488dd2b9800761d76bd67488ae6002186bd65488dd2b9800861f56bd22374ae6002127d5672b8660898007d5ca6bd67489006002137d5af59cdd2a18007d5bc59d222b86660021f7d567488dd0558007d5bc59d22418896001f56bd67398dd2b98007d5af59cae19803600218849af6a0dd2b9800862126bd20374ae6001f575dca488dd0e58007d5af59d2206c196
  | 6, 1, 7 => 0x2127d5d76bd672b980087dd774167488ae6001f5729674886618d8007d5af5b522374ae60021f7d5d7729674898007d5af59cdd2d84e6001f574daf59d222b98007d5d759d222b81b6001f56b967488dd2b98007d5d572967488dd6002126bd67534dd2b9800861f56bd41374916001f56bd67374c12b9800862126bd51374ae6001af374ae1380d02d8007d5af59d223e8ae6
  | 6, 1, 8 => 0x1f559cdd2b8220298007d5ca59cdd138226001af59d4a488ae035800729af488dd0340b6001f559d22374ae1918007d5ea6bcdd2b84e6001af59cdd1e44e03580075d67488ae0880d6001f56bd67374ae10d8007d567488dd2b8836001af59d2240cae035800855f56bd6735cae6002127d5af670dd2b98007d5af67d09374796001f559d22384ae06d800849f56bcae198396
  | 6, 1, 9 => 0x1f5789af59cdd2b9800861f56bd3b488dd60021f84967374ae08980075daf488ae0e40d6001f575daf661222b9800849af6711c374ae6002127d5d16bd672b98007d5d76bd674881560021f6bd67374ae00d8007d5af60d22374aa600218849af374d72b980088a18849af374ae6002046bd67374a41398007d5af59d222245760021275daf59d1c2b98007d5ca59cdd27c4e6
  | 6, 1, 10 => 0x1f559d51300ae0898007d5d761d67488ae6001f572967489002b98007d5ea729af488dd6001f56bd8f488d92b9800811c859d22374a46001f5729af57d223758007d5af374ae0e40a6002187d5af488dd06580000218849af374795001af59d22408dd0358007d567488dd2b8136001f5729af3744e0e580072967488dd0340c6001f56bd67488dd2ad80087e1872922374ae6
  | 6, 1, 11 => 0x1f5729b859d223758007d5af59d1b374ae6002127d5af625672b98008621275daf374ae6001af60922374ae0358007d5ed55d222b86660020d6bd67488dd2b980087e126bcdd2b8396001f565967374ae0898007d5af59d222b8336001f56bd67488f12b98007ddf5488dd2b8226001f575dca63d674898007d5af56122374ae6001f572167500dd2b9800861af374ae1380d6
  | 6, 1, 12 => 0x1f56bd67488dd0c58007d5af374ae1380b600218849ed6bcdd2b980082daf59cd32b84e6001af59d222b866035a187d5af50922374ae70021875daf585222b98007d5ed5f557488dd6001f5729af59d403758007d5d76bd8e488ae6001af59d22418890358007d5b659d222b82260020b6bd67488ae1a18007d5e86bd6745cae6001f559d22338ae0498007d5af59cae1381b6
  | 6, 1, 13 => 0x219862126bcdd2b98007d5b66bd222b839600218729af488dd035800839af59d22374796001f57adaf488dd2b98007d5c36bd673744e6001f57a1d772967489800862127d5af374796001f56bd6748904375800849af59d3e374ae6001f56bd674a9222b98007d5af658dd2b8396001af5f567488dd035800001d7729674880d5001f56bd67488ae0b18007d5af544c02b8396
  | 6, 1, 14 => 0x1f5729af488dd02d80082dca6bd67488d36001f559d221e42206d8007d5222b8660e4226001f56bd67374791398007d5af67d19374ae6001f575d67488ae0558007d5d759d222b82260000087e12729673754007d5ca6bd674881b6001f572967488dd0498007d5af59d2240cae6001af59d22374ae009800805af59d22374ae6001f578567374ae089800821af59d22374ae6
  | 6, 1, 15 => 0x809f575daf59d222b9c007d5ca59d223740c600218839af488dd2b98007d5d76bd222b8396001f572167488dd1e58007d5af59d34488dd600218856126bcdd2b98007d5e475dca59d226001f575dca59d220358007d5e16bcdd2b8396001f575daf575222b98006bd67488fe3740d6001af59d22374ae0118007d5af59d22418d66001f567122374ae0898007d5af59d4a488ae6
  | 6, 2, 0 => 0x218849af374ae0058007d5e466111374ae6002187d5222b82206d800861f56bd2236cae6002187d5af374ae13980087e127d5ca59cdd6002126bd67374ae1418007d5ca59d223747d600218849ca6bd673758007d5af59d512b86e6001f574567488ae0898007d5af59d22374446001f56bd8e53cdd2b98007d5af63d222b86c6002166bd67488dd1e58007d5af59d22408dd6
  | 6, 2, 1 => 0x1f571daf59d22375800002186bd9b374ae50021259cdd2b8220358007d5af59d22418896001f5745af488ae0e58006f167488dd2b80d6001f87d5d76bd672b98007d5af59d223a0dd6001f577daf67cdd2b98006bd67374ae034036001f56bd6739cae11d8007d5af60922374ae6002126bd22374ae0058007d5ca59d223f0dd6001f5769af59d222b98007d5af488dd1e4016
  | 6, 2, 2 => 0x1f559d4f374ae089800001f575dca59d225002056bd67488dd2b98007d567444dd2b8106001f56bd67504911998006bd67488ae0480d60021f6b167488dd2b98007d5af59d4a4ed226001f562567488ae089800861f572122374ae6002197d5af488dd2a98006bd67488dd290076001f56bd9b59cdd1e58007d5af59d222b8666001f5799af59d163758007d5af5b4dd2b84e6
  | 6, 2, 3 => 0x21b6bd67488dd2b980087e1875d67488ae6002126bcdd2b8390358007d5af59d22360ae6002127d5af660dd2b980083dd76bd67488ae6002187d5ca6bd22375800861af488dd2b80360021884a046bcdd2b9800849f56bd67374156001f575dca59d2231d800862126bd06374ae600218859af488dd2b98007d5af5f567488dd6001f575d67488220658007d5af59d2e374ae6
  | 6, 2, 4 => 0x1f56ddaf59d22375800861af488dd2b8216001f56bd67488fe37580084a096bd67374ae6002187d5af66cdd2b9800849f575dca6bd676001f56bd67374ae1018007d5d759d22338796001f56bd22374ae0ad8007d5af53cdd2b8396001f56bd67488e22b98007d5af625222b8396001af374ae0340b02980086212488dd2b8226001f56bd7e488dd2b9800861f5488dd1e4226
  | 6, 2, 5 => 0x1f57c5d7729674898007d5af5cd22374796001f56bd9f424ae1998007d5e675dca59d22600218849af374d92b98007d5af64167488dd600223862126bcdd2b98007d5af59d3b488666001af59cdd1e40d02980087da859d22374ae600218849af584dd2b9800849f56bd8e374ae6001f575daf59d182b98007d5d76bd834889860021f861d76bd222b9800839af67d22374ae6
  | 6, 2, 6 => 0x1ed55d22374ae0358007d5df72967488dd6001f579111374ae0e580084a026bd67374ae6001f575db86bd674898007d5d775567488ae6002187f5af488dd2b9800861f575d22338ae6001f575dca59d224718006bd672b8661380d6001f56bd6754d222b9800862126bcdd34cae6002047d5af59d2240d800811c26bd67488dd6001f56bd67488e91e58007d5af59d22198196
  | 6, 2, 7 => 0x862126bcae1994007d5af59d032b84e6001f56bd67488ae1058007d5af5a522374ae6002186bcdd2b80d0298007d5bb59d22374ae6001f56bd67488ae0498007d567488dd268226002127d567374ae0898007d5d96bd67488dd6001f56bd67489062858007d5bc59d22374ae6001f57b594488dd2b98007d567490dd2b8226001f56bd67374ae00d80086212729af374ae6
  | 6, 2, 8 => 0x1f56bd67374ae1818007d5de6bd67488896002127d5d7729672b9800849f56bcdd2b8396001f56bd67528ae1398006bd22374ae2640d6002187d5d772922375800729af59d221980d6001f572967488dd18d80087df572922374396001af59d1c374ae00d8007d5af59d54374ae6001f575d672b84e0898007d5af59d222b88b6001d76bd222b80d02d800849f56bd671e4666
  | 6, 2, 9 => 0x1f57a9e16bcdd2b98007d5d76bcae138396001d759d222b80d0318007d567488dd27c156001f559d22374ae059800861af48901374ae600122374ae0e4220358007d5d759d221e4766001f566122374ae0898006bd61488dd2b8016001f572167489032b98007d567488dd088156001af63d2231cae0358007d5af68167488dd6001f56bcdd2b80b02980084967470dd2b8226
  | 6, 2, 10 => 0x1f575d67488ae1a98007d5d559d4f374ae6001f575dca59d220558007d5af488dd0e4156001f575dca59d22089800849af470dd2b8396001f5729af59d2240d800885f572967488dd6001f57a9d76bd222b980075daf59d221e40d6849f5729af59cdd245c007d5af59d023744e6001f575d67488fe37580083de459d11374ae6002186bd22374ae02d8007d5d772967488396
  | 6, 2, 11 => 0x1f575daf59d402b9800849f559cdd088196001f56bd82374ae13980087df570d67488dd6001f56d967488ae0498007d5ca65167488dd60020475daf59d222918007d5af59d22350ae6002126bd67374ae0298007d5af59cdd1e40a60020e6bd67488ae1998007d5d7729674889f6001f56bd67488dd0bd8007d5ca6bd67529226001fd7d5af59d22419800862127d5af2b8666
  | 6, 2, 12 => 0x7d5d7729671394007d5af59d223d8dd6001f57b557488dd2b98007d5ea745af488ae60021283daf59cdd2b98007d5af59cae1984e6001f559d22374b20658007d5d7729af488396001f56bd67418891398007d5af5bd67488ae6002126bd6859cdd2b980087e126bd673747960021858522374ae0898007d5d772967488896001f563922374ae0898007d567488dd2b8186
  | 6, 2, 13 => 0x1af59d41374910358007d5c859d222b8666002126bd67484dd2b980087e186b522374ae6001f56bd9659cdd1e5800861f5729af3744e6861f56bd50488dd2b9c007ddf56bd22374796001af59d22374ae0358007d5af59d513007960021875daf488ae0358007e1af59cdd2b84d6002187d5d46bd222b98007d5af5f5673744e6001f572182488dd2b9a127d5ca6bd67374a87
  | 6, 2, 14 => 0x1f76bd22374ae0e18007d5d76bd222b80b6002166bd67488ae1998007d5af488dd2cc396001af59d22374af0358007d5af59d3a488dd6001af59d59488dd2b98007d5b66bd67488796001f56bd67488f73758007d5af59d49488ae60000087e1275d672b94007d5ca6bd82488dd6001f56bd67488ae1c5800861f56bcdd2b80a6001f5769ca6bd6748980087d67488dd2b8246
  | 6, 2, 15 => 0x1f56bd673f8dd1398007d56748879198226001af59d22430dd2b98007d5af49d22374ae6002186bd66488dd2b98007d5de6bd67488a16002166bd7d59d223758007d5e170daf59cdd6001f56bd67300ae0fd8007d5af59d22324ae6002127d5af60cdd26180083daf66122374ae60021f862126bcdd2b98007d5af488dd2b8996001f5729af59d221998007d5e775daf59cae6
  | 6, 3, 0 => 0x218849d76bd672b9800849f56e1af59cdd6002127d5d559cdd2b9800861f56bd96374ae6001f56bd9b59cae19980087da859cdd2b84e6001f5785af59cdd1e58007d5d759d222b80c6002187d5af544c02b98007d5af61522374ae6001f56f167489063758007d522374ae0e4226002127d5af59d002b98007d5af488ae198016001f56bd8f488c72b98007d5d770daf59d226
  | 6, 3, 1 => 0x1f56bd674890629d8007e1f559cdd2b8226001af59d2244cdd2b98006bd9f424dd2b80d6001f5745c36bd674898006bd674ed223740d6001f575dca488ae0e58007d5d759d223f0ae6002127d5af59cdd2b1800849af67122374ae6001f56bd9c488dd1e5800861f56d9af488ae60021f849f575d672b98007d5af48879198396001f575dab59d222b98007d5d76bd67488796
  | 6, 3, 2 => 0x2187d5e16bcdd2b9800849af59d20374ae6001f5745af59d221e580087dca6a167488dd6001f559d22374930898007d567488dd228226002126bcdd2b80d02d8007d5af488dd2b82e6001f575dd0729674898007d5bc59cdd2b84e6001af59d22374190358007d5d772967488a16002187d5222b8660898007ddaf488dd2b8016001af59d22374ae1558006bd67488de2b80d6
  | 6, 3, 3 => 0x1f56bd67504dd2458007d5e459cdd2b8536001f56bd674b5223758007d5af67cdd2b8566001f56bd67488dd2b980083d67488dd2b82260021c7d5af59cdd2b98007d5af5b8dd2b8496001f87d5af374ae0e580087daf488dd2b8016002187d5d76bd222b98007d5af59d4137481600218849af63cdd2b98007d5af488dd2b82060020b6bd6753cd32b98007d5af59cae138126
  | 6, 3, 4 => 0x20b741af59d222b9800849f572967374226001f56bd8959d221e58007d5ee6bd22374ae67d5bc59d22454dd2b9c00869f56bd22364ae6001f5729bc59d22375800849f57a9af374ae6002126bd67374790358007d5af60d223747f6001f56bd67488dd2bd8007d52237439088196001af59d22374ae1498007d5ca6bd67374036001af59cae1980d0298007d5af62167488ae6
  | 6, 3, 5 => 0x1f56bd67488f22b98007d5d772967488986001f5729aa59d223758007d583488dd2602260021f86122374ae0898007d5d759d223f8ce6001f56bd67374ae045800861f5745af488ae600212811af59cdd2918007d5af60d5b488dd6002127d5ca59cdd27d8007d5ca6bd674881260020f6bd22374ae0e58007d5d563922374ae6001f56bd6753cdd1e58007d5d772967488666
  | 6, 3, 6 => 0x218849e46bcdd2b98007d5af59d222b858600218849af374ae0358007d5b659d222b8636001f559d22400ae089800861af48d22374ae6001f56bd9159d222b980084967374ae088216001f5775af59d222b98007d5af59d41374a86001f56bd70488ae1998007d5af69167488ae6002187d5af488da2b9800849f5729af37439600218849af488dd1e58007d5af59d22308ae6
  | 6, 3, 7 => 0x1f56bd8a488dd2b98007d567488dd2c4ae6001f56bd22400ae0e58007d5af59d22374196001f56bd67488de2b98007d567488dd294226002127d5af59cae06d8007d5af67d09374ae6001f57b557374ae139800861f56bd4f374ae60021f70967488dd2b9800861f56bd89488ae6001f56e167488dd0558007d5af59d3b488dd6001f56e167488dd0898007d5df75d67488ae6
  | 6, 3, 8 => 0x1f56bd75488dd2b9800859ed55d22374ae6862126bd67374ae2a1c0087df575d222b8396002127d5c36bd67375800488dd2b8220340b6001f56bd92488dd2b98007d5b86bd22374396001f575522374ae0e58007d5af59d222b85a6001f575daf59d1b2b980059d222b82206c0d6001af59cdd2b84e035800849f56bcdd2b80b60021282daf59cd32b98007d5e459d11374796
  | 6, 3, 9 => 0x1ca6bd67488dd0358007d4dd2b84e0e4226001f56bd67488dd16d80082df575dca59d226001f56bd674a0dd2b9800849f56bd67374796001f56bd8f31cae13980000218849af374ae50021f849ca59d223758007d5af59cae1980a60000087e18729223754007d5ed72957488dd6001f572967488ae049800879f56bd09374ae6001c859d22374ae0358007d5ca6bd671984e6
  | 6, 3, 10 => 0x1f57a922374ae08980059d22374790880d6001f575dca59d220498007d5af59d4b374ae60021d83daf488dd2b98007d5af67d20374ae6001f56bd60488dd2b9a127d5d76bd672b8917001f56bd6c59cdd2b98007d5af59d223bcdd6000007d5ca59d2240140087e126bd672b8666001fb6bd67488dd2b9800849af59cdd2b8006002187d5e4444dd2b9800862126bcdd31cae6
  | 6, 3, 11 => 0x1f5729af63d2231d8007d5af66122374796001f559d40374ae0898007d5af488c72b82a6001f56bd9659cae1998007ddf56bd222b8666001af66d67374ae03580081167488dd290226002126bd67470dd1e5800849e36bd67374ae6001f575d9459d222b980082daf59d22404ae6002126bd67374ae0e18007d5d76bd671e44e6001af488dd2b80d005800862126bdad374ae6
  | 6, 3, 12 => 0x2127d5ae59cdd2b98007d5e46bd98374ae6002046bd22374a40e5a127d5d76bd672b8a87001f5729223749f0e5800839af59d22374ae6001f575daf59d224098007d5af5d1223747460021e7d5af480dd2b9800862126bd65374ae600218849f56bcdd2b98007d5ca488dd0e4226001f56bd965f56737580087e187d5ca488dd60020b6bd8e488d32b98006bd22374790e40d6
  | 6, 3, 13 => 0x1f56bd67468dd2b98007d5af488dd2d0ae6001f575daf609222b980075d67488ce2b80d6001f56bd67488db2b98007d5af59cdd2b84e6001f56bd22374ae12d800861f575dca59d226001f56e567488dd2b9800001f575d67488155002187d5d76bcae139800861af66d22374ae6001f56bd40374ae0e5800849f574daf59cae600218488dd2b8220358007d9f572967488dd6
  | 6, 3, 14 => 0x1f56bd9c488ae1998007d967488dd2b8216001f56bd674c4dd2b98007d5d659d22374ae6002186bd22374ae1358007d522374ae0880b60020b59d2234cae089800861af58522374796001f5719af59d22375800861f56bd22374156001f56bd8e488dd1e58007d5e16bd672b866600218849af470dd2b9800845af59d22374ae6002126bd67374ae0058007d567488ae0881b6
  | 6, 3, 15 => 0x1f559d22374790898008621259cdd2b8226001d772967488dd035a147d5af59d22374ae7001f5729af59d223758007d5af5c967488dd6002186bd67374ae00d80082daf488d32b8396001f575dca59d22301800861f575dca6bd226002166bd67488dd2b9800872166bd67374ae6001f56bd222b83906d8007d5c359d22374226001f575daf5f5674898007d5c859d22374ae6
  | 6, 4, 0 => 0x218849af374ae0e58007d567488dd2b88c600221741af59d222b98007d5af66d67374ae6001f56bd674ecdd1398007d5af67d5e374ae6001f575daf59d223f980087df559d222b8126001f56bd67488ae0718007d5ee729af488dd6001f56bd6753d02375800839af67d09374ae6001f570daf488dd0e58007d5d772967489116001f56c5af488dd2b98007d5af488dd2b8016
  | 6, 4, 1 => 0x2187d522374ae0898007d5af59d4f2b866600218849af374ae27d80088e126bd67374ae6001f579167529112b9800862126bcdd2b8226002126bd672b86603580087dd76a167488ae6001f559d220881b0658007d5af59cdd1381960020e6bd9f59cdd2b98007d5dd72167488ae6001f575dca59d221e58007d5af488dd1e43960021f785af59cdd2b980087de16a167374ae6
  | 6, 4, 2 => 0x218849af488ae199800861f56bd221e4666002127e1af59cdd2b98007e1f56bd67374796001f575daf59cae00d80087dca70967488dd6001f575d67488ce2b98006bd22374c82b80d6001f56bd67488ae1c1800862126bcdd2b8896001f5729674890027d800849f57adaf374ae6001f575dca67d674898007d5af6257d59d226001f56bd22374ae1d58006bd68488dd2b80b6
  | 6, 4, 3 => 0x1f575dca59d222458007d5af424dd2b8256001af59cdd2b80d0298007d5af488e3374ae6001f575d67488b22b9800729af59cdd1380d6001f57c1af488dd2b9800849f56bd67528ae6849f575dca59d222b9c00861f575dca488ae6002127d5d759cae08980087dd16a167488ae6001f5765d76bd674898007d5ca6bd9f424dd6001f575dbc59d222b9800849f56bd6740cae6
  | 6, 4, 4 => 0x1f56f1af59d224198007d5ca59d22384dd60020f791af59cdd2b9800861f87d5af374ae6001f56bd6750d222b98007d5cb59d22374ae6002127d5af59d023758007d5d759d223f8ae6001f579167444ae1998007d5d772967488dd60021884a0e6bcdd2b98007d5af59d223a4ae6001f56bd67488dd069800849f575daf2b8396001f56bd73488dd2b980083daf59d22374796
  | 6, 4, 5 => 0x2127d5af608dd2b98007d5af5c122374ae6001af65967374ae0358007d567488e0374ae6002187d52237422065800885f575dca59d226001f76bd22374ae035800839af59cdd2b84e60020b75567488d32b98006bd67544c02b80d6001f56bd67488f32b98007d5af59d30374ae6001f56bd22390ae0c98007d5af6614a488ae6001f57b59655cdd2b980000218849ca6bcdd5
  | 6, 4, 6 => 0x1f575dca59d2213980087e126b167374ae6001f56bd67374b8115800859ed6bd22374ae6001f5771d559d22375800849f56bd672b86660021883daf488dd2b98007d567494dd2b81d6001b66bd67488ae035800849f56bd674188960021f7d5ca59d221998007d5ca59d22374006002047d5c859d2237580087e186bd22374796002176bd67488dd2b98007d5af59d2b2b8666
  | 6, 4, 7 => 0x1f575d67488ae1d9800811af59d40374a4600218849f5729af375800862126bcdd2b8036002186bcdd2b84e1358007d5d559d22374796001f5749af59d222b98007d5ca59d22374196001f578dca59d2237580059d222b8660880d6001f56bd6b59cdd2b9800849f56bd7d59cdd6001f57bdaf56d223758007d5672b84e0881b600000849f575dca59d4007d5af59d22400796
  | 6, 4, 8 => 0x1d76bd67488ae0358007d5d46bd67488ae6001f56bd22374980b58007d5af59d45374ae6001f56bd6748866055800849af59d1c2b8666001e16bd67374ae0358007d5c859cdd2b84e60021f849d759d222b980087df575d67488796001f56bd22374c82b98000021f861d7488ae50020e729af59d223758007d5ed75d57488ae6002207d5d759d222b9800849f56bd67360ae6
  | 6, 4, 9 => 0x1f56bd67374ae0298006bd22374790340b6002127d5af59cfe3758007d5ca59d220881b6001f5729af59d1a37580087dad59d22374ae6001f559d2240cae0898007d5af59d22374a96001f5729af59cdd1398007d5af63922408dd6001af67122374ae035800861e96bd22374ae600212829af59cdd2b98006bd222b8660e40d6001f56bd98488ae199800859af59cdd2b84e6
  | 6, 4, 10 => 0x1f56bd2240cae0e5800862126bcdd2b8666001f56bd67488dd1758007d5ca72167488dd6001f57a9c36bd2237580087e126bd67374ae6002187d5b86bd2237580087e126a167374ae6002187d5d5488dd2b98007d5af59d3c374ae6001f56f167489062b98007d567529222b8226001f56bcdd2b84e005800861f56bd22400ae6001f559cdd1e44e0898007d5af59d46374ae6
  | 6, 4, 11 => 0x1f56bd67544c02b98007d5d759d48488ae6001f559d22408dd0898007d5af529222b8396001f57c9af59cdd2b9800861af585222b8666001f55a922374ae07d800861f56bd22374ac6001f56bd8e488ae1998007d5af3747913839600216729af59d223758007d5af59d2f374726001f575d222b83908980086a18849af374ae6001d16bd67488ae03580087e187d5d7488ae6
  | 6, 4, 12 => 0x1af62567488ae0358007d582488dd2b8226001f56d9af59d222b9800849af67167374ae6001f575dca59d57489800861f5374ae138226002127d5bc59cdd2b9a127d5ca6bd67458dd7001f5729af488dd0058007d5ed62557488ae6001f56bd9659cdd2b980084a036bd67374ae6001f77d5af488dd2b98007d9f575d67488ae6001f57a9af488dd1e5800862126bcdd2b8986
  | 6, 4, 13 => 0x2186bd2237479035800811af59d22404dd6001f55f567488dd0898007d5d772967489176001f56bd674b0ae17d8007d5bd59d22374ae6001f559d222b8660898007d5ec72967488dd6001f559d22418890898006bd6753cdd2b80d6001f5729af66d673758007d5d759cce2b84e6001f56bd67500dd1e58007d5af48902374396002127d5af59cae0498007d5af59cdd2b8296
  | 6, 4, 14 => 0x1f575dca59cdd139800861af63122374ae600218811af488dd2918007d5af67122374ae6001f56bd67374911098007d5d76bd675049160020f6bd67529222b98007d5af59d221e41b6002187d5ca488dd27d8007d5af488ae198396001f575daf59d222b98007d5af48906224396001f5735ca59d22375800861f572922374226001f56bda559cdd2b98007d5e16bd67374ae6
  | 6, 4, 15 => 0x21f849d759cdd2b98006bd67488df2b809600218488dd2b8220858008621282daf374ae6001e459d11374ae0358007d567488fe374226002126bd9a59cdd2b98007d5d7729bc59d226002187d5af500dd2b98007d5d759d22340ae6001f56bd7d488dd0e58007d5af488dd1e40b60020b6bd67488d31e5800001f575dca488395001f575dca59d5c4898007d5d772967488ce6
  | 6, 5, 0 => 0x1f56bd223f8dd0e5800861f56bd222b81b6001f5795af59cdd2b9800862126bd6737479600218801af488dd2b9800889f56b167374ae6001f56bd78488dd2b98007e1f56bd672b8666001f5745af59d222b98007d5af59d22374176001ca6bd673740d0298007d5af59d222e4ae60021884e126bcdd2b98007d5af488e22b839600222861af488dd2b98007d5ca59d39488dd6
  | 6, 5, 1 => 0x1f575daf67d092b98007d5af62567488ae6001f559cdd2b82200d80087da8488dd2b8396001af59d12374ae03580083daf59d222b86660021881daf488dd2b98007d5d76bd674ed226002126bd67374ae0358007d5d76d967488ae60021f72967488dd0358008620b6bd2234cae6001f56bd67489063418007d56748866088196002127d5ed55cdd2b98007d5af59d22368ae6
  | 6, 5, 2 => 0x1f56bd67374ae1cd8007d567488ae22c22600218849af488dd2b98007d5af374ae0e4036002187d5af488dd1e58007d5af59d223b4dd6001f55a522374ae089800849f5729af59c666001f559d222b822049800811af59d223747b6001d76bd672b84e0358007d567488dd2b8776001f575daf59d22065a1f809af59d22374ae7001f56bd6753cdd2b9800861f570daf488dd6
  | 6, 5, 3 => 0x1f56bd67488ea3758007d5af488dd2b8286001f56bd834889819980087e186bd222b8666002127d4dd2b839089800861af488dd2b8006001af66122374ae0358007d5ed6bd96374ae6001af59cdd2b8920358006bd2242cdd2b80d6001f56f122374ae0e58007d5af69922374ae6001af59d22374150358007d5af59d223ac6f6001f57556748902375800849f56bd8f31cae6
  | 6, 5, 4 => 0x1f575567488ae1998007d5e459d11374ae600218849af374c02b98007d5d76bd60488ae6001f56c922374ae0dd80075dca6bd674880d6001af59d22374ae0f5800861af60122374ae6001f575d67488dc2b9800849f575daf59c796001f575dca59d222918007d5af65d22374ae6001f56bd675051637580000218849d76bcae5001f56bd222b839049800881f575dca59d226
  | 6, 5, 5 => 0x1f559d22350ae089800761af59d22374ae6001f56bd22374ae099800862126bd11374ae6001f56d5af59d222b98006bd8e488dd2b80d6002046bd67489032918007d5af59cdd2b81e6001f575d67488ae0018007d5ca6bd673740a6001f576d67488dd2b98007ddf56bcdd2b84e6001f56bd67488ba1998007d5ce59d22374ae6002126c1af59cdd2b98007d5b86bd67488666
  | 6, 5, 6 => 0x218849af374ae1e58007d5672b8661382260021f7d5ca59d22375800862127d5d76bcae6001af488ae1980d02d800001f572967488125001f56bda159cdd2b98007d5af59d24374ae6001f56bd674acdd2b98007d5e375d67488ae6001f56bd67374ae09d8007e5af59d222b86560021f849ca6bd67375800861f56b922374ae6001f56bd67501032b98007d5b66bd672b84e6
  | 6, 5, 7 => 0x1af59d0a374ae035800861af66d67374ae600167488dd2b8220358007d5af49922374ae6001f56bd67374ae0d98007d5ca6bd9659cdd6001f555d22374ae0398007ddf5729af488dd6001f56bd67488dd2698007d5ca6bd67544c06002166bd9659cdd2b98007d5af59d12374ae6001f575dca59d22425800849f56bd67374ae60020e75daf59d222b980087dd059d22374ae6
  | 6, 5, 8 => 0x811af60922374a46001f56bd67488dd0558007d5af488dd2b80f6001f57a9af488ae199800849af59d1c374ae6001af59d221e4660358007d5e459d3b444dd6001f56bd9c374ae1398007d5de6bd67488d0600218849af67cdd2b98007d5af2b866138396002037d5ca59d223758007d5d76bd672b84e6001f5729b66bd674898007d5d772967505226
  | 7, 0, 0 => 0x1f559d22374ae0880d7001fa7d5af59d22374ae7001f57b5af67d22374ae7000007d5d7729af59d226001f56bda859d222b8667001f56bd67444dd2b84e7002187d5af488dd2b8017002127d5af59d65374ae7001f56bd67488dd2b8507001f56bd8359d222b8667000006bd22374ae0e40d6001f56bd674890e374ae7001af59d22374ce2b80d7000007d5af66122374ae6002187d5ca6bd67488dd7002047d5af59d22374797
  | 7, 0, 1 => 0x1f56bd22374ae0e40d7001f56bd67488dd2b84d7001f56bd675852237479700218811f56bd22374ae700000861af58522374ae6001f56bd67488eb374797000007d5af63922374ae6002127d5af59d1c374ae7002187d5af48906374ae7001f56bd67488dd2b85c7001f5729af59d22374c07001f56bd67374ae1e44e7001f56bd67545222b8667001f56bd67488dd1e4787001f56bd9b59d22374ae7001f579167488dd2b8227
  | 7, 0, 2 => 0x7d567488dd2b82260021f6bda859d22374ae7001f56d9af59d222b8667001f56bd67488dd2b84c7002097d5af59d22374ae7001f5729af59d22374797001f575dd06bd67488ae7001f575daf59d222b8a17001f56bd67374b82b84e7001f56bd6748902374ae7001f56bd67488dd34c797001f56bd22374ae0e4307001f56bd9f59cdd2b84e7001f56bd6755d22374ae7001f5791af488dd2b8397001f5729af59d22444dd7
  | 7, 0, 3 => 0x7d5d772967488ae6000007d5af488dd2b8396001f56bd6757122374ae7002127d5af59cdd2b8397001f56bd674891e374ae7001f56bd67488dd338ae7000007d5af59d221e4666001f5729af67d67488dd7001f56bd67489062b8897001f56bd67374ae2444e7002187d5af488dd364ae700223861f56bd22374ae7001af59d22374ae0340a7002187d5af58522374ae7001f559d22374c72b8227001f56bd6748917374ae7
  | 7, 0, 4 => 0x2127d5af59cdd2b89f7849f5729af59d22374ae8002187d5ca6bd22374ae7001f575daf59d222b8667001f56bd67488dd2b8257002127d5af59cdd2b8227001f56bd67488dd2b8957001f56bd22374c72b8397002027d5af59d22374ae7001f56f1af59d22374ae7002187d5af488dd34cae7001f56bd7d59d22374ae7001af59d22374ae2900d7001f559d22374ae0881b7001af5a167488dd2b80d77d5af59d41488dd2b8428
  | 7, 0, 5 => 0x1f559d22470dd2b8227000007d567488dd088196001f56bd67488fe374ae7001f56bd67488dd334ae7002127d5af59d222b866700000861f56bd222b8666000007e1f56bd67374ae6002127d5af59cdd2b8897001f575daf59d222b8987001f56bdaa59d22374ae7001f5729af59d22374917001f57b5af59d222b8667001f56bd67374ae138477001f56bd67488f8374ae7001f56bd67488dd2c8ae7001f56bd67488dd2b88e7
  | 7, 0, 6 => 0x1f57b5af55d22374ae7002207d5af59d22374ae7001f56bd67488dd2b8767001f56bd67488dd2b80a7001f56bd67488dd2b8567001f56bd674bd22374ae700000849f5729af59cdd6001f5729af59d223744e7001f56bd22470dd2b8397001f56bd67488dd2b8a37001af59d41488dd2b80d7001f56bd67488f0374ae7001f56bd6755922374ae7001f57b56755d22374ae70000083daf59d22374ae6001af59d22424dd2b80d7
  | 7, 0, 7 => 0x1f56bd67488ec374ae7001f559d22374ae0e4227000007d5af59d22400ae6001af6a167488dd2b80d70020b7d5d76bd67488ae70020f7d5af59d22374ae7001f56bd8f59d2231cae7001f56bd67488dd2b8a47001f56bd6859d22374ae70021f849af59d22374ae7001f575d67488dd338ae7001f56bd67488dd2b8977001af60d67488dd2b80d70021f7d5af59d22374797000007d5af60d223749860000087e186bd22374ae6
  | 7, 0, 8 => 0x2047d5af59d222b8667001f56bd67489062b86670000087df575d67488ae6001f56bd6755cdd2b84e7001f559d22374ae27c227001f56bd6a59d22374ae7002127d5af59cdd2b8037001f56bd6748921374ae7001f56bd67374ae1384d7000007d5b86bd67488dd6001f56bd9659d22374ae7001f56bd7f59d22374ae7001af59d51488dd2b80d7000007d5d559d22374ae6001f56bd6754522300ae7001f575daf59d222b8127
  | 7, 0, 9 => 0x1f56bd674b122374ae7002166bd6755d22374ae7001f56bd7a59d22374ae7001f67d5af59d22374ae7000007d567374ae138226001f56bd6752122374ae7000006bd22374ae0340b6001f56bd22374ae27c397001f56bd6748909374ae7001f56bd67374ae1384c7001f56bdac59d22374ae7001f57a5af59d22374ae7001f56bd22374ae0e4227001f57d1af59d22374ae70021f861f56bd22374ae7001f559d22374ae224227
  | 7, 0, 10 => 0x1f56bd67585222b8667000007d5af374ae138396001f56bd67374ce2b84e7001f56bd6755522374ae7002127d5af59cdd2b8667001f56bd6748902374d37001f56bd67488f4374ae7002187d5d76bd67488ae7001f56bd67488dd2b8877001f56bd6750522374ae7001f5729af59d57488dd7001f56bd8f59d22374797001f56bd67488dd310ae7001f56bd22374ae224397001f56bd7159d22374ae7001f5785af59d22374ae7
  | 7, 0, 11 => 0x2187d5af63d22374ae7001d76bd67488dd2b80d7001f56bda859d22374ae7001f56bd6748920374ae7001f575daf59d22300ae700000811af59d22374a46001f56bd67488d32b8667000007d5ca59d223749f6001f56bd67488dd32cae7001f56bd22374ae0340b7001f56bd8359d22374ae7001f56bd6753922374ae7000007d5ca59d22374226002127d5af59cdd2b8987000007d5ea6bd22374ae6000006bd67488dd1e40d6
  | 7, 0, 12 => 0x2126bd67488dd2b80d7001f56bd67488dd1e40d700000861af488dd2b80d6001f56bd67488f5374ae70020b7d5af59d22418ae7001f56bd6754522374ae7001ed6bd67488dd2b80d7001f56bd67488dd340ae7001f56bd6e59d22374ae7001f575daf59d22444ae7000007d5ca6bd22374396001f5729af59d22374ce7001f56bd8659d22374ae7001f56bd67488dd2b86f7001f5729af59d222b8667000007d5af59d40374ae6
  | 7, 0, 13 => 0x1f559d22374ae0882170021282df56bd67374ae7000007d5c36bd67488dd6001f56bd67488dd318ae7001f56bd67489002b89f7001f575daf67d67488ae7001f56bd67544dd300ae7000007d5af488dd2b80b60000082daf59d2234cae6001f56bd8c59d22374ae7002047d5af59d22374a47000007d5af59d222b81b6001f56bd6753d22374ae7001f56bd9f59d09374ae7001f575daf59d222b8797001f5791af59d22374797
  | 7, 0, 14 => 0x1f56bd6756d22374ae7001f56bd67488dd2b8577001f97d5af59d222b8667000007d5af59d22374796002007d5af59d22374ae7001f559d22374ae19822700000862126bd67374ae6001f56bd22374ae0e4347001f56bd67374ae2904e7002187d5e46bd22374ae7001f56bd67488dd2b87f7002187d5af488dd2b80d700213849f56bd67374ae7001f56bd67488dd35cae7002227d5af59d22374ae7001f56d9af59d22374ae7
  | 7, 0, 15 => 0x1f57b5af59d22374ae7001f5729af59d22374a47001f56bd67488e1374ae7001f56bd67488dd2b8727002207d5ca6bd67488dd70020e6bd6748909374ae7001f56bd22374ae198397001f575daf59d22374ae7002077d5af59d22374ae7001f572167488dd2b8a47001f559d22374ae260227001f575daf59d222b89170020b7d5af59d2234cae7001f57916748911374ae7001f56bd67488dd31c797001f56bd67504dd2b8917
  | 7, 1, 0 => 0x2187d5af6b522374ae7002197d5af59d22374ae7001f5745af59d22374ae70021f7d5af59d222b8667001f56bd67488dd2b8007002187d5af488dd31cae7002046bd67488dd2b80d7002127d5af59d22374ae7001f56bd67424dd2b84e7001af59d22418dd2b80d7002217d5d76bd67488ae700000861f56bd22374ae600218849f56bd67374ae7001f56bd22374ae260397001f56bd6757922374ae7001f56bd67488dd370ae7
  | 7, 1, 1 => 0x1f5729af59d22424dd7002127d5af59cdd300ae7001f56bd67488dd2b8857001f56bd67488dd2b8197002126bd674891c374ae7001f56bd674891c374797001f578daf59d22374ae7001f56bd8059d22374ae7001f56bd674c922374ae7001f56bd9359d22374ae700000849f575daf59cae6001f56bd674ed22374ae7001f56bd67488dd2b8387001f575daf59d222b84e7001f56bd67488dd2b8247001f56bd67504dd2b84e7
  | 7, 1, 2 => 0x1f56bd67488dd2b8017001f56bd67544dd2b84e7001f56bd8d59d22374ae7002127d5af59cdd2b8797001f56bd6e59cdd2b84e7001af59d22374d32b80d7001f56bd9659d57374ae7001f56bd67488ae0881b7001f56bda859cdd2b84e7001f5729af59d41488dd7002127d5af59d11374ae70020b7d567488dd2b8227001af59d61488dd2b80d7001f56bd8359cdd2b84e7001f56bd8959d22374ae7002157d5af59d22374ae7
  | 7, 1, 3 => 0x1f56bd6748906374ae7000006bd67488ae1980d6001f5729af6a167488dd7001f56bd67488dd2b8907002127d5af67d67374ae7001f56bd67488dd1e4397001f56bd9848911374ae7001f5729af60d67488dd7001af59d22374ae034097001f5721af59d22374ae7001f56bd8f59d222b8667001ca6bd67488dd2b80d70020b7d5af488dd2b8397002187d5af4891c374ae7001f56bd8159d22374ae7001f56bd6748916374ae7
  | 7, 1, 4 => 0x2127d5af59cdd2b89170021e849f56bd67374ae7001f57b1af59d22374ae7001f56bd67488dd2d4ae7001f56bd67488dd224797001f56bd67488ae198657002187d567488dd2b8227001f56bd67488dd348ae7001f56bd67488dd2b81d7001f56bd67488dd27c797001f5729af59d51488dd7001f575daf59d57488ae7001f5729af59d22374d07001f56bd22374ae0e4377002047d5af59d22374ae7001f56bd67488dd1e4227
  | 7, 1, 5 => 0x2237d5af59d22374ae7001f56bd6758522374ae7001f5791af59d222b8667001f559d22374c02b8227001f56bd67488eb374ae7001f5735af59d22374ae7002187d5af488dd2b8227001f56bd67488ae1980d7000007d5af59d4a488ae6001f56bd6751d22374ae7002187d5af488dd2b8397001f575daf59d2245cae7000007d5af59cdd1e44e6000007d5d759d222b8226001f56bd67488dd2b8787000007d5af59d2240cae6
  | 7, 1, 6 => 0x1f87d5af59d22374ae7001f5705af59d22374ae7001f56bd22374c02b8397002127d5af59cdd2b8a87001f57b5af59cdd2b84e7001f56bd67488dd34cae7000007d5af59d22408dd6002187d5af488dd2b8897001f559d22444dd2b8227001f56bd67488dd2b8327000007d5d76bd222b8396001f575daf59d5c488ae7001f575daf59d22338ae7001f575daf59cdd2b84e7002187d5af488dd2b89f7001f56bd67488dd364ae7
  | 7, 1, 7 => 0x1f56bd674890f374ae7000007d5af59d22418896001f575dca6bd67488dd7001f56bd7459d22374797001f56c9af488dd2b8397001f56bd22444dd2b8397000007d5af60922374ae6001f559d22374ae1e4227002127d5af59cdd2b84e7001f56bd67488dd2b809700000861f56bcdd2b84e6001f5729af59d5b488dd7001f56bd674e522374ae7001f56bd8959d57488ae7001f5729af59d22374ae7001f5709af59d22374ae7
  | 7, 1, 8 => 0x1f56bd9f488dd2b8397001f5779af59d22374ae7002127d5ca6bd67488dd700000861f5729af488dd6001f56bd67488dd2b8457001f56fdaf59d22374ae7000007d5af5f567488dd6001f57b5ca6bd67488dd7001f56bd22374ae1e43970021f6bd67488dd2b80d7001f56bd67488c72b866700000001f575dca59d225001f567d67488dd2b8227001f57bdaf59d22374ae7001f56bd67488ae198617000007d5af59d222b8666
  | 7, 1, 9 => 0x1f56bd674891c2b8667002127d5af59d57374ae7001f56bd67488dd1e4667001f56bd22374ae244397001af59d2237cdd2b80d7001f575daf59d222b8a470000087da859d22374ae6001f97d5af59d22374ae70020f6bd6748911374ae7002047d5af59d22418dd7000007d5af59d223f8dd6001f56bd67488dd2b86c7001f56bd29488dd2b8397001f559d22374ae244227001f56bd67488dd2b86e7001f559d25488dd2b8227
  | 7, 1, 10 => 0x1f56bd67488dd1e4747000007d5af59d222b812600000849f559cdd2b8226001f559d22374ae138227000007d5bc59d22374ae6001f5729af59d22458dd7001f56bd22390dd2b8397000007d5af59cdd2b8036002047d5af59cdd2b84e70020a7d5af59d22374ae7001f77d5af59d22374ae7001f56bd67488dd260797001f56bd67418dd2b84e7001f56bd67488dd2b8887001f575dca59d22374ae7001af63d67488dd2b80d7
  | 7, 1, 11 => 0x20c7d5af59d22374ae7001f575daf59d41488ae7002187d5af488dd2b8987002047d5ca6bd67488dd700000849f56bcdd2b8396001f56bd67488dd314ae7002127d5af59cdd338ae7001f56bd22374ae138397001f5729af59d22418dd7001f56bd67488fb374ae7001f56bd67488dd2f4ae70021a861f56bd22374ae7001f575daf59d22424ae7002187d5af488dd2b86670021f7d5af59d22374ae70021f7d5a859d22374ae7
  | 7, 1, 12 => 0x1f56bd67488ae27c667001f56bd6750122374ae7001f56bd67488dd2b8867001f56bd67374d32b84e7001f56bd67488dd2b89e7001f56bd67488ae198227001e46bd67488dd2b80d7001f56bd67488dd2b8687001f56bd67488dd2b89c7001f56bd9c59d22374ae7001f56bd67488ae198397001f56bd6751122374ae7001f56e1af59d22374797002037d5af59d22374ae7001f56bd67584dd2b84e7001f56bd67488dd2b8427
  | 7, 1, 13 => 0x1f559d57488dd2b8227001f575daf59d51488ae7000007d5af59cae1984e6001f56bd8f59d22374ae7001f56bd67488dd2b88f7001f5729af59d61488dd7001f575daf6a167488ae7001f56bd67488df374ae7001f56bd67488ae2246670020b7d5af59d22374797861f56bd6754522374ae8001f5785af6a167374ae7001f575daf60d67488ae7001f5729af59cdd2b84e7001f56bd67488dd2b81f7001f87d5af59cdd2b84e7
  | 7, 1, 14 => 0x21f7d5d759d22374ae7001b06bd67488dd2b80d70021882df56bd22374ae7001f57a1af59d22374ae7001f56bd67488dd2b8537001af59d22374c72b80d7001f56d1af59d22374ae7001f56bd9a59d22374ae7001f5745af6a167488ae7000006bd67488dd2b80d6001f56bd67374ae138457001f56bd9b59d61374ae7001f5729c26bd67488dd7001f56bd6748900374ae7001f5729af59d22374d37000007d5ed55d22374ae6
  | 7, 1, 15 => 0x1f56bd67488dd2b83b7001f56bd67488dd2b80d7000007d522374ae0e4226001f56bd67488dd2b8077001f559d22374ce2b8227001f56bd8b59d22374ae7000007d5af63d2231cae600218849af59d22374ae7002187d5af59d22374797002127d5af59cdd2b8a47001f57bdca6bd67488dd7001af59d22374ae034087000007d5ca6bd67488666001f56bd67488dd2b8657001f56bd67488dd2b8847001f56bd57488dd2b8397
  | 7, 2, 0 => 0x1f56bd67488bc2b8667001f57b5d76bd67488ae7001f56bd6748911374797001f56bd6748910374ae7002127d5af59d09374ae7001af59d22470dd2b80d7002127d5af6b167374ae7001f56bd67488dd300797001f56f167488dd2b8897001f56bd22374ce2b8397001f559d22374b22b8227001f56bd6748908374ae7001f56bd67488dd2b8307001f5779ca6bd67488dd7000007d5d76bd67488796001f5791af59d22374ae7
  | 7, 2, 1 => 0x1f56bda759d22374ae7001f56bdad59d22374ae7001f56c1af59d22374ae7001f56bd67488dd2b8ad7001f56bd67488dd2b83e7001f573daf59d22374ae7001f56bd67488dd31cae7002187d5af488dd300ae7000007d5af59d41374916001f56bd67488dd2b8617000007d5af59d22374ae6001f5791af59d11374ae7002127d5d76bd67488ae700000861f575daf488ae6002127d5af59d41374ae70021f7d5af59cdd2b84e7
  | 7, 2, 2 => 0x2187d5af488dd2b8797001f559d22374ae290227001f5791af67d67374ae7001f56bd6759122374ae7001af59d22374ae0e40d7001f56bd9859d22374ae7001f56bd67488dd2fcae70020b6bd67488dd34cae7002127d5af6a167374ae7001f56bd67488ae2606670021f7d5ca6bd67488dd7001f56bd67488dd2b81b7002187d5af48911374ae7002127d5af60d67374ae7001f56bd9f59d22374797001f56bd67488dd2b8087
  | 7, 2, 3 => 0x1f56bd674891c374ae7000007d5af59d22374196000007d5af67d09374ae6002187d5af67d22374ae7001f55a967488dd2b8227001af59d22374ae2240d7001f57c5af59d22374ae7001f56bd22374ae290397000007d5af59d3b488dd6001f56bd8f59cdd2b84e7001f5799af59d22374ae7001f56bd67488dd244797001af59d22374ae27c0d7002127d5af59d51374ae7001af59d22374ae0880d7001f56bd6759522374ae7
  | 7, 2, 4 => 0x2047d5d76bd67488ae7001f56bd6750922374ae7002127d5af59cdd35cae700222849f56bd67374ae7001f5729af63d67488dd7001f67d567488dd2b8227001f575daf59d22418ae7001f56bd67488dd2b82a7001f5781af59d22374ae7001f56bd8759d22374ae7001f559d22424dd2b8227001f56bd67488dd330ae7001f56d1af59cdd2b84e7000006bd67374ae1380d6002186bd6758522374ae7001f56bd8e59d22374ae7
  | 7, 2, 5 => 0x1f56bd41488dd2b8397001f5791af59cdd2b84e7001f56bd67374ae1380d700000729af59d223740d6002187d5af488dd2b8aa7001f56bd22424dd2b839700000849f56bd67374796001f56bd67488dd358ae7001f56bd67488dd1e44e70000000218849af374ae50021f7d5ca59d22374ae70020b7d5af59d222b8667001f56bd674d522374ae7001f559d41488dd2b8227002187d5af488dd2b89170021e861f56bd22374ae7
  | 7, 2, 6 => 0x1f56bd83488dd2b8397001f559d51488dd2b822700000862127d5af374ae6002187d5af488dd2b84e7001f56bd67488dd2b89f7001f56bda359d22374ae7001f56bd67488dd2b8157002127d5ed6bd67374ae7001f56bd67488dd2b8227001f56a167488dd2b8227001f575daf59d61488ae7001f56bd67488e7374ae787df56bd67488dd2b8988001f56bd67488dd2b8397001f560d67488dd2b8227002127d5d76bd67374ae7
  | 7, 2, 7 => 0x1f56bd67374c72b84e7001f56bd51488dd2b8397000007d567488ae0881b6001f56bd67488dd2b89d7000007d5af59cdd2b84e6001f56bd7b59d22374ae7002187d5af59d222b8667001fa7d5af59d22374797001f575dca6bd67488ae7001f56bda8488dd2b8397001f5791ca6bd67488dd7001f56bd67488dd2b8897001f5729af59d223740d7001f56bd6752922444ae7001f575daf59d2234cae700000839af59d22374ae6
  | 7, 2, 8 => 0x7d5af488dd2b8016001af59d22374ae2600d7001f5729af59d22374c77001f56bd674f522374ae7000007d567488dd1e4226001f5779d76bd67488ae7001f56bd67489112b8667001f56bd67488dd088197000007d5ca6bd67488dd6001af59d22374ae1980d700000859af59d22374ae6001f56bd67488c02b86670020e7d5af59d22374ae7000007d5c859d22374ae600215849f56bd67374ae7001f56bd6755d22374797
  | 7, 2, 9 => 0x1f56bd67488dd2b8967002167d5af59d22374ae7001f56bd67470dd2b84e7001f56bd6752922374ae7000007d5af488dd1e4396001f56bd67488dd338797001f575d67488dd2b8227002187d5af55d22374ae7000007d5af66d67374ae6001f56bd67488ae1e4667001f56bd6748903374ae7001f56bd7459d22374ae7001f56bd8359d22374987001f56bd6753cdd34cae70021f861af59d22374ae7001f56bd6748907374ae7
  | 7, 2, 10 => 0x1f57b5af488dd2b8397000007d5d759d22338ae6001f5799ca6bd67488dd7001f56bd67500dd2b8a47002127d567488dd2b8227001f575daf488dd2b839700000861f5488dd2b8226001f5741af59d22374ae7001f56bd67488dd2b80e7001f56bd9f59d222b8667001f56bd67488dd2b8037001f56bd67488dd2b8a1700212811f56bd67374ae7001f57b567488dd2b8227001f559d22384dd2b8227002127d5af59d06374ae7
  | 7, 2, 11 => 0x20b6bd67488dd2b80d7001f56bd67488ae1985f7002127d5af59d61374ae7000006bd67374ae0340a6001f56bd67488ae1986370021f7d5d76bd67488ae7001f56bd67488ae244667001f559d22374ae088197002127d5af488dd2b8397001f5755af59d22374ae7001f56bd67488dd2b8217002187d5af488dd338ae7001f5729af59d22470dd7001af59d22374ae0340b7001f56bd67488dd2f0ae7001f56bd67488dd2b8347
  | 7, 2, 12 => 0x1f56bd67374ae27c4e7002127d5ca6bd67374ae7001f56bd674bd22374797001fd7d5af59d22374ae7001f56bd67374ae138227001f56bd67488dd2b8987001f57a9af59d22374ae7002127d5af59cdd34cae7000007d5d772967488dd6001f56bd6739cdd2b84e7001f56bd67374ae138397001f56bd22374ae0e4387001af59d22374b02b80d70021a7d5af59d22374ae7001f56bd67488dd2b8667001f56bd6748906374897
  | 7, 2, 13 => 0x1f56bd67488dd2b86a7001f5729af59d22374157001f5729af59d22374227001f57a9af6a122374ae700000849f56bd672b8666001f5729af59d22374397001f56bd67488ae1984e7001f56bd67488dd290797001f56bd67374ae0340a7001af59d22374ae0340c7001f56bd83488dd2b8987001f56bd67488dd2b8747001f56bd67374ae2244e7001f56bd67488dd1e4767001f56bd674cd22374ae7001f56bd6758d22374ae7
  | 7, 2, 14 => 0x2047d5af488dd2b8397000007d5ca6bd673744e6002187d5af488dd2b8a47001f56bd674fd22374ae7001f56bd22418dd2b83970000075daf59d222b80d6001f56bd67488dd2b80b7001f5729af59d22374897001f559d22374ae0881d7001f56bd6748901374ae7001f56e1af59d22374ae7002047d567488dd2b8227001f5729af59d223749f7001f559d22418dd2b8227002186bd67488dd2b80d7001f575daf63d67488ae7
  | 7, 2, 15 => 0x1f56bd67488dd2b8497001af59d22444dd2b80d7001f56bd22374b52b8397001f559d61488dd2b82270000087e126bd67374ae6001f56bd6750522374797001f56bd67488dd2b8127001f56bd67488dd2c0ae7002137d5af59d22374ae787df56bd67488dd2b89180020b7d5af59d22374ae7000007d5af59cdd2b80a6001af59d22374c02b80d7001f56bd6748909374797001f57a1d76bd67488ae7001f56bd8e488dd34cae7
  | 7, 3, 0 => 0x1f56bd8359d22374797002187d5af48909374ae7001f572967488dd2b8227001f56bd6755d222b8667001f56bd61488dd2b8397000007d5af65967374ae6000007ddf56bd22374ae6001af59d22374ae1e40d7001f5791d76bd67488ae7001f56bd67488dd2b8377001f570daf6a167488dd7001f559d22374d32b8227001f56bd67488dd2b8a77000007d5af59d51300ae6001f575daf59d222b80d7001f56bd67488ae1985c7
  | 7, 3, 1 => 0x1f56bd6759922374ae70021f849f56bd67374ae7001af67d67488dd2b80d7001f56bd67488dd1e46f7002187d5af50522374ae7001f56bd22374d32b8397001f56bd67488dd2b87d7001f56bd67488dd2b8067001f56bdab59d22374ae7001f56bda859d22374797002046bd67488dd2b8a47001f56bd22374ae0e4327001f56bd7d59d57488dd7001f572967488dd2b89f7000007d5b66bd67488ae6001f56bd67488dd2b80c7
  | 7, 3, 2 => 0x7d5af67122374ae6000007d5af488ae198396002187d5af60d22374ae7001f56bd67488ce2b8667001f56bd67374ae1984e7001af59d23488dd2b80d7000007d5d76bd67488ae6001f56bd67488dd2b82d7000007d5e16bd67374ae6001f56bd6750522374917001f56bd6754522374797001f56bd67488dd2b87b7001f5729af488dd2b8397001f56bd67488fc374ae7002187d5af59d22374ae7000007d567488ae198226
  | 7, 3, 3 => 0x1f56bd67489032b8a47000007d5d16bd67488ae6001f56bd6753522374ae7001f56c9af59d22374ae7001f570daf59d22374ae7001f56bd6748911374ae7002187d5af54522374ae7001f56bd6748919374ae7001f56bd6753122374ae7001f56bd67374ae2604e7001f56bd67488dd300ae7002187d5af6a122374ae7002187d5af48920374ae7001f56bd67488dd2b83f7001f575daf59d2231cae7001af59d22374ae2440d7
  | 7, 3, 4 => 0x7d5af59d4f374ae6001f56bd9f59d22374ae7001f575daf59d22374797000007d5af62567488ae6001f57c5d76bd67488ae700000849af59cdd2b80d6001af59d22374ae1380d7001f56bd674891f374ae7001f5729af59d22374987001f56bd9f48909374ae7001f56bd67488dd2b8797001f56bd8f488dd31cae7001f56bd67488fe374ce7001f56bd67488dd2f8ae7002127d5af63d67374ae7001f5729af59d22374667
  | 7, 3, 5 => 0x1f56bd67488dd2b8817002127d5af59d22374797001f56bd82488dd2b8a4700000862126bd22374ae6001f56bd674ed22444dd700000861f56bd22374796001f56bd67488dd344ae7001f77d5af488dd2b83970021f7d567488dd2b8227001f56bd674a522374ae7001f56bd67488dd2e0ae7001f57b5af59d22374797001f56bd9c4891c374ae7001f577daf59d22374ae7001f56bd67488dd1e4727001f575daf59d22470ae7
  | 7, 3, 6 => 0x1f56bd67488dd2b8aa7002187d5d76bd22374ae7001f56bd67488dd2b85f7001f56bd67488dd2b8637001f56bd67374ae1384970021f7d5af488dd2b8397002127d5e46bd67374ae7002127d5af59cdd2b80d7001f56bd67488dd2b89170021e7d5af59d22374ae7001f56bd67488ae290667001f56bd6748d22374ae7001f56bd6749522374ae7001f56bd67488dd2b8a270020b7d5af59cdd2b84e7001f575567488dd34cae7
  | 7, 3, 7 => 0x1f56bd674e122374ae700219861f56bd22374ae7001af59d57488dd2b80d7001f56bd67488dd2b8a87001f575daf59d222b8227001f56bd67488dd2b8477002217d5af59d22374ae7001f56bd7759d22374ae700218849f56bd22374ae7001f575daf59d222b8397001f56bd674f922374ae7001f559d22374ae0881f70020b7d5ca6bd67488dd7001f56bd67488e4374ae7002187d5ed6bd22374ae7000007d5e459d11374ae6
  | 7, 3, 8 => 0x59d22374ae0880d6001f56bd67505222b8667002127d5af59cdd31cae7001f56bd67488dd2b8107001f56bd7159d222b8667001f56bd674b1222b8667001f575daf59d222b8897001f56bd8259d22374ae700000849f56bd67374ae6001f56bd67488dd2b84e7002187d5af59cdd2b84e70000087df572967488dd6001f56bd9459d22374ae7001f56bd67489092b8667001f563d67488dd2b8227001f575daf59d222b89f7
  | 7, 3, 9 => 0x7d5af59d22374156001f56bd67374c02b84e7001f56bd674890637479700000849af59d1c374ae6000007d5d76bd672b84e6001f56bd8f488dd2b8397
  | 8, 0, 0 => 0x7d5af59d22418dd2b9e127d5af59d22374ae7002187d5af488dd2b99f57b5af59d22374ae77d5d76bd67488dd2b9c007d5af59d223747967d5af59d51488dd2b9df56bda859d22374ae77d5af60d67488dd2b9df56bd6750522374ae77d5af59d22424dd2b9df56bd67488dd2b8a47001f56bd22374ae0e59f56bd67488dd338ae7001f559d22374ae0899f56bd6755d22374ae7
  | 8, 0, 1 => 0x7d5af59d22374ae27ddf56bd67488dd2b82277d5af59d22374ae0e5df56bd674891c374ae77d5af59d22374c72b9c007d5af59d22374ae67d5e46bd67488dd2b9df56bd67488dd2b80d7001af59d22374ae0359f56bd8f59d22374ae787df56bd67488dd2b9c007d5af59d222b86667d5ca6bd67488dd2b9df56bd67488dd34cae77d5af59d61488dd2b9e047d5af59d22374ae7
  | 8, 0, 2 => 0x849f56bd67374ae67d5af59d22374ae139df56bd67488dd2b89177d5af67d67488dd2b9df56bd67488dd2b87977d5af59d22444dd2b9df56bd67488dd300ae7001f575daf59d222b9a187d5af59d22374ae782df56bd67488dd2b9df56bd67488dd2b89877d5af59d22374ae199c007d5ca6bd67488dd6001f56bd67374ae1399f56bd67488dd2b8897
  | 9, 0, 0 => 0x7d5af59d22374ae6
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
  | 0, 0 => 0x1c7fe1f0880000ff87c3e1000fff1fffffc003fffffffff000fff1ff007c003fffffffff000fff000fffc000003ffffff
  | 0, 1 => 0x3ffff000fffc0fc000003fff000fffffffffc003ffc000000000000fff0000000003803fe0000fc01e0f0780038e00783dd
  | 0, 2 => 0xfff1c7fe1f08bffc003fffffffff000fe1f08bffc0ff87c3e1fff000fffffffffc00387c3e11c7fff1ff007c71c0007fc01f
  | 0, 3 => 0xfc0000fff00038e0003803fe0e38000e00ff80003f00783c1e0000001e0f0780038e00783dd00000001e0f77ffc003ffffe3
  | 0, 4 => 0x7fff1ff007c01fffc003fff007fff000007fffffffffffffffffff0000003ffc003fffffffff0000000003f00003ffc000
  | 0, 5 => 0xfff1c7fe1f0880ffffc003fff03f1c7000f08bffc0ff87c3e103ffff000fffc0fc0fc0003e11c7fff1ff007c0ffffc003fff
  | 0, 6 => 0xfff00000038e0003803fe0038000e00ff800e0000003fe0000fc01e0f078003f00003c1e000e3801e0f740038e00003dd
  | 0, 7 => 0x1c703f01f0007fffffffffffffff0000000003f03fffffc00003ffffffffffc0fc003ffc00003ffff000fffc0fc000000000
  | 0, 8 => 0xfc01e000780038e00783dd000e3801e0077ffc71ff87c221c7fff1ff007c71c71c784002fff03fe1f0f8471fffc7fc01f
  | 0, 9 => 0x1c7000e00ff8071fffc7fc01f1c70000000000003ffc000000fc0000fff0000700003ffc0001c00001ff0000003f00783c1e
  | 0, 10 => 0xfff007e0100807ffffc7fffff1ff00000000007e00007fffe0fffffffffffffffc000000000e38fffe00ff8071ffffffffff
  | 0, 11 => 0xe38000e000f800000e00783dd000e3801e0f740000e00783c1fff007fe1f08bffc01f87c3e1fff1c7fe1f08bffc0ff87c3e1
  | 0, 12 => 0xffffc01e0f07bffc0ff87c3e1fff0000000000003ffc00000000003f0000003f00003ffc000fc0000e1f00038e0003803fe0
  | 0, 13 => 0x1c01e0f00bffffffffc3ffe38fc0fe00ffbffffff87fffffc0fc0e1ff07bffc0ffffffff00003f1e0f07bffffffffffff
  | 0, 14 => 0xfff000000000071c000000fc0000fff0003f00003f84000e38000e00ff838e0003803c200001c01e0f078003f00783c1e
  | 0, 15 => 0xfffffffe1fffff038e3f843ddfff1c7ffffffc00071c0783ddffffffffffffffff8e00783ddfff1c7fe1f08bffc000000000
  | 1, 0 => 0xe0000000000000000000000000000000003ffc7ffffffe30001ff00000000007e07fbfc3ffffffffff0ff8e38e387bc3d
  | 1, 1 => 0xfffe07e0100f3fff803ffffff000e001e0f0780038000783dd000e000000070000000000000
  | 1, 2 => 0xe000000f7071c71c7843c200000001e0f74000003803fe00000000000f00000000000000
  | 1, 3 => 0xe38000000000000000000000000001e0f0000380007801c03f1c701ef0880000000783dd000000fff0000000000078000
  | 1, 4 => 0xe00000007000071ff87c2200000001e0f74000000000000000e3801e00000038e00003c0000e380000073fff8e3f87c22
  | 1, 5 => 0xfff01e0f740038e00783dd000e3800000000000000783c0000e0001e0070000000078000000e000000f700000000003c0
  | 1, 6 => 0x1c7fff1ff007c003ffc0783dd03ffff01efffc0ffffc003fff000fff01e0f77fff8e3fffffffff000ffffffc003fffffffff
  | 1, 7 => 0x3fff8ff87c3fdfff03fe1f0f840038fc0783ddfffe3fe1f0f8471fffc7fc3df
  | 1, 8 => 0x1e000000000000000000000000000000003800003c1c1c703f01ff004000000783c1e000000e00ff80000000003c00
  | 1, 9 => 0xffffc0e1f0f84003f000000000000000000000000000783c00000e001e000700fc0fc7803e10000001e0f078000003ffc000
  | 1, 10 => 0xf00000380000001c00003fe1f0f84000000783c1e0000000000000003f00780000000fc0000f000003f0000001c
  | 1, 11 => 0xfffffffffc003ffc783c1e000fc01e0f078003f000000000000001e0f00000380078001c0000001e00000003800003c1c
  | 1, 12 => 0x1c7fff1fff07c71fffc7fc01f000fff1e0f0780ffffc783fff03ffff000fffc003ffc783c1effffc0fffffffffc003ffffff
  | 1, 13 => 0xe3801e0f740038e00783dd000e3801e0f74000000003fc0ffffc7fe1f0fbffc71ff87c22000fc71e0f07bffff1ff87c22
  | 1, 14 => 0xe3801e0f740038e00783dd0000001fe0000003f00783fde000fc01e0f078003f00783c1e000fc01e0f0780038e007bfdd
  | 1, 15 => 0xfc01e0f078003fe00783dd000e3801e0f74003fe0000000000fc01fef078003f00783c1e000fc01e0f0780038e07f83dd
  | 2, 0 => 0x3fe07fbfdf000ff81e0f078003fe00783dd000fc01e0f0780038e00783dd0000000000000003fe0783c1e
  | 2, 1 => 0xe00000e00f0038000038003c0e07fffe00007f803fffffffffe00000fff0003800003803fe0e00000e000003800000000000
  | 2, 2 => 0xf0000000000003c0000000000000071c0007fc01f000fffffffffc000003803fe00000000000000000000000000
  | 2, 3 => 0xe38000000f0038e00000003c0e38fff1ff007f8e0000000000e00000e00f0038000038003c0e00000e000000000000003fc0
  | 2, 4 => 0xe3ffff000fffc0ffffc003ffffff000fffffffffc003803fe0e38ffffffffff8e0003803fe0e3800000000038e0003800000
  | 2, 5 => 0xfff1c7fe1ff8bffc003803fe0fff1c7fe1f08bffc0ff87ffe1fff000e00ff83ffc0ff87c3e1e3ffffe00ffff8fc003803fe0
  | 2, 6 => 0xe38000e00ff838e0003803fe0e00e38e1e0f740038e00783dde00000e1e00038e3803803ffce38000e00ff838e0003803fe0
  | 2, 7 => 0xe38e3801e0f778e0000000000e38e38e00ff838e0003803fe0000e3801e0f740038e00783dd000e3800000038e000387bfe0
  | 2, 8 => 0xe38000fe0ff838e0003803fe0e38000e00ff83803f03f83c1e000fc01e0f07b800003f80000e38e38e1efff78e0003803fe0
  | 2, 9 => 0xe38000e00ff838e3f00783c1ee3800000000038e3f03803fe0e38000e00ff80003f00783c1e000fc01e0f078003f00000000
  | 2, 10 => 0xe38ff8ffeffff8e0003803fe0000ff81e0f078003fe00783dde38fc0fe0fffb8e0003f80000
  | 2, 11 => 0xe00000e1e00038000038000000000001fe000000000078000000000001e00000fc000003fff000fffffffffc000003ffc000
  | 2, 12 => 0xfc0000fff0003f00000000000fc0000e000003f00000780000fc000001e0003f03ffc003ffffc00000000003800003f80000
  | 2, 13 => 0xfff03fe1f0f87f1ffffffc01ffc7000fff0003f1fffc7fc01f1c7fff1ff007fffc003fffffffff000fff0003f03fffffffff
  | 2, 14 => 0xfc0e00fff0073f00003ffc000fc0000fff0003ffc71ffffc22fff000fff0003ffc71ff87c22fff03ffff0f87ffc003ffc000
  | 2, 15 => 0xfc0e38fff0003f00003ffc000000e3801e0f740038e00783dd000e380000003f00003ffc3c0fc0000fff0003f00003ffc000
  | 3, 0 => 0xfc00000003f00003fffc00fc0000fff0003f00003ffc000fc0e38fff0f77f00003ffc000fc0e3801e0f77f00000000000
  | 3, 1 => 0xfc0fc0ffff07bf00003ffc000fc0fc01e0f07bf00000000000fc0fc0fff0003f00003ffc000000fc01e0f078003f00783c1e
  | 3, 2 => 0xfc0000fff00038e0003803fe0e38000e00ff80000000000000fc0ff8fffff7ff00003ffc000000ff81e0f078003fe00783dd
  | 3, 3 => 0xff8000fffff83fe0003ffc000ff8000e00ff83fe0003ffc000ff8000e00ff83fe0000000000fc0000fff0003f00003ffc000
  | 3, 4 => 0xff8fc0ffffffbfe0003ffc000ff8000e00ff80003f00783c1eff8e38ffffff7fe0003ffc000ff8000e00ff800038e00783dd
  | 3, 5 => 0xfff00000000000000000000000000000000000000000000000fc000000000038e0000000000000ffffffc000000000000
  | 3, 6 => 0xfff1c7fe1f08bffffff87c3e1fff03fe1f0f8471fffc7fc01f1c7fff1ff007c0ffffc003fff03ffff000fffc003fffffffff
  | 3, 7 => 0xfff0000f00003ffc000000000fff0000000003ffc00001c000fff0000000003ffc000000000fff0000003fffffff87c22
  | 3, 8 => 0xe3801e0f740038e00783dd0000000000f00003fe00783dd000e3801e0f74000000000000000fff01e0000003ffc000000
  | 3, 9 => 0xfff1e00000003ffc000000000fff000f000003ffc000000000fff0000000003ffc0783dd000fff0000070003ffc000000
  | 3, 10 => 0xfff1e0f078003ffc00001c000fff0000000003f00783c1e000fc01e0f078003fe0783c1e000fc01e0f078000000000000
  | 3, 11 => 0xe00fffe000000003ffc7fbfdf000fff1e0f078003ffc0783dd000fff0000000003f00783c1e000e3801e0f74000000000000
  | 3, 12 => 0xe38000e00ff838e3fff87bffde38000e00ff838e3fff803fe0e38fff00000038e0003803fe0e38000e00ff838e0000000000
  | 3, 13 => 0xfc0ffffff0f77f00003ffc000fc0ffffff0003f03ffc000000fc0000fff0003f00003ffc000fc000000000038e3ffff83ffe
  | 3, 14 => 0xffffff000ffffffc003fffffffff0000000003fe3fffffffe0ff8000fff0003fe0003803fe0fc0fffffff07bf00003ffc000
  | 3, 15 => 0xfff0000000003ffc000000000fffe000000073ffc000000000fff0000000003ffc71ff87c22fff03fe1f0f87fffffc7fc01f
  | 4, 0 => 0xfff000000f003ffc000000000fff0000000003fff8e00783ddfffe380000003ffc000078000fff0000000003ffc0000003c0
  | 4, 1 => 0xfff0000000003ffc003800000fff0000000003ffffe07fbfdfffffc01e0f07bffff00000000fff0001e00003ffc000000000
  | 4, 2 => 0xfff000e000003ffc000000000ffffc0fe0fffbffc003f80000fffe38e1efff7ffc003803fe0fff000e000003ffc000000000
  | 4, 3 => 0xffffff0000003ffc003ffffe0fff000fff0003ffc003803fe0fff0000000003ffff03fffc1efffe38fff0f77ffc003ffc000
  | 4, 4 => 0xfffffffff0003ffffff803fe0ffffff1e0f07bfffffc0783dd
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc3cc1608000006e8341a00006db0ab55b0001249bbcccc0004920ab0020000925999dec0002490005590000001998ccc
  | 0, 1 => 0x1b249000dddc06c0000026570006dbeef77b0001b6e225120000492eef2220000927911de40006c04e271300018608b85cc
  | 0, 2 => 0x4920c3dc1e089248001d9acce492000540a00892406e8743a12490006763b349240008502810c34921bb006c30c0004c801b
  | 0, 3 => 0x6c00007762221860927913fe4618000644bb11249b0178bc5e492000562b1789258608f87dd2490002361b75b6c001d52a83
  | 0, 4 => 0x7db60ab006c01edb4001577007924000004db6db6fffffff6db6db999cccdb6c001ddaedf6db000110884db0124bffc888
  | 0, 5 => 0x4b6145540e0880d8d34003566036145000c0889b40b48503a102d26d0005d940b40b40003210c7924132006c07e490002657
  | 0, 6 => 0x24b6d00044818e0925913fe4038249e44ff900e0924003764492b40562f17804ad00003456249a282361f740268a0000755
  | 0, 7 => 0x1450360190005bfedb5ddbfff6ff924110884db92db5dd99a803ffffeeffffc0ff6dbbbea9b03fb6d000dddc0fe490002213
  | 0, 8 => 0x82d801a200689270c08f86dd041c3003a00656586197068021865961ab002861861860400234d03621d0a045152d82ec009
  | 0, 9 => 0x1c7b6df5477dc71f6d86ec01b1c7924110004c4136d82240007c04927ff222070124bffc8881c04921bb002124b60178ac5e
  | 0, 10 => 0x92400780100807ffffc6ef77f1ff924110884c7e1b6c6ef76c7dfdb67ffbb7df7e49044221371cdb66cdbb1071ffffffddff
  | 0, 11 => 0xa28009a040e809240e08f87dd24963823e1f349240e0870381db6007d41a08adb401e8542a19240c7cc1608249007e8341a0
  | 0, 12 => 0xb6d6e44f27936db40fe8743a1b6d0240100806491bfe22512092403f8090482d0124bbfc888b40012a1d02028a0927911fe4
  | 0, 13 => 0x4921c05c0e00afbf6feefc3bbaaad89ba60eeadfedfe8777f7b52b52a1dd35bffc0ffdfefffdb603fd6bb5fadb5bffbfdfed
  | 0, 14 => 0x9247df889448249071e205020d80492fef222360020b704800c30249e44f7930c01071038204921c05e2f179249f0178bc4e
  | 0, 15 => 0xdbfbefdc1fddf626aab704f55fff1c7ff7fbfedb471eadd6fddb67dffeff7bb6d9c70cba5cedb61c7dc1e08b6d8410402002
  | 1, 0 => 0xe0000000000010000880080002000001113ffc7fff77ba39241ff8894481b6c7e1f73b83df7df7dfbe0ef1c71c71eb839
  | 1, 1 => 0x2080000400800000810080924e0782311f1b6f801ddaedf492e00562b1789278008d86dd000e000221170002000000010
  | 1, 2 => 0x2400000100000001040020000208e082261f70e38e38e147c62492082361f74820927911fe42082082041f10820000000200
  | 1, 3 => 0xe38008040000208000000024861823e1f309038408f84dc27655523ec2a89250408f86dd240492eff22209010408f8088
  | 1, 4 => 0x249e20032197492638f345a312498202361b74926080040211240e3823e06208238e08307c4000e3802a157124b8e1522902
  | 1, 5 => 0x249efbabf5ff49278e08f87dd249e380180c449278e08f87dd249e3023e1b749270c08f8299249e282361f749268a08507d5
  | 1, 6 => 0x3cfdb61bb086cd37ef8afc7dd27ff7d23edffc9fedb404377726df7d23e5ff5b6f8e1dfafdf6db820776bb7c927befbfdffd
  | 1, 7 => 0x41000000080000009000010004000004402002db78fe8fc7fdb6d83fa1d0ec6db78fe8fc7fdb6de3fa1d0e84f3fef8efc7df
  | 1, 8 => 0x4804805e22021200000400000000480080000104390118bc5c555276459f11524890158bc5e410249e44f791040901103c44
  | 1, 9 => 0x249fc02944a04003f002010000009000000001241b0178bc4c480e805e231712b52b5788b294924805e2b17920124bfbc888
  | 1, 10 => 0x492b40540f15924bc0048a45e49291bb0d86c924a40158ac5e4929001008049203f01789808410fc04c0f110003f0028945c
  | 1, 11 => 0x492fdbfeff7f924bf6f7afd7e492fc05e2f17924bf00603012492fc05e2f17924be0178ac5e492d805e2a06924bd0158bc5e
  | 1, 12 => 0x5d7ff65fbf17d75f6d86ee01b596ff65ebf1792fffb578bf7f4bfb6d100dddd2dbfb578bd7e6dbfc07f6fb7db6e401ddaedf
  | 1, 13 => 0x659e3823e9f749279e08f97dd649e3867e3f75860921913fc4db6fc7de3f1fb6da71f707832db6fc7de3f1fb6dbf1f707822
  | 1, 14 => 0x6c9e3833e1f74927ae0af87dd6c04907fe2221a6bf21f9bfde69afc05e2f97924bf2178bd5e692fc07e6f3799679e19fbfdd
  | 1, 15 => 0x492fe05e2f178927fe0af97dd249f3823e1f74003fe02211006d2fd07fef379b4bf017cbc5e492fd05eaf179b27ae1ff8fdd
  | 2, 0 => 0x8000008000001b6ffe1ffbfdf6dbff85fafd7db6ffe0efb7df6dbfe05f2f97db6fce0cfa7df6db920110884d24bfe17abd5e
  | 2, 1 => 0xe10240e44f313820823910fc4e07924e44224f801b6fbbddece00492eef2223800927911de4e00000e442203800000000000
  | 2, 2 => 0xc30249c40f5928a09268117e4820249800559238c9264c913b8206dbeef77b2080927911de48202498004482080000000000
  | 2, 3 => 0xe38240440f9138e08208127c4e384920ab88238e0000002200e30249e44f7938a0927911fe4e20249e4466838e0927913fe4
  | 2, 4 => 0xe3fb6d000ddde0fedb6003777efb249f76ffffbec927d53ff7e386dbeefffb38e0927913fe4e38249800cc838e0003912a80
  | 2, 5 => 0xfbe3cffc5ff9bef8d37d13fe6db63cfdc1e48bdf49ff977fe5f7d26de54ff96db49fe8753a1e3fb6de44ffdf8fedb7913ff7
  | 2, 6 => 0xe78249e54ff938e1967933fe4e49e38e7e3f769278e28f87dde40410e7e22238e392799bffce38a49e44ffd38e192799bfec
  | 2, 7 => 0xe79e3823e9f779e6080042211e38e79e4cff938e29a7913fe4a69e79a3e5ff69a78e08f87dd820e7980844839e19679fbfec
  | 2, 8 => 0xeb86c9fe6ffb3ae0927d13fe4e386c9ec4ff93a4bf03f9bcdec92fc0de2f17ba01203f98888e79e79e7efff79e69a7953ff5
  | 2, 9 => 0xebab49f44ffdbaebf0178be5eeba900100884b8e3f27b13fe4e38b49e44ff932cbf2778bd7ecb2fc05e2f17a083f26201120
  | 2, 10 => 0x9004928890002400000000000efbff9ffeffffbeeda7d53ff7cb2ff9deaf5fa9a7fe6af97fdebafc9fe6fffbaeb603f9aa9a
  | 2, 11 => 0xf40492eff2223c0124bb34880fc0492fff222360124b7ac808b40492abf022246d24a2266579006dbeef77b240124bbbc888
  | 2, 12 => 0xfc0492fff2223f0124a664000fc0000f542203f012017c8808fc041033e0223f00924441564fc00001100003e0124bfbc888
  | 2, 13 => 0xb6d4bfa9d0e87f1f6dbffc89bfc7db6fff226ff1f6d86ec01b9c7db69bb006ff6d24bffeedffdb492fffaa6ff01b6fffddec
  | 2, 14 => 0xfc0e92fff3373f0324bffc898fc0692fff3333fd975ffff8aaff6596fffa22b6d975f727822fed4bffff2ea7fb52dbffca89
  | 2, 15 => 0xfc0ebafff2623f032cbffc888b49ebaabf1f76d278e08f87dd900eba8890403f21a6bffcfccfc8492fff2a23f01a6bffc988
  | 3, 0 => 0x900fd28894003f41b4bfffcccfd0492fffa223f01b4bffd888fc9ebafff3f77f272cbffca99fc9e3833e1f77f26080440211
  | 3, 1 => 0xfd2fd2ffff37bf4b64bffe89afd2fc05f2f17bf4a400442012fc0fd2fff6223f0364bffc888d92fd2debf17b64bf0178bc5e
  | 3, 2 => 0xfe0492fff2223ce1b6fb37fe4f38249e44ff92481b6e225120fdbffafffff7ff6f6cbffea9bd92ffadebf57ad27feaafd7dd
  | 3, 3 => 0xff86dbfffffb3fe1b6ffffba8ff86dbfddff93fe124bffea88ff8249f54ff93fe0000442200fe06dbfff77b3f81b6fffd9a8
  | 3, 4 => 0xffafdbffffffbfeb64bffea9affab49f54ffdb6cbf6f7afd7eff9efbffffff7fe72cbffea99ff9a69f54ffd6da7beeafd7fd
  | 3, 5 => 0x924fff8894482493ffe225120924db68890002492db6001120924fe40804002493cf00201009249246663332492490000000
  | 3, 6 => 0xdb69e7dc1e08adb7ffea753a1b6d93fa1d0e8679fffe6ed13b9e7db61bb006e4ffffe22777793fb6d000ddde493fffbbddec
  | 3, 7 => 0xb2cfffa8d5f92cb3ffe225320b24fffa8d4682493ffe2ad57c924fff88944c2493ffe2ad128924fff88955936dbfff727922
  | 3, 8 => 0xb6dfbeabf1f76db7df68f97fdb6db6da145fd6db7ff0af97ddb6df3c23e1f76db6490040211b64fffabf46a2d93ffe265120
  | 3, 9 => 0xda4fffdeb64a3693ffe625120d34fffcc9f5934d3ffe227120d24fffcc96482db7ffeafd7fdb6dfff8bb5df6db7ffe265331
  | 3, 10 => 0xdb6fffdebf5fb6dbffe6af57edb6fff989c4cb6dbfdb7afc5edb6fedde2f5fb6dbff17abd5edb6fe45e2f17b6da490402012
  | 3, 11 => 0xf24fffecd6683ffffffffffffffffffdfbfdfffffffeeff7ffffffff999cccfffff917cbe5fffff3c33e9f7fffe490442213
  | 3, 12 => 0xfbeb6df44ffdbdf7fffbffffdf7db6de54ffd7cf3fffb37fe4f3cfff889cc83cf3fffb37fe4f3cb6de44ff93cf2490002200
  | 3, 13 => 0xfedffffff7ff7fb76dbffca99fe4ffffff66a3f93ffe665120fe4ffffff66a3f936dbffc888fe49241100003efbffffbfffe
  | 3, 14 => 0xfffb6d110dddfffe491ddaedffff924110884fff3fffffffecffcdb6fffaa23ff2db7d53fe4ff6fffffff7fbfdb6dbffe89a
  | 3, 15 => 0xfffb2c1108c4fffe490c52293ffff24132997ffff4904ca21bfffb24110995fffe79f747a33fff93fb1d8ecffff6d86ee21b
  | 4, 0 => 0xfffb64550f95fffed90443213fff924550a84ffffcf0cfa7dfffff3c1188c4ffff4d0cfa29bfffd34118884fffecb0c527d7
  | 4, 1 => 0xfffb6d910cccfffe493d52a93fff924910884ffffff1ffbfdfffffe45f2f97fffff90643213fffda45f2a86ffff690642213
  | 4, 2 => 0xfffdb6fddaa4ffff6da666213ffffedff6fffffff693fdaa9bffff7df7effffffedb7d53ff7fffb6df54eecfffedb6443777
  | 4, 3 => 0xffffff999cccffffffffffffffffffffffeeeffffffff77ff7ffffff999cccfffffdbfffedfffffbefffbf7ffff6dbffea9b
  | 4, 4 => 0xfffffffffeeeffffffff77ff7ffffffdfbfdfffffffeeff7ff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 548 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_528 : ∀ i, 528 ≤ i → i < 548 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 20 528 = true)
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
private theorem wjoin_0_96 : ∀ i, 0 ≤ i → i < 96 → wireDOK i = true := range_split wjoin_0_48 wjoin_48_96
private theorem wjoin_96_192 : ∀ i, 96 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_96_144 wjoin_144_192
private theorem wjoin_192_288 : ∀ i, 192 ≤ i → i < 288 → wireDOK i = true := range_split wjoin_192_240 wjoin_240_288
private theorem wjoin_288_384 : ∀ i, 288 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_288_336 wjoin_336_384
private theorem wjoin_384_480 : ∀ i, 384 ≤ i → i < 480 → wireDOK i = true := range_split wjoin_384_432 wjoin_432_480
private theorem wjoin_480_548 : ∀ i, 480 ≤ i → i < 548 → wireDOK i = true := range_split wjoin_480_528 wcheck_528
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_548 : ∀ i, 384 ≤ i → i < 548 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_548
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_0_548 : ∀ i, 0 ≤ i → i < 548 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_548
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 548 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_548 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 548 then wireAt i else 0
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
private theorem z5_c11 : span (Z 5) 9 352 = true := by decide +kernel
private theorem z5_b11 : ∀ i, 352 ≤ i → i < 361 → Z 5 i = true := span_ok z5_c11
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 5 i = true := range_split z5_b4 z5_b5
private theorem z5_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 5 i = true := range_split z5_b6 z5_b7
private theorem z5_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 5 i = true := range_split z5_b8 z5_b9
private theorem z5_m0_5 : ∀ i, 320 ≤ i → i < 361 → Z 5 i = true := range_split z5_b10 z5_b11
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 5 i = true := range_split z5_m0_2 z5_m0_3
private theorem z5_m1_2 : ∀ i, 256 ≤ i → i < 361 → Z 5 i = true := range_split z5_m0_4 z5_m0_5
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5_m3_0 : ∀ i, 0 ≤ i → i < 361 → Z 5 i = true := range_split z5_m2_0 z5_m1_2
private theorem z5 : ∀ i, 0 ≤ i → i < 361 → Z 5 i = true := z5_m3_0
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
private theorem z6_c44 : span (Z 6) 15 1408 = true := by decide +kernel
private theorem z6_b44 : ∀ i, 1408 ≤ i → i < 1423 → Z 6 i = true := span_ok z6_c44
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
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 6 i = true := range_split z6_m1_8 z6_m1_9
private theorem z6_m2_5 : ∀ i, 1280 ≤ i → i < 1423 → Z 6 i = true := range_split z6_m1_10 z6_b44
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m3_2 : ∀ i, 1024 ≤ i → i < 1423 → Z 6 i = true := range_split z6_m2_4 z6_m2_5
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 1423 → Z 6 i = true := range_split z6_m4_0 z6_m3_2
private theorem z6 : ∀ i, 0 ≤ i → i < 1423 → Z 6 i = true := z6_m5_0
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
private theorem z7_c28 : span (Z 7) 22 896 = true := by decide +kernel
private theorem z7_b28 : ∀ i, 896 ≤ i → i < 918 → Z 7 i = true := span_ok z7_c28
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
private theorem z7_m2_3 : ∀ i, 768 ≤ i → i < 918 → Z 7 i = true := range_split z7_m1_6 z7_b28
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 918 → Z 7 i = true := range_split z7_m2_2 z7_m2_3
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 918 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7 : ∀ i, 0 ≤ i → i < 918 → Z 7 i = true := z7_m4_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446725308996446336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446725308996446336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446725308996446336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [2, 14]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [6, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374588667055106176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340282366920938463463374588667055106176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374588667055106176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374588667055106176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_112350__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340282366920938463463374588667055106176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y false) ≠ renamed (Fin.snoc y' false) :=
    ⟨fun i => (7 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_112350__k11.GateElim.gate_elim 6 renamed false u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y false)) = (fun x : Fin 6 → Bool => (18446725308996446336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z false) = (fun x : Fin 6 → Bool => (18446725308996446336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_112350__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_112350__k11

theorem PEqualNP.Outside.V_meta_112350__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374588667055106176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374588667055106176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_112350__k11.Seven.upper, PEqualNP.Outside.V_meta_112350__k11.Seven.lower⟩
