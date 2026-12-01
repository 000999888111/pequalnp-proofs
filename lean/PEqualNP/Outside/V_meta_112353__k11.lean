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

namespace PEqualNP.Outside.V_meta_112353__k11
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
def goal_63 : Nat := 0xfffffffcffa8c080fffffffcffa8c080fffffffcffa8c080fffffffcffa8c080
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(2, 34), (3, 7), (3, 19), (3, 35), (4, 36), (5, 7), (5, 21), (5, 37), (6, 7), (6, 14), (6, 38), (8, 24), (8, 40), (9, 25), (9, 41), (10, 14), (10, 26), (10, 42), (11, 15), (11, 27), (11, 43), (12, 14), (12, 28), (12, 44), (13, 15), (13, 29), (13, 45), (16, 24), (16, 48), (17, 19), (17, 21), (17, 25), (17, 49), (18, 19), (18, 26), (18, 50), (20, 21), (20, 28), (20, 52), (22, 23), (22, 30), (22, 54), (32, 34), (32, 36), (32, 40), (32, 48), (33, 35), (33, 37), (33, 41), (33, 49)]
def r1sG : List Nat := [2, 3, 3, 3, 4, 5, 5, 5, 6, 6, 6, 8, 8, 9, 9, 10, 10, 10, 11, 11, 11, 12, 12, 12, 13, 13, 13, 16, 16, 17, 17, 17, 17, 18, 18, 18, 20, 20, 20, 22, 22, 22, 32, 32, 32, 32, 33, 33, 33, 33]
def r2sG : List Nat := [34, 7, 19, 35, 36, 7, 21, 37, 7, 14, 38, 24, 40, 25, 41, 14, 26, 42, 15, 27, 43, 14, 28, 44, 15, 29, 45, 24, 48, 19, 21, 25, 49, 19, 26, 50, 21, 28, 52, 23, 30, 54, 34, 36, 40, 48, 35, 37, 41, 49]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [36331415154728, 14366851401493, 36378591569954, 24331276202018, 36339905465892, 24237056733208, 36357118629168, 18739161339923, 12236733290536, 18748088266759, 14367222409235, 14388696719879, 24331210463280, 12236650189602, 36340089622056, 12151017513479, 36378559778340, 24331276329508, 12168198369304, 12150748943623, 18739499115029, 24331175536688]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 2
  | 4 => 8
  | 5 => 175
  | 6 => 1099
  | 7 => 847
  | 8 => 45
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc9c820d1452c588e
  | 4, 0 => 0xeeb9354ae1999e92d92fe438cfeb38bca8ea18556f72bb8f6c38ba8e4b4f7079
  | 5, 0 => 0x5ac9184b5a6a6e3759916b345927943b586fe4b057bccbeb56dabce756a8af565673f679515079bc4f29cdb14c02b58c4abd08af49da0cbf4981dce548ea7d8246c1857d468768b5465138414563cc51429f2d2040acdd033e400e993cae9b063c5cbf843c4816533c3c27ee3b10366f3ac2b51d39c73dac389811ca36522a833420319731b4b3293117db2530c372fd2e34c3e22990513e27d7402125961f052335fa6622ebc4102168d34e210111c11fcacef91fc31d6c1f44884e1f139f521d087cb21ce8b45e1690885e15e68d4715134c6d148473b9141af91412b6d5f21077f2940fdbf8460a9dda21092e632c0524cb04030086590208b0e300da57b7
  | 5, 1 => 0xbe72e73fb7d063b9b53161eeb3bdf815b0b68054af500badac1a0a43ab732be0a9f1d607a905a175a8b10c79a86dd56ea84ab352a83c8ee5a54c519fa40358dca3ad9f94a17320a39f50d3879ef247fc99a7feb2959e77b59463d008914f40749129cf0790ec5ca58fc42c858bcc6c4d87df3d2b8746b8c2869a8cae854f4d4b828600cd81d4a82a81b2bff37e3a57fd7e0612dc7c7b6bcc77abfcaf7659f05b758cd47e744515087071f5b470101ca86e4d4a246baec62b6b6f55f46b56f85e6aed12a56a83b784688afa596563dbfd654c635d6456e868626b8b4b62531cc860b0e5545fd9e9c25e56b7345e4d8cfe5e176db75ce551e85c1f82d85c12110e
  | 5, 2 => 0xff80c455ff3a8b08fcbe428af99e8fbaf94a855bf8cd5e07f7be460bf4dc4d35f41171cef389d715f2f2f485f2f2dc26ef900c94ec558534e789326ce727e803e1528627dd57dc09dca2ee36db043010d8c458cbd80b27c4d769ce4bd661fbd9d2bad0b0d25784efcf4a3c5ccaf38a42caed0084c8c74b52c8376036c68757cdc52d313cc50eb80fc4c4d3b2c45106bcc3f81689c3158424c2ec782cc27b85e6c1c6d95ec0e147c6c0584e7abff4229bbfe6957fbf4e2f4abf0a6e37
  | 6, 0 => 0xdd920b80d8980780d645c5f0d5989820ce0e7820cb26ec30c8aade10c4e1af20c3031440bed97cd0bce859c0b38ebe60a25592709d1bac309c5901d095cae8a095078aa094735c209447f510900ea4a08df58de088fc13e08896db0087edc3e087643a0087600ac084de90c07e8fdfb07317183072c6d1f07192a6806fc084b06ac1f1606aa428206a973f705d132ca05a0c98104acf974045dd3cc045a31c50438a78004250de50413870c04031eb703c84656036aca9903521989033d4fa7032c26c1032bb4cc031cc44e0282d72b0276de4e02620266025e5084021bc78501d1a7a201cfc98501bb3481015e878b0135d8f100d2cec20050fb93001d606f
  | 6, 1 => 0x1c1389a81ac90d1a1a001828198e54c219801457195d11de195ba19d18f7901a18a570001801d73117a4fc3a177c84401768039c1766b2a617616bc017239c5216f2b71316e7c4d316c82cb91692fa0816827204166f4b441642b0ca15f978b815c7d8c515b3558a159fa24f15996de6157454381501900414f3618c14b67c2e1458838f1456a98c144353ac1426d7f9141710ed13fc7eea13b41c35130cc59b12e45208128d22c3127eb1de125b452f12529928123d7664123aa320120adf7411e323be11647fb010db8f9d108d6dfb107ccc2b10583fa80ffcef120fcd11680f6adb3d0f3e842d0f1d4f220e7799c10e62efad0e38b01a0e35ce700de3c6b8
  | 6, 2 => 0x2ba593ef2b2d316e2affde8e2add4adb2abb43152a5da1ce2a348fdd2a10d2a929faa0ef29e98c4a29e31703293ab39028a600a22875243727c4bb1a27bc766a271c0af926d5b184266c06c0264d853d25939c47254d6443252f14f32512cf27249364ce2418bf8f241148c5240b145c23e1773223c362392391042423844d182375690e233463e322ed074d227d76022251ff6822094a8b220256a921ad4121215bed4a20ee334f209e212c208757682079e9312012dee12001fb171ffca32d1ff5872e1faaa9621f5043851f1208151f01a0ae1eac8e6b1ea40c521e647e261e2b10ba1de9dcf51ddb27851d9b67cf1d6ac6a41d5b138f1c3eb0fa1c37c981
  | 6, 3 => 0x38167ae6380a297437f3088337866f11377f6bda37334e0e372947ae370d76eb36c989cd36ba137536b918a336a75b37367ff6ad3649c6393635d497363250b43626a5f935bd609135aee4e535a90238355c5a49353ea5f834dd53e134477e94343038db33bb8756339ae0f83334e2be333277b333292e07331d4d4f325dd8cc321213ce31fe0d0531f93b9e31f109a731eea581316ac3603144511730cf848730cbe07c30a56afb309c702a30843acc306914e63058c0652fc6aae72f53ef9a2f3c85fe2f0d146e2f085c782ec5bb312e672da42e61a2d32e5ce8c32e34c3e22e1f77a52e1e3c662d7c113b2d15b2c82c6fcbe02c1706cb2bdc6d1a2bce28e1
  | 6, 4 => 0x490a157348dc2ce34866a60f4828e075481eb311481a46ba47abf32c476695b3472f484046d93eaa466710ac4661748a45ecefed45b3bc37459636134569841e455665ca452dd6fb4471ded44444bb3743ea441b43ce69ec43a44fc6430b758941f6af724195fe36417e354b4158260c411f391140ddfb0e40998d924069bbff3fa6ae2d3f6dc2573f4d2ac13f349da03f2cff073eb96c723e5889e93e42ad463e2197f13e1787fc3d192f863d0964093c9b23ae3c998df33b8a72603b819cd73b492c063b4051343b1828e53ae911df3ae7d0a73a7849183a0d2d5f39d94ba6397c2e233974e3e639631514389d09c43882791f387ed2f3383c03dd381b1671
  | 6, 5 => 0x54d6aa0e54d31b00549a0f155485cacc5448f6175415a57f53d9e84553b65d9b52e5fe1d52d83cd952c2bfe952aeeac65295d8ff525ae40e51fdf42c51d9883e51c8501851c3ae415170c5345149c4d650f19bae50d6f14a50a658f4504f3d4b4ffd24aa4fb1818e4fa8ae874fa780704f5a5bb44f4d4ca74f4337e44f3fb9f84f10a9f74f0644884ed554144e93893b4e2f67324e11a42f4dddbd3a4d9404604d701e354d5425494d4ed8184ce105324ccff76b4c41a5474c18075c4c02b58c4bb914fa4b95593b4b86fea84b6a24814b558ce54affe19c4aef72714ae52d904acb6c634a87337e4a7193ec4a4e7fcd4981dce5497971f74974297e492dcb0d
  | 6, 6 => 0x6403955063a95cdc639c07b163767e4c6361f67662d7517862d04245627534ba6200a49d61f1c8eb615ffae861313ef85ff654bb5ff46bb55fce5da45fbd69ea5fb4ab965f83559f5f634dc05f5e014b5ee1a3815ec0e3c15e4e28745df0df425dc0b3195d0ada5e5d06d9565cdc115b5c1c1f025bf7c11e5bbfac375b8cab0a5b6021595b419de15abdb0d15a9fccc95a73293c59d783b55979cd845948ee2a5948d5da59417320592ec8b7592e0344592bda1e5918e547591381dd581edb6c57e4acff578abe42577015745756148756b8adc2569dbf215694a4925672e7af56301aa3561c13c355d024dc55b4877655a561a6557ba261556673e8550abdec
  | 6, 7 => 0x72e4e7ad72a45890727e8ec57270a650722597be7206a3bd715b5fcd70e8ab197094df4c705b80cb6fe995066fe3e2c56f8047b06e9c42ba6e67fb316e0726606d8ea1006d07e3fc6c73f9c46c6352d66c02236f6be2a0816b9577d26b8e682c6b56f85e6b50fa1b6b33bd4b6aed17256ae811116a937e0a6a83b78469e439ed699eb8cf692ce4c4690ea34068fc125968f336c768d60ea468d3848068d3460768719e196846f5ca681424566811c81567ade17b679aee0e6710b3c06704624e66f62a33662d86e865c3b99765a6801c658562766581a161657d22846564cbee654c635d652113216518378f64e4416864cf1649649790ec648dba3964678459
  | 6, 8 => 0x82e5648582b5cbb5828937018215202f81f8d22381e036f781831c8581403e3e8115ff0681029ce3808bda1d8082700e802683fb7fe42b567fd69ac67fb6138e7f8677f87f432cc57de4a6ad7dc26e057d36d36a7d24f7ed7d2293997ca64ce07c696c817bff61387beb928d7bbcc2a87b49288e7b4643357ae098ff7ad66d417a74ad4e7a33a75f7a2ddffc79fd4a7279cbbf4879baccb2798b4acb78eaae9c788e6d497875334a7801950377c9e2ae7730f7cf77117db976ed538b76e3448f76bfe6e57692163976836e8b766b6d2c760d33a875f1962675efec3075c9bd8f75b70d84755bad6475441889750ac3d8750a9f4874fb71a5737be103736e9081
  | 6, 9 => 0x919d30bc9193c3f39183b672913376dd90fadd7790b746cc9075958f9008da148f4978448f42f14c8ee7445a8ebfe1518e24b6c48e124cfe8e03bf888dc0ea388d7d9de38cce3aa18cc53a928c22ca0a8bf354c18bcca44d8b7d14a98b70a3758b6eadde8b67f2148b0dc3298b0d9f6e8af03ffe8a90f3578a40c1ba8a27aab289e2b31789b7e9ab89867d5288a54dd58847cad287bb583487b7621e87b2772887a215718799548b87613c02875f9e6c875c9fc486ee53f285f987dc85e4d3c685a6dfa285a0a7a9859ba3a585972e5d859703a08587a68e8583242f855bc94d85164c9d84bd147584a4658f8427d92283da7b5d83cd53da8398f88d833ea177
  | 6, 10 => 0xa32b6c76a2f7c798a2ef7a07a2845312a252df2ba243994ca19e916aa188d53da116c3ada0e6f21aa07a0ca7a05598a7a04686a9a02430be9fd456449f90bdbe9f5d440c9f259a8b9e7a808a9e687bc49d2edf449cb22c9e9c88d9da9c64f7779c3e1d799be5e6819b5d5b049afc5c499ad9ef359aafbc649a91fdfd9a6137be99e249eb9970388c996f2f4d9941429c993d5a91990f3f66984507759838bfd697eb23e5979dde0e973574c89728d2d0969ade58967d50c8962ced2c9569885d952d84f8949861fc945f04c8945ed8439426f9e094110009938889679387f31392f8097f92e3794a92e0ef929294944c923b4d4391e3f23191d1ef2c91d02bb9
  | 6, 11 => 0xb13bb3ffb111525ab1072594b0c28d96b0b208f8b04949e8b01037e0aff18c23afd20aa8afbff875af8d2de0af5121a9aef42069ae8911e5add15b64ada1eb12ad832244ad5e3b4dad41bf5ead3d4463acf202e9acdd9c1bacad506cac9ed1a0ac7be725ac662ce7ac3dd80eac37cd3baba6a522aba085baab96558dab6263abab32ee62aabbbd70aab6fb82aa9e0b5faa4d5ccaaa362f84aa0ff801aa037cc0a9f65c2ca9f38682a9c063baa9ad3a8ba829e5e6a791a954a7876473a76625afa7402b2ea719dc19a6f02346a6dedfa7a6d91a4fa6d4637fa6ba2feda6a9c46ca6821a40a6402e78a5e78c65a52d92a2a42185e1a3e19919a38efe62a34c049a
  | 6, 12 => 0xc290f99bc26fd132c183ea12c155cd02c10baab8c0d262bac0ca83e9c07d2ccfc003e921bfb2f74dbf818b26bf2582a5bf176b9dbee49a65be93ffcebe934fb4be4b7f02be43b11ebdc05edfbd9f0e1dbd9f050dbcfc5e97bceda041bcbad3a3bca2df68bc811ed7bbdb6806bb4d7fabbb1d02e4baed8d9bbae1668cba7213bfba0da37eba07fc03b9e5d7d3b932a6a5b9111ea7b8d98466b8b723fbb8749894b7ed4b8fb7d870d8b784a116b74203acb6043ba0b5a988f9b587f407b512daa8b4ff49ecb4f3c0b6b4b5fce6b4124c57b3bdf815b33b6ccfb336c582b32c20e1b2e55436b2d771ebb2ac420db24e74b2b23e9c82b1acf4cfb19242abb18b9d34
  | 6, 13 => 0xd18fb7f8d18e0e53d17c0583d15bca1bd1370472d1348cf6d123383dd0fec72ed069b8bfd046bf35d0157797cf468f73cf3c2a5fceff9216ceab2127cea0ddaecdfd96b0cdbf8c0bcd573a87cd4d26edcd013eefccb3ebd4cc9b7c2ecc679555cc5fb16fcc3a7a0ecc29e880cc22c925cb6d6a53cb269dc3cade585dcac23e59cac03323ca6c4c67ca3d6618c9dda500c9d7e03fc975c925c90bced1c8f46d55c8d6c0e0c89eb40dc861adecc828ca87c7f0881dc7b194f6c7af3e81c73f404fc7261422c71c2625c709aed7c6e0ea3bc65e3ff9c606effbc5ed4184c5cbebe2c5938cacc58c8e4ac444b9b7c4300942c396b020c34afc7cc2f26ad5c2cf8e29
  | 6, 14 => 0xdf0a453fdeba314fde4c9931de279771ddb835e9dd7c1569dd2e1100dcde9eaedc8c2deedc68c8a8dc404a56dc3bf838dc331ca6dbfd7f9cdb578244dacbf5ebda85435ada7cb18ada7b5f73da45ffc3d99b76ead9984439d930685ed8f6c28dd8af0c8ed8997d34d88dc970d84718c9d833f3e3d8323b7ed801cf71d7ecf578d7eb5f71d7b1e63cd7a547b1d794942dd778a424d775e161d775d268d732f190d6e942bbd634439fd62dfe99d60d5102d5c70b38d5becfc7d572b98dd5620d4dd5218509d46c1991d41250c8d3ca4879d3c3ff33d3b30d2cd3988779d3218eabd2ed4bbbd2a19f05d28779c3d27b0670d2594467d2534c70d21c960ad1d895e8
  | 6, 15 => 0xee8e859cee862914ee1892baee086729ecba97b9ec993de7ec4aa67cebf69771ebedbbdfebc46f2ceb6d7619eb698929eb60b92eeb4d3352ea04092de9ffccc4e9ff0eade8ee5800e7879311e754bd06e731a210e6dc491ce6ae5d5de6a54f96e6a3e1f4e68f825fe689cb6ce6742d63e66b488ee66b32cee5d8ff68e598f35be546899ce50bb6ebe5004e88e4c5bc9de4aedbe5e447bd72e4162ea8e3433d8ae33301d0e3120e08e25fbd7fe24f79efe235a5a9e21c3aa4e1fe0030e1933521e190c29ee16d968be148ad8ce1091038e0c609b9e077b685e0580566e0506808e047c9dbe03b2f70e0055f76e0015e6edfb2d70adf7d60e7df580298df31e557
  | 6, 16 => 0xfe1b79eefdf889b6fdd331f3fdd2ea63fdd0f259fcf7cf8afccb5bb4fc9d3e49fc606629fc194883fb46d7f9fb42761cfb242862fb0411dcfab00132fa4e3850fa407ab6f9ba6bfdf964ae18f8e35ce1f8ce71c0f8c43d05f8c23d90f88a61d5f83a78a0f821d21ff7759eb3f73066ddf719df12f6f17fddf6e38bbaf679dd7af6561caff5b8ad2bf55a79e4f5170febf50128d5f4e73e58f496cb4af48d1ed8f428106bf38dfe05f32330cff3003d3bf2ef1263f2b153edf261284cf22bff2af1ef3ec7f16f0b5cf118a607f0f24b23f0c74ca8f0a2f59bf037184ef0026914efeea7d8efeca372efde14fdefbc91e9ef924ed6ef84a77def52b502eec1b166
  | 6, 17 => 0xffbed04cff995fd2ff982a3aff6cf4caff63f199ff62afe9febdea76febcfa88fe63e236fe4d1b39fe40c84d
  | 7, 0 => 0x123d766411f189ee11cf33d111ce637311bc967a1162bb26110e5d161109cf3b10ba07d310a735d6108d6dfb107e9cd91073d4a3106456270f1d4f220ee46b7e0eaedc2b0e7799c10e6bec110e239eb20df434990df083a20cfc97570cb26ec30c6db15d0c5108db0c1f0e000bbdcae60b8506bb0ab417a50a4423ee0a37662809559fcd092efea2090f95ba089f33cb086460ee07fa652907ca88f70758a4b0072cc77206fc084b06edc88306ac1f16068b880005fd5b980580a2f704d5ab2904b5c5ac04971f27048961b6041f65f1040f9ee503b6595c027df79d024753ff021bc78501f2afb10143c50100fce9f100d2cec200bf5a2e00a9b6ee00276699
  | 7, 1 => 0x269d98d625f1c52f25a0b522255e3d8d2527789824fc49b024de89592458c7552452cdc42427675d241d4e53241544ca241148c523e177322388da5b233e2fb223068a01228477082264100421bdd8fa21bd913e216e0155216351582151742e20c46e742061d50f20426ff6203d2ca4203c839220349f492012dee11fe5ed231fd30aa21fce3c3a1face0891e268b4a1dc4750a1d96888e1cbeb3591c4d369a1babc2941b75ba961b27ec1c1abf489a1ab8ea191a8c5d501a44c5b718fbccf41872376216beacff16be2ba416a993be1660a9ab15ecfb5014ba5037148099ea145da40e13d2224a13b45aae137a88fd1318f67212718a341252c7fe12518a1a
  | 7, 2 => 0x3726a6e33702131136e93c0f3626a5f935ee7aef35a0434c35847f2a3542839335092c4e33cfe40333c0338b33ab47e9337bd49d32fa1c9832dbd398328c7aad3237c45431fb38f831d4a15631b123d5317830773155c7bc30cbe07c30ad98653058c065302f7f702ff722cb2f7ab1342e672da42e5ce8c32da2f9af2d6758192d15b2c82cec9af42c7a8afd2be958a62b832bec2b60b1d12b5a38e42b3059cf2addca162ada44522ac462452aac4f872a9081922a7002102a0b016e29a703d029999734293ab39028f9ea3a28d748e828b66c2d28a752cd2844556e27f476ae27bd9fd727bc766a27a2dd1227935e962783a8672777f9d2271c0af926e9630d
  | 7, 3 => 0x4926913c490ff18948f3301948a738e648509f2348476cbe47cd49bb47b89e9c479702754769b00847262b3a46e268c946aad186468a39f0467a579345ecefed45dd32774569841e455ae285453eb0fa45315ed0443626984421c37643839dd5437ad2c44318d0d442d74538425f623e41f7bc0441d1bbf6416bc30e40cf7f42405b27603fe5749c3faa0f863f904bf93f594dd23f3fdaf63f08f0b43e3740d13e325e973e1787fc3e0563833df6bcbe3dc3e2e03d96b8da3d4cb3413c87552c3bca0a203bb48dc83b4b41b53b2f7a493b2b78583ae7d0a73aca590b3ab4eac63a8189a338f8099238ed936338a530ae3882791f3800e7bd37f376e33728610b
  | 7, 4 => 0x5df407db5d1606c25cf912485c9d32895c89eaf45c64ad2c5c5f41475c5e339a5c49674a5bfab1675b419de15acdc93c5ac0007d5aa9db335a9fccc95a2630c3592ec8b758f343c758c48c98589acb7d584e7c465795b1c456e5014556d2657456b6aa0b56a42bcf566162e9561c13c355e5e1475597d1b05547b9d854ebfe0954d31b0053d9c15753cb1d3b53c9293d5283cb5c51f3fa1b51940cc75153fc53513ad29951362ac950ce331750c8629350b4682e507949fc505828d05040efe95004196a4fed32064eaf84f14e2b8c134e0075444cf333df4ce293504c7f67984c2c42b44c06b8254afeec724a3abaf449f6935349f314bd49d7509b49a63be6
  | 7, 5 => 0x71dc8eb771c04099717442d67147ddb0709395f4704d82d86fbc80dc6f5bd5f76f2c12466f1dcb1d6efccbdb6e67fb316d2c97716c1b06786bd916aa6b528ff76b51130e6a7a24be6a154a566a108697698ccbd569312ed568d38480673363ea672bcafc6710b3c06645b3a5662d86e865fdd91265ea6b2765d4c13e65cf800f65b1cc9d65440bea64de2bae648dba396424cfef6403955063e804d862ec02f962c48a1a626b4c7a6222d9da61e3275261ae9954617cb57a613ba4616104fc9760f571d2608d6d446059882c6058469f60507374603a407f600317915fa7d13f5f8f9c1d5f634dc05ee98ae25ec0e3c15ea5d7675e98b8775e4e28745e099f4d
  | 7, 6 => 0x85164c9d850f19b084b43a9184a986b684941f5884113e8c8402cd1183cd53da83b40fc9831d3b798285997581e036f781c9af7b81752d298115ff06804e352d800c08e37ed86a567ec4ae837e584d187e0276857df19bd27d7db69f7d483bb77ced3f907ce1ccf97cd795267c8343cb7c70acdb7c4e6ee57c30160c7c12c6ab7bbdec157bbcc2a87ba446cd7b3afd9f7b301d977ae1cc027a3f5b7a7a3e34e079a3ccf5793b92217925775678f7d80b78ed8fab78e5caf77825282078247a4177c869c377a4d5ec7733446677161f9976d6d9ae75a50a60758f9198755bad64753e177d73cc3af873c9d6b47333f1ae7306f3a57220167d720dae2772029707
  | 7, 7 => 0x9ab8b7ce9a6b20e899eeea2499e249eb99cf20bc99a208f7997ef51b9949cbf999330d2b98c0fff4983672d6978f8c23977d3d9c9716e5d696dc2e2596d76d9f96a2744c95fd810195267c5e94f982ed94f7acee94f0857b94c9b8e9945f04c893d864889387f3139306df01922d4f2d9224dfdb90fadd7790d6153c904ea41b9014d366900c538b8fdbfeaa8f8d1c798f2ae6e28ee8e5178dc45a808d69d10f8cd412cf8ca504ad8c2ce74c8c2983ba8b5ee6068b5e8acf8af4ea4189b7e9ab899b077d898ed1d7896d46be89404f1a88a54dd5884a1a7e879233e5871cce66868fea9e865812738654e00085a4aeb38583242f856bdd258533794e851cbea0
  | 7, 8 => 0xad78ba00acfc9db3acfa5fb3ac724a76abf8c158abd1ce00abadfb45aba085baaaca9169aab824efaab6fb82aaa2ac27a9578f43a9399454a9219e7ba835d4b7a7e72ad3a77d2f0ea5e78c65a5bbe715a547fd17a52eefeda4ce7f55a49b422ba45ad57fa33b3f73a2c412e4a28dee75a264a4c8a2421a9da228bd1ea223f2b0a1e0e7dda19e916aa1537116a13c7f5ea137a000a0ca0feca05598a79fa82ea49f6e672d9f58456f9f4d40e79f47bbb29e7a808a9e0dbd169e0905099e0448249dcdfd5f9dc9e95c9d60278a9d3c54cf9cd679fa9cc9eb919cb62c479c88d9da9c467e799c172ec79b3cffd59b13b0519afd85b69afc5c499acb4d9c9ac7edde
  | 7, 9 => 0xc32c5e84c3210f03c300d66fc2605d6dc216fef1c200fca8c1e72d5ec18aba8dc11f18b5c0913df2c0804dacc0689cc3c021465fc003e921be855e35be713df6be43b11ebdc03678bdb3e450bd8d1813bd27e8bbbd1e4c92bca54e74bc770586bc434c84bc2d8309bc1b571dbbd0007fbb8024b6bb1d02e4baf3eb10baed8d9bba963ebeba07fc03b9fe2550b9cdc7a0b9586fefb917a88ab8bf053ab8b91c13b8b0067bb7f033fdb7760c77b7604e59b74b3e38b74203acb6c4d658b676c421b65a9a98b5e5cf7cb511a1d5b4f3c0b6b43a8cbdb4368c92b32ec8b4b151fdb6b0d55eebb01eb719b01037e0afa94676aec04cbbae9f33ceae7dab5fadbee75d
  | 7, 10 => 0xd8b486f5d8af0c8ed74d68bcd70322bed62ae13dd6046ff9d5ca0780d5c7ae39d5bfeeb8d5917888d541c232d5067746d4c31f21d4a036c4d3c8b82fd37a265ed3460116d2cbfd42d29d4c98d295d5b1d1fce127d1f178f1d14559c6cfcea77fcfab6502cf764727cf48df1fcf3c2a5fcf14380ccec24d60ce5e7691ce1679b9cdffe65ccdf37e53cd974070cc576b08cba5222acb54035dcafd6bbdcaf3b50fcaae8294ca472c2aca3c7572c927175ac9202378c85a12cdc8261d77c74e1866c74069bcc73f404fc730abb0c71353fdc5dfd410c5c1d921c55711b9c54ce7a6c54bd80dc5475b0fc4edefccc4cc410ec4421c25c40e18f6c3f5a761c3c4d2fe
  | 7, 11 => 0xe8e3d4aae8937318e6bb6c5ce6a3e1f4e64adac5e5e68811e5c8a6d5e5bf0f32e4bbaa12e4716d0fe3c2c3b4e3b8f07de3b4f0e8e3638e9fe334c597e27d7739e26bf825e235a5a9e1933521e16a1d4de15485dbe148ad8ce1470e65e117b3d2e1077c27e0cf511de04f2be7e0015e6edeee27ecdeba314fde5fb41fde5f78ecde15aa77de00f521ddfaecbadde2ecacddba8595ddb835e9dd53a166dcccb1b4dcc7593ddcad4c27dcaa4c93dc657821dc3bf838dc2d1153dc07c560dbfb497ddbacb6aadbab524fdb44c7a0db399693dafbf2fedab80af6da86b7b4da1fed82d9a4faf1d9a2ad71d9984439d93dbef1d930685ed8e0665fd8d80e0bd8d24cef
  | 7, 12 => 0xfa63ce06fa42ca62fa2d8d55fa0265aef9bc3353f9ba6bfdf978b0ddf91bc0fbf8e49492f8d00aecf7d55f41f78bea83f76d0a1af6fa4ecdf6a2d07af672b767f62e76c6f5013eedf50128d5f4e98e04f48b452bf36c26d6f2efe03bf2bf0bd8f2b3260af2aa8548f2a2b254f2816d74f24db3b8f226975ef2184e9af1ca359af1a5004df101ad9ef0e60ae7f0cdc61bf050fcfcf04a5a4cf03126f1f002dfd9f0026914efea776eef9981c2ef860791ef0811efeecf8610ee4d150fee2bd2d8ee0a67adedf56e48ed80b709ed66da21ec993de7ec8750edec2db48eebfb57f7ebf69771ebedbbdfebcf3f33eaf7c09eeae4bbcbeaddbe6fe909a3aee8f85e2a
  | 7, 13 => 0xffbd0a64ff7b92f2ff63f199fea9ff6bfe40c84dfd53b015fcf7cf8afcee17a1fc3620f5fbdf5e92fbb216adfb75c936fb643083fb579f69fa9f5b04
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410eb01037e0adbee75dabd1ce00aab824efaab6fb82a93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4185164c9d83cd53da804e352d75a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x555555550000000033333333000000000f0f0f0f0000000000ffffff0000000000ff00ff0000000000aa00aa0000000000550055000000000000ffff
  | 0, 1 => 0xff000000ff00000000ffffffff00000000ffff000000000000ffaaffaa00000000ff00ff0000000000f0f0f0f000000000cccccccc00000000aaaaaaaa
  | 0, 2 => 0x333333333333000033330000ffff000033330000333300000f0f0f0f0f0f00000f0f0000ffff00000f0f00000f0f000000ff00ff00ff000000ff0000ffff
  | 0, 3 => 0xf0f00000f0f00000cccccccccccc0000cccc0000cccc0000aaaaaaaaaaaa0000aaaa0000aaaa0000555555555555000055550000555500003f3f00003f3f
  | 0, 4 => 0xf000f000f000f0000ffffffffffff0000ffffffff00000000ffff0000ffff0000ffff000000000000ff00ff00ff000000ff000000ff000000f0f0f0f0f0f0
  | 0, 5 => 0x55005500550055003333330033333300330033333333330033003300ff00ff0033003300330033000f0f0f000f0f0f000f000f0f0f0f0f000f000f00ff00ff
  | 0, 6 => 0xaaaaaa00aaaaaa00aa00aaaaaaaaaa00aa00aa00aa00aa0077007700770077005f005f005f005f005700570057005700555555005555550055005555555555
  | 0, 7 => 0xff0000ffff000000ff000000ff000000f0f0f000f0f0f000f000f0f0f0f0f000f000f000f000f000cccccc00cccccc00cc00cccccccccc00cc00cc00cc00cc
  | 0, 8 => 0xffffff00ffffff00ffffff0000000000ffff0000ffff0000ff00ffffffffff00ff00ffff00ff0000ff00ff00ff00ff00ff00ff00aa00aa00ff00ff00000000
  | 0, 9 => 0x55505550555055505050505555555550505050505050505030333330303333303030f0f03030f0f0303030333333333030303030f0f0f0f0303030303030303
  | 0, 10 => 0xf000f00ff00ff000f000f000f000f000c0ccccc0c0ccccc0c0c0c0ccccccccc0c0c0c0c0c0c0c0c0aaa0aaa0aaa0aaa0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a
  | 0, 11 => 0xf0fffff0f0fffff0f0ff0f00f0ff0f00f0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0f0f0f0f0f0f0f0f0f000000000f0f0000ffff00000f0f00000f0f0000
  | 0, 12 => 0x22aa22aa22aa22aa22222222aaaaaaaa22222222222222221155115511551155111111115555555511111111111111110fff0fff0fff0fff0ff00ff00ff00ff0
  | 0, 13 => 0x333333330000000033330000ffff0000333300003333000033003300ff00ff0033003300330033003030f0f03030f0f030303030f0f0f0f03030303030303030
  | 0, 14 => 0x3c3c3c3c3c3c3c3c33ff33ff33ff33ff33cc33cc33cc33cc3333ffff3333ffff3333cccc3333cccc33333333ffffffff33333333cccccccc3333333333333333
  | 0, 15 => 0x5555444455554444555500005555000055005500550055005454545454545454505050505050505044444444444444443f3f3f3f3f3f3f3f3f3f00003f3f0000
  | 1, 0 => 0x55555f5f55555f5f555555ff555555ff55555555ffffffff55555555aaaaaaaa5555555555ff55ff555555555555555555555555000000005555505055555050
  | 1, 1 => 0x5f005f005f005f005a5a5a5a5a5a5a5a575757575757575755ff55ff55ff55ff55aa55aa55aa55aa5555ffff5555ffff5555aaaa5555aaaa5555777755557777
  | 1, 2 => 0x88888888000000008888000088880000880088008800880080808080808080807777777777777777770077007700770066666666666666665f5f5f5f5f5f5f5f
  | 1, 3 => 0xa0a00000a0a00000a000a000a000a000999999999999999988ff88ff88ff88ff88aa88aa88aa88aa8888cccc8888cccc88888888aaaaaaaa8888888888888888
  | 1, 4 => 0xa8a88888a8a88888a5a5a5a5a5a5a5a5a0ffa0ffa0ffa0ffa0aaa0aaa0aaa0aaa0a0f0f0a0a0f0f0a0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a000000000
  | 1, 5 => 0xaa88aa88aa88aa88aa55aa55aa55aa55aa00aa00aaaaaaaaaa00aa00aa00aa00aa00aa0000000000aa000000aa000000a8a8a8a8a8a8a8a8a8a8a0a0a8a8a0a0
  | 1, 6 => 0xaaaa8080aaaa8080aaaa5555aaaa5555aaaa00aaaaaa00aaaaaa0000aaaaaaaaaaaa0000aaaa0000aaaa000000000000aaa8aaa8aaa8aaa8aaa0aaa0aaa0aaa0
  | 1, 7 => 0xaaaaaaaa00aa00aaaaaaaaaa00000000aaaaaaa0aaaaaaa0aaaaaa88aaaaaa88aaaaaa00aaaaaa00aaaaa8a8aaaaa8a8aaaaa0a0aaaaa0a0aaaa8888aaaa8888
  | 1, 8 => 0xaaaaaaaaaaaaa0a0aaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaaa00aa00aaaaaaaaa8a8a8a8aaaaaaaaa0a0a0a0aaaaaaaa88888888aaaaaaaa55555555
  | 1, 9 => 0xaaaaffffaaaaffffaaaaffffaaaaaaaaaaaaffaaaaaaffaaaaaabbbbaaaabbbbaaaaafafaaaaafafaaaaaaaaffffffffaaaaaaaaffaaffaaaaaaaaaaaaaaaaaa
  | 1, 10 => 0xbbbbbbbbaaaaaaaabbaabbaabbaabbaaafafafafafafafafafafafafaaaaaaaaafaaafaaafaaafaaababababababababaaffaaffaaffaaffaaffaaffaaaaaaaa
  | 1, 11 => 0xc0f0c0f0c0f0c0f0c0ccc0ccc0ccc0ccc0c0ffffc0c0ffffc0c0c0c0c0c0c0c0c0c0c0c000000000c0c00000c0c00000c000c000c000c000bbbbbbbbbbbbbbbb
  | 1, 12 => 0xccc0ccc0ccc0ccc0cc88cc88cc88cc88cc33cc33cc33cc33cc00cc00cc00cc00cc00cc0000000000cc000000cc000000c8c8c8c8c8c8c8c8c3c3c3c3c3c3c3c3
  | 1, 13 => 0xcccccccc33333333cccccccc00000000cccccc00cccccc00ccccc0c0ccccc0c0cccc8888cccc8888cccc3333cccc3333cccc0000cccc0000cccc000000000000
  | 1, 14 => 0xccccccccccccccccccccccccccccc0c0cccccccccccc0000cccccccccc88cc88cccccccccc00cc00ccccccccc8c8c8c8ccccccccc0c0c0c0cccccccc88888888
  | 1, 15 => 0xcfcfcfcf0f0f0f0fcfcf0f0fcfcf0f0fcfcccfcccfcccfccccffccffccffccffccffccff00ff00ffccccffffccccffffccccffff0000ffffccccccccffffffff
  | 2, 0 => 0xe0e0e0e0e0e0e0e0dddddddddddddddddddddddd55555555ddddccccddddccccdddd5555dddd5555dd55dd55dd55dd55d5d5d5d5d5d5d5d5cfcfcfcfcfcfcfcf
  | 2, 1 => 0xeeaaaaaaeeaaaaaaee00ee00ee00ee00ececececececececececececccccccccececccccececcccceaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaaeaaaeaaaeaaaeaaa
  | 2, 2 => 0xeeeeaaaaeeeeaaaaeeeeaaaaaaaaaaaaeeee0000eeee0000eecceecceecceecceecceecccccccccceecccccceecccccceeaaeeaaeeaaeeaaeeaaeeaaaaaaaaaa
  | 2, 3 => 0xf0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeeeeaaeeaaeeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeee00000000eeeecccceeeecccceeeecccccccccccc
  | 2, 4 => 0xf0f00f0ff0f00f0ff0f00000f0f00000f0f0000000000000f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f00ff00ff00ff00ff000f000f000f000f000f00000000000
  | 2, 5 => 0xf0f0f0f0e0e0e0e0f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f00f0f0f0ff0f0f0f000000000f0f0f000f0f0f000f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0
  | 2, 6 => 0xf0f0fffff0f0fffff0f0ffff0000fffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0c0c0f0f0f0f0f0f00000f0f0f0f0f0a0f0a0f0f0f0f0f000f000
  | 2, 7 => 0xf5f55555f5f55555f555f555f555f555f3f3f3f3f3f3f3f3f3f3f3f333333333f3f33333f3f33333f3f0f3f0f3f0f3f0f0fff0fff0fff0fff0fff0ff00ff00ff
  | 2, 8 => 0xfaaaaaaafaaaaaaafa00fa00fa00fa00f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0f8f8f0f0f8f8f0f0f5f5f5f5f5f5f5f5f5f5f5f555555555f5f5f0f0f5f5f0f0
  | 2, 9 => 0xfafaaaaafafaaaaafafaaaaaaaaaaaaafafa0000fafa0000faf0faf0faf0faf0faf0faf0f0f0f0f0faf0f0f0faf0f0f0faaafaaafaaafaaafaaafaaaaaaaaaaa
  | 2, 10 => 0xfc00fc00fc00fc00fafafafafafafafafafafafafaaafaaafafafafaf0f0f0f0fafafafaaaaaaaaafafafafa00000000fafaf0f0fafaf0f0fafaf0f0f0f0f0f0
  | 2, 11 => 0xfcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0fcf0f0f0fcf0f0f0fcccfcccfcccfcccfcccfcccccccccccfcccccccfcccccccfca8fca8fca8fca8
  | 2, 12 => 0xfcfcfcfcf0f0f0f0fcfcfcfcccccccccfcfcfcfca8a8a8a8fcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0fcfcccccfcfcccccfcfccccccccccccc
  | 2, 13 => 0xff00000000000000fefefefefefefefefefefefeaaaaaaaafeaafeaafeaafeaafdfdfdfdfdfdfdfdfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0fcfcfcfcfcfccccc
  | 2, 14 => 0xff00ff0000ff00ffff00ff0000000000ff00f000ff00f000ff00cc00ff00cc00ff00aa00ff00aa00ff0000ffff0000ffff000000ffffffffff000000ff000000
  | 2, 15 => 0xff00ff00ff55ff55ff00ff00ff00ff00ff00ff00ff00f000ff00ff00ff00cc00ff00ff00ff000000ff00ff00f000f000ff00ff00cc00cc00ff00ff00aa00aa00
  | 3, 0 => 0xff333333ff333333ff0fff0fff0fff0fff0fff0f0f0f0f0fff0f0f0fff0f0f0fff00ffffff00ffffff00ffff0000ffffff00ff00ffffffffff00ff00ffaaffaa
  | 3, 1 => 0xff88ff88ff00ff00ff88ff00ff88ff00ff80ff80ff80ff80ff55ff55ff55ff55ff55ff5555555555ff555555ff555555ff33ff33ff33ff33ff33ff3333333333
  | 3, 2 => 0xffaa0000ffaa0000ffa8ffa8ffa8ffa8ffa8ffa0ffa8ffa0ffa8ff88ffa8ff88ffa0ffa0ffa0ffa0ffa0ffa0ff00ff00ffa0ff00ffa0ff00ff88ff88ff88ff88
  | 3, 3 => 0xffaaff00ffaaff00ffaaff00ff00ff00ffaafaaaffaafaaaffaaf0a0ffaaf0a0ffaaeeaaffaaeeaaffaacc88ffaacc88ffaaaaaaffaaaaaaffaaaaaaaaaaaaaa
  | 3, 4 => 0xffaaffaaffaaaaaaffaaffaaff00ff00ffaaffaafaaafaaaffaaffaaeeaaeeaaffaaffaaaaaaaaaaffaaffaa00000000ffaaffa0ffaaffa0ffaaff88ffaaff88
  | 3, 5 => 0xffccff00ffccff00ffccff00ff00ff00ffccccccffccccccffccccccccccccccffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ffaaffaaffaaffaa
  | 3, 6 => 0xffeeffeeffaaffaaffeeffeeaaaaaaaaffccffccffccffccffccffccffccccccffccffccff88ff88ffccffccff00ff00ffccffccccccccccffccffcc00000000
  | 3, 7 => 0xfff0fff0f0f0f0f0fff0fff000000000fff0ff00fff0ff00fff0ff00ff00ff00fff0f0f0fff0f0f0fff0f0f0f0f0f0f0fff00000fff00000ffeeffeeffeeffee
  | 3, 8 => 0xfffcccccfffcccccfffafffafffafffafffafffaffaaffaafffafffaaaaaaaaafff0fff0fff0fff0fff0fff0fff0f0f0fff0fff0ffa0ffa0fff0fff0ff00ff00
  | 3, 9 => 0xffff00000000ffffffff000000000000fffcfffcfffcfffcfffcfffcffa8ffa8fffcfffcff00ff00fffcfffcf0f0f0f0fffcfffcccccccccfffcf0f0fffcf0f0
  | 3, 10 => 0xffff00ff00ff00ffffff0000ffffffffffff0000ffff0000ffff0000ffaa0000ffff0000ff000000ffff0000f0f00000ffff0000cccc0000ffff0000aaaa0000
  | 3, 11 => 0xffff8080ffff8080ffff5555ffff5555ffff555555555555ffff3333ffff3333ffff333333333333ffff0f0fffff0f0fffff0f0f0f0f0f0fffff00ffffff00ff
  | 3, 12 => 0xffffaaaaaaaaaaaaffffaaaa00000000ffffaa00ffffaa00ffffaa00ffff0000ffffa0a0ffffa0a0ffffa0a0ffff0000ffff8888ffff8888ffff8888ffff0000
  | 3, 13 => 0xffffcc00ffffcc00ffffcc00ffff0000ffffc0c0ffffc0c0ffffc0c0ffff0000ffffc000ffffc000ffffaaaaffffaaaaffffaaaaffff0000ffffaaaaffaaaaaa
  | 3, 14 => 0xffffccccffffccccffffccccffffc0c0ffffccccffff0000ffffccccffccccccffffccccfcfcccccffffccccccccccccffffccccaaaa8888ffffcccc00000000
  | 3, 15 => 0xfffff0f0f0f0f0f0fffff0f0aaaaa0a0fffff0f000000000fffff000fffff000fffff000ffff0000ffffeeeeffffeeeeffffeeeeaaaaaaaaffffddddffffdddd
  | 4, 0 => 0xfffffafafffffafafffffafaaaaaaaaafffff5f5fffff5f5fffff0f0fffff0f0fffff0f0ffffc0c0fffff0f0ffff0000fffff0f0fff0f0f0fffff0f0fcfcf0f0
  | 4, 1 => 0xffffff00ffffff00ffffff00ffff0000ffffff00ff00ff00ffffff0000000000fffffcfcfffffcfcfffffcfcffff0000fffffcfcf0f0f0f0fffffcfccccccccc
  | 4, 2 => 0xfffffff0f0f0f0f0ffffffccffffffccffffffccffff0000ffffffccff00ff00ffffffccccccccccffffffaaffffffaaffffffaaffaaffaaffffffaaaaaaaaaa
  | 4, 3 => 0xffffffff00ff00ffffffffff00aa00aaffffffff00550055ffffffff0000ffffffffffff00000000fffffff0fffffff0fffffff0ffff0000fffffff0ff00ff00
  | 4, 4 => 0xffffffffa0a0a0a0ffffffffa0a00000ffffffff88888888ffffffff88880000ffffffff80808080ffffffff55555555ffffffff33333333ffffffff0f0f0f0f
  | 4, 5 => 0xffffffffc000c000ffffffffaaaaaaaaffffffffaaaaa0a0ffffffffaaaa8888ffffffffaaaa0000ffffffffaa00aa00ffffffffaa000000ffffffffa8a8a8a8
  | 4, 6 => 0xfffffffff0000000ffffffffeeeeeeeeffffffffeeaaeeaaffffffffccccccccffffffffcccc0000ffffffffcc00cc00ffffffffcc000000ffffffffc0c0c0c0
  | 4, 7 => 0xffffffffff00ff00ffffffffff000000fffffffffcfcfcfcfffffffffafafafafffffffffaaafaaafffffffff0f0f0f0fffffffff0f00000fffffffff000f000
  | 4, 8 => 0xffffffffffff0000fffffffffff0fff0fffffffffff00000ffffffffffccffccffffffffffcc0000ffffffffffaaffaaffffffffffaaaaaaffffffffff55ff55
  | 4, 9 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x86ded730e30755cc3
  | 4, 0, 0 => 0x86dd5730dc486e0465161486df765563486ded5f965486e047dd96486ded735a8486ded6596a48c1d55f9654
  | 5, 0, 0 => 0x21b755964d07050021b8117e584b950021b7b5cd5f8c8500247835343dc8250021b8117e5848250021b7557e4bcf05002348b9f55f934500247835e74d0f750021b8117e584a750023f839343dc8250021b755944d0f7586ded5f96a3208260021b7557e3dca650021b7557e3dc8e5001d55dd343dcc850023e83d994d0f75
  | 5, 0, 1 => 0x2478b9ff5f8f75002338b9f75f9345002478460d4d0f750021b7b56a3204250023e83d343dcc850021b7559558cf750021b755343207550021b7b5c36a0f750021b755954d0f750023a8ba025f8f750021b7517e4d0f450021b5f9343dcb650021b7557e4d09150023e83da84d0f750021b755223dcc850021b7557e4d09d5
  | 5, 0, 2 => 0x91e3a8ba045f8f760023a8b9d55f9665002308b9d55f96a50023e8ba0f4d0f750021b755904d1195002398ba045f8f750021b5f9343dc895002474d0f73201150024783534320705001d5659343dc0e50020d4d0f73200050021b7dda85f9635002478b9f25f9345001f75f9633200e500234755b259cc850023f83934320705
  | 5, 0, 3 => 0x2045f9613200e50023a809c03dcc85002418fa0f4d0f7500247861343dcc8591e1b8117e3dca960021b4d0f73204550023f839a84d0f750021b811f35f8c850021b7dd7e58ca850021b5c9343dcc850021b5f9343207350021b755964d0f750023e83cf73205b50021b755cc4d0f750021b7dd7e58cc850021b754f7320605
  | 5, 0, 4 => 0x91e1b7ddb56a13460021b8117e584c850021b755963dc5b50021b7b57e5a8b750023f839343dcc850021b7517e4c4f750021b7b57e3204850021b5f9273dcc850022e86df75f9635001d55f9343207150017e4d0f73202550021b7b57e5a88250021b8117e5a0c8500247835a84d0f750021b755b46a13450021b811a85f9615
  | 5, 0, 5 => 0x2478ba0d4d0f750023f838f73205b50022e86e045f96158fe1b7b5c33dcc860023a755c0598c850023f8ba0e4d0f750023f839a34d0f75001d55f9343dc84591e348b9f75f93460023e83dbb3dcc850021b7dd7e5a4c85002347d5b24d0c85002428fe0e4d0f750021b755343dc3250021b755c26a0f7500247835343dcc85
  | 5, 0, 6 => 0x21b7b5b56a134586dd5659343dc8260023a8097e54cf7586df75f9633208260021b7ddd56593450021b5f96a3201850021b755cd6a0dc5002347557e59d1b50021b755965a8dc50021b755a84e87050021b755c3670f750023f839bf3dcc8500247834f73205b50021b7b57e5a8a950023e83dad4d0c850021b8117e3204c5
  | 5, 0, 7 => 0x247835f24d0c8500247835ff3dcc850021b755b56693450021b7b57e5a8c85001d54d0f7320435001d55f9343bcc850023f865343dcc85001cf5f9343dcc850021b811c75f8c850021b75534394c850021b7d97e5a8c850023e4d0f73200f50021b7557e380c850021b755a84d0fd50021b7b5a85f96a5001ed5f96a3200e5
  | 5, 0, 8 => 0x21b7dd633204250021b659343dc2450021b7557e3207750021b755a83f45b5002477fde75f8f750021b811f75f8a95001d55f9343dcc050023a7557e5995350021b80d7e5a8c850023f839b14d0c850023f755bf6c4c850023f855343dcc8586e045f9613208260021b755a84e8f750021b75593544f750021b7dd7e3204b5
  | 5, 0, 9 => 0x21b5f9343a8c850021b755343dcae50021b5f963320155002348b9d55f96750021b5f9613201250023e83d343dc8250020e4d0f73200350021b5f8f73205e50021b7557e4c4f450020f4d0f73200450021b755945853450021b801f75f8c85002477c9e75f93450022e86ded5f96a5002347d57e4d11b50021b7dd7e58cb85
  | 5, 0, 10 => 0x247851343dcc850023e83d34320705001d55f92c3dcc858fe30755c33dcc860021b811d5658f7591e1b7dd7e4d0a960021b7ddc85f8c850021b7557e594dc50021b7dd7e58c82586e047ddcd5f8c86001d55f8f73205c50021b755343dc8b50021b7557e4b4f250023f4d0f73201050021b81161320425
  | 6, 0, 0 => 0x21b7c9d55f8c816d80086df17557e4d0f760022e86dd56b57e4d18007557e4d0f72e00e60021b7557e5a92932180086dd56c5a35f93460023a7f5d55f8f732180086dd56a1343dc4260022e7557e4d0be1c180086db54d0e43202460021b8657e4d0f732180086dea5f9342cc7060021b7557e5853429d800755343dcc81080e60021b755934d0f72618008ba1b7557e4d0f46
  | 6, 0, 1 => 0x21b755b24d0f73218008b9d55f9524d0f760021b7557e4d0c815180086dd55f9614d08260021b7557e4d0f722180086dd570d49484f76002347557e4d11b3b980086dd56d5744d0c8691e1b7dd7e4d0f72e1e2d86e047557e4d0f770023486df55f93432180091e0d5f9343dcc860022e86dd55f9673dd80086ded5f96a370c860023f839d54d0f732180086dd56d17e4d0c86
  | 6, 0, 2 => 0x21b755904d0f720980091e0d739343dcc860021b811b95f8f732180086dd56a1343dcb060021b7557e4d0f72fd80086dd55f95a4d0c860021b811d55f96132180086dd55f8f716c0868fe1b7b57e4d0f7321c0086dd56b57e3205b60021b84dd55f93432180086dd55f8f734c5b60022e86dd56c57e4d180086dd55f9341c02f686dd56317e4d0f70d5c008fdd55d9343dcc86
  | 6, 0, 3 => 0x21b755343dcd10d580086d7e558f72842460021b755b34d0f73218008f9d56b57e4d0c860021b7557e4d1163dd80086d7e4d0f73202460021b755b15f8c816d8008b61b7557e4d0f760022e86e045f9263dd80086de77557e4d07060021b7557e4d0f700980086dd55f9433dcc860021b64d343dcc8091a3a8ba1b811d55f8f770021b755343dcc80cd80091e0d755343dcc86
  | 6, 0, 4 => 0x21b7557e4d0f733580086dd5558f728442600234755b05f93432180086dd54d0f73204260021b755c35e8f7321800755a84d0f72b00e6002428fdd55d9343dda1b7557e5ad343dcc870021b7557e3dcc812d80086e0f74d343dcc860021b7557e4d0821c180086dd56317e4d0f760021b755ba5f8f732180086e0f4d0f732047686dd55f93440cf7321c0086dd55f92f3dcc86
  | 6, 0, 5 => 0x21b811d55f8f72a58007d57e4d0f73200e6002267557e4d0f73218008b97e4d0f70900e60022e889d55f9343dd80086ded5f96a3dcc8686ded5f9343dcc8209c0086d7e58cf73202460023a86e025f8f732180086dd57097e3dcc860021b755904d0f728580086dd55f9343dccc60021b7797e4d0f71f980086dd55f9343dcb860021b755a8631343dda4786df76d57e4d0c87
  | 6, 0, 6 => 0x21b7557e4d0b91c180086dd558cf73204260021b7917e4d0f73218008ea2e7557e4acf760021b755bf6c57e32180086dd570da84d07060021b7557e524f716d80086e155f9343dcc860024779dce5f9343dd80090a1b5f9343dc2460021b7d5a85f9343dd80086dd56d5a84d0e6686df75f9343a4c8209c0086dd56217e4d0c868961b7ddd55f934321c0086dda5f8f7320586
  | 6, 0, 7 => 0x1d55f9343dcc903980086da85f8f716c2460021b7559c5f9343dd80090a1b755343dc4260017e3dcc816c2403980086dd55f9343dcba60023f755a35d9343dd80091dce5f9343dc826002227557e4d0f72058008b9d54d0f71080e60021b70d213dcc80918008ea025f92b3dcc860021b839b15f93432180086dd54d0f7290426001d55f9534d0f703980086dd54d0f73208f6
  | 6, 0, 8 => 0x21b835d56a1343dd80086e007557e3dcc860021b6097e4d0f732180086da35f9343dc2460021b7b17e4d0f7321800835d54d0f73200e60021b755a83dc5b10980086dd5639343dcc860023f8b9d55d9343dd80086dd5701664d0c860022e86dd56c9343dd80086dd55f9343dccb60021b755a85f9313dd800754f73205b1080e60021b8117e4a4f732180086e18755343dcc86
  | 6, 0, 9 => 0x21b755c65f9233dd80086dd56c8f73205b60021b755a34d0f710980086dd55f94b3dcc860021b7557e3dcc80f180086dd56a1464d0f760021b755a85e1343dd8008ce1b7dd7e4d0c860021b7557e4ccf732180086dd55f934448c86001ea5f9343dcb303980086dd54d0f73205760021b7557e544f728580086dd56a1343dcac60021b7897e4d0f732180086dd55f5343dcc86
  | 6, 0, 10 => 0x21b7557e54d343dd80086df7755b56a1346001d55f9343dc2f0398007557e4d0f73280860021b7557e4d0f720180086dd55f9343dcd0691e1b8117e5a8f7321c008ba1b7557e4bcf760022e86dd56cd343dd80091e1b7fd7e3dcc860021b7d57e4d0f732180086dd56d534398c860022e86d7e4d0f709180086dd55f9343202d60021b7557e4d0f73598008fdd55d8f73205b6
  | 6, 0, 11 => 0x21b7557e2087016d80079dd55f9343dc0e60021b7558c5f8f716d80086dd55f93435c7060024786df25f93432180086dd55f9343204a60022286dd55f9341c18008d1d56a17e4d0ee60023886dd570cf73218007557e4d4f73200a60021e86dd54d0f710980086d7e3dcc816c2460021b809343dcc810980086dd55f93436065686e047ddb55f934321c008ba1b755343dc426
  | 6, 0, 12 => 0x21b755904d11e26180086dd56a1343dc5660023f755be4d0f732180086dd55f8f72e05b60021b835d54d0f73218008fe0e5d9343dcc86001d55f9343dc820398000023e83d343dcc8586dd55f96a370c8209c008f97e4d0f73202460023f755bf5d8f732180086dd53dcc816c4260021b83d704d0f720980086dd55f9343dc6360021b7557e4c4f732180086dd55f9343dcc96
  | 6, 0, 13 => 0x21b755894d0c81ad80086dd56edad5f8c860023e755343dcc810980091e3f83d343dcc860021b7557e4d0f71058008e62e7557e4d0f760021b7557e5a8f132180086dd55f94a3dcc860022e7557e4d0f72f98008e61b8117e3dcc860021b7557e4d0f72d580086dd55f9554d0f760021b7557e4d11b1c180086dea5f9343dcb360021b755904d0c81c180086dd54d070108356
  | 6, 0, 14 => 0x21b7557e4d0f70bd8008fdd54d0f7320446001d570da84d0f703980086de35f9343dcb360023e86e0f4d0f732180086dd97557e3dcc860024286dd55f9313dd80086d343dc821082460021b7a9975f9343dd80086dd57117e4d0f760021b8117e4c8f732180086dd56d5343908260021b6fd7e3dcc809180086dd5649343dcc860021b7fdf27557e321a3086dd56a17e4d0f77
  | 6, 0, 15 => 0x21b7557e4d0a91c180086dd55f93a3207060021b839343dcc810980086e047497e3dcc8691e3a8b9d55f9343ddc0086dd56657e4d0706001d65f9343dcc803580086dd56fcf73204260021b5f8f7320a3091a478ea1b8117e3dcc8786dd55f9343dc820d5c0086dd55f934460c860023a86dd55f9663218008c21b7557e5a8c860021b755a85ed343dd8007557e4d0f72e40e6
  | 6, 1, 0 => 0x21b7b5343dcc81098008ba1b7d57e4d0f760023a7557e5992b32180086dd56617e4d0f760021b79dd55f9343dd80086dd55f9344349860021b7557e5b1343dd80086dd55f9344447060021b7557e4d0f729d80090a1b755784d0f760021b825d55f8f7321a348ba1b7ddd55f9347002347557e4d0ee32180086e1265d7e4d0f760021b8117e57cf732180086dd54e4f73203b6
  | 6, 1, 1 => 0x21b7557e505343dd80091dce5f934320706001ce5f9343dcc800180086e025f9534d0f7686dd55f93f4d0f7321c0086df75f9343a4b860021b7557e4d0c815580086e04755933dcc860021b7557e4d0c805d80086dd55f9343dc8260021b755343dcc81b180086df74d0e93204260021b755a83dcac16d80086dd55f9344789360021b755934d0f720980086dd57357e370c86
  | 6, 1, 2 => 0x21b7557e4d11332180086dd55f9343dcb760021b7557e58cf72098008ba1b754f716c42686e04755cd5f8f7321c0086dd55f8ff3dcc860021b7557e54cf716d8008ba1b7557e4c4f760021b5f9343dcc804180086dd56857e4d0f760021b5f9343dcc816580086dd563d343dcc86001d55f9343b8c8019a4786dd5641343dcc870021b7d57e3dcc816d8008ba1b5f8f716c246
  | 6, 1, 3 => 0x21b755c3484f720980086d7e4d0fa3201d60021b5f9664d0c8091a3f86dd5735343dcc870021b755c85f8f7321800889d55f9343dc0760021b755b65f9343dd80086df37557e4d0c860021b755a84e5343dd80086dd55f9343dc8760023a7557e590f7321800755a85f9341c00e60021b7557e4d0f72e580086dd55fd7e4d0f760022e86e0d755343dd80086dd570da84d0f76
  | 6, 1, 4 => 0x21b755343dcc824980086dd56a0f716c566001d55f9614d0c803980086d7e4d0f73206e68fe1b811d570cf7321c00909d56897e4d0f760021b835d53dcc816d8007557e3dc8216c0e60021b7b5b55f93432180086dd570da83dcdc686e045f9263dcc8209c0086d7e4d0f73207860000086df75f9633214008ea1b755c03dcc86002227557e4d0f7039a4786dd55f9343dca97
  | 6, 1, 5 => 0x21b755a84d0fc3dd800755904d0f73200e60021b7557e5a134321800755343dc420d40e686dd55f934404f7321c008e9d57012b3dcc860021b7557e3f8f732180086dd55f9343dc5260021b755343dcc82958008b9d55f8f72f85b60021b7557e4d09818980086dea5f8f72cc5b60021b755a85f9614d180086dd55993432042686dd55f9343dcc820dc000021b755964d0f75
  | 6, 1, 6 => 0x21b7ddab5f93432180086ded7557e5a8c860021b755b76c9343dd80086dd55f9403dc8260021b755b54d0f33218008c22e7557e4d0f760021b7557e4f9343dd80086dd56a1904d0f760021b7557e595343dd8008d22e7557e4d0ee6001d55f93446cf703980086d7e4d0f73201660021b7557e4d0fd32180086e017557e3dcc860021b7559b5f9343dda3086dd570d7e3dcc87
  | 6, 1, 7 => 0x21b755a75f9343dd8007557e4d0c81c00e60021b75534378c810980086e0f665704d0f76001d55f934478980398008d1d55f9343207260021b5f9343a4c8055a2e86dd55f9343dc8c70021b83d704d0c81c18008ddd55f9343dcc860021b6ed7e3dcc809180086dd55f8f716c2f60021b7557e4d0c80e980086db56a1343dc2460021b755a8531343dd80086d7e5a8dc320246
  | 6, 1, 8 => 0x21b5f9343dc2401d80086dd54d0f726c4260021b79dd55f8f716d8007557e4d0f72a40e60021b7557e4ed3432180086dd56ecf73204260021b83d7b4d0f7321800755995f9343dc0e60021b8097e4d0f720980086dd56a17e4d07060021b7557e4d0c80b980086dd55a8dc3204260021b5f9343dcdd32180086dd55f9343dc3760017e4d0f70900e0218008d1d55f8ee3205b6
  | 6, 1, 9 => 0x21b701343dcc809180086dd55f9614d0c860021b4d0c81c04209180086dd55f8f72085b60021b5f9343dc3509180086dd55f9343dcd76001d55f9343dcc80118008a5d55f9343dcc860021b845d55f9343dd800755343dc420380860022286dd55f9343dd8008b9d56897e4d0f760021b7fd7e3dcc80918007557e4d1113dc0e6002317557e4d0f73218009221b7417e4d0f76
  | 6, 1, 10 => 0x21b755b54d0c81d98008f9d55f9343dc8260021b7557e4d11b3dd80086e0a5f9343dcc86001d55f9343dca203980086dd5641343dcc860021b755343dc420d580086dd56d534444e460021b7557e51d343dd80086dd53dcdf3204260021b7fdd53dcc810980090a1b755c34d0f760023c86dd55f92d3dda4386dd55f9343dcc870021b755343dc4201d80086dd55f934478f06
  | 6, 1, 11 => 0x21b7557e4d11e26180086df2755343204268ce1b755a85f9343ddc008fdd56c5764d0c860021b841d55f9343dd80086dd55f9003205360021b7557e599534d180086dd55f8f72e45b60021b755934d0c81c180086dd570da83dc5b60023a7557e3dcc817580086dea5f9343dc8a600247739a85f9343dd80086dd55f96a3207960021b7c97e4d0c809180086dd56c9673dcc86
  | 6, 1, 12 => 0x86e057557e4d0f7321c0086dd56657e4d0f760021b5f9673dcc80918008bdd55f9343dcc8691e3486df75f934321c0086d7e498f73201260021b8397e4d0f720980086dd55f956284706000008fe0e4d0f732140086d7e4d0f70900860021b6b57e4d0c809180091e0c5f9343dcc86001d55f9343dcbe01d80086dd56fd7e3dc8260021b7557e4d0c81c180086de87557e4d0f76
  | 6, 1, 13 => 0x21b755673dcc810980086db15f9343202460021b7557e4d0f71fd80086dd54d0f71080860021b755ad4d0c810980086dd5679343dcc860021b7557e4d1113dd80086ded5f9343dc8260021b751a85f9343dd8007557e4d0f72d00e60021b7557e4d0f232180086dd570da848cf7686dd55f9343dcb8209c0086dd55f9343d8c860021b7557e4d0f72a580086dd55f93a3dcc86
  | 6, 1, 14 => 0x24286dd55f9341c180086dd56c5343204260023f86e0e4d0f732180086ddd7557e4d0f760022e7557e4d07003980086dd55f8fd3205b60021b7557e4d0f72358008fe1b755bf3dcc860000091e0d4d0f732140086dd55f9343dc4e60021b755a84d0f709d80086dd55f8f73204960021b7557e58cc81c180086df75f9343a48260000086e045f96132140086dd54d0f73202c6
  | 6, 1, 15 => 0x21b5f9494d0f709180086dd56a17e1c05b60024786e0d4d0f73218008ba1b7557e5853460020f5c1343dcc803980086e04498f7320426001d55f8c81c05b03980086dd55f9343dcb160022e799d55f9343dd80086dd55f9344108260021b7b57e4d0f72dda4586dd55f9343dcc870021b755c3484c81c180086dd55f9343dca26002477397e4d0f732180086dd55f9343dcce6
  | 6, 2, 0 => 0x21b755494d0f710980086dd55f9343209a60021b755c348cf7321800891d55f9343dcc860021b7557e4d0c813180086dd55f1343dcc860022e86dd5641343dd80086dd5701534d0f760022286dd55f8f716d800755a85f9343dc0e60021b755904d11e3dd80086e087557e4d0c860021b7817e4d0f732180086dd55f9343dcd460021b7e5d55f9343dd80086e0f6a1704d0f76
  | 6, 2, 1 => 0x23586dd55f9343dd80086dd56d5a84d0e460021b5f9343dcb30658004d0f7320420900e60021b7557e59934209800755764d0f73200360021b755343dcc80d1800755b54d0e43200e60023a5f92b3dcc809180086dd55f8f73206960021b7557e4d0f72d180086dd55f9613205b6001d55f92b3dcc8015a4786df76a17e4d0f770021b755a35f9341c180086dd45f9343dcc86
  | 6, 2, 2 => 0x23686dd55f9343c18008ba1b7557e4d0f260021b7557e4d0f70c580086dd564d564d0f760021b7dd7e4d0c81d1a1b7557e4d0f73208670021b7d57e59cf732180086e025f9343207060023a7552b3dcc8109a4786dd55f9633dcc870021b7557e46cf716d8008ba1b7557e4d07060021b755903dcc816d80086da84d0f71082460021b835ff754f732180086dd53dc5b108356
  | 6, 2, 3 => 0x2207557e3dcc816980086dd56657e3dc5b60021b755a864d343dd8008ce2e7557e4d0f760021b7557e4d10f3dd80086e0f5c1343dcc860021b835f275534321800755934d0f73200e60021b7557e3207016d80086d7e4d0f733c1b60021b7557e4789816d80086dd561d7e4d0c860023f5d9343dcc809180090a1b7517e4d0f760021b6c9343dcc809180086dd56757e4d0f76
  | 6, 2, 4 => 0x21b7557e539343dd8007557e5c5343dcc860021b7557e4d0f700580086dd55f934440f76002478b9ce5f9343dd80086dd55f9604d0c8691e1b7dd7e4d0f7321c0086dd55f9113dc5b60021b755a85f9343dd80091d7e4d0f7320266001d55f9563dca103980086dd56ed7e3dc8268fe307557e4d0f7321c007557e4d0f73200e60021b7557e3dca916d80086dd55f96a370826
  | 6, 2, 5 => 0x21b755a94d0f732180086d343dcc81082460021b7557e4d11d3dd80086dd56d534390c860021b5f9342087009180086dd55f9343dc6760021b755384d0f73218008fdd55ed343dcc860021b6317e4d0f70918008f9d56657e4d0f760021b7fde77557e3dd80086dd57157e4d0f760021b7557e370c812180087dd54d0f73204060023e7557e4d0c81c180086dd54d0f72fc426
  | 6, 2, 6 => 0x21b755b55e534321800909d55f9343dc0e60021b755c04d0f720980086dd54d0821c04260021b8397e4d0c81c180086df77457e4d0c860021b7558c4d0f710980086dd56a17e58cf760021b755aa6a1343dd80086d7e4d0f72e02460021b755bf5f8c81c180086d7e4d0f7334246002477397e3dcc816d80086dff7557e3dc8260021b755b54d0f70bd8007557e58cf73200e6
  | 6, 2, 7 => 0x21b7557e4d1192618008d1d55f9673b8c860021b7557e3dcd416d80086df27557e4d08260021b755934d0f732180086e047dd7e5a8c860021b755a05f9343dd80086dd570da8484f760021b7b57e4d0c81c180086dd54d0f72e04260021b7ed7e4d0f7321800755c3484f73200e60021b755a84d10e3dd8008ba1b7517e4d0f760021b7c9e77557e4d180086dd54d0f73209c6
  | 6, 2, 8 => 0x21b7557e521343dd80086dd56b17e4d0c860021b7557e558f728580086e045f8f73205f6001d56017e4d0f703980086df75f9634d0c860021b755c33dcc818580086dd55f9343dcc860023a7557e54d2b3dd80086dd5618f73205660021b755c14d0f732180086d7e4d0f73201360021b7557e558f7241800755a85f8f716c0e60021b75593558f728580086dd54d0f7320226
  | 6, 2, 9 => 0x21b7557e58cf732180086dd55f9343dc3660021b7557e4d10b32180086dea7417e4d0f760021b6a1343dcac0918008ba1b83d704d0f760022e86dd55f87016d80086dd55f8f73201460021b755a85cd343dd80086dd56917e4d0f760021b7d5b24d0f732180086dd55f9673dc826002347c1d55f93432180086dd56b57e4d0826001d568d7e4d0f703980086dd56a1343dc8c6
  | 6, 2, 10 => 0x21b755ae4d0f732180086df75f9343b0c860021b755c3484f732180086e0f5c0f73205b60021b809a85f9343dda478ba1b7dd7e4d0f770024286dd55f9343dd80086dd55f9343dcc660021b7717e4d0c81b58008097e4d0f73200e686dd55f9343dcb9209c008b9d55f9343dc0e686dd570da84d0f7209c0086dd571d7e4d0c860021b755b15f93420980086dd55f9343dca46
  | 6, 2, 11 => 0x8fe1b755c33dcdc321c0086dd55f95648cf7691e1b7557e5a4f7321c0086dd55f9343203960021b755343dcd0109a47895d55f9343dcc870021b755a85f8f716d8008fe1b755b14d0c860021b7d5343dcc81098008ba1b4d0f71082460021b7557e4d0f72a18007557e3dcc816c0e60021b5f9534d0f709180086d7e4d0f73201860022e86dd56d53439180086e045f9263dc826
  | 6, 2, 12 => 0x21b7557e588f732180086dd570d303dcc860021b755855f8f73218008b9d55f9343dc0860021b7557e4d1093dd80086dd55f9633dca860021b7557e500f732180088dd55f9343dcc860023e755a85f9343dd80086cf73205b1082460021b755a35f9343dd80086dd56d4e43205b60021b755534d0f710980086dd56017e4d0f760021b7558d4d0f73218008fa0f5c1343dcc86
  | 6, 2, 13 => 0x20e5f9343dcc803980086dd54d0e43202b60022e86dd55f9343dd80086dd56ed7e320706001d56fd7e3dcc803980086dd56d5a84d07060022e86dd5705343dda1b7ddd55f934418c870022e5f9343dcbe0918008e9d55f92b3dc8260021b7dd7e58cf7321a1b811f770d7e3dcc870022e86dd564d343dd80086e0d4d0f73202460017e4d0f72082403980086e045f9263dcb96
  | 6, 2, 14 => 0x21b755933dcc816d80086dea4d0f72cc426001d55f9341c00e0218008ee1b7557e4d0f760021b7558c4d0f71f580087a1b7557e4d0f760023a86dd570da83dd80086dd55f9343dc6460021b839a85f9343dd80086df7755904d0c860021b755bb6657e3dd80086dd55f96a370a9600234755b24d0ee32180086e025f9343dcc860021b755bf6a17e3dd800755343dc821080e6
  | 6, 2, 15 => 0x21b755b24d0f72098008ba1b7557e58cf760021b7fdd55f8c81c18007557e4d0f72b40e686dd55f9614d0c8209c007dd7e4d0e93200e60021b7557e3dcc816d80086dd55f9343dcd260021b7b5a85f9343dd80086dd55f9341c00760021b77d7e4d0f732180086d7e4d0f70bc2460021b755343dc421058007b57e4d0f73200e60022e755343dcbe10980086dd54d0f72d4426
  | 6, 3, 0 => 0x21b7f9d55f9343dd8008f9d55f9343dcc860021b7ddd55f9342a580086de75f9343dc2460000086ded5f96a32140086dd5701343207060021b7d97e4d0f732180086dd54d0f71082f60021c5f9343dcc808d80086dd55f9443dcc860021b7557e5592d3dd80086dd55f9341c03560021b7557e514f72858008d17e4d0ee3202460021b7dda85f9343a58008fdd55d9343dc826
  | 6, 3, 1 => 0x21b755c3525343dd80086dd56fd7e3dcc860021b755c35d4f73218008d21b755b56a13460024286dd55f8f716d80086dd55f9343201e60021b5f9343dcc80fd80086dd55f96746cf760021b79dd54d0f710980086dd7755343dcc860022e7557e3dc5b03980086d7e4d0f72082460021b7558a5f9343dd8008ba1b755c3484f7600234755343b8c810980086e045f9614d0c86
  | 6, 3, 2 => 0x1d5605343dcc802d80086ded5f9343dcc860021b755a84d0701ad80086dd55f8f7320a360021b7557e59cc81c180086dd55f9341c00860021b755b54d1113dd80086e045f961498c860021b7557e4d0f72f5a1b7557e4d0f72a48270022c86dd55f9343dda4786dd56d5a84d0f770021b755343dc8210980086e0e5f9343dcc86002477fdce5f8f732180086dd55f9343dc7c6
  | 6, 3, 3 => 0x21b851d54d0f732180086dd568d7e3dc5b6002477c9ce5f93432180086dd56697e4d0f760021b7557e4d0f70c180086dd55f9693dcc860021b755a85f9664d180086dd55f9343dcad60021b7dd7e4d0e9321a3386df77557e4d0c87001d55f9664d0c80398008d1d55f9644d0c860021b5f9343dcb90918009061b7557e4d0f760021b70da84d0f709180086dd56b5995f9346
  | 6, 3, 4 => 0x22886dd55f9343dd80086dd55f9594d0c860021b7ad7e4d0f73218008fa0f5f9343dcc860021b7dd7e58ce932180086e045f92632070691e348b9d55f9343ddc0086dd55f934410c860021b7557e4d0f7071a4786df75f96a4d0c870021b755213dcc809d80086dd57257e4d0c860021b755343ecf732180086dd5631343dc2f60021b755343dcb91098008ba1b8097e4d0f76
  | 6, 3, 5 => 0x21b7557e525341c180086dd5659343dca960021b755a85f96a371800755bb5f8f73200e60021b5f9343e4f7321800755b56a1343dc0e6002347d57e4d0ee3218007557e5a8dc3200e60021b7557e4d10c32180086dd56d5a84d0dc60021b755343f0c80e180086e025f8f73205b60021b83dbb5c0f732180086d7e4d9343dcc860021b7557e4d0f731d8008ba1b7557e3dc5b6
  | 6, 3, 6 => 0x17e4d0c81c02403980086dd56117e3dcc868c21b755b55f934321c0086e0e68d7e4d0f760021b80d7e4d0f732180086ded70d7e3dcc860023486dd55f96732180086dd56fda35f8f760021b7557e3dcd51418008fa0f755343dcc860021b755904d0f72cd8008fa2e7557e4d0f760021b5f9373dcc807d80086dd56eda85f8f7686e047557e508f7321c0086e045f9613dcc86
  | 6, 3, 7 => 0x21b7fdd56a17e3dd8007557e4d0f70d40e60023e7557e3dcc816d80086dd55f9343dcbc60022e86dd56fd7e3dd80086df47557e4d0c860021b755343dcac0bd80086dd55f95c3dcc860023a7557e4acc81c18007fdd55f8f73200e60021b755a84d1143dd80086da85f9341c02460021b7557e599343218007557e4d0f70380768e61b811d55f8f7321c0086df55f9343dc826
  | 6, 3, 8 => 0x21b7557e4d0f714580086d7e585343202460021b755a84d0f72bd80086d7e3dc8216c2460021b755c06a1343dd80086e067557e4d0f760021b7557e574f732180086dd56a1341c04260024774d7e4d0f732180086dd55f9343dcc360021b755b24d11b3dd800755c04d0f73200e60022286d7e4d0f70918008fe0c755343dcc860022e86e0e5f9343dd80075534320701080e6
  | 6, 3, 9 => 0x21b641343dcc809180086dd56c9343207060021b754f72085b10980086dd55f934378c860021b4d0f71083509180086dd55f9423dc7b60021b8397e3dcc816d8008ba1b7dd7e4d0e96001f27557e4d0c803980088a1b755343dc4260021b7557e4d0f719980086dd5715c04d0f760021b835e7755343dd80086dd562d7e4d0f760022e86ded5f9343dd80086dd55f9503dcc86
  | 6, 3, 10 => 0x21b7557e4d0f726d80086dd56a17e4d0f460021b755b85f93439980086e0f6b5704d0c860021b7557e4d1023dd80086dd56ed7e3dcc860021b755b56a1343dd80086e0d755343dc8260021b7557e5a8dc32180086df75f95f4d0c860021b5f93446cf709180086dd5585343204260021b85dd55f8f732180086df2755a85f93460023f755764d0c81c180086d834d0f7320216
  | 6, 3, 11 => 0x21b7557e4f4c81a180086dd55f9343dc0760021b755b75f9343dd80086dd56a17e59cf760021b5f9343207009180086dd56b5a85f93460021b5f934478980918007557e59cf73200e60021b7dd7e3a4c816d80086dd54d11b3dc4260021b7557e3dcc80a98007557e4d0f7038086001d56b57e4d0c80398009021b7557e4d0f760021d86dd55f9343dd80086ded5f8f73205b6
  | 6, 3, 12 => 0x21b755b16a17e4d180086e0e6fd7e3dcc860021b7557e4d0f70d580086dd54d11e2604260021b7857e4d0f72cd80086dd57297e3dcc860021b7557e5a92e3218009063e7557e4d0f76001d56c57e4d0c803980086d7e4d0f72a42460021b7557e3dcdf32180086dff7557e3dcc860022e7557e4d11a3dd80086dd56317e4d07060021b6657e4d0f709180091dfd5f9343dcc86
  | 6, 3, 13 => 0x2045f9263dcc803980086dd56a1343dc3560021b7557e5a8ec3218008e9d56f97e3dcc860021b755965f9343dda1b7ddd57357e4d0c870021b755343dca910980086dd55f9342e07060021b755994d0f71098008d1d55f9343b88260023f755b04d0f732180086dd56bda84d0f760021b755c04d0f732180086dd55f8f72844d60021b5f934444f709180086dd54d0c81c0426
  | 6, 3, 14 => 0x86dd55f9343dca9235c0086dd55f9343d0c860021b7ddd55f96332180086e025f9664d0c860021b5f9343dcce09180086dd5645343dcc860023486dd56c934321a478ba1b8117e4d0f770021b7c9d55f93432180086e046a17e498f760021b7557e4d0f706980086dd55f934478e6686dd564d343dcc8209c008ba1b7557e5993460021b75534444f71098007557e4d0f8320096
  | 6, 3, 15 => 0x21b7557e561343dd8006a17e4d0f70900e6001d55f9343dc990398008b9d55f9343dc8560021b755a84d0f71ad80086dd55f9673dcc860021b755965a9343dd80086dd55f9343dc0860021b755ad5f93432180086dd55f9663205b600247739343dcc81098007557e4d0f70380c60021b7557e4d0f734da2786e047557e3dcc870021b755a55f9343dd8007557e525343dc0e6
  | 6, 4, 0 => 0x24286dd55f9343d180086dd55f934414f760021b755a84d0ac1c18008e9d56a17e4acf760022e86dd56ed7e3dd80090a1b755b54d0f760021b755cb4d0f732180086dd56c57e4d0c860021b7557e4d1061e980086df55f93446cf760022e86dd55f96a37180086d7e4d0c82682460021b7557e4d1083dd80086dd5735a84d0f7686dd55f9633dcc8209c0086dd55f93c4d0c86
  | 6, 4, 1 => 0x21b7557e3dcc808180086dd56d5a83dc5b60021b7b97e4d0f732180086df55f9343207060021b8117e498f73218008ba1b5f9341c02460021b7557e4d0d61c180086dd84d0f73203e60021b8460d755343dd8007557e4d0f73204660021b7dd7e4d0f5321a1b7e1d55f9343dcc870021b755bc4d0f732180086e04755c36a0f76001d56a1343dc4203980086dd56f5a84d0f76
  | 6, 4, 2 => 0x21b5f8c81c05b09180086dd55f9494d0f760022e86dd5701343dd80086dd55f8f7320296002217557e4d0c81bd8007557e3dc5b0380860022e86dd54d0701098008fdd56a1764d0f760021b755b26a1343dd80086dd55f9534d07060021b755343dcc80a18008ba1b7fdd55f8f760021b76dd55f934321800755b24d0f73200e60021b755964d0f732180086dd570d343dc2f6
  | 6, 4, 3 => 0x21b754c81c05b1098008fe0e5f9343dcc860021b7557e4d0f72658008ba1b7c9d55f93460021b7557e3dc5b0d58005f9343dcc80900e60021b7557e3dcc80f580086dd55f96d4d0f760021b7557e4d0f713d80086d704d0f73200f60021b755a84d0f70ad80086dd55f8f716c0760021b7557e4d0f70318008f9d56ed7e3dcc86002477c17e4d0f732180086e02701343dcc86
  | 6, 4, 4 => 0x86dd54d0f73201160023286dd56d53432180086dd55f8f73206a60021b835d54d0c81c18008e9d55f92b3dcc86001d55f9342087003980086dd5700f73205b6001d56317e4d0f703980086dd564d343dcb360021b7b57e5a93432180086da85f9343dc246
  | 7, 0, 0 => 0x21b7557e4d0f72088170021b755bf5f9343dcc870021b8117e4d0f73202470021b5f9343dcc80900e70022286dd55f9343dcc870022e86dd570d7e4d0f770021b755ce5f9343207070021b7557e498f73205b70000086dd56a1343dc4260021b755a85f9343dce970021b7557e4d0f73205d70021b755a85f93432070700000755343dcc81080e60021b7557e4d1233dcc87001d55f9343dce93200e70022e86dd55f9343dc827
  | 7, 0, 1 => 0x22e86dd55f9343dca170021b755343dcc81083570021b755c35f8f73205b70021b7557e5c1343dcc870021b811d54d0f73204270021b755343dcc81080e70021b7557e4d0f73205a70021b7557e5a9343dca970021b7557e5d9343dc827000008fdd55d9343dcc860021b7557e4d1063dc8270000086dd56c9343dcc860023a86dd55f92b3dcc870021b7557e4d0f73206570021b7557e3dcc82085b70021b7557e5a934320707
  | 7, 0, 2 => 0x21b7557e3dcc82845b70000086dd56317e4d0f76001d55f9343dcc80380a70023f86dd55d9343dcc870021b5f9343dce43202470021b7b57e4d0f7370c870021b7557e4d1293dcc870000086d7e4d0f732024600247755ce5f9343dcc870021b771d55f9343207070021b7557e4d0f73205870023286dd55f9343dcc870021b7a9d55f9343dc8270021b7557e3dcd53205b70021b7557e4d11b3dcc870021b7557e4d0f73b8827
  | 7, 0, 3 => 0x86dd55f9343dcb860021b7557e4d0f7320a970021b755343dce43204270022e86dd55f9343dc5b70022a86dd55f9343dcc870021b785d55f9343dcc870021b755995f9343dcc87001d55f9343dcc82f80e70021b5f9343dcc80901d7001d56057e4d0f73200e70000086dd54d0f73204260021b7557e5d1343dcc870021b7557e4d12d3dcc870021b7557e4d0f73a4c870000086dd55f9342087060021b7557e4d11e320987
  | 7, 0, 4 => 0x21b5f9344acf73202470021b7557e58cf73a4c870021b7557e4d1173dcc870021b7557e4d0f73a0c870023a86dd55f93432070791e1b7557e5a9343dcc880021b755d05f9343dcc870021b83dd55f9343207070021b7557e3dcc816c5370023486dd55f96a4d0c870021b7557e4d1113dcc870021b7557e4d0f733cc870021b7557e4d0f73209e70021b7ddd55f9343207070021b755a85f9343dcbe70021b7557e4d0f7320277
  | 7, 0, 5 => 0x24886dd55f9343dcc870022e86dd55f9704d0f770021b7557e4d0f73207e70021b7557e4d0f73200a70021b7557e4d0f73206170021b7557e509343dcc870021b755a85f9564d0f770021b755344acf73204270021b7557e4d0f7320bb7001d55f9564d0f73200e70021b7557e4d0f72cc9870021b7557e4d10a3dcc870021b7557e5bd343dcc870021b83d7e5c1343dcc870021b755a85f934484f77001d55f934484f73200e7
  | 7, 0, 6 => 0x21b755ce6a17e4d0f770021b7557e4d1073dcc870021b5f9343dcc81082470021b755a85f9343dce67001d57397e4d0f73200e70023486df77557e4d0c870023986dd55f9343dcc870021b755b55f934390c870021b7557e4d0f7320be70021b755815f9343dcc870021b7dd7e4d0f73a4c870021b7557e4d0f7320ab7001d56a17e4d0f73200e70024786dd55f9343dc8270000086dd56a1343dcac60021b83dd55c1343dcc87
  | 7, 0, 7 => 0x22e86dd55f9343207070021b7557e4d11e32070791e1b7557e4d0f73d4c880021b755a85f96a4d0f770021b7557e5c0f73205b70021b5f9343dcc82cc2470021b755835f9343dcc870021b7557e4d1323dcc870021b7557e3dcc816c5a70021b755bb5f9343dcc870021b7559f5f9343dcc87001d55f96a4d0f73200e70000086df55f9343dcc86000008ba1b5f9343dc24691e1b7ddd55f9343dcc880021b7557e5a934370c87
  | 7, 0, 8 => 0x21c86dd55f9343dcc870000086d7e3dcc816c2460021b7557e57d343dcc870021b755343dcc82cc4270021b7557e4d1213dcc870021b7557e3dcc816c5870021b755d25f9343dcc870021b831d55f9343dcc870021b755343dcc8108247000008ba1b755343dc4260022e86dd55f9344b4f770022e86dd55f9343dce970021b869d55f9343dcc8791e3a86dd55f9343dcc880000086dd55f9534d0f760021b5f9343dcc8260247
  | 7, 0, 9 => 0x86dd53dcc816c4260021b7557e3dce93205b70021b7557e5b9343dcc870022e86dd57417e4d0f770021b7557e4d11b3dcee70021b7557e4d10d3dcc870021b7557e4d0f73209670021b7557e559343dcc870021b755b55f9343dc8270021b7557e4d0f7384c870021b755343dcc82604270021b755895f9343dcc870021b7fdd55f9343dcc870021b7557e4f5343dcc870023e7557e5c1343dcc870021b755935f9343dcc87
  | 7, 0, 10 => 0x21b7557e4d0f73207a70021b7a9d55f9343207070023f86dd56d5343dcc87001f77557e4d0f73200e70021b755ce5f9343dcc870021b7557e4d1303dcc87000008b9d55f9343dcbe60021b7557e4d0ee3207070000086dea5f9343dcb360021b7557e4d0f7398c870021b755a85f9343dcc870021b7557e599343dcc870000086e0d755343dcc86000007557e4d0f72080e60021b7557e5d9343207078fe1b7557e4d0f7370c88
  | 7, 0, 11 => 0x21b755c35f9213dcc87002488ba1b7557e4d0f770023a86dd56a17e4d0f770000086dd55f9343dc2f60021b811d55f9343dc8270023a7557e4d0f73200e70021b7557e4d0f72080e70021b7557e4d10e3dcc870021b83dd56a17e4d0f770021b7557e5a9343dcc870020f7557e4d0f73200e70021b7557e4d0f73acc870021b755865f9343dcc870021b7ddd56a17e4d0f770021b7557e54d344acf770021b755aa5f9343dcc87
  | 7, 0, 12 => 0x21b7557e4d0f73c4c870024a86dd55f9343dcc870021b771d55f9343dcc8786dd55f934498f73208280021b5f9343dcc80902370000086de77557e4d0f760021b7557e4d0f738cc870021b755a86897e4d0f770021b755b86a17e4d0f770024286dd56a17e4d0f770021b7557e5a8f7370c8786dd55f9343dcdc320828000008d1d55f9343b8c860021b755b05f9343dcc870022e86dd55f9343dcbe70021b7557e59d343dcc87
  | 7, 0, 13 => 0x21b5f9343dcc82b02470022e86dd55f934484f770023486dd55f9343b8c870021b8117e4d1263dcc870021b7557e4d0f73908270021b7557e558f7320a170021b7557e5cd343dcc870021b7557e4d0f73206270022186dd55f9343207070000086dd55f9343dc8260022786dd55f9343dcc870021b5f9343dcc81c02470021b811d55f9343dcb970021b755343dcc81083b70021b7557e3dcc82f85b70021b7557e4d0f73208c7
  | 7, 0, 14 => 0x22e7557e4d0f73200e70000086dd570da84d0f760023a86dd55f9343dcc870021b7557e484f73205b7001d55f934478f73200e70021b755343dcc82b04270021b7557e5d5343dcc870021b7557e4d0f73d4c870021b83dd55f9343dcc870021b7557e4d0fa3dcc870021b7557e4d0f73207b70022e86dd55f9564d0f7786dd570d7e4d0f73208280021b755343dcc81c04270021b7ddd55f9343dcc870023086dd55f9343dcc87
  | 7, 0, 15 => 0x21b755a25f9343dcc870021b7557e515343dcc870021b755b85f9343dcc870022e86dd57397e4d0f770021b7557e53d343dcc870021b7557e4d0f73204070021b7557e4d0f73202670021b7557e558f73205b786dd55f9343dcc82848280024286dd55f9343dcc870022e86dd56a17e4d0f770021b7c9d55f9343dcc870024786dd55f9343207070021b7557e4d0f73200070021b755a85f934478f770000086dd55f9343dcb96
  | 7, 1, 0 => 0x21b755865f8f73205b7001d55f9343dcee3200e70021b755bb5f9703dcc870021b755a85f9764d0f770021b755ce5f8f73205b70023486d7e4d0f7320247001d55f9764d0f73200e70021b755a85f8f73205b70021b755ad5f9343dcc870023d86dd55f9343dcc870022e86dd55f96a4d0f770021b7557e4d0f73209470021b7557e4d0f73201b70023a7557e4d12b3dcc870021b7557e4d12b3dc8270021b809d55f9343dcc87
  | 7, 1, 1 => 0x7557e4d0c81c00e60021b7557e4d0f7320a070023a86dd570d7e3dcc870021b7557e4d0f72084270021b7a9d56a17e4d0f77001d55f9343dcc80380970021b7a5d55f9343dcc870021b755b55f934320707001ea7557e4d0f73200e70021b755a85f9343dcee70023486dd54d0f73204270021b755a35f9343dcc870021b7557e4d1283dcc870021b7557e4d0f73200370021b7557e5a8f73205b70021b755b15f9343dcc87
  | 7, 1, 2 => 0x88a1b7557e4d0f760021b839d55f9343dcc870021b7557e4d0f7344c870022e86df77557e4d0f770021b7557e4d0f72608270021b7557e4d0c81c06f70023f86d7e4d0f73202470021b849d56a17e4d0f770021b7557e4d0f73b4c870021b7557e4d0f73201f70021b7557e4d0f72cc8270000086dd56a17e4d07060021b755343dcc81083e70022e86dd55f9343dcc870021b7557e4d0f72082470021b7557e4d11e3dcc87
  | 7, 1, 3 => 0x21b7ddd55f8f73205b70021b7557e4d0f73ccc870024b86dd55f9343dcc870021b7557e5d9343dcc870023a8ba1b7557e4d0f770021b811d55f9343207070021b5f9343dcdc3202470021b7557e4d1063dcc870021b7b5d55f9343dcc870021b7557e4d0c81c00e70000086dd55f9614d0c860021b7557e579343dcc870023f86dd54d0f73204270022e86e0f7557e4d0f770000086dd55f8f72085b60021b7557e4d0f7320817
  | 7, 1, 4 => 0x21b7a9d55f9343dcc870021b799d55f9343dcc870022086dd55f9343dcc870021b795d55f9343dcc870023486dd56d57e4d0c870021b755343dcdc3204270021b83dd55f8f73205b70021b7557e4d0f73b8c870021b7557e4d0f72cca170000086dd55f93446cf760021b5f934498f73202470000086dd5641343dcc860021b7557e4d0f7320387002428ba1b7557e4d0f770000086dd54d0f71083560021b7ddd55f9343a4c87
  | 7, 1, 5 => 0x21b70d7e4d0f73202470021b849d55f9343dcc870021b7557e4d0c81c06b70000086dd55f9343207060021b7557e4d1243dcc870000086dd55f9344789860021b7558c5f9343dc8270021b761d54d0f73204270021b75534498f732042791e1b755b55f9343dcc880021b5f9343dcc82082470023a86dd55f8f73205b70021b7557e4d0f73200970021b7557e4d0f72849870021b7557e535343dcc870021b755ad5f9704d0c87
  | 7, 1, 6 => 0x21b5f9343dcc82842470021b7557e4d0f73207970021b7557e4d1113dce470021b5f9374d0f73202470021b755c34d0f73204270021b7e9d55f9343dcc870000086dd55f934444f760024786dd56a17e4d0f770021b7557e4d0f73205070000086dd55f9343dca960021b78dd55f9343dcc870000086dd56657e4d0f760021b755343dcc8208427002477557e4d0f73200e786dd55f9343dce93208280021b7557e4d0e4320707
  | 7, 1, 7 => 0x21b755b56a17e4d0f770021b7557e4d0f72b08270021b7557e478f73205b70021b7557e4d0f7320977001d56d57e4d0f73200e70021b7557e4d12b3207070021b755b55f934370c870021b7557e4d0f72087070021b755343dcc8284427001d55f9343e0f73200e70021b755a35f9764d0f770000091dce5f9343dcc860022186dd55f9343dcc870022e86dd55f934478f770021b7557e4d0f73207670021b755394d0f7320427
  | 7, 1, 8 => 0x21b7557e4d0f7388c870021b755343dcc816c4270021b7557e4d1143dcc870021b7557e4d0f7364c870022e86dd55f9343dcee70024786dd55f9343dcc870024786dce5f9343dcc8700000755a85f9343dc0e60021b7557e4d0f72087d70022e86dd55f9764d0f770021b5f9343dcc816c2470021b755343f0f732042786dd55f9424d0f73208280022e86dd55f8f73205b70023386dd55f9343dcc870021f86dd55f9343dcc87
  | 7, 1, 9 => 0x21b7557e4d0c81c0247000008ba1b7557e4d0706002047557e4d0f73200e70021b7557e4d0f73207270021b7557e4d0f7320af70021b755c05f9343dcc870021b7557e4d0c81c04270021b7557e56d343dcc870021b779d55f9343dc8270022b86dd55f9343dcc870021b7557e5d8f73205b70021b755904d0f73209870021b7557e4d0f73204d70023686dd55f9343dcc8786e04755b55f9343dcc880022e86dea7557e4d0f77
  | 7, 1, 10 => 0x21b7557e4d0f73209f70021b7557e4d0f83dcc870021b7557e4d0c82607070023486dd55f9343dc8278fe1b7557e5a9343dcc880021b7fdd57397e3dcc870021b7a9d55f8f73205b70021b7557e4d0f73202170021b811d56a17e4d0f770022086dd55f8f73205b70021b7557e4d0c82cc7070021b755a85f9343dc0e70021b7557e551343dcc870021b7557e4d0f73209570021b7557e3dcee3205b70021b7557e4d0f7320b27
  | 7, 1, 11 => 0x86dd56a17e4d0f76001d55f9343dce43200e70021b769d55f9343dcc870021b755be5f9343dcc870021b7c9d57397e4d0c870021b755b56a1343dcc870021b8397e5d9343dcc87000007557e4d0f73200e60021b7557e3dcc816c5070021b755bf5f9763dcc870021b7557e4d1193dcc870000086e0f5c1343dcc860021b5f9704d0f73202470021b7ddd55f96a4d0c870000086dd55f8c81c05b60021b755b55f9343dcc87
  | 7, 1, 12 => 0x21b7557e4d0f73200770021b5f9343dce93202470021b755af5f9343dcc8786dd55f96a4d0f73208280000086dd56d534390c860023f86dd55f9343dc8270024786e0f5f9343dcc87001d55f9343dcc80380870021b7557e4d0f73206f70021b755a85f9343dce470021b7557e4d0f73209370021b755704d0f73204270024786df75f9343dcc87001d67557e4d0f73200e70021b82dd55f9343dcc870021b7557e4d0f73205f7
  | 7, 1, 13 => 0x2368ba1b7557e4d0f770021b7557e4d1253dcc8791e1b7557e4d0f7320988001d55f9344acf73200e786dd56d57e4d0f73202b80021b7557e52534484f770021b7557e4d0f73708270021b755343dce9320427002478ba1b7557e4d0f770021b5f9343dccf3202470021b7557e4d1203dcc870021b7557e4d0f73203570021b811d55f9343dcc870021b7557e4d0f73204470021b7557e4d0f73200e70000086d343dcc8108246
  | 7, 1, 14 => 0x21b755cd5f9343dcc870021b755d35f9343dcc870021b759d55f9343dcc870021b7557e4d0f7320c570021b7557e4d0f73204770021b7bdd55f9343dcc870021b7557e4d0f7390c870000086dd55f9563dca160021b7557e4d0f73206b70000086dd55f9343dcc860021b811d55f9263dcc870024786dd55f8f73205b70021b7557e4d0d83207070000086dd564d343dcc860021b755a85f9344acf770021b7557e4d1263dc827
  | 7, 1, 15 => 0x21b7557e5e9343dcc8786df7755c35f9343dcc880021b5f9343dcc82f82470000086dd55f9633dcc860021b811d570d7e3dcc870021b7557e5e5343dcc87001d55f9343dcc81080e70021b755bd5f9343dcc870021b7557e4d0f736cc87002347557e4d0f73b8c870021b7557e4d0c82b07070021b7557e4d0f73201d70022e86dd56d57e4d0f770021b755c35f9343dc82786df77557e4d0f73208280021b7557e4d0f7320087
  | 7, 2, 0 => 0x21b859d55f9343dcc870021b755343dcc82f84270021b755a85f9343dcb370021b755c66a17e4d0f770021b755b55f8f73205b70021b81dd55f9343dcc870021b7557e4d0f72848270000090a1b7557e4d0f760021b755a85f9343dc247001d55f9343dcc82cc0e70021b811f75f9343dcc870023a86dd55f96a3dcc87001d55f9343dcc80900e7000008b9d55f9343dc0e68ea1b7557e4d0f73208280021b755a85f9343dc427
  | 7, 2, 1 => 0x21b5f934484f73202470000086dd56a17e3dc5b60021b7557e4d0f739cc870021b769d55f8f73205b70021b755a865d7e4d0f770022e86dd55f9343dc077000007557e3dcc816c0e60023f7557e5d9343dcc870021b811d55f8f7320a170021b755b25f9343dcc870021b755a85f9343dc9870021b7557e4d12b3dcc870000086dd570d213dcc860023f86dd570d343dcc870021b60d7e4d0f7320247001d55f9343dcc82600e7
  | 7, 2, 2 => 0x21b811d55f8f73205b70021b7557e3dcc816c0e70000086dd568d7e4d0f760021b75534484f73204270021b7557e4d0f73c0c870021b7557e4d0f72085b70023486dd55f9343207070021b7557e525343dcc870021b5f9564d0f73202470021b7557e55d343dcc870021c86d7e4d0f73202470022e86e047557e4d0f770021b7557e4d0f73202b70021b7f5d55f9343dcc870021b755ab5f9343dcc870022e86dd55f9343dc0e7
  | 7, 2, 3 => 0x21b7557e58534498c870021b755a84d0f73204270021b5f96a4d0f73202478ea1b7557e4d0f73205b80022e86dd55f9343dce470021b7557e4d0f7320b370021b755c65f9343dcc870000086e025f9343dcc860021b7557e4d0f73201970021b7557e4d0f7320247000008ba1b7557e4d0f760021b7397e4d0f73202470021b7557e4d1003dcc870021b7557e4d0f73204270021b6a17e4d0f73202470021b755564d0f7320427
  | 7, 2, 4 => 0x21b755a85f9343dc70791e3486dd55f9343dcc88001d55f9343dcc81c00e7000008f9d55f9343dcc860021b7557e4d0dc3207070023886dd55f9343dcc870021b7557e5c1343dc8270021b7557e3dce43205b70021b7556a4d0f73204270021b7557e4d0f7320b070000086dd55f8f73205b60021b755975f9343dcc870023f86dd55f9343207070022286dd55f9343dc8270021b755ce4d0f73204270021b7557e4d0f7320987
  | 7, 2, 5 => 0x21b7dd7e4d0f73202470000086dd56fd7e3dcc860021b7557e4d0c82087070021b7557e4d11c3dcc870021b7558c5f9343dcc870021b755b15f9764d0c870021b755a85f9343dcac70021b7557e59cf73b8c87002478fdd55f9343dcc870021b7557e4d11f3dcc87001d55f9343dcc82b00e70021b8097e4d12b3dcc870021b7557e545343dcc870000086d7e4d0f72082460021b7557e4d1263207070022e86dd55f9344acf77
  | 7, 2, 6 => 0x86ded5f9343dcc860021b7c1d55f9343dcc870021b7557e4d0f73200f70021b755c35f9343207070021b7557e4d0f73200570021b7557e4d0f7320b870021b83d7e4d0f73202470022e86dd55f9343dcf070021b5f9343e8f73202470021b7557e4d0f7320aa70023e86dd55f9343dcc870021b7557e4acf73205b70021b7557e585343dcc870000086dd54d0f72084260021b7557e4d0f73a48270000086e0e5f9343dcc86
  | 7, 2, 7 => 0x21b7557e4d0c82847070021b5f9343dcc80901b70022e86dd55f9343dcb370023a86dd54d0f73204270021b7d5d55f9343dcc870021b7557e4d0f73202370022e86dd55f9343dc247001d55f9343dcc80380b70021b7557e4d0f7360c870021b7557e4d0f73203b70021b83dd54d0f73204270022e86dd55f9343dc4270021b7ddd55f9343dcb870000086df75f9343a4c860023a86d7e4d0f73202470021b7ddd54d0f7320427
  | 7, 2, 8 => 0x21b7557e3dcc816c247000008ba1b7557e3dc5b60021b7557e4d0f7320ac70021b835d55f9343dcc870021b7557e400f73205b70021b7557e3dcc816c4270023486dd56a17e4d0f770021b755343dcc8108407001d55f9343dcca3200e70024486dd55f9343dcc870022e86dd55f9343dc9870021b7557e4d0f73207070021b7557e4d11e3dc987002347557e4d0f73200e70021b7557e4d0c81c06870021b7557e4d0c81c06d7
  | 7, 2, 9 => 0x23f7557e4d0f73200e70021b7ddd56d57e4d0c870021b7557e4d0f73207470021b835d5739343dcc870021b7557e4d0c81c05b70021b7557e4d0f72f8827001d55f9343dcc80380d70021b755a84d0f7320ac70021b7557e4d0f73207d70021b7557e3dcc82605b70021b7557e4d0f72087e70021b7557e519343dcc870021b7557e5e1343dcc870021b7557e3dcc82cc5b70021b7557e509343dc8270022586dd55f9343dcc87
  | 7, 2, 10 => 0x21b7557e4d1213dc8270021b755b24d0f73b8c870022e86dd54d0f73204270021b755a85f9343dc2f70021b7557e54d343dcc870021b75534478f73204270021b7557e4d0f73200b70021b5f9343dcc80901f70021b7557e4d11a3dcc870024786e045f9343dcc870023f86dd56a17e4d0f770000086dd55f9664d0c860021b779d55f9343dcc870022e86d7e4d0f73202470021b7a9d55f9343dcb370021b5f934478f7320247
  | 7, 2, 11 => 0x21b7557e4d0f7320c170000086dd55f96a370c860021b755a85f934498f770021b7557e4d0c81c06570021b7557e4d0f7320567001d55f934498f73200e70021b755343dcd13204270021b5f9764d0f73202470021b7557e559343dc8278fe1b811d55f9343dcc880021b7557e4d0f73201570021b7557e4d0f7328c870021b755a85f9343dcdc70023c86dd55f9343dcc870023486dd55f9343dcc87001d55f9343dcdc3200e7
  | 7, 2, 12 => 0x22e7557e4d0f7320be70021b755343dcc81083870021b755995f9704d0f770021b7a97e4d0f7320b370021b7557e599344acc870021b7557e4d0f73200d70021b755a85f9343dc8270021b7a97e4d0f73202470021b7557e5c1343207070021b755764d0f73204270000086dd56ed7e3dcc86001d55f9343dcc82080e70000086dd56d5a84d0f760021b7557e4d0f73203e70021b79dd57397e4d0f770021b5f9343dcee320247
  | 7, 2, 13 => 0x21b755c36a17e4d0f770021b7557e4d0f73208570021b7a9d54d0f73204270021b7557e4d1153dcc870023f86dd55f9343dcc870000086d7e4d0c81c02460021b7557e5ed343dcc87001d570d7e4d0f73200e70021b7557e4d0f72087a70021b755343dcee3204270021b7557e4d0f73208a70021b7557e4d0f7320067000007557e4d0f70380860021b755d15f9343dcc870021b755ce5f9343dc8270022e86dd55f9343dc707
  | 7, 2, 14 => 0x1d55f9343dcc82840e70000086dd5701343dcc860000086dd54d0c81c04260021b7557e4d0e93207070021b7557e3dcc81c05b70000086dd55f9343dc356001d55f9354d0f73200e70021b811d55f96a3dcc870021b7557e4d0f73202f786e047557e4d0f73208280022e86dd55f9784d0f770000086dff7557e3dcc860021b7557e559343dca170000086dd55f9343dc0760022e86dd55f9343dcac70021b7557e5a9343dc827
  | 7, 2, 15 => 0x21b755b54d0f7390c870021b7557e4d0f7368c87002428fe1b7557e4d0f770000086df27557e4d0c860021b7557e591343dcc870021b761d55f9343dcc870021b79dd55f9343dcc870021b7557e4d1263dcc870021b7557e4d12a3dcc870021b7557e58d343dcc8786e0f7557e5a9343dcc880021b7557e3dcc82b05b70021b755a85f9343dca170021b7557e4d0f70380870021b7557e4d0f7370c870021b7557e4d0f7320487
  | 7, 3, 0 => 0x21b83dd55f9343dc8270021b755c04d12b3dcc870021b7f1d55f9343dcc870021b7557e4d0f72087b70000086dd55f9673dcc860021b755c35f9343dcc870021b755a85f9343dc5b70021b7ddd55f9343dc8270000086dd55f9343dc0860000086dd56b57e4d0c860023c8ba1b7557e4d0f77002348ba1b7557e4d0f77001d55f9343dcc816c0e70021b7557e4d12e3dcc870021b755c34d1213dcc870021b7557e4d0f7320827
  | 7, 3, 1 => 0x21b755c35f8f7370c870021b7557e4d5343dcc870021b7557e4dd343dcc870021b7557e4d0f7320b970023486dd55f8f73205b70021b755c36a1343dcc870021b7d57e4d0f73b8c870021b7557e4d0f73209070000086dd56c57e4d0c860023a86dd55f9343dc8270021b755934d0f7320a170021b7557e4d0f73b0c870021f86dd54d0f73204270024786d7e4d0f73202470021b7557e4e5343dcc870021b7557e4d0f7354c87
  | 7, 3, 2 => 0x21b7557e4d0fc3dcc870023f86e0f755343dcc870000086e045f9263dcc860023f8ba1b7557e4d0f770021b7557e4d0f7320c478fe1b7557e4d0f73204280021b7557e4d0f73206870021b7557e4d0f73206d70021b7557e3dcc816c5670024786dd54d0f73204270023a86e047557e3dcc8791e1b7557e4d0f73a4c880021b755a85f93448cf770021b7557e4d0f7320a170024686dd55f9343dcc870021b7557e4d0c82f8707
  | 7, 3, 3 => 0x22e86dd55f9343dcdc70023f86dd55f8f73205b70021b755a85f9704d0f770021b755b95f9343dcc870021b7557e4d1213207070000086dd55f9494d0f760021b6d57e4d0f73202470021b7557e531343dcc87001d55f9704d0f73200e70021b7557e4d0f7320c270021b7557e4d0f73205370024986dd55f9343dcc870021b755905f9343dcc870021b7557e4d0f71083570021b7557e549343dcc870021b5f9343dcc8090217
  | 7, 3, 4 => 0x21b7557e3dcdc3205b70021b7557e4d11e3dc827000008e9d55f92b3dcc8686dd55f9343dcc82084280000086da85f9343dc2460021b755b54d0f7320427000005f9343dcc80900e60022e86dd55f934498f770021b7557e559343207070021b7557e4d0f73201270021b755895f9343207070021b7557e4f5343207070021b7ddd55f9343209870021b755a65f9343dcc870021b7557e4d0f73205b7
  | 8, 0, 0 => 0x8ba1b7557e4d0f7321e1b7557e4d11e3dcc878ea1b7557e4d0f7321e1b83dd55f9343dcc8786df77557e4d0f7321c0086dd55f9343dc82686dd55f96a4d0f7321e1b755ce5f9343dcc8786dd56a17e4d0f7321e1b7557e559343dcc8786dd55f934484f7321e1b7557e4d0f7320be70021b755343dcc8109a1b7557e4d0f73a4c870021b5f9343dcc8091a1b7557e5c1343dcc87
  | 8, 0, 1 => 0x86dd55f9343dcc8091c008ba1b7557e4d0f7686dd55f9343dcc8109e1b7557e4d12b3dcc8786dd55f9343dce4321c0086dd55f9343dcc8686e047557e4d0f7321e1b7557e4d0f73200e70021b755a85f9343dd8007557e4d0f73200e686dd56d57e4d0f7321e4786dd55f9343dcc870021b7557e4d0c81c1a1b7a9d55f9343dcc8786dd55f9343dcee321e1b7557e5d9343dcc87
  | 8, 0, 2 => 0x21b7557e4d0f73205b786dd55f9343dcc8285e1b755c35f9343dcc8786dd55f9343dcc8209e1b7557e4d1263dcc8786dd55f9343dcdc321e3f86dd55f9343dcc878d21b7557e4d0f7321e1b7557e4d0f7320ac786dd55f9343dcc81c1c0086dd55f8f73205b686dd55f9343dcc8261e1b7557e4d0f7320b37
  | 9, 0, 0 => 0x86dd55f9343dcc86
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
  | 0, 0 => 0xff8638e7c440071ffe078f00003fe07fe03c03ffffffffff00fffe0001ffc0001e00000ee00ff860001c44000007ffffff
  | 0, 1 => 0xff00000001ffc03ffffffffff00fffe00000000001e7fff8ee000001fffe00003f007e007f000e38007e1c3c0001e71c60ee
  | 0, 2 => 0xff1c7ff81e3c3fc0007ffffffff0001f81e3c3fc0ff81ff80fff0001ffffffffc00001ff80ffffffe0001ffffc0007ffffff
  | 0, 3 => 0x1f801fc0038e001f870f00000007e1c3fc001e71c60eef00001c7183b83ffe18e39f110f000038e7c47fc0007fff8ff
  | 0, 4 => 0xff03fe000003ffffffffffffffffffe0000003fc0007ffffffff00000000000000007fff800000001fffe00003f007e007f0
  | 0, 5 => 0xfff860001c47fc71ffe078f0ff1c7ff81e3c3fffff80007ffff1c7e00003c3fc0ff81ff80fff03fe07fe03ffffff80007ff
  | 0, 6 => 0xf00079c7183bbc001e71c60eef0007800003bbfffff80007f1fffffe0001c7ffffff80007110fff8638e7c443ffe18e39f11
  | 0, 7 => 0xfffe000000003fff800000000fc01f801fc003f007e007f000fc000001fc0038e001f870f00e38007e1c3c038e0000070f
  | 0, 8 => 0xffffffffffffffc000000000000fffffffe003ffffffffffffff0001fffe003fffff80007ffff007800003bbfc0000000000
  | 0, 9 => 0xfff8600e7c443ffe18e39f110f038600e6007fc01ffe078f0ff007e07fe03ffc71ffe078f0ff03fe07fe03ffc01f8007800
  | 0, 10 => 0x1fffe0000000001ff80000038007e1c3c038e001f870f00038007e003fc001e01c60eef00079c7183bbc001e01c600e
  | 0, 11 => 0xff03ffffffffc000fffe007f0ffffffffffffffff007e007f0ff03fe07fe03ffc000000000000fffe0000000000ff8000000
  | 0, 12 => 0xf00079c0183bbc001e71c60eef00079c0183803ffe18e01f110fff8638e7c443c7018e01810fffffe07ffffc03f0001ffff0
  | 0, 13 => 0xff0000000000003fff8000000001c7e0000000000007fff800000001f81e000007007e007f000fc01f801fc0007007e000f0
  | 0, 14 => 0x1f81ffe03ffffffffe07fff00e381f81fc3ffc71ffffffff001c7e07e1c3fffffffffffffffe38007e1c3ffc71ffe078f0
  | 0, 15 => 0xff8600e1c0403fe1800000000000038e600003fe00e3871100fc003801c40038e00038701ff1ffffffe3fc007ff8000000
  | 1, 0 => 0xffff863fffc7ffffe18e39fff0fffffffffffc3c01e71c60ee0ffffe38e7ffc3ffe18e39f110f0000000000003fe18e00710
  | 1, 1 => 0x3ffe003c3f1e0fc671efffffe38ffc47fffff8e39ffff0007838e63bbfffe1ffffffff0ff87c7183bbfffe1fe3fff1
  | 1, 2 => 0x700000000000000000fffffff8fffc4000007e3f800f0e3f9c0f9f87fffff8ffff1f
  | 1, 3 => 0x70000000f1c063f0607bfffff81c07fff0007807003b80000001f870f000079c7183b80000001c000e
  | 1, 4 => 0x7000383c0e1f0398e1ffffffc001fffc001e70000ee000001f801fc00001e71c60ee000001c000380000000000000
  | 1, 5 => 0x1c7180383ffe1f1c6711000079c7183b80000071c60000000000000000000000000000000001c7003b80000070000e0
  | 1, 6 => 0x7800000003c01e0e39f11f0007800003b80001e71c60ee0000780000000000000000000000001c7183b80000071c60e0
  | 1, 7 => 0xf0007800003bbc00000000000000079c7183800001e71c600e000079c7180000001e71c00ee000079c0003800001e01c000e
  | 1, 8 => 0xf00079c000383c001e01c000ef000780000003c000071c6000f00001c7003bbc000070000e0f00000070003bc3fe18e39f11
  | 1, 9 => 0xff0079ffffffffc01e71c60eef00079fffe3bbfc01e7fc78feff0079c7fe3bfc3fffffffffff00079fffe3bbc001e71c60ee
  | 1, 10 => 0xff0079c7183bbc001e7fc78eeff03ffc7fe3bffc01e71c60eef00079c7fe3bbfc01ff1c78eeffffffc719ffffc01e71c60ee
  | 1, 11 => 0xfc000001fc0038e0000070fffe001ffffffc03800000070000000000000000380000000000000000000003fc71fffc78fe
  | 1, 12 => 0xe00007e1c000000001f800eff1c7e07e03c00000001f8000000000000000000000000000000e0000701c3bff81f8007f00
  | 1, 13 => 0x1c7ff81e3c000000000000000e38007e0000038e0000070000e380070003bff8e07e078f000e3800000000000000000000
  | 1, 14 => 0xe38007e1c3c038e0000070000e38000000000000001f800e00000007e00000380001c070e00e0000001c000000001c000e
  | 1, 15 => 0xff03fe07fe03fff8ff81ff80f00e38007ffc3ffffff81f87fffffffe0001fffff8e07ffffffff0001ffffffc03ffffffffff
  | 2, 0 => 0xe001c001f803ffe18ff9f1f0fff8638e7c4403fe181f870f0fff8638e7c443ffe18ff9f110fff8638e7c47ff8ff81fff0f
  | 2, 1 => 0xf00079c7183b80000071fe00000e381c7e1fbc038e001f870f00e38007e1c3fc381e71c67eef00079c7183bbc001e71c60ee
  | 2, 2 => 0xf0e3f9c7183bbc001e71c60ee00e3f80000000038e071fe70f00e38007e1c3c038e001f870ff00079c7f83bbc001e71c60ee
  | 2, 3 => 0x3c38fe71fe7eff00079c7f83bbc38e001f870ff00079c7183bbc0000000000000e3f807e1c3c038e001f870f
  | 2, 4 => 0xfffc0007fe03c03f0000000000000000000000038007e00700000001f800383fc0fffe0000f000001f800000000000000000
  | 2, 5 => 0xe001c001f80038000000700000001c000380000ff81ff80f000000000000003f007e0000000fc000001c0003f0070000e0
  | 2, 6 => 0xfffc01ffffffffc0007ffffff00ffffffffffc03f007e007f000fc000001c0003f000000000000001f800380000007e00000
  | 2, 7 => 0xfff8638e7c443ffe1fe39f11fffc7ff81ffc3fc71ffe078f0fffc7ff81e3c003f007e07ff0fffffff801ffffffff80007ff
  | 2, 8 => 0xf00079c7183b8000007fc600000fc01ff01ff803f007e007f000fc01f801fc03ffe1fe39ff10fff8638e7c4403fe1fe007f0
  | 2, 9 => 0xf0fc79c7183bbc001e71c60ee00fc78000000003f007fc67f000fc01f801fc003f007e007f0f00079ff183bbc001e71c60ee
  | 2, 10 => 0x1ffe0003c3f1e7fc67fef00079ff183bbc3f007e007f0f00079c7183bbc0000000000000fc79f801fc003f007e007f0
  | 2, 11 => 0xff80000000003f007ff87f000fc01f801fc003f007e007f000e381ffe1c3c038e001f870f00e38007e1c3c000007ff80ee
  | 2, 12 => 0xfc01f801fc0038e001f870f000001c7003b800000000000000ff81f801fc003f007e007f000ff8007e1c3c038e001f870f
  | 2, 13 => 0x3c3ffe7ffe7fff00079c7183bbc001e7ffe0ee0fff87ffe7ffc03fe07ff87ff00ff81f801fc003fe001f870f
  | 2, 14 => 0xfffe0001ffc000000000000000001f8000000000001f8000000001c718003fc00000007ff00ffffffffffc000000000000
  | 2, 15 => 0xff87ffffc44000007fff800000001f8000000000001f80000000000000000000007e0000000000007e00000000071c6000
  | 3, 0 => 0xff1c7ff81e3c3fc0ffffff80fff03fe07fe03ffc0ff81ff80fff0001ffffffffc0007ffffff00ffffffffffc0001e7fff8ee
  | 3, 1 => 0x1fffe000000007fff800000001fffe0003ffe1fffff110fff8638e7c443ffe18e39f11ff1c7ffffe3c3fc71ffe078f0
  | 3, 2 => 0x780000000000007fff8ee000001fffe380000007fff80e000001fffe380000007fff800000001fffe000000007fff80e
  | 3, 3 => 0x79fffe000000007fff800f00079ff183b80001e7e000e0f00079c7f83b80001e01f800ef00079c7183bbc001e71c60ee
  | 3, 4 => 0xf00079c7183bbc00007fff800f00079ff183bbc001e71fe0eef00079c7183bbc00000000000000079fffe3800001e7fff80e
  | 3, 5 => 0xe381fffe000000007fff80000e38007e1c3c038e001f870f00e3800000000038007ffff00000001fffe003c001e7fff8ee
  | 3, 6 => 0xf00079fffe3bbc001e71c60ee00e381ffffc3c038e001f870f000001fffe038000007fff80000e38007e1c3c000000000000
  | 3, 7 => 0xfc01f801fc000000000000000fc01fffe000000007fff80000fc01f801fc003f007e007f000fc000000003c38fe7ffffef
  | 3, 8 => 0xff8007e1c3fc3f1e7fffffef00079fffe3bbc001e71c60ee00fc01fffffc003f007e007f0000001fffe380000007fff800
  | 3, 9 => 0x1ffffffc00000000000000ff81ffffffc000007fff8ee000001fffe00003f007e007f000e38007e1c3c03fe07e007f0
  | 3, 10 => 0xfffffe0001ffc03ffffffffff00fffe00000000001e0000000000000000000003f00000000000e38000000000001e0000000
  | 3, 11 => 0xfffe00000003ffff8e39f110fff8638e7c47ffffffe078f0ff1c7ff81e3c3fffff81ff80fff03fe07fe03ffffff80007ff
  | 3, 12 => 0xf00079c7183bbc0000000000000ffffc71800003fff800000000ffffc00038003fff800000000fffe070003803fff8000000
  | 3, 13 => 0xfffe07e000003fff800000000fffe0001c0003fff800000000fffe0000003c3ffff1c60eef0fffe0000003c001e71c60ee
  | 3, 14 => 0xfffe07e1c3c03fff800070000fffe0000000038e001f870f00ff8007e1c3c038e001f870f0000780700038000000000000
  | 3, 15 => 0xfc01f801fc00001e70000e0000000000000003ffffe0000000fffe0000003c3ffff1fe7eff00079c7183b83ffff8ff9f1f
  | 4, 0 => 0xf0ffffff19ffbc001e71c60ee0ffffff8e7fc403ffffe007f000fffe0001c0003fff800000000fc01f801fc003fe07e007f0
  | 4, 1 => 0xfffffffe00003fff8000000000001fffe00000000000000000ffffffe1ffc03fff800000000fc01f801fc0038e001f870f
  | 4, 2 => 0xfc01f801fc003ffffffff0f00fffe0000000000007fff80000e38007e1c3fc3fffffff8eef00079fffe3bbc001e71c60ee
  | 4, 3 => 0xfffffe0001ffffc01e00000eeffff860001c47fc0007ffffffff0000000000003fffffffff000fffe0000000000007fff800
  | 4, 4 => 0xff0001c000383fc0000000000ff0000070003bfc0000000000ff00000000003fffe18e39f11ff1c7ff81e3c3fc0ff81ff80f
  | 4, 5 => 0xff00000000003fc01e71c60eeff0079c000383fc01e01c000eff00780000003fc00071c6000ff00000000003fc00071c00ee
  | 4, 6 => 0xff00000000003ff8fe71fe7efff0079c7f83bbff8e001f870fffe3800000003fc00001f8000ff00000000003ff8000000700
  | 4, 7 => 0xff0001fffe003fc0000000000ffff81ffe1ffffff1e7fc67feff0079ff183bbfff007e007f0fffc000000003fc0007e00000
  | 4, 8 => 0xfffffe0000003fff007fffff0fffc000000003ff8e07ffff0fffe3800000003fc01e7fff8eeff0079c7183bbfffe1fffff11
  | 4, 9 => 0xfffffffffe003ffffffe007f0fffffe07e1c3fffffff1c60ee
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x490218628000030ca4028400001aa024a01000926124836600249800005980092600001660000000000000000001248322
  | 0, 1 => 0x33000000016ec01b6eb6dab66006dba924a11001b6eb6dab66004922db6a80001b0436483620061884b60c980092e30c2166
  | 0, 2 => 0x660c33b01e341980005a4d3b266000120142415406a81b780d5500004db4cad54000012500933249800017fccc00012487bb
  | 0, 3 => 0x2200016921ec84586213f872f1100004da1cadc092e71c61ee70000145106a81d2408e39e1107000028a5845dc0004925099
  | 0, 4 => 0x9902cc0000035ddb6efffffff776dbbb6df375dc0005b6d7bb770001249526511248ffffa004400016db480089b047e487f2
  | 0, 5 => 0xb92040001047b851548050d0aa1c76900a342a8d3700001f6aa14540000343740b3012500d9903ee024a036649b7000016f
  | 0, 6 => 0xf024d945107bac093e30c21eeb024d800007baae59500004d19b92cc00010762e49100004110f920428a58442f6c18618e11
  | 0, 7 => 0x88fffe924a11222db7000004422b4116921fc88bf0436487f222b41000017c8468a2136872f11e3884b61cbc468a2000052f
  | 0, 8 => 0xffb6dd6db5ffffe4914925499ccb6dd6db4912effffb6dafffbbdb66db6ba66eedb700005ffbbb6dc00017feee4910000499
  | 0, 9 => 0xf930600c7044352c18639a010d030600c6007b8019c807890dd0066049e0273031da407840cc01ee025e013300198007800
  | 0, 10 => 0x444922dffe8011004881b78001103884fe1cbc458e213f832f11038806c0037c093e01861eed024f8c7185bb4003a018600c
  | 0, 11 => 0xff03ef6fffefea80fbdadafb6dd6ffedffedbf75b95376d36bdd03ee06de037740910125009886ffe924a112200fb8092804
  | 0, 12 => 0xf024f980187bb8093e70c61e6e0047180183003e6818c01c110e59063866840386018c01810ffb7fe06df7fd9ad4c81b7df2
  | 0, 13 => 0xee1045201424221f7fa492844881c76900a10111248fedfa00440823b01e000887047e487f2227c11f920fc8887046c000d0
  | 0, 14 => 0x331f99b6c0377fefbfec07dff55aaabb01f4bffc71dff6fffb991c76ddabdafb9f7ffedfbf6ee71cd6b74edbb871dec078d0
  | 0, 15 => 0x9db0618e3804236c1841080004490238e68000f6c00e3861102d8003821840070c00238601ff1fffb6de376207ffa492844
  | 1, 0 => 0x5fdb063cf7864ff6c18e39fbb0fffbefbefddc3edaf38e35770fff9e38e7ddc3f6c18e39e110f920420850442b6c18e18e10
  | 1, 1 => 0x4449223efe8034b63a0f8e61ccfdb6638ff846ffff78e39fffb46dda38e6fb9ff6c1df7dfbb78db0755526a9bf6c1ce3de91
  | 1, 2 => 0x10000004000200082200800040000004700000008001040122efdf77b8ffb4511248ee3fa00e1c77188f9b077f6fb8fbfe1d
  | 1, 3 => 0x241080001000000070400001e388e77064faeedb711c05ffb024d847007b84482213e872f1024b8c7085b84082211c012e
  | 1, 4 => 0x102498c7005b8b49c5f0719e3bbb6ddc1017fec093670401ee222411e921fc88092e70c21e6202411c100788800004000080
  | 1, 5 => 0x5020a9c7184b92e48971c64114024b9c7185990000871c60004000010410000000082082000302499c7007b88092670c01e6
  | 1, 6 => 0x8024f8c30859a1c93e2aab655b024f882087ba0093e30c21668024f882081120001000000007024b9c7187b98090c71c61e2
  | 1, 7 => 0xf024d904107bbc00104104088e024f9c71879b4093e71c616ec024f9c718112c093e71c21eea024f9c30879a4093e31c216e
  | 1, 8 => 0xf024f9c7187bbc093e71c61eef024f98618333c001871c6088f024d9c7107bbc091471441eaf020c947106bbc1250c71ca88
  | 1, 9 => 0xf724f9efbdfffdc93e79e75fff424f9efbcfbbd893e79c71fef524f9c79c7bfc1b7ef7debeef06dfbdf7afbbc093e71c61ee
  | 1, 10 => 0xfe34fde71c7fbd0b3efdc79eefd27ffc7de7bff49bf71e71eff425fbc7de7bbf093ff1c79eefbb6fdc7197ffeedbf71c65ff
  | 1, 11 => 0x22f4104921fc8478a2124872f77e0016db5eec03800124872200800000010000380000000000040004920803f8f3ffdc79fe
  | 1, 12 => 0xe1004fe1c884186213f832eaa55544fe0b400104013f8200000000048000001040009000010e0884f21cbb33819924ff22
  | 1, 13 => 0x118e32948b12446080012040900e3884fe0810038e212d872610e38847404b99b8e2489509400e3880240010020800000000
  | 1, 14 => 0x11e3884fe1cbc478e213f872f11e38806c1034478e213f872f11c3004fe1824478a213e872f11e2004da1cac468a211e052f
  | 1, 15 => 0xdd83ee06df037778fb81b780d55e3aa4fffcbeefdf713f87ffbbb6dc04817fddf8e25bfd7bf7782016db5eec47beeb7faf6f
  | 2, 0 => 0x20e411c921f887fee39ff9f3f1fdb063ce786467ee397f8f2f0ffb8e3ae78543f6c19ff9e110ffb0679e7ccf778fb93fff2f
  | 2, 1 => 0xf065f9c7587b90104873fe20031e799cfe1fbcc78e253f87af11e798cfe1dbfc393e73ce7eef0a4f9c7197bbc193e73ce3ee
  | 2, 2 => 0xf0e7f9c7587bbc29be71c61ee80e7f88248111478ea73fe72f51e3894ff1cbc478ea33fa72ff065f9cff8fbbc093e71e61ee
  | 2, 3 => 0x48009000003c79fe73fe7eff1e7f9cff9fbfc78f253fc7aff1a6f9c7997bfc6090412448991e7f8cfe9dbe478f213f872f
  | 2, 4 => 0x55fc10949412403f042400040009000000000003a007e48722206c11f920f8a652b37e4820d004801f920800000004800000
  | 2, 5 => 0x22f411e921fc88bc005a487b222b411e1017c88a46ac892c94229001200124003f047e4824000fc10d921d8883f0474401e2
  | 2, 6 => 0x77fc11fdb5fedde4005b6d7bb22fdbbfb6bfd88bf047e487f222fc11f921fc88bf046c004d022fc11f921fc88b6007e48690
  | 2, 7 => 0xfff16b8e79443f6c1fe79e11eefc77f93ffcbba71dec07cd0eefc77b01e3419bf0cfe4fff2bbfeddf921ffeeedb748005ff
  | 2, 8 => 0xf06cf9d7187b9012087fce20032fc99ff21ff8cbf047f487fa22fc99fb21fd8bffc5fe79ff32fdb0738e7a44abfc5fe58ff2
  | 2, 9 => 0xf0fcf9d7187bbc2d3e71c61ee80fcf892081118bf0c7fce7f262fc11fd31fc88bf0c7eca7f2f06cf9ff38fbbc093e79c61ee
  | 2, 10 => 0x4901ffe0803cbf3e7fce7fef2fcf9ff39ffbcbf147f4c7faf2b4f9e7197fbca4104904498a2fcf9fb29fda8bf147e487f2
  | 2, 11 => 0xff9892401108bf447ff87f222fc11fda1fc88bf447ed87f211eb89ffe1cbc478e25bf872f11eb88dfe1cbcc1b667ff83ee
  | 2, 12 => 0x33fe11fda1feccfce25bf87bf33b699e7817fcce480492049922ff99fb61fd88bf847e487f211ff98dfe1dbc47ce213f872f
  | 2, 13 => 0x3cfffe7ffe7fff3b6f9e7997ffc1b7e7ffe3ee3fff9fffe7ffccffe67ff87ff33ff99ffe1ffccffe67ff87ff
  | 2, 14 => 0x4424992494599100004925000004923fb6a80001248b7faa00404923d75a000cd248a492dbb006dbadb6ad9801248a492800
  | 2, 15 => 0x444923fffe80111248ffffa00444923fffe80111248ffffa00444923b6de001112007f6d2004441016ff48011000879e7000
  | 3, 0 => 0xee5d77b25e343752fbffffa0ddd03ef26de037752fba5b780d774923ffffeeddc0005b6d7bb446dbbfffed9911b6effffb66
  | 3, 1 => 0x544923fffe82111a6affffa04446923fffec893f6c9ffffe114fdb073cf78443f6c9aebbe11ee5d77fffeb43b871ded278d0
  | 3, 2 => 0x806dfa924a111d1b6effffbee646dbbfffef9951b6effffb6e646d33fffef8991248ffffa80446d33fffe90151a6affffb2e
  | 3, 3 => 0xc46dfbfffe91311258ffffa00f06dfbff7afba81b7efedabe6f06dfbdffafba41b7eb7fab6ef06dfbd75a7bbc093e71c61ee
  | 3, 4 => 0xf46dfbf7de7bbd1258ffffa88f46cf9ffbcfbbd197e7bff3eef424f9e79c7bbd00104925088e46dfbfffef9b51b7effffb6e
  | 3, 5 => 0x44ebabfffe811132c8ffffa0011ebaadfebcbc478e213f872f00ebaa924a01113a48fffff2244c923ffff803d1b7effffbee
  | 3, 6 => 0xf5effbfffffbfd69be79e75ef55ebabffffcbd57aeafffff2f55ebabffffcbd572c8ffffe0955e3896ff5cbd560804925409
  | 3, 7 => 0x66fc11fdb5fc99a400492549044fd33fffe90113648ffffa0022fd33fb6bfc88bf047e487f200fd32924a103d7bfefffffef
  | 3, 8 => 0x11ffbadfebdbfdbf7effffffef6fdfbffffffbdad3e79e75fe66fd33fffffc99bf4cffffff266fd33fffffc99b648ffffe90
  | 3, 9 => 0x8892444920c8a22491000000077ffbbffffffddffeefffffff77db23ffffa65dff847f6d7fb77f3896ff5efc8bfeefedaff6
  | 3, 10 => 0xbbb6dc00017fe23fffb6dab6688fffe924a11223fffa49284488db66924a00223f95240004088f3cc024001222dbf2082044
  | 3, 11 => 0x88fffed34a59a3ffffaebbe558fdb4638e7847bbfffec978d4ee9e77b01e34377fffa5b784ddd93ee06de036effffa492dff
  | 3, 12 => 0xf8b6fdc7187bbe24914104088c8ffffd75a11323fffe596844a8ffffd34a79aa3fffe4928c498fffed74a5ba63fffa59284c
  | 3, 13 => 0x88fffedfea91223fffa5b284488fffedb6bd9a23fffa492c4488fffedb6a913e3ffff5d69eef8ffff965a333e3ffff5d69ee
  | 3, 14 => 0x99fffedfebdbe67fffb7faf6f99fffe96cb13667efbb7faf2f99ffdcdfe1dbe67cf313f872f99b6fcc7895be664910120409
  | 3, 15 => 0xaafe55f921fcaaadbf78c25f6aa9245200124223ffffedaa4488ffffb24a113e7ffff7fefeff9b6fdc7997be7ffffbffbf7f
  | 4, 0 => 0xfaffffff7bffbeadbf79c65feaffffffbeffdeabffffedaff6aafffffb6bfdaabfffec92cd4aaff77fb6bfcaabff77ed87f6
  | 4, 1 => 0xccfffffffe91333fffedb7844ccdb67fffe803324914925000bbffffffebffeeffffedb2cddbbfe55fda1feeefcf35bf87bf
  | 4, 2 => 0xeefe55fdb5fcb77ffffffff6fddffffb6df137776d9ffffe09ddf3cd6ff5cbff3fffffffbeefcfffffffefbbf2dbf79e71ee
  | 4, 3 => 0xffb6dd24957fffedb749255ffff92452495267fe4915b6d7bbff92452495267bbfffffffff6eeffffb6df353bb6d9ffffe90
  | 4, 4 => 0xffb655e5957effed9569254d9ffb2cd67956fffecb349a549dffb24565956efff6d1cf3de99ff9e77b49f367fe4fbc9b7c9d
  | 4, 5 => 0xffd2456db5a67fedbf79e75ffffb6fde79d7fffedbf79e75ffffb6fda69d377fe49979e7499ff9265a69d267fedb779e55ff
  | 4, 6 => 0xffda45b495267ffdff7bff7fffff7fdeffdfffffcf35bfd7bffff3cd26d5277ff4d15bfd699ffd34526d5267ffc915b6d7bb
  | 4, 7 => 0xffdb67ffffa67ff6d9edb7c99ffffddfff5ffffffbf7fef7fffffefdffbdffffff957f6d7fbfffe55b495367ff6917f6d699
  | 4, 8 => 0xffffffb6df377fffddffffffbffff77b6df367ffefbfffffbffffbefb6df277fffffffffffffffffff7df7ffff6d9ffffe99
  | 4, 9 => 0xffffffffffb77fffffffffffffffffffffffffffffffdf7dff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 588 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_576 : ∀ i, 576 ≤ i → i < 588 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 12 576 = true)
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
private theorem wjoin_384_588 : ∀ i, 384 ≤ i → i < 588 → wireDOK i = true := range_split wjoin_384_576 wcheck_576
private theorem wjoin_0_588 : ∀ i, 0 ≤ i → i < 588 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_588
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 588 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_588 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 588 then wireAt i else 0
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
private theorem z4_c0 : span (Z 4) 8 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok z4_c0
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := z4_b0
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
private theorem z5_c5 : span (Z 5) 15 160 = true := by decide +kernel
private theorem z5_b5 : ∀ i, 160 ≤ i → i < 175 → Z 5 i = true := span_ok z5_c5
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m0_2 : ∀ i, 128 ≤ i → i < 175 → Z 5 i = true := range_split z5_b4 z5_b5
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 175 → Z 5 i = true := range_split z5_m1_0 z5_m0_2
private theorem z5 : ∀ i, 0 ≤ i → i < 175 → Z 5 i = true := z5_m2_0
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
private theorem z6_c34 : span (Z 6) 11 1088 = true := by decide +kernel
private theorem z6_b34 : ∀ i, 1088 ≤ i → i < 1099 → Z 6 i = true := span_ok z6_c34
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
private theorem z6_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 6 i = true := range_split z6_m0_0 z6_m0_1
private theorem z6_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 6 i = true := range_split z6_m0_2 z6_m0_3
private theorem z6_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 6 i = true := range_split z6_m0_4 z6_m0_5
private theorem z6_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 6 i = true := range_split z6_m0_6 z6_m0_7
private theorem z6_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 6 i = true := range_split z6_m0_8 z6_m0_9
private theorem z6_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 6 i = true := range_split z6_m0_10 z6_m0_11
private theorem z6_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 6 i = true := range_split z6_m0_12 z6_m0_13
private theorem z6_m1_7 : ∀ i, 896 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m0_14 z6_m0_15
private theorem z6_m1_8 : ∀ i, 1024 ≤ i → i < 1099 → Z 6 i = true := range_split z6_m0_16 z6_b34
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 1099 → Z 6 i = true := range_split z6_m4_0 z6_m1_8
private theorem z6 : ∀ i, 0 ≤ i → i < 1099 → Z 6 i = true := z6_m5_0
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
private theorem z7_c26 : span (Z 7) 15 832 = true := by decide +kernel
private theorem z7_b26 : ∀ i, 832 ≤ i → i < 847 → Z 7 i = true := span_ok z7_c26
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
private theorem z7_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 7 i = true := range_split z7_m0_0 z7_m0_1
private theorem z7_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 7 i = true := range_split z7_m0_2 z7_m0_3
private theorem z7_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 7 i = true := range_split z7_m0_4 z7_m0_5
private theorem z7_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 7 i = true := range_split z7_m0_6 z7_m0_7
private theorem z7_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 7 i = true := range_split z7_m0_8 z7_m0_9
private theorem z7_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 7 i = true := range_split z7_m0_10 z7_m0_11
private theorem z7_m1_6 : ∀ i, 768 ≤ i → i < 847 → Z 7 i = true := range_split z7_m0_12 z7_b26
private theorem z7_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 7 i = true := range_split z7_m1_0 z7_m1_1
private theorem z7_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 7 i = true := range_split z7_m1_2 z7_m1_3
private theorem z7_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 7 i = true := range_split z7_m1_4 z7_m1_5
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 847 → Z 7 i = true := range_split z7_m2_2 z7_m1_6
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 847 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7 : ∀ i, 0 ≤ i → i < 847 → Z 7 i = true := z7_m4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c0 : span (Z 8) 32 0 = true := by decide +kernel
private theorem z8_b0 : ∀ i, 0 ≤ i → i < 32 → Z 8 i = true := span_ok z8_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c1 : span (Z 8) 13 32 = true := by decide +kernel
private theorem z8_b1 : ∀ i, 32 ≤ i → i < 45 → Z 8 i = true := span_ok z8_c1
private theorem z8_m0_0 : ∀ i, 0 ≤ i → i < 45 → Z 8 i = true := range_split z8_b0 z8_b1
private theorem z8 : ∀ i, 0 ≤ i → i < 45 → Z 8 i = true := z8_m0_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446744060818931840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744060818931840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446744060818931840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [5, 12]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [4, 14]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [6, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374607418877591680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340282366920938463463374607418877591680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374607418877591680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374607418877591680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_112353__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340282366920938463463374607418877591680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y false) ≠ renamed (Fin.snoc y' false) :=
    ⟨fun i => (7 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_112353__k11.GateElim.gate_elim 6 renamed false u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y false)) = (fun x : Fin 6 → Bool => (18446744060818931840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z false) = (fun x : Fin 6 → Bool => (18446744060818931840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_112353__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_112353__k11

theorem PEqualNP.Outside.V_meta_112353__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374607418877591680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374607418877591680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_112353__k11.Seven.upper, PEqualNP.Outside.V_meta_112353__k11.Seven.lower⟩
