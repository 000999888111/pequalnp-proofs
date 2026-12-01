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

namespace PEqualNP.Outside.V_meta_114092__k11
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
def goal_63 : Nat := 0xfffffff8ffc08080fffffff8ffc08080fffffff8ffc08080fffffff8ffc08080
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(3, 7), (3, 35), (4, 36), (5, 7), (5, 37), (6, 7), (6, 22), (6, 38), (8, 24), (8, 40), (9, 25), (9, 41), (10, 26), (10, 42), (11, 15), (11, 27), (11, 43), (12, 28), (12, 44), (13, 15), (13, 29), (13, 45), (14, 15), (14, 30), (14, 46), (16, 24), (16, 48), (17, 25), (17, 49), (18, 22), (18, 26), (18, 50), (19, 23), (19, 27), (19, 51), (20, 22), (20, 28), (20, 52), (21, 23), (21, 29), (21, 53), (32, 36), (32, 40), (32, 48), (33, 35), (33, 37), (33, 41), (33, 49), (34, 35), (34, 38), (34, 42), (34, 50)]
def r1sG : List Nat := [3, 3, 4, 5, 5, 6, 6, 6, 8, 8, 9, 9, 10, 10, 11, 11, 11, 12, 12, 13, 13, 13, 14, 14, 14, 16, 16, 17, 17, 18, 18, 18, 19, 19, 19, 20, 20, 20, 21, 21, 21, 32, 32, 32, 33, 33, 33, 33, 34, 34, 34, 34]
def r2sG : List Nat := [7, 35, 36, 7, 37, 7, 22, 38, 24, 40, 25, 41, 26, 42, 15, 27, 43, 28, 44, 15, 29, 45, 15, 30, 46, 24, 48, 25, 49, 22, 26, 50, 23, 27, 51, 22, 28, 52, 23, 29, 53, 36, 40, 48, 35, 37, 41, 49, 35, 38, 42, 50]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [12240977145896, 14435571926820, 21032810321443, 20951423198215, 23231715612208, 23150447306776, 37465236186160, 14384200165416, 21032640979760, 37465185847062, 20972562815011, 37439583825960, 37439417091876, 12236599330595, 23231798325284, 15483912332054, 14375811818247, 21032807638051, 20947112305688, 23236009535536, 12185041897238, 12240893125667, 12151035208711, 23150059849494, 20947128231960, 36365708826672, 37529777997603, 15539376691222, 37439550268196, 37465555674134, 20938538627096]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 13
  | 5 => 234
  | 6 => 1232
  | 7 => 871
  | 8 => 45
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfa505b30f07ab50cdbb1f2b4d53a4955c338bbb56c22fb7a3b61d1563a1eb1121d6c38451bddd9071648efa500f248dd005af031
  | 5, 0 => 0x43ad34e542c7a34d40a47d8d3ec472123e400e993dde6c553d0d827b3cae9b063c5cbf843c3c27ee3add9f223a036d1d37dc0a36375c000f36e9301936522a833559907a3552931e34952aa934505c28337e785d2ee44c272e34c3e22c6bad7a2b94ae5a2b0719cb2adc976f2890ae42288beae627d7402127b9af222252272f2222674b210111c11fcacef91f44884e1f139f521ebbe17e1cfb5dff1c37c9811bbe17101b93e27118d14bad183952b916e42eca15e68d471398d523130a065b12b6d5f20fdbf8460e8c7ff20c9bbf640a0e971b09f0259d078138130731585e0524cb040472bdd9036bf304030086590208b0e301b7396001a24fd800da57b7
  | 5, 1 => 0x869a8cae824907a88236225d81d4a82a818de43e7f98b4387f5226277f03b50a7cd768cc799bb6c67972c79377abfcaf77399d7c76de7202766abddc7659f05b751e136e7505564174beaeaf744515087365c1b9700d18096e9c3c0c6df84b996b56f85e699d610c697fa73d68b134dc685a5af06754ea5666c1c990654c635d65324a4a62531cc8621f85f3601bc4175fd9e9c25e56b7345c90d3c75c62e39a5a6ad5325a6a6e375927943b5804e16057bccbeb563fbb6a5347a8f15217a5bb515079bc50c16c734ff1856e4f84c84b4f29cdb14f0bf3d64abd08af4a5b128a49f7b88948f64fe348ea7d824770f2ed46c3630b45142fb3449125b343d31e7e
  | 5, 2 => 0xc43bbc75c36b2577c3158424c2ec782cc219aa9bc1c6d95ec0d8f16dc02b3ad3bfd5cc61bec597c7be72e73fbe3eab63b9154098b85750d0b7d063b9b38aea52b11e5234b0e2c637b0b68054af663292af500badae8f3372ac1a0a43ab906304ab732be0aa27172da914f2cea905a175a8f7eb9ba86dd56ea84ab352a73a6622a59165cea36be4d8a24cf554a1b666969fab93599ed494399d8ae1fe9c00001e9b52ce8f9b4cca0d9ab8d91e9a0791c8993d4c62986d07d297b146df95d6c6959467e96c923a8b4f9203a6e191fbc75d9102fb948de3a0ef8cfbc2a88cab0b458bcc6c4d8b8de79d8a0520a889f2ef8f87fc2b3587df3d2b87d90bee87c0edae
  | 5, 3 => 0xff3a8b08fdba9a46fd2ee658fcbe428af66aec50f4f09128f2f2f485f2f2dc26f1860fe6ef9b7efeec558534e9e7fc6fe99658fee9007b93e8ce6f4fe727e803e51a0b0be45a653ee4225c86e3ab8dcee1528627e0aa808ddfaa12bddd92fd3cdd61363adaad167ad9ab72e0d8c458cbd80b27c4d769ce4bd5bb4f77d55f6bd2d4aa4cfcd4a28179d33b38a4d2bad0b0cb17783fc7ce1594c6f91501c6a01f0dc5803068c50eb80f
  | 6, 0 => 0xce0e7820ccfd1460cb26ec30c8aade10c6b475c0c5b24f60c2ff2a20bed97cd0aa902330a52c01809f35a89095cae8a094735c209463a1209447f510936727009308a8509253ed8090e501408d010fd08904824088fc13e0885999c087600ac084de90c07e8fdfb06fc084b06e7df0d06aa428206a973f706a658720683a34e05f6320805cfeca305a0c9810551896404c24e3a045c690e045a31c5041fddb204031eb703f7a40b03cc4e7a03521989033d4fa7032c26c102de112f028e06ff0282d72b02620266025e50840207778201f4ed6b01d6a31f01d1a7a201cfc98501bb348101abc213015e878b0110f0d100d2cec200bc9794008169d60044de7a
  | 6, 1 => 0x177c84401768039c1766b2a617616bc0172c9edc16c82cb9169a44a516827204163e428715ffe28815c7d8c515ad4233156585c315522d0015499e6c15231f5a1501900414dca63e14b67c2e147ca2171478c2a5144b3b6114249d71140ebc74133c75d6133622cf13100d8c130ad00412e51c7e12e4520812b83a2a128f11a5128d22c31281ae72125b452f12529928123d7664119838b9118661c711647fb010db8f9d10b44504108d6dfb107ccc2b10583fa81045747f0fc14e350fabb6c30fa4b9670f4cb4460f3e842d0f1d4f220ed4a1ab0ecdba470ec96f1a0e7a64700e62efad0e38b01a0de3c6b80dd920b80dd09ea60d8980780d63db320d598982
  | 6, 2 => 0x23c36239239759de239104242390aad923844d18235f775322ff1e5d22ed074d227d76022251ff68222d90072219ec76220256a921f09a2a215bed4a2117784220ee334f209e212c208757682062ddd92012dee1200c28942001fb171ffca32d1ff8e2141fa9db7a1f87832b1f84781b1f7bed6e1f6655fc1f5043851f1208151f01a0ae1ef4fbe41eef67921ee34bfc1eac8e6b1e19118e1de9dcf51dc13c901d6f3fd21d5b138f1d5416331c7200081c37c9811c1b380d1bc500281af6a3d61a8473661a7543dd19e5543e19801457197916fb195d11de195ba19d1939724f18f7901a18d14bad18a57000189626ae184038d517b577ad17a4fc3a178dd166
  | 6, 3 => 0x319c0e4f30fbee6230cf848730cbe07c30a56afb308c36d73058c0652f93bd0d2f5a073d2f3f17542f085c782edb52a32ec5bb312e85e4ec2e672da42e63948d2e61a2d32e5ce8c32e34c3e22e1e3c662df5eb342dd3b0c72d7c113b2d15b2c82cd656902ca157c72c6fcbe02c68382b2bc607db2ba593ef2b2d316e2b0586a02af1f10b2ae09e972add4adb2a5e4fbe2a5da1ce2a43abb72a12a1d929faa0ef29e98c4a29d6dfe129cdb0bc29c690752988b0dc295e1a1f293ab39028dd2c2b28a600a2288beae628752437284c669d271c0af926b7adad264d853d262c23dc25d5c2eb25be15cd25826ef3250324b1247d35e92449ded2243361de2418bf8f
  | 6, 4 => 0x3ecc65433eb96c723e92487b3e3d8c273e3740d13e3495853e2197f13e1787fc3d936f843d0964093ce31c9c3cdc011d3c9b23ae3c998df33c04323b3b819cd73b1828e53ae911df3ae7d0a73ad0183e3a9a58ff3a7849183a3ec4f93a26f64339f1db9939c3e6ce397c2e233882791f381b167138167ae6380a297437f3088337afc7eb37a610c03787ac1e37866f1137334e0e372947ae370d76eb36ba137536a75b3735bd6091355c5a49353ea5f834ecdbd434c87da2344bb38534477e94343038db33bb8756339ae0f8336a64763334e2be333277b333292e07331d4d4f331a168c32c68754321213ce31fe0d0531f93b9e31f109a731edca9031cde364
  | 6, 5 => 0x4e11a42f4def34be4d793c804d54c2514d5425494d4ed8184d4d36414d0e54054ce105324cdf7b404c973cc44c41a5474bf13adc4bc75c214b69d4bc4aef72714ae52d904ae1a1674ade30344a5bf5944979c319497971f7490a157348ee625548dc2ce3488f05694866a60f48052aaa47a138654768e364476781d1472d29ea472824234712f20746c276fb469df156469a77254684233f455c568f455891e0455665ca4549215745142fb344a77b0d446fe93d43c6392d43a44fc642c2df3041f6af7241a411f4417e354b4163ba0f4158260c414f5b9b411f391140d5c5d340bba6ab4039bc5b3fce893c3fbc1cc23fa6ae2d3f6dc2573f4d2ac13f349da0
  | 6, 6 => 0x5948ee2a592e0344592bda1e591381dd590cf8955890fe33587984ba585cb54c580ac76057d7751757ba7bd7578abe42577015745756148756c745bf569dbf215694a49256934c7f567eff6f5672e7af56301aa355fa001055f030a755d024dc55b48776557ba261550abdec54d6aa0e54d31b0054b5fefb549e8582549a0f155485cacc5448f6175415a57f53d9e84553d8c1c9539b2a7152e5fe1d52d83cd952c2bfe9529b351c5295d8ff5230681b51d9883e51c85018518bc3c5515e6cf951042cd050f3d63550e9533d50723bfc502fe9644fe716894fb903f54fa25b594f6cd6a04f5a5bb44f577c8a4f4d4ca74f3fb9f84eb288484e6117d64e2f6732
  | 6, 7 => 0x664c1a9c662d86e8661348b065ce41526581a161657d22846564cbee654c635d6518378f64e4416864cf1649649790ec648dba396486675a64678459645746f1644984956403955063a95cdc63767e4c6361f676635c27d36354f84262d7517862d0424562c193036269df116205dfe961cb900d615ffae861313ef8612fbfda610b916260c3e962606e855d604e749d5ff46bb55fe5ca5e5fce5da45fc9a70c5fb4ab965f83559f5f5887305efa38285dc0b3195d4538305d0ada5e5d06d9565c5f6f745c34a3835c22b63d5c0acb265b6021595b43d9fb5b0f21b05abdb0d15a9fccc95a4a35135a4708c059d783b559d038e15979cd84597009a05951222e
  | 6, 8 => 0x73abece1733c673672fee48d72ede9d372d90c3172be7d68727e8ec5722597be7206a3bd71dac97b715b5fcd7154627170e8ab1970c6309b70c114207094df4c703d8e667028ecde701b844b6ffa79d46f8047b06f51d7c66f23e5556eba0fb56ea524106e75901b6e67fb316dbd6eae6d07e3fc6cc07d0d6c73f9c46c6352d66c4deda66c0d15956c08eb346be2a0816bdd55766bb9c79b6baead9e6b9577d26b8e682c6b76d88e6b56f85e6b50fa1b6b1badfa6ae61b7a6a937e0a6a77798b6a5b304c69c6c71a692ce4c4690ea34068f336c768d60ea468ccb00268851bef6814245667fbc51767e8ff20679aee0e6734239e6710b3c06704624e6681e4f8
  | 6, 9 => 0x82b5cbb581f8d22381f7e2f181e036f7818b48c081831c858125456e8115ff0681029ce3808bda1d8082700e802683fb8025e30d8011cfdf7fe38c177fab2d3b7f3382b97e598b9a7e2239197e1400287dfc55fd7de4a6ad7d36d36a7d24f7ed7cef36237cd6dda47ca64ce07c8c76107c6e8e9e7c696c817c442eb87c088cdf7bfd6ba17bfcb2317ae098ff7ac307057a2ddffc79fd4a7279cbbf4879baccb27991bc05797bc0af791436eb790fd28278eaae9c78c8c111788e6d497838bd6a779c4eed775fc3917730f7cf76ed538b7657c5cc7652266775f1962675c9bd8f75a19d7d75812e527546f837752ee7fb752b5266750ac3d8750a9f48749da263
  | 6, 10 => 0x9093fc1290571a8c8ffae1398fa352d78f68be378f65cc748f5b1dec8f42f14c8f3ff0668ee7445a8ec774b58ebfe1518e03bf888db529bc8d7d9de38cc53a928c22ca0a8bf354c18bcca44d8b7e62fc8b67f2148b2a03508b0dc3298af03ffe8a90f3578a25b51b89e2b31789b7e9ab8955cc2788d3531a88ca71bb88a54dd588659a438847cad287fd623e87b7621e87b277288799548b87613c02875c9fc48756ee26872a8f31871a62ca86ee53f2868fea9e864adbad861b183485f987dc85d58be585add12885a6dfa285a0a7a985972e5d8587a68e84bd147584a4658f8427d92283cd53da83c4eb628398f88d833ea177831fc137830a29c582e56485
  | 6, 11 => 0x9ec531a99eaceaa39e7a808a9e687bc49e0dbd169dbd4bc09da32b9e9d704a089d6fc8f59d5ddd8e9d0005a59cbc28c69ca689659c8168569c6bd0e49c64f7779c3e1d799be5e6819a91fdfd9a6137be9a11fa2699e054549970388c9941429c993d5a9198a6691e9890d1ac9884de0598594b849838bfd69821c74097eb23e597af4afb9758a7fa96d9c683969ade58967d50c896731662962ced2c95f2c4f69569885d956870619545b3bd952f0602952d84f8949861fc945f04c8945ed84394544d91944c28d993e3dbb1938889679387f3139343bd6f92f8097f92e3794a9294944c923b4d43921916fa91d02bb9919d30bc913376dd90f4a3c290dff35d
  | 6, 12 => 0xac79d0f8ac44923cac40f360ac3dd80eac37cd3babee1141abc22377aba085baab6263abab32ee62ab31f666ab1d3716aad92bafaabbbd70aa9e0b5faa994619aa4d5ccaa9f65c2ca9f38682a91c932fa8f7eb9ba7d8973ba791a954a7876473a75fc9fda7402b2ea719dc19a6fe2c77a6f02346a6d91a4fa6a9c46ca666b2f9a659fc6ba6402e78a60e9a5ba5e78c65a59165cea5894032a5684dfaa552b688a52d92a2a46cdf88a42185e1a3df32f3a3a2a797a38efe62a35f9fd5a34c049aa32b6c76a2845312a2822732a258083ca2421a9da210f606a1b66696a1550e8fa138dcc6a05598a7a04e9b4ba04686a99f942cad9f90bdbe9f5d440c9f15bd25
  | 6, 13 => 0xbb03507abaed8d9bbae1668cbae11e44ba7213bfba5b6c0cba5aad44ba07fc03b9f80dc2b9e5d7d3b9cb3344b8d98466b8c2e8eab8b723fbb86f268ab7ed4b8fb7d870d8b78887c6b755253db74203acb6689921b6149ba4b6067ccdb6043ba0b5c86647b587f407b4f3c0b6b4e3efdab4d70275b46aa33fb45cd7a1b4124c57b3fd9929b37d0259b33b6ccfb2e55436b2d771ebb2ac420db23e9c82b1be1eb7b1acf4cfb18b9d34b184f7d2b17c3c0fb1405465b1072594b0be351ab0ae4428b06b085db05185b0b04949e8b043c4f8b01037e0aff18c23af8d2de0af663292aebf4213ae8f3372ae761a3eadd15b64ad8d5eedad8270a9ad5e3b4dacf202e9
  | 6, 14 => 0xc9e53fd7c9dda500c8f46d55c8e55ee7c8d6c0e0c8d3dbd6c861adecc828ca87c81131f9c7f0881dc7b194f6c7af3e81c74b3492c71c2625c719b06ec6e0ea3bc6c5dee2c6a3b830c69b0de9c67c284ac606effbc5938cacc592b5b5c56ca22bc4fb1a9ec4e4b0cdc4cec32ec444b9b7c4300942c429391cc3b221dbc3acaabdc2e24138c2db43dcc26fd132c183ea12c10baab8c107291bc0ed9045c0d8f16dc09a65a7c094a830c05321bfc03451a2c003e921bfe4b16abfbd9318bf818b26bf8142d2bf2582a5be934fb4be8ab143be4b7f02bdd1f6bdbdba6400bda89a98bd836ce7bcf785dabcdb4307bccebb4cbc6cfce5bb9e01f2bb764819bb1d02e4
  | 6, 15 => 0xd6f7dcf9d6e942bbd68801e5d6859cf8d66fbae1d5c70b38d5becfc7d5620d4dd5218509d4fd6b31d4f76b57d493f687d48eede0d469742bd45ef256d459d9bfd40ce887d3e3d855d3dd6a0ad3ca4879d3b30d2cd3988779d36cc114d325b03dd2ed4bbbd2ce36d3d2a19f05d29ce071d27b0670d2534c70d1d895e8d192e946d17c0583d15bca1bd1348cf6d123383dd102c2cfd0fec72ed0ef8261d0747275d069b8bfd04f4769d046bf35d036affccf3c2a5fce7d85b8ce2d2e4bcdfd96b0cdbf8c0bcd4d26edcd380d04ccefe047cc679555cc5fb16fcc3a7a0ecbd0e412cbb96a99cb72cf32cb6d6a53cb5ae3cbcb386321caf4afa6cae25581ca9bbd7d
  | 6, 16 => 0xe3120e08e2e04f76e2cd9d63e291bda5e29091b2e26d34b6e235a5a9e21c3aa4e1cac5ece1933521e16d968be12b4448e1091038e0d059afe0c609b9e0580566e04e7595e047c9dbe03b2f70e03a1d16e0055f76e0015e6edfac60a8df580298df31e557df0a453fdf076dcfddecb329ddbe194dddb835e9dd7a362cdd2e1100dcaed7b7dc94a494dc8c2deedc6cf637dc404a56dc331ca6dc078996dc02d297db8b834bdb7409d2da85435ada5eda58da45ffc3d9e8e44cd99fdf10d9984439d92de8d4d90a1490d8f6c28dd8af0c8ed8934495d87eca97d833f3e3d801cf71d7ecf578d7b0afd5d7a547b1d794942dd7896a74d7806947d775e161d775d268
  | 6, 17 => 0xefeea7d8efe2e6e5efa6f7aeef50bf6bef370ff6eec703b6eec1b166eebb85f8ee484ac1ee1892baee174f11ee086729edf3e471edef1a14ed28660eecfa83f3ecd78c36ebedbbdfebdf7222ebc46f2ceb7d0f68eb6d7619eb60b92eeb44a89aeac2e996ea9bc983ea7f032fe9fd8954e9fbbe01e9eff5dce9cf6fdfe945fffbe924f584e8e2d05ee788c630e7859d7ae754bd06e7535509e74409ade724024ae6a3e1f4e689cb6ce63eca6ce5d8f9e1e5c296c6e5b86001e5a50fd1e59f57d4e598f35be597b23ee5809539e572c578e55cd9d3e546899ce52e107de51a0b0be507d126e5006501e4c5bc9de460bd64e4162ea8e3875fe0e3433d8ae33301d0
  | 6, 18 => 0xfcf7cf8afccb5bb4fc7258b5fc24eccafc194883fb7326b3fb3bb51ffb0411dcfad88e56fa4e3850fa4803bdfa407ab6f9f555b6f9124589f90e07c7f8e35ce1f8ce71c0f8abbd26f8a4be1ff87bb36af821d21ff813c818f811e611f7fc4e9ff7fb6bf1f7ab0a5ff7759eb3f71b9671f719df12f70d7b72f67a6a7ff6561caff609a54af60545d0f5f969a5f5e608baf5d3183cf5916517f582fd0ff55a79e4f5392904f50128d5f4abc912f496cb4af48d1ed8f486283cf38dfe05f32371f6f309a03df305966ef2ef1263f2ecd598f2bcf5dbf29fa219f24c5cdef23fb4abf1c8d2f0f1a12a5cf1365513f118a607f06c1d22f02f1c02f0026914eff505e1
  | 6, 19 => 0xffe9bb3bffbed04cff6cf4caff689443ff63f199ff62afe9ff50ff55fee8feb7fed977edfebdea76fe9d9ed8fe3526a8fe1b79eefe182bdcfdf889b6fdd331f3
  | 7, 0 => 0x1162bb26110e5d161109cf3b10ba07d310a735d6108d6dfb107e9cd91073d4a3106456270f1d4f220f13f97e0ee46b7e0eaedc2b0e9dd9ce0e7021fb0e6bec110e239eb20df434990cfc97570cb26ec30c6db15d0c5108db0c1f0e000bbdcae60b8506bb0ab417a50a4423ee0a376628092efea2090f95ba089f33cb086460ee084bb7c307fa652907ca88f70758a4b0072cc77206fc084b06edc883068b880005fd5b9805c16e280580a2f7050d062a04d5ab2904b5c5ac04971f27048961b6041fd705041f65f1040f9ee5032f527402de112f027df79d024753ff0143c50100fce9f100d2cec200bf5a2e00a9b6ee0096d21400472e260028900600276699
  | 7, 1 => 0x2527789824fc49b024de89592458c7552452cdc4243361de2427675d241d4e53241544ca233e2fb2228477082264100421bd913e216e0155216351582151742e20c46e742061d50f20426ff6203d2ca4203c839220349f492012dee11fe5ed231fd30aa21face0891f7bed6e1f6655fc1e268b4a1dc4750a1d96888e1d2c03951c4d369a1babc2941b75ba961b27ec1c1abf489a1ab8ea191a8c5d501a3cac251a0e430b18fbccf4188fb27018723762184038d516be2ba416a993be1660a9ab163e428714ba503714b33fef148099ea14791392145da40e13d2224a13b45aae137a88fd1318f67212718a3412518a1a123d766411f189ee11cf33d111bc967a
  | 7, 2 => 0x3686c9cc35ee7aef35a0434c35847f2a3542839334225f2a33cfe40333c0338b33ab47e9337bd49d331a168c32f0feb832dbd398328c7aad3237c45431fb38f831b123d5317830773155c7bc30da0ebd30cbe07c30ad98653058c065302f7f702ff722cb2f7ab1342f3f17542e672da42e5ce8c32dd3b0c72da2f9af2d6758192d15b2c82cec9af42c7a8afd2b60b1d12b5a38e42b3059cf2b2bdc5c2addca162ada44522ac462452aac4f872a9081922a7002102a0b016e29a703d029999734293ab39028f9ea3a28d748e828b66c2d28a752cd288beae62844556e27f476ae27bd9fd72783a8672777f9d2271c0af926e9630d26c4925a269d98d625f1c52f
  | 7, 3 => 0x48509f2348476cbe47cd49bb47b89e9c47970275478290824769b00847262b3a46e268c946aad186468a39f045dd3277455ae285453eb0fa45315ed044a77b0d443626984421c37643839dd5437ad2c443511705431ed64b4318d0d442d74538425fb333425f623e41f7bc0441d1bbf6416bc30e40cf7f4240a16cae405b27603faa0f863f904bf93f594dd23f3fdaf63f08f0b43e3740d13e325e973e1787fc3e0563833df6bcbe3d96b8da3d4cb3413d37f9163c87552c3c5929e03bca0a203bb48dc83b4b41b53b2b78583ae7d0a73aca590b3a46a2a239084ce838ed936338a530ae3882791f3800e7bd37f376e33728610b3726a6e336b9e36f36a43682
  | 7, 4 => 0x5c5f41475c5e339a5c49674a5bfab1675bdd6f095acdc93c5ac0007d5a9fccc95a2630c358f343c758c48c98584e7c465795b1c456e5014556b6aa0b56a42bcf566162e9565c8c945637f07a55e5e1475597d1b05547b9d855152d4e54ebfe0954d31b005404d90853d9c15753cb1d3b53c9293d528ae3b35283cb5c5208bc6f51f3fa1b51940cc75153fc53513ad29950ce331750c8629350b4682e507949fc505828d05040efe95004196a4fed32064f161cee4eaf84f14e0075444def34be4dbd02604d10a3b14cf333df4ce293504c7f67984c2c42b44c06b8254b4314be4a3abaf449f6935349f314bd49d7509b49a63be64926913c490ff18948f33019
  | 7, 5 => 0x6fbc80dc6f5bd5f76f2c12466f1dcb1d6efccbdb6e67fb316e1475e36da6c4016d2c97716bdd55766bd916aa6b528ff76b51130e6a7a24be6a10869769f57920698ccbd569312ed567e78b16672bcafc6710b3c066c328366681e4f86645b3a5662d86e866077b5565fdd91265ea6b2765cf800f65b1cc9d65440bea651431fe64de2bae648dba396424cfef6403955063f86b9f63e804d862ec02f962c48a1a624424396222d9da61e3275261ae995461959945617cb57a613ba4616104fc9760f571d2608d6d446059882c6058469f60507374603a407f600317915fa7d13f5ee98ae25ea5d7675e099f4d5df407db5d1606c25cf912485c9d32895c64ad2c
  | 7, 6 => 0x82859975823479d081e036f781c9af7b812502fb8115ff0680b8d94280a0c4e6804e352d800c08e37fe38c177fba74437f29db1a7ed86a567ec4ae837e584d187df19bd27d7db69f7d76abdf7d483bb77ce1ccf97cd795267c70acdb7c4e6ee57c30160c7c12c6ab7c088cdf7bbdec157ba446cd7b885a3e7b3afd9f7b301d977ae1cc027a3f5b7a7a3e34e079a3ccf5793b92217925775678ed8fab78e5caf778247a4177f551e777c869c377a4d5ec7778a69a7733446677161f99769f30807634d98b75a50a60758f9198753e177d73c9d6b4734110bf7333f1ae7306f3a57220167d720dae277202970771c04099717442d67147ddb0709395f4704d82d8
  | 7, 7 => 0x9716e5d696d76d9f96a2744c95fd810195267c5e94f982ed94f7acee94f0857b94c9b8e9945f04c893d864889387f3139327a5489306df01922d4f2d9224dfdb90ec1f3a907c9566904ea41b901a8c90900c538b8f8d75078f8d1c798f65cc748dc45a808dc125a48d69d10f8d5e72bd8cd53c3c8ca504ad8c2ce74c8c2983ba8bbdd7668b5ee6068b5e8acf8af4ea4189b7e9ab899b077d898ed1d7896d46be88ca71bb88a54dd5884a1a7e87d0b47b879233e58756ee26871cce66871a62ca868fea9e8654e00085a4aeb3856bdd2585678de28533794e851cbea0850f19b084b43a9184a986b684941f588402cd1183cd53da83b40fc9831d3b79831a15d5
  | 7, 8 => 0xa835d4b7a7e72ad3a77d2f0ea659fc6ba5e78c65a5bbe715a547fd17a52eefeda4ce7f55a49b422ba4656b12a45ad57fa33b3f73a326021fa2daddbea2c412e4a264a4c8a2421a9da228bd1ea1e0e7dda1537116a13c7f5ea0da3fd3a0ce4e93a05598a7a04e9b4b9fa82ea49f58456f9f4d40e79f47bbb29f15bd259e7a808a9e70e56c9e0dbd169e0905099e0448249dcdfd5f9dc9e95c9d6fc8f59d2d330c9cd679fa9cc9eb919cb62c479c172ec79afd85b69acb4d9c9ab8b7ce9ab057009aabdc7e9a8677eb9a190d9099eeea2499e0545499cf20bc99a208f7997ef51b9949cbf999330d2b98c0fff49847b04f983672d69831b2f1980c8a49978f8c23
  | 7, 9 => 0xbd27e8bbbd1e4c92bd158983bca54e74bc434c84bc2d8309bc1b571dbbd0007fbb8024b6bb1d02e4baf3eb10baed8d9bba963ebeba07fc03b9fe2550b9cdc7a0b990d910b9586fefb917a88ab8bf053ab8b0067bb8660fa5b7f033fdb7d43899b7760c77b7604e59b756617ab74b3e38b74203acb6c4d658b665dce9b645ef01b6149ba4b511a1d5b4f3c0b6b4b100a1b43a8cbdb4368c92b32ec8b4b2d0f0e0b151fdb6b0d55eebb0c1e12ab01eb719b01037e0afa94676aec04cbbae9f33ceae7dab5fadeb8e97adbee75dad8192d2acfc9db3acfa5fb3abd1ce00abadfb45aba085baab083cc7aaca9169aab824efaaa2ac27a9578f43a9399454a9219e7b
  | 7, 10 => 0xcfab6502cf764727cf3c2a5fcf14380ccefdef5bcec24d60ce5e7691ce1679b9cdffe65ccdf37e53cd974070cd5739facd44cd80cc576b08cbf350a5cbc63ce5cba5222acb54035dcafd6bbdcaf3b50fcaae8294ca9bbd7dca5cc39cca472c2aca3c7572c927175ac9202378c8f26b4cc85a12cdc8261d77c74e1866c74069bcc730abb0c71353fdc5dfd410c5c1d921c551dce4c54ce7a6c54bd80dc5475b0fc4edefccc4cc410ec4421c25c40e18f6c3f5a761c3c4d2fec32c5e84c3210f03c2605d6dc216fef1c200fca8c1d46443c18aba8dc11f18b5c0913df2c0804dacc021465fc003e921bf569422be855e35be713df6bdc03678bdb3e450bd8d1813
  | 7, 11 => 0xe1470e65e1077c27e0cf511de09dfbcce08f6067e0015e6edeee27ecde5f78ecde00f521ddfaecbadde2ecacddba8595ddb835e9dd53a166dcccb1b4dcc7593ddcad4c27dcaa4c93dc657821dc2d1153dc07c560dbacb6aadbab524fdb8b834bdb7409d2db44c7a0db399693dafbf2fedab80af6da86b7b4da1fed82d9a4faf1d9a2ad71d9984439d93dbef1d8e0665fd8d80e0bd8d24cefd8b486f5d8af0c8ed70322bed62ae13dd6046ff9d5ca0780d5c7ae39d5bfeeb8d5917888d541c232d5067746d4a036c4d4823c91d3e3d855d3c8b82fd37a265ed36cc114d3460116d29d4c98d29ce071d1fce127d1f178f1d14559c6d04f4769d04b8feecfcea77f
  | 7, 12 => 0xf32371f6f2efe03bf2bf0bd8f2b3260af2aa8548f2a2b254f24c5cdef226975ef2184e9af1ca359af1a5004df101ad9ef0e60ae7f0cdc61bf050fcfcf002dfd9f0026914efea776eefa6e514efa45349ef860791ef0811efeecf8610ee4d150fee2bd2d8ee0a67adedf56e48ed80b709ed66da21ec8750edebfb57f7ebedbbdfeba48d01eae4bbcbeaddbe6fe9bd5441e98d26d8e97a4e34e909a3aee8f85e2ae8e3d4aae8b9b88ae8937318e758e99fe74409ade6a3e1f4e64adac5e5e68811e5c8a6d5e5bf0f32e4fb287ce4bbaa12e4716d0fe3b8f07de3b4f0e8e34b1fe9e334c597e2e04f76e27d7739e26bf825e235a5a9e1933521e16a1d4de15485db
  | 7, 13 => 0xffe9bb3bffc22430ffbd0a64ff9b4bc7ff7b92f2ff63f199fea9ff6bfd53b015fcf7cf8afc3620f5fbdf5e92fbb216adfb75c936fb579f69fab50422fa9f5b04fa4b085dfa42ca62fa0265aef9bc3353f978b0ddf91bc0fbf8e49492f8d00aecf7d55f41f78bea83f76d0a1af6a2d07af672b767f65560c0f62e76c6f5f969a5f5aafe1cf54dc236f5013eedf50128d5f4b826c9f48b452bf36c26d6
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410eb6149ba4b01037e0adbee75dabd1ce00aab824efa93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804e352d75a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb02de112f
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000aaaaaaaa00000000555555550000000033333333000000000f0f0f0f0000000000ffffff0000000000ff00ff000000000000ffff
  | 0, 1 => 0xf0f00000f0f000000ff00ff00ff000000ff0000ffff000000ff000000ff00000000ffffffff00000000ffff000000000000ff00ff0000000000f0f0f0f0
  | 0, 2 => 0x7777000077770000555555555555000055550000555500004444000044440000333333333333000033330000333300000f0f0f0f0f0f00000f0f0000ffff
  | 0, 3 => 0xff000000ff000000f0f0f0f0f0f00000f0f00000f0f00000cccccccccccc0000cccc0000cccc0000aaaaaaaaaaaa0000aaaa0000aaaa0000888800008888
  | 0, 4 => 0xf000f0f0f0f0f000f000f00ff00ff000f000f000f000f0000ffffffffffff0000ffffffff00000000ffff0000ffff0000ffff000000000000ff00ff00ff00
  | 0, 5 => 0x55005500550055003f003f003f003f00333333003333330033003333333333003300330033003300330033000000000011001100110011000f0f0f000f0f0f
  | 0, 6 => 0xcccccc00cccccc00cc00cccccccccc00cc00cc00cc00cc00aaaaaa00aaaaaa00aa00aaaaaaaaaa00aa00aa00aa00aa00555555005555550055005555555555
  | 0, 7 => 0xff00ff00ff00ff00ff00ff00ff000000ff00ff0000000000ff0000ffff000000ff000000ff000000f0f0f000f0f0f000f000f0f0f0f0f000f000f000f000f0
  | 0, 8 => 0x303030333333333030303030303030300ffffff00ffffff00ffffff0000000000ffff0000ffff0000ff00ffffffffff00ff00ffff00ff0000ff00ff00ffffff
  | 0, 9 => 0xc0c0c0ccccccccc0c0c0c0c0c0c0c0c0a0aaaaa0a0aaaaa0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a050555550505555505050505555555550505050505050505
  | 0, 10 => 0xf0f0f0f3f3f3f3f0f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0f0f0f0f000000000f0f0000ffff00000f0f00000f0f00000f000f00ff00ff000f000f000f000f00
  | 0, 11 => 0x111111111111111111111111000000000fff0fff0fff0fff0ff00ff00ff00ff00f0fffff0f0fffff0f0ff0f00f0ff0f00f0f0f0fffffffff0f0f0f0ff0f0f0f0
  | 0, 12 => 0x3300330033003300323232323232323230303030303030302222aaaa2222aaaa2222222222222222131313131313131311115555111155551111111155555555
  | 0, 13 => 0x33333333ffffffff33333333cccccccc333333333f3f3f3f33333333333333333333333330303030333333330000000033332222333322223333000033330000
  | 0, 14 => 0x3c3c3c3c3c3c3c3c3737777737377777373737373737373733ff33ff33ff33ff33cc33cc33cc33cc3333ffff3333ffff3333cccc3333cccc3333777733337777
  | 0, 15 => 0x5555000055550000554455445544554455005500550055005454545454545454505050505050505044444444444444443f3f3f3f3f3f3f3f3f003f003f003f00
  | 1, 0 => 0x5555555577777777555555555f5f5f5f555555555555555555555555505050505555555544444444555555550000000055555050555550505555444455554444
  | 1, 1 => 0x55aa55aa55aa55aa55775577557755775555ffff5555ffff5555aaaa5555aaaa5555777755557777555555ff555555ff55555555ffffffff55555555aaaaaaaa
  | 1, 2 => 0x88008800880088008080808080808080777777777777777766666666666666665f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a575757575757575755ff55ff55ff55ff
  | 1, 3 => 0x8888aaaa8888aaaa88888888cccccccc88888888cccc888888888888aaaaaaaa8888888888888888888888888080808088888888000000008888000088880000
  | 1, 4 => 0xa0a0a0a000000000a0a00000a0a00000a000a000a000a00099999999999999998a8a8a8a8a8a8a8a88cc88cc88cc88cc88cc888888cc888888aa88aa88aa88aa
  | 1, 5 => 0xa8a8a8a888888888a8a88888a8a88888a888a888a888a888a5a5a5a5a5a5a5a5a0f0a0f0a0f0a0f0a0aaa0aaa0aaa0aaa0a0aaaaa0a0aaaaa0a0a0a0a0a0a0a0
  | 1, 6 => 0xaa888888aa888888aa55aa55aa55aa55aa00aaaaaa00aaaaaa00aa00aa00aa00aa00aa0000000000aa000000aa000000a8a8a8a8a8a8a8a8a8a8a8a8a0a0a0a0
  | 1, 7 => 0xaaaa888888888888aaaa5555aaaa5555aaaa0000aaaa0000aaaa000000000000aaa8aaa8aaa8aaa8aaa0aaa0aaa0aaa0aa88aa88aa88aa88aa88aa8888888888
  | 1, 8 => 0xaaaaaaaa55555555aaaaaaaa0000aaaaaaaaaaaa00000000aaaaaa88aaaaaa88aaaaaa00aaaaaa00aaaaa8a8aaaaa8a8aaaaa0a0aaaaa0a0aaaa8888aaaa8888
  | 1, 9 => 0xaaaaaaaaaaaa0000aaaaaaaaaaa0aaa0aaaaaaaaaa88aa88aaaaaaaaaa00aa00aaaaaaaaa8a8a8a8aaaaaaaaa0a0a0a0aaaaaaaa88888888aaaaaaaa80808080
  | 1, 10 => 0xaaaabbbbaaaabbbbaaaaaaaaffffffffaaaaaaaaffffaaaaaaaaaaaabbbbbbbbaaaaaaaaafafafafaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0a0aaaaaaaaaaaa8888
  | 1, 11 => 0xafafafafafafafafafafaaaaafafaaaaafaaafaaafaaafaaababababababababaaffaaffaaffaaffaaffaaaaaaffaaaaaabbaabbaabbaabbaaaaffffaaaaffff
  | 1, 12 => 0xbbbbbbbbb3b3b3b3bbbbbbbbb0b0b0b0bbbbbbbbaaaaaaaabbbbbbbb33333333bbbbbbbb00000000bbbbaaaabbbbaaaabbaabbaabbaabbaababababababababa
  | 1, 13 => 0xc0c0f0f0c0c0f0f0c0c0ccccc0c0ccccc0c0c0c0c0c0c0c0c0c0c0c000000000c0c08080c0c08080c0c00000c0c00000c000c000c000c000bbbbbbbbbbbbbbbb
  | 1, 14 => 0xc8c8c8c8c8c88888c8c8c8c8c0c0c0c0c8c8c8c888888888c8c88888c8c88888c3c3c3c3c3c3c3c3c0ffc0ffc0ffc0ffc0f0c0f0c0f0c0f0c0ccc0ccc0ccc0cc
  | 1, 15 => 0xcc88cc8888888888cc888888cc888888cc33cc33cc33cc33cc00cc00cc00cc00cc00cc0000000000cc008800cc008800cc000000cc000000c8c8c8c8c8c8c8c8
  | 2, 0 => 0xcccc4444cccc4444cccc3333cccc3333cccc0000cccc0000cccc000000000000ccc8ccc8ccc8ccc8ccc88888ccc88888ccc0ccc0ccc0ccc0cc88cc88cc88cc88
  | 2, 1 => 0xccccc8c8cccc8888ccccc0c0ccccc0c0cccc8888cccc8888cccc8888cccc8080cccc8888c8c88888cccc8888c0c08080cccc888888888888cccc888800000000
  | 2, 2 => 0xccccccccc0c0c0c0cccccccc88888888cccccccc33333333cccccccc00000000cccccc88cccccc88cccccc88cccc8888cccccc00cccccc00ccccc8c8ccccc8c8
  | 2, 3 => 0xcccccccccfcfcfcfccccccccccccccccccccccccccccc0c0cccccccccccc8888cccccccccccc0000ccccccccccc0ccc0cccccccccc00cc00ccccccccc8c8c8c8
  | 2, 4 => 0xcfcfcfcfcfcfcfcfcfcfcccccfcfcccccfcccfcccfcccfcccdcdcdcdcdcdcdcdccffccffccffccffccccffffccccffffccccddddccccddddccccccccffffffff
  | 2, 5 => 0xeaeaeaeaaaaaaaaaeaeaaaaaeaeaaaaae0e0e0e0e0e0e0e0ddddddddddddddddddddddddccccccccdddd5555dddd5555ddccddccddccddccd5d5d5d5d5d5d5d5
  | 2, 6 => 0xeecccccceecccccceeaaeeaaeeaaeeaaeeaaeeaaaaaaaaaaeeaaaaaaeeaaaaaaee00ee00ee00ee00ececececececececececececcccccccceaeaeaeaeaeaeaea
  | 2, 7 => 0xeeeeeeee00000000eeeecccceeeecccceeeecccccccccccceeeeaaaaeeeeaaaaeeeeaaaaaaaaaaaaeeee0000eeee0000eecceecceecceecceecceecccccccccc
  | 2, 8 => 0xf0a0f0a0f0a0f0a0f00ff00ff00ff00ff000f000f000f000f000f00000000000f0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeecccccccceeeeeeeeaaaaaaaa
  | 2, 9 => 0xf0f0f0f000000000f0f0f000f0f0f000f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f00f0ff0f00f0ff0f00000f0f00000f0f0000000000000f0c0f0c0f0c0f0c0
  | 2, 10 => 0xf0f0f0f0f0f00000f0f0f0f0f0c0f0c0f0f0f0f0f000f000f0f0f0f0e0e0e0e0f0f0f0f0c0c0c0c0f0f0f0f0c0c08080f0f0f0f0a0a0a0a0f0f0f0f00f0f0f0f
  | 2, 11 => 0xf0fff0ff00ff00fff0f0fffff0f0fffff0f0ffff0000fffff0f0f0f0fffffffff0f0f0f0f3f3f3f3f0f0f0f0f0f0f0f0f0f0f0f0f0f0c0c0f0f0f0f0f0f0a0a0
  | 2, 12 => 0xf5f55555f5f55555f5f0f5f0f5f0f5f0f3f3f3f3f3f3f3f3f3f3f3f333333333f3f3f3f300000000f3f3f0f0f3f3f0f0f3f0f3f0f3f0f3f0f0fff0fff0fff0ff
  | 2, 13 => 0xfaaaaaaafaaaaaaafa00fa00fa00fa00f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0f8f8f8f888888888f8f88888f8f88888f5f5f5f5f5f5f5f5f5f5f5f555555555
  | 2, 14 => 0xfafaaaaafafaaaaafafaaaaaaaaaaaaafafa0000fafa0000faf0faf0faf0faf0faf0faf0f0f0f0f0faf0f0f0faf0f0f0faaafaaafaaafaaafaaafaaaaaaaaaaa
  | 2, 15 => 0xfc00fc00fc00fc00fafafafafafafafafafafafafafaaaaafafafafaf0f0f0f0fafafafaaaaaaaaafafafafa00000000fafaf0f0fafaf0f0fafaf0f0f0f0f0f0
  | 3, 0 => 0xfcfca8a8cccc8888fcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0fcf0f0f0fcf0f0f0fcccfcccfcccfcccfcccfcccccccccccfcccccccfccccccc
  | 3, 1 => 0xfcfcf8f8fcfcf8f8fcfcf8f8f0f0f0f0fcfcf8f8cccc8888fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0fcfcccccfcfcccccfcfcccccccccccccfcfca8a8fcfca8a8
  | 3, 2 => 0xff000000ff000000ff00000000000000fefefefefefefefefefeaaaafefeaaaafcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcccccccccfcfcfcfc00000000
  | 3, 3 => 0xff00ff0000ff00ffff00ff0000000000ff00f000ff00f000ff00cc00ff00cc00ff00aa00ff00aa00ff000f00ff000f00ff0000ffff0000ffff000000ffffffff
  | 3, 4 => 0xff00ff00ff00ff00ff00ff00ff00f000ff00ff00ff00cc00ff00ff00ff00aa00ff00ff00ff000000ff00ff00f000f000ff00ff00cc00cc00ff00ff00aa00aa00
  | 3, 5 => 0xff0fff0fff0fff0fff0fff0f0f0f0f0fff0f0f0fff0f0f0fff00ffffff00ffffff00ffff0000ffffff00fff0ff00fff0ff00ff00ffffffffff00ff00ff00ffff
  | 3, 6 => 0xff55ff55ff55ff55ff55ff5555555555ff555555ff555555ff33ff33ff33ff33ff33ff3333333333ff33ff3300000000ff333333ff333333ff11ff11ff11ff11
  | 3, 7 => 0xffaa0000ffaa0000ffa0ffa0ffa0ffa0ffa0ffa0ff00ff00ff88ff88ff88ff88ff88ff88ff00ff00ff88ff8888888888ff888888ff888888ff80ff80ff80ff80
  | 3, 8 => 0xffaaffaaffaaaaaaffaaffaaff00ff00ffaaffaaaaaaaaaaffaaffaa00000000ffaaff00ffaaff00ffaaff00ff00ff00ffaaaaaaffaaaaaaffaaaaaaaaaaaaaa
  | 3, 9 => 0xffccaa88cccc8888ffcc8888ffcc8888ffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ffc0ff80ffc0ff80ffc0ff00ffc0ff00ffaaffaaffaaffaa
  | 3, 10 => 0xffccff88ffccff88ffccff88ff00ff00ffccff88cccc8888ffccff00ffccff00ffccff00ff00ff00ffccccccffccccccffccccccccccccccffccaa88ffccaa88
  | 3, 11 => 0xfff00000fff00000ffeeffeeffeeffeeffeeaaaaffeeaaaaffccffccffccffccffccffccffccccccffccffccff00ff00ffccffccccccccccffccffcc00000000
  | 3, 12 => 0xfff0fff0ffc0ffc0fff0fff0ff00ff00fff0fff0f0f0f0f0fff0fff000000000fff0ff00fff0ff00fff0ff00ff00ff00fff0f0f0fff0f0f0fff0f0f0f0f0f0f0
  | 3, 13 => 0xfffcfffcfffcfffcfffcfffcccccccccfffafffafffafffafffafffaaaaaaaaafffafffa00000000fffaaaaafffaaaaafff0fff0fff0fff0fff0fff0fff0f0f0
  | 3, 14 => 0xffff0000fff00000ffff0000ffcc0000ffff0000ff000000ffff0000f0f00000ffff0000cccc0000ffff0000aaaa0000ffff00000000ffffffff000000000000
  | 3, 15 => 0xffff333333333333ffff333300000000ffff0f0fffff0f0fffff0f0f0f0f0f0fffff00ffffff00ffffff00ff00ff00ffffff0000ffffffffffff0000ffff0000
  | 4, 0 => 0xffff8888c0c08080ffff888888888888ffff8080ffff8080ffff7777ffff7777ffff5555ffff5555ffff555555555555ffff4444ffff4444ffff3333ffff3333
  | 4, 1 => 0xffffaa00ffff0000ffffa8a8ffffa8a8ffffa0a0ffffa0a0ffffa0a0ffff0000ffff8888ffff8888ffff8888ffff8080ffff8888ffff0000ffff8888cccc8888
  | 4, 2 => 0xffffaaaaf0f0a0a0ffffaaaaeeeeaaaaffffaaaacccc8888ffffaaaac0c08080ffffaaaaaaaaaaaaffffaaaa00000000ffffaa88ffffaa88ffffaa00ffffaa00
  | 4, 3 => 0xffffc0c0c0c0c0c0ffffbbbbffffbbbbffffaaaaffffaaaaffffaaaaffffa0a0ffffaaaaffff8888ffffaaaaffff0000ffffaaaaffaaaaaaffffaaaafafaaaaa
  | 4, 4 => 0xffffccccffff0000ffffccccffccccccffffccccccccccccffffcccc00000000ffffcc00ffffcc00ffffcc00ffff0000ffffc0c0ffffc0c0ffffc0c0ffff0000
  | 4, 5 => 0xfffff0f0fff0f0f0fffff0f0ff00f000fffff0f0f0f0f0f0fffff0f000000000fffff000fffff000fffff000ffff0000ffffeeeeffffeeeeffffccccffffcccc
  | 4, 6 => 0xfffffcfcfffffcfcfffffcfcccccccccfffffafafffffafafffffafaffffaaaafffffafaaaaaaaaafffffafa00000000fffff0f0fffff0f0fffff0f0ffff0000
  | 4, 7 => 0xffffffaaffffaaaaffffffaaaaaaaaaaffffffaa00000000ffffff00ffffff00ffffff00ffff0000ffffff00ff00ff00ffffff00ff000000ffffff0000000000
  | 4, 8 => 0xfffffff0fffffff0fffffff0ffff0000fffffff0ff00ff00fffffff0f0f0f0f0fffffff000000000ffffffccffffffccffffffccccccccccffffffaaffffffaa
  | 4, 9 => 0xffffffff88888888ffffffff80808080ffffffff55555555ffffffff33333333ffffffff0f0f0f0fffffffff00ff00ffffffffff0000ffffffffffff00000000
  | 4, 10 => 0xffffffffc0c0c0c0ffffffffc0c08080ffffffffc0c00000ffffffffaaaaaaaaffffffffaaaa0000ffffffffaa00aa00ffffffffaa000000ffffffffa0a0a0a0
  | 4, 11 => 0xfffffffff000f000fffffffff0000000ffffffffeeeeeeeeffffffffccccccccffffffffcccc8888ffffffffcccc0000ffffffffcc00cc00ffffffffcc000000
  | 4, 12 => 0xffffffffffccffccffffffffffaaffaaffffffffff00ff00ffffffffff000000fffffffffcfcfcfcfffffffffafafafafffffffff0f0f0f0fffffffff0f00000
  | 4, 13 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffaaaaffffffffffff0000fffffffffff0fff0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x9963b5690d49a65782da7569400959f869d8f4002617e1a76350009923c5690d40025b7e1a76390009963b5691249a6578c5a726d40095df869d6b4002488c60b73100095e3069c9b4922077e1a75694009a63a5690d4
  | 5, 0, 0 => 0x2698ea135691e5002658ed5a4788550024882de169d1e50024882df87315a500248825a75690d5002577e1a753c9b500248829a75691e5002578c1a7478d25002487e1a7478ac500248821f869d5a5002697c1a75690d5002487e1a7478925001f867d5a478d25002487e1e754c9b50024882da7414565002648f1c15691e5
  | 5, 0, 1 => 0x2487315a26c2250024869d5a478be5002487e1a7568945002487e146478d25002487e1a7568a45002485690d0fc225002487e1a75509b5922457e15a478d26002487e1a761d5a5921f869d5a4346a6001f869d5a4340b50024882da75691b5002488f1975690d5002698e95a478855002487e1a754cb150024882df869d535
  | 5, 0, 2 => 0x1f869d0d1580b5002487e1a754d0d50024f7e1a75b11e5922458c15a478d26002487e1e95150d5002487e1cc5690d5002648f15a478d25002487e15326c3f5002487e15a1c03f59a6578c5a7478d269a6577e1a75689b60024869d5326c225002487e1a75690d5002487e15a3487350024869d5a1c0225002488c5a7528f45
  | 5, 0, 3 => 0x2648ed5a478d25002647e1e5478d25002488c1a75690d592245875f85691e60024869d5a4788c5002487e15a3d03f5002557e1a75689b5002695691e3480e5002698e95a3486c50023a5691e348005002487e1c95689b50024869d5a3d0225002487e1a75690c5002487e1a75610d5002487e1a7569025002658ed5a3486c5
  | 5, 0, 4 => 0x2486655a478d25002648f21d5691e5002488eda75690d500248829a75691750024869d5a348715002487e1e569d0d5002648f11e348565002487e1a75690b5002647e1a75690d5002487e1ce69d5a5002487e11e3485c5002618c1a7644d250025a9220b69d5a5002487e1a743456500248815a75690d5002567e1a75690d5
  | 5, 0, 5 => 0x2488c60b69ced50024869d4b478d250024882d5a4143f5002487d9a75689b5001f869d5a3486e5001a75691e348235002487e1a73bc9b5922458cdf85691e6002487e1d65690d5002618c1e6478d25002699155a478d25002487e1ca5690d5002485691e348435002488c5f87309b500248885a75690d5002487e1a7544f85
  | 5, 0, 6 => 0x2487e1a76355a5002488b5f869d0d5002487e1a7568765002648f1e1478d25002487e1cf69d5a5002698b62569cd25002487e1e169d0d5002487e1a7568f75002698e95a478d25002487e1a7569125002487e1a754caf5922458b5f8478d26002487e1a75690a5002487e1a7568a150024e7e1a75b51e5002658ed5a478d25
  | 5, 0, 7 => 0x2648f1d2568d25001f869d5a2740b5002617e1a75ad1e5002658ed1e348565002487e1cc568955002487e1a75690f5921f869d5a478a46002487e1d569d5a5002487e1a754cb950024882da35691e5002487e1a75589b5002658edc55691e5002487e1e65690d50024882dcd69d5a59223a7e15a45cd26001f869d5a478885
  | 5, 0, 8 => 0x2617e1a753d0d5921f869d5a478e76002487e1a75689d5001a75690d0880b5002488eda7569125002698ea1d5691e5002487d5a75690d5921f868d5a45cd26002658ede5478d25922457e15a4789b6002488c5a75290d5922147e1a75691e6002487e1a754c955002698e91e348565002658ee1d5691e5922327e1a75690d6
  | 5, 0, 9 => 0x2487e15a4343f5921f868d5a3b49b60024882da75687250024869d5a434225001f869d5326c0b5001f869d5a1c00b5002648f15a4789b5002657e19e5690d5002698e55a478d25002647e1e8478d250025b7e1a75690859a64882da7568ed6001f87315a26c0b5002487e1a75490d5002488c1a75690f5001f85690d0fc0b5
  | 5, 0, 10 => 0x1f869d5a3d00b50024882df369d5a5001f85691e348415002487e1a754c9b5001f869d5a454d25002487e1a7568705002659195a478d25002487e1d7568fa5001f169d5a478d25002487e1a45690d5002488c1a745cd25002487e15a3f4d25002487e1cc5689b5002645691e3480c5002487e1a73ccd25921f869d5a478e66
  | 5, 0, 11 => 0x24882da75690e5002488e9f85690d5001f869d5a478c75002617e1a76457b5002487e10d1583f5002658edd9568d25002487e1a7568f45002487e1a763ceb5002488c1a73b49b5002487e1a754cc05002698ea25568d250024869d0d1582250024889da75690d5002487e1cc568c05002698ea2d478d2595e4882df869d5a6
  | 5, 0, 12 => 0x2487e1a35690d5002648f15a4788550023b5691e3480150024869d1e3485a50024869cef26c2250020b69d5a4140b5002487e15a26c2e5002658ed5a4789b5921f869d5a4345f60023c5691e348025002487e1a71c0565002658fe3b5691e5002487e1a75aced5002487e1a726c575002487e1cc26c565002487e1a7348775
  | 5, 0, 13 => 0x2655691e3480d50026482da75691e5002487e1e876cd25002487e1e95209b59223a7e15a478ca60024869d5a418d250024882da7569055002487e15a2843f5002487e1a76390d59a6488c5a73b49b6002487e15a478b65921f869d5326c6c6002487e1e645cd259223d7e1a75690d6002487e1a73d0565002698e95a4789b5
  | 5, 0, 14 => 0x2648f15a3486c5922458d9f8568d2695e488c5f869c9b6001f869d50478d25002487e1e63b49b5002487e1e75689b5001f869d1e348585002487e15a4788f50024869d5a414175922177e1e969d1e6
  | 6, 0, 0 => 0x1f869d5a478c002d800921f8765c569d5a6002618b1f869d1e349800921f869d5a26c6560024869d5a4790d089800921f869d5a26c686002547e1a7568c51b1800921dc568fc34822600248919a75691e349800921f869d5a3b4c0600248875a7568bd1b1a488c1a75691e348857001f85691e3483f02d800921f87a5a73b49b60024869d5a4787a0898009221d69d5a1b0226
  | 6, 0, 1 => 0x2487e1c768d5a479800921f85691e4343f6002487e1a75691e22da65986487e1e9478d2700248875f87995a479800921f85691e1e83f6002487e1dc6715a3498009221d7e15a1b03f6002698e9a75691e349800921f869d5a478e06002487e1a73a06c1598009963b7e15a478d26002487e1db69d5a349800922257e1a7348566002487e1a75691e26d8009222d875f869d1e6
  | 6, 0, 2 => 0x2488961d7e1a7569a488c5f87a5a74789b7921f86c9a75691e349c00921f869d5a478da600248771a75689b089800921f869d81568d26001a75691e0881902d800921f8749a734856600248905f869d5a349800921f869d1e374566002657e19e5691e349800921f85691e3c8d26002547e1a75e95a479800921f869d5a3484f600248811f869d5a4798007e1a75691e3a00b6
  | 6, 0, 3 => 0x2487e1a75693b479a487e1a7569173486c70024869d5a478d2089800921f8765a7348566002487e1dc5689b0fd800921f869d5a4a4856002487e1a754d14349800922137e1a75686c600269921f869d5a435800921f869d6d478966921f869d933b4d21b1c009a63a7e15a478d26002698e9f05691e349a487e1a75691e3a06a7002488c5df69d1e349800921f87315a4789b6
  | 6, 0, 4 => 0x2487e1a754d1e26d800921f869d5a478d96002488f1f55691e349800921f869d5a2146c6002487e1a73b49b159800921f869d5a478706002487e1a7569172698009221d7e1d269d5a6002487e1e069d1e3498009223c5691e348456002487e1a75511e349800921f85691e36c326002487e1e95151e26d800921a75f91e2a0226996487e1e95691e26dc00991f8749a7568d26
  | 6, 0, 5 => 0x2487e1e869d1e3498009221d7e1a7434566002487e1a75691e35d8009220369d5a4787f6002487e1a75691e301a488b1f869d5a4789b7002487e1b969d5a479800921f85f91e2a03f60025c7e1d869d5a349800921f869d5a4b91e6002487e15a478d20fd800921f87a5a2478d26001f87215a478b402d8009221b7e1a75691e6001f869d5a4149b02d8007e1a74789b1580b6
  | 6, 0, 6 => 0x2487e1b369d5a349800921f87b5a7478a86002487f5a7478d2149800921f869d5a4784d6002037e1a75691e02da48849f869d5a478a87972487e1a75689b1b1e48916317e15a478d270024869d5a3b8d2089800922117e1a75691e6002487e1a75694a3d1800921cc5691e348226002487e1b85691e26d800986488c1a7478d26002487e1a75690d4218009221d7e1d969d5a6
  | 6, 0, 7 => 0x2618c1a753d1e3498009223b765a7568d26002487e15a478aa0fd8007e1a75ed5a4780b6002487e1a75691e27d8009220f69d5a478d260024869d775691e089800921f8795d969cd26002487e1a75691e3a1800939f869d5a4789b60026984df069d5a479800921f868d5a3486c6002487e1a756926349800921f8771a75690d692232875f869d5a479c00921f86915a478d26
  | 6, 0, 8 => 0x248875f569d5a479800921f85dd5a4783f6002487e1a7568951e980069d1e348560880b60024869d53478d2089800921f869d5a478c26002657e1c56795a479800941f869d5a478c56002697c1a75691e215800001f869d5a4340b50024d7e1a75691e209a487e1eb69d5a478d270024869d5a47822065800921f869d5a478a96002487a545478d208980092231875a75291e6
  | 6, 0, 9 => 0x248881a75691e349800921f869d5a3286c600248805f869d5a4798009220569d5a4789b60023a7e15a478d202d8007e1a75691e3240b6002487e1e66455a349800921f869d62478d26002488fe3b69d5a4798007e11e348560fc0b6002487e153478d20fd800921f869d1e15815600248915f85691e349800921f85691e0fc1969a6577e1a75691e349c009223069d5a4789b6
  | 6, 0, 10 => 0x2487e1a756937349800875a75691e2f40b6002487e15a478d2145800922317e1a75690d6002487e1c85691e2d1a487e1a7568f834885700248831a75691e349800921f86995a478d26002487e1a75690d02d800921f869d5a478836002697c1a35691e349800875a75691e0880b6002487e1a75690526d800921f869d1e26c566002486ada75691e349800921c569d5a478226
  | 6, 0, 11 => 0x2487e1a7568d20b1800921f869d5a478b86002487e1a75691e385a487e1a7568ed26c6c7002657e19e478d2159800875f85691e0fc0b6002487e1a75691e321800921f87155a4783f6002487e1a75cd1e349800921f869d1e348396002487e1a75b11e26d800921f869d6b5691e6002487e1c86815a4798009861d7e1a753d1e6002487e1a75651e349800921f869d5a478f46
  | 6, 0, 12 => 0x2488c15a478d20fd800002487e1a75690d5002487e1a7568e818d800921f869d5a434eb6002487e1a75ed5a479800921f869d5a478846001f869d5a478d6019800921f869d5a478ce6002487e1a75693c26da65921f869d5a45cd27002487e1a75691e319800921f869d5a478d36002487e1a75691e389800991f869d5a4789b60024880df869d5a4798009a6488b5a7478d26
  | 6, 0, 13 => 0x922458b1f85691e349c00921f869d5a478de6002487e1a7568e51b1800922167e1a75691e6002487e1a7568d211d8009223b69d5a4789b6002488ddf869ced34980097e487e1e9478d26001f869d5c478d2021800921f869d5a4c09b6002487e1a75690d3f1a487e1a758d5a478d2700265875f86795a479800921f8795a74789b60024869d1e34856089a487e1a75690d348857
  | 6, 0, 14 => 0x2658ed9e5691e3498007e1a75691e2140b6000009923c5691e349400991a75691e348226002557e1a75691e349800921f869d5a478c96002657e1e56791e349800921f8478d21583f6002487e1dc69d53349a4891df869d1e3b4d27002488f1975691e215a65921f87995a478d27002487e1c95691e349800921f869c851b0566002137e1a75691e02d800921f869d945691e6
  | 6, 0, 15 => 0x2487e1a75692d26da487e1a756917348857002487e1a75c91e349800951f869d5a478c56002609223169d1e349800921f869d5a34866600248875a75691e2f5a50921f8721a75691e7002488a1a75690526d8009221d69d5a478226002657e1e45691e349800921f869d5a414c06002487e1a7478c0159800921f869d5a479076002488e9f85691e349800921f85691e348406
  | 6, 1, 0 => 0x248875bf69d5a479800921f87b1a75691e6002488c5a755d1e349800922257e1a7568bf6002487e1dc568fc215800921e569d1e348226002487e1bd5691e3498009222d895f869cd2600248875f85691e0fd800921f869d1e3a0566002487e1b4568d219d800921f8785d269cd26002647e15a478d20fd8009a6658f15a478d26002487e1a7498d2159800922357e1a75690d6
  | 6, 1, 1 => 0x248875f86915a479a487e1e65691e3488570024882df869d5a1b1800922317d1a7478d26002487e1c169d5a1b18007e5a75691e3480a6002487e1e5478d20fda69986488c5a7478d27002487e1a75693d349800995f85691e348426002649223c5691e349800921fc7e1a7478d26001f868d5a478d202d800921a747856088196002487e1a75694f4358009215a478850fc226
  | 6, 1, 2 => 0x2617e1a76454f349800921f8701a75691e60024884df869d5a4798009aa127e1a75691e6002487e1a754d1e325800921f869d5a4c89b6002487e1a75691e191a488e9f85694f478d27002487e1a7568f826d800921f86d1a75689b6002487e1a75691e2b9800971f869d5a450d26002487e160478d20e1800921f869d5a2c46c6002487e1a7584d21b18009223b5691e3483f6
  | 6, 1, 3 => 0x9a6488c5a75691e26dc009222869d5a414c06002487e1a76455a26d800921f869d5a4343f6921f869d5a478d217dc007e1a75691e3280b6002487e1a7568d204d800921f869d5a4788560024882da765d5a47980092228569053483f6002487e1a75693c1b1800921f869d5a478186002487e1c8478b4159800921f869d5a508956002487e1a74149b159800921f87bda73b4d26
  | 6, 1, 4 => 0x24869d5a478d2035800921f8731a75689b60024869d5a478d214d800921f869d5a478146002487e1bb5691e349800921f869d5a26c7a6001f869d5a450d2011800921f869d5a434bd60024880df869d1e159a487e1a75691e3a0e37002487e1a75690d055800921f869d5a434226002487e1a75a15a4798009a5f069d5a3486c6001f069d5a478d20018009223069d7b5691e6
  | 6, 1, 5 => 0x2488c5f87311e349800972487e1a7568b16002487dda75691e34980092227875a75691e6002487e1a7568d21ad8009724882df869d5a6002487e1a7569213498009220b69d5a479056002487e1a756938349800971f869d53450d2600000921f869d0d159400921f868d5a478d26002487e1cc5691e215800921a7568f8348226002487e1a75ed1e159800921f869d5a4349b6
  | 6, 1, 6 => 0x1f869d1e2145602d800921f869d5a45c9b6002487e1a754d1e215800921f869d1e3245660024869d5a478b9089800986487e1e6478d26002487e1e95151e215800921f8785a74789b60024869d5a488d206da488f5f869d5a478d270024869d91568d2089800921f869d933b49b6002487e15a3e0d20fd800921f869d1e378566002617e1a753d17349800921f869d6a5691e6
  | 6, 1, 7 => 0x2617e1e653d1e349800921f869d5a478ca6002487e1a7478ef349800921f85691e2e43f6002547e1a7478c5159800921f869d5a26c5f6002487e1a75691e425800921a75689b1b022600248875a7478bd159a487e1a75691e3946a70024869d5a434d2089800921f86455a3483f69222e7e1a75691e349c009221d69d1e1582269221d7e1a75690d215c009223a7e11e348566
  | 6, 1, 8 => 0x2487d9a75691e3498009223a875f85691e6002487e15a26c6c0fd800921f85690d3483f6002487e1a75691f34980095e487e1a75689b6002487e1e97715a26d8009221d7e11e1583f6002487e1a75691e335800921f869d5a494d26002488b5f869d1e26d8009222f7e1a7478d2695e487e1e969d1e349c00921f869d5a434706002487e1a75690d3e9a487e1a756928478d27
  | 6, 1, 9 => 0x2488f1c165d5a4798007e1a75694226c0b60025c7e1a7568d21bd800921a756905348126002487e1cc568d226d8009221d80da75691e6002488f197568d21b1800979f869d5a478d2600248785a7478d2089800921f869d5a46c9b6002487e1a7568d20dd800921f869d5a4889b60024869d933b4d208980092228735a7568d26002487e1e65691e26d800921f869d5a478b06
  | 6, 1, 10 => 0x2488f1a35691e349800921f869d5a3486d6002487e1a7568ed2c58007e1c169d5a4780b6002488c1a75691e215800922257e1a75689b60024882df869d5a3b5800921f869d5a3482d6002487e1933b4d20fd800921f869d5a4783460025c7e1a7450d2159800921f871da75691e6001f869d5a3486c02d800921a7569173482260024869d5a47895089800921f8568f03483f6
  | 6, 1, 11 => 0x2517e1a75691e349800951f8711a75691e6002488b5a7478d2089800961f869d5a478d26931f869d5a478d21a9c00921f8569173483f6002487e15a478950fd800921f869d5a1e86c6002487e1de69d5a26d80096e487e1a75690d6986487e1c569d5a479c00921f85691e2803f60024884df869d1e1598007e1a75691e2c40b60020b7e1a75691e02d800921f87851e3483f6
  | 6, 1, 12 => 0x2487e1e969d1e329800921f869d5a434b46001f869d5a4f11e02d8009724869d5a26c226002487995a478d2089800921f8749a75689b60025c875f869d5a4518009215a3486c0fc226002487e1a747885159800921f869d5a44cd26002487e1a754cd226d800921f869d5a478e56002487e1a75690d1b18007e1a75691e348026002487e1a7568d21c1800921f869d5a4787e6
  | 6, 1, 13 => 0x1f869d5a26c0b01da48875f869d5a4785f70024869d5a3a06c0898009220b69d5a478986002487e1a764cd21e5800972487e15a26c3f600248895a7568d2089800921f869d5a4784a6002487e1dc568d21d1800991f869d5a478856002487e1d969d5a26d800921f869d5a4ac856002487e1a75bd5a479800921f869d6d3b49b6002487e11e3c4d20fd8009222d7e11e3483f6
  | 6, 1, 14 => 0x2487e15a3a06c0fd800921f869d5a5089b600248895f8568d20fd800995f87659e568d26002488f9f869d5a479a579221d7e1a75691e7002487e1a75692a479800921f869d273484e6002487e1a76457b569800921f869d5a478fe600248875a75693a479800921f8568d22883f6002487e1a756929349800985f869d1e34859600248875a75691e235800921f868d1e348566
  | 6, 1, 15 => 0x2487e1a75691e21d800921f8705a75691e6002647e1a35691e349800921f869d5a4449b60024869d4a478d203d8009223b69d5a478856002487e1a75f8a81b1800002658ed5a478d2500248749a7568d20898009a63869d5a478d26001f869d5a478c5015800921f8795a7478856002487e1a7568d21b1800922357e1a75311e600248865f869d5a4798009223169d4a4789b6
  | 6, 2, 0 => 0x2487e1a75591e349a5c7e1a7569143486c700248765a7568d2089800921f869d5a478806002487e1d2568d20fd800921f87095a478d260025c921f869d5a435a487e1a75691e390d27002487e1a756918349800921f8771a756895600248875f869d5a485800921f869d5a474d2600248875f868d5a479800921f869d5a478b16002487e1a75851e3498009220b7e1a75691e6
  | 6, 2, 1 => 0x1a75691e26c2202d8009223b68d5a478d26002487e15a478d20f9800921f869d25348566002487e1a75693c479800921f869d5a3d0d26921f869d5a478e8215c00921f869d5a47891600265921f87951e349800921a7568ed26c226000009a63a5691e349400921f869d5a4784969223d875f869d5a479c00921f87315a3486c6002488a1a756905215800921f869d1e328566
  | 6, 2, 2 => 0x248875a75690d2f58007e15a4789b0fc0b6002487e1a75686c065800921f86a95a478d26002487e1e9514d21b1800921f8568ed26c3f600248875a75690d089800985f869d4f4789b6002487e1dd69d5a479800921f869d775686c6002697c1a75691e349800921f869d5a26c356002487e1d9568d20fda619223b69d5a478d27002659223b5691e349800922027e1a75691e6
  | 6, 2, 3 => 0x2487e1ba69d5a479800921f869d5a5209b600248875f85690d0fd800921f869d5a478176922127e1a75694c479c00996487e1a75690d6002699223a5691e3498008f1975691e3480b6002488c54a478d20fd800921f869d66478856001f869cd21b05602d800921f869d533486c6002487e1a75691e2ed800921f869d5a26c076921f869d5a478d20a9c00952127e1a75691e6
  | 6, 2, 4 => 0x1f869d5a4787a02d800875f869d5a1b00b6001f869d4f478d200d800921f8715a75686c698648875f87a5a7479c00995f86795a4789b6002487e1a55691e349800921f87997b5691e6002487e1a75dd5a3d1800921f8478d22ac3f6002647e1e95691e349a487e1a75691e348297002487e1a7568f8215800922367e1a7568d2600248825a75691e349800921a75691e2d4226
  | 6, 2, 5 => 0x9a6487e1cc5691e349c009221d7e1a7568706002488ea2d7e11e349800921f869d5a5290d60024869d5a478bd0558005691e3483f0880b6002487e1a76455a2158007e19e5691e348016002487e1a75689b1e5a487e1f069d5a45cd270024869d5a478220558007e1a75691e4340b6001f87715a3f0d202d800921f87a9a75691e60026169d4f478d2089800921f869d5a434ed6
  | 6, 2, 6 => 0x921f869d5a478ca1b1c00921f869d5a3e0a86002487e1a75691e2dda488e9f85691e3b4d27002487e1a75690d215800921f869d5a478316002488a1a7568d21c9a487e1a75691e3488a7002487e15a4783f0558009221d7e1a7569136002488c1a7568d21b1a487e1a75ed5a478857992487e1e95691e349c00985f853d1e3483f60024c921f869d5a26d800921a75691e26c226
  | 6, 2, 7 => 0x2487e1c169d1e159800921f869d5a4d11e6002487e1a75691e2198009223c65d5a478d26002487e1e969d5a4358009223a895f8568d260025a921f869d5a26d800921f869cd21b05660024869d5a478d8065800921f869d4226c566002487e1b169d5a3498009959e5691e348226921f87c1e65691e349c00921f8765a7568b86002487e15a4789b0fd8007e1dc69d5a26c0b6
  | 6, 2, 8 => 0x2487e15a478da0fd8007e1a75691e3540b6002487e1a75d95a4798007e1a76615a478d26002487e1a756935479800921f869d89568d260026969d5a478d20918007e1a75f91e2a00b6002487e1e169d1e2158007e1a75691e3480b6922368b1f869d5a349c00921f869d1e2c4566002487e1a764ced2158009220b7e1a75690560024882df869d1e15980092df869d1e348546
  | 6, 2, 9 => 0x2487e1a74f11e159800921a7568851b02260025d921f869d5a26d800921f857d5a478d26002657e1a35691e349800991f8705a75691e6002488b6137e1a7479800921f869ced348466002487e1a75691e1e9800921f869d5a434a8600248875f869d5a1b1800929f85691e3483d6921f869d5a478d21a9c00921f869d5a4e49b6002487e1a756917215800991f869d5a3486c6
  | 6, 2, 10 => 0x2487e15a2146c0fd8009223b69d5a3486c6002488a1f369d5a349a488f1f869d5a45cd270024869d5a478c0089800921f869d903b4d26002487e1e569cd21b18009a5f069d1e348566002488b5f869d1e2158007e1cc5691e3480b6002487e1cb5691e3498009215a478d20fc226002487e1a76095a26d800922317e1a745cd26002487e1a75691e435800921f87715a3f0d26
  | 6, 2, 11 => 0x1f869d53478d202d800921a75691e27c2260024882da756905349800921f869d5a4345660024869d5a478e8089800921f8771a75689b6001f869d5a4781902d800921f85691e3003f6921f869d5a478d2179c009222a69d5a478d269864891df869d1e349c007e1e95151e3480b600248896137e1a75698007e1a75dd5a4780b6002487e1dc6855a349800921f87995a478856
  | 6, 2, 12 => 0x921f868d5a478ed349c00921f869d675691e6921f869d5a478d2189c00921f87a51e3485d6002487e1a75691e349800921f85691e3a03f6002617e1a75ed4f479800921f86bd1e3485060024869d5a478d2041800921f869d7e478936002487e1a76215a479800921f85691e348206002487e1a75693e26d800922257e1a756885600269875f069d5a479800921a75691e2a4226
  | 6, 2, 13 => 0x2487e15a478d21e18009223b65d5a478d26922477e1a75691e26dc00972247e1a7568d26002487e1d269d5a215800921f879597478d26001f8715a75691e02d800921f869d5a45cca6002487e1c85691e241800921f869d5a478d56002485691e0fc22065800921f87715a404d26002487e1a75c15a479800921f8745a7568d26002487e1a75f91e2a18009223169d1e3485b6
  | 6, 2, 14 => 0x248801a7568d21a18008c1a75691e3480b6002487e1d969d5a215800921f869d5a478aa6002487e1a7568ee349800921f87315a478d26002487e1a75691e0cd8009221d7c9a75691e6002487215a478b4089800921a75690526c2260024869d1e26c56089800921f8751a75689b6002488a1a75693c415800921f869d1e348116996487e1a75691e329c00921f87219b5691e6
  | 6, 2, 15 => 0x2487e1dc69d5a301800921a75691e318226002487e1e95151e3498009223c65d1e348566996487e1e95691e349c009223a7e15a4789b6002487e1a765d5a4358009220369d5a478156002487e1a75dd5a4798009220369d5a478226002487e1a7568f6349800921f869d4f45cd26002487e1bc5691e25d800921f85690526c3f6002487e11e26c560fd800921f869d5a478d06
  | 6, 3, 0 => 0x996487e1e9478ed349c00921f869d5a3483660024f7e1a75691e315800921f869d58478d269222c7e1a75691e349c00921f86a15a478d2600000921a75690d089400921f869d5a2e46c60024880df85691e0fd8007e1a7478d21580b6002487e1a754d1e349800921a75ed5a478226002488c5f869ced26d8009223169d4a478856002487e1d35691e349800921f869d5a478196
  | 6, 3, 1 => 0x21d7e1a75691e02d8009211e348560fc226002487e1a75691e185800921f8715a75691e600000921f85690d0fd40095df869d5a450d26002487e1a75690d415800921f869d1e434566002487e1dc3f0d21598009223c875975691e6002487e17b5691e0fd800921f869d1e1e856600248875f869c6c159800921f86e15a478d26921f869d5a478ca215c009923c65d5a478d26
  | 6, 3, 2 => 0x1f8795a7478d202d800951a75691e314226002617e1a753d1e215a48875f869d5a4786a700000921f87315a26d400971f869d5a4509b6002488e95a478d208980069d5a478850880b69222c7e1a7478ed349c00921f869d8b478d26002487e1e95551e349800921a75691e324226002487e1ae69d1e349800921f869d5a4bd1e60024e7e1a75691e3498009220b7e1a75690d6
  | 6, 3, 3 => 0x2487e1a7568951b18009221d5691e0fc226002487e1e97495a349800921f8785c169d1e6002487e1a764ced2c5800921f8771a726c566002487e1a75693c4358009223069d5a478d26001f85691e2143f02d8008eda75691e3480b600248875f87715a3f1800921f869d8f5690d6002487e15a478c90fd800921f8568fc3482b6002487e1e169cd21b18009a64882da75691e6
  | 6, 3, 4 => 0x2487e1a75690126d800972487e1a7568b960022869d5a414d202d800921f869d5a468d26002487e1a7478d2159800921f869d5a478dc600248815a75691e349800002487e1a754c9b5002487e1a75f55a479800002487e1a7568705002487e1a756910349800951f85691e3143f6921f869d5a4789b17de487e1b069d5a478d27002488755a478bd0fd800921f86dd5a4787d6
  | 6, 3, 5 => 0x2487e1a35691e26d800921f869d4f3b49b6002487e1e6568d21b1800925a75691e348216002487e1a75b11e349800921f869d7e5451e6002487e1a75b51e2a1800921f869d5a4841560025c69d5a450d2089800995f86795a47885600248861f869d5a479800921f869d5a26c2b6002487e1cd69d5a26d8009222d7e1a73486c6002488c1a7478ed349800921f86ed5a4789b6
  | 6, 3, 6 => 0x2487e9f85691e349800921f869d1e348576002487e1a75691e28d800921a75691e214226002487e1cc478d21598009221d7e1a75691e60024869d5a47822061800921f86d5a75691e6002487e1a75690d315800971f8569143483f6002647e1a75691e349a48915f869d5a478d270026a921f869d5a435800921f869d5a4acd26002487e1db68d5a3498009221369d5a478226
  | 6, 3, 7 => 0x248879f869d5a1b18009223b69d5a478d26002698b5f069d1e3498007e1a7568f83480b6002487e1a75691e1f1800921f8771a7568c96922308b1a75691e349c00921f8795a7478d26002487e1a75dd1e159800921f87a59d478d26002617e1a753d1e329800921f869d5a3481c6002487e1a756924349800921a75691e3483c6002487e1a75692726d800922137e15a4783f6
  | 6, 3, 8 => 0x9220b7e1e969d5a479c00971f869d90568d26002487e1d2705a7569800921f875da75690d6001f86a55a478d2025800921a35691e348226002487e1a756945435a69921f869d5a45cd27921f869d5a478e3349c00921f869d5a478af6002487e1a75691e3fda4890df869d5a478d2700248875f87315a479800921f869d1e1581960025c921f869d5a255800921f85691e2143f6
  | 6, 3, 9 => 0x21d7e1a74785602d8009221d7e1a754d1e6002487e1c569d1e1598009a6257c1a7568d26002487e1a75691e0c18009221d7e1e95151e6921f869d5a478e817dc00002487e1a7568f4599648875f87a55a479c007e1a75691e2e40b6002488c60b69d5a479800921f869d7e5690d6002488a1a756905349800921f86695a478d26002487e1a7568ed2e58007e1a76455a3480b6
  | 6, 3, 10 => 0x2487e1a75691e269800921a7478ef348226002487e1a7568d21d5800921f87c1a75690d6002488c5a7528d21b1800921f869d5a4781a6002487e15a478d20b9800921f87715a3f0b96002487e1c869d5a4358009221d7e1a75611e69222c875f869d5a479c00921f85151e348256002487e1ee69d5a3498007e1a75689b1b00b6001f869d5a434d202d800921f87a1a3478d26
  | 6, 3, 11 => 0x1f869d5a3489e02d8007e1e169d1e3480b6001f869d933b4d202d800921f869d5a5049b6002487e1a756931349800921f869d935690d6002487e15a48cd20d58009223069d1e348566986487e1a75691e3a1c009223c78597478d260024869d5d5691e349800921f869d5a478d16002487e1a75991e349800921f869d80568d260024869d5a478ca0898009923c69d5a478d26
  | 6, 3, 12 => 0x2487e1ad69d1e3498009223b715a75691e600248901f866d5a479800921f869d5a478ad6002487e1e5715a7479800921f869d1e37c4b6002648f1f85691e3498007e1a7569173480b6001f869d5a4789502d800921f869d7e3e0a860024869d5e478d2075800921a75692226c22600248855f869d5a479800921f85691e3283f6002487e1a7568ed255800921f869d5a3e0d26
  | 6, 3, 13 => 0x2647e1a7478d2159800921f869d5a478c4600248899f869d5a349800921f85691e2d02f600248875f869d5a441800921f869d83478d26002487e1a75686c055a487e1a75691e348817002617e1a753cd21b1800921f869d5a478b960022d7e1a7478d202d800921f869d5a3a09b6002487e1a76455a3498009221d69d5a478196002488c21d69d5a47980069d5a3486c0880b6
  | 6, 3, 14 => 0x2487e1a766d5a435800921f869d5a26c6c6002487e1a7478a3159800921a747885158226002488cdf869d5a479800921f869d84478d26002487e1a75690d349800971f869d5a26c0b6002697d5a75691e349800971f869d5a450c96002487e1a75691e32d8009221d7e1a7478566001f87995a478d202d800996387e15a478d26001f8568d21b03f02da487e1a754d1e3486c7
  | 6, 3, 15 => 0x921f869d5a478d2181c00895f869d5a3480b6002487e1d269d5a2dd800921f869d5a348696002488a1f869d5a4358009223a84df85691e6002487e1b669d5a479800921f869d78478d26002487e1a75691e131800921f869d5a3806c6002487e1a749c9b159a699223169d1e3b4d27002487e1a75691c349a69921f869d5a3b49b700267921f869d5a26d800921f869d913b4d26
  | 6, 4, 0 => 0x248839f869d5a479a65922477e15a478d27002488e9f85691e215800921f869d933b4d269221f7e1a75691e349c009223c7e1a75690d600248911f869d1e349800995f86795a3486c6002486b15a478d207d800921f869d5a478d46002487e11e214560fd800921f869d5a3c0d26001f869d5a3a06c02d8009921d7e1a75691e6002487e1a75a51e1ed8009223b69d1e348566
  | 6, 4, 1 => 0x2487e1a75689b1c98009221d7e1e569d1e6002488a1a7414d2159800921f86691e348566002487e1a7478d20a18007e1d269d5a3480b6002487e1a7648ed349800921f869d9154cd26002487e1a756917349800921f869d5a478956002487e1a75691e281800986487e1a75690d6002488f1d265d5a349800921f87a548478d26002487e1a7568d2279800921f8785a7478d26
  | 6, 4, 2 => 0x2487e1a75691e2fd8007e1d969d5a3480b60024869d5a478b1089a619223a7e15a478d27002487e1a7478f13498009222d7e1a7478d260024882da75691e089800921c169d5a478226002698b1a75691e349800921f869d65348656002487e1cc64ced349800922347e1a75691e6002697c1a75691e26d800921a7568d21b0226002488ee1d69d5a479800921a75694226c226
  | 6, 4, 3 => 0x25c7e1a756914215800972487e1a75689b6002487e1d069d5a4798007e1a7568ed26c0b6002488a21d69d5a415a488ce2c7e1a75691e7002487e1e65691e349800921f869d1e2a048600254921f869d5a3e1800921f8568d21b03f6002488ede569d1e349800922177e1a75691e6002487e15a5089b0fd80092221875a75691e60024882da75691e2f5800921f869d9354cd26
  | 6, 4, 4 => 0x1f869d5a480d201d800921f869d5b478d26002487e1e9770ed349800921f869d5a4788e6002647e19e5691e3498008c5a75291e3480b6002487e1a75691e3d58000024882da75690550024869d5a4f11e089800921f869d5a348a26002617e1e469d1e3498009220969d5a4789b6002487e15a478b10fd8009220b7e15a4783f6002487e1a7568c01b1800921f87055a4783f6
  | 6, 4, 5 => 0x2486a95a478d2089800921f85693c4783f6002487e1bc5691e2d1800922287e1cc568d26002488c1a76455a349800921f87991e3b4d26002487e1a7568e81b1800921f869cf834856600248895f869d5a349800921f869d5a4781660021d7e1a75690d02d800921f879d5a478d2600248875a75d55a479800921f869d5a5310d600248819f869d5a479800921f869d7c478a86
  | 6, 4, 6 => 0x2487e1a7478b9159800921f8749a7568d26921f87c1a75691e329c00921f869d91348566002487e1a75689b0118009a5f05691e3483f6002487e1a75691e375800921f87cda75689b6002487e15a26c3f0d5800952487e1a75690d6921fe7e1a75691e349c009221e7e1a75691e6002487e1e969d17349800921f869d5a5090d6921f869d7e478a8215c00921a75686c088196
  | 6, 4, 7 => 0x2487e1a75692c1e9a4c921f869d5a478e870025c921f869d5326da487e1cc5691e348857002487e1a35691e215800921f869d623486c6002487e1a75915a349a488b62c7e1a7478d2700248871f869d5a4798007e1a75691e2700b695e488c5f869d1e349c00951f869d5a478896002488a1f869d53349800921f869d6d3b4d2600248875f869d5a3e1800921f869d5a4e89b6
  | 6, 4, 8 => 0x24882df8771a756980093df869d5a478996002487e1e25691e349800921f869d7e5311e6922327e1a75691e349c00921f879d53478d26002487e1a7568ed26d800972487e1a7568c0600248875f869d91569800921f869d9e5690d6002488f1975691e26d800921f87215a2d06c6002487e1a726c6c1598007e1a75691e0540b6002487e1d969d5a349800921f869d0d348566
  | 6, 4, 9 => 0x2488fdf869d5a479800922348c1a75691e600248875f869d5a435a487e1a75691e26c6a7996488c1a75691e349c00922127e1a75690d6002487e1a7568e21b18009222269d5a478d260024880df869d5a1b18009223169d4a478d26002487e1a756914435800921f869d5a3846c6002487ed5a478d20eda487e1a75691e214197001f869d5a478d21118007e1a75691e26c0b6
  | 6, 4, 10 => 0x24c7e1a7568d21a9800921f869d91568af6002487e1cc568ed26d800921f869d1e348ab6002487e1a75ed5a1b1800921f869d17348566002487e1a756905255800921f869d1e254566002487e1dc568fc26d800921f869d5a3a89b6002487e15a478d20998009221d7e1a75691c6002487fdf869d5a349800921f869d1e348556986487e1a35691e349c00921f869d1e3481e6
  | 6, 4, 11 => 0x1a75691e3482202d800921f869d1e3483a6002487e1a7569033498009221d7e1e169d1e60024865d5a478d2031800921f869d5a478b5600248875f869d933b5800991f8785a7478d26002577e1a753d1e349800922307995a478d2600248901f869d5a435800921a73486c158226002487e1a75695326d8009221d7e1a7568696002485691e26c3f089800921f869d1e348276
  | 6, 4, 12 => 0x2487e1a75691e055800921f85691e3480e6002488e9f8568d21b1800972487e1a726c566002617e1a753d1e3498007e1a7568851b00b60024882da75690526d8009223169d775291e6002487e1a7568c91b1800921f87991e348566002487e1a75690e26d800922297e1a75690d6002487e0d21b0560fd8009221d7e1a7569176002658eda75691e349800921f869d5a4789c6
  | 7, 0, 0 => 0x2487e1a75691e3f09b70024869d5a478d20880b70024d921f869d5a478d27921f869d5a478d226c85800000921f869d5a4789b6002487e1f069d5a3486c7002487e1a75291e348567002487e1a75691e348597002487e1c869d5a3486c7000007e15a478d20fc0b6002487e1a756947478d27001f869d5a479053480b7002487e1e969d1e348a87002659221d7e1a75691e7921f869d5a478d221422800254921f869d5a478857
  | 7, 0, 1 => 0x248875f869d5a5291e7002487e15a478d20fc0b7002487e1a75691e348547002487e1a764d5a478b17002487e1a76795a47885700000995f86795a478d26002487e1a75692c47885700261921f869d4f478d27002487e1a75691e34863700248875f869d5a478ed7002487e1a7478d2214567972487e1a75691e3486c8002487e1a764d5a3486c7002487e1a75691e214827002487e1e569d5a478d27002488c5a75691e348227
  | 7, 0, 2 => 0x265921f86795a478d270024869d5a478fc348227002487e1a75694d478d2700000921a75691e348226002697e1f069d5a478d2700248801f869d5a3486c7002487e1a75691e34852700259921f869d5a478d2700248875f869d5a478857002487e1a7478df348567002487e1a756940478d27002487e1a75691e450857002487e15a478d20fc327002487e1e969d1e348567002487e1a765d5a478d27002488c5f85691e3483f7
  | 7, 0, 3 => 0x24882df869d5a478d27002487e1c169d5a478d27001f869d5a478d23140b70024869d5a478d20881b7001f86a5a75691e3480b700000921f85691e3483f6002487e1a76715a478d27002487e1a756951478d27002487e1a75691e414d2700000921f869d5a2146c600248875f87a5a75691e7002487e1a7569423489b7002487e1a7478d22a0567002487e1a75694f4789b7986487e1a76795a478d28001f869d5a478d202c087
  | 7, 0, 4 => 0x921f869d5a478e86002487e1f269d5a478d2700248875f869d5a478a87002488f1f869d5a3486c7921f869d5a478ed3486c8002487e1a7478d21584e70025c921f869d93568d27002487e1a756936478d27002487e1a75691e360d27002487e1a75691e348a57002488a1f869d5a3486c7002487e1a75691e34825700000921f869d5a478c06002487e1a75691e348b17002487e15a478fc3483f700252921f869d5a478d27
  | 7, 0, 5 => 0x2487e15a53d1e3483f7002487e1a75691e348c37001f869d7e5691e3480b7002487e1a75691e2f49b7002487e1a756930478d27002487e1a76595a478d27002488f1a765d5a478d27921f869d5a478d22146c8002487e1a75691e26c227001f869d5a5151e3480b7002487e1a75691e26c3f70024869d5a53d1e34822700000921a75691e088196002487e1a75693c478d27002487e1a75691e410d2700261921f869d5a3486c7
  | 7, 0, 6 => 0x2487e1a75691e348c57002487e1a969d5a478d27002488a1a75691e414d27002487e1a75691e348b37001f8721a75691e3480b700269921f869d5a47885700000921f87215a478b46002488f1f865d5a478d270026a921f869d5a478d27002487e1a75691e3487f700000921f869d5a4149b600000921f869d1e26c566002487e1a75691e348087002487e1a75691e3485d7002487e1a75a55a478d2700248875f869d5a478567
  | 7, 0, 7 => 0x2487e1a765d1e3485670024869d5a478d22f4227002487e1ac69d5a478d27002487e1a756957478d27002487e1a7478d215854700000922037e1a75691e6002487e1e169d5a478d27002487e1c369d5a478d27001f869d935691e3480b7002487e1a764d5a3b4d27002487e1a75692d478d270024869d5a478d20fc227001f87c1a75691e3480b70025c922287e1a7568d2700260921f869d5a478d27002487e1dc69d5a3f0d27
  | 7, 0, 8 => 0x921a7478d2158226002487e1a76195a478d27002487e15a478d22f43f7002487e1a756945478d27002487e1a7478d215852700000002487e1a75690d5002487e1f469d5a478d27002488e1f869d5a478d27002487e15a478d20fc2270024891df869d5a478d279a661921f869d5a478d2800000921f869d7b5691e60024869d5a478d226c22700269921f868d5a478d2700254921f869d5a3486c7002487e1a7569423486c7
  | 7, 0, 9 => 0x921f8478d21583f6002487e1a747905348567002487e1a76555a478d27002487e1a756932478d27002487e1a75691e348987002487e1a75f95a478d2700248875f869d975691e7002487e1dc69d5a478857002487e1a75691e3e0d27002487e15a478d226c3f7002487e1b469d5a478d27002488b5f869d5a478d27002487e1a75955a478d27002647e1a765d5a478d27002487e1be69d5a478d2700249921f869d5a478d27
  | 7, 0, 10 => 0x2287e1a75691e3480b7002487e1f069d5a478d27002487e1a756955478d27002488a1f869d5a3b4d2700000951f869d5a478c56002487e1a7569143486c7000009221d69d5a478bd6002487e1a75691e400d27002487e1c869d5a478d27002487e1a76455a478d27000009221d69d5a478226000009223a7e15a478d26000007e1a75691e2140b600000921f869d5a478c96002487e1a76795a3486c7996487e1a75691e3b4d28
  | 7, 0, 11 => 0x2487e1a75691e2d09b7002488c5f869d5a478857002617e1a75691e3480b7002487e1a75691e2140b7002487e1a756933478d27002487e1a75691e26c6c7002487e1a764d5a478d270023c7e1a75691e3480b7002487e1a75691e434d27002487e1af69d5a478d27000009221d7e15a4783f600248875f869d5a479057002487e1a75ed5a53d1e7002487e1cc69d5a478d27002487e1a75691e3487a700248875f869d5a3486c7
  | 7, 0, 12 => 0x26c921f869d5a478d2700248801f869d5a478d270024869d5a478d208821700000922137e1a75691e6002487e1a75691e3ecd27002487e1dc69d5a3489b7002487e19e65d5a478d27002487e1a764d1e3b4d27921f869d5a478ed34885800000971f869d5a450d26002487e1d869d5a478d2700254921f869d5a478c57002487e1a76495a478d27002487e1e969d45478d27996487e1e969d5a478d280024f921f869d5a4789b7
  | 7, 0, 13 => 0x25c921f869d5a450d27002488c5a75694a478d27002487e1a75691e3f0857002487e1a75f91e348a87002487e1a766d5a478d27002487e1a75691e3485f70024c921f869d5a3486c700000921f869d5a47885600250921f869d5a478d270024869d5a478d21b0227002487e15a478d20fc387002487e1a7478d2314567921f87c1a75694f478d28002487e1a75691e348907996487e1a75691e348a88002487e1a75691e45cd27
  | 7, 0, 14 => 0x2487e15a478d22d03f7002487e1a76755a478d27002487e1a75691e46cd27002488f1f869d5a478d2700248875f869d5a478c570025c921f869d5a4789b7002487e1a756922478d27002487e1a75691e3487b70026a9221d7e1a75691e700254921f869d7e5691e7921f87a5a75691e348858002487e15a478d21b03f7002488a1f869d5a478d2700257921f869d5a478d27002487e1e97715a478d270024869d5a478d22d0227
  | 7, 0, 15 => 0x2487e1a75dd5a478d27002487e1a75691e3483d7002487e1a75691e348247002487e1a75f91e348567921f869d5a478d22a0858002487e1a75691e3a06c700266921f869d5a478d2700254921f8721a75691e700248895f869d5a478d2700269921f869d5a3486c7002487e1a75691e348007002547e1a75691e3480b700261921f869d5a478d27002487e1a75151e348567001f869d5a5091e3480b700000921f868d5a478d26
  | 7, 1, 0 => 0x248875f869d7e5691e700265921f869d5a4789b70025c921a75691e348227001f869d9e5691e3480b7002487e1c869d1e348567002487e1d269d5a478d2700263921f869d5a478d2700248875f869d5a5151e7002487e1a75691e348967002487e1a75691e348197002617e1a75694f478d27002487e1a75694f478857002488c1f869d5a478d27002487e1c469d5a478d27002487e1a75b55a478d27002487e1de69d5a478d27
  | 7, 1, 1 => 0x1f869d5a478d202c07700248869f869d5a478d27002487e1dc69d5a3486c70021d7e1a75691e3480b70025c921f85691e3483f7002487e1c569d5a478d27002487e1a75694c478d27002487e1a75691e348017002487e1a764d1e348567002487e1d969d5a478d27002487e1af69d1e348567001f869d5a479143480b7002487e1a7569143b4d27002487e1e169d97478d27002487e1f069d1e34856700000921f869d5a478ca6
  | 7, 1, 2 => 0x2487e1a75691e2f485700248875f869d935691e700248875f869d5a4790d7002487e15a478d20fc3b700254921f869d5a478d27002487e1a75691e214227002487e1a75694a4789b7002487e1a756942478d27000007e1a7568d21b00b600248875f87c1a75691e7002487e1a75691e348a7700261921f87a5a7478d27002487e1a75691e2143f7002487e1a75691e3b49b700248875f8721a75691e7921f869d5a478d23146c8
  | 7, 1, 3 => 0x24869d5a478ed348227002487e1a75692c478d2700248885f869d5a478d27002487e1a7568d21b00b7002487e1e969d5a4789b7002487e1a76155a478d2700265921f85691e3483f700000921f869d1e214566002487e1a75691e348827002488edf869d5a478d27002487e1a75691e36cd27002487e1a75691e26c857002487e1a7568d21b06a700265921a75691e348227002487e1a75691e444d27002487e1a75691e3481d7
  | 7, 1, 4 => 0x248875f869d5a478d2700248849f869d5a478d270024b921f869d5a478d2700248841f869d5a478d270025c921f8771a7568d27002487e15a478ed3483f7002488f1f869d1e348567002487e1a75691e450d270024869d5a5291e348227002487e1a75691e348357002488a1f869d5a414d27002488a1f869d1e348567002487e1a75691e464d270026d921f869d5a478d27002487e1a76795a478d27002488c5f869d5a3486c7
  | 7, 1, 5 => 0x2487e1a7568d21b067700000921f869d5a3486c6002487e1a756948478d2700000921f869d5a5089b6002488a21d7e1a75691e7002487e1b769d5a478857002487edf85691e3483f7002487e15a5291e3483f7002487e1a75f95a3e0d270024869d5a478d221422700261921f869d1e348567002487e1a75691e34807700248875f869d9b5691e7002487e1a75691e2a09b7002487e1a75d55a478d27002487e1d269d97568d27
  | 7, 1, 6 => 0x2487e1e95691e3483f7002488a5f869d5a478d27002619221d7e1a75691e7002487e1a75691e3484b700000921f869d5a478b16002487e1bc69d5a4789b7000009220b7e1a75691e600248835f869d5a478d2700000921f8705a75691e6002488f21d7e1a75691e7002487e15a478d22143f7002697e1a75691e3480b7002487e1a7568fc3486c7002487a5a75691e34822700248901f869d5a478d27921f869d935691e3486c8
  | 7, 1, 7 => 0x2487e1dc69d5a3b4d27002487e1a75691e2146c7002487e15a478d22a03f7001f869d5a4811e3480b7002487e1c569d9e5691e7000009a5f069d5a478d260025c921f869d5a478c979223c7e1a75691e3480c80024c921f869d5a478d2700000921f869d5a4f11e6002487e1a75691e348747002487e1605691e3483f70024869d5a478d22a0227002487e1a75691e3487970024869d5e5691e348227002487e1a75691e26c567
  | 7, 1, 8 => 0x921f869d5a478d231485800269921f869d5a478d2700269921f069d5a478d27002487e1a75691e2147d70024869d5a478d215822700248875f869d5a5311e7002487e15a48d1e3483f7921f869d695691e34885800254921f869d1e3485670025a921f869d5a478d270024a921f869d5a478d27002487e1a75691e2d0857002487e1a75091e348567002487e1a75691e348997001f8771a75691e3480b7002487e1a75694f3486c7
  | 7, 1, 9 => 0x2487e1e669d5a478d27002487e1a7568d21b03f7002487e1a76095a478d270024880df869d5a47885700253921f869d5a478d27002487e1a76791e348567002487e1a75691e3484870025d921f869d5a478d27002549221d7e1a75691e7002487e1a765d5a4789b7002487e1a75691e3e4d27002487e15a478d21583f700248875f869d5a5091e7002487e1a756939478d27002487e1a75691e3a4d27986487e1a75691e3486c8
  | 7, 1, 10 => 0x2488b5f87c1a7478d2700248875f869d1e348567921f8721a75691e3482f8002487e1a75691e3481f70024b921f869d1e348567002487e1a7568d22f46c7002487e1a75f15a478d27002487e1a75691e348977002487e1a747914348567002487e1a75691e348bc700000921a75691e26c226002487e1a7568d21b0227002317e1a75691e3480b7996487e1a756955478d28002487e1a75691e3486f7002487e1a75691e348b97
  | 7, 1, 11 => 0x2487e1a75693e478d2700248875f869d5a479147000009223c65d5a478d260024869d975691e348227921f87c1a75691e3b4d2800000921f869cd21b05660024882df869d5a4789b7921f869d7e5691e348858002487e1dc69d5a478d27002487e1a75691e348a6700000921f85691e26c3f6002487e1a75691e4149b700248875f869d9e5691e7002487e1a756920478d27002487e1a7568d226c6c70025c921f869d5a478857
  | 7, 1, 12 => 0x2487e1a75691e3486a7002487e1a75691e348957002487e1975691e3483f7001f97e1a75691e3480b7921f8721a75691e348858002488ddf869d5a478d27002487e1a75691e3485b7001f869d5a478fc3480b7002487f5f869d5a478d27002487e1e469d5a478d2700248895f87c1a7568d27002488eda76795a478d27000007e1a75691e3480b6002487e1a7478d21584b7002487e1e569d9e478d2700248876127e1a75691e7
  | 7, 1, 13 => 0x2488a61d7e1a75691e7002488c5f869d5a478d27002487e1a75691e348427002487e1a75691e3480b7000009215a478d20fc226002487e1a75691e3480570024869d5a47905348227002487e1d469d5a478d2700000921f869d5a4790d600000921f87715a3f0d2600265921f869d5a478857002489021d7e1a75691e7002699223c69d5a478d2700000921f869d5a4787a6001f869d5a478d202c067000009221d7e1a75686c6
  | 7, 1, 14 => 0x921f869d5a479143486c8002488c5f869d1e3b4d27002487e1a75694a478857002487e1a75691e3149b7002487e1a756949478d2799661921f869d5a478d28001f869d5a53d1e3480b700000921f8771a75689b6002487e1a75691e3b48570025c921f869d5a3489b7002487e15a479053483f700261921f869d5a45cd279a6487e1a75691e3482280024869d5a478d8348227002487e1a756944478d27002487e1a75691e348327
  | 7, 1, 15 => 0x2487e1e969d5a478857002487e1a75691e348067002487e1ef69d5a478d27002487e1f569d5a478d27002487e5f869d5a478d27002487e1a75691e348cf7002487e1a75691e3484570024888df869d5a478d27002487e1a75691e3f0d2700000921f869d7e478a86002487e1a75691e34867700000921f869d5a478d269223c7e1a75691e3b4d28002488c5f869d4a478d2700269921f869d1e348567002487e1a7568e83486c7
  | 7, 2, 0 => 0x996487e1a75691e348018002487e1a75f95a4789b7922318b1f869d5a478d280024869d5a478d231422700000921f87315a478d26002488c5f87a5a7478d27002487e1a76855a478d27001f869d5a478d20fc0b7002487e1e369d5a478d27002487e1a75691e3b0d270025c7e1a75691e450d27921f869d5a478d22147b8002487e1a7568d22d06c7002699221d7e1a75691e7002487e1a7569454789b7002487e1a75691e3481b7
  | 7, 2, 1 => 0x932487e1a75691e3486c800265921f87a55a478d27002486b1a75691e348227001f869d5a478d226c0b700248909f869d5a478d27002487e15a478d23143f700000921f869d775691e6002487e1a7568ed3489b7002487e1dc69d1e348567002488d5f869d5a478d27002487e1a75691e2a0857001f869d5a478d22f40b7001f869d5a478d20880b7986487e1a75691e348858002487e1a76895a478d27002487e1a75691e26c987
  | 7, 2, 2 => 0x2487e1a75691e3482b7002488b1f869d5a478d27002487e1cd69d5a478d270024869d5a5151e348227002487e1a75691e404d27002487f5f869d1e34856700248875f869d5a434d27002487e1f069d5a4789b7000007e1a7478d21580b600000921f869d53478d26002657e1a76795a478d27002487e1da69d5a478d27002487e1c869d5a4789b7002487e1a75694f478d2700000921f869d5a47819600000921f87a545478d26
  | 7, 2, 3 => 0x2487e17e5691e3483f7002488c5f869d1e348567002487e1a7478d21580b700000875f869d5a4780b600000921f8715a75691e6002487e15a5151e3483f7002487e1a75691e458d27002487e1a75691e2145670025c921f869d5a3486c7002487e1a75c55a478d27002487e1a753d1e3b4d270024869d7e5691e348227002487e1a75fd5a478d27002487e1a764d5a4789b700248875f8771a75691e700249921a75691e348227
  | 7, 2, 4 => 0x2487e1f05691e3483f7002488c61d7e1a75691e7002487e1a75691e3489b700248875f869d5a4780b7002487e1c85691e3483f70024869d935691e348227002487e1a75691e348bd7002487e1ed69d5a478d27000009223069d5a478d26952487e1a75691e348858002487e1a75691e348157002487e1a75691e348227002487c1a75691e348227002487e1a756927478d27002487e1a75691e3483f700248721a75691e348227
  | 7, 2, 5 => 0x9221d7e1a75691e6001f869d5a478d21b00b700000991f869d5a478d2600261921f869d5a4789b7002487e1a7568ed3486c70025f921f869d5a478d27002487e1a765d5a478857002488f1f869d5a4789b7002487e1a7478fc348567002487e1935691e3483f7002488a1f869d5a4789b7002487e1a75691e348ba700000921f869d1e348566002487e1bf69d5a478d2700265921f869d5a3486c70024d921f869d5a478857
  | 7, 2, 6 => 0x2487e1a75691e26c967002487e1b769d5a478d27002487e1d969d9e568d27002487e1c869d5a478b4700269995f869d5a478d27002487e1a75b55a4789b7002487e1a756943478d27921f869d5a478d21b06a8001f869d5a478d22d00b7002488c1a75694f478d2700248875f869d5a478fc7002487e1a75e55a478d2700000921a75691e214226002487e1a75694a3486c79221d7e1a75691e348858002487e1a75691e088197
  | 7, 2, 7 => 0x2487e1a75691e348037002487e1a75691e348c07002487e1dc69d5a478b97002488f1a75691e3482270024869d5a4891e348227002487e1a75691e348b2700264921f869d5a478d27002487e1a753d1e348567002487e1a76295a478d2700000921f85691e2143f6002487e1a75691e414857000009223b69d5a478d26002488a1a75691e34822700000921f8795a7478d26002487e1a7568d22146c7002487e1a756941478d27
  | 7, 2, 8 => 0x261921f85691e3483f70024889df869d5a478d27002487e1a75691e34821700248875f869d5a53d1e7001f869d5a478d202c097002487e1a75691e3a0d27002487e1a75691e348387002488f1f85691e3483f7002488a1f869d5a478c07000009222869d5a414d26002488d61d7e1a75691e700261921a75691e348227002488a1f85691e3483f700248891f869d5a478d27002487e1a75691e3480c7002487e1e969d5a3486c7
  | 7, 2, 9 => 0x2487e1a75691e348b47002488e9f869d5a478d27002487e1a749d1e348567002487e1a7478d21583f79a6487e1a75691e3b4d28002487e15a478d20fc3d7001f869d5a478d63480b700267921f869d5a478d2700254921f869d5a4789b7002487e1a75691e3486c7002487e1a7569424789b70025c7e1a75691e3480b7002487e1a7568d21b0657002487e1a7568d21b0687002487e1a7568d22a06c70024869d5a478d2088197
  | 7, 2, 10 => 0x2487e1a7568d21b0567002487e1a75691e314857001f869d5a478d202c0a7002487e1c85691e348b47002487e1a75691e3487d700000921f869d5a3e0d26002487e1a7569053489b7002487e1a7478d226c567002487e1a75691e2147f7002487e1a75b95a478d27002487e1a76815a478d27002487e1e965d5a478d27002487e1a7478d22f4567002487e1a75a55a4788570024f921f869d5a478d27002487e1a7478d2158227
  | 7, 2, 11 => 0x2487e1a75693f478d27002699223169d5a478d2700000921f869d91568d260024880df869d5a478d27002487e1a75691e4509b700254921a75691e34822700248875f869d5a478bd70024869d5a5091e348227002657e1a75691e3480b7002488a1f8771a7568d27002487e1a75691e34872700248875f869d5a47815700248875f869d5a478227002488e9f87c15a478d27002487e1a76795a4789b700248875f869d5a4783f7
  | 7, 2, 12 => 0x2487e1a75691e358d2700262921f869d5a478d27002487e1a75691e314a8700000921f869d5a26c6c60025c921f869d5a478d27001f869d5a478ed3480b700000921f869d5a434d26002487e1a75694547885700254921f85691e3483f7000009221d7e1a7478566002487e1a75ed5a478d27002487e15a5091e3483f7002487e1a75691e34809700000921f869d5a478b9600248875f869d5a4789b70024869d5a478d20881d7
  | 7, 2, 13 => 0x2487e19e5691e3483f700000921f8785a7478d26001f869d5a478d22140b7002487e1a75691e3483b70024884df87c1a75691e70024869d5a47914348227002487e1a75691e348c9700000921f869d933b4d26002487e1a7568d21b0637002487e1a75691e348507001f869d5a5291e3480b7002487e15a478db3483f70024869d9e5691e348227002487e1a75f95a478857996488c5f869d5a478d28002487e1a75691e348127
  | 7, 2, 14 => 0x2487e15a479143483f7002487e1a75691e3488d7002487e1a75691e348047002487e1f369d5a478d27002487e1f069d5a478857002547e1a75691e348c57002487e15a478d20fc35700000921f869d5a45cd2600000921f869d5a478956002487e1c169d975691e700248875a75691e348bd7002487e1a76455a53cd27002487e1a75691e3480a7002487e1c869d5a47885700248875a75691e348227002487e1a765d5a3486c7
  | 7, 2, 15 => 0x1f869d5c5691e3480b7002487e1a75691e3482f7922317e1a75691e348858002487e1a75691e26c9970025c921f869d53478d27000009222d7e1a7478d26002487e1a75f95a478a87002487e1a764d5a478857002487e1a75691e34889700248875f85691e3483f7002487e1a75693a478d2700265921f869d5a478d2700000921a7568d21b0226002487e1a768d5a478d27001f87a5a75691e3480b7002487e1a75691e2147a7
  | 7, 3, 0 => 0x24884df869d5a478d27002487e1a75694a478d2700269921f869d5a4789b7002487e1a75694e478d27002487e1a76315a478d27002487e1a7478d22d0567002487e1c869d5a478a87986487e1f069d5a478d28002487e1a75691e3b4d2700000972487e1a75689b6002487e1a75691e348467001f869d5a478d22a00b700000921f87995a478d2600000921f8568d21b03f6002487e1a7569053486c7002487e1a7478d21b0567
  | 7, 3, 1 => 0x2487e1a75691e26c977001f869d5a478d21580b7002487e1a756953478d2700248875f869d5a478b47002487e1cc5691e3b4d27996487e1a75694f478d28002487e1e956945478d27002487e1a75691e348857002487e1dc5691e3f0d27002487e1a75693c479057002487e1a75691e3a8d2700248875f869d5a4786c700000921f869d5a3a06c600000922257e1a7568d26002487e1a76415a478d27002487edf869d5a478d27
  | 7, 3, 2 => 0x921f8765a7568d2600261921f869d5a478857002487e1a75dd5a5291e7002487e1dc69d5a4789b7002487e1a75691e438d270024a921f85691e3483f700269921a75691e348227002487e1a75815a478d27002487e1a75691e37cd27002488f1f869d5a478857002487e1e65694f478d27002488adf869d5a478d27002487e1a75691e2147b7002487e1e969d5a478d27002488a1f869d5a47885700000921f8749a7568d26
  | 7, 3, 3 => 0x7e1a75691e26c0b6002487e1a75691e348657002487e1a75691e348687002487e1a7478d215850700269921f85691e3483f700261922317e1a7478d2700000921f869d5a3b49b6002487e1a75691e348a8700268921f869d5a478d27002487e1a7568d23146c7002487e1e969d1e3b4d27002487e1a75715a478d27002487e1a75795a478d27002487e1a75691e348c170025c921f869d1e348567002487e1a75691e348937
  | 7, 3, 4 => 0x2487e1a75691e348ca7002487e1a75691e3484e70026b921f869d5a478d27002487e1bc69d5a478d27002487e1a75e95a478d270024869d5a478d20881f70025c9221d7e1a75691e7002487e1a756923478d27000009221d7e1a75690d6002487e1a75691e26c957986488f1f869d5a478d28002659223c7e15a478d27000009223169d4a478d26921f869d5a53d1e348858002487e1a75691e348cc7996487e1a75691e3483f8
  | 7, 3, 5 => 0x2487e1dc5691e3483f70000069d5a478d20880b6002487e1a75f95a3486c7002487e1a75691e3480f7002487e1b469d5a3486c7002487e1a75955a3486c7002487e1c669d5a478d27002488c5f869d5a4789b7002487e1a75691e348567002487e1a75691e26c0b700265921f869d1e348567002487e1df69d5a478d27002487e1a7569453486c700248771a75691e348227002487e1a75d15a478d27001f869d975691e3480b7
  | 7, 3, 6 => 0x921f869d5a47815600261921f869d5a478ca7002487e1a7478ed348567921f869d5a5091e3485f8002487e1a75694247885700000985f869d4f478d26921f869d5a478d22143f8
  | 8, 0, 0 => 0x921f869d5a5091e349e61921f869d5a478d279223c7e1a75691e349e488a1f869d5a478d27002487e1a75691e215a487e1a764d5a478d27921f87c1a75691e349e487e1c869d5a478d27921f869d7e5691e349e487e1a756945478d27921f869d5a478d2315c00921f85691e3483f6921f869d5a47905349c00921a75691e348226921f869d975691e349c00921f869d5a4789b6
  | 8, 0, 1 => 0x921f869d5a478d22f5e487e1a75691e348227921f869d5a478d20fde487e1a75694f478d27921f869d5a478fc349c00921f869d5a478d26922317e1a75691e349e487e1a75691e3480b7001f869d5a478d202da487e1dc69d5a478d279a6487e1a75691e349c00921f869d5a3486c69221d7e1a75691e349e487e1a75691e450d27921f869d9e5691e349e54921f869d5a478d27
  | 8, 0, 2 => 0x2487e1a75691e348567921f869d5a478d22a1e487e1e969d5a478d27921f869d5a478d2215e487e1a75694a478d27921f869d5a478ed349e65921f869d5a478d27972487e1a75691e349e487e1a75691e348b47921f869d5a478d21b1c009221d7e1a75691e6002487e1a7478d2159a487e1a75691e3489b7
  | 9, 0, 0 => 0x921f869d5a478d26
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
  | 0, 0 => 0x7e1c1f0e3001c71839cc1b00038e7c633e4001f81e3e0f1c00007fe01ff03001ffffffffff001fffe0000ff0000001ffffff
  | 0, 1 => 0xffe000001ff03ffffffe0000ffffe0001ffffffffe00000000ff001ffffffffff001fffe0000000000001ffff00001f801fe00fc
  | 0, 2 => 0xffe0001fe3ffcf0e38e7c633e4f0e0001c633e4f000001c030e00fff81e3e0f1c0fe00003e0f1cffe07fe01ff03ffe0001ffffff
  | 0, 3 => 0x1ffff00001f801fe00fc0000001fe00fcf0007e1c1f0e3f000001c1f0e30f1c71839cc1b0f0000039cc1b000000001c003
  | 0, 4 => 0xffe07fe01ff03ffffffe0000ffffe07fe000003fffffffffffffffffffe000000ffe0001ffffffffe00000000000000001ffff00
  | 0, 5 => 0xf0e38e60000e4ffffffe00001f0fff81e3e0f1c0fff81e3e0f1c0fff81e00001c0fe000000000000e3806000004ffe07fe01ff03
  | 0, 6 => 0xf0007e1c1f0e3f0007e1c1f0e3f0007e00000e30f1c71839cc1b0f1c71839cc1b0f1c71800001bf0e38e7c633e4f0e38e7c633e4
  | 0, 7 => 0xffffffe0000ffffffffe000000ffe0000000000001fffe000000001fffe000000001f801fe00fc001f801fe00fc001f8000000fc
  | 0, 8 => 0xfff81e3e0f1c0fe001e000f00fffffffffffffffe0000000000001ffffffff00fffffffffffffffe0001ffff00fffffffffffff
  | 0, 9 => 0xf0007e1c1f0e3f0007e001f0030f0071839cc1b0f1c71839cc1b0f0071801cc03f0e00e7c633e4f0e38e7c633e4f0e00e6003300
  | 0, 10 => 0xffffffe3fff1fffe07fe01ff03ffe07e001f003ffe0000000000001fffe00000000007fe0000000000001ffff00000000001ff00
  | 0, 11 => 0xe380606030400e0000000000ffffffe01ffff001f80001fffcffe07ffffffff00007fffe00fcfffffffffffffffff801fe00fc
  | 0, 12 => 0x3e0f000f1f8183e0c1c001f8003e001c0f1c01839cc1b0f1c018380c180fe381e060f04f0e3807c633e400e38e7c633e4
  | 0, 13 => 0xffffffffffff0fe07e1c1f0e30fffffe3fff1f0fff81e3e0f1c0fff8003e001c0fe00000000000f1f81e380c18001f81e000000
  | 0, 14 => 0xf01ffe03ff01fffff8fffe3ffcffff8fe3e3f1cffffffe3e0ffff0007e03e0fe3ffff81ffffffff01f81fc1f0e3ffff81ffe3ffc
  | 0, 15 => 0x38e6000000f0000e1c633e00000001c63300f0038e1c630e40003801c600e4f0000e1c030e0ffffffe3fff1f00000003fff00
  | 1, 0 => 0xf0ff8fffe3ffcf0e3fffc7ffe7f0e38e7c633e4f0e3801c600e4f0e00e1c030e0f0e000000000000038e7c600e4f0038e7c030e0
  | 1, 1 => 0xf1c719c6331bffff8ffc633fcffe38e7ffffff0f038e639cc1bffe38e7fe3ffcffe38e7c633fff0ffffffffffff0fc71839cc1b
  | 1, 2 => 0x1c0000000000000000ffff8fffe3ffcff1c0f9f83cf8ffe3fffc7ffe70f03f19c7cce7ffe38ffc63fe4fffffffc633ff
  | 1, 3 => 0xf0070039cc1b00007e1c1f0e300007e001c003001c71839cc1b000070001c003000000000000000000000000000000700000000
  | 1, 4 => 0x1c000000000000000038000000e3f0607c3070f0071801cc03f0007e001c0e300007e001c0030f1c71801c01b
  | 1, 5 => 0x70001c003001c70001c003000070039c003f0fc0e6383318001f8003800fc0f1c71838001b0f1c00039cc1b001c000380018
  | 1, 6 => 0x70001c003f0e38e639cce40f0000039cc1b000000039cc0000000000000000000000000000001c70039c01b001c000380018
  | 1, 7 => 0x70001c003f0fc719c633e4001c7180000000000000000000001c70039cc1b001c00039cc18000070039cc03000070001c003
  | 1, 8 => 0xf038e7c633e40f0000039cc1b0f00000000000001c71839cc03001c71839cc00001c71839c01b001c718380018001c71801c003
  | 1, 9 => 0xf1c7180000000f1c00039cc180f0070039cc030f0000039cc000f1c70039c01b0f1c0003800180f0070001c0030f00000000000
  | 1, 10 => 0xffc7183fcf1f0f1ffffffffff0f1fffe39cc1b0f1ff1e3fcf1f0f1c7fe39ff1b0f1c71839cc1b0f1c7183800180f1c71801c003
  | 1, 11 => 0xfffc7fe39ff1b0f1c7fe39cc1b0f1c71839ff1b0ffc71e39cf1bffffffe39ccff0f1fffe39cc1b0ffff1e39cc1ffffc719ffffff
  | 1, 12 => 0xfff81e3e0f1c0fff8003e001c0ffc71839cc1b0fff81e3e0f1c0fe00000000000f1ff1e39cc1b0f1c7183fcf1b0f1ff183fcc1f
  | 1, 13 => 0x1fe00fcf000001c1f0e30000001c000e00000000000000000000000000000000000000000000001c000000ffff1e3fcf1f
  | 1, 14 => 0x70001c0030000001c000e0000070001c003000070001c0030fe001fc00fe0fffffffc000ff001f801c000fcf0007e1c000e3
  | 1, 15 => 0x70001c003000070001c0030fff81fc1f01c0000001c1f0000000000000000000000001c00000000000000000000701c1c0e3
  | 2, 0 => 0xf0007e1c030e00fe07e03e0f1c00007e000000000000000000000000701c1f0e3000070001c0030000001c1f0e00000701c1f003
  | 2, 1 => 0x7e001c00300007e1c000e000007e001c00300007e0000000000070001c0030000000000000000070001c0030000000000000
  | 2, 2 => 0xf000001c000e0f00070001c003f01f81e3e0f1cf00000000000000007e1c1f00300007e001c00300007e1c1f00000007e1c1c0e3
  | 2, 3 => 0xf0007ffc1ffe3f0007e1c1f0e3f0007e1c000e0f0007e001c003f0007e0000000f000001c1f0e0f000001c1f000f000701c1c0e3
  | 2, 4 => 0xffe07ffc1ffe3f0007ffc1f0e3f0007e1c1ffe3f0e07e7c1f3e3fffffffc1f0ffffe07e1fffffff0e07e1c7f3e7f01ffffffffff
  | 2, 5 => 0xf1c71839cc1b0f1c71839cc1b001c001f800f8f0e3fe7c7f3e7f0e07e1c1f0e3f0e3fe7c633e4f0007e1c7f3e3f0e38e7c633e4
  | 2, 6 => 0xf0007e1c1f0e30f1c719f9fc1b0f1c71839cc1b0f1c71839cc1b0000001f9fc00f01c7e1f9f0fbf0007e1c1f0e30f1c719f9ccfb
  | 2, 7 => 0xff00000000000f01c7f9c1f0e3f0007e1c1f0e30f1c7f839cc1b0f1c71839cc1b001c7f8000000f0007e1f9fce3f0007e1c1f0e3
  | 2, 8 => 0x1c001fe0018ffe07fffe00030000001fe000000000000000000000000000000ff1c7f9f9fcfbff007e1c1f0e3ff1c71839cc1b
  | 2, 9 => 0x1f801fe0000001f801c000e0001f800380018ffff80001ff03001f80000000000000000000000000001fe00e0
  | 2, 10 => 0x1f8000000000000001fe00e00000001fe0000001c001f800f80000001c000e00000000000000001c00038001800007fe01ff03
  | 2, 11 => 0xffffffe0000ffffff801ffffffffe0001ffffff001ffffffffff001f81ffe0ffc001f801fe00fc001f801c000e0001f800380018
  | 2, 12 => 0xf0ff8e7c633e4001f801fe33fc0fff81ffe0ffc0fff81e3e0f1c0fe0000000000001f81ffe00fc001f801fe0ffcffffffffe00ff
  | 2, 13 => 0xf1c71839cc1b0000001ffcc00001ff01ffc0ff001f801fe00fc000070001c003001ff0001c003f0ff8e7fe33fcf0e38e7c633e4
  | 2, 14 => 0xf1ff1839cc1b0f1c71839cc1b001ff18000000001f801ffccfc001f801fe00fc001f801fe00fc0f1c719ffcc1b0f1c71839cc1b
  | 2, 15 => 0x1fff0000f1ff19ffccff0f1ff1839cc1b0f1f801fe00fc0f1c71839cc1b0f00000000000001ff19fe00fc001f801fe00fc
  | 3, 0 => 0x7e001c003001ffe0000000001f801fff0fc001f801fe00fc001f801fe00fcf0007e1fff0e3f0007e1c1f0e3f0007e1c1f0e3
  | 3, 1 => 0x1ffe1ffc0ff001f801fe00fc00007e001c003001ffe1fe00fc001f801fe00fcf01ffe1c1f0e3f0007e1c1f0e3001ffe039c01b
  | 3, 2 => 0xff1fff9fffcff0f1fff839cc1bf01ffe1fff0fff01f801fe00fcf0007e1c1f0e3f000000000000
  | 3, 3 => 0x1fffe0000ff00000000000000000001fe00000000001c1f000000000039cc00000000001ff00ffe00000000ff001ffffffffff
  | 3, 4 => 0x1ffff000000001fe00000000001c1f000000000039cc0000000000000000000001fe00000000001c1f000000000039cc00
  | 3, 5 => 0xffe07ffffff03ffe07fe01ff03ffe07fe01ff03ffe0001ffffffffe0001ffffff0000001fffffc001ffffffffff0000001ffffff
  | 3, 6 => 0xf0e38e7ffffe4f0e38e7c633e4f0e38e7c633e40fff81fffff1c0fff81e3e0f1c0fe00000000000fff81e3e0f1c00e3807ffff04
  | 3, 7 => 0x1c718000000001c001ffff180000001ffff000000701ffff030000001ffff00000070001c003000070001c0030000001ffff00
  | 3, 8 => 0xf1c71839cc1b0f00001ffff000f1c71839cc1b0f00000000000001c719ffff000000001ffff000f1c71839cc1b0f1c71839cc1b
  | 3, 9 => 0x7e001c00300007e001c00300007e00000000000001ffffe00000001ffff000000001ffff000000001ffff000f1c719ffff1b
  | 3, 10 => 0x7e1ffff030000001ffff0000007e001c00300007e1ffff000000001ffff00f0007e1c1f0e3f0007e1c1f0e300007e039cc03
  | 3, 11 => 0x1f800000000ff1c7f9fffffb0f1c7f839cc1bf0007e1ffffe3f0007e1c1f0e3f000001ffff00f0007e1c1f0e3f000000000000
  | 3, 12 => 0x1ffffe00000001ffff00001f801fe00fc0000000000000001f801ffff000000001ffff00001f801fe00fc001f801fe00fc
  | 3, 13 => 0xf01ffe1fffffff0007e1c1f0e30f1ff19ffffff0f1c71839cc1b0f000000000000f1ff1839cc1b001f801fffffc001f801fe00fc
  | 3, 14 => 0x1f80000000000007e00000000000000000000001f80000000000007e0000000001c7180000000000001ffffff0000000000000
  | 3, 15 => 0xfff81e3e0f1c0fe0000000000ffffffe01ff03ffe07fe01ff03ffffffe0000ffffffffe0000ff001ffffffffff001fffe000000
  | 4, 0 => 0x70001c003001fffe000000ffffffffe3ffcf0fffffc633e4f0e38e7c633e4f01ffffc030e00fffffe3e0f1c
  | 4, 1 => 0x1fffe000000001fffe39c01b001fffe380018001fffe000000001fffe01c003001fffe000000001fffe00000000007e001c003
  | 4, 2 => 0xf1f8003800180f1c7f839cc1b0f007e001c0030f000000000000f1c71839cc1b0f00000000000001fffe39cc03001fffe39cc00
  | 4, 3 => 0x1c000e00fffffe3fcf1f0f1fffe39cc1b0f1fffe3800180f1fffe01c0030f1fffe0000000f1c71839cc1b0f1ff1839cc1b
  | 4, 4 => 0xf01fffe000000f0007e1c1f0e3f0007e1c1f0e3f000000000000001ffffc1f000001fffe000000001ffffc000e0001fffe000000
  | 4, 5 => 0x1f801fe00fc0000001fe0000001f801fe00fc0000000000000001fffffe0000001fffe000000ff1fffff9fcfbf01ffffc1f0e3
  | 4, 6 => 0xf01fffffff0fff0007e1c1f0e30f1ffffffccff0f1fffe39cc1b0f1c71839cc1b0f00000000000001fffffe00fc001fffe000000
  | 4, 7 => 0xf1fffe39cc1b0f1c71839cc1b0f00000000000001ffffffff00001fffe0000000000001ffff0000000000000000000000000000
  | 4, 8 => 0x1fffffffffc001fffe0000000000001ffff00001f801fe00fc0000000000000f01ffffffffe3f0007e1c1f0e30f1ffffffff1b
  | 4, 9 => 0xffe070001c003ffe0000000000ffe38e7c633e4ffff81e3e0f1cffe07fe01ff03ffffffe0000ffffe0001ffffffffe0000000000
  | 4, 10 => 0xffe0001c000e0ffe0000000000ffe0000000000fffc71839cc1bfffc718000000ffe000039cc00ffe0000000000fffc000380018
  | 4, 11 => 0xffe0001fe0000ffe0000000000fffc7f9f9fcfbffe07e1c1f0e3ffe07e001c003ffe07e0000000ffe0001c1f000ffe0000000000
  | 4, 12 => 0xffe07e1ffffe3fffc719ffff1bffe0001ffff00ffe0000000000fffffe1fff0fffffff19ffccffffff801fe00fcffff800000000
  | 4, 13 => 0xfffffffffff00ffffffffe00fcfffffffc1f0e3ffffffe39cc1bffffffe000000ffff801fffffc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4b60c8d069000c30858c4290001862821140000900a120500000024a009500000492048406900049200000690000000484029
  | 0, 1 => 0x5540000012a0233249200000ff33200004840bf33200000000bf000db6adad569000db6a929540000924adad500000d920da4069
  | 0, 2 => 0x6660001242a9460618638633c460600010422846000001002080066900a360f140660000240a14554024a01bf025540000496a2b
  | 0, 3 => 0x44400016d6a00222d921fe40fd22200016c40bd7104b61c9f0eb71000014960ab170c30879cc3b170000069483b110000049402b
  | 0, 4 => 0x99806de0095029984db400006b9980494000002776db6bffffff776db6bb7bfd677600016d6abf7760001252a96444924bffff00
  | 0, 5 => 0xa0a28a40000c49bb24940000160ef2014240a140abb01e1205140ab20140000140ab201400001400a2004000004ddc0494012a02
  | 0, 6 => 0xf104da14960ebb104fe0c8d0ebb104da00000eb1f1451069483b1b1c71858c43b1b1451000003be0e28a50422c4a0a38e68211c4
  | 0, 7 => 0xbbb6db40000ffbbb6db40000d6bbb2494000096889fffe9295408896db400004022369216c40fd223f920da40fd22369200000fd
  | 0, 8 => 0xcc901e120f000cc001e000f00fff6db56d6afffff2495252a96ccd6db56d6a40bbbfffedad5ffbbbb6dedad596bbb6db44840ff
  | 0, 9 => 0xd104fe0c9f06bd1006c001b0021f0061869cc3b1d0c71859cc2b1d00618018c02e0e00c7043384c0c18e6823340c0c00c6003300
  | 0, 10 => 0xddc96de13bf02ddc06de01bf02ddc06d401ba02ddc0494012a02888dffe92954088806de009500444924adbff00444024a01bf00
  | 0, 11 => 0xe300606030400e2004040204fff6ffe01bfff6676b6a01bffdffe06df6dffbfaaa06df6cd5bdddcdffedbff6bddcddb4db6a6b
  | 0, 12 => 0x44900a360f000e3b018360c14023b0003600141f18018794c3b0e18018300c100ce301e060f0460e300706238400e3866861344
  | 0, 13 => 0xeffb7efedf7d0ef6b74ecda7d0efb25e369f140efb01e360f140efb014360a140ef2014240a140e9b01e320d10089b01e120500
  | 0, 14 => 0xd33b6c037b016eefb0df363f94cefb0de363f14bfffdbe360fffb54ddaa360feb7ffb01f7f6fbf799b01f5b65ab6efb01f362f94
  | 0, 15 => 0x80838e6821140e0418e38633c04041043863300e0238e18630c420238218600c4e0008e18030c0dffb6de37bf16444924a37bf00
  | 1, 0 => 0xe0eb8ef9637c4e0e3aef86b7c4e0e38e78633c4e0e38a58622c4e0e28e58432c4e0e2085042284a0a38e78611c4e0838e78231c0
  | 1, 1 => 0x5b5555386333beaf38f78633d4f7e38e7ef7bff97838e6eb597be6e38e7a63bd4f3e38e78633ffe0efbefdef7ede0ee38d5ce6ad
  | 1, 2 => 0x20049c0000004100484029eefb8ffb63fd4ee188f9b03cd0fde3eff87bfc63d23e39878cc6ece38ff863fc4fbf7df78633ff
  | 1, 3 => 0x170470069c83b1104f60c9d06b1104f60c9d06b110c70859c42b110470049c02b110450049402b11004000100020004700008000
  | 1, 4 => 0x210000200010001c100100000000800078400011e77064fc32f1d0471849cc2bb104fa049c0eb9104fa049c06b1b1471049c03b
  | 1, 5 => 0x131470069c03b111c70059c02b110c70079c02bc2dc1c6787339223e9207840fd1b1c51078403b171c10079483b021c100784039
  | 1, 6 => 0x110c70859c42ba4aaaac79ccc4170820879cc3b040820879cc0004000002108000008208108400131c70079c03b131c50079403b
  | 1, 7 => 0x191471049c02b687c71914a684081c7181084000810410000000171c70879cc3b061c30879cc39150c70879cc2b150470069c82b
  | 1, 8 => 0x1f11c72a319521f1041069483b1f104102108121d1c71879cc2b0c1c71879cc001b1c71879c43b0a1c71878c439191c71859c42b
  | 1, 9 => 0x1f1c718318c121f1c71879cc3b1f1c71879cc3b1f1861879cc121f1c71079c83b1f1c51079483b1f1471069c83b1f1451069483b
  | 1, 10 => 0x1f7c7187dce3f1f1df7afbdd7b1f1df7afbdd7b1f1d71a7bcd3b1f1c75a79dd3b1f1c71879cc3b1f1c71879cc3b1f1c71879cc3b
  | 1, 11 => 0xdfdc7de79ff3b9f9c7de79dd3b5f5c75a79ff3b1fdc71e79cf3bbfbefbc79ccff9f9efbc79cc7b1fbe71c79cc3f7f7c7197deebf
  | 1, 12 => 0x1fff51e7f4f3f1fff5147f4a3f1ffe71c7dce3f1ffb41e370f161ff2414250a161f9f71e7bcd3b1f5d71a7fcf3b1f3f7187fcc3f
  | 1, 13 => 0x2224921ec40fd7104921c960eb2004921c840e920000010000800004920c8406900049208000400000001c840001fff71e7fcf3f
  | 1, 14 => 0x3104f21c9c0eb3104d21c940eb310470149c0ab1104f20c9c06b2cc493fc84fe9bbb6db5c840ff2236921c840fdb104da1c840eb
  | 1, 15 => 0x510470149e02b1104740c9d02b4ab2255c9f0144000241c9f00040000010120000000240c9d00000002408090003104f21c9c0eb
  | 2, 0 => 0xe004fe180b0c08664fe0a49a548004fe080904080004800000007104f61c9f0eb1104f60c9d06b6004b61c9f0e95104741c9f02b
  | 2, 1 => 0xb104fe1c9d0eba004fe1c8d0e99104fe0c9d06b9104fe0c9d06b9104fa0c9c06b9104da0c9406b910478049c02b9100480010002
  | 2, 2 => 0xf104da1c960ebf10478149e0abf10948b132582f100481012082d104fe1c9f06bd104fe1c9f06bc004fe1c9f040b104fe1c9d0eb
  | 2, 3 => 0xf104febc9f5ebf104fe1c9f0ebf104fe1c9f0ebf104fe1c9f0ebf104fe181b0c2f104fe1c9f0ebf1006c1c9f082f104fa1c9e0eb
  | 2, 4 => 0xfdc4fffc9ffebf984fffc9f5ebf544febc9ffebf1c4fe7c9f3ebfbb6ff5c9f0fff764fe1edfafff164fe1cdf2eff10dfebdbf5eb
  | 2, 5 => 0x3f1c71979ccbb1f1cf38f9cc7b221c921f840f9f1e7fe7cff3eff1e6fe5cdf2efe0e7fe786b3c4f145fe3cff3ebe0e79e7ce73ed
  | 2, 6 => 0xf10cfe9d9f4eb5f1c759f9fc3b5f1c71979ec3b1f1c758f9dc3b4408249f9fc00f31cfe1f9f0fbf314fe1e9f0fb3f1cf39f9ccfb
  | 2, 7 => 0xff10491212892f91cff9d9f4ebf914ff1c9f0eb9f1cff8f9dc7b9f1c79879cc3b881cff8909440f50cfe9f9fcebf504fe1e9f8eb
  | 2, 8 => 0x21d101fe40399989495fe40020009001fe400000000012400000009000920000ff1cff9f9fcfbff14ff1e9f8fbff1c79979ecbb
  | 2, 9 => 0x2232001240094001f921fe4040201f921da40e9021f920fa4079555f920932a42001f9209200400012000000000200d921fe40e9
  | 2, 10 => 0x223f921b600d4223f921fe40fd223b001fe4094223e921fc40fd2236921ec40fd2236921ec40fd223e1017c40bd223224b249594
  | 2, 11 => 0xbbb6db52400ff777f921ff6aff77720016d6abf223fb6bfed5fd223f92bfe45fd223f921fe40fd223f921fe40fd223f921fe40fd
  | 2, 12 => 0xe0ff9e79633c4627f963fe73fd2eff93ffe4ffd2efb01f360f942ef2015240a942abf93ffe45fd267f92bfe4ffdbbbfdb5fe40ff
  | 2, 13 => 0x1f1d718fbcc3b0409209ffcc00333ff21ffc0ff333fd21ff40ff33367016dc0bf111ff20dbc06be2ff9e7fe73fde2f38e7a633d4
  | 2, 14 => 0x1f1ff38fbcc7b1f1e71879cc3b081ff38928440263fb29ffccfd263f921ff48fd223fb29fec4fd1f1d719ffcc3b1f1c7197dcc3b
  | 2, 15 => 0x4009241fff0003f3ff39ffccff3f3ff39ffccff3f3fd31ff48ff3f3e7197dccbf3f324112508962a3ff39fec4fd2a3fd31fe40fd
  | 3, 0 => 0x9316fe0e9d07b801ffe0929040623fb61fff0fd623f921ff60fd223fb61fed0fdf10dfe1fff0ebf104fe1edf0ebf10dfe1dbf0eb
  | 3, 1 => 0xb33ffe1ffd0ffb33fda1ff40ffb336fe1edd0ffa23ffe1fed0fda23fda1fe40fdf11ffe1dbf0ebf116fe1c9f0eb931ffe0fbd07b
  | 3, 2 => 0x924a9295000000000000000ff3fff9fffcff9f1fff8fbdc7bf33ffe1fff0fff33fda1ff60fff336fe1edf0fff332481252096
  | 3, 3 => 0x4444921252a694440001252a00000924bfed500400924bdbf500040924afbdd00444924a93bf00332924a9295bf000db6adad569
  | 3, 4 => 0x444924bffff00444924bffff00444924bffff00444924bffff00444924bb7bf004449001ff6a004440241edfa0044482097dee00
  | 3, 5 => 0xddc96dfffff02ddc06df25bf02ddc96de93bf02776924bffffbf77600016d6abf666924bffffbd444db6bffff69444924bffff29
  | 3, 6 => 0xe4ebaefffffc4e4e38e7a73bc4e0ebaef96b7c44efb25fffff144efb01f372f144ef2015252a140efb25eb69f1444eb24fffff04
  | 3, 7 => 0x81d75a929500465d34bffff39465924bffff10554d74bffff2b554964bffff0255447016dea2b110d74adbd52b444d34bffff29
  | 3, 8 => 0x5f5d75bffff3b5f5965bffff125f5c7197dee3b5f50411252a124c5d75bffff004c5965bffff001f1d75afbdd3b1f1c71879cc3b
  | 3, 9 => 0x9504fe0e9d86b910dfeadbd56b800dfea929540644db6bffffe9644924bffff80444db6bffff69444db6bffff405f5d75bffff3b
  | 3, 10 => 0xd54dfebffff6bd5496cbffff02d544fe1edfa6bc44dfebffff40c4496cbffff00f10dfebdbf5ebf104fe1c9f0eb950dfeafbdd6b
  | 3, 11 => 0x1fb6a929540ff5dffbfffffb9f1dffafbdd7bf54dfebffffebf54dfebffffebf5496cbffff82f544fe1edfaebf540481252a82
  | 3, 12 => 0x667fb6bfffffd667b24bffff94667f921ff6afd6672001252a94445fb6bffff40445b24bffff00223fb6bfed5fd223f921fe40fd
  | 3, 13 => 0xf77ffebfffffff776fe1edfaff7f7ff7bffffff7f7e7197deebf7f72411252a961f1ff7afbdd7b667fb6bfffffd667fb6bfffffd
  | 3, 14 => 0x889fffe929540889fffe929540889b6de929500889fdb49200408896ff4809040889e79c10840088924944840298892494000000
  | 3, 15 => 0x8efb49e360f148ef2494240a14dddfffe93bf42ddd26de01bf02bbbfffe9295ffbbb6db40000ff889fffedad569889fffe929540
  | 4, 0 => 0x9996db4c9406b999679449c02b889fffedad569eefffffb6bfd4e8fffff96b7c4e8f3cf78633c4e89ffff92b5c08effffeb69f54
  | 4, 1 => 0x8c9fffeb39d409b9fffefbd57b8a9fffefad5798a9fffeb29550999fffedbd56b999fffedbd56b999fffe9395429996ff4c9d06b
  | 4, 2 => 0x9f9fdb4fb487b9f9effcf9dc7b9f96ff4e9d87b9f96db4e9487b9f9e79c79cc3b9f924942108129d9fffefbdd6b8c9fffefbdd40
  | 4, 3 => 0xa896db5c840e99fffffeffdf7f9f9fffefbdd7b9f9fffefbdd7b9f9fffefbdd7b9f9fffeb39d529f9f7defbdd3b9f9ffbcfbcc7b
  | 4, 4 => 0xf99ffff93b5c2f99ffffdbf5ebf996ff5c9f0ebf992495012082c89ffffdbf540c89ffff93b540a89ffffdad5e9a89ffff9295c0
  | 4, 5 => 0xaabfffffed5fdaabb6dffed594aabfdb5fe40fdaab2495240094889fffffed540889ffffb69540ff9fffffbfdfbf99ffffdbf5eb
  | 4, 6 => 0xfbbfffffff5fffbb6ff5edf0ffbfbffffffddffbfbffffffddffbfbe79d7dccbfbfb2495250896aabfffffed5fdaabffffb695d4
  | 4, 7 => 0xdfdffffffff7bdfde79d7dee3bdfd2495252a12ccdffffffff40ccdffffb7bf40ccdb6dfffff00ccdb6dfb7bf00ccd2495252a00
  | 4, 8 => 0xeeffffffffffdeefffffb7bfd4eefb6dfffff94eeffdb5ff6afdeef2495252a94fddffffffffebfdd6ff5edfaebdfdffffffff7b
  | 4, 9 => 0xfff67956deabffff65956d6abffff3cf7a73bd6fffb49f372f96fff26df25bf96fff6db5252afffff24956d6abffff2495252a96
  | 4, 10 => 0xfff6db5ed6afffff6db5ed6afffff6db5a52ad6fffe79d7deebffffe79d35ae96fffa69d7dee96fffa69d35ae96fffe5957d6abf
  | 4, 11 => 0xfffb495ff6a96fffb495b72a96fffeffdfdfefffff6ff5edfafffff6ff5edfafffff6ff5a5bad6fff26d5edfa96fff26d5a5ba96
  | 4, 12 => 0xfffffffffffffffff7dfffffbffffb6dfffff96fffb6dfb7bf96ffffff5fffafffffffbdffeeffffffdb5ff6affffffdb5b72ad6
  | 4, 13 => 0xfffffffffffd6ffffffffffffffffffffffffffffffffffffffffffffffb7bfd6fffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 622 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_600 : ∀ i, 600 ≤ i → i < 622 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 22 600 = true)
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
private theorem wjoin_576_622 : ∀ i, 576 ≤ i → i < 622 → wireDOK i = true := range_split wcheck_576 wcheck_600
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
private theorem wjoin_384_622 : ∀ i, 384 ≤ i → i < 622 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_622
private theorem wjoin_0_622 : ∀ i, 0 ≤ i → i < 622 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_622
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 622 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_622 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 622 then wireAt i else 0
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
private theorem z4_c0 : span (Z 4) 13 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 13 → Z 4 i = true := span_ok z4_c0
private theorem z4 : ∀ i, 0 ≤ i → i < 13 → Z 4 i = true := z4_b0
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
private theorem z5_c7 : span (Z 5) 10 224 = true := by decide +kernel
private theorem z5_b7 : ∀ i, 224 ≤ i → i < 234 → Z 5 i = true := span_ok z5_c7
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 5 i = true := range_split z5_b4 z5_b5
private theorem z5_m0_3 : ∀ i, 192 ≤ i → i < 234 → Z 5 i = true := range_split z5_b6 z5_b7
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 234 → Z 5 i = true := range_split z5_m0_2 z5_m0_3
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 234 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5 : ∀ i, 0 ≤ i → i < 234 → Z 5 i = true := z5_m2_0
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
private theorem z6_c38 : span (Z 6) 16 1216 = true := by decide +kernel
private theorem z6_b38 : ∀ i, 1216 ≤ i → i < 1232 → Z 6 i = true := span_ok z6_c38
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
private theorem z6_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 6 i = true := range_split z6_m0_0 z6_m0_1
private theorem z6_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 6 i = true := range_split z6_m0_2 z6_m0_3
private theorem z6_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 6 i = true := range_split z6_m0_4 z6_m0_5
private theorem z6_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 6 i = true := range_split z6_m0_6 z6_m0_7
private theorem z6_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 6 i = true := range_split z6_m0_8 z6_m0_9
private theorem z6_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 6 i = true := range_split z6_m0_10 z6_m0_11
private theorem z6_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 6 i = true := range_split z6_m0_12 z6_m0_13
private theorem z6_m1_7 : ∀ i, 896 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m0_14 z6_m0_15
private theorem z6_m1_8 : ∀ i, 1024 ≤ i → i < 1152 → Z 6 i = true := range_split z6_m0_16 z6_m0_17
private theorem z6_m1_9 : ∀ i, 1152 ≤ i → i < 1232 → Z 6 i = true := range_split z6_m0_18 z6_b38
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m2_4 : ∀ i, 1024 ≤ i → i < 1232 → Z 6 i = true := range_split z6_m1_8 z6_m1_9
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 1232 → Z 6 i = true := range_split z6_m4_0 z6_m2_4
private theorem z6 : ∀ i, 0 ≤ i → i < 1232 → Z 6 i = true := z6_m5_0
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
private theorem z7_c27 : span (Z 7) 7 864 = true := by decide +kernel
private theorem z7_b27 : ∀ i, 864 ≤ i → i < 871 → Z 7 i = true := span_ok z7_c27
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
private theorem z7_m0_13 : ∀ i, 832 ≤ i → i < 871 → Z 7 i = true := range_split z7_b26 z7_b27
private theorem z7_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 7 i = true := range_split z7_m0_0 z7_m0_1
private theorem z7_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 7 i = true := range_split z7_m0_2 z7_m0_3
private theorem z7_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 7 i = true := range_split z7_m0_4 z7_m0_5
private theorem z7_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 7 i = true := range_split z7_m0_6 z7_m0_7
private theorem z7_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 7 i = true := range_split z7_m0_8 z7_m0_9
private theorem z7_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 7 i = true := range_split z7_m0_10 z7_m0_11
private theorem z7_m1_6 : ∀ i, 768 ≤ i → i < 871 → Z 7 i = true := range_split z7_m0_12 z7_m0_13
private theorem z7_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 7 i = true := range_split z7_m1_0 z7_m1_1
private theorem z7_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 7 i = true := range_split z7_m1_2 z7_m1_3
private theorem z7_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 7 i = true := range_split z7_m1_4 z7_m1_5
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 871 → Z 7 i = true := range_split z7_m2_2 z7_m1_6
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 871 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7 : ∀ i, 0 ≤ i → i < 871 → Z 7 i = true := z7_m4_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446744043640619136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744043640619136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446744043640619136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [2, 11]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [5, 13]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [10, 15]⟩, ⟨.and, [6, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366366264561435161956759189323776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340282366366264561435161956759189323776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366366264561435161956759189323776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366366264561435161956759189323776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_114092__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340282366366264561435161956759189323776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (7 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y true) ≠ renamed (Fin.snoc y' true) :=
    ⟨fun i => (7 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_114092__k11.GateElim.gate_elim 6 renamed true u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18446744043640619136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18446744043640619136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_114092__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_114092__k11

theorem PEqualNP.Outside.V_meta_114092__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366366264561435161956759189323776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366366264561435161956759189323776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_114092__k11.Seven.upper, PEqualNP.Outside.V_meta_114092__k11.Seven.lower⟩
