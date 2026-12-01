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

namespace PEqualNP.Outside.V_meta_112649__k11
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
def goal_63 : Nat := 0xffffeec0fa000000ffffeec0fa000000ffffeec0fa000000ffffeec0fa000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(6, 38), (7, 39), (9, 25), (9, 41), (10, 42), (11, 27), (11, 43), (12, 28), (13, 29), (13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (16, 48), (17, 25), (17, 49), (18, 50), (19, 27), (19, 51), (20, 28), (20, 52), (21, 29), (21, 53), (22, 30), (22, 54), (23, 31), (23, 55), (24, 25), (24, 28), (24, 56), (26, 27), (26, 30), (26, 58), (32, 48), (33, 41), (33, 49), (34, 38), (34, 42), (34, 50), (35, 39), (35, 43), (35, 51), (36, 38), (36, 52), (37, 39), (37, 45), (37, 53), (40, 41), (40, 42), (40, 56), (44, 45), (44, 46), (44, 60)]
def r1sG : List Nat := [6, 7, 9, 9, 10, 11, 11, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 24, 26, 26, 26, 32, 33, 33, 34, 34, 34, 35, 35, 35, 36, 36, 37, 37, 37, 40, 40, 40, 44, 44, 44]
def r2sG : List Nat := [38, 39, 25, 41, 42, 27, 43, 28, 29, 45, 30, 46, 31, 47, 48, 25, 49, 50, 27, 51, 28, 52, 29, 53, 30, 54, 31, 55, 25, 28, 56, 27, 30, 58, 48, 41, 49, 38, 42, 50, 39, 43, 51, 38, 52, 39, 45, 53, 41, 42, 56, 45, 46, 60]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [38581944527152, 28686676273692, 28652466874649, 38547770842150, 28738015205674, 48443375491369, 25477999502896, 40871650139184, 25353781915676, 40746742261289, 48537863268905, 28776871241244, 48538166110758, 48567878559273, 16605084463132, 38594963842602, 28776534190384, 16681907137062, 38594964494634, 28686675420700, 48443559587868, 38582432572953, 28652317189660, 16643385798697, 38547770448934, 48490435189808, 25447934732592, 40780967781936, 38595199575594, 25353781915673]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 6
  | 5 => 133
  | 6 => 1367
  | 7 => 943
  | 8 => 46
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf8f23de1db73fd6bd313a2b0b0ceb8e77c7c9b625a5e1b7c
  | 5, 0 => 0x7bcffc4d775df2ee7659f05b7647eb0b7477ff1067ecdc9967bfe85c64be07b663ca668062531cc85fd9e9c25f371da05eb419c95eb1fc815e56b73457bccbeb576800d3566356e352873b72515079bc5117af245040f24c4f607da74f29cdb14f0e5d524d8ac34948ea7d8245480f6443c9fbb34222db4e3e400e993aa3dd6438c3bc4f383624143286188531d4e27a2e0a480b290212f127ef020e27d74021268c7a1922cb794c210111c11fcacef91f7507e51f44884e1f139f5217d464ad15eee48112cbf95112b6d5f211964bba104c2d4b0ef62310095b78d708401f120779a1360524cb04041e0d0f0419048e030086590208b0e3006d9cff00430dd7
  | 5, 1 => 0xf38473a0f2f2f485f2f2dc26f234723bf0b4f529ed2f83dde727e803e32e9745e2f4638be186de7fe163166ce1528627e1175849dd7079a2dd32b55cda0f83d0d78afa0bd769ce4bd70d6180d0d574bfcfa812e9cf41533acf08bc5bcb139bd1c964b631c61ee250c50eb80fc3158424c2b41934c265901dbd6f9ff0b95a5fabb85ce022b677a214b57a3a60b2958517b0b68054af8b936daf500badacead2e8abb09435ab732be0aab4a7e2a94bc335a905a175a84ab352a7b96c22a50d49f9a15a59d59e48188b9378c50b8d278fcb8d1aa4e28a9e74868a88da658a1d7f19893e12a488ce694b8718922786ec014f853280a383ac1cfc8301a36f7dbfb3c4
  | 5, 2 => 0xfcbe428afa5af4a7f7f31ac0f5c1952df57f86ef
  | 6, 0 => 0xc9536490c680d050c36effe0bed97cd0b41d7910b3e9b630b38ebe60b0df22c0af519470ad0faae0aa819660a5bd7e109dde17509db0d9209c0a043098ce8660951204c094735c208d010fd08cea77508c24c0a0892d6c1087e210f087600ac085a476c0811448c0809d4370808e29207ad4529076544d3073a1e5807178bee0705ff0506fc084b06dcd7ee06b19df906a0f18c05d132ca0591e87b0578b830053de0eb0536a7c104e74cd204cfe103046db57b045f910d045dd3cc045a31c503bc4e1f032c26c10276de4e025e508401d1a7a201cfc98501b0da2c01939564015e878b015ba88900d2cec2009a58ef0083fc0b007ce06b00581e2000405c1f
  | 6, 1 => 0x18a57000180af29317e82fef17a4fc3a174baffd16f4bd9116c82cb9169a44a51696c49016764e0015c7d8c515ad4233156585c315231f5a1513497c14b67c2e148964fb14811fe914800fa2147ca21714390a69133c75d61321828512ff028012ba71a6128c7367127fcc1a12718a341257206612529928116d304411647fb01162bd6b1145ac6910e4d0ef10b44504109728991094c6c3108d6dfb107ccc2b10583fa810306e6210130d2d1012bd590f8149560f4cb4460f3e842d0f1d4f220f1cc26f0edf44480ec97f570eb3078d0eabf9e60e62efad0e3bcde10e38b01a0dff27980dd920b80d92f77c0d8980780d6c005c0ce0e7820ccfd1460cb26ec3
  | 6, 2 => 0x26fe5a3b2686b2d4265163c9264d853d262f3b9c262c23dc25e9535a25e1e94f254d64432392f85423844d182332018e23235b03227d76022251ff68224712a021d9f9f721c625b8215bed4a20f75b5a20f4f61620ee334f209e212c20428baf20232cb22012dee11ffca32d1fcdac661f92d0461f87832b1f6f58b21f1d5d6b1f01a0ae1f0113411eac8e6b1e99e3811df4908f1d9d3f6a1d5b138f1d35b1b81d3209da1cc21ae81ca046f71c90f1dc1c4fd5821c2f22aa1bf18f371b5cfaba1b3c89961b2e92191b24770d1afc76ca1ab036231a7543dd1a6df52e19f39cb519c50dc119c2bfe61995accb19801457195fc4ba195bbb3518f7901a18e71bb0
  | 6, 3 => 0x332e5508331d4d4f32861885321213ce31f9685531edca903174cb8a315a4b0830cf848730cbe07c30ad986530acd89e306914e6305a5ddd3058c0653020e8262fbb95322eacc54d2e672da42e63948d2e5ce8c32e4ecb8a2e23c6002e1bcde82db3d2c92da6a7942d80fbe62d7c113b2d1d0b902d15b2c82cd4fb9f2c6fcbe02c1706cb2c07d9562bdc6d1a2ba593ef2b9218bf2b6789152b2d316e2aedb7922ae931522a8a1e862a6f37b72a0ac14729e98c4a29c9c7df29b13d062986c81e29427218293c18d0293ab390291e187f291d7b16289db7bc28787444287524372860e3f227b719872799e10d27966615276eed572761067a274262f9270e321a
  | 6, 4 => 0x3f79ded03f72ef1b3f6dc2573f4d2ac13eeb2bb73ecf576d3e5889e93e2197f13e19c86e3e1787fc3e13f52c3dc1e23a3da828ff3d759d933d0964093cee75313ce827fd3c9b23ae3c998df33c55f1333c309ec03b97efe33b22284e3b1789a53ae911df3ae7d0a73ae3935539f7657e39efcfc439d5d0ac397897c7395820513943636d38d81a4f3882791f38773089381b167137d8292037bdf5e537866f113784bb973758db66375480463751054e372947ae370d76eb36fb740936c423cd36b3d5e136a75b3736822ee63655c81135c9ccf035bd609135a464b835561907354ed709353ea5f834ecdbd4346bedbe34477e94337d025e3334e2be333277b3
  | 6, 5 => 0x4ca0c4364c90df3d4c0777b84be2b5c54b86fea84b367c5a4b3556a24aef72714ae52d904ad9fac64abd6c394ab798c44a9d18b049c2f1f649aa6efd4979c31949363034490a157348e048ae48dc2ce348cbcb9048bce33c484a1fff4846cf7848390b8c481a67fe4771761f476781d1476695b3472f1f1d46f4629b46c276fb469a7725466e751a46061df845aafb8845aa01d4459d13fb45846c29455665ca451d312b4509764244a77b0d44920245446f20c7443a8fb043f18ef843c9b7c643c88dbf42d9a89642cfde7242a671fb420f55f041d0b38c41570b54411f39114114ea4140e4399240bcd0e140af2504406454fe40174a3b3fe807bb3f8917d6
  | 6, 6 => 0x56934c7f565f22df565d012155fa041655d024dc55b487765545d1d3550abdec54da633554d31b0054b5fefb54a15171546fa0ed5448f617543736905415a57f53da739953d9e84553d94a1b53bc11e7538b609b5346aa8052f41fe152e5fe1d52e32a1152d83cd952cbbef152a7fbef5295d8ff5290449e52572483521dd8e351d9883e51c85018519647f4518c985251042cd0502fe964501631724fde317c4fbb12c84fa8ae874f6cd6a04f17c0474f00383b4ed1996f4ea54b154ea3d3374e7817e84e3fa2154e24dc4f4dd467a74dce04254dc7106a4daffe394d94237d4d54c2514d5425494d4ed8184d4e38404d093abf4d0522bd4ce105324cc97827
  | 6, 7 => 0x62d7517862ac4624629186a0624a6bf461d8781c61c2ff546191bb0f6176eefd615ffae8614757af613bd13b61313ef8612fbfda61104d2d60e2802c60cd62da605f4d41604a91e86023d3335ff46bb55ff120485fce5da45fc9a70c5fb4ab965fab7b9f5f6bc7d15f634dc05f23304a5ea06e705ea0632f5e32b7215e2c5e435dc0b3195da282505d9d2f0e5d81afa35d5062b35d06d9565d017bdb5c6f92b05c6ec87d5b8cab0a5b419de15b0b15e75af58b015abdb0d15a9fccc95a82c9205a57b7e95a3ab9d05a3a7f6f5951222e5948ee2a592bda1e591c32c0590cf8955890fe33587dceb9581235c857f55a4157701574575865e756cf1f1956b8adc2
  | 6, 8 => 0x6e67fb316e3f9ba66dc875d86db828076d7a72e66d72f58c6d2c97716cfd091c6cbc1b146cb426196ca224a66c6352d66c2c1ea26c0cf96f6c08eb346bc7ab7a6b6be00d6b4548f06afd88186af046ca6a937e0a6a7784b66a5b304c6a5b179069f51ea8695fe4d2692d3cc668f336c768d926e168d60ea468c940dd6898ce416895534968851bef68142456679aee0e6777688f673af5f1671e27a766c6b028668018586659dae16632b3ca662ed12265acf1296581a1616564cbee65489c2465382343652d5a90652973c36518378f64cf1649649790ec648dba39645365ba64506ced6403955063d9222c63d49d4f63cc1f8063a95cdc6370b3346343286f
  | 6, 9 => 0x7abb30ec7abafbee7a3223ef7a2ddffc7a09f47079fd4a7279dcfad579baccb278eaae9c78c23ed978a9a1d07893c61a788e7a78788e6d4978768da077c9e2ae77c33c6177b4fdfc7730f7cf76e3448f76dffcb676921639764dc43d760d33a87601fb9d75f1962675ebc90875ea0aa77599bfd475464425754016d975033b5d74fd45bd74b59e4e749da26373c5a1a1737be1037362fa8572dd5fa27259383c722597be7206a3bd716052ab715b5fcd71571922713f41d6713604d3711f384270e8ab1970caec667094df4c707dbe0470778bd6705b80cb704b95256fde726c6fbd6a8e6fbb97076f8e87076f8047b06f6bc4636f0136706eeef0fd6e75901b
  | 6, 10 => 0x86ee53f2867d63758654e000864adbad863c4b93861b183485d58be585c92b7c85bfb1f985a6dfa2859f625c859c4fc985972e5d8587a68e8577042285266f5f84f9c96c84d4a58184bd147584a4658f846abfbb845dc2508459391a842b52f38401e90e83cd53da833f4fdc833ea177833ccb0882e564858281eafe82435bd381ebdfc581e036f781831c858115ff0681029ce380bfad44808bda1d8082700e802683fb7f9264fd7f8d50a47ee97d907ec0d3d37e7129a27e685c9b7e60bce97e5c28fa7dfe098b7dc90b447d36d36a7d08a3037c8092017c6ec5527c696c817c5cc3df7c0c76ca7c0231e97beb928d7b86ee477b4252257aeebcf87ae098ff
  | 6, 11 => 0x9061013a9055a242901f3941900200c78fc3eaba8f48c3a58f124cd18ec5fd9e8ebfe1518ea7fd8e8e2e2dd98e03bf888dd4abe98db6df418db529bc8d827fa68d6eafc78d5331338d3597ea8d1838418cae379e8c85ebdc8c6bdf208c6730c38c66b7398c517fb18c22ca0a8c0f41418bf436388be4bf308bcca44d8bbcd1228bb440378baf03bd8b0dc3298af03ffe8ae92c2b8ae2f8058ad473e48a9c28a38a90f3578a407c5a8a3720118a271f0189e2b31789b7e9ab899ab131893d39098921a23c88a54dd5888d19cd8847cad288312cd9882bd4088809bff887cf462a87a82b51878245b787613c02875f26c0875c9fc48759805b8718ab3587189227
  | 6, 12 => 0x9a2a9fda9a17e6249a11fa26996f2f4d9955506a9941429c993d5a9198f8281698f70a1f98da9fc89838bfd69801f1b297f85e2297c45f3197a726b79758a7fa974fb823972b49bc96ca88a996bf9379969b27b3969ade58967d50c8957a51329569885d951c0ae794e9f70e94b97759949861fc94649efa945f04c8945ed843944c28d99426f27a93fa387993e3dbb193d86488938889679387f31393733b59936cdbdd9356fb89931cc617930eec589306338592e3794a92d7056692c49f5a92c0287b92509aa3924cc433924beaa0923b4d439205d12a91d02bb991a67efe918b802a915fe6f391563981913376dd90e8430a90cabdac90a79bbb9067e28e
  | 6, 13 => 0xa413ad02a3e8bc7da3c45939a37fa95fa356deb1a34e9104a343322fa335d79da2eb1af9a28d7855a2875fbea25d8f3aa258083ca252df2ba210f606a20f3a61a1c8336ca1550e8fa137312ea122c067a109bfc6a0ebf3a6a0c89a53a0c0e1c5a05598a79fc0eaad9fbca0009f90bdbe9f900f289f7bdf799f5d440c9f4c8d889ed1fe9e9eccec0a9eb7a3689eb5cfe19e7a808a9e687bc49e601ec69e2917319e00690f9da6d8e79d717e7a9d6fc8f59d07c8ca9cee21cd9ce920829cd3274e9cad37d39c79a0d59c64f7779c3e1d799c3a17bc9b9f5e699b718e509b5960639b396ca39b3834b99aca925a9aafbc649a6f9d909a6ec14d9a4884fb9a3e401a
  | 6, 14 => 0xb298777bb22aedb1b20295ffb1acf4cfb18b9d34b1872ea0b184f7d2b1072594b0c28d96b092d712b088d264b07efbf6b07b80feb04949e8b043c4f8b01037e0afcf1e47af194638ae8c9dd7ae2ec3cbae1a46bfade3b66aadd15b64ad5e3b4dad0896e6acf202e9acb904a5acab29c2abe003abab6263abab455871ab0ef50faacf6b57aabbbd70aa4d5ccaa9f8df53a9f65c2ca9f38682a9ea1398a9b615bea93f0c6fa8b72938a858b68fa84515efa82c5232a80bf0bca7cb79e9a7af5e17a791a954a7876473a76714d6a761c5f0a7402b2ea6f02346a6d91a4fa6cf7934a6c927fea645c626a6402e78a5894032a5860be7a52d92a2a4e9a43fa4b971a6
  | 6, 15 => 0xc003e921bf17dff2be70358cbe4b7f02be33f1f2be251f1ebe1a6529bde87088bdd1f6bdbd83bb92bd50df20bd1e8435bcbad3a3bca2df68bc51f8d3bc44e4cdbc0d4457bbca9038bba9b4e3bb8a05debb1e73e5bb1d02e4bae1668cbad1e097baca3eaabac14ac4baa25242ba98ebccba61643aba5e10acba3f65f1ba07fc03b9f80dc2b9ae9075b99766f6b9757ad4b96ed931b96a05f2b8d98466b8509e1fb80a1764b7fb9545b7ed4b8fb7d870d8b7cc6bbeb74203acb72f1013b709cdf7b5dd9537b5a724e5b58bc654b587f407b5058be7b4de47eeb4a9ac4fb459fb2eb4568036b41ceda0b4124c57b3487eb5b2f9fbd7b2e55436b2cad819b2b2d4fa
  | 6, 16 => 0xcf2d77d2ceb416f0ce9abd74ce71e443ce1e4839cdfd96b0cdd158b1cdc5c0efcd974070cd6f5d7ccd03c5cbcce1b1b3ccd6a789cc5fb16fcc5a1f5acbd0e412cb6d6a53cb521ba7cb44a517caadec29ca6bfb37ca4b97b1ca30b0e2ca0f04f8c9dcccb0c929786ac8fd91fbc8f46d55c8ce6585c861adecc7af3e81c71c2625c6afe9e5c6812420c606effbc5ebaa19c5eb77fec5cbebe2c5938cacc58c0bb3c56ca22bc5472e34c50fd29fc4f8b4ddc4d49b1ec4cc410ec4bce472c4573584c444b9b7c42541b4c396df4cc2d4eaadc26d7433c20ef12ac184527ac183ea12c17e67d8c14a5b8ec1212a29c0fb0f87c0dbbd5ec094a830c07d2ccfc018e7bd
  | 6, 17 => 0xd9c9a431d951d175d90deec8d8f6c28dd8da3da0d8af0c8ed89d726bd8997d34d88dc970d84718c9d833f3e3d80d1bedd801cf71d7ecf578d7ba6e01d7a547b1d7884408d775e161d75d32d1d70c055fd6e942bbd6c76f17d6ac2b53d643a811d63cd71cd62dfe99d5c70b38d5620d4dd5377d0bd48eede0d46c1991d3fa2926d3ca4879d3988779d38a77c7d3621075d3011eefd298f05bd28e64c0d2534c70d24ecfdcd24421bfd1d895e8d1d09c19d1c2ca4ed1a7b54bd195b8c0d1729d00d15bca1bd159b388d1348cf6d123383dd1194668d100edfbd0e0f8b2d0c47455d0965c97d07c1b35d069b8bfd04f4769d046bf35cffbf163cffa1ddccf85801d
  | 6, 18 => 0xe572c578e55cd9d3e546899ce537a59ae4c5bc9de4953cd9e486fa67e47faa4ae4098050e396949de3922b46e3451700e329ffcae31f9a58e3120e08e2732dc8e24d63abe21c3aa4e210d099e2044deee1e09a37e1cb61fee1933521e17dadaee12d3c39e11ef245e1091038e07e4a0ce0015e6edfd0ebd2dfb2d70adf4bc824df280465df259724df0a453fdeddf304de8a2054ddb835e9ddb27598dd9afd6fdd66eeb3dd2e1100dce4b188dcac43bddca9a128dc8c2deedc68c8a8dc657821dc331ca6dc078996dbbfc9c3db8b834bdb6c606cdb58270ddb0cbae0db0ba4e8db02f3ccda872a8bda80909dda5e0d86da495288da45ffc3d9fc28ebd9f7de8a
  | 6, 19 => 0xefeea7d8efe763c3efd04255efbc91e9efaeab31ef990b2bef924ed6ef5b5e35ef492c0bef370ff6eee96a41eee49c29ee70bfd5ee2db70dee086729edfae1cdedd55083edd0674eedc18e4eed559ca8ed1ce0b4ecf0a546ece3ed54ecd78c36ec696376ec1fc9b0ebedbbdfebeb0905eba47f2aeb735b7feb6d7619eb4c49feeb49ab8eeb15121beaead4afeaa05a8bea9b73f1ea751f2bea488acaea18acbfea0a409de9f56816e9c195fce908ee1ce8ee5800e83d2b9ce832a85be7cce9e4e788c630e75718fce6fa9990e6ea679ae6d7d177e6c6a498e6a3e1f4e692b722e689cb6ce65ca490e65b3ebbe6499212e632b7aee5e696c4e5c296c6e598f35b
  | 6, 20 => 0xfc88f312fc7ca44efc7258b5fc6e0405fc31e6fdfc194883fbeef878fbac66aefb88ff90fb7b3aa1fb7326b3fad2fc9dfac1ce00fab7042cfa407ab6fa072445f945d08bf945cee0f8e35ce1f8ce71c0f813c818f7f7cad5f7b6d36cf794ffadf786a4aaf777e805f72fdda0f719df12f6cbef38f6b8ca74f6846db8f67a6a7ff6561caff633852ff6122ec1f5f479e0f5c40a6ef5994102f583fd83f58341b2f55a79e4f50128d5f48d1ed8f427506cf3b1c22ef3521ca4f2ef1263f2ecd598f2bf0bd8f26d34e9f2363757f208b645f19d343af17c0da7f17885b4f16f0b5cf148371cf118a607f0fdf4d9f0e87b55f0d3738cf0354225f026f925f01e1440
  | 6, 21 => 0xffe65423ffe1985effcd5bcdffbed04cffb9bbdfffacf1c7ff6cf4caff694a6aff63f199ff62afe9ff55dffafee8feb7fea5f6b1fe26e8d5fe1b79eefe08e54afdff2131fdcb1dccfdb58106fd87d655fd09dd3bfcf7cf8afcd77fed
  | 7, 0 => 0x1073d4a3106456271012bd590f1d4f220efed3900ee46b7e0edf44480eaedc2b0e6bec110e239eb20df434990d8bff020cfc97570cb26ec30c9536490c6db15d0c5108db0c1f0e000bbdcae60b8506bb0b657f9e0b399cc60b2913090ac395b80ab417a50a4423ee0a3766280a0eeda6092efea20916179c090f95ba089f33cb0889bb03086460ee07fa652907ca88f7072cc772071954df06fc084b06edc883068b8800065beee505fd5b980580a2f7053de0eb0516515405146482050d062a04d5ab2904b5c5ac04971f27048961b6041f65f1040f9ee5027df79d024753ff0143c5010142391700fce9f100d2cec200bf5a2e00ab104000a9b6ee00276699
  | 7, 1 => 0x20bdcc172061d50f20426ff6203d2ca4203c839220349f492012dee11fe5ed231fd30aa21fcdac661face0891e99e3811e50d50c1e268b4a1dcb9ee81dc4750a1d96888e1d919b581ca63d3d1c4fd5821c4d369a1bf18f371babc2941b75ba961afc76ca1abf489a1ab8ea191a8c5d501a3cac2519a03eb41995accb18fbccf41872376217b3255717035d2d16f4bd9116be2ba416a993be16997c461660a9ab1606daaf151aebab14d5f4d614ba5037148099ea14791392145da40e1426c87513bcccb013b45aae137a88fd1318f67212718a3412518a1a11f189ee11cf33d111bc967a1162bb26110e5d161109cf3b10ba07d310a735d6108d6dfb107e9cd9
  | 7, 2 => 0x302f7f702ff722cb2f7ab1342e672da42e5ce8c32df856482dd41b8d2da2f9af2d15b2c82cec9af42c7a8afd2be3a8ff2b832bec2b60b1d12b5fcebb2b5a38e42b3059cf2ae931522addca162ada44522ac462452aac4f872a9081922a70021029a703d029999734293ab39028f9ea3a28d748e828b66c2d28a752cd2844556e280f9e2127f476ae27bd9fd72783a8672777f9d226e9630d26c4925a269d98d6265163c925f1c52f2597ea112527789824fc49b024de89592458c7552452cdc424342e362427675d241d4e53241544ca240359d3236ae559233e2fb222e70b582284770822641004224712a021bd913e216e0155216351582151742e20c46e74
  | 7, 3 => 0x405b27603fcbe0843faa0f863f904bf93f594dd23f3fdaf63f08f0b43e3740d13e325e973e1787fc3e0563833df6bcbe3d96b8da3d4cb3413c87552c3bca0a203bb48dc83b4b41b53b2b78583ae7d0a73aca590b3a90ed8d3a2c9a1339e381c639a0948539084ce838ed936338d81a4f3882791f3800e7bd37f376e3375480463751054e3741a9933728610b3726a6e3369da7503686c9cc35ee7aef35a0434c35847f2a354283933499b06f33cfe40333c0338b33ab47e93380075e337bd49d3364585833120307328c7aad3237c454320176c331fb38f831b123d5317830773155c7bc313297d530f9371a30da0ebd30cbe07c30ad98653058c065304e092f
  | 7, 4 => 0x50ce331750c8629350b4682e507949fc505828d05040efe9500fc61b5004196a4fed32064f161cee4e81372a4e0075444dbd02604d94237d4cf333df4ce293504c7f67984c2c42b44c06b8254a9d762e4a7891e54a73a3844a3abaf449f6935349f314bd49d7509b49aa6efd49a63be6499bdcec4926913c490ff18948f3301948509f2348476cbe4844a42a47cd49bb47b89e9c4769b008470a126f46e268c946aad186468a39f045dd3277455ae285453eb0fa45315ed0453133a94509764244f5657844a77b0d445a49b8443626984421c37643839dd5437ad2c44318d0d442d74538422a5d5741d1bbf641b38e9741a8a422416bc30e4114ea4140cf7f42
  | 7, 5 => 0x6104fc9760f571d2608d6d446059882c6058469f603a407f600317915fa7d13f5f634dc05ee98ae25ea5d7675e3d3ec55e32b7215e23e5ff5e099f4d5e07eeb55df407db5d81afa35d1606c25cf912485c9d32895c909a9e5c74a7ca5c64ad2c5c5f41475c5e339a5c49674a5bfab1675bf09d825bb4500b5b419de15acdc93c5ac0007d5aa1e07d5a9fccc95a57b7e95a2630c359faba2858f343c758c48c985868a844584e7c465795b1c456e5014556b6aa0b56a42bcf566162e956447cf155e5e1475597d1b05547b9d854ebfe0954d9b58154d31b0053d9c15753cb1d3b53c9293d539eb8de5208bc6f51f3fa1b51a0668951940cc75153fc53513ad299
  | 7, 6 => 0x758f9198754f335c753e177d75033b5d74bf20bf74808b2273c9d6b47333f1ae72b011097220167d720dae277202970771c04099717442d67147ddb070caec66709395f47051442e704d82d86fde726c6f5bd5f76f2c12466f1dcb1d6e86f1a16e69b79a6e67fb316d2c97716d1adc806cbc1b146c8f8fb06c1b06786bfca8066bd916aa6b528ff76b51130e6a7a24be6a10869769f51ea8698ccbd569312ed5672bcafc668268046680b25b6645b3a565fdd91265ea6b2765cf800f65b1cc9d65440bea651431fe64de2bae648dba396424cfef6403955063e804d862ec02f962c48a1a62bc7e726222d9da61e3275261d8781c61ae9954613ba461613b70c6
  | 7, 7 => 0x85a4aeb3856bdd258533794e851cbea0850f19b08505f60184b43a9184a986b684941f588438049883cd53da83b40fc983673d73831d3b79828aeb158285997581e3a36a81e036f781c9af7b81752d298115ff06804e352d800c08e37f1d799d7ed86a567ec4ae837e584d187df19bd27d9c6bf17d7db69f7d483bb77ce1ccf97cd795267c70acdb7c6ec5527c4e6ee57c45ad7e7c30160c7c12c6ab7bbdec157ba446cd7b3afd9f7b301d977aee79cd7ae1cc027a3f5b7a7a3e34e079a3ccf5793b92217925775678ed8fab78e5caf778d5a2f57893c61a78247a4177c869c377a4d5ec7733446677161f99769f3080765bb5537634d98b76257b4575a50a60
  | 7, 8 => 0x99eeea2499a208f7997ef51b9955506a9949cbf999330d2b992c389698c0fff4983672d6978f8c239716e5d69711b12696d76d9f96a2744c95fd8101957a513295267c5e94f982ed94f7acee94f0857b94c9b8e99497c384945f04c893dd017f93d864889387f3139306df0193002bab9239bfcd922d4f2d9224dfdb91a67efe9167163a91201bea90ec1f3a904ea41b900c538b8fcdd41e8f8d1c798e2d73338de180848dc45a808d69d10f8d5e72bd8ca5c5cb8ca504ad8c2ce74c8c2983ba8bbcd1228b5ee6068b5e8acf8af4ea4189b7e9ab899b077d898ed1d7896d46be88a54dd5884a1a7e88312cd9871cce6686dc1fab868fea9e8654e00086304c04
  | 7, 9 => 0xacfc9db3acfa5fb3abd1ce00abadfb45ab083cc7aaca9169aab824efaaa2ac27aa427bafa9f8df53a98c50e3a9578f43a9399454a9219e7ba9050f13a835d4b7a7e72ad3a77d2f0ea6efb4ada6e9585ba6abb062a5bbe715a547fd17a52eefeda4ce7f55a49b422ba45ad57fa33d1ad6a33b3f73a309b862a2c412e4a291472fa264a4c8a2421a9da228bd1ea1e0e7dda1537116a13c7f5ea08bd44aa05598a7a0479a879fbca0009fb13b5a9fa82ea49f58456f9f47bbb29e7a808a9e70e56c9e0905099e0448249dcdfd5f9dc9e95c9d6fc8f59d5987ce9cd679fa9cc9eb919cb62c479c172ec79be0d8e19bd87a229afd85b69ab8b7ce9a8478e99a14481b
  | 7, 10 => 0xc0804dacc003e921bf8b44f0be855e35be713df6bdc03678bdb3e450bd8d1813bd27e8bbbd1e4c92bd158983bca54e74bca33401bc97c672bc434c84bc39383cbc2d8309bc1b571dbbe6bb7ebbd0007fbb8024b6bb1d02e4baf3eb10ba963ebeba72233dba4012e6ba26f742ba07fc03b9fe2550b9cdc7a0b9586fefb8bf053ab7f033fdb7d43899b7760c77b74b3e38b74203acb6d677fbb6c4d658b665dce9b511a1d5b43a8cbdb4368c92b3f83c3eb32ec8b4b1928328b17e4e9cb151fdb6b13c39dcb0d55eebb07b80feb01eb719b01037e0afa94676af5c2a1baec04cbbae9f33ceae9abaf8ae8c9dd7ae7dab5fade3b66aadbee75dad78ba00ad4d1a65
  | 7, 11 => 0xd04f4769cfcea77fcfab6502cf14380ccec24d60cea4683ace5e7691ce22c4f4ce1679b9cdffe65ccdf37e53cd974070ccd6c929cc576b08cc42b533cc35c40ccba5222acb54035dcb44a517cb157577cafd6bbdcaf3b50fcaaf1268caae8294ca472c2aca3c7572ca33a57dc927175ac9202378c87e89e0c85a12cdc8261d77c74e1866c74069bcc730abb0c71353fdc60e06e4c5dfd410c5c1d921c5622e4dc54f379bc54ce7a6c54bd80dc5475b0fc51cb283c4cc410ec4421c25c40e18f6c3f5a761c3c4d2fec39557abc34a5386c32c5e84c3210f03c26d7433c2605d6dc25502c8c216fef1c200fca8c18aba8dc1792907c11f18b5c0cd5560c0913df2
  | 7, 12 => 0xe1077c27e0015e6edf033558deee27ecde5fb41fde5f78ecde00f521ddfaecbadde2ecacddba8595ddb835e9ddb3e078dd53a166dd293507dd161bfbdcccb1b4dcc7593ddcad4c27dcaa4c93dc657821dc2d1153dc07c560dbfc72eadbacb6aadbab524fdb8b834bdb399693db0cbae0dab80af6da86b7b4da7de24fda1fed82d9c9a431d9a4faf1d9a2ad71d93dbef1d9042f2cd8e0665fd8d80e0bd8d24cefd8b486f5d8af0c8ed89a3367d878299ed70322bed62ae13dd6046ff9d5fe3bfcd5ca0780d5c7ae39d5bfeeb8d541c232d5067746d4a036c4d3c8b82fd37a265ed3460116d2d8c274d29d4c98d1fce127d1f178f1d1729d00d14559c6d08c09ad
  | 7, 13 => 0xf226975ef2184e9af1ca359af101ad9ef0e60ae7f0cdc61bf050fcfcf002dfd9efea776eefaeab31efa6e514ef860791ef0811efeecf8610ee4d150fee2bd2d8ee0a67aded80b709ed66da21ed559ca8eced04d8ec8750edec60ff4aec2f8c84ebfb57f7ebedbbdfeb734685eae4bbcbeaddbe6feadcbe92eabc4b18ea18acbfe9e711a8e9bd5441e920290ee909a3aee8f85e2ae8e3d4aae8937318e86fb3aee71c54f6e6c6a498e6a3e1f4e64adac5e5e68811e5c8a6d5e5bf0f32e56514f8e4bbaa12e4716d0fe3b8f07de3451700e334c597e27d7739e26f020fe26bf825e2355674e1933521e18661b7e173b94ee16a1d4de15485dbe1470e65e12d3c39
  | 7, 14 => 0xfffb26d5ffbd0a64ff7b92f2ff694a6aff63f199fe6ceccffdb58106fd53b015fcf7cf8afcd77fedfc3620f5fbdf5e92fbb216adfb75c936fb643083fb579f69fa9f5b04fa42ca62fa0265aef9bc3353f978b0ddf9771726f91bc0fbf8e49492f8d00aecf874f9abf85d6e15f7f7cad5f7d55f41f78bea83f76d0a1af7403d5df6dedd7af6d64198f6a2d07af672b767f62e76c6f5013eedf50128d5f48b452bf42f49e8f2efe03bf2bf0bd8f2b3260af2aa8548f2a2b254f26366b0
  | 8, 0 => 0xff694a6afa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597e12d3c39ddba8595d3c8b82fc730abb0c4cc410eb01037e0adbee75dabd1ce00aab824efa93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804e352d75a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e741c4fd582108d6dfb106456270cb26ec3089f33cb
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa0000000055555555000000003333333300000000333300000000000033003300000000000f0f0f0f0000000000ff00ff000000000000ffff
  | 0, 1 => 0xf0f00000f0f000000ff00ff00ff000000ff000000ff00000000ffffffff00000000ffff000000000000ff00ff0000000000f0f0f0f000000000cccccccc
  | 0, 2 => 0x555555555555000055550000555500003333ffffffff0000333333333333000033330000ffff0000333300003333000033330000000000000f0f0f0f0f0f
  | 0, 3 => 0xff000000ff000000f0f0f0f0f0f00000f0f00000f0f00000cccccccccccc0000cccc0000cccc0000cccc000000000000aaaaaaaaaaaa0000aaaa0000aaaa
  | 0, 4 => 0xf000f000f000f0000ffffffffffff0000ffffffff00000000ffff00ffffff0000ffff0000ffff0000ffff0000ff000000ffff000000000000ff00ff00ff00
  | 0, 5 => 0xcccccc00cccccc00cc00cc00cc00cc00aa00aa00aa00aa0055005500550055003333330033333300330033333333330033003300330033000f000f0f0f0f0f
  | 0, 6 => 0xff00ffff00ff0000ff00ff00ffffff00ff00ff00ff00ff00ff00ff00ff000000ff00ff0000000000ff000000ff000000f000f0f0f0f0f000f000f000f000f0
  | 0, 7 => 0x5050f0f05050f0f050505050505050503033333030333330303030333333333030303030303030300ffffff00ffffff00ffff0000ffff0000ff00ffffffffff
  | 0, 8 => 0xf0c0f0c0f0c0f0c0f000f000f000f000c0ccccc0c0ccccc0c0c0c0c0c0c0c0c0a0aaaaa0a0aaaaa0a0a0a0a0a0a0a0a050f050f050f050f0505555505055555
  | 0, 9 => 0xf0f0f0f0fff0fff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0f0f0f000f000f0f0f0f000000000f0f0c0c0f0f0c0c0f0f00000f0f0000
  | 0, 10 => 0xfff0fff0fff0fff0ff00ff00ff00ff00f3f0f3f0f3f0f3f0f0fffff0f0fffff0f0ff0f00f0ff0f00f0f3f3f0f0f3f3f0f0f0f0fffffffff0f0f0f0ff0f0f0f0
  | 0, 11 => 0x151515151515151513131313131313131133113355ff55ff11331133113311331111333311113333111111115555555511111111333333331111111111111111
  | 0, 12 => 0x332233223322332233003300330033003300000033000000323232323232323230303030303030302a2a2a2a2a2a2a2a22222222aaaaaaaa2222222222222222
  | 0, 13 => 0x33333333303030303333333322222222333333330000000033333300333333003333303033333030333322223333222233330000333300003330333033303330
  | 0, 14 => 0x33333333cccccccc3333333377777777333333333f3f3f3f3333333333ff33ff333333333333ffff333333333333333333333333333300003333333333003300
  | 0, 15 => 0x3377337733773377333f333f333f333f3333ffff3333ffff3333cccc3333cccc333377773333777733333f3f33333f3f333333ff333333ff33333333ffffffff
  | 1, 0 => 0x505050505050505044cc44cc44cc44cc4444cccc4444cccc44444444444444443f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c33ff33ff33ff33ff33cc33cc33cc33cc
  | 1, 1 => 0x55555555000000005555550055555500555500005555000055505550555055505544554455445544550055005500550050f050f050f050f05050f0f05050f0f0
  | 1, 2 => 0x555555ff555555ff55555555ffffffff55555555aaaaaaaa5555555555ff55ff555555555555ffff555555555555555555555555555500005555555555005500
  | 1, 3 => 0x575757575757575755ff55ff55ff55ff55aa55aa55aa55aa5577557755775577555f555f555f555f5555ffff5555ffff5555aaaa5555aaaa5555777755557777
  | 1, 4 => 0x8888888800000000888800008888000088008800880088008080808080808080777777777777777766666666666666665f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a
  | 1, 5 => 0xa5a5a5a5a5a5a5a5a0a0a0a0a0a0a0a0a0a0a0a000000000a0a00000a0a00000a000a000a000a00099999999999999998888cccc8888cccc8888888888888888
  | 1, 6 => 0xaa00eeccaa00eeccaa00aaaaaa00aaaaaa00aa00aaaaaaaaaa00aa00aa00aa00aa00aa00aa000000aa00aa0000000000aa000000aa000000a8a8a8a8a8a8a8a8
  | 1, 7 => 0xaaa0aa00aaa0aa00aa88aa88aa88aa88aa88aa88aa00aa00aa88aa00aa88aa00aa80aa80aa80aa80aa55aa55aa55aa55aa22aa22aa22aa22aa0aaa0aaa0aaa0a
  | 1, 8 => 0xaaaa8888aaaa8888aaaa5555aaaa5555aaaa2222aaaa2222aaaa0000aaaa0000aaaa000000000000aaa8aaa8aaa8aaa8aaa0aaa0aaa0aaa0aaa0aaa0aa00aa00
  | 1, 9 => 0xaaaaaaaa0a0a0a0aaaaaaaaa00000000aaaaaaa0aaaaaaa0aaaaaa88aaaaaa88aaaaaa00aaaaaa00aaaaaa00aaaa0000aaaaaa00aa00aa00aaaaa0a0aaaaa0a0
  | 1, 10 => 0xaaaaaaaaaaaa0000aaaaaaaaaaa0aaa0aaaaaaaaaa88aa88aaaaaaaaaa00aa00aaaaaaaaaa000000aaaaaaaaa0a0a0a0aaaaaaaa88888888aaaaaaaa55555555
  | 1, 11 => 0xaaaaaaaaffffffffaaaaaaaafafafafaaaaaaaaaaaffaaffaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0aaaaaaaaaaaa8888
  | 1, 12 => 0xaaffaaaaaaffaaaaaafaaafaaafaaafaaaeeaaeeaaeeaaeeaabbaabbaabbaabbaaafaaafaaafaaafaaaaffffaaaaffffaaaaeeeeaaaaeeeeaaaaaaffaaaaaaff
  | 1, 13 => 0xbbbbbbbb33333333bbbb3333bbbb3333bb33bb33bb33bb33afafafafafafafafafaf0f0fafaf0f0faf0faf0faf0faf0faaffaaffaaffaaffaaffaaffaaaaaaaa
  | 1, 14 => 0xc3c3c3c3c3c3c3c3c0c0ccccc0c0ccccc0c0c0c0f0f0f0f0c0c0c0c0c0c0c0c0c0c0c0c000000000c0c00000c0c00000c000c000c000c000bbbbbbbbbbbbbbbb
  | 1, 15 => 0xcc88cc88cc88cc88cc33cc33cc33cc33cc00cccccc00cccccc00cc00cc00cc00cc00cc0000000000cc000000cc000000c8c8c8c8c8c8c8c8c4c4c4c4c4c4c4c4
  | 2, 0 => 0xcccc0000cccc0000cccc000000000000ccc8ccc8ccc8ccc8ccc0ccc0ccc0ccc0ccc0ccc0ccc0c0c0ccc0ccc0cc00cc00ccc0ccc0c0c0c0c0ccc0ccc000000000
  | 2, 1 => 0xcccccccc00cc00cccccccccc0000cccccccccccc00000000ccccccc0ccccccc0cccccc00cccccc00ccccc0c0ccccc0c0cccc8888cccc8888cccc3333cccc3333
  | 2, 2 => 0xccccccccc000c000cccccccc88888888cccccccc88880000cccccccc88008800cccccccc80808080cccccccc44444444cccccccc33333333cccccccc0c0c0c0c
  | 2, 3 => 0xcccccccccccc0000ccccccccccc0ccc0cccccccccc88cc88cccccccccc00cc00cccccccccc000000ccccccccc8c8c8c8ccccccccc0c0c0c0ccccccccc0c00000
  | 2, 4 => 0xccccccccddddddddcccccccccfcfcfcfccccccccccffccffccccccccccccffffcccccccccccccccccccccccccccccc00ccccccccccccc0c0cccccccccccc8888
  | 2, 5 => 0xccffccccccffcccccccfcccfcccfcccfccccffffccccffffccccccccffffffffccccccccffffccccccccccccffccffccccccccccfcfcfcfccccccccceeeeeeee
  | 2, 6 => 0xdddddddd55555555ddddccccddddccccd5d5d5d5d5d5d5d5d0d0d0d0d0d0d0d0cfcfcfcfcfcfcfcfcfcfcccccfcfcccccececececececececcffccffccffccff
  | 2, 7 => 0xeaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaaeaeaaaaaeaeaaaaaeac0eac0eac0eac0eaaaeaaaeaaaeaaaea00ea00ea00ea00e0e0e0e0e0e0e0e0dddddddddddddddd
  | 2, 8 => 0xeecccccceecccccceeaaeeaaeeaaeeaaeeaaeeaaaaaaaaaaee00ee00ee00ee00ee00ee00aa00aa00ececececececececececccccececcccceccceccceccceccc
  | 2, 9 => 0xeeeeaaaaaaaaaaaaeeee0000eeee0000eecceecceecceecceecceecceac0eac0eecceecccccccccceecceeccaa88aa88eecceeccaa00aa00eecceecc00000000
  | 2, 10 => 0xeeeeeeee00000000eeeeeecceeeeeecceeeeeeccaaaaaa00eeeecccceeeecccceeeecccccccccccceeeeccccaaaa0000eeeecccc00000000eeeeaaaaeeeeaaaa
  | 2, 11 => 0xf000f0f0f000f0f0f000f000f000f000f000f00000000000f0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeeeaeaeaeaeeeeeeeecccccccceeeeeeeeaaaaaaaa
  | 2, 12 => 0xf0f00000f0f00000f0f0000000000000f0e0f0e0f0e0f0e0f0c0f0c0f0c0f0c0f0c0f0c0f000f000f0c0c0c0f0c0c0c0f0a0f0a0f0a0f0a0f00ff00ff00ff00f
  | 2, 13 => 0xf0f0f0c0f0f0f0c0f0f0f000f0f0f000f0f0e0e0f0f0e0e0f0f0c0c0f0f0c0c0f0f0c0c0f0f00000f0f0a0a0f0f0a0a0f0f00f0ff0f00f0ff0f000f0f0f000f0
  | 2, 14 => 0xf0f0f0f0f0a0f0a0f0f0f0f0f000f000f0f0f0f0f0000000f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f050505050f0f0f0f00f0f0f0ff0f0f0f000000000
  | 2, 15 => 0xf0f0f0f0f0fff0fff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f0f0f0f0c0c0f0f0f0f0f0f0a0a0f0f0f0f0f0f00000f0f0f0f0f0c0f0c0
  | 3, 0 => 0xf0fff0fff0fff0fff0fff0f0f0fff0f0f0f3f0f3f0f3f0f3f0f0fffff0f0fffff0f0fff0f0f0fff0f0f0f3f3f0f0f3f3f0f0f0f0fffffffff0f0f0f0fafafafa
  | 3, 1 => 0xf5f5f5f5f5f5f5f5f5f55555f5f55555f3f3f3f3f3f3f3f3f3f3f3f3f0f0f0f0f3f3f3f333333333f3f33333f3f33333f333f333f333f333f2f2f2f2f2f2f2f2
  | 3, 2 => 0xfaaafaaafaaafaaafaaaaaaafaaaaaaafa00fa00fa00fa00fa00aa00fa00aa00fa000000fa000000f8f8f8f8f8f8f8f8f8f8f0f0f8f8f0f0f8f0f8f0f8f0f8f0
  | 3, 3 => 0xfafaaaaafafaaaaafafaaaaaaaaaaaaafafa0000fafa0000faf0faf0faf0faf0faf0faf0f0f0f0f0faf0f0f0faf0f0f0faf0eac0faf0eac0faf0aa00faf0aa00
  | 3, 4 => 0xfafafafafafafafafafafafaf0f0f0f0fafafafaaaaaaaaafafafafa00000000fafafaf0fafafaf0fafaf0f0fafaf0f0fafaf0f0f0f0f0f0fafaeaeafafaeaea
  | 3, 5 => 0xfcfcccccccccccccfcfccccc00000000fcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0fcccfcccfcccfcccfcccccccfcccccccfc00fc00fc00fc00
  | 3, 6 => 0xfcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcccccccccfcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0fcfcccccfcfcccccfcfcccccf0f00000
  | 3, 7 => 0xff00aa00ff00aa00ff00aa00aa00aa00ff0000ffff0000ffff000000ff000000ff00000000000000fefefefefefefefefefeccccfefeccccfe00fe00fe00fe00
  | 3, 8 => 0xff00ff00cc00cc00ff00ff00aa00aa00ff00ff0033003300ff00ff0000ff00ffff00ff0000000000ff00f000ff00f000ff00ee00ff00ee00ff00cc00ff00cc00
  | 3, 9 => 0xff00ff00ff00ff00ff00ff00ff00f000ff00ff00ff00cc00ff00ff00ff00aa00ff00ff00ff000000ff00ff00fa00fa00ff00ff00fa000000ff00ff00f000f000
  | 3, 10 => 0xff33ff33ff33ff33ff33ff3333333333ff333333ff333333ff0fff0fff0fff0fff0fff0f0f0f0f0fff00ffffff00ffffff00ff00ffffffffff00ff00ff00ffff
  | 3, 11 => 0xffaaff00ffaaff00ffaaff00ff00ff00ffaaaaaaffaaaaaaffaaaaaaaaaaaaaaffaa0000ffaa0000ffa0ffa0ffa0ffa0ff88ff88ff88ff88ff55ff55ff55ff55
  | 3, 12 => 0xffcccccc00000000ffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ffaaffaaffaaffaaffaaffaaff00ff00ffaaffaaaaaaaaaaffaaffaa00000000
  | 3, 13 => 0xffccffccccccccccffccffcc00000000ffccff00ffccff00ffccff00ff00ff00ffcceeccffcceeccffccccccffccccccffccccccff000000ffcccccccccccccc
  | 3, 14 => 0xfff0f0f0f0f0f0f0fff0ccc0fff0ccc0fff0ccc0f0f0c0c0fff00000fff00000ffeeffeeffeeffeeffeeccccffeeccccffccffccffccffccffccffccff00ff00
  | 3, 15 => 0xfff0fff0fff00000fff0fff0ff00ff00fff0fff0faf0faf0fff0fff0f0f0f0f0fff0fff000000000fff0ff00fff0ff00fff0ff00ff00ff00fff0f0f0fff0f0f0
  | 4, 0 => 0xffff000033330000ffff00000000ffffffff000000000000fffcfffcfffcfffcfffcccccfffcccccfffafffafffafffafff0fff0fff0fff0fff0fff0fff0f0f0
  | 4, 1 => 0xffff0000ffcc0000ffff0000ffaa0000ffff0000ff000000ffff0000fafa0000ffff0000fa000000ffff0000f0f00000ffff0000cccc0000ffff0000aaaa0000
  | 4, 2 => 0xffff0f0fffff0f0fffff0f0f0f0f0f0fffff00ffffff00ffffff00ff00ff00ffffff0000ffffffffffff0000ffff00ffffff0000ffff0000ffff0000fff00000
  | 4, 3 => 0xffff7777ffff7777ffff5555ffff5555ffff555555555555ffff3333ffffffffffff3333ffff3333ffff3333ffff0000ffff333333333333ffff333300000000
  | 4, 4 => 0xffffaaaafafaaaaaffffaaaaaaaaaaaaffffaaaa00000000ffffaa00ffffaa00ffffaa00ffff0000ffffaa00aa00aa00ffffa0a0ffffa0a0ffff8888ffff8888
  | 4, 5 => 0xffffccc0ffffccc0ffffccc0ffff0000ffffcc00ffffcc00ffffcc00ffff0000ffffc0c0ffffc0c0ffffc0c0ffff0000ffffaaaaffffaaaaffffaaaaffff0000
  | 4, 6 => 0xffffccccff00cc00ffffccccfcfcccccffffccccf0f0c0c0ffffcccceeeeccccffffccccccccccccffffccccaaaa8888ffffcccc33330000ffffcccc00000000
  | 4, 7 => 0xffffeecc00000000ffffccccffffffffffffccccffffccccffffccccffffcc00ffffccccffffc0c0ffffccccffff8888ffffccccffff0000ffffccccffcccccc
  | 4, 8 => 0xfffff0f0f0f0f0f0fffff0f000000000fffff000fffff000ffffeeeeffffeeeeffffeeeeaaaaaaaaffffeeee00000000ffffeeccffffeeccffffeeccaa00aa00
  | 4, 9 => 0xffffff00ffff0000ffffff00ff00ff00ffffff0000000000fffffcfcfffffcfcfffffafafffffafafffff0f0fffff0f0fffff0f0ffff0000fffff0f0fafaf0f0
  | 4, 10 => 0xfffffff0fffffff0fffffff0ffff0000fffffff0f0f0f0f0fffffff000000000ffffffccffffffccffffffcc00000000ffffffaaffffffaaffffff00ffffff00
  | 4, 11 => 0xffffffff3333ffffffffffff33333333ffffffff33330000ffffffff33003300ffffffff0f0f0f0fffffffff00ff00ffffffffff0000ffffffffffff00000000
  | 4, 12 => 0xffffffffaaaaaaaaffffffffaaaa0000ffffffffaa00aa00ffffffffaa000000ffffffffa0a0a0a0ffffffff88888888ffffffff55555555ffffffff33ff33ff
  | 4, 13 => 0xfffffffff0f00000fffffffff000f000fffffffff0000000ffffffffeeeeeeeeffffffffccccccccffffffffcccc0000ffffffffcc00cc00ffffffffc0c0c0c0
  | 4, 14 => 0xffffffffff00ff00ffffffffff000000fffffffffcfcfcfcfffffffffafafafafffffffffafa0000fffffffffa00fa00fffffffffa000000fffffffff0f0f0f0
  | 4, 15 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffaaaaffffffffffff0000fffffffffff0fff0ffffffffffccffccffffffffffaaffaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x8fe1173d9c496211701994935e95f4db4962116a13c4962116510449621158d434
  | 5, 0, 0 => 0x242845cf5f4c7500258845f05f54350027b93a265f52350023f845cf5f4b450025891e3973cdb500258845cf5f45d500258845cf6694d5002588b1f05f4db500230845cb5f4db500258845cf48caf5002588459c534355002588b9cf5f4db500258845cf48ca05002117117d48cdb500258845cf67d0450025873d9c534235
  | 5, 0, 1 => 0x230845cd5f4db500258845a83d0b4500258845cf5f549500264845cf5f54d500258845cf5b158500232845cf5f4ce50025884601651235002588457d36c80500258845cf5f55550021173d7d5240c50025873d7d48cc6500258845cf5f4a2500237845c35f4db5002588456048cdb500258845cf5f4aa5002588a9cf6d8db5
  | 5, 0, 2 => 0x258845cf66523500265845cf5f548500258845cf58d585002586f57d48cdb50024d8e5cf5f4db500258845cf534415962568f5cf5f4db60025873d7d36c7c500258845cf5244d500258845cf671495002588452336c56500258845cf6894d59621172d7d40cdb60025890e1173d6c50025873d7d48c99596231845cf5f4db6
  | 5, 0, 3 => 0x2588455e410b450021173d9c5340c50021173d7d48c9550027b889cf5f52350020d70d7648cdb500258845cf5f4b7500258929cf6c0db5002588455e410c159621173d7d5247260025873d6948cdb50021173d7d36c77500230845cf5f4d8500258845643f0be50025893a395f4db5001cf5f52336c255002585f52336c395
  | 5, 0, 4 => 0x258845cf6414d5002589021173d7d50025884595410db50020572d7d47cdb50020d70d7d434db5002588a9cf5f55850020d70d7d470db59ee588bdcf5f4db69624f8e5cf5f4db60023f845cf5f4db500258845cf6714d50025888dcf67123500258845cf5915850020572d7948cdb59da589423d5f4db60024f8c1cf5f4db5
  | 5, 0, 5 => 0x9621173d9c5347269621173d7d444db600258845cf6714b500258845f573cdb5002115f52336c375002588457d5243550021173d7d444db500230845cf5f4d750025873d7d5242350020673d7d48cdb500258845643f0b450020572d7d434db5002588457d3f8db500258845cf3dcdb59621173d7d534ed6002588f61173d995
  | 5, 0, 6 => 0x2588e5cf6c8db50025873d2336c535962117ed9548cdb600252845c05f4db5002588e5ec5f4db500258845c05b0b459620b73d7d48cdb60024d6f17d434db59c61173d7d48cdb600242845cf5b0db500258845cf36c8250021173d7d48cd0500258845cf6714050025884564510db5962117257d48cdb600258845cf5f54c5
  | 5, 0, 7 => 0x258845b83d0db50021173d2336c505002588457d48c9d59621172d7d410db600258845cf5f54a59621173d7d36c7c60025873d7d420db500258845cf68d5650026588dcf5f523500258845cf5ad58500258845cf6705c5002588457d48cba50025873d7d2dc23500258845c15b0db500264891cf5f523500258845cf6dd3c5
  | 5, 0, 8 => 0x21173d7148cdb500258845cf671485002589061173d9c500258941e95f4db500258845e45f5585
  | 6, 0, 0 => 0x258845cf69d7d53580096233845cf36c4d600258845cf6dd6c36d8009c246845cf48cdb600267845cf5f4ce1c9800961f15f4fc36c23600258845cf5f523301a58845cf5f5232f8727002588a5cf5f4c41c9800961cf5f50d2d0236002115f52336c35031800962117017d48cb460025873d7d3f4db08d8009621173d232d04160023d845cf5b0db0318009621173da7434ae6
  | 6, 0, 1 => 0x258845cf5892336d8009de1170d7d48cdb60021173d7d36c781b58009621173d6548cdb600258845cf48cd71358009621173db15f4926962118055e48cdb135c009624e6f17d48cdb600258845cf5f523305800962115f50d2d0356002588f5cf5f49208d8009621173d7d560f3600258845cf48cea36da58936116f17d48cdb70026b845cf5f558435800962117c5c05f4db6
  | 6, 0, 2 => 0x258845cf67d7d4358009ee4e8157d48cdb600258845cf5f52339d800961cf5f52336c226002588f6115f4920d58009624f8f5cf5f4db6002588861173da748d800962117a9cf36c4d600258845cf670b41c980096230845cf5f492600258845cf5f4db1b98009621173d3448cdb6002588f6117f1cf36d8009621173d7d48ce560021173d7d534db0318009621173d7d36c116
  | 6, 0, 3 => 0x21173d7d48cb403180096239845cf5f49260021173d0d36c4d03180096226845cf5f47260021173d7d36c78031800962117b17d434db600258845cf6452336da58845cf5e52336c72700258845f073d7d561800961cf5f52327823600258941bc5f5232d1800962118055e434db600258845cf2d072135800845cf5912336c0c69da588f61173d7d36dc009622973da248cc46
  | 6, 0, 4 => 0x9621173d7d48cb428dc00845cf5f52c36c0c600258845c15f52336d800962117c5643f0db6002588457d48c9e0d5800962117ddcf48cdb696211801cb5f52336dc00962505f52336c3a600258845cf5f52317d800962115f5233a42d600258845cf6b97d36d800961cf69d232b823600258845cf5c92336d8009621173d7d53d2369621173d7d464db1c9c00961cf5f52336c236
  | 6, 0, 5 => 0x258845cf48cdb225a5891e1173d2336c72700258845cf5f5584598009621173d7d4f5236002589061173d7d2d18009621173d7d4c4db6002588457d48cdb0d580096211805c848cdb60021178d7d48cb4031800962118055e48cc160021173d7d48c8a0318009623d845cf5b0db600258845cf48c9e2258009621173d7d48ce46002589420d5f52336d8009621173d7d248726
  | 6, 0, 6 => 0x9621173d7d47cdb1c9e76962117a9cf5f4db700258835cf48cdb1358009621173d7d48c43600258845df5f5232d1800961cf5f4f636c23600258845cf6c90d36d8009621173d7d520b4600258845cf5f53e435800845cf5f55436c0c6002585f5232d03508da588f61173d7d36c72700258845cf5f52536d8009621e73d7d48c8d600258845f15f4fc2d18009621169d232b8356
  | 6, 0, 7 => 0x261845cf5f52323da58845cf5d92336c72796233845cf5f4db1c9c00962015792336c23600258845cf689232498009621173d7d534db60025888dcf5f52336d800961cf67d7d48c2360021173d7d36c6d031a58845cf5f52336c9f70027b89a0573d7d48d8009621172d7d36c72600258845cf5f53236d800962117317d48cdb600258845cf5f54d2798009621773d2336c486
  | 6, 0, 8 => 0x9623d845cf5f4db1f5c008457d48ce90d40c6002588d61173d7d36d8009621173d7d36c78600258845cf5f4d41c98009621167d7d48c35600258845cf6710d36d800962115a12336c35600258845cf5f50d3a5800962117697d48cb4600258845cf5912336d80073d2336c4d08c0c600258845cf470db1358009621173d7d560a860027b815cf5f523249800961cf5f54d2d0236
  | 6, 0, 9 => 0x2588a9cf5f52336d8009623d845cf5f4cc60024e8457d48cdb0318009621173d7d4b0db6002588f61173d7d2f98009621173d7d36c7660021148cdb13435031a58845ff73d7d48cdb7962117a9cf5f4db1c9c00962115f54d2d03569621173d7d48cb4199e58845cf5f52336c67700258845cf5f5232d1a588f61b73d7d36c72700258845cf434db135a58845cf5f52335c727
  | 6, 0, 10 => 0x25894e117017d36d8009621173d233044d600258845cf5ed2336d8009622873d7d48cc4600258831cf5f52336d8009621173d7d51cdb60022973d7d48cc40318009621173d9c48cc1600258845cf5b52336d8009621178d7d48cb4600258845ce5f52336d8009621173d7d48c8a600258845cf5f4920498009ee0572d7d48cdb600230845cf70d7d36d8009621173daa3d0db6
  | 6, 0, 11 => 0x2588457d434920d58009621173d7d48c8c600258845cf5f4db1b5800845cf5f52337c07600258845cf6617d48d8009621173d7d48cd6600258845fc73d0d36d8009621a845cf5f4db600258845cf5f5233a18009621173d6c56cdb600277845c348cdb135a7b9621173d7d410db70025873d7d4349208d8009621173d9b48cdb600258845cf48cdb0c58009621173d7d550db6
  | 6, 0, 12 => 0x258845cf48cdb155a58835cf5f52336c7270025873d2336c4d08d800962117c57d510db60021173d232d04d0318009621173d7d3841b600258845cf48cdb2218009621173d7d3c060600258835c35f52336d800961cf6712336c2360021173d9c48cb4031800845cf5f4db06c0c6002588f61173d7936d8009621173dbe5f52360025884601579232d1800961cf5f5233a4236
  | 6, 0, 13 => 0x258845cf5f52316980098a1173d7d434db600258845cf5dd2336d8009621173c921c84d6002588459c48cdb0d5800845cf4b0db1340c600226845cf5f523031a588e61173dc35f4db7002588457d48ce90d5a58845cf6312336c7279621173d7d48cdb1a1e588f61173d7d36c0570021173d8148cdb0258009621173d7d434bd600258845cf5f5233158009621173d7947cdb6
  | 6, 0, 14 => 0x258891cf5f523311a588f61173d7d36c2c70025893a115f52336d800962115f52336c3660021173d7d48c920318009621173d6c434db6002679621173d7d535a58845cf5f51c36c727002588e61173d7d561800962478f61173cdb6002585f4db0d42306d8009de117f1c348cdb600258845cf4c4db1358009621148cdb13435600258845fe5792336d800962506f17d48c926
  | 6, 0, 15 => 0x258845cf5f4db1cd800962478ce1173cdb6000009621173d7d5254009621175d7d36c66600258845cf6714d36d8009621173d3236c4d600258845cf5f55b2f9800845cf5f50436c0c600258845cf6692336d80099e1173d7d48cce69621173d7d434db1c9c009621172d7d48cb3600258845cf5f5581c98009621173d7948cd76002588a5cf5f523311800962115f5232788a6
  | 6, 1, 0 => 0x21173d7d4a0db0318009621173d7d54cdb69621173d7d48cc11c9c009621173d7d36c1560021173d233d4db0318009de115f52336c386002588e20d73d7d36d800962115f50f36c3560021173d7d458db03180096216845cf48cdb60021172d7d48cdb0318009623d845cf5d8db6002585f5232483508d8009621173d4d36c4d600258845f15f4fc249800961fc73d2336c236
  | 6, 1, 1 => 0x25873d7d2d02306d8009621173d232d04d60026b845cf5f50d36d8009ee30845cf5f4db6002588458748cdb0c180096244845cf5b0db6002588f61173d7d35d8009624a829cf48cdb600258845cf36c781358009624e8457d48cc9600258845cf671232d18009621173d7d36c1b60021373d7d48cdb02d800962117f12336c35600258845cf5f4f8249a58845cf5f52336c6a7
  | 6, 1, 2 => 0x9621173d7d48cdb1f9c009621178d232d04d600258845cf5f55b28d8009621173d232284d600258845cf5f50d2f9800961cf5b12336c23600258845cf4b0db1358009621178d9c48cb4600258845dc73d7d48d80096226845cf5f523600258845e55f4fc36d8009621173d7d448db60021173d7d48cd40318009621173d7d47cd769621173d7d434db1f5c0096222845cf5f5236
  | 6, 1, 3 => 0x258845cf6ad0d36d800962115b12336c3560027b815cf5f4db1c9800815cf5f52336c00600258846016552336d8009621173d5436c4d600258845cf5f4db1158009621173d7d36c1460021173d7d4a8db0318009621173d7d48c92600258845cf5f5232f18009621173da236c7269623d845cf5f4db285c00962438c21173d7d6002588f57d41cdb0d58009623d845cf608db6
  | 6, 1, 4 => 0x258845cf5f49e2198009621173cdb1b44d600258845fc73d232d18009624a8f5cf59cdb600258845cf5f50d1858009621173d7d32c7269623d845cf5b0db1c9c00845cf5f50d36c05600258845cf5f50436d8009621173d7d4fc7269621173d7d48cdb1c5c009623973d7d41cdb69623d845cf5f4db1a5c009622473d7d48cb1698258845cf5f52336de58845cf5f52335c927
  | 6, 1, 5 => 0x258845cf5f4db1bd8009621173d7d4a0db6002588be1173d7d36d8009621173d79434db600258845cf5f4db2198009623d835cf5f4db600258845cf48cf536d8009621173d7d52cdb6002428f61173d7d36d8009621173d7d458db600258845cb5f52336d8009620572d7d48cdb60025873d7d5610d08d80096239845cf5acdb600258845cf5d52336d800962117f5cf48cdb6
  | 6, 1, 6 => 0x258845cf5f52326d800962118055e48c926002588457d48ce92d1800961cf5f52d36c1b6002588f5cf5f5072d18009621173d67410db6002588457d5610d0d5a58845cf5f50d36c0579621173d7d534db1c9c009621173da83d0db600258845233a44d0d58009c21173d70464db6002588da1173d7d36d8009623d73d7d36c1b6002588e5cf5f50636d8009621073d7d48cdb6
  | 6, 1, 7 => 0x2588721173d7d36d8009621173d7d490db600258846015790436d80096247845cf434db60021173db15f4db0318009620d73d7648cdb600258845cf5b1232d18009624e8452336c4d60021173d232484d031a58845cf5912336c72700258845cf68d2332d8009624a845cf67d2360023d73d7d36c230318009621173d7d450b4600258845cf5f523351800961cf5f5232f8236
  | 6, 1, 8 => 0x23d8457d36c350318009623d845c05f4b4600258845cf5f51b36d8009621173d7d4a8db6002588ca1173d7d36d8008c21173d7d36c0c600258845f05f4fb36da58845cf5f5232d0727002588457d48cbe0d580099e1173d233384d600258845cf5f4a81618009621173d7d48cca6002708f61173d7036d8009621173d7f48cdb6002588a5cf48cc413580094a1173d7d48cdb6
  | 6, 1, 9 => 0x25873db73d0db08d8009623d799cf5f4db600258845cf641232d18009621173d7d48c6260025883dcf5f52336d8009621173d7d498db600258845cf5d91c36da58845cf5f52c36c72700258845cf5f52338d800845cf5f55848c0c600258845cf5f5233558009621173da248cce69621173d8b5f52336dc009621173d7d560f4600258845b85f52336d8009621173d7d48cbb6
  | 6, 1, 10 => 0x2589321173d6c36d800961cf5f50736c12600258845cf36c4d06d8009621173d7d534be69621173d7d550db1c9c009621173d6f48cdb60025873d7948cdb08d800962506f17d36c726002588f61173d7d3058009b61173d7d48cdb600258845cf58d0d36d8009621173d76434db600258845cf5f4db0bd8009621173d7d500db600258845cf69d233058008e61173d7d36c0c6
  | 6, 1, 11 => 0x258845cf5f4db1d5a58845cf5f5232d07d700258845cf591232f98009621173d7d434d7600258845cf5f4db0ad800962116dcf436c35600258845cf6817d48d8009ae1173d0d36c4d600258845cf5f54d295800845cf5f4db1c80c60025873d7d464db08d8009de3d845c35f4db600266845cf5f523339800845cf5f55b2a00c60025886dcf5f4db08d8009ae1173d7d36c786
  | 6, 1, 12 => 0x2588f5cf5f4db08d8009de1170d7648cdb60023d845cf5f4b40318009621173d7d48c8b600264845cf5f52336d8009624773d2336c23600258845cf67123249a5e845cf5f52336c6d7002588457d464db0d58009621173db05f4db60025886e115f4db0d5a58845cf5f5233b4b470025889a1173d23135a588661173d7d48cdb7002588457948cdb0d58009621173d8a5f4db6
  | 6, 1, 13 => 0x258845cf6597d48d8009621173d7d1e061600258845cf410db13580096230845cf5f4db600258845cf5f537435800962478452336c3560021173da248cdb031800961cf5f51f36c236002588f6117057d36d8009621173d7d56d16600258845cf6c57d36d800961cf5f49208c1b69621173d7d48cc51c9c009617d36c720d423600258845cf48c921358009621173d7d48ce66
  | 6, 1, 14 => 0x258845cf6c4f436d800962115f51f36c3560021173d7d4fd230318009621173db736c8360025873d7648cdb08d8009623373d7d36c23600258845cf5f523101800962117c57d36c8169624e8457d48cdb1c9c00962117a9cf588db600258845cf5f55848d800962506f17d48ccb600258845cf67d7048da58845cf5f50d36c697002588f6115f4db0d5a58845cf64d7d48cdb7
  | 6, 1, 15 => 0x258845cf4ccdb1118009621173d7d27872600258845cf5e5232d18009621173d9c48cae6002588e61173d7d36d80096239815cf5f4db600258845cf458db1358009621173db73d0b4600270845cf48cdb1458009620d73d7d470db6002588b1cf5f50d36d8009622973d7d48c9a600258845cb48cdb135800845cf5f52332c0c600258929cf59d0d36d8009621173d8348cdb6
  | 6, 2, 0 => 0x2588458648cdb0d5a58845cf5f5232d005700258845cf6c59f5f5800961ea73d7d36c2360021173d7d48cce019800962117f1cf48c92600258845cf5f4db1c98009621173d7d464b469621173d7d48cdb1fdc009621173d7d56ca8600258835cf5f50d36d8009621b845cf5f4b46002588457648cdb0d5800962338457d36c35600258845cf5b0fc36d800961cf5f52335c236
  | 6, 2, 1 => 0x9621173d7d36c7206de58845cf5f5233bcdb700258845cf5f51a36d8009621173d7d484db69621173d7d4b0db015c009623d845cf590db6002588457d48cd70d5a769c21173d7d48cdb70025873d7d2d07208d8009624d6f17d48cdb600258845cf48cd41358009621173d7d524b4600258845cf5f4db1c1800961cf59d2336c0f600258845cf69cae1c9800845cf5f4db0480c6
  | 6, 2, 2 => 0x277835c35f52336d8009c21173d70434db600258845fe5f5232d18009621179dcf5f4db6002588f5cf5f507249800845cf5f5233780c600258845cf5e12336d800962115f4b41c8356002588f61173d7d2d18009621173d7d48c91600258845cf5f52f36d800962117a97d36c356001cf5f50d36c23031800962117797d48cdb60025891e1173d232d1a58845cf671232d0727
  | 6, 2, 3 => 0x27b815cf5f52336d8009ba1173d7048cdb6002588f61173d6d36d8009623d845e35f4b4600258845cf68d2336d8009623d845cf5f48a697a58845cf5f52336dc009621173d6c48c92600258845cf6892336d8008457d434db0d40c60023e845cf5f4db0318009621d845cf5f523696226845cf5f5231c9c009621173d7d47cb46002588457d48cdb0d18009621173d7d50d0d6
  | 6, 2, 4 => 0x258845cf5f5233098009621173d7d48ccb6002678961173d7d48d8009624a73d9d48cdb600269845cf5f50d36d8009621173d7d4d892600277845c35f51c36d8009621173d7d4fd23600258845cf620db1c98009621173d7d2e472600258845cf5d9232d1800962118055e36c726002588ce1173d7d2d18009623d845cf5ecdb600258845cf5f4ed36d8009621173d9f5f4726
  | 6, 2, 5 => 0x2588357d48cdb0d5800962117a9cf5f4b460025873d7d48cb608d800962508e5cf5f4db60025890e1173d7d48d8009621173d7d56cc7600277845c35f50d36da58845cf5f50436c727002506f17d48cdb0318009624a59d2336c3569621173d7d36c7d06dc00845cf36c721340c600258845cf6e57d36d8009621173d7d36c5c60025886e1173d7d3158009621173d7d434c16
  | 6, 2, 6 => 0x258845cf5f52334d8009621173d2336c4160021173d7048cdb0098009620e73d7d48cdb6002588f5cf36c4d08d8009621173d7d36ca969621173d7d458db1c9c009621173d7d36c3d60025873d7d470db08d800962117357d48cdb69621172d7d48cdb1c9c009621173d6b48cdb69624d8f61173d7d36dc009621173d5f48cdb696211759cf5f52336dc009621173d7d36c126
  | 6, 2, 7 => 0x258845cf5915b36d8009623d844db13435600258845cf5f523379800961cf5f523310166002588c21173cdb1358005f52336c3508c0c6002588457d470db0d5800845c35f52336c016002117c57d3f0db0318009621173d7d53d0d69621173d7d48cdb011c00961cf5f50d36c236002588f6115f4e90d58009c1cf5c12336c2360021173d7d434b40318009621173db136c4d6
  | 6, 2, 8 => 0x258845cf5f50e36d8009623d8a5cf5f4c4600258929cf59d232d18009623d73d7d36c7d600258845cf48cdb149800962117a5cf5f4db6002588457d434db0d58009c2115c12336c356002588fa1173d7d36d8009624e8f6115f4db60023d845cf5f4920318009621173d5848c4d69621173d7d48cb41a5e588460773d7d48cdb79621173d7d48cd41c9c009624e91e1148cdb6
  | 6, 2, 9 => 0x21173d7d48c9e031800962506f17d48cdb60025893a338457d36d8009621173cdb1c84d60025873d7d48ce20618009620d73d7d48cb4600258845cf56ca813580096211755cf5f4db60027770d7d48cdb08d8009621173d9c36c72600258845cf5f5232cd8009621173d7d3a47260025886dcf5f4db04980099e3d845cf5f4ce60025873d7d48cc108d80096239845cf36c4d6
  | 6, 2, 10 => 0x2588f61173d9c2d18009621173d7d48ce160027b73d7d48cdb099800845cf69d232b80c6002588457d48ce50d58009621173d7d534c4600258845cf5e5232498009621173da05b12369621173d7d48cdb0a9c00845cf5f52336c0c600258845cf6895b48d8009621173db73d092600258845cf671232ad80096e1173d2336c4a600258845cf5f4db069800962115f523304356
  | 6, 2, 11 => 0x25a8457d48cdb0cd8009623d845cf2d04d69621173d7d48cdb28dc009621173d7d534a8699e1173d7d48cce249c009621173d7d464926002588457d48ce70d5a588a5cf5f523310927001cf5f5232d0230318009621173d9e5f523600258845cf5f51c2d18009621b845cf5f492600258845cf5f54548d8009621173daf5f4db600258845cf5910d36d8009621173d7d36c856
  | 6, 2, 12 => 0x258845cf5f523375800962117c57d3f0db6002588f626845cf5f5800961cf5f4921c823600258845cf5f50d2d18009c21173d7048cb46001cf5f52c36c2303180096241845cf5f4db6002589121173d7d31d8009621173d7d48c9060025891e26845cf48d8009621173d2336c4c600258845cf3d0db0ed8009621173d7d3f4db600258845cf5f55136d80000258845cf6714d5
  | 6, 2, 13 => 0x258845cf5790436d8009621173d7d4348a600258845fc73cdb1c98009ee0573d2336c4d600258845cb5e52336d8009622a73d7d434db600258845c85f5232d1a58845cf5f52336c3c70025891e1173d2324980096218845cf5f4db600258845cf5f54836d8009621173db15b0db600258845e45f52336d8009617d48cdb0d4236002115f5232d0350318009623d73d6c36c236
  | 6, 2, 14 => 0x258845cf5f4db04d8009621173d2332c4d600258845cf48cea2d18009623d8456c36c3560024d845cf5f50d36da58845cf6c57d36c72700258845cf5f4f836d80096230845cf5b0db600258845cf4fd23135a58845fb73d6748cdb7002588457d248720d58009621173d8c36c6d600258845e35f50d2d18008457d4b0db0d40c6002588f60973d7d36d8009623d845cf5f4926
  | 6, 2, 15 => 0x258845cf671232c9a5d9621173d7d48cdb70025873d7d534db08d800845cf5f54d2d00c600277845c35f5232d180096229845cf6892360021173d7d4acdb031a588c21173d7d36c727002118055e48cdb031a58845cf5f52336c6b700258845cf69d0436d8009623389a1173d7d600258845cf5f51f249800845cf6012336c0c60021173d9f5f5230318009623d73d7d538db6
  | 6, 3, 0 => 0x25873d6448cdb08da58845d75f52336c667002588f61172d7d36da729621173d7d48cdb700258845cf69d232858009621173db63ccdb6002588457d48cdb0818009621173d7d48c9e600258845cf36c4d0498009621173d7d558cb600258845cf5d92324980096233845cf5f492600258845cf67123339a58845cf5f52336c6479621173d7d561231c9c009621173d8548cdb6
  | 6, 3, 1 => 0x258845cf6397d48d800961cf5f4db1e0236002588457d534db0d5a58845cf5f52336c5e79621173d7d48cdb199c00962118052336c57600258845cf5f52336d8009621173d6c36c7269621173d7d48cdb1cdc00962116a17d48cb4696239845cf5f4db1c9c00961cf5f52336c24600258845cf69d23321800962117512336c4660025893a0d5f52336d8009621173d7d525236
  | 6, 3, 2 => 0x2588f61173d7d3518009621273d7d48cdb6002588457d434e90d5a5c9621173d7d48cdb7002588456448cdb0d58009ae30845cf5f4db600258845ea73d7d249800961cf5f5232d023600258845e35f523279800961cf434db1342369621173d7d48cdb00dc009621173d7d534b1600258845e873d7d36d8009621172d7d47cdb600258845cf69d232b98009624a73d2336c546
  | 6, 3, 3 => 0x258845cf48cb4225a58845cb5f52336c92700258845cf5f4f636d8009621173d7d504db6002588457d48cb40d580096229821cf5f52360025878d7d48cb408d800961cf5f523228236002588450d36c4d0d58009623d845cf5b0b4600258845cf48cdb041800962115f4db1e035600258845cf5f50d169800961cf5f52c36c2360021173d7d4b0b40318009624f6f17d48cdb6
  | 6, 3, 4 => 0x267845cf5f50d3398009621173d7d48cc9600258845cf5f5233618009621b73d7d36c696002588a5cf5f50d311800962115f52c36c3560025873d7d550db08d800962117c9cf5f4db69623d845cf5f4b41c9c009621172d7d48cd7600258845cf5f50036d8009621180dcf5f4db600258845cf5f55a48d80094a3d845cf5f4db60025893a115f50d36d800845cf5f50d2480c6
  | 6, 3, 5 => 0x21173d9c48cdb0318009621173d7d4acdb600258845cf6212336d8009621173d7d48cb9600258846015792336d800962506f12336c4d69621173d7d48cdb051c00845cf5f5233a40c69621173da248cdb1c9e588460172d7d48cdb700258845cf6012336d8009621173d9f5f523600258845cf5f5232fd8009621173d6848cdb600258845cf5d923351800962115f523228356
  | 6, 3, 6 => 0x25873d7d3842306d8009621173d7d2f872600258845cf5f523251a58845cf5f53f48c72700258845cf5f4db16d8009623d845cf5bcdb600258845cf5f52333d80073d7d36c2306c0c60021173d2336c4d031a5895a1173d7d48cdb700258845cf5f54d2d18009624a73d6748c9260025888dcf5f5232d1800961cf5f4db1b423600258845ec5f52336d800962115f55436c356
  | 6, 3, 7 => 0x2585f5233a43508d8009621173d6c36c12600258845cf5f4b41e18009621178d7d534b46002588457d36c6d0d58009621173d7d4d523600258845cf48cdb1258009621173d9c434b46002588f61173da05f58009621173d9f48cf4600258835cf5f5232498009621173d6448cb4600258845cf5e92336d800962115f5233a035600258845d05f52336da58845cf5f52332c727
  | 6, 3, 8 => 0x2589397d48cdb08d80073d7d48c9208c0c600258845cf5f51c2498009621173d7d4b0b4600258845cf6c92336d8009621174dcf48cdb600258845cf5f53e48d8009621173d7d45cdb60025889a1173d7d435a6b97a1173d7d48cdb70025848cdb1343508d8009a21173d7d434db600258845ca5f52336d800962117c4fc36c4d69621170dbc5f50d36dc009621173d0d2d04d6
  | 6, 3, 9 => 0x258845cf5e4db1c9800962115f4fc36c296002117f1cf48cdb0318009621173d7d4349260026773d7d48cce08d8009c21173d7048c92696246845cf59d2336dc009621173d7d51cb4600258845cf5f52324d8009621173d2336c4e6002709621173d0436d8009623d845cf2484d69621173d7d410db135c009621173d7d548db69623d845cf5f4db23dc00962117c17d3f0db6
  | 6, 3, 10 => 0x9621173d7d48cdb1e9c009621173d7d2d06d600258845cf6712336d8009621173d232784d600258835cf5f5233518009621173d7d48ce96002678457d48cce0d5800962295f523310356002588f61173d7d561800962117617d48c8a600258845cf5f5232398009621173d9c48c9e6002588460173d9f48d8008457d48c920d40c600258845cf66d232d18009621173d7d550b46
  | 6, 3, 11 => 0x258845cf4d1232498009621173d945f52360025873d232d04d08d8009adcf5f50d36c23600277845c35f523249a5887e1173d7d48cdb70025889e1173d7d48d80096247845cf36c7260021173d7d48cb5031800962117d9cf5f4db600258845cb5f50d36d800961cf671232d02360025873d7d36c2306d8008f5cf5f50736c0c600258845cf5f51e36d8009621173d2336c4d6
  | 6, 3, 12 => 0x258845232d04d0d58009521173d7d48cdb600258845cf5f50d3518009ae115f50d36c35600258845cf6dd3f3d18009da0573d7d48cdb60027b815cf5e52336d80096211671232d0356002588457d36c3506d8009621173d7d558db600258899cf5f52308d8009624973d6748cdb600258845cf5f51c351800965cf5f52336c21600258845cf5f504305800845cf5b12336c0c6
  | 6, 3, 13 => 0x258845cf67d23135a58845cf5f52336c7b700258845cf669232d1a58845cf5f50d2d07270021173d7d4b092031a739621173d7d48cdb700258845cf5f4db0718009621173d7d43cdb600258845cf5f50136d8009621173d7248c9260025889a115f5230d5800962148457d48cdb600258845cf5d8db1c9800961cf5f5232482360025893a115f5232d18009621173d2336c4f6
  | 6, 3, 14 => 0x27b8f60573d7d36d8009621173d7d4e92360025892a3973d7d36d800845cf5f5584340c600258845cf5f4d71c9800962115f5232483560027b91e0573d2336da5e9623d845cf5f4db7002588457d48cb42298009621173d9c534b46002588f61173d6c2498009621173d643f0db6002588f61173da236d8009f630845cf5f4db60025873d7d410db08d800962117f1cf48cdb6
  | 6, 3, 15 => 0x2588f5cf5f50736d8009622973d7d550c46002588f61173d7d32d800845d15f52336c0a60025873d7d458db08d8009ee0573d7d47cdb6002588457d410db0d58009621173d7d48cbd60025872d7d48cdb08d8009623d845cf5f53f600258845cf48ccf1358009de1170d7d48cd4600258929cf6c56736d8009621173d7d48ccd600258845cf5f51036d8009621173d4d2d04d6
  | 6, 4, 0 => 0x2588455e48cdb09d8009621173d6448c926002588f6117357d36d800961cf5f52335023600258845cf5b12336d800962115f51636c35600258845cf5f54d2498009ee33815cf5f4db697e58845cf5f52336dc009ae1173d7d434b460025890e3d845cf5f58009621173d7d450db60021173d2c3d4db031800845cf5f5232f80c600258845cf5f5232d58009621173d7d2d01b6
  | 6, 4, 1 => 0x2588457d48cd40d58009621173d0d2484d600258929cf59cdb1c98009622b73d6748cdb69621173d7d48cdb1c1c009621173d7d4d8db600258845cf5f5230658009621173d7d24878600258845f15f4fc2f98008961173d7d434db600258845cf6715b48d8009ee0573d7d48cd769624f845cf5f50d36de58845cf5f52336c72700258845cf69d3948d8009621173d7d48cda6
  | 6, 4, 2 => 0x25873d8448cdb07580086e1173d7d36c0c600258845cf5f5584358009623d845cf36c52600258845cf48ce91358009621173d8c36c72600258845cf5f4db1a1800845cf5e52336c0c600258845cf5f5042d18009621173d7d4b092600258835cf5f4db1c9800845cf6dcf436c0c600258845cf6412336d800962115f53036c2e600258845cf5f5233658009621173da95f4db6
  | 6, 4, 3 => 0x9621173d7d48ced36de58845cf67d7d48c727002588d21173d7d36d8009621173d7d2d086600258845cf5f54b2d180073d7d36c7208c0c600258845cf5f5162d18009621173d7d49cdb69621173d7d48cdb1f5c009621172d7d48cb460025873cdb1342306d8009621173d2336c47600258845cf5f5542498009621173d233b042600258845cf48cdb12d800845cf5f51936c0c6
  | 6, 4, 4 => 0x258845cf5f5233318009621173dba3d0db6002588e21173d7d36d800962115f5232d02c6002588a61173d9c48da58845cf5f54d2d072700258845cf5f4921b58009621173d8236c12600258845cf4b0f536d80096224845cf67123600270845cf5c0db1c98009621173d7d48cbe600247845cf48cdb031a58845cf6212336c7279621173d7d48cb91c9c00962508f5bc5f4db6
  | 6, 4, 5 => 0x25873d232484d08d8009621173dab48cdb60021173d7d47cdb031a76962508457d48cdb700258845cf5f12336da588c21173dbc5f4db700258845eb73d7d36d8009de4d8457d48cdb69623d845fb73d7d36dc009621173d7d48c976002115f4db1c8350318009623d845cf6816c6962117edcf69d2336dc009621173d9c5f54d6961cf5f52341cdb1a5c008f61173d7d36c0c6
  | 6, 4, 6 => 0x2588457d48ce60d58009621173d8f48c876002588f57d36c3508d800845cf5d92336c0c600233845cf5f4db0318009aa1173d7d434db6002588c1cf5f4db08d8009621173d7d3047269621173d7d48cdb195c009621173d7d48c6160025893a268457d48d8009621173da148cdb69ee589423d73d7d36dc009621173d7d480db60025873db15f4db08da588f61173d7d36ca37
  | 6, 4, 7 => 0x258845cf5e52336da58845cf6257d48cdb797a58845cf5f50d36dc009624e8457d48c92600258845cf440db1358009621173db73d0db600258845cf6890d36d8009623d73dad5f4db60025873d7d5612308d800962116c57d36c356002589561173d2336da58845cf7157d48cdb700277845c35f4db1c9800961d25f52336c1f69621173d7d434db205c009621148c92134356
  | 6, 4, 8 => 0x2117a9cf5f4db0318009621173db63d0db600258845cf5f53f4358009621173d7d464db60026f845cf5c12336d8009621173d7d500b460025886e1173d7d36d8009623c845cf5f4db6002588e5cf5f4db08d800962308457d36c35600258845cf5f52e36d800845cf5f52335c0c60027b815cf5f50d36d800962507a9bc5f4db600258845cf5f5232e1800961cf60d2336c236
  | 6, 4, 9 => 0x9621173d7d48ce91c9c009621173dc05b0db600258845cf634db18d800962398457d36c35600258845fc73d0136d800961cf5f4db1c82369621173d7d534b4171c00845cf5f4b41c80c600258845cf5f54936d800961cf5f55b2a023600258845cf5f55829d8009621173d7d434cb600258845cf5f4db1f98009623d73d0736c4d6002588457d561230d5a58845cf5f52336c057
  | 6, 4, 10 => 0x267845cf5f5163398009621173d232b83e600264845cf5f5232d18009623d845cf69cae600258845cf5f49206d8009621173d6b434db6002588457d36c720d5a588f61173d7d36c667002588f61173d7d36d8009621173d7d56cf96002588457d56ca80d58009621173d7d36c7160025891e1173d2336da58845cf6712336c72700267845cf5f55748d8009623d845cf5f49e6
  | 6, 4, 11 => 0x258845cf5f5232718009da1170d7d48cdb60024a73d6748cdb031a58845cf5f52336c6c700270845fb73d2336d8009621173d7d4f123600258845cf5f512249800962117955e48cdb600258845cf6c57d2d18008c21173d7d36cce60021173d7d4b10d36d8009621173d7d47cdb69621173d7d47cdb1cdc009623d73d7d2d02360026b845cf5f50d2498009621173d7d569196
  | 6, 4, 12 => 0x258845d95f5232d18009621173d9c535236002588f6115f4b40d58009621173d6348cdb600258845cf5f5581e18009621173d7648cdb6002588ce1173d7d36d8009621173da756cf4600258845cf5f52305d8009621173d7d454db600258845cf5f4ee36d80096230845cf5f4b46002588457d4bcdb0d5800961cf6892336c236002588a5cf6757d48d800845cf5f52c36c086
  | 6, 4, 13 => 0x21173d7d434db1b58009623d845cf67d7d6002588f61b73d7d36d80096239845cf5f4b4600258845cf590db1c9a58845cf5f50436c7e7002659621173d7d5358009621173d7d48cd76002588f61173d7d361800961cf5f52332c23600258845a248cdb0d5800961cf5f53f48c23600258845cf5f51d36d800835cf5f52336c0c600258845cf6192336d8009621173d584344d6
  | 6, 4, 14 => 0x2589221173d2336d800962115f52332c35600258941bc5f50d36d8009621173d7d2d07260021173d7d470db0318009961173d7d48cce6002588457d4fd230d58009621173d232f84d600265845cf5f5232c98009623d84601578db600258845ea73d7d36d800962117c5cf5f558600258845cf5f504249800962117897d48cb460027b8157d48cdb0d5a58845fc73d2336c727
  | 6, 4, 15 => 0x258845cf5f538211a5891a3d845cf5f4db700258845cf5f4db1d1800961cf5f4db2a42360021173d7d434db0318009621173d7d45892600258845cf5f53b48da5891a1173da748cdb700258845cf6092336d8009621172d7d48c926002588f5cf5b10736d8009621173d2336c3f60025873d5f48cdb08d800961cf5f4db08c12600267845cf5f5232598008f61173cdb1340c6
  | 6, 5, 0 => 0x9621173d7d48cdb1a5c009621173d7d460db69621173d7d434db28dc00962115f4db0d412600258845cf5f523381a588ce1173d7d36c14700258845cf5f5454358009621173d7d4dd2369623d73d7d41cdb1c9c009621178d7d2d0726002588ee1173d7d36d8009623d845cf36c49600258845cf5f48a1c98009621173d7d408db60021173d7d4a4db0318009623a845cf5f4db6
  | 6, 5, 1 => 0x258845cf48cdb07980096237845cf5f4db600258845cf69d232b5a5e9621173d7d48cb4700258845e45f50d36d8009617d434db0d423600258845cf689232d1800845cf5f5233040c6002588b1cf5f52336d8009624a73d6748cdb6002588557d48cdb0c98009621173d7d44cdb69621173d6c48cdb1c9c009621173d7d430db600258845f95f52336d8009621173da75a9236
  | 6, 5, 2 => 0x258845cf6312336d800962498f5cf5f4db600258845cf48cdb0a180097a1173d7d36c6d600258845cf464db1358009620d73d7d48cdb600258845cf5f4ed2d18009621b845cf36c4d60025873d7d438db08d80090a1173d7d48cdb60027b815cf5f5232d180096219845cf5f4db600258845cf5f92336d8009621173d233acdb600258845cf48cb8135a709621172d7d48cdb7
  | 6, 5, 3 => 0x9621173d7d5610d1c9e5886dcf5f52336c69700258845cf5f50536da588457d48cfc36c667002588f61173d9c36d800961bc5f52336c0d6002588457d3a4720d5800961cf5f4db08c1a6002588f61173d7d3a58009621173da2550db600258845cf5f5232d9a58845cf5f52336c79700258845cf5f5233718009621173d7d3147260025873cdb1c84d08d8009621173d7d2d05c6
  | 6, 5, 4 => 0x258845cf5f50d36d8009c21173d7048cdb60021173d7d24872031a58829cf6f17d48cdb700258929cf67d6748d8009621173d7d5250d69623d845cf5f4db261c009621136c7213435600258845cf5f52236d800961cf5f52338423600258845cf5f4b40498009623d845cf36c4d600258845cf5f50d279a58845cf5f52336c597001cf5f52336c230318009621173d7d470db6
  | 6, 5, 5 => 0x9621173d7d50d23600258845cf5f52936d8009621173d1f36c4d6002588457d48cdb039a58845cf5f50d36c66700258845cf6b0f436d8009624e8457d36c726
  | 7, 0, 0 => 0x258845cf6dd7d36c72700258845cf5f5232488f700258845fc73d7d48cdb700258929cf5f52336c2370025873d7d48cdb08c0c7002619621173d7d48cdb7002588460573d7d36c72700258845cf59d2336c4d700258845cf5f52336c5179621173d7d48cdb31092800258845e373d7d36c727000008457d48cdb0d40c600258845cf5f56148cdb700258845cf5f50d3f0db70021173d7d48d0736c0c7002679621173d7d48c927
  | 7, 0, 1 => 0x258815cf6f17d48cdb70025892a115f52336c357002588457d48cdb0d40c700258845cf5f52336c4a700258845cf70d7d48c927002679621173d7d458db7000009de1170d7d48cdb600258845cf5f53848c927002709621173d7048cdb700258845f173d6448cdb700258845cf5f52336c60700258845cf48cdb2484d7000009621173d7d48cc1600258845cf5f5232d0a5700258845cf5f50d3ccdb79ae58845cf5f52336c728
  | 7, 0, 2 => 0x25886e1173d7d36c72700258845cf5f52336c487002699621173d7d48cdb7002588a61173d7d48c927002588f630845cf5f4db700258845f073d7d434db700258845cf5f570434db7002588f61173d7d36cc7700258845cf48cec36c4d700258845cf5f55848cdb700258845cf5f5234349279621173dbc5f52336c3a8002588457d48cdb0d42d700258845f173d7d48cb47002588460173d2336c4d700258845cf6f17d48cdb7
  | 7, 0, 3 => 0x258845cf5f57348cdb700258845cf5f52341cdb7000009623d845cf5b0db6000009621173d7d2487269de58845cf5f52336c72800258845cf5f55b36ca8700000845cf5f52c36c0c600258845cf48cdb2b84d70021173d7d48cdb030097002779621170d7d48cdb70025873d7d48cfc36c23700258845cf69d7d48cce700258845cf5f56c48cdb700000961cf5f52336c23600000845cf5f5232d00c60027b8460573d7d48cdb7
  | 7, 0, 4 => 0x258845cf5f5232d00c700258845cf5f54648cdb700258845cf5f523388db700258845cf5f52336cab7002588f61173d7d36c72700258845cf5f52336c27700258845cf5f52336cb07002588457d48cfc36c357002659621173d7d48cdb7002588821173d7d48cdb700258845dd73d7d48cdb70021173d7d48cdb3380c70025873d7d48cdb08c1b700211745cf5f52336c0c700000962115f52336c35600258845cf7017d48cdb7
  | 7, 0, 5 => 0x25873d7d5c12336c23700258845cf5f50d36cc479621173d7d59d2336c728000009621173d7d534db600258845cf5f55048cdb700258845cf5f523418db700258845cf5f50d36c237002709621173d7d36c72700258845cf5f52c36c0c700258845cf5f50d36c357002588f61173d7d36cb47002588460873d7d48cdb7002589421173d7d36c7279621173d7d48cf436c72800258845cf48cdb1344470025892a1173d7d48cb47
  | 7, 0, 6 => 0x258845cf63d7d48cdb700258845cf5f5233f0b479ae58845cf5f52336c058000009621173d7d48cb46002588457d5c12336c357000009621173d0d36c4d600258845cf5f52336ccb70021173da75f52336c0c7000009621173d7d36c78600258845cf5f53f48cdb700258845cf6ed7d48cdb700258941cf6f17d48cdb79621173d7d48cdb24872800258845cf5f50d36ca87000009621173d6448cdb60021173d7d5792336c0c7
  | 7, 0, 7 => 0x2589421173d7d48ccb700258845d173d7d48cdb7002588f5cf5f52341cdb700258845cf5f52336cb270021178dcf5f52336c0c70027b9621173d7d48c927000009621178d7d48cb4600258942116f17d48cdb70027c9621173d7d48cdb7000009621173d7d48c8a600258845cf5f52336c8d7000009621173d7d4b0db69621173dbc5f52336c35800258845cf5f52336c09796211805cf5f52336c72800258845cf5f52336c577
  | 7, 0, 8 => 0x9621173d7d48cdb1c863800258845f873d7d48cdb700258845df73d7d48cdb70021173db75f52336c0c79621173d7d48cdb1c86989621173d7d48cdb2b872800258845cf6dd7d3d0db7002588f61173d7d36c12700258845cf5f53948cdb70025873d7d48cdb0d4237000009621173d7d550db600211815cf5f52336c0c70026b9623d845cf5f4db70026f9621173d7d48cdb700258845f173d7d3f0db700258845cf5f52336cce7
  | 7, 0, 9 => 0x258845cf5f57048cb47002589361173d7d48cdb7002588457d48cdb0d42370025895e1173d7d48cdb79ee709621173d7d48cdb80025873d7d48cdb2a02370027b9621172d7d48cdb7002679621173d7d36c727000009621173d7d36c6d600258845cf5f55b36c7279ee589421173d7d48cdb800258845cf6f12336c4d70025873d7d48cdb31023700258845d273d7d48cdb700258845cf5f57948cdb700258845cf48cdb1344a7
  | 7, 0, 10 => 0x258845cf69d7d48cdb700000962115f5233a435600258845f173d7d48c92700258845cf5f5233e4db7002588457d48cdb2a035700258845d773d7d48cdb70025891e1173d7d48cdb700258845cf6357d48cdb700258845da73d7d48cdb7002599621173d7d48cdb700000961cf48cdb13423600258845cf6b57d48cdb7002588457d48cdb31035700258845cf5f55e48cdb700258845cf48cdb134487002588460a73d7d48cdb7
  | 7, 0, 11 => 0x258845cf5f5233fcdb700258845e373d7d48cdb700258845cf6d57d48cdb7000009624e8457d48cdb600000845cf5f5232480c6002588e61173d7d434db700258845cf579233d0db700258845cf70d7d36c727000009621148cdb13435600258845cf48d0736c4d700258845cf6e97d48cdb79621173d7d48cdb1c84d800258845cf5f55848d0d700258845cf5f54248cdb7002779623d845cf5f4db700258845cf5f52336ca67
  | 7, 0, 12 => 0x2588f61173d7d59cdb700258845cf5f50d36cb4700258845e573d7d48cdb700258845cf5f52336c84700258845cf5f5232d0357002588a61173d7d36c7270023d845cf5f52336c0c7002588460573d7d48cdb700258845cf5f57648cdb79da58845cf6f17d48cdb8002779621173d7648cdb7002588f61173d7d3d0db70000099e1173d7d48cce600258845cf5f50d36c727000009622973d7d48cc4600258845cf69d233d0db7
  | 7, 0, 13 => 0x9621173d7d36c1b69621173d7d48cdb1c860800258845cf6d97d48cdb7002588460173d5e48cdb7002588f61173d7d36c92700258845cf5f5232d0a870025892a1173d7d48c92700270845cf5f52336c0c700258845cf5f5232480c700258845cf5f54448cdb700258845cf5f523310b4700258845cf6dd7d48cdb700250845cf5f52336c0c700258845cf5f523424db700258845cf5f5232d023700258845d473d7d48cdb7
  | 7, 0, 14 => 0x27e9621173d7d48cdb70025886e1173d7d48cdb70025873d7d48cdb08c2170000096226845cf5f523600258845cf5f5233ecdb700258845cf5f55436cc47002588f611805cf5f4db79621173dbc5f52336c728002588460173da748cdb700258845c36f17d48cdb700258845cf6dd233d0db7000009621173d232d04d6000009ae1173d7d434db600258845ee73d7d48cdb7002679621173d7d48cce7000009621173d9c48cb46
  | 7, 0, 15 => 0x25873d7d48cdb2d0237002588f61173d7d36cae70026b9621173d7d434db700258929cf5f56748cdb700258845cf5f5233f092700258845cf69d2336cae700258845cf6fd7d48cdb700258845cf5f52336c5870025e9621173d7d36c727000009621173d7d48c926002639621173d7d48cdb70025873d7d48cdb1c8237002588457d48cdb0d430700258845cf48cdb3384d700258845cf5f52336c9e700258845cf5f523464db7
  | 7, 1, 0 => 0x258845cf5f5232d0b17000009621172d7d48cdb600258845cf5f55b3d0db7002588457d48cdb2d035700258845cf7097d48cdb700258845cf5f52347cdb7002589421173d7d48cdb700258845cf5f52d48cdb700258845cf5f52336c877002779620d73d7d48cdb7002588457d48cdb1c835700258845cf69d7d56d2379621173d7d48d0736c728002588f61173d7d48cdb7000009621173d7d410db6002689621173d7d48cdb7
  | 7, 1, 1 => 0x258845cf67d7d48cdb700258845cf5f52336c337002588f61173d7d36c4d700258845cf5f52336c26700258845cf69d2336c4d7002789621173d7d48cdb7002779621173d7d470db7002588ce1173d7d48cdb70027b9621173d7d36c72700258845cf5f52336c00700267845cf5f52336c0c7002709621173d7d48cdb700258845cf5792336c4d70021173d7d56d2336c0c70027d9623d845cf5f4db7000009621173d7d458db6
  | 7, 1, 2 => 0x258845e373d2336c4d700258845ea73d7d48cdb7002759621173d7d48cdb700258845cf5f54d36cb47002709621173d233d0db79621173d7d48d0736c7d800258845cf5f52336ca4700258845cf5f52336c18700270845cf5f57048cdb700258845cf5f57048c927000009621173d7d48cd46002589261173d7d48cdb7002779621173d7d434db700258845e073d7d48cdb700258845cf6497d48cdb700258845f373d7d48cdb7
  | 7, 1, 3 => 0x26b962115f52336c35700258845e173d7d48cdb700258845cf5f56a48cdb700258845cf5f52336c01700258845cf6dd2336c4d700258845ef73d7d48cdb79621173d7d48cdb2484d800258845d473d2336c4d70021173d7d48d0d36c0c700258845cf5f50d3d0db700258845cf5f4db08c1b7002588460573d2336c4d7002588a61173da75f523700258845cf5f5232d07270026b961cf5f52336c2370021173dc35f52336c0c7
  | 7, 1, 4 => 0x2588457d48cdb0d4327002679621173d7d48cdb700258845cf5f52324823700258845cf5f55b48cdb700258845cf5f50d36c92700000845cf5f4db1c80c600258845cf5f52336cad70027096211805cf48cdb700258845cf5f52324835796211805cf5f52336c4d89621173d7d48cdb3387280021173d7d48cdb03008700258845cf5f567434db7002588a21173d7d48cdb700258845f173d7d36c72700229845cf5f52336c0c7
  | 7, 1, 5 => 0x277962115f52336c357002588f61173d7d5b0db7000009621173d232484d6000009623d73d7d36c23600258845cf5f52336c8f79621173d7d5792336c7280025893e1173d7d48cdb700258845cf5f5233a4db7002588460173d7d434db700258845cf5f5232a092700258845cf5f4db1c86d700277961cf5f52336c23700258845cf5f52342cdb700258845cf5f52336c1d700258845cf5f523310927002588f61173dbc5f4db7
  | 7, 1, 6 => 0x2588f61173d2336c4d70000096230845cf5f4db600258845cf5f523470db70027f9621173d7d48cdb700258845cf70d7d48cdb70026b9621173d7d48cb479621173da75f52336c7280025892a1173d7d36c7270025873d7d48cf436c23700258845cf5f53848cdb7002588ae1173d7d48cdb700258845cf5f4db1c80c79621175dcf5f52336c7289621173d8d5f52336c728000009621173db15f4db600258845cf6b17d48cdb7
  | 7, 1, 7 => 0x258845ea73dbc5f4db7002588a61173d7d48cdb7002588961173d7d48cdb70025b9621173d7d48cdb7002588921173d7d48cdb7002588457d48cf436c357002589421173d2336c4d700258845cf5f523434db7000009621173d7d5612360025873d7d59d2336c23700258845cf5f52336c2e7002588460173d7d48cc17000009623d8457d36c356002588f61173dc05f4db7002588f61173d7d41cdb700258845cf5f50d36cae7
  | 7, 1, 8 => 0x2589461173d7d48cdb79621173db75f52336c72800258845cf5f4db1c8667000009621173d7d36c72600258845cf5f56448cdb7000009621173d7d56ca8600258845d873d7d48c92700258856115f52336c357002588457d59d2336c35796211815cf5f52336c7280025873d7d48cdb248237002709621173d2336c4d70000096239845cf5f4db600258845cf5f52336c08700258845cf6757d48cdb79621178dcf5f52336c728
  | 7, 1, 9 => 0x258845cf5f52336c81700258845875f52336c3570025873d7d48cdb2b823700258845cf5f52336c8370025873d845f52336c237000009623d845cf5f4b4600258846015f52336c357002589121173d7d48cdb700258845cf5f52336c427002779621173d7d48cb4700258845cf5f50d36c4d7002588861173d7d48cdb7002588457d48cdb2483570027b845cf5f52336c0c700258845cf5f4fc36c72700258805cf5f52336c237
  | 7, 1, 10 => 0x2117c5cf5f52336c0c7002588f61173d6c48cdb700258845cf5f57036c727000009621173d7d4fd23600258845cf5f523248727002588457d48cdb2b83570021173d7d4b12336c0c700258845cf5f56748cb47002588f61173d7d36cce7000009ee0573d7d48cdb60025e9621173d7d48cdb79621173d7d48cfc36c818000009621173da248cdb69621b845cf5f52336c728002679621173d7d56d23700258845cf5f5233d0b47
  | 7, 1, 11 => 0x27b9620573d7d48cdb7002588460173d7d48cb4700258845cf5f5232488a7000009621173d7d36c12696250845cf5f52336c72800258845cf6f17d434db70025873d7d48cdb134237002588457d4c12336c3579623d845cf5f52336c728002679621173d2336c4d70026a9621173d7d48cdb70025a9621173d7d48cdb700258845cf5f5232d092700258845cf56d2336c4d700258845cf5f52336ca77000009621173d7d48ccb6
  | 7, 1, 12 => 0x2669621173d7d48cdb700258845cf70d2336c4d700258845cf5f52336c3e70026c9621173d7d48cdb7002588f61173da75f4db700000961cf5f50d36c2360026796229845cf5f523700258845cf5f5233e8db7002588457d48cdb13435700258845cf5f54d48cdb700258845cf5f5233c4db79c258845cf5f52336c728002588f61173d7d578db79621173d7d48cdb33892800258845cf5f558434db70027b9621173d7d48cdb7
  | 7, 1, 13 => 0x258845cf5f4db31072700258845cf6997d48cdb700000962115f50d36c35600258845cf5f52336ca5700258845cf5f50d41cdb700258845cf48d0d36c4d700258845cf5f52336cc3700258845cf5f4db1c82370024a845cf5f52336c0c700258845cf5f52336c78700258845cf5f52336cbe700258845cf5f5232d0ae700258845fe73d7d48cdb700258845cf5f4db1c835700258845cf6a97d48cdb70025887a1173d7d48c927
  | 7, 1, 14 => 0x258845cf6717d48cb4700000962506f17d48cdb60025873dbc5f52336c237002588f61173db75f4db7000009621173cdb1c84d600258845f173d7d48cdb700258845cf5f52336cac7002588f611815cf5f4db700258845cf5f52c48cdb700258845cf5f4db2a07270026b9621173d7d48c9270025891e11815cf48cdb7002588f61178dcf5f4db7002588a61173d2336c4d700258845cf5f52336c1f70025b9621173d2336c4d7
  | 7, 1, 15 => 0x258845bc5f52336c35700213845cf5f52336c0c7002589321173d7d48cdb700258845cf5f52336c5470021173d7d48cfc36c0c700258845cf6892336cc470025885e1173d7d48cdb700258845fb73d7d48cdb7002588ce11815cf5f4db700258845cf5f4fc3d0db700000845cf5f52336c0c600258845cf48cdb13442700258845cf5f5232d04d700258845fc73dc348cdb700258845cf5f50d418db700258845cf5f55448cdb7
  | 7, 2, 0 => 0x9623d845cf5f49260025892a1173d7d48cdb700258845cf5f52336c38700258845cf5f52336c0c7000009617d48cdb0d423600258845cf5f52336c0670025873d7d48d0736c23700258845ed73d7d48cdb700000962117c57d3f0db6002779621173d7d48c927000009621173d7d434b460021173d7d48cdb03007799e58845cf5f52336c72800258845cf5f52336c6d700258845cf5f52336ca379621173d7d56d2336c728
  | 7, 2, 1 => 0x258845cf6f17d48cb47002589423d845cf5f4db79621173d7d48d0d36c72800258845cf5f56748c92700258845cf5f56648cdb79621173d7d5792336c4d80021173d7d5c12336c0c700258845cf5f523338c479621173dc35f52336c72800258845cf5f5233d0927002588457d48d0736c357002709621173d7d464db700258845cf5f50d36cce70025873d7d48ce236c23700258845cf5f55d48cdb700258845cf5f52336c2d7
  | 7, 2, 2 => 0x25884e1173d7d48cdb700258845cf5f52336cd7700258845cf5f52336c3a7002588b61173d7d48cdb700258845cf5f5233f0db700258845cf5f55e434db7000009621173da748cae6002779621173d7d48cd4700258845cf5f52336c667000009621173d7d48cdb60025892a1173d6748cdb7002709623d845cf5f4db796229845cf5f52336c7280027b9621173d2336c4d700258845cf5f4f036c727000009621173d7d48c9e6
  | 7, 2, 3 => 0x25873d7d48cdb33823700258845cf71d7d48cdb70021173d7d48cdb0d40c700000962115f5232d035600258845fa73d7d48cdb700258845cf5f5233ccdb700258845cf5f52341cb470026b845cf5f523434db700258845cf5f4db2d072700258845cf5f52336c1b7002588460173d7d48c92700258845cf69d7d434db700258845cf5f52336c077002588460473d7d48cdb7002588460d73d7d48cdb700000961cf5f5232d0236
  | 7, 2, 4 => 0x258749cf5f52336c2370021173d7d48cdb2a00c70025894e1173d7d48cdb7002588457d48cdb338357000009621173d9f5f5236002588460573d7d434db700258845f173d2336c4d70025892e1173d7d48cdb700258845cf5f5232b89270021173d7d48cdb3100c700258845cf5f5232d0ab700258845e373d7d434db70021173d7d48cdb08c0c700258845cf7217d48cdb7002659621173d7d48cb47002588460173d7d410db7
  | 7, 2, 5 => 0x258845cf5f52336c2970025891a1173d7d48cdb700258845e673d7d48cdb70025873d7d5792336c23700258845cf5f523410db70025885e1173d2336c4d79621173d7d48cdb2a0a3800000845cf48cdb1340c69621173dbc69d7d48cdb8000009621173d7d534b4600258845cf6dd7d434db700277845cf70d7d48cdb700258845f073d7d48cdb700258845cf5f57048cdb700000962118055e48cdb697a58845cf5f52336c728
  | 7, 2, 6 => 0x25892a1173d2336c4d700258845cf48cdb1340c700258845cf5c16748cdb79ee58845cf5f52336c72800258845cf5f50d3ecdb7002588457d5792336c35700258845cf5f523458db700258845cf5f5232484d70026b9621173d7d36c72700258845cf65d7d48cdb70025873da75f52336c237002679623d845cf5f4db700258845cf6a17d48cdb700258845cf6d97d434db700259961cf5f52336c237002588f61173d7d56cdb7
  | 7, 2, 7 => 0x258845e35f52336c3570025873db75f52336c23700258845cf5f52336cc47002588460273d7d48cdb799e58845cf5f52336c92800258845cf5f52336c16700258845cf5f52336c23700258815cf5f52336c237002588f61173dc35f4db7000009621173d7d43492600258845cf5f523338b4700258845cf5f53348cdb700258845cf5f52336c3570025878dcf5f52336c23700258845cf5f5232d0b2700258845a75f52336c357
  | 7, 2, 8 => 0x2709621173d7d434db700258845b75f52336c35700000961cf5f4db08c1b600258845cf5f52336cc17000009621173d2336c4d600258845db73d7d48cdb7002589421173d7d434db7002779621173d7d36c727002619621173d7d48c927002588f629845cf5f4db7000009621173d9c48cdb600258846055f52336c357000009621173d7d48ce9600258845cf5f52336ca8700258845cf6c57d59cdb7002588f61173d7d434db7
  | 7, 2, 9 => 0x258845cf5f55c48cdb79621173d7d48cdb1c86d80021173d7d48cdb2d00c700258845cf6897d48cdb700000961cf5f523248236002589123d845cf5f4db700258845cf5f56736c72796229845cf5f52336c9280021173d7d48cdb1c80c700258845cf5f4f436c7270026e9621173d7d48cdb700258845cf69d7d48cb4700258845cf6f17d48c927962117c5cf5f52336c72800258845cf5f55e48cb4700258845cf48cfc36c4d7
  | 7, 2, 10 => 0x258845cf5f52336cb17002769621173d7d48cdb70027b9621173d7948cdb700258845cf5c12336c4d700258845cf6c57d48cdb700000962115f52324835600258845cf5f52341c927002588f5cf5f52336c2379c258845cf6f17d48cdb8002588460573d7d48cb479621173d7d48cf436c83800000962117f1cf48cdb600258845cf5f4db24872700258845cf5f55948cdb700258845d873d7d48cdb700258845e373d7d48cb47
  | 7, 2, 11 => 0x258942115f52336c357000009623d73d7d41cdb600258845cf5f53f48cf4700270961cf5f52336c237002588f6115f52336c357002588c21173d7d48cdb700258845cf5f52336c0d7002588460173d7d36c72700258845cf5f52336c02700258845cf5f52336cc7700258845f173d7d48cbe700258941cf5f52336c2379624a845cf5f52336c72800258845cf6dd7d48cb470025873d7d4b52336c2379621173d7d48cdb1c80c8
  | 7, 2, 12 => 0x258845cf5f4db1c863700258845cf5f4db1c869700258845cf5f5233a43570027b9623d845cf5f4db700258845cf5f4db2b87270025873d7d48cdb08c187000009621173d6c48cdb600270962115f52336c35700258845cf5f55b48cc47002588e61173d7d48cdb700258845cf5f52336c2170021173d7d48cdb0300a7002679621173d7d434db700258845cf5f5233c0db700258845cf5f55b434db700258845cf5f52336c307
  | 7, 2, 13 => 0x2629621173d7d48cdb700258845cf48cdb13423700258845cf5f52336cb470025893a1173d7d48cdb79621173d7d48cfc36c72800258845cf4cd2336c4d700258845cf48cdb1343570027b9621173d7d47cdb700258845cf5f5232d09e7002588457d48cdb0d43370021173d7d48cdf36c0c7002799621173d7d48cdb79621173d7d48cdb1c866800258845cf5f52336c72700258845cf5f55b48ca870026b845cf5f52336c0c7
  | 7, 2, 14 => 0x258845cf5f4db1c84d700258845cf5f523338927000009621173d7d5610d69ee58845cf5f52336c9280021173d7d48cdb0300b700258845e35f52336cb4799e58845cf6f17d48cdb800258845cf5f52336c8a700258845cf48cdb2a04d700258845cf5f5232488d7002588f61173d7d48cb4700258845cf6557d48cdb700258845cf7197d48cdb700258845cf70d7d434db700258845cf48cdb3104d700258845cf63d7d48c927
  | 7, 2, 15 => 0x9621173d7d48cbe60025873d7d48cdb08c1d700258845cf5f55748cdb70025887a1173d7d48cdb700267961cf5f52336c2379ee588460173d7d48cdb8002588a61173d7d48cc47002709621173d7d48cb470025873d7d56d2336c23700277845cf5f52336c0c7002588f6117c5cf5f4db700258845cf5f52336c7d7002588a61173d7d434db70025893a118157d48cdb7002589421173d7d48cb470027b9621173d7d48cd77
  | 7, 3, 0 => 0x2588457d48ce936c3570025873dc35f52336c23700258845cf69d7d48c92700258845cf5f52336c12700258845cf5f52337cdb7002749621173d7d48cdb70026b9621173d7d48cdb70021173d7d48cf436c0c700258845cf5f55e48c927002589323d845cf5f4db700267962115f52336c35700258845cf6957d48cdb7002588457d56d2336c357000008f61173d7d36c0c600258845cf5f52336c0a79621173d7d5c12336c728
  | 7, 3, 1 => 0x9621173d7948cdb600258845cf6f17d36c72700258845c35f52336c3570021173d7d48cdb2480c70025892a3d845cf5f4db700258845cf5f52336c3270025889a11815cf5f52370025873d7d48d0d36c23700258845cf5f52336cd17000009621173db73d0db6002588f61173d7d36c0c70025892a1173da748cdb700258845cf5f4db1c860700258845cf5f52336c4670021173d7d59d2336c0c70025892a1173d5e48cdb7
  | 7, 3, 2 => 0x258845cf5f523248847002588457d48d0d36c35700258845cf5f52336c9a700258845cf5f52336c057002588460973d7d48cdb7002588460573d7d48c9279621173d7d48cdb1c823800267845cf5f52336cce7002588457d48cdb0d42e7000009621173d7d464db6002588a5cf5f52336cc47000009621b845cf5f4db600258845cf5f52336c0b700258845e373d7d48c9279621173d7d48cdb1c8358002588a5cf5f52336c237
  | 7, 3, 3 => 0x258845cf5f52336c2c70000096247845cf48cdb69621173d7d48cdb2a072800258845cf69d7d48cae7002679621173d7d48cb4700258845cf6dd7d48c92700258845cf5f52336c967002588a6115f52336c35700258845cf5f54e48cdb7002779621173d7d48cdb700000961cf5f4db1c823600258845cf5f55b48cb4700258845cf72d7d48cdb700258845cf5f50d36ca779621173d7d48cdb31072800211805cf5f52336c0c7
  | 7, 3, 4 => 0x258845cf5f56e48cdb700258845cf6cd7d48cdb700258845cf48cdb2d04d7000009621173d7d47cdb600258845cf5f5233d0db700258845cf5f52336c3b7002588f61173d7d3f0db70021173d7d48cdb2b80c700258845cf6712336cb4700000962115f4db1c83560027b9621173d7d434db700258845f173d7d56cdb700258845cf5f50736c72700258845cf48cdb1c84d70021173d815f52336c0c7000009623d845cf5f4db6
  | 7, 3, 5 => 0x258845cf5c15e48cdb7002588a61173d7d48cb47002588921173d7d48cb4700258846015f55e48cdb700258845cf5f52336c92700258845f15f5233f0db700258845cf5f5233c8db700258845cf5f523434b4700258845cf5f50d36c787000009621173d7648cdb60000096233845cf5f4db600258845cf6d17d48cdb7002588561173d7d48cdb70025889a1173d7d48cdb700258845cf5f56748cdb700258845cf70d7d48cb47
  | 7, 3, 6 => 0x2589421173d7d48c927002589161173d7d48cdb700258845cf5f523248877000009621173d7d2d0726002588f61173d7d5c0db7002588460173d7d48cdb700258845cf69d7048cdb700258845f173d7d434db7002588f61173d7d48c92700000962117a9cf5f4db60025894e3d845cf5f4db70021173d7d48cdb1340c700258845cf5f57448cdb700258845cf59d233d0db79ee58845cf6f17d48cdb8000009621173d7d48cd76
  | 7, 3, 7 => 0x258845cf5f52336cae70027a9621173d7d48cdb700258845cf5f4db33872700258845cf6057d48cdb700258845cf6117d48cdb700258845cf5f52336cc870026b9621173d2336c4d700258845cf5f52336ca17002709621173d7d48c92700000845cf5f50d36c0c600258845cf67d7d59d23700258845cf5f523428db70025a962115f52336c3570027b961cf5f52336c23700258845cf61d7d48cdb700258845cf5f5233b0db7
  | 7, 3, 8 => 0x25892a1173d7d434db7002588f61173d7d36c35700258845cf5f50d36c0c700258845cf6917d48cdb70025873d7d48cdb08c1f700258845cf5f53048cdb700277962508457d48cdb7000009624a73d6748cdb600258845cf5f52336cd47002588460173d6748cdb700258845cf5f52336c63700258845cf5f52336c69700258845cf48cdb1344670027b962115f52336c357002709624a845cf48cdb79621173d7d48cf036c728
  | 7, 3, 9 => 0x258845e273d7d48cdb700258845cf5f52336c4d7002779621173d2336c4d700258845f473d7d48cdb700258845cf5f55e36c727002587c5cf5f52336c237002588f61173d7d36cc4700258845cf6717d48cdb70021173dbc5f52336c0c700258845cf5f52336cd279621173d7d48cdb2d0728002588f61173d7d36c237000009620d73d7d48cdb600258845cf5f52336c4470027d9621173d7d48cdb700258845d973d7d48cdb7
  | 7, 3, 10 => 0x258845cf5f54d48cb4700258845cf48cf436c4d700258845cf5f55b48c927000009621173d7d434db6000009c21173d7048cdb60027b9621173d7d48cb47000009623d845cf36c4d600258845f15f52336c3570000073d7d48cdb08c0c6000009621173d7d470db600258845cf69d7d36c72700258845cf5f52336c0f700258845d773d7d36c72700258845cf6357d36c727002588f61173d7d36ca87
  | 8, 0, 0 => 0x9621173d7d56d2336de709621173d7d48cdb796250845cf5f52336de588f61173d7d48cdb700258845cf5f523249a58845cf6dd7d48cdb796211815cf5f52336de58845e373d7d48cdb79621173da75f52336de58845cf5f55e48cdb79621173d7d48cdb339c009621173d7d48cb46002588457d48cdb0d5a58845cf5f52341cdb70025873d7d48cdb08da58845cf6f17d48cdb7
  | 8, 0, 1 => 0x9621173d7d48cdb311e58845cf5f52336c2379621173d7d48cdb0d5e58845cf5f57048cdb79621173d7d48cfc36dc009621173d7d48cdb69624a845cf5f52336de58845cf5f52336c0c70021173d7d48cdb031a58845f173d7d48cdb79ee58845cf5f52336dc009621173d7d36c72696229845cf5f52336de58845cf5f523434db79621173dc35f52336de679621173d7d48cdb7
  | 8, 0, 2 => 0x258845cf5f50d36da58845cf5f52336c4d79621173d7d48cdb2b9e588460173d7d48cdb79621173d7d48cdb249e58845cf5f56748cdb79621173d7d48cf436dc009623d845cf5f4db69de58845cf5f52336de6b9621173d7d48cdb79621173d7d48cdb2d1e58845cf5f52336c72700258845cf48cdb135a58845cf5f52336ca87
  | 9, 0, 0 => 0x9621173d7d48cdb6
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
  | 0, 0 => 0x3336cdb800003f3324c91000001c3c70e300000070f1c000000001c0000e3000003f00fc07c0000003fff000c0000000003fff
  | 0, 1 => 0x1c1ff0000001f00fffc0fffc00303fff00000000c00003ffffffff00000fffff000000003f0003ffc0000003fc0fe0c000038f0e3c73
  | 0, 2 => 0xfc639fccc93247f18e400000c91ffe07fffffffffff81c70f1c38cffe0700000ffffff81c0000038cffe07000000000707fff00fc07c
  | 0, 3 => 0xfc00000000fff38f8000ff03f83e3e0000000fe0c007e38f0e3c73001f800000f1cc007e000000000039c603336cdb80e7180000336e
  | 0, 4 => 0x1ff0003f0003fffffffffffffffffffffff0003ffffc0ffffffffffff00000ffffffffc00003ffcfffff000000003f0003f0003ffc
  | 0, 5 => 0x1f803c38f1cc007e00f0e0003039c6033360008018e403324001ffe07003c70e300f81c70f1c38c03e07003c70000007fff00fc07c
  | 0, 6 => 0x3ffffc000fff00fffc0fffffff03fff03fff000c0fffc0fffc00003fff000000000000000fffc00003e0003fc0fe0c0f8000ff00003
  | 0, 7 => 0x1c1fffc00901f0700e7f0024010ffe071c0070e307001c70f1c38c1c0071c0070033ffffc0ffffffffc00003ffffff00ffffffffffff
  | 0, 8 => 0x1c1f8fc03801f070003f000007c001f8e0038f1cc007e3800e0070039c600036cdb800718000d806c1c1fffc03f0043f18e7f0024c91
  | 0, 9 => 0x1c1fffffff01fc707fff00fffff1c1fffc03f01f0707fff00fc0001c1fffc00001f0707fc00000000001f8fc03f01c000003f00fc000
  | 0, 10 => 0x1fffffffff01fc7f803fff0007f1fffffc3ff01f3ffffff00fffffe3e00fc03ffe0fffffff00fc3fc1c1ffffffffffc707fc0ff03f83
  | 0, 11 => 0xfc639fc0c90243f181c7031c08cffe07fffff324fff81c70f1c080ffe071c0c10e33f1807f3324c91fc6011c3c70e33f180470304080
  | 0, 12 => 0xff8061c3060e33f00007000038c000001c00000038f81800f1838ce3e00003c00e000e71800cd836c0380603336cdb80e01800c1830c
  | 0, 13 => 0xffe07003c00e03ff81c00c1830cffe07000000003f000070f1c38ce3e001c3c70e000e01870f1c30c000001c3c70003ff80070f0038c
  | 0, 14 => 0xffe07e3c38f1cfff81ff3f3cf9dffe07fc3ff0ff3ff81c7fffc38fffe071c3c7ffffff81c70f1c38cffe071c3c70003ff81c7000038c
  | 0, 15 => 0xffe3f1cfcf0e37ffffc70ffc38cfffff1c3c7fffc007e070f1fc73ffe3f1c3c73e77ffffc70f1c3fcfffff1c3c70e3fff81fffffffff
  | 1, 0 => 0xe060000cc03204007e38f0e0c13001f8e0c08f1cc000e383020c11ffffffc3ff0ff38ffe380fe03f0fffff1ffff0e3ff07e07f0e038f
  | 1, 1 => 0xfc639000000003f0003f3324c9000000fccc90003f1803f3300c91fc038fcc083247f0003f0000c90e3e0003fc0320f8f80003303f83
  | 1, 2 => 0xffffffccc9324ff18e7fffffffffc63903336cdbbf18e7ffffcc93fc639fccc9fffff18e7f3324c91fc639fccc90003f18e7f0000c90
  | 1, 3 => 0xfc63ffcccf3277fffffffffcc93ff9c6ff336324bff8fff3f3cc91fc7fffccff3247ffffff3327fff039c6fccc9cdbbff8fff3324f9d
  | 1, 4 => 0x1c0000000000000000c0c00000000000000c180000000c003002ffe3ffcfcf3e740e0fb83c38f1dfc7fffccff33f781f18033d8ced
  | 1, 5 => 0x1f839ff309cc480e0000cc0330203800000000000000000cc000000000000000cc03f1f047c3c70e2001f803030f1cc007000c0c3062
  | 1, 6 => 0x1f800000fdfc0e7180000336e0000003336cdb8000000000336c000000000000000000000000000000000000000000e7000ccc3362
  | 1, 7 => 0x3300cdb0007000c0c336e001c000000cdb0000000c0c336c0000003000cdb8018e40332736d0380600306cdb000718000db36c
  | 1, 8 => 0x1c003336c18bf18e40ccd8c9103806033360c30000000ccd8000000000000000000e7000ccc336e0380003300cdb80e0000000336c
  | 1, 9 => 0x39c60003601b00e718000000000380003336cdb8007000ccdb36e0000003336cdb0000000ccd80000000000000cdb00e0000ccdb302
  | 1, 10 => 0x39c60333600000e7180cc0336e039c603030cdb80e7180000336c039c60000000000e7180cc03302039c603030c1880e71bf3324c91
  | 1, 11 => 0x39c6ffffffffc0e7180ffdbfef039c603fffcdbc0e7180ccdbfff039c603336cdb80e7180ccdb36c039c603336cc080e7180ccdb062
  | 1, 12 => 0x39c603fffcdb80ff180ffdb36f039fe03f3ecdbc0ff1c0cfdf36e039ff0333fcdbbffffc0ccdbfff039fe03336fdfc0fffc0ccdb36f
  | 1, 13 => 0xfffc71c3c70e33ff81c7cfdc38cffe071c3c7cfb07e7fffccff37e1c1ffff33f01f0707fff00ff37c03fff03fffcdbc0fffc0ccdb36e
  | 1, 14 => 0x1c0071fc07f03c007e00f003c730000003fc0fe0c000000f003c0300000000000000000000f0000000000000000f003fff1c7cfdf3ee
  | 1, 15 => 0x1c0e3030f1c80f81f80f1fc70001f8e0000f1cc0000380003c70000000000000000000380000000001c003c30f18c000e38f023c13
  | 2, 0 => 0xe3c3800000000000000000001c0e3c30f1cc000038f003c7300000e3c00f00c0000380003c700000003c00f00c0000000000000
  | 2, 1 => 0x1f803c38000c007e000003c73001f8000000000000038f0e3c7300000e3c38f1c0000038f0e3c03001c0e3c38c18bff81f8f0e038c
  | 2, 2 => 0x1f800000f000007e00c0c3062001f8030300000007e000003060001f803000c008007e383020c11001f81c3c70e30007e3800e0070
  | 2, 3 => 0x1f8e3c380000007e38f003c73001f8e3030f1c8007e380003c70001f8e00000000007e00f0c3c63001f803c00f00c007e00f000000
  | 2, 4 => 0x1f8ffcf9f3cc007e3ff0ffc7f001f8e3ffff1cc007e38f0e3fff001f8e3c38f1cc007e38f0e3c70001f8e3c38f00c007e38f0e3062
  | 2, 5 => 0x1f8e3ffff1cc007ff8f0ffc73fffffe3c38fffc007e3ffffffff001f8ffffff1cc007e3ff0e3fff001f8e3ff8ffcc007e38fcfbf7f
  | 2, 6 => 0xfc7f9fccc93244007e3ff3e7c73fc639ffcc9f24f818000f303c831c1ffffc3ff1fc007e3ff0ffc73001fee3c3ef1fc0ffff8ffffc73
  | 2, 7 => 0x39c603f36fdbc0e7180ccdb36e039c603f36cdb8000000f003f6f039c603336fdb80000000003f6c0380003f00fc0ff1fe7ff3e7cf3
  | 2, 8 => 0x1f8e3c38f1cc0e71b8ccdbf7e039c603336cdb80000380003f7c0000000000cdb00e7e38fce3f73001f8e3f38f1cc007e38f0e3f73
  | 2, 9 => 0x39c603336cdb8000038fcf8000001f8e3c38fdfc007e00f003f6f001f8e3c38f1cc007e00c0c336e001f800000cdb0007e000000000
  | 2, 10 => 0x39fe000000000007e38fcfbf7f001f803336cdb0007e38fcfbc73001f8e3c38f1cc007e00ccd8000001f80000000000e71b8fcfb36e
  | 2, 11 => 0xe3e0000000fe0f8000000003f80e00000000000000000000000000039fee3f3efdfc0e7f80fcdbf6f039fee3c38f1cc0e7f80ccdb36e
  | 2, 12 => 0x3fc000000000000000000e380003f00fe0f800000f003f83e000000000fe00000000f003c03e380003300fe0b807fc000fff80
  | 2, 13 => 0xe000003fc0fe0f800000ff03f800380003fc0fc0c000000ff03c030000003fc000000e0000ff033021c1ff03fc001f00f8000ff00003
  | 2, 14 => 0xe3e0003300fe0b8f80000003f80e3e000000000038f8000f003c03e3e0003300cc0b8f80003300c81e3e00fc03f01f38f80000000000
  | 2, 15 => 0xe3e0003ffffe0f8f8000ff03fffe3e0003fc0fe0f8f8000ff03f80e3e0003fc0f00f8f8000ff03302e3e0003fc000038f8000f003f83
  | 3, 0 => 0xe3fff03ffffe0f8f8000fffff83e3e0703fc7fe0fffffc0ff03fffffe0003fc0ffffff81c0ff03f8fe3e00fffffffff8f8000ffdbfef
  | 3, 1 => 0xffe39fffc9fe4ff18e7fff24c91ffe071ffc7fe3fff81c0ff03f83ffe071c3c70e33ff81c7ff1c38cffe071c3c7fe338f8180ff1bf8f
  | 3, 2 => 0xe39c603336ffb80e7180ccdb36ee000000000ffb0000000000336c000000000000038ff000ffc3fe3e3e0003ff0fe0f8f8000ff03fe3
  | 3, 3 => 0x39c603ff6cdb80e7180ccdb36e0000003ff600038f8000ff03fefe3e0003fc0fe0f8f8000ff03f830000003fc0fdbc000000ff0336c
  | 3, 4 => 0xe3fc603ff6ffbf8ff180ff03f83e3fc603336cdbb8ff1800000000e3e0003ff6ffbf8f8000ffdbf83e3e0003fc0fe0c0e7180ffdbf6f
  | 3, 5 => 0x1f8e3c38f1cc007e00000000000000e3ff800038f8038ff03ff3e3e0003fc0fe0f807e38f0e3ff3001f8e3c38f1cf8000380003ff0
  | 3, 6 => 0xe3ff8e3ff8ffcf8ffe00ff03f83e3ff8e3c38f1cf8ffe000000000e3e00e3ff8fe0f8f8000ff03f83001f8e3ff8f1cc007e00ff00000
  | 3, 7 => 0xfc000cdb0000000000336c03ffffc000000c00003f0000000000000000000038fffb8fffbfff001f8e3ffef1cf8000380003ffc
  | 3, 8 => 0xfc000e0000f1c3f00000000336cfc0001c0000e33f00000fffc003fc00000000000380003f0003f8000000fc000fdf000003f0003c70
  | 3, 9 => 0xfc000fc000fff3f0003f0003f80fc000fc000f1c3f0003f000336cfc000fc0000003f000000003fecfc000000000003f000000003f80
  | 3, 10 => 0xffe07fc3c7fff3ff81c70f1c38cffe07fc3c70e33f07fff00ffffcfc1fffc03f01f3ffffff0003ffffc000ffffffffff0003f0003fff
  | 3, 11 => 0xfc000ff336fff3f0003f0003ffc039c6ff336cdb80e7180ccdb36e00000ff3360003fe003fcc03ffefc1c0ff030fffbf18e7f3327ffd
  | 3, 12 => 0x1f800000000000003ff0e0000fc000ffc00fffff0003f0003ffcff9c6ff336fffbfe71bf0003ffcff9c603336cdbbfe71800000000
  | 3, 13 => 0xfc1f8e3c38f1cff07e000000000fc000ffc38fff3f0003f0003ffc001f8ffc38fdfc007e3ff0e3c73001f8fc0000000007e38f0e3c73
  | 3, 14 => 0xe3e0003fc0fe0c00003fff03c730000003fc0f00c00003fff00000ff9fefff3efffc007e3ffcfbc73fc1f8ffc38fffff07e3f0003ffc
  | 3, 15 => 0xffe00fffc00003ff803f0003ffcffe0003fc0ffbfff8000ff03f83ffe00000000003f0003fff03ffcfc000fc000fff38f803fff03f83
  | 4, 0 => 0x1c3c700000000000003fff00000000000003fffe3fffe3fff001f8ffff8f1cffff1bfffdbfffffe00fffc0ffffff803fff03f83
  | 4, 1 => 0xffc38000000003fccd800000000fc0000000000000ffd800000000000000000000000ff0000000000e3c380000000000ccd8000
  | 4, 2 => 0x1c1fffffff01f0707fff00fc07c03ffffffff000c0fffc0fffc00300000ffffffffc00003ffffc00300000fffff000000003fff00000
  | 4, 3 => 0xffe3ffffff3e77f18e7ffffcc91fc639fccc93247ff81fffffffffffe07fffff0e33ff81fffffc000ffe071c3c70e33ff81c00000000
  | 4, 4 => 0x39c603ff6cdb80e7180ccdb36e039c600000000000003fffff36c00000fffff0000000000000336c03800fffffcc0800703fffff062
  | 4, 5 => 0xffffff1cc00003ffffc00000000ffffff1c000003ffffc00000000ffffff00c00003ffffc000039c6fffffcdb80e71bffffc000
  | 4, 6 => 0x1f8fc000f1c0007e38ffe3c73001f803fc0f00c007e38fcfbc73001f8e3c38f1cc007e00ccdb062001f81c3c70000007e000000000
  | 4, 7 => 0x1f8000000000007e3ffffffff001f8ffffff1cc007e3fffffc70001f8ffffff00c007e3fffff062001f8fffff0000007e3ff0e3c73
  | 4, 8 => 0xe3e0003fc0fe0f8f80000000000e0000ffffffe000e7fbffffff7f039fe03336cdb80e7f800000000001f8ffffffdfc007e00000336c
  | 4, 9 => 0xfc000fffff0003f0003f0003ffcfc0000000000038ffe3fffffff3e3fc6fffffffbf8f803ffffff83e3e00fffff00038f8000ffdbf83
  | 4, 10 => 0xffe00fffffffffff803ffffc000ffe0003fc0fe0fff80000000000fc1f8ffffffffff07e000000000ff9c6ffffffffbf0003fffffffc
  | 4, 11 => 0xfffff1c3c7ffffffffc70f1c38cfffff1c3c70003ffffc7000038cffffffc03f01f3ffffc0fffc003fffff00000ffffffffc00000000
  | 4, 12 => 0xfffff03336cdbbffffc0ccd8000fffff00000cdb3ffffc00000000fffff03300cc0bffffc0c0c3062ffffffccc93247ffffc7fffc38f
  | 4, 13 => 0xfffff03fc00003ffffc00003f80fffff000000003fffff8fcfbf7ffffffe3c38f1cffffff8f0e0000fffffe0000f1c3ffffc0f003c03
  | 4, 14 => 0xffffffc000fff3ffffff0000000fffffe3ff8ffcfffffc0ffdbfeffffff03ff60003ffffc00003fecfffff000000003ffffc0ff03f83
  | 4, 15 => 0xfffffffffffff3fffffffffff83fffffffffff1cfffffffffff36effffffffff0003ffffffff03ffffffffffc38ffffffffffccdbffe
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2511244900000121100480000000c14206100000030508184000000c14206100000090048024000000000000000000000000000
  | 0, 1 => 0xc092000000160029200000000300a4800000000c00001b55495a4000006d552569000001b55495a4000004954056000000185041420
  | 0, 2 => 0x482184844032452086000000811250026d5525eb0940083050838c25002000000820940080000020825002000000820302489004807c
  | 0, 3 => 0x6d09200000a9618692125503f8361a4800000a80d22b6185043c7348ad800000a14d22b6000002853258c225112cdb8963080000224a
  | 0, 4 => 0x1250002d0001b6b69b554bfff6dada6d552fffdb6b6800002a5b6dada00000a96db6b6800002a5b6dada00000a96db4249b554bffc
  | 0, 5 => 0x48bf802828a14c02da00a0a000302944022240008018a402224001274070028508200901430f1c1840240500285000000494900fc024
  | 0, 6 => 0x2f6d6ffff569c0bdb40aab400302f6d02aad000c0bdb40aab400302f6d02aad000c094940aab400002e484bfc0560c0b9200aa00003
  | 0, 7 => 0x1c0b3900090160600c640024010350071400708305001c7051c18c14007140070031bfffc0aab6a5b6f5b702aada9600bdb5bfffd5a7
  | 0, 8 => 0x1c1b2b403a01f07024ad004807c48bf8a0038a1cc206c2800e0070259c62403689b810618900d806c181359002d0041608e640024811
  | 0, 9 => 0x1c1b7b403f01f0706ded00fc07c1c1b7b403f01f0706ded00fc07c1c1b7b403f01f0706de400b4058181b5b403f01d040496d00fc024
  | 0, 10 => 0x1efffb6abf01fc7bb6adaa4807f1e5b7b42bf01f1f6ffed00fea7f71b6db403fa89cf46ded00fc27c1c1b7fd57f57f0706df655b55d8
  | 0, 11 => 0x98431980c902425101c7031c08c92405586c512024901460b14080b5403180c10a224100561304480904011c1c306124100460304080
  | 0, 12 => 0xb70061c3460e32d40087050838c900001c14206129d01830f1838ca3400083c00e009c61890cd836c27006253164cb09c01810c1830c
  | 0, 13 => 0xb7407183c50e22dd01c50e1c30cb7407102850822dd01c70f1c38cb34051c3c70e12dd01c70f1c38c924051c3c70612dd00870f0838c
  | 0, 14 => 0xb74077169558a2dd01d71f1c78cb74073c3d70eb2dd01c70f1c38cb74071c3c70e32dd01c70f1c38cb74071c3c70e32dd01c70f1c38c
  | 0, 15 => 0xb762f1cbcf0e36dd49c70fbc38cffedf1c3c7af7f6bb7470f1e9d7ff61f1c3c72e76fd25c70f1c3dcb7e4f1c3c70e3edd01df5f5d7ac
  | 1, 0 => 0xc060848cc0320522de30b0a0c1348af8c0c08b14d208e303020c11bf5b7bc3ff0ff2ad6c2a0fe03f0b7f6f1ebef0e3ed6da87a5a838f
  | 1, 1 => 0xd8639908892047610c763324c9090421d8cc912036186363300c91d8238d8c4832476004361100c90c2e484aec0320f8792123302e83
  | 1, 2 => 0xd8e79d8cc9324f618e7f776ddb5d8639b599b64d7618e763324c91d8639d8cc93247618e763324c91d8639d8cc93247618e763324c91
  | 1, 3 => 0xdc63fdcccf32776bdf76bbb4c93da954da664324b698f763b34c91d873dd8ced3247f7bef63326edbb5ce3d8cc99b2bf58ef63324e99
  | 1, 4 => 0x9c0020208108004008c0c10200008021010c180021000c003002ff63fdcfcf3e75bc8fb13c38f1ddc7bffccff33f711e39b33d8ced
  | 1, 5 => 0x3b87193309cc488e1000cc0330223840022008808080000cc011002100001100cc0243704ec3c70e248bd823030e1cc027008c0c3062
  | 1, 6 => 0x6dada25112edfc963089444b36e2508225112cdb0942089444b36c2508225112cdb09420800002248000002511244908e7008ccc3362
  | 1, 7 => 0x2708227312cdb0967089c4cb36e259c227132cdb8946089c4cb36c258c227112cdb895aac9666f36d2708625316cdb094618944db36c
  | 1, 8 => 0x29c427336c59928c709ccd993527106273364cb0084109ccd9124021040222400009e7089cccb36e278c227312cdb89e3089cc4b36e
  | 1, 9 => 0x279c62623689b89e7180889224a279c627336cdb89e7189ccdb36e2718627336cdb09c6189ccdb36c2718627336cdb08e5109ccdb326
  | 1, 10 => 0x279c627336cdb89e7189ccdb36e279c627336cdb89e7189ccdb36e279c627336cdb89e7180cc9334a279c623234c9a89e719299926ca
  | 1, 11 => 0x279c66f776dfb89e719bdddb7ee279c627336cdb89e7189ccdb36e279c627336cdb89e7189ccdb36e279c627336cdb89e7189ccdb36e
  | 1, 12 => 0x27de727bbfcdb89ff389eedb36f27bee27b3ecdbc9f71c9cedf36e279e72733fcdb9bef789ccdbb7f6fbde27336edfc9ef389ccdb36f
  | 1, 13 => 0xb7dc71e3e78f3add41cfcfdd3acb74873d3d7cfb0fe7dedccff37e1e1b7b733f45f0f46ded44ff37c27fef27bbfcdbc9ffbc9eeff36f
  | 1, 14 => 0x54a4f57c07f03d22b610f003c5340a484bd40f60d029210f003c0340a4802800a00c000010f0014004000041400f002df71cfcfdf3ee
  | 1, 15 => 0x489d0e3430f1c92925785a57c7048ad8e1410f1cd2024385043c704809080000a140000038504142040bc863c30f18d229e30f023c13
  | 2, 0 => 0x120e3c385080004820a0a000048bd8e3c30f1cd22b638f043c7348ad8e3c10f1cd22b638f043c7348ad8c3c00f14d22b620a002853
  | 2, 1 => 0x48bf882828a14d22fe20a0a285348bf882828a14d22fe38f0e3c73481b0e3c38f1c102da38f0e3c23009e0e3c38d1889448b8f0e1628
  | 2, 2 => 0x48bf8c3c28f14d22fe28e0e387348bf8a3838e1cd22fe28e0e387348bf883828e14d22fe30b0a2c5348bf88e96aa75d22fe28a0e2873
  | 2, 3 => 0x48bf8e3c38f1cd22fe38f0e3c7348bf8e3c38f1cd22fe38f0e3c7348bf8e3c38f1cd22fe38f0e3c7348bf8c3c28f14d22fe30f0a3c53
  | 2, 4 => 0x48bf8ebc78f3cd22fe39f0ebc7748bf8e3c38f1cd22fe38f0e3c7348bf8e3c38f1cd22fe38f0e3c7348bf8e3c38f1cd22fe38f0e3c73
  | 2, 5 => 0x4affde3ebdf1cd22ff78f0f7c736dbfae3c38f9ed22fe3bf5ebdf748bf8efd7af7dd22fe3bf5ebdf748bf8ebd78f7cd22fe39f4ebd77
  | 2, 6 => 0xd8ff9dace9b34f63fe7ef3e7cf3d8e79dbcc9f24f039212f303c835cbfff7c3ff1fd62ff7df0ffc774cbfee7c3ef1fd2bff78faf7c73
  | 2, 7 => 0x67bce67f36fdbd9ef389ecdbb6f279c667f36ddb996b299f44bf6f679c667736fdb9942099544bf6c63a4843f00fc0f63fe7ef3e7cf3
  | 2, 8 => 0x48bf8e7d3af5ddbe75b9dcdbf7e6f9d6a7336edf9b424b9544bf7c6d092a5112edf1aefe38fce3f734abf8e3f38f5cda6fe38f4e3f73
  | 2, 9 => 0x279e6a7b3ecdb8084939fcf95246dbfae7d3afdfdb6feb9f4ebf7f6dbfae3c38f9edb6fea9e4ebb7f6dbfaa793aedfdb6fea0a0a2a5b
  | 2, 10 => 0x6fbfe82a2ca96dbeffb9fcfbf7f6fbfea7b3eedfd2aff39fcfbd774abfce3e3cf1cd2aff29ecfb9774abfc82a2ca14c9e79b9fcfb76e
  | 2, 11 => 0xe1a4849540fe0f8400125503f80e100000000a80200001255015806fbfee7f3efdfdbeffb9fcfbf7f6fbfee3e3cf9edbeffa9ecfbb7f
  | 2, 12 => 0x824004bfc05602090000aa00000e3a484bf40fe0f869212f503f83e1a484bd40fe0f029212f503d83e38404b740fe0b84495255b7f80
  | 2, 13 => 0xe3e484bfc0fe0f8d0012ff03f80e3e484bfc0fe0f0b9212ff03d83c2e484bfc0f60e8f1012ff037828e4924bfc057620b9212ff01583
  | 2, 14 => 0xe3e484bfc0fe0f8f9212ff03f83e3e484bfc0fe0f8f9210fa03e03e3e4803b80ec0f8f9212bb02e83e3e4826a92a89f8f9200aa02a03
  | 2, 15 => 0xe3e484bfc0fe0f8f9212ff03f83e3e484bfc0fe0f8f9212ff03f83e3e484bfc0fe0f8f9212ff03f83e3e484bfc0fe0f8f9212ff03f83
  | 3, 0 => 0xe3f6d4bfedfe0f8fdb52ffb7f83e3e4d4bfc5fe0fbfb692ff03fdbefeda4bfc0ff6f9f9292ff03f8be3e486ffd2fe9f8f921bff4bfa7
  | 3, 1 => 0xfbe79dbfc9fe4f698e76ff25d91f7e4f5ffc7fe3fdf93d6ff17f8bf7e4f1ebc7ae3edd01d7ff1d78cf74075d7c7fe339f9393ff1bf8f
  | 3, 2 => 0xe79c66f776ffba9e719bdddb7eee50826d552ffb294209b554b7ec800006d55256938ff21affc3fe3e3f486bff0fe8f8fb21aff43fe3
  | 3, 3 => 0xa7dc66fff6dfba9f7189eedb36e825046fff656939fb29bff4bfefe7eca4bfc0ff2f8f921bff4bfa7e7eca6ffd2ffbe9d209bff4b7ec
  | 3, 4 => 0xe7fce6fff6ffbf9ff392ff93fcbe7fce27bb6edbf9ff380aa92a4be7fce6fff6ffbf8fd31bffdbfa7e3f4c4bfe4fe0f9ff39bffdbfef
  | 3, 5 => 0xcaff8e3eb8f1cf2bfe20aaa285382520ebff85683afb63aff43ff3ebed8cbfc0ff4fa6fe3af5e3ff3c8bf8ebd78f7cfa4243a5543ff0
  | 3, 6 => 0xebff8ebff8ffcfaffe32ffa3fd3ebff8e3eb8f9cfaffe20aaa2a53e3f68ebff8fe8f8fda32ffa3f83caff8ebff8f7cf2bfe32ffa3dd3
  | 3, 7 => 0xb5082fd552dfb2d420ad444b36c90a48fd552569e40003f55495a490000900000003bfffbbfffbfffcaffcefffef7dfb424bb554bffc
  | 3, 8 => 0xfd092f1410f9e3f424ad444bb7cfd0929c142af73f424a40002a58fd09290000a963c4003f554bfa4fd092fd552fff360243f554bdf4
  | 3, 9 => 0xfd092fd552fff3f424bf554bffcfd092fd552fff3f424bf554bffcfd092fd552fff3f424bf554bffcfd092fd552fff3f424b65503fd8
  | 3, 10 => 0xff497fd7d7fff3fd25e70f1ebdcb7407fd7d75eb3f46dff55ffffcfd1b7b403fa9f3f6b6bf554bffffd092fd552fff3f424bf554bffc
  | 3, 11 => 0xff196ff776fff3fc65bfdddbffcb79c6ff776dfbade71adccdb36e92104ff7765693fe34bfdd4bffefd9d2ff572fffbf5aeff776fffd
  | 3, 12 => 0xd8bf892828a14e40483ff5e95a4fdadaffd52fffff6b6bff54bfffff9d6ff776fffbfe75bfdddbffeff9d6b7336edfbfe75a48892a5a
  | 3, 13 => 0xfdbfaf3c38f9eff6fea4a0a2a5bfd1b2ffd7afff3f46cbff5ebffcfdbfaffd7affff62fe3ff5ebdf7d8bf8ffd7af7df62fe3cf0e3c73
  | 3, 14 => 0xf3e48dbfc0fe0f6bb63fff4bdf7daed8dbfc0f74e49003fff495a4ffbfefff7effff6aff3ffdfbdf7fdbfaffd7afffff6febff5ebfff
  | 3, 15 => 0xffedafffd2ffffffb6bfff4bfffffedafffd2ffffffb6b6ff03fdbffeda92a80a96ffd24bfff4bffcff492fffd2fff3cf923fff4bfa7
  | 4, 0 => 0x925259ebef0612494964aab40009252592aad0003fffebfffebfffdaff8ffffaf7dffff7bfffdbfffffedafffd2ffffffb6bfff4bfff
  | 4, 1 => 0x92525fffff569249497ffffd5a492525fffff569249497ffffd5a492525fffff5692494976ffb558092525f3ebd508249496deefd124
  | 4, 2 => 0x9e5b7fffff57f2796dedaafc07c92f6dfffff569e4bdb64aab400392525fffff569249497ffffd5a492525fffff569249497ffffd5a4
  | 4, 3 => 0xff73ffffff7ef769cf7ffffddb5da73ddaeed3246dd49fffffd7acb7527fffff5eb2dd49fffffd7acb75279ebef0e32dd49e4aab4208
  | 4, 4 => 0xb7de7fffffdfbadf79edeeff36eb7de792aad892add69ffffff7ecb75a7fffffdfb2dd69edeeff36cb3d65fffffde9a4b797fffff5e6
  | 4, 5 => 0xdaffdffffff7df6bff7fffffdf7da5b5ffffff7d3696d7fffffdf4d2f6dffffff69f4bdb7fffffda7b7de7fffffdfbadf79ffffff7ee
  | 4, 6 => 0xdaffdffffff7df6bff7efff7df3daffddbfedf74f6bff7dfeffd77daffdf3ebdf1cf6bff6deeff977daffd9ebefa75f6bff64aab6853
  | 4, 7 => 0xfffff92aada96f6bff7fffffdf7daffdffffff7df6bff7fffffdf7daffdffffff7df6bff7fffffdf7daffdffffff7df6bff7fffffdf7
  | 4, 8 => 0xf3f6ddbfedfe0fcfdb64aab6a03f3525ffffffe93ffffffffffffffffffb7bbfedffffffe4aab6a5bffffffffffffffffffedeeffb7f
  | 4, 9 => 0xff5b7ffffffff3fd6dffffffffcff5b792aada963efff7fffffff7f7feffffffffbfcfdb7ffffffa7f3f6dffffffe9fcfdb7ffffffa7
  | 4, 10 => 0xffffffffffffffffffffffffffffffffdbfedff6fffffe4aab6a5bffffffffffffffffffe4aab6a5bffdf7ffffffffbfd6dffffffffc
  | 4, 11 => 0xfffff9ebefaf7fffffe7afbebdffffff9ebefaf7fffffe7afbebdffffffb6abfa9ffffffe4aab6a5bfffff92aada96fffffe4aab6a5b
  | 4, 12 => 0xfffffb7bbfedffffffedeeffb7ffffffb7bbfedffffffedeeffb7ffffff93baded6fffffeceaf7a7bfffffdaeedbb6fffffe7afbebdf
  | 4, 13 => 0xfffffdbfedff6ffffff6ffb7fdbfffffdbfedff6ffffffdfefff7fffffff3ebdf9effffffcfaf7e7bffffff3ebdf9effffff4fab7e5b
  | 4, 14 => 0xfffffffffffffffffffffffffffffffffbffdffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6ffb7fdb
  | 4, 15 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 640 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_624 : ∀ i, 624 ≤ i → i < 640 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 16 624 = true)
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
private theorem wjoin_0_96 : ∀ i, 0 ≤ i → i < 96 → wireDOK i = true := range_split wjoin_0_48 wjoin_48_96
private theorem wjoin_96_192 : ∀ i, 96 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_96_144 wjoin_144_192
private theorem wjoin_192_288 : ∀ i, 192 ≤ i → i < 288 → wireDOK i = true := range_split wjoin_192_240 wjoin_240_288
private theorem wjoin_288_384 : ∀ i, 288 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_288_336 wjoin_336_384
private theorem wjoin_384_480 : ∀ i, 384 ≤ i → i < 480 → wireDOK i = true := range_split wjoin_384_432 wjoin_432_480
private theorem wjoin_480_576 : ∀ i, 480 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_480_528 wjoin_528_576
private theorem wjoin_576_640 : ∀ i, 576 ≤ i → i < 640 → wireDOK i = true := range_split wjoin_576_624 wcheck_624
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_576 : ∀ i, 384 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_576
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_384_640 : ∀ i, 384 ≤ i → i < 640 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_640
private theorem wjoin_0_640 : ∀ i, 0 ≤ i → i < 640 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_640
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 640 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_640 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 640 then wireAt i else 0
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
private theorem z4_c0 : span (Z 4) 6 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok z4_c0
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := z4_b0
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
private theorem z5_c4 : span (Z 5) 5 128 = true := by decide +kernel
private theorem z5_b4 : ∀ i, 128 ≤ i → i < 133 → Z 5 i = true := span_ok z5_c4
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 133 → Z 5 i = true := range_split z5_m1_0 z5_b4
private theorem z5 : ∀ i, 0 ≤ i → i < 133 → Z 5 i = true := z5_m2_0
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
private theorem z6_c42 : span (Z 6) 23 1344 = true := by decide +kernel
private theorem z6_b42 : ∀ i, 1344 ≤ i → i < 1367 → Z 6 i = true := span_ok z6_c42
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
private theorem z6_m1_10 : ∀ i, 1280 ≤ i → i < 1367 → Z 6 i = true := range_split z6_m0_20 z6_b42
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 6 i = true := range_split z6_m1_8 z6_m1_9
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m3_2 : ∀ i, 1024 ≤ i → i < 1367 → Z 6 i = true := range_split z6_m2_4 z6_m1_10
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 1367 → Z 6 i = true := range_split z6_m4_0 z6_m3_2
private theorem z6 : ∀ i, 0 ≤ i → i < 1367 → Z 6 i = true := z6_m5_0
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
private theorem z7_c29 : span (Z 7) 15 928 = true := by decide +kernel
private theorem z7_b29 : ∀ i, 928 ≤ i → i < 943 → Z 7 i = true := span_ok z7_c29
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
private theorem z7_m0_14 : ∀ i, 896 ≤ i → i < 943 → Z 7 i = true := range_split z7_b28 z7_b29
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
private theorem z7_m2_3 : ∀ i, 768 ≤ i → i < 943 → Z 7 i = true := range_split z7_m1_6 z7_m0_14
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 943 → Z 7 i = true := range_split z7_m2_2 z7_m2_3
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 943 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7 : ∀ i, 0 ≤ i → i < 943 → Z 7 i = true := z7_m4_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446725111328276480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446725111328276480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446725111328276480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [5, 9]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [4, 11]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [3, 13]⟩, ⟨.or, [5, 14]⟩, ⟨.and, [6, 15]⟩, ⟨.and, [12, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282017126744052927396061522878791680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340282017126744052927396061522878791680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282017126744052927396061522878791680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282017126744052927396061522878791680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_112649__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340282017126744052927396061522878791680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (25 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y true) ≠ renamed (Fin.snoc y' true) :=
    ⟨fun i => (25 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_112649__k11.GateElim.gate_elim 6 renamed true u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18446725111328276480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18446725111328276480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_112649__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_112649__k11

theorem PEqualNP.Outside.V_meta_112649__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282017126744052927396061522878791680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282017126744052927396061522878791680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_112649__k11.Seven.upper, PEqualNP.Outside.V_meta_112649__k11.Seven.lower⟩
