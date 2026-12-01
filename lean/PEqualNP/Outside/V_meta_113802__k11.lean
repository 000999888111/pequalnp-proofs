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

namespace PEqualNP.Outside.V_meta_113802__k11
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
def goal_63 : Nat := 0xfffffeeaffccf000fffffeeaffccf000fffffeeaffccf000fffffeeaffccf000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(1, 33), (2, 18), (3, 19), (3, 35), (4, 12), (5, 13), (5, 37), (6, 14), (6, 22), (6, 38), (7, 15), (7, 23), (7, 39), (8, 12), (8, 24), (9, 13), (9, 25), (9, 41), (10, 14), (10, 26), (10, 42), (11, 15), (11, 27), (11, 43), (16, 18), (16, 24), (16, 48), (17, 19), (17, 25), (17, 49), (20, 22), (20, 28), (20, 52), (21, 23), (21, 29), (21, 53), (32, 33), (32, 48), (34, 35), (34, 38), (34, 42), (34, 50), (36, 37), (36, 38), (36, 44), (36, 52), (40, 41), (40, 42), (40, 44), (40, 56)]
def r1sG : List Nat := [1, 2, 3, 3, 4, 5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 9, 9, 9, 10, 10, 10, 11, 11, 11, 16, 16, 16, 17, 17, 17, 20, 20, 20, 21, 21, 21, 32, 32, 34, 34, 34, 34, 36, 36, 36, 36, 40, 40, 40, 40]
def r2sG : List Nat := [33, 18, 19, 35, 12, 13, 37, 14, 22, 38, 15, 23, 39, 12, 24, 13, 25, 41, 14, 26, 42, 15, 27, 43, 18, 24, 48, 19, 25, 49, 22, 28, 52, 23, 29, 53, 33, 48, 35, 38, 42, 50, 37, 38, 44, 52, 41, 42, 44, 56]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [39754790218252, 37473776964144, 37430758221354, 37474263504914, 44070846142512, 12266781086250, 7851553328140, 37474196140050, 23137662677010, 44070778047512, 12241229390113, 7842964771366, 7787382186258, 44028065223201, 23244483203632, 23137560439320, 23235958415664, 44027829686826, 44126847111722, 12125297445900, 7787448969746, 7868953273868, 12185428697362, 39729120750118, 7842797000742, 44010716597286, 44070844768560]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 6
  | 5 => 318
  | 6 => 1468
  | 7 => 922
  | 8 => 46
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf9d264aef71a7a33f45b9b977d5d5fb3499cdba10d843e3f
  | 5, 0 => 0x2b19c0692a194e1027fcff4527d74021272a00ac26dcde7226b92e0526a1ee7d267ef4ae2675c8c8258aab002535c53a2447dd12240c91f9228fe2992234838521315df8210bef42210111c120e0019220a1e5e61fcacef91f7899361f44884e1f139f521c2b873e1b1b1377189ec82d17e7227516b799a3161b544f157b26011513d93413a00de4137abb8d12b6d5f21294332c12768eda11f0e3c011dae1f8110c81bc10e746ad101983c80f24a69d0f07d7450cad10e70c045a9e0bb96cbc0b4f8bc00b443efa0affe31a0a498ed108ad806d089b38cc08282ddb06ce9d08052b0b760524cb0404d36c3204d06d420352f1cd030086590208b0e300da57b7
  | 5, 1 => 0x655e0b5664f1cc736495f55b63bcf78062d4735162531cc861d11798611349395fd9e9c25e56b7345dd1ed2e5c7e9d965bec31f25bc96f4e5b13e9b559ba5ad9586aa45a5845bb3d57bccbeb56b8c27b562439865526ebc854ac274c5399904f515079bc50c16c734f29cdb14ebdd1934eae58304dd499e84da8832e4d0801414c5c2fc34c3240504bba490d4bb6d0324a91029d4a879aa7497e534048ea7d8247c0ce91479bd69746c025d146699a4d4620553f454a99e7433d282e425985bd406d94f93f0e56613e5128473e400e993dfc4e3a3d4d62083d12534b3b376d603b0adc88354c0f5934f5ce24337118dc32facb2432defe2c2ff224112bbe2d6b
  | 5, 2 => 0x9a737f369a5a3567980e340a97b14e4897a3035c974c77d895830bae9534132092b94ea0904416dc903116d28f253b658ebb3a258de3a0ef8c7bdfd88c1a4aeb8ac205fb89cddc81899d165b8907503d890583728871923c87d90bee871765cd86fb1762869a8cae868e445186217a1785b2fb558518d639837e3e9282f591a6813a9605802307747fba8d6d7dd1f09a7d6c22747c7495377c2195a57bfc9df47aa31ae479449a1d7900eef078a79130780cde3777bed80c7659f05b762a9d0e75f85c1c74e1906a74897ef3744515087139ceda700d18096fa1dcb86e7a439b6e1751616d865c0c6d4cf3226d0e64c96c9d755f6a754ec06999159965e6adbf
  | 5, 3 => 0xc9f8a85ac8166731c7cd7a89c6a2d016c6327cf1c50eb80fc484aadac3a228f6c3819160c3158424c1e5ed9fc17de911c115e03fc10e0635c0b0a38abf72262fbf5d2126befa2eecbe72e73fbcc6d318bc4f8156bc204928bb8392bdba7bf324ba2aaf79b7d063b9b67db366b5f5503cb34ff0b9b0b68054af500badaf4aa4c7af47845fae2eb694ada80679abcce891ab732be0ab3f1031ab2bf5a6aa87f783aa33c074a94ac580a90db3c5a905a175a8d6cd90a8cf6655a8a161f7a84ebb61a84ab352a7c43cfca7071711a6bb0a37a63ab103a50942a1a3f32028a38cbafea2a249b3a23b4022a0328c8e9fe4319f9e504b659dd854229da760ce9cb4d9f4
  | 5, 4 => 0xffe78a33fec094d7fe42249cfe26ad73fdcadb2ffd30968bfcbe428afc8b07b3fc5c3e8ff8f2e134f7432a0ef6fc6c4af63b8c60f625300af5a671b1f53e6d23f53075fef4e3a666f4594b37f2f2f485f2f2dc26f2db0d1df29c61d0f1a7ad0cf0f3aa6aefc56be3ef8bfb7cec8c3ed6ebb50a35eb3d12f2ea994fcee7abcc6fe754fd2ee727e803e7212ae1e6a9339ee1e1a86ee1a872a0e1528627e1425d12e00ba51adec61852ddfb9bfedd7a362cdb7c93b1d9b34793d9571d1cd7d1066ad78f07aed769ce4bd317920cd0db7c7dcfbf085bcf4eb536cf2cc568cebb7106ceb4ce25ce18d121cdfde975caf38a42ca3d1a8bca0d7c29
  | 6, 0 => 0x9534d29094735c209447f5109308a8508df58de08d010fd08af2eb708ad806d088fc13e0885999c0883171b087e210f087600ac0846951a0815990b073d06f2073a1e5806fc084b06d7109a06b19df906a0f18c063b139605f8968a05d1bf910591e87b04d91b3504acf974049fc54704828fb10476ccc0045a31c5044358900431f85c0425e619041fddb2041ed5b403fe79da038203d60352198903347537032c26c102e750dd028e06ff0268e32c025e5084025da04a0244ff430243a4f0021aeacf01d1a7a201cfc98501b052b5016217b8015e878b01050fb400d8734800d2cec20093ebd800847360007a657e004da7b00044de7a001a779b00094a57
  | 6, 1 => 0x14e2bddd14d9ca7014b67c2e147ca2171478c2a5146d490c143d2eea137556b71370c8dc134dc8f613416f15130cc59b12ef76b612e25bb91252992811d58a0811912a0511647fb0114b651f10c2d2d710b4450410aba658108d6dfb10583fa81045747f0ff348df0f7157fb0f6adb3d0f3e842d0f1d4f220eb3078d0e82e2ef0e7a64700e62efad0e38b01a0dff27980dd920b80d8980780d73b5410d5989820d4965320d3b0df90ce0e7820ce076eb0cb26ec30c1508ab0bed97cd0be3ffc30b9658c30b3908650b38ebe60b3716a10b2ade930b0e6bfb0ad103d70a5ce0490a450ed20a1f104709ef464309e5025809db0d9209d3a310098ce866095cae8a
  | 6, 2 => 0x1f84781b1f1d5d6b1f01a0ae1ef4fbe41eac8e6b1e647e261e61c7a21e5f21ae1e19118e1e0c37851de447fa1dc13c901d5b138f1d3d16731d26423b1c80bca01c7200081c5e45b51c1b380d1c1389a81be83bb81bafcb001b69c04a1ade1e521ab036231a7543dd1a6b01df1a04909619ffae0b1995accb1980755219801457196ef7ff1939724f19252545191cdc0d1903006a18f7901a18cdf4fa18a57000184038d5182de78f17b577ad17a4fc3a17a2d2bd178dd166175d1a25174baffd172c9edc16f4bd9116e7c4d316c82cb916b44192169a44a5167e16f31642b0ca1631d049161b544f160ce56915d779d015c7d8c51584d33a1575aca915095556
  | 6, 3 => 0x2ba593ef2b2d316e2b0586a02ae09e972a7ab71e2a6a78342a5e4fbe2a25a1182a14711329f975fa29e98c4a2988b0dc29427218293ab390291e187f28b2c6c82878744428752437286fd64527b20afd2723c7b826b7adad26afaf83264d853d263971db262c23dc25826ef32535c53a250324b124f23b8224b710cd247d35e9246d2deb243361de23c2b38d23b8b18123b7c92e23b3cb3f23844d18236fe34123657fba235f7753232b681522ff1e5d22e474b722a98a43227d76022226ea7e22094a8b21f09a2a21d2ac6220f75b5a20ee334f20a1e5e6209e212c2080c8032038b5822012dee12001fb171ffca32d1fddb2491fc1d7dc1faaa9621fa9db7a
  | 6, 4 => 0x3518919a34da03b434c87da2346232993460a2d1344a042034477e9434439272343038db3420a2fc33b140363386b123337d025e337bd49d33452b7a3334e2be332e550833292e0733201ef3331d4d4f331a168c330b456a32b211fe3214d910321213ce31fe0d0531f93b9e31f1568531e189b731d6a6103174cb8a3146f457311523a930cf848730cbe07c3093d1833058c0652fcf19442f7c77152f3f17542f2806c62ef354fa2ed712c62ea1b13c2e672da42e5ce8c32e55b6562e1f77a52e1e3c662df5eb342dd3b0c72d15b2c82cfde35d2cd4fb9f2ccb393b2c9338ff2c71aae92c6fcbe02c534b512c4ad57d2c3046c52bdc6d1a2bce28e12bc607db
  | 6, 5 => 0x40e4399240cfc2e240bba6ab40af25044022c6b93fc061a43f6dc2573f4d2ac13e66698b3e3495853e2197f13e19c86e3e1787fc3dd116613dc1e23a3d988b833d36f8e03d0964093ce31c9c3c9b23ae3c998df33c8c569c3c56390a3c32255f3c22555c3c0eb80e3bebdee63beae5fe3ba000ef3b4ee8fa3ae911df3ae7d0a73ad0183e3a3ec4f93a25176d3a0d2d5f39f1ce6839efcfc439d94ba639d5d0ac398166223882791f383c03dd381b16713798d8a037866f1137334e0e372ec033372947ae36ffb97a36f346ac36e2d74c36c989cd36b5168d36a75b373687f2d83663e3d33641033f35ed1da435bd6091355a3f8f35561907354c7f0a353ea5f8
  | 6, 6 => 0x4def34be4dddbd3a4dd581524dd467a74d9404604d793c804d6d785c4d5425494d4ed8184d41bcf34d0801414d0522bd4ce105324c90df3d4c5d8cf44c1362014bc75c214b31b3d74b1d9a554aef72714ae52d904ab798c44a923ef74a811f3f4a5bf5944a3793cc49e920b249d4a19249aa6efd490a1573490468ff48ee458948dd9c6d48dc2ce348a13a194864be7f481eb3114800879d479c8220479bd6974768e364475281cd46e95f6c46ade5e5469df1564656d15945aa01d4456a0da9455665ca454a8f0c45178d90450ccd3d45071e43447fdc734471ded444011c5c433b7a234331cb9d43024d2e4238554a4233185b421188b84158260c411f3911
  | 6, 7 => 0x56bf0661569dbf215672e7af56454b815624398656087d2e55d024dc55b487765590b4d0557ba2615545d1d3550abdec54d31b0054d02ab75498b03d5485cacc546fa0ed546e3248545d20875448f6175415a57f53fb066853d9e84553a1cc3a539b2a715346aa805326827b52f0d9d752e5fe1d52e012ef52d83cd952c2bfe952bcec6752bc2801529fba645295d8ff5290449e5205b3f851e7ed3f51e6a48651d9883e51d53b5d51c85018518c98525162cd505149c4d651042cd050f3d63550d2440450c3a06450a658f450830f4250800a0a4fa863c04fa25b594f845e224f7b00dd4f73099e4f6cd6a04f4d4ca74f4337e44f2ad7144f17c0474e9b40e5
  | 6, 8 => 0x62ab79106269df1162697a54623b908561acde47618f6310615ffae861313ef860d6266a60aa777360970308604a91e86023d3335ff46bb55ff120485fce5da45fc9a70c5fb4ab965f98a71c5f83559f5f686caa5f3efd5b5f3694c85e1deb845df0df425deb3b935de3b7625dc0b3195d57019c5d06d9565d017bdb5cb1bffe5ca277bc5c8d2a645c6f92b05c6940c95c22b63d5bf149865bdfd0575b0f21b05ae49c8c5abdb0d15aae39c35a9fccc95a6d8e545a56c5fa5a3ab9d059ff32c259b5099c599f16e6598f40cb5979cd845948ee2a592bda1e5918e547591381dd58f343c758732acb585a52f157cf2c24579e8b145799dad3577015745766447b
  | 6, 9 => 0x6bdd55766bb339cd6b31090a6b1badfa6b00f3086ae811116ae617c06aaa96716a937e0a6a7784b66a77798b6a5b304c6a3c16e86a168b1b69eb9c1569af61e9695fe4d2690203f568f336c768d60ea468d3848068d15d96689a3f936864d2b368355d6a6814ae6b6806c501679b298e679aee0e674c24b8671e27a766efc2f466d0fe6c664c1a9c6632b3ca662d86e86628f90d65f0995565e6457265a6801c659f76c76581a1616564cbee653823436527faea6518378f650d81cb64dfbe9564cf1649649e3149648dba396489d37b6486675a64678459643bdc2a6403955063cc1f8063a95cdc6371a439635c6b736354f8426343286f62f466e562d75178
  | 6, 10 => 0x79283445791436eb79134aa078eaae9c78c8c111788e6d4977f6526377d54c2a77c33c6177b8fdbf77b2a73e776f40fe775fc391774c2aae773177ad7730f7cf76bfe6e5766b6d2c7630cf677617859875e3984675d6bc967584e522754994f875464425750a9f4874f70e5074d32541749da26372e4e7ad7261234f7237ac4e722597be7207a96e7206a3bd715b5fcd71406e98713f41d67098afc67094df4c707dbe04707d2cc3701b844b6fde726c6fc8760f6fc4e85e6f9a60426f8047b06f7019226f0617e26eeef0fd6ea524106e75901b6e67fb316e3f9ba66d4bb8f06d327b946cbc1b146cba84516c6352d66c138ede6c0345aa6bf6acb06bec80e6
  | 6, 11 => 0x85a0a7a985972e5d8589e3818587a68e855bc94d853f845b853821a184f622e584bd147584a4658f84941dc1848e1e578427d92283cd53da833ea17782e5648582b5cbb582b1dc9882b13dda8256029481f8d22381f7e2f181e036f781b0b02f81831c858115ff0681029ce380d625bd808bda1d8082700e804b21bb803226f5802683fb7fb6138e7f960c2f7f33bddd7f29db1a7f26fb997eff31c87e14bd517de4a6ad7dd1f09a7dc4c1257dbc42447d5a71cd7d36d36a7cef36237c696c817c3def1e7c2ac5ef7c1be95c7b7fec587b77141a7ae098ff7aa4dedb7a3223ef7a2ddffc7a0d9b9679fd4a7279baccb27995a45379715e367943529c792eadd8
  | 6, 12 => 0x908ce6cf9067e28e90571a8c901f3941900c717e90057e1c8f6a9b5e8f646af98f5b1dec8f5a35a08f48c3a58f1b5b5b8ef934e88ee7445a8edb04f08ebfe1518e24b6c48e03bf888dd7fdbf8dd4abe98db529bc8d72c0518d67aa9a8d38df1c8c7da8028c6e553a8c66b7398c22ca0a8bcca44d8b0005b88afb146b8af03ffe8a9b71358a90f3578a27aab289e2b31789b7e9ab899b077d8921a23c891a839388cc1a6788a54dd588659a43885b0c5a8847cad287be881287bb583487b277288799548b878245b7876e5c8d87613c02875c9fc48733c817871a62ca86ee53f286b25e3c862f5c9585f987dc85e4d3c685d58be585b2fb5585add12885a6dfa2
  | 6, 13 => 0x9af3f66e9af1a6d19ae7842899e249eb9941429c993d5a9199358bae992f0a0498f4454498594b849838bfd697eb23e59797246597707cc797620dce97607c8e974f65e99716d45f970ee745970528f396f89760969b27b3969ade58967d50c89629fe6695f5585f95e9fbce9569885d956870619562b9fe9545b3bd95367d1f9533171e952d84f894f0857b949861fc945f04c8945ed843944c28d993fa387993f6543493ebb1c393abe0a193957d8f938889679387f31393603010932a29bb9306338592e3794a92c0c2d992c0287b926bdd13923b4d439211fbaf91d02bb99171fda3915639819142a9d2913376dd90f4a3c290dff35d90cd4e6d90a217fc
  | 6, 14 => 0xa7023bcca6fe2c77a6d91a4fa6d70828a6ba2feda6b33699a69dbdd1a68f75a2a659fc6ba644a4cda6402e78a60e9a5ba5f1f7dda52d92a2a51cb025a4eb6bf4a46cdf88a4329f1ea3d3b762a3a2a797a37fa95fa3501cc8a34e9104a34c049aa2f7c798a2822732a25f8e54a255ec0da22be5fda1959c35a138dcc6a137312ea0c89a53a0b35caaa0a730b5a099ec73a055e729a05598a7a030e2fda00d67c39fc0eaad9f90bdbe9f8abb5c9f5d440c9f550afc9f15bd259eaceaa39e7a808a9e687bc49e08f0349de4668c9ddbf9879d7d37fe9d704a089d6fc8f59d5ddd8e9ce920829ccb56669c9444759c64f7779c55e3c59c3e1d799b50b54e9b087856
  | 6, 15 => 0xb272409bb1eafe52b1deeef6b1d533d4b1acf4cfb18b9d34b184f7d2b17ffef1b1741825b1503b6eb1072594b0cefa4ab0651da6b04949e8b03a8612b02599dbb01037e0af455a95aee7049fae208999ae1a9e91adde6147add15b64adb1b80dad84b975ad5e3b4dad468816ad318b0aad0ef62bacf202e9ac9ed1a0ac4a9aa3ac44923cac3dd80eac27b00eabf9ef4fab7c588cab6263abab326613ab31f666ab0c0567aad92bafaabbbd70aa9e0b5faa3f9f59aa1edc76a9f65c2ca9f38682a93f0c6fa8f5715da89f6f38a88be59ca8860ce2a82d577ea7f4fc6fa7cc2ceca791a954a7876473a773cc94a7402b2ea7362f47a72b1c00a71550b8a7071711
  | 6, 16 => 0xbd9f0e1dbd62c6a2bd50df20bd45605fbd1e8435bc6ef27cbc651ef1bbf3e96cbb9e01f2bb1e73e5bb1d02e4bb0ab1c1bae1668cbaa33badba806fdfba7dc862b9fa3e92b9f80dc2b9e5d7d3b9cd3d68b9cb3344b8f060e6b8d98466b8b6a6f7b8a0601eb88b60e6b859e12fb8509e1fb84ea269b8391510b80183a2b7ed4b8fb7d870d8b7cc6bbeb7bdb280b77d2e0cb756617ab74203acb72a9255b7271d69b709cdf7b6a49d94b69268ceb6915068b6149ba4b6043ba0b603af9db5f5503cb5ad79c7b5ac9716b587f407b53933beb51561aeb5058be7b4f3c0b6b484d6c1b443d81ab4124c57b3cd69dab38e569bb34f931db2e55436b2d771ebb2c4808e
  | 6, 17 => 0xc8e55ee7c8d6c0e0c861adecc83b68bac81f4512c7f3b449c7f0881dc7c83e32c7b2d1aec7af3e81c7491233c7477ddac71c2625c719b06ec709aed7c6afe9e5c6a3b830c65e3ff9c606effbc5c7e804c5a0bc33c59c8622c5938cacc58808a4c54edd83c52444d2c4f8b4ddc4bce472c48f42f4c4573584c444b9b7c43c8d60c42541b4c3eeda54c3e019a7c3d57869c3880913c33d64f3c33b7b66c2e24138c2d4eaadc284e201c25d03a1c1c6e78bc19962dac184527ac183ea12c107291bc0fc2a7dc0c6fdd0c013db1cc009e08fc003e921bfd040cabf9a97cdbea79c12be934fb4be4b8b82be4b7f02be43ef97be3199f3be251f1ebdd53dcabdc66ca8
  | 6, 18 => 0xd29ce071d28e64c0d27ce222d2534c70d234dbe3d227e44cd1d895e8d1c2bfe3d17c0583d17b31add179b597d1591894d1348cf6d123383dd0fec72ed0ef8261d0747275d069b8bfd046bf35d0169b68cfeaec71cfc2674fcf9b9ebccf7e45bacf412155cf2cc568cf257720ceb4ce25ce7d85b8ce496112ce2d2e4bcdfd96b0cdbf8c0bcd5aaeb0cd4472fccd391f2ccd380d04ccf5fdf3cce1b1b3cc807bc5cc5fb16fcc5a1f5acc3a7a0ecc0b9be1cbe8159ccbcd9f62cb82bc14cb6d6a53cb386321cb31c3ebcb112c55caf4afa6cac03323cabd5f0aca6ad76fca118b63ca024e41c9dda500c9973af8c92249cbc91682c8c8ff8727c8ff4eb1c8f46d55
  | 6, 19 => 0xde10776fde0a3a45ddee4a8cddb835e9dda09034dd7a362cdd774f3fdd729c6edd4a2533dd2e1100dd1acfd1dd156479dc8c2deedc86e723dc711ea0dc404a56dc331ca6dbd5f4c0dbaefd73dba4b892db1b8096da5e0d86da54d56cda45ffc3da447ca2d9c707d9d9b34793d99b76ead9984439d8f6c28dd8af0c8ed801cf71d7ecf578d7d1066ad7b0afd5d7a547b1d7806947d775e161d76d70e7d75cce08d70c055fd6e942bbd6c76f17d694bbb3d61aff2cd5f2bbd5d5c70b38d5b2fa9ed5620d4dd53c467dd4cd5e99d48eede0d3dce3ffd3ca4879d3c53878d3988779d38a77c7d31e47c6d31cc598d3011eefd2ed4bbbd2ce36d3d2b9bc7bd2a19f05
  | 6, 20 => 0xe932b5cde908ee1ce8e2d05ee8ac5fd4e83b3bdfe832a85be82fa076e8228002e81228dae7eb92a8e6ea679ae6c6a498e6a3e1f4e689cb6ce6742d63e66d6b0ae5ee5c5be5e696c4e5dda909e5d8ff68e5ca48eee5c296c6e59f57d4e598f35be546899ce5444812e542f610e507d126e5004e88e4b4ac56e47faa4ae47030dae4109370e3918820e360b4e7e3451700e33301d0e32e73f5e3120e08e29091b2e28a5362e2692e97e21c3aa4e1fe0030e1bf96cce1933521e14a12a0e12b4448e11ef245e1091038e106812ce0c3a46ce07e4a0ce067eec2e061e65be0015e6edf580298df5374bddf23893adf0a453fde2b48bdde163402de15b8ecde13b04b
  | 6, 21 => 0xf50128d5f4e22f4df48d1ed8f4312f3bf3fdc3b5f3eaeba1f3dafe7ff3cf0c1ef3c22762f38dfe05f38566fef3521ca4f2ef1263f2ecd598f2e9132ef29c61d0f296c63cf27cacc5f24eee12f1d70920f1963a35f184b01af1385405f118a607f0c12065f02f1c02efeea7d8efcc3f19ef924ed6ef0e13f6eee49c29eed05fdfeec703b6eec1c242ee70bfd5ee70addeee484ac1ee086729edd55083ed7399e7ed3b2b25ed0946e0ecf0a546ece57c22ece3ed54ec48cb62ec40a78bebedbbdfeb856dbeeb735b7feb70c905eb6f2af6eb6d7619eb5f57cbeaca97baeaa23a4dea9b73f1ea715d8cea18acbfe9ffccc4e9eff5dce9c195fce957ad7ee945fffb
  | 6, 22 => 0xffef6679ffe9bb3bffe049f7ffcd5bcdffbed04cff982a3aff6cf4caff63f199ff62afe9fee8feb7fed977edfe3526a8fe1b79eefe08e54afdc28486fd4c8150fcf7cf8afccb5bb4fcc2d0acfc606629fc5b533efc5a6972fc24eccafc194883fbf151fefb7326b3fb3bb51ffb37048dfb2b683efb0411dcfae9871cfac1ce00fa407ab6fa2bfcc5fa2839c3fa0a95c6f9c3f837f9ba6bfdf95062c4f9276cabf923d1ecf8f2e134f8ce71c0f8b7fbc7f7e8d76ff777e805f71b9671f71b773df719df12f6f23eccf6d32e34f6b8ca74f66e610bf6561caff582fd0ff573c287f55b3fc5f55a79e4f5392904f51b0d51
  | 7, 0 => 0x1095f667108d6dfb107e9cd91073d4a3106456270f1d4f220f13f97e0ee46b7e0eaedc2b0e6bec110e3d41a10e239eb20df434990d8bff020cfc97570cefa10e0cb26ec30c6db15d0c5108db0c1f0e000c1508ab0bbdcae60b8506bb0b1211600ab417a50a8102840a4423ee0a37662809e50258092efea2090f95ba08ad806d089f33cb086460ee084bb7c307fa652907ca88f7072cc77206fc084b06edc883068b8800065f23a3065beee505fd5b9805c16e280580a2f704d5ab2904b5c5ac04971f27048961b6041f65f1040f9ee502dfa17f0298d1d7027df79d024753ff0233cdd80143c50100fce9f100d2cec200bf5a2e00a9b6ee00472e2600276699
  | 7, 1 => 0x22847708226410042208833d21bd913e21929846216e0155216351582151742e20c46e742061d50f20426ff6203d2ca4203c839220349f49201eedab2012dee11fe5ed231fd30aa21face0891e268b4a1dc4750a1d96888e1d2c03951cbeb3591ca63d3d1c4d369a1babc2941b75ba961abf489a1ab8ea191a8c5d501a6b01df19ffae0b1995accb18fbccf418723762184038d516f4bd9116beacff16be2ba416a993be1660a9ab162b893614ba503714b33fef148099ea145da40e143d2eea13d3d5aa13b45aae137a88fd1318f67212718a341252c7fe12518a1a11f189ee11d58a0811cf33d111bc967a1162bb26110e5d161109cf3b10ba07d310a735d6
  | 7, 2 => 0x317830773155c7bc311523a930f9371a30cbe07c30ad98653058c065302f7f702ff722cb2f7ab1342f3f17542e672da42e5ce8c32dd41b8d2dd3b0c72da2f9af2d9604fc2d15b2c82cec9af42c7a8afd2b60b1d12b5a38e42b3059cf2b2bdc5c2addca162ada44522ac462452aac4f872a9081922a7002102a25a1182a0b016e2a0ab14829a703d029999734293ab39028f9ea3a28d748e828b66c2d28a752cd2844556e27f476ae27bd9fd727b687b82783a86726e9630d269d98d625f1c52f25d677f72597ea112527789824fc49b024de89592458c7552452cdc4243361de2427675d241d4e53241544ca23c7684123453a87233e2fb2232b681522ecda2f
  | 7, 3 => 0x425fb333423d6f45421188b84203767241f7bc0441d1bbf641b38e97416bc30e40cfc2e240cf7f4240cad1fc405b27603faa0f863f904bf93f594dd23f3fdaf63f08f0b43ef8d7bc3e3740d13e325e973e1787fc3e0563833df6bcbe3d96b8da3d4cb3413d42492e3c87552c3beae5fe3bca0a203bb48dc83b4b41b53b2b78583ae7d0a73aca590b3a25176d38ed936338a530ae3882791f383cba103800e7bd37f376e33747a33c3728610b3726a6e33635668a35ee7aef35a0434c35847f2a3542839334ee3c5033efb1fa33cfe40333c0338b33ab47e9337bd49d33201ef3331a168c32f0feb8328c7aad327b491d3237c45431fb38f831e189b731b123d5
  | 7, 4 => 0x53c9293d53a382e3539eb8de52bcec675283cb5c51f3fa1b51940cc75153fc53513ad29950ce331750c8629350b4682e507949fc505828d05040efe95004196a4fed32064f89ea6c4f7b00dd4eaf84f14e0075444def34be4dbd02604cf333df4ce293504c8f8b814c7f67984c2c42b44c06b8254baae61a4b4314be4a9d762e4a3abaf44a11bb6049f6935349f314bd49d7509b49aa6efd49a63be64926913c490ff18948f3301948509f2348476cbe47cd49bb47b89e9c4769b00846e95f6c46e268c946aad186468a39f0467a579345dd3277455ae285453eb0fa45315ed045071e43443626984421c37643839dd5437ad2c4435117054318d0d442d74538
  | 7, 5 => 0x63f86b9f63e804d8635c6b7362ec02f962c48a1a62ab791062a9da60623737a86222d9da61e3275261ae995461959945613ba4616104fc9760f571d2608d6d446059882c6058469f603a407f600317915fa7d13f5ee98ae25ecc520e5ea5d7675e6e6bde5e099f4d5df407db5d1606c25cf912485c9d32895c64ad2c5c5f41475c5e339a5c49674a5bfab1675b06b72c5acdc93c5ac0007d5a9fccc95a2630c3598f40cb59199dcf58f343c758c48c98584e7c465800af9357fff4be5795b1c4577ec43256e5014556b6aa0b56a42bcf56816423566162e9565c8c945637f07a55e5e1475597d1b05547b9d854ebfe0954d31b005474257c5404d90853d9c157
  | 7, 6 => 0x78247a4177c869c377a4d5ec7778a69a7733446677255e1c77161f9975e3984675cfafc575a50a60758f9198753e177d74787b7f73c9d6b4734110bf7333f1ae7220167d721410dd720dae277202970771c040997189da48717442d67147ddb0709395f4704d82d86fde726c6f5bd5f76f2c12466f1dcb1d6e67fb316e1475e36dba8b396d9d83796d508f746d2c97716cbc1b146bdd55766bd916aa6b528ff76b51130e6b50e7f46ae617c06a7a24be6a154a566a108697698ccbd569312ed568d3848067e78b16672bcafc6645b3a5662d86e86628f90d66077b5565fdd91265ea6b2765cf800f65b1cc9d65440bea64de2bae648dba396424cfef64039550
  | 7, 7 => 0x898ed1d7896d46be89404f1a88a54dd58865dea0884a1a7e87d0b47b871cce66871a62ca868fea9e8654e00085a4aeb3856bdd2585678de2853f845b8533794e851cbea0850f19b08505f60184b43a9184a986b684941f5883cd53da83bb97e083b40fc9831a15d582859975823479d081e036f781c9af7b81a360e58115ff06811087fe80a0c4e6804e352d800c08e37f29db1a7ed86a567ec4ae837e584d187e26d7447df19bd27d7db69f7d76abdf7d483bb77ce1ccf97cd795267c70acdb7c4e6ee57c45ad7e7c30160c7c12c6ab7bbdec157ba446cd7b3afd9f7b301d977ae1cc027a3f5b7a7a3e34e079a3ccf5793b92217925775678ed8fab78e5caf7
  | 7, 8 => 0x9c296cd39c172ec79afd85b69ab8b7ce9a933c8e99eeea2499e249eb99cf20bc99a208f7997ef51b9949cbf999330d2b98eb3ddb98c0fff49847b04f983672d69831b2f19794ee85978f8c239716e5d6970e8abc96d76d9f96a2744c96402df996324b5195fd810195e9fbce95267c5e94f982ed94f7acee94f0857b94c9b8e9945f04c893dd017f93d864889387f3139306df019274261d926bdd13922d4f2d9224dfdb907c9566904ea41b901a8c90900c538b8fcdd41e8f8d1c798ee8e5178e2d73338dc45a808d69d10f8d13ca228ca504ad8ca0abdc8c2ce74c8c2983ba8bbdd7668b9539878b5ee6068b5e8acf8b0255648af4ea4189b7e9ab899b077d
  | 7, 9 => 0xafa94676af455a95af2e2725aec04cbbaebe3915ae9f33ceae7dab5fadeb8e97adbee75dad8192d2ad0ef62bacfc9db3acfa5fb3abd1ce00abadfb45aaca9169aab824efaaa2ac27aa923ab5a98c50e3a9578f43a9399454a9272e61a9219e7ba835d4b7a7e72ad3a77d2f0ea727e641a6b33699a659fc6ba5bbe715a547fd17a52eefeda50cd2f3a4ce7f55a49b422ba45ad57fa33b3f73a2daddbea2c412e4a264a4c8a2421a9da228bd1ea1e0e7dda1537116a13c7f5ea05598a79fa82ea49f6e672d9f58456f9f47bbb29f15bd259e7a808a9e1595ea9e0905099e0448249dcdfd5f9dc9e95c9d6fc8f59d4c0f8b9cd679fa9ccdd7609cc9eb919cb62c47
  | 7, 10 => 0xc3210f03c2605d6dc216fef1c200fca8c1d46443c18aba8dc11f18b5c0913df2c0804dacc05c9a54c0579f48c0162ac8c003e921bf8b44f0bf569422bf1e0518be855e35be713df6bdd53dcabdc03678bdb3e450bdac25f6bd8d1813bd27e8bbbd1e4c92bca54e74bc434c84bc2d8309bc1b571dbbd0007fbb8024b6bb1d02e4baf3eb10ba963ebeb9fe2550b9fa3e92b9cdc7a0b9586fefb8bf053ab8b0067bb7f033fdb7760c77b756617ab74b3e38b74203acb6c4d658b645ef01b6245d62b6149ba4b5e7039ab5ac9716b511a1d5b4f3c0b6b43a8cbdb4368c92b38e569bb32ec8b4b20d9da0b1928328b151fdb6b1503b6eb0d55eebb01eb719b01037e0
  | 7, 11 => 0xd5bfeeb8d5bea044d5917888d541c232d5067746d4cb7836d4a036c4d4823c91d3c8b82fd37a265ed3460116d29d4c98d29ce071d1fce127d1f178f1d14559c6d04b8feecfcea77fcfab6502cf14380ccee2f620cec24d60ce5e7691ce1679b9ce0c3e43cdffe65ccdf37e53cd974070cd5739facd44cd80cc576b08cc35c40ccbc63ce5cba5222acb54035dcafd6bbdcaf3b50fcaae8294ca80c7afca472c2aca3c7572c927175ac9202378c85a12cdc8261d77c81ab465c74e1866c74069bcc730abb0c71353fdc5dfd410c5c1d921c5906acac5622e4dc54ce7a6c54bd80dc5475b0fc4cc410ec4421c25c40e18f6c3f5a761c3c4d2fec3b49a7ac32c5e84
  | 7, 12 => 0xe5e68811e5c8a6d5e5bf0f32e4bbaa12e4a979f7e4716d0fe3b8f07de3451700e334c597e27d7739e26bf825e1933521e17d8ef4e173b94ee16a1d4de15485dbe1470e65e117b3d2e1077c27e0cf511de0655558e0015e6edeee27ecdec00046de5f78ecde00f521ddfaecbadde2ecacddba8595ddb835e9ddb3449cdd53a166dd3ef29adcfb0037dcccb1b4dcc7593ddcad4c27dcaa4c93dc657821dc2d1153dc07c560dbacb6aadbab524fdb44c7a0db399693dab80af6da86b7b4da1fed82d9a4faf1d9a2ad71d9984439d93dbef1d8e0665fd8d80e0bd8d24cefd8b486f5d8af0c8ed878299ed70322bed62ae13dd6046ff9d5fe3bfcd5ca0780d5c7ae39
  | 7, 13 => 0xf6a2d07af672b767f65560c0f62e76c6f5013eedf50128d5f4b826c9f48b452bf2efe03bf2e9132ef2bffb5af2bf0bd8f2b3260af2aa8548f2a2b254f226975ef2184e9af1ca359af1699345f15ea2bff101ad9ef0e60ae7f0cdc61bf0c2a293f0c12065f050fcfcf002dfd9efea776eefe7f471efa6e514ef860791ef0e13f6ef0811efeecf8610eeb392ddee4d150fee2bd2d8ee0a67aded80b709ed66da21ec8750edec2f8c84ebfb57f7ebedbbdfeb5f57cbeafad8feeae4bbcbeaddbe6fea3a2400ea18acbfe9e711a8e9bd5441e909a3aee8fc5d97e8f85e2ae8e3d4aae8b9b88ae8937318e7c27ad4e758e99fe6cbbc2ce6c6a498e6a3e1f4e64adac5
  | 7, 14 => 0xffe9bb3bffc22430ffbd0a64ff7b92f2ff63f199fd53b015fcf7cf8afc3620f5fbe120dafbdf5e92fbb216adfb75c936fb579f69fa9f5b04fa42ca62fa2bfcc5fa0265aef9bc3353f9ba6bfdf978b0ddf91bc0fbf8e49492f8d00aecf7d55f41f78bea83f76d0a1a
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410eb6149ba4b01037e0adbee75dabd1ce00aab824efa93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804e352d75e3984675a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e40cfc2e23e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x55555555000000003333ffff0000000033333333000000000fff0fff000000000f0f0f0f0000000000ffffff0000000000ff00ff000000000000ffff
  | 0, 1 => 0xff00ff00ff000000ff000000ff00000000ffffffff00000000ffff000000000000ff00ff0000000000f0f0f0f000000000cccccccc00000000aaaaaaaa
  | 0, 2 => 0x550000005500000050500000f0f00000333333333333000033330000333300000fff00000fff00000f0f0f0f0f0f00000f0f00000f0f0000050500000f0f
  | 0, 3 => 0xaaaaaaaaaaaa0000aaaa0000aaaa0000aaaa0000000000005555ffffffff0000555555555555000055550000ffff00005555000055550000555500000000
  | 0, 4 => 0xffff0000ffff0000ffff000000000000ff00ff00ff000000ff000000ff000000f0f0f0f0f0f00000f0f00000f0f00000cccccccccccc0000cccc0000cccc
  | 0, 5 => 0x550055005500550033333300333333003300ff003300ff0033003300330033000f0f0f000f0f0f000f000f000f000f0000ffffffffffff0000ffffffff0000
  | 0, 6 => 0xf000f000f000f000cccccc00cccccc00cc00cc00cc00cc00aaaaaa00aaaaaa00aa00aa00aa00aa005555550055555500550055555555550055005500ff00ff
  | 0, 7 => 0xffffff0000000000ffff0000ffff0000ff00ffffffffff00ff00ffff00ff0000ff00ff00ff00ff00ff00ff0000000000ff000000ff000000f0f0f000f0f0f0
  | 0, 8 => 0x5050f0f05050f0f0505050555555555050505050f0f0f0f0505050505050505033303330333033303030f0f03030f0f030303030303030300ffffff00ffffff
  | 0, 9 => 0xf000f000f000f000ccc0ccc0ccc0ccc0c0c0c0c0c0c0c0c0aaa0aaa0aaa0aaa0a0aaaaa0a0aaaaa0a0a0a0a0a0a0a0a05550555055505550505555505055555
  | 0, 10 => 0xf0f0f0f5f5f5f5f0f0f0f0f0fff0fff0f0f0f0f0f0f0f0f0f0f0f0f0f000f000f0f0f0f000000000f0f0f000f0f0f000f0f00000f0f00000f0c0f0c0f0c0f0c
  | 0, 11 => 0xfff0fff000000000fff00000fff00000ff00ff00ff00ff00f3f0f3f0f3f0f3f0f0fffff0f0fffff0f0ff0f00f0ff0f00f0f0f0fffffffff0f0f0f0ff0f0f0f0
  | 0, 12 => 0x22222222222222221515151515151515115511551155115511331133113311331111555511115555111111113333333311111111111111110fff0fff0fff0fff
  | 0, 13 => 0x33330000333300003300ff003300ff0033003300330033003030f0f03030f0f030303030303030302a2a2a2a2a2a2a2a22aa22aa22aa22aa2222aaaa2222aaaa
  | 0, 14 => 0x3333ffff000000003333cccc3333cccc33333333ffffffff33333333cccccccc333333333333ffff333333333333333333333333333300003333333300000000
  | 0, 15 => 0x44cc44cc44cc44cc44444444cccccccc44444444444444443f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c33ff33ff33ff33ff33cc33cc33cc33cc3333ffff3333ffff
  | 1, 0 => 0x55550000ffff00005555000055550000554455445544554455005500ff00ff0055005500550055005050f0f05050f0f050505050f0f0f0f05050505050505050
  | 1, 1 => 0x55555555555555555555555555550000555555555500550055555555505050505555555544444444555555550000000055555500555555005555505055555050
  | 1, 2 => 0x5555ffff5555ffff5555aaaa5555aaaa55555555ffffffff55555555aaaaaaaa5555555577777777555555555f5f5f5f5555555555ff55ff555555555555ffff
  | 1, 3 => 0x88008800880088008080808080808080777777777777777766666666666666665f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a55ff55ff55ff55ff55aa55aa55aa55aa
  | 1, 4 => 0xa0a0a0a000000000a0a00000a0a00000a000a000a000a00099999999999999998888aaaa8888aaaa888888888888888888888888000000008888000088880000
  | 1, 5 => 0xaa00aa00aa00aa00aa00aa0000000000aa000000aa000000a8a8a8a8a8a8a8a8a5a5a5a5a5a5a5a5a0a0f0f0a0a0f0f0a0a0aaaaa0a0aaaaa0a0a0a0a0a0a0a0
  | 1, 6 => 0xaaaa8888aaaa8888aaaa5555aaaa5555aaaa0000aaaa0000aaaa000000000000aaa0aaa0aaa0aaa0aa88aa88aa88aa88aa55aa55aa55aa55aa00aaaaaa00aaaa
  | 1, 7 => 0xaaaaaaaa55555555aaaaaaaa22222222aaaaaaaa0a0a0a0aaaaaaaaa00aa00aaaaaaaaaa0000aaaaaaaaaaaa00000000aaaaaa00aaaaaa00aaaaa0a0aaaaa0a0
  | 1, 8 => 0xaaaaaaaaa8a8a8a8aaaaaaaaa0a0a0a0aaaaaaaaa0a00000aaaaaaaaa000a000aaaaaaaa88888888aaaaaaaa88880000aaaaaaaa88008800aaaaaaaa80808080
  | 1, 9 => 0xaaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0aaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaaaa0aaa0aaaaaaaaaa88aa88aaaaaaaaaa00aa00aaaaaaaaaa000000
  | 1, 10 => 0xaaaaaaaaffaaffaaaaaaaaaafafafafaaaaaaaaaeeeeeeeeaaaaaaaabbbbbbbbaaaaaaaaafafafafaaaaaaaaaaffaaffaaaaaaaaaaaaffffaaaaaaaaaaaaaaaa
  | 1, 11 => 0xafaf0f0fafaf0f0faaffaaffaaffaaffaaffaaff00ff00ffaaffaaaaaaffaaaaaaaaffffaaaaffffaaaaffff0000ffffaaaaaaaaffffffffaaaaaaaaffffaaaa
  | 1, 12 => 0xc000c000c000c000bbbbbbbbbbbbbbbbbbbbbbbb33333333bbbbaaaabbbbaaaabb33bb33bb33bb33afafafafafafafafafafafaf0f0f0f0fafafaaaaafafaaaa
  | 1, 13 => 0xcc00cc0000000000cc000000cc000000c8c8c8c8c8c8c8c8c3c3c3c3c3c3c3c3c0c0f0f0c0c0f0f0c0c0c0c0c0c0c0c0c0c0c0c000000000c0c00000c0c00000
  | 1, 14 => 0xcccc3333cccc3333cccc0000ffffffffcccc0000cccc0000cccc000000000000ccc0ccc0ccc0ccc0cc88cc88cc88cc88cc33cc33cc33cc33cc00cc00cc00cc00
  | 1, 15 => 0xccccccc0ccccccc0ccccccc0ccccc0c0cccccc88cccccc88cccccc00cccccc00ccccc0c0ccccc0c0cccc8888cccc8888cccc8888cccc0000cccc4444cccc4444
  | 2, 0 => 0xcccccccccccc8888cccccccccccc0000cccccccccc00cc00ccccccccc0c0c0c0cccccccc88888888cccccccc33333333cccccccc00cc00cccccccccc00000000
  | 2, 1 => 0xccccffffccccffffcccceeeecccceeeeccccccccffffffffccccccccffccffccccccccccccccffffcccccccccccccccccccccccccccccc00ccccccccccccc0c0
  | 2, 2 => 0xdddddddddddddddddddd5555dddd5555dd55dd55dd55dd55d5d5d5d5d5d5d5d5cfcfcfcfcfcfcfcfcfcf0f0fcfcf0f0fccffccffccffccffccff00ffccff00ff
  | 2, 3 => 0xeccceccceccceccceaeaeaeaeaeaeaeaeaeaeaeac0c0c0c0eaeaeaeaaaaaaaaaeaeaeaea00000000eaeaaaaaeaeaaaaaeaaaeaaaeaaaeaaae0e0e0e0e0e0e0e0
  | 2, 4 => 0xeeaaeeaaeeaaeeaaeeaaeeaacc00cc00eeaaeeaaaaaaaaaaeeaaeeaa00000000eeaaaaaaeeaaaaaaee00ee00ee00ee00ececececececececececececcccccccc
  | 2, 5 => 0xeeeeaaaacccc0000eeeeaaaaaaaaaaaaeeeeaaaa00000000eeee0000eeee0000eeeaeeeaeeeaeeeaeecceecceecceecceecceecccccccccceecccccceecccccc
  | 2, 6 => 0xeeeeeeeeaaaaaaaaeeeeeeee00000000eeeeeeeaeeeeeeeaeeeeeeaaeeeeeeaaeeeeeaeaeeeeeaeaeeeecccceeeecccceeeecccccccccccceeeeaaaaeeeeaaaa
  | 2, 7 => 0xf000f0f0f000f0f0f000f000fffffffff000f000f000f000f000f00000000000f0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeeeecceecceeeeeeeecccccccc
  | 2, 8 => 0xf0f0000000000000f0e0f0e0f0e0f0e0f0c0f0c0f0c0f0c0f0c0f0c0f000f000f0a0f0a0f0a0f0a0f050f050f050f050f00ff00ff00ff00ff000fffff000ffff
  | 2, 9 => 0xf0f0f0f000000000f0f0f0c0f0f0f0c0f0f0f000f0f0f000f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f0a0a0f0f00000f0f00f0ff0f00f0ff0f00000f0f00000
  | 2, 10 => 0xf0f0f0f0f0f00000f0f0f0f0f0c0f0c0f0f0f0f0f0a0f0a0f0f0f0f0f000f000f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f00f0f0f0ff0f0f0f00000f0f0
  | 2, 11 => 0xf0faf0faf0faf0faf0f3f0f3f0f3f0f3f0f0fffff0f0fffff0f0f0f0fffffffff0f0f0f0fffff0f0f0f0f0f0f0fff0fff0f0f0f0f0f0f0f0f0f0f0f0f0f0f000
  | 2, 12 => 0xf5f5f0f0f5f5f0f0f5f55555f5f55555f555f555f555f555f3f3f3f3f3f3f3f3f3f3f0f0f3f3f0f0f333f333f333f333f0fff0fff0fff0fff0fff0f0f0fff0f0
  | 2, 13 => 0xfaaafaaaaaaaaaaafaaafaaa00000000faaaaaaafaaaaaaafa00fa00fa00fa00f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0f8f8f0f0f8f8f0f0f5f5f5f5f5f5f5f5
  | 2, 14 => 0xfafa0000fafa0000faf0faf0faf0faf0faf0faf0f0f0f0f0faf0f0f0faf0f0f0faeafaeafaeafaeafaeafaeaf0c0f0c0faaafaaafaaafaaafaaafaaaf000f000
  | 2, 15 => 0xfafafaaafafafaaafafaf0f0fafaf0f0fafaf0f0f0f0f0f0fafaeaeafafaeaeafafaaaaafafaaaaafafaaaaaf0f00000fafaaaaaaaaaaaaafafaaaaa00000000
  | 3, 0 => 0xfcccfcccccccccccfcccccccfcccccccfc00fc00fc00fc00fafafafafafafafafafafafafafaf0f0fafafafaf0f0f0f0fafafafaaaaaaaaafafafafa00000000
  | 3, 1 => 0xfcfcf0f0f0f0f0f0fcfcccccfcfcccccfcfcccccccccccccfcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0fcf0f0f0fcf0f0f0fcccfcccfcccfccc
  | 3, 2 => 0xfeccfeccfeccfeccfeaafeaafeaafeaafcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcccccccccfcfcfcfc00000000fcfcf8f8fcfcf0f0fcfcf0f0fcfcf0f0
  | 3, 3 => 0xff00aa00ff000000ff0000ffff0000ffff000000ffffffffff000000ff000000ff00000000000000fefefefefefefefefefef0f0fefef0f0fefeaaaafefeaaaa
  | 3, 4 => 0xff00ff0000ff00ffff00ff0000000000ff00fc00ff00fc00ff00fc00ff00f000ff00f000ff00f000ff00ee00ff00ee00ff00cc00ff00cc00ff00aa00ff00aa00
  | 3, 5 => 0xff00ff0fff00ff0fff00ff00ffffffffff00ff00ff00ff00ff00ff00ff00f000ff00ff00ff000000ff00ff00f000f000ff00ff00cc00cc00ff00ff00aa00aa00
  | 3, 6 => 0xff555555ff555555ff33ff33ff33ff33ff333333ff333333ff0fff0fff0fff0fff0fff00ff0fff00ff0f0f0fff0f0f0fff05ff05ff05ff05ff00ffffff00ffff
  | 3, 7 => 0xffaa0000ffaa0000ffa0ffa0ffa0ffa0ffa0ffa0ff00ff00ff88ff88ff88ff88ff88ff88ff00ff00ff88ff00ff88ff00ff55ff55ff55ff55ff55ff00ff55ff00
  | 3, 8 => 0xffaafeaaffaafeaaffaafaaaffaafaaaffaafaaaff00f000ffaaeeaaffaaeeaaffaaaaaaffaaaaaaffaaaaaaff000000ffaaaaaaaaaaaaaaffaaaaaa00000000
  | 3, 9 => 0xffc0ffc0ff00ff00ffc0ff00ffc0ff00ffaaffaaffaaffaaffaaffaaff00ff00ffaaffaaaaaaaaaaffaaffaa00000000ffaaff00ffaaff00ffaaff00ff00ff00
  | 3, 10 => 0xffccfcccffccfcccffccf0c0ffccf0c0ffcceeccffcceeccffcceeccffccccccffccccccffccccccffccccccccccccccffcc0000ffcc0000ffc0ffc0ffc0ffc0
  | 3, 11 => 0xffccffccff00ff00ffccffccccccccccffccffcc00000000ffccffc0ffccffc0ffccff88ffccff88ffccff88ffccff00ffccff00ffccff00ffccff00ff00ff00
  | 3, 12 => 0xfff0ff00ff00ff00fff0faf0fff0f0f0fff0f0f0fff0f0f0fff0f0f0f0f0f0f0fff00000fff00000ffeeffeeffeeffeeffeeaaaaffeeaaaaffccffccffccffcc
  | 3, 13 => 0xfffafffafffafffafffaf0f0fffaf0f0fffaaaaafffaaaaafff0fff0fff0fff0fff0fff0ff00ff00fff0fff0f0f0f0f0fff0fff000000000fff0ff00fff0ff00
  | 3, 14 => 0xffff0000ff000000ffff0000f0f00000ffff0000cccc0000ffff0000aaaa0000ffff00000000ffffffff000000000000fffcfffcfffcfffcfffcf0f0fffcf0f0
  | 3, 15 => 0xffff333333333333ffff0f0fffff0f0fffff0f0f0f0f0f0fffff00ffffff00ffffff00ff00ff00ffffff0000ffffffffffff0000ffff0000ffff0000ffcc0000
  | 4, 0 => 0xffff8888ffff0000ffff5555ffffffffffff5555ffff5555ffff5555ffff0000ffff555555555555ffff555500000000ffff5500ffff5500ffff3333ffff3333
  | 4, 1 => 0xffffaaaaaaaaaaaaffffaaaa00000000ffffaa00ffffaa00ffffaa00ffff0000ffffa0a0ffffa0a0ffffa0a0ffff0000ffffa000ffffa000ffff8888ffff8888
  | 4, 2 => 0xffffaaaaffff8888ffffaaaaffff0000ffffaaaaffaaaaaaffffaaaaff00aa00ffffaaaafafaaaaaffffaaaaf0f0a0a0ffffaaaaeeeeaaaaffffaaaacccc8888
  | 4, 3 => 0xffffc0c0ffff0000ffffc000ffffc000ffffafafffff0f0fffffaaaaffffffffffffaaaaffffaaaaffffaaaaffffaa00ffffaaaaffffa0a0ffffaaaaffffa000
  | 4, 4 => 0xffffccccffccccccffffccccccccccccffffcccc00000000ffffccc0ffffccc0ffffcc88ffffcc88ffffcc00ffffcc00ffffcc00ffff0000ffffc0c0ffffc0c0
  | 4, 5 => 0xffffeeaaffffcc00ffffeeaaffffaaaaffffeeaaffff0000ffffee00ffffee00ffffeaeaffffeaeaffffeaeaffff0000ffffccccffffccccffffccccffff0000
  | 4, 6 => 0xfffff000fffff000fffff000ffff0000ffffeeeeffffeeeeffffeeeeffffccccffffeeeeccccccccffffeeee00000000ffffeeeaffffeeeaffffeeaaffffeeaa
  | 4, 7 => 0xfffff0f0fff0f0f0fffff0f0ff00f000fffff0f0fcfcf0f0fffff0f0fafaf0f0fffff0f0f0f0f0f0fffff0f000000000fffff0c0fffff0c0fffff0c0fffff000
  | 4, 8 => 0xfffffafafffff0f0fffffafaf0f0f0f0fffffaaafffffaaafffffaaafffff000fffffaaaffff0000fffff0f0fffff0f0fffff0f0fffff000fffff0f0ffff0000
  | 4, 9 => 0xffffff0000000000fffffeaafffffeaafffffcfcfffffcfcfffffcfcfffff0f0fffffcf0fffffcf0fffffcf0fffff0f0fffffc00fffffc00fffffafafffffafa
  | 4, 10 => 0xffffffaaff00ff00ffffffaa00000000ffffff00ffffff00ffffff00fffff000ffffff00ffff0000ffffff00ffccff00ffffff00ff00ff00ffffff00cccccc00
  | 4, 11 => 0xfffffff0fffffff0fffffff0fffff0f0fffffff0ffff0000fffffff000000000ffffffccffffffccffffffaaffffffaaffffffaaffffff00ffffffaaffff0000
  | 4, 12 => 0xffffffff88888888ffffffff88880000ffffffff55555555ffffffff33333333ffffffff0f0f0f0fffffffff00ff00ffffffffff0000ffffffffffff00000000
  | 4, 13 => 0xffffffffc0c00000ffffffffc000c000ffffffffaaaaaaaaffffffffaaaa0000ffffffffaa00aa00ffffffffaa000000ffffffffa0a0a0a0ffffffffa000a000
  | 4, 14 => 0xfffffffff000f000fffffffff0000000ffffffffeeeeeeeeffffffffccccccccffffffffcccc0000ffffffffcc00cc00ffffffffcc000000ffffffffc0c0c0c0
  | 4, 15 => 0xffffffffffaaffaaffffffffff00ff00ffffffffff00f000ffffffffff000000fffffffffcfcfcfcfffffffffafafafafffffffff0f0f0f0fffffffff0f00000
  | 5, 0 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffaaaaffffffffffff0000fffffffffff0fff0ffffffffffccffccffffffffffcc0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x98222758d04a0e578cd5948a2106b5594a0e579190a4a0e468cdad490a0e6b5064
  | 5, 0, 0 => 0x26095e165650a5002608ddd0428d0500260859ad4281050026090dad5650a500260859ad5650a500260955d6428d0500283841ad5650a5982427e5a4428d060026085959428305002607e5ad428ab5982427e5ad4d4ff6002606b50a06816500260859e66b50a5002607e5ad4289a5001f969d59428d050027c955c35650a5
  | 5, 0, 1 => 0x26090a1b6b506500260859ec4f50a500260829ad6090a5002839460f5650a50027e94e42428d05002609564274cd0500260859ad564625982427e5ad49cfb60026d7e5cc6090a500247859ad4280d500260859ad60d0a500283839ad42855500260859ad6410a50026091a337e5ad500260859da5650a5002607e5ec5c10a5
  | 5, 0, 2 => 0x260966476b50a5002608a1d9564d05002606b559428b65002738a5ad640d050026091e166b50a5002607e5ad5649c5002748a21b6b5595002607e541428d05002607e5ad564a45002607e5cc609385002836b5594281c50028394642428d059822186dad5650a600277861ad5650a5982427e5ad49d0a6002166b50a1540d5
  | 5, 0, 3 => 0x260909f97313850027c859ad5650a500260859ad5a90a5002607e559340795002607e5cc608725002609061b6b50a5982427e5ad4990a6002607e5bd6090a5002608b5ad5650a500260859ad4281150026085959428dd500260859ad4285559825d86dad5650a600260859824283b50026090a1b7650a500277859ad5650a5
  | 5, 0, 4 => 0x26095e467e50a500228839ad5650a500260859ad428165002606b55942896500260859ad565205001f96b5824e00d5002738a61b6b5595002607e5cc5652a500260831cc5650a500267859ad5650a500260859ad5647e500260859594288450026090a164283b5982427e5ad4950a6002107e5ad56500500225859ad5650a5
  | 5, 0, 5 => 0x9824a7e5ad428d06002605650a0ec1a500260859594e03b5002608ddec620d0598253909ad428ba600260859ad5f50a59822e885ad5650a6002607e50a3405d50028391a0e6b50a5982307e5ad5650a6002607e5cc5d50a5001f9731824280d50028389a1b6b5595972427e5ad428ba6982427e5ad5c10a600283839ad565065
  | 5, 0, 6 => 0x260859ad565065002607e5a53ecd05002605650a3403e500260859591c83b5002607e5cc6090a5002608ee166b50a50026094a42428d05002608ddeb428d050026067959428d050027c9561b5650a5002606b55934076500260859e56b50a5002607e5ad5c90a500260859ad654ea50026090a29764d05002607e5ad609385
  | 5, 0, 7 => 0x2607e5ad4e045500260859ad428815982427e5c56b50a69824e7e5ad5650a6002608a9ad5650a5002606b549428d059825486dad5650a600260859d36b5595001f96b559340745001ad5650a3402850026091a166b50a5002607e5bb56538500260859ad5510a50026089a166b559598258859ad5650a6002609659f5650a5
  | 5, 0, 8 => 0x2165650a0ec0d59825590a0e6b50a600279859ad53d0a50027c955e5428d0500283851ad5650a5002838ee266b4d0500283839594283b5002607e5cc428455001f9731594e00d5002606b5824281a5002607e5e056526500260859ad60938500232859ad5650a59825886dad5650a6002607e5cc56529500260859d95650a5
  | 5, 0, 9 => 0x260859ad42822598253909a3428d060026b859ad5650a5002607e5cc56538500260859ad564e5500260909ad4281a50027e859a65650a50026090a166b5385002609563e428d05982317e5ad5650a698254909ac428d0600260859ad428e1500260859ad608725002738a5d9564d05001f96b55942894500260859cc6090a5
  | 5, 0, 10 => 0x9825390a1b6b50a600260859ad6450a50026d859ad5653859822f7e5ad5650a6002777e5ec5c50a598247859cc6b50a60027e94e1b5650a598242805ad428d060026090a166b47250027c955d3564d0598242889ad428ba6002609564275cd0500260859594283b50026090a167310a5002607e582428305982427e5ad3fcba6
  | 5, 0, 11 => 0x2607e5cc565395002607e5cc4e05550026090a22780d05002607e5d63c0d0500260859ad5d50a5002166b5824280d5982427e5ad4910a6002606b5594e01a50026d859cc5650a5002607e5ad6086250026081dad56538500260859ad62159500260859ad5150a5002839461b5650a5002327e5ad564fa500260859ad5652a5
  | 5, 0, 12 => 0x2607e5ad3b0d0500260876166b50a500260859ad6090a5002608a5d9640d0500242859ad4280d5982427e5ad4d50a600260859d46b559500260946165650a598242885ad428d06002608590a1543b5002606b5591c81a50028390a0e6b50a500260731594281a500260859cc5653850026091e164283b50027390a1b6b50a5
  | 5, 0, 13 => 0x2607e5ad6551d59824a885ad428d0600274859ad56500500260859ad565315001f36b559428d0500260955e574cd05002607e5594e030500260955c25650a50027490a286b4d05002777e5ec620d059822f859ad5650a6002607e5593c4d0500260859cc564725002608e1ad428d05982166d1ad5650a600260859bd5650a5
  | 5, 0, 14 => 0x260859ad428455002166b5594e00d50028394626564d0500260909ad5e90a5002607e5ad60920598242889a3428d06002608a5ad5652f500260859ad5652950026095e337e5595002839463b428d0500260859bb5650a50026090a166b50a5002608d1ad564f95001f95650a3403c5001f96b559408d0500260859fe6b50a5
  | 5, 0, 15 => 0x2166b5591c80d500216731594280d50027390a296b4d050026091df96b5385002606b5824e0275002607e5ad3407b59822d7e5ad5650a600283839ad5647250020e6b559428005001f96b559428bf5002838ce1b6b5595002838ce0e6b559500260911ad5650a5002607e5cc564625002607e5a33fcd05001ad5650a0680d5
  | 5, 1, 0 => 0x28086dad5650a500260859cc5650a5002608ce166b5595002606b50a3405a50026090a1a6b50a50028390a266b4d050026091df97310a50026073182428275002606b5594281a50026091dad5290a500260859ad56538598253859ad5650a6002607e5ad5a93850028389a0f6b5595981f96b559428bf6002607e5824e03b5
  | 5, 1, 1 => 0x982427e5c76b50a69822e7e5ad5650a6982427e5ad6590a6002606b5593dcd050026091dad4281a50026091e166b538500260859ad5f90a5982427e5ad4ad0a6002607e559428b15002608ddad4790a500273859ad5650a5002778ddec428d0500260859c85650a59825386dad5650a60027c95642428d0500260859ad564725
  | 5, 1, 2 => 0x28395e1b5650a50028395e0e5650a598258909ad428d06982428c1f96b50a600260859cc428555001f96b50a340585002607e559428985002738a5ad56530500283839ad5650a50026091e166b47250027d95642428d050026091e167310a50020e7e5ad56507598254909ad428d06002606b50a1541a500260859ad4e0555
  | 5, 1, 3 => 0x982427e5ad4d10a6982166b5594280760020e7e5ad565065982427e5c76950a600260859e0564f0500260861ad5650a5001f96b551428d05982427e5c46b50a69821b805ad5650a6002166b5594280d5982427e5ad3f8d0600260731594e027500260859ad1c85559821b7e5ad6290a6
  | 6, 0, 0 => 0x2427e5ad340720358009b5f96b5592e872600260781593c0d009d800981f96b5785650a6002608f9f96b50a3418009821b6b5592d4726002607e5cc6090a341a60909f96b50a3fcd07001f95650a3403b035a6086df96b5594281770026090a166b559429800981f956510428d06002777e5ad5510a3418009821b6b5591c827600260859ad5650a035800981f96b559428c56
  | 6, 0, 1 => 0x981f96b559428d0215c00981f96b5592547260026086df9564720ed800981f96b5594e08f6982427e5ad428fc341c00981f96b50a384d060027e94df95650a341800982557e5d3564d0600260899f96b4d0155800981f96b582340726002608ee1b7e5ad429800981f96b559428c26002798e9f96b50a3418009820a6b559428ba600260428d00ec27089800981f973159428956
  | 6, 0, 2 => 0x1f96b5594a8d00358009f9f969959428d0600260909f96b538341800981f96b546428d06002607e5ad428cc155a6094e427e5ad428d0700260921f96b50a2a18009821b7e5ad565066981f97b13d428d0155c00981f96b575428ba6002607e5ec5c53d429800982487e5ad428b86001f96b582428ba035800981fe6b50a340116002607e5e0685593418009fa6095642428d06
  | 6, 0, 3 => 0x26086df96b554429800a0e517c959428d0600260909e36b50a3418009822686df96b5596002607e5ad5650a2f1800981f96b559428dc6982427e5ad400fb341c0000260859ad5650a5002607e5ad61d593418006b559428270780d6002607e5cd6b5594a98009820b7e5ad6110a6002607e5d36b4d0155800981f96b559394d06982427e5ad62d0a341c00981f96b5594cd0a6
  | 6, 0, 4 => 0x2606b50a2e85509d8009824686df96b50a6002607e5ad5a50a341800981f96b559428186002607f9f96b4d01c9800981f9731594e0ba60026091a0e7e5ad429a607e5b86b559428d07001f96b588564d0035800982166b559428cc600260859ad5650a3c1a60909f96b5a6428d07001f96b545428d0035800982057e5ad564f860026086dad5f90a2d5800a0e517e559428d06
  | 6, 0, 5 => 0x26086df974dad565800981f9791ad428d060026095559428d0101800981f96b559428666002607e559428de0cd800981ad6110a2a0276981f96b5715650a125c009f1f974dad564d06002607e5d9428d0155800981f9731594288f6002607e5ad5652e429800982427e5d76b4d06002606b559428d009d800981f96b50a3402260026083df96b5591c9800981f96b5594bd0a6
  | 6, 0, 6 => 0x2607e5c06b559429800981f96110a2a03b600260909f96b53a289800982517e559428ba6002607e5ad5651a429800982376b54f428d06002607e559428d00ed8007e5cd5650a2bc0d60026085df96b559429800982427e5cc428d06002607e50a2e8550ed800981f96b50a34042600260955f75650a341800981f96b55923c726002607e5e0514f0341a60859f9731ad5650a7
  | 6, 0, 7 => 0x260909f96b508341800981f96b5735650a6002607f9ad428d0145800981f96b5594284b6002057e5ad5650a035800982166b55953d0a6002607e5ad6090a2e9800982427e5c36b50a6002427e5ad428ba0358009821b7e5d95650a6002777e5ad5c559429800981ad6410a3402760026085959428ba0ed800981f96b597564d0600260815ad5650a219800982427e5ad340726
  | 6, 0, 8 => 0x2607e5ad5650a28d800981f96b5594a8d06002607e590428d00ed8009820c6b559428d06002839821b6b50a155800981ad5ed59428276002607e5cc6b5594e1800981f96b571428556981f96b559428d0119c00982427e5ad49d0a6002607e5cc564ba1c9a607e5b46b559428ba70028383df26b559429800981f96f559428ba6002737e5ad5650a23da608c21b7e5ad5650a7
  | 6, 0, 9 => 0x982427e5dc6b50a341c009a5f96b559428ba600260909f96b530429800a0df56b559428d06002607e5ad565312e9800a0df26b5594288f6002607e5cc5650a325800995f96b5594288a6002606b559428270798009ce427e5ad428d06002607e5ad5650a2a5800981ec4f50a340276002607e5ad428220798009824286dad5210a6982427e5ad49d0a3c1c00981f96b57e4288f6
  | 6, 0, 10 => 0x2607e5ad428550658009d1f96b559418d06002607e5594283b0798007e5ad5650a35c0d6982428a1ad5650a341c00a0e427c9ad428d0600260955d15650a3418009d1f96b559400ba6002607e5ad564c91c9800981f95ed594283b6001f96b559428d90358008ca1b7e5ad5650a6002607e5ad62159341800981f96b545428d060026086dad5650a3318006b50a3405509c0d6
  | 6, 0, 11 => 0x21b6b55942827035800981f96b5883a8d060026087dad5650a341800981f96b559318726002517e559428d0035800981f96e959428d0600260915f96b559429800982166b5594283b6001f96b559428c3035a60955ad5650a3405179821b7e5cc6b559429c00981f96b563428d06001f9428d01543b03580098229765593d4d0600260909f96b51e429800981fe7e5ad428ba6
  | 6, 0, 12 => 0x2607e5cd5b1594298009e61b7e5ad53d0a6982427e5a668d0a341c00982166b559428b56002607e5ad565283418000026091e166b50a50021b6b559428b5035800982376b559340726981f96b559428d901dc00981f973559428af600260829ad5650a341800981f96b159428d0600260859ad5650a09d800871f96b5594280d6002608f5f96b50a341800981f96b5594288b6
  | 6, 0, 13 => 0x982427e5ad428f02e9c00982057e5ad5650a600260956426b4d01c9800982167e5594283b6002607e5ad564f823d800981f96ed59428ba60027e7e5a6428d0155800981f9735ad6090a6001f96b5594289503580086df95650a0ec0d600260909f96b50a2e9800981f96b559428c0600260859ad5650a289800981f96b542428d06002607e5ad5d50a3418007e5ad6090a3400d6
  | 6, 0, 14 => 0x2607e5ad428d0209800981f96b559398676002606b5594288a09d800981f96b5594a4ba69821b7e5ea6b559429c00981f96b5594288c60026086dd16b5594298007e5ad5650a364086002776b559428d009d800981f96b559428cb6002607e5ad5650a2ed80000260859ad428555002607e5ad5650a34d800981f97b1884f4d069824b909f96b50a341c00981f96b559428e46
  | 6, 0, 15 => 0x2607e5ad23c7215580083df96b5594280d6002607e5ad66159429800981f96b559428e06002606b50a340270458007f9f96b50a3400d600260845f96b559429800981f96b559428d96002777e559428d00ed800981ad5410a340276001f96b55c428d00298009fa1b7e5a65650a6002607e5ad428d0171800981ad428d0154276002607e5e056522341800981f9731594e0d06
  | 6, 1, 0 => 0x27c6b559428d009d8009bdf96b559428d06002607e5ad5650a30d800981f9428d01543b600260909f9719ad429800981f97ad3d428d06981f96b55949d0a195c00981f96b50a2e84569824286df96b5a6429c0098255671594288f6002607e5ad56539325800981f95650a2283b6001f96b5594e0ba035800981f96b555428d06002607e5ad5650a35d800981f973959428d06
  | 6, 1, 1 => 0x2427e5ad428d0035800981f96b574428d060026d7e5ad5650a2e9800982165650a3403b60026086dad5650a2d5800981ad4288f09c22600260871f96b5594298009821b6b55942827600260956426710a341800982166b5594e10a600260839ad5650a09d8009821b7e5ad42822600260945f95650a3418007e5ad5650a23c0d6002607e50a3403b045a607e5ad654ea3408f7
  | 6, 1, 2 => 0x2607e5ad564d01cd800981f96f559428d06002607e5ad5650a2558009823b899f96b4d060026086df95650a0eda6086df96b5a15650a700260839f95650a0ed8007e5ad5650a340046002607e5b6564d01b5800981f9795d36b4d060027c7e559428d00eda60909f97a5ad428d07002607e5ad6090a341800982376b559428ba6002607e5ad5653a2c9800981f9709ad5650a6
  | 6, 1, 3 => 0x260956426b50a2e9a8398255909ad428d07002606b50a154270798009824286df96b4726002607e5ad5652b429800982147e5ad5650a6002605650a23c3b09d800982166b582428ba60026086dbf6b559429800982426c1ad428d06002607e5cc564d01c98009ddf96b588564d06002607e5ad4a8d0155a607e5b46b559428d07002839d21b6b559429800981f9781593c08f6
  | 6, 1, 4 => 0x1fa6b559428d003180098242428d00ec276001f96b50a36455035a60909f96b50a340077002606b50a340aa09da60909f9765ad428d07002607e5ad56531341800981f96b58834055600260935f96b4fb341a6086df96b55949d0a700260909f9780f03418009f9f95650a3403d6001f96b559428ba229800981f9565013403b6001f973159428ba035800981fd7e5ad428d06
  | 6, 1, 5 => 0x284839f96b559429800981f96b559428686002607f9f96b50a341800981f96b5965650a600260859ad5650a1c98007e5ad5650a3240d6002607e5ad565271c9800981f96b559418cc60026086df96b5594a98009d1f96b559400d0600260909ad6310a341800981f95850a340376982507e5ad5650a341c00982427d9ad428d06002607e5c36b5591c98007e5ad564ba1c80d6
  | 6, 1, 6 => 0x2839fa1b6b55942980098229564f53403b6002607e5ad565301c9800981f97350a2bc556002607e5ad5653a2758009821b7e5ad62159600260859ad5650a2bd800981f95650a3402d60026086df96b545429800981f96b559438d06002737e5ad564d01c9800981f96b5594e0ba6982237e5ad5650a341e6094df96b559428ba7002607e5c16b5594298009820f7e5ad5650a6
  | 6, 1, 7 => 0x2607e5ad5651e1c9800982427e5ad428d0600260815f96b50a155800982286b5593d4d06002607e5ee6b50a3418008ddad5650a3400d6002837c9ad564d01c98007c9ad5650a340006002608a5f9765593418007e5ad5650a3180d6002607e5ad564d00558007e5ad5650c3400d6002607e5ad5650a23da60909f96b4fb3c0d07002607e5ad5f8d01c98007e5ad5650a3d8d06
  | 6, 1, 8 => 0x2607e5ad565293418009a1f96b559428d060027e7e5aa5650a341800982167e5ad6090a6002607e5cc5650a2e9800981f973159428ae6002607e5ad6410a23d800a0e606b559428196002737e5ad5653042980098242859ad428ba600255909ad428d0035a6090a227e5ad428d070026090a1b6b50a3d5a60909f96b50a3c0d07002607e5bb5650a3418007e5ad56500340056
  | 6, 1, 9 => 0x982307e5ad5650a3c1c00981ad5650f340206981f96b559428d015dc00981f96b5824e90a6002607e5f06b50a341a60909f96b5aa428d07002607e5ad5650e079800982307e5ad5650a6002607e5ad428e0155800981f96b582428a76002607e5ad564ba1c9800981f96b50a364556002608a21b6b559429800981f96b584565386002607e5ad564d01fd800982527e559428d06
  | 6, 1, 10 => 0x26086dad4285509d800981f972159428ba6002607e5cd6b5594e1800982517e50a340556001f96b50a23c55035800982427e5ad5ed0a6002607e5e0564fc341a6093e1b7e5ad5650a7002607e5ad428c3155800981f96b50a340456002839821b6b5594198007e5ad565383400d6002607e5ad5650a325800981f97b13d4288f698230889f96b559429c009d260859ad5650a6
  | 6, 1, 11 => 0x2607e5ad5650a319800981f96b512428d06002606b559428d004d800981f96b559430d06002607e5ad5650a131800981f96b50a3acd06002607e5cd5650a3258009b5f96b50a2e8556002607e5ad564a21858009cdf96b559428ba600000981f96b5824e1400981f96b55a428d060026086dad428b5155800981f96b55942cd0600260909f96b50a079a6086df976dad5650a7
  | 6, 1, 12 => 0x26d859ad5650a2e9800a0df26b559428ba6002607e5ad59559429a60909f96b585428d07001f96b559428d01dd800981f96b50a2545560026086df9428550ed80086dad5650a0340c6002608ddad5650a341800981f9731845650a6002607e5ad5650a3298009823f7e5ad428d06002607e5c46b559429a607e5ad5c5594288f7002607e5ad5f90a2e9a60909f96b50a3ccd07
  | 6, 1, 13 => 0x260956426b50a341a6086df96b559428f27002607e5ad56534429800981f96b559340366002607e5ad5651f341800981f96b559428c1600260859ad6090a341800981f9765594e8d06002606b5953a8d009d800981ad5650a3405e6002608a5d16b559341800981f96b5594286a69825786df96b559429c00981f96b5674288f6002607e1ad5650a3418009825186df95650a6
  | 6, 1, 14 => 0x26c7e5ad5650a2e98009821b7e5ad6090a600260909f96950a3418007e5ad5653a2880d6002747e5ad564d01d580098242859f96b50a6002606b5593d4d005180090a1b7e5ad4280d60026086e056b559429800981f96b54e428d0600260859ad5650a2558007e5cc5650a3400d6002609559c564d01c98009fa60859ad5650a6002767e5ad5650a341800981e56b50a340276
  | 6, 1, 15 => 0x2797e5ad6010a341800981f97950a3403b6001f970dad5650a035800981ad3407209c22600000981f97318242966086df96d1ad5650a7002607e5ad564d00b9800981f9654ea3403b6981f96b5a3428fb341c00981f96b559428346002607e5ad5f1594298009d1f96b500340556001f96b55934072035800a01f96b559428d06002608ddad428ea3418009825570d9c5650a6
  | 6, 2, 0 => 0x9821b7e5ad65159429c00981f96b595514d06002607e5ad565383418007e5ad5650a3400260026a7e5ad5650a3418009823b6b50a340276001f96b55949d0a0358009c5f96b559428d06982537e5ad5650a341c00981f96b5382e855600260859ad5650a3a9a6086df96b5594890a7002777e5ad5650a23da607e5ad5650a3408970026083df96b50a155800982076b559428ba6
  | 6, 2, 1 => 0x2607e5d956500341800982427e5ad4288a6002606b559418d009d800981ad5650a2e81a6001f96b5594c10a035800982166b5594e0ba6002607e5ad4288f0458009d21b7e5ad56500600260859ad5654842980098159340720ec276982427e5af6b50a341c00981f96b50a23c556002608ddec4f50a3418009de427e5ad428d060027e7e5a65510a341a60909f968d0a3c0d07
  | 6, 2, 2 => 0x2607e5ad5650a121800981f9781593407a6002607e5d76b5593418009f1f96b5594288f6002607e5ad564951f98009821b6b5594280c69824c909f96b50a341c00982166b5594288f6002607e5e0565273c1800982377b1ad428d06002607e55942895211800981f96b56d5650a69821b7e5ad5650a3bdc009823b7e50a3403b6001f96b57e428d00358009821b7f9f96b50a6
  | 6, 2, 3 => 0x2607e5cc5650a3418009821b6b5594b10a6002608cdf96b5593418009f2427e5ad428d0600260859ec6b559429800981f97310a2e8556002797e5ad428d01658009821b6b5594289760026090a166b50a341a60909f96b55949d0a7002607e55f428d00ed800981f9565063403b6001f96b5594790a035800981f96b5953407c6002606b554428d009d800982266b559340276
  | 6, 2, 4 => 0x1f96b559428ba01da6090a1b7e5ad428f07002607e5ad564d01c9800982426b50a23c27600260921f96b54b429800982157e5ad5650a6002609559c5650a2e9800981f96b5594e8a26002607e554428d00ed800982267e5593403b6002607e5ad2e8721558009824286df96b50a6002607e5ad56516429800981ad5650a3302760026090a0e7e5ad429800981f96b5133404d6
  | 6, 2, 5 => 0x2607e5ad5652d429800981f96b559428936002607e5ad428c9155800981f970dad5650a6001f96b559428ba035a60909f96b5ac428d0700260909ad428d00898009b9f96b559428d0698255839f96b559429c00981ad5210a340116002607e5ad610a81c9800981f95810a3403b6002609090a3403b0e5800981d36b55934027600260859cc5650a2e9800981f96b5594281d6
  | 6, 2, 6 => 0x2607e5ad5650a2398009de376b559428d06002607e5d3564d00ed800981f972159428d06002607e5ad56527429a6094e296b559428d07981f96cdad5650a341c00982427e50a23c3b60026094e426b50a341800981f96b5592f8726002607e5ad5fd59429800981ad428ba09c226002607e5ad56508341800982166b559428a86002607e559428cc0ed800982166b5592e8726
  | 6, 2, 7 => 0x2607e5ad56530429a6086df9729ad5650a70026091e166b559429a6095a1b7e5ad5650a7002607e5e0564f02e9800981f96b590340726002737e5ad5650a34180098255909a3428d06002608a5ad564f523d8007e5ad5650a3580d6002607e5ad428c6155800981f96b556428d06982227e5ad56527429e60972427e5ad428d070026076559428d009d800982166b559428f96
  | 6, 2, 8 => 0x981f96b588564d023de607e5ad5150a3408f7002607e5ad564e3341800981f9785ad5650a6002607e5ad5ed591c9800a0df26b559428d06002777e5ad53d0a341800982428a5ad3d4d06002607e5ad5650a069800981f96b57e428d0600260859f96b5594e1800982037e5ad5650a6002605650a2e83b09d800982376b50a340556981f96b559428ba01de607e5ad5650a340317
  | 6, 2, 9 => 0x25567159428d00358009823786dad5650a60026090948428d00ed8007e5ad340721540d6002737e5ad6410a341800981f96b559340646002608d2166b5594298009b60e7e5ad5650a600260909ad5dd0a34180098216731ad5650a6002607e5ad56472079800981f96b5594790a6982167e5ad69959429c00982166b5594285560026090a0d6b50a341800981f97b13d340726
  | 6, 2, 10 => 0x2607e5715650a0ed800999f96b559428d06002607e5ad56539341800981f96b538340556002607e5ad5650a2e9800982167e5cc5650a6001ad428d009c220358009825590a1b6b50a6002607e5ad4fd0a341800982076b559428d0600260909f96b50a339800982166b5595290a6002606b559428b009d800981ad5c559428276002607e559428ba0c1800981f96b5904c10a6
  | 6, 2, 11 => 0x2607e5ad564f8341800981ad5650a09c196002607e5ad589593418007e5e0564f03400d6002607e5ed6b5594298009e5ad53d0a340276982427e5ad428d020de60805f96b559428d07002607e5ad5650a321800982167e5ad5647260027d909f96b50a341a6092df96b559428d070021b7e5ad56472035a60889f96b559428ba7002839821b5650a0ed8007e5ad53d0a340036
  | 6, 2, 12 => 0x2607e5ad6410a2e9a60909f97b1ad428ba70026086df96b5594e1a6094e1b7e5ad5650a7002607e5ad5b959429800982518edf9428d060020e7e5ad5650a401800981f96b559428d66002606b559428b5065800981ad5650a3401a600159428d00ec270358007e5a65650a34001600260859ad56538341800981f96b5594990a69821b7e5ad5650a3f1c00981f9731594e90a6
  | 6, 2, 13 => 0x27e69959428d009d800981f9719ad5650a6981f96b559428d923dc00981f97310a3405569821b7e5ad69959429c00981f96b5592e8626002839820f6b5594298009ddf96b559340726002607e5ad5650a0c9800002607e5cc56538500260859ad67159429a60909f96b50a3408879821b7e5ad62d59429c00982296b559340786002607e5594283b0658009e5f953d0a3403b6
  | 6, 2, 14 => 0x2607e5c36b50a1558009821673159428d06001f96b50a2e855035800981f96b4d01c8116002607e5ad56523429800981f96b559428926002609559c5650a341800981ad5650a368ba600260946267e559341800981f96b4d01c8556002606b559428db079800981f97b13d428ba6002607e5ad4e8a2155800981f96d5ad564d06002607e5ad5648a1c9800981f96b5885c5596
  | 6, 2, 15 => 0x1f96b59d5650a341800981f96b5594950a600260859ad5650a3d5800981f96b58d564d06002607e5ad49d0a155800981ad428d009c2260026086df9731594298009823386df96b5596002836b559428d00a58007e5ad6110a2a00d600260859ad564d01c980098233839f96b5596002607e5e56b50a23d8007e5ad5650a3400d6002607e5ad654ea23d80098df96b50a340536
  | 6, 3, 0 => 0x27c7e5c36b559429800981f96b5594288d6002737e5ad428d01558009823b83df96b50a6002607e5ad3a8d0105800981ad56540428d060026086df96b5591c9800989f95650a3403a600260839f96b5591c9800859ad5650a2e80d60027c7e5ad564d01c9800981f95650a2f03b6002607e559428dc0ed80000260859594283b5001f96b559428d8035800981f96b5795650a6
  | 6, 3, 1 => 0x982427e5ad6ad0a341c009823b7e5ad4288f6001f96b590428d0035800981f973d59428d06002605650a3403b09da607e5ad5650a340077002607e5ad5650a349800981f9428d00ec22600260889f978159341800981f9781593c0d06002607e5ad4c10a155a6094e1b6b559428d07002606b55923c7209d8007e5ad5653e428d06002607e5ad5650a1a58009f9f96ad59428d06
  | 6, 3, 2 => 0x2607e5cd565224298009822683df96b55960026091df96b50a2e9800981f96b5594188f6001f96b57b5650a0358009ce1b7e5ad5650a6002606b582428ba09d800982166b5594281a6002606b5594289521d800981f96b5594e0a16002607e5ad4790a155800981f95648f1c83b6002608a5f56b559341800982426b4d01c8276982427e5cc6b50a2e9c00a0df26b50a340556
  | 6, 3, 3 => 0x260909f96b506341800981f96b55e428d06002606b559428a309d800981ad5652a3402769825a8d5f96b559429c00981f95650a340306002777e5ad5650a2e9800981f96b50a254816001f96b5594281e035800981f9759ad428d060026086df96b57e4298007e5ad5650a3405f6002607e5ad5653a30d800982366b559428d0600260909f9340720ed8007e5ec4f50a3400d6
  | 6, 3, 4 => 0x2607e5ad6110a2e1800981f96d10a3404f6002607e559428dd2e9800981ad5150a340276002607e5ad428ba155800981f96b5844289b600260809f96b559429800981f95650a340256002797e5ad5510a341800981f96b5544288f6002607e582428ba0ed800982267e5ad5648f60028386df26b559429800981ad5650a2a4276002606b50a09c22079800a0e0e7e5ad5650a6
  | 6, 3, 5 => 0x2607e5ad5a90a2e9800981f96b56f5650a6982227e5ad5650a341c00981f9749ad564d06002607e5ad6110a2a1800982426b50a3405b6002607e5ad59959429800981f95652a3403b600260909fe6b50a34180098242899f96b4d06002607e5ad428ba0458006b559428d909c0d6002607e5ec428d0181800981f96b559428d06982217e5ad5650a341c00981ad62159340276
  | 6, 3, 6 => 0x27c7e5ad5650a2e9800981f978185564d06002607e5ad5650a2f9800981f9621593403b6002167e5ad5650a035800981f95150a3403b600274895f96b559341800981f974dad5648f60026095df95650a341800981f96b5705650a600260859ad5650a2e9800981f973559428996002607e5ad5650a361800982166b559428ae6002605650a0ec27079a607e5ad5651e428667
  | 6, 3, 7 => 0x2607e5ad60d0a3418009d2287e5ad564d06002607e5ad5cd45429800981f96b590428d060026086df46b559429800981cd5650a2bc27600260909f974dad3418009f1f96b559428c86002257e5ad5650a2e9800982296b5594c0f56002607e5ad428d0049800981f9735a05650a6002607e5ad609594e18007e559428d90ec0d6002738a5ad564f5341800982427e5ad428cc6
  | 6, 3, 8 => 0x2609559c428d0155800982427e5d9428d06002608adf96b559429800982166b5594f50a600283839ad5650a341800982056b559428196002607e5ad5ed59429800982056b559428276002607e5ad5510a325800981f96b559340626002608ddad6110a341800981f96b559428cd600260909ad428ba09d800982006b5593406f6002607e5d95650a23d800981f96b584428c66
  | 6, 3, 9 => 0x2607e5ad5650a2f5800981f9731825650a6002607e559428ba211800982427e5ad3fcd0600260859ad611594298007e5ad428d01540d600260909f9428ba0ed800981f96b588514d069825d7e5ad5650a341c00982426b5484288f6001f96b5594288a035800981f976159428d06002606b559428da341800981f96b5594281e6002606b559428bb09d800981f97b13d428d06
  | 6, 3, 10 => 0x2609561b6715942980098242889ad428d06002166b559428d00358009821b7e5ad1c8556002607e5cd5652a2bd800981ad5650a364276002607e5ad565144298009f25567159428d06002607e5ad6114342980099df96b559428ba6002608a5ad564f52e9800982417e5ad428d06002607e5ad564ba1f98007e5ad428d00440d600260815f95650a0ed800981f96b559428916
  | 6, 3, 11 => 0x260909f96b571429800981ad5650a30c276002607e5ad5651c42980098255909e0428d06002607e5ad59d0a341800982167e5ad5650a600260859f26b559429a6094e1b6b5a65650a70021b7e5ad5650a035a60891f96b559428d0700260428d01543b09d800981f96b5594286360020e7e5ad5650a035800981f9780f034055600260859cd6b559429a608ddad5650a3408f7
  | 6, 3, 12 => 0x2607e5ad5650a241800982166b5955650a6982427e5cc6b50a341c00982427a1ad428d06002747e5ad56536341a60956426b50a3408f7982167e5ad5650a3c1c009821b6b50a09c2260026094559428d009d8006b5594288f09c0d6002839824286dad429800981f96b58f428d069821b7e5e96b559429c00981f95650a3643b6002607e5a55650a34180000260859ad6090a5
  | 6, 3, 13 => 0x26086d594283b09d800981f9795c36b50a69821b7e5ad5650a01de6086df9765ad5650a70026091df96b50a3418007e5594288f0ec0d6002607e5ad565202e98009821b7e5e0564f06002606b582428d009d800981f95650a30c3b6002607e5593c0d00b1800981f9795ad340726002426b50a34027035a839825586dad5650a70026d6b559428ba09d8009e5f96b54f4288f6
  | 6, 3, 14 => 0x2607e5ad428d0155800981f96b5594288a6002607e582428d00ed8009866086dad5650a6002427e50a3403b03580098247859ad428ba60026d7e559428ba0ed800981f96f1ad5653a6002607e5ad5e9594298009821b5650a2d43b6002607e5ad60938429800982427e5ad428196002777e5ad5650a341800981f96e559428836002607e5ad5650a195800981ad5650a254276
  | 6, 3, 15 => 0x260859ad428ba155a607e5b16b559428d07982427e5ea6b50a341c007e5ad5650a340066002746b559400d009d8009f9f9699594288f60026084df96b559429800981f95650a3406e69822c7e5ad5650a341c00981f96b50a340116002608edf96b4d01c9800981f96b550428d06002607e559428dd3418008a5ad564f53400d6001f96b559428d92e9800981f95650a2543b6
  | 6, 4, 0 => 0x2608ddad5c5594298009820e7e5ad5650a6002747e559400d00ed800981ad5650e340276002606b5594e0ba09d800981f96b595478ea60027c7e5ad5650a341800982427e5ad4cd0a60027e909f96990a3418009820f6b559428276001f96b55b428d0035800982166b559428d06002607f9ad428d009d800985ad5650a340266002607e5ad5a90a341a6094e426b559428d07
  | 6, 4, 1 => 0x2607edf95650a341800981f96b554340726002607e5ad5f50a2e9a6088a1b7e5ad5650a79821b7e5ad5650a3c1c00981ad5650a23c276002607f9f9428d00eda6097e427e5ad428ba7002607e5ad428d0159800981f96b50a23c226982376b559428d0155c0098229859ad5650a60026086df96b559429800981f96ddad5650a6981f96b559428d0149c000026090a166b50a5
  | 6, 4, 2 => 0x260909ad428d009d800981f96b57b428556002607e5ec68d0a341800981f96b5594750a6002797e5ad53d0a319800981f9565382e83b6002607e5ad564d00858009825786df95650a600260956166b5594298009ce297e5ad564d06982427e5ad4f50a2e9c00981f96b559404d060026095e0e7e5594298007e5ad5650a3540d6002777e5ec4f50a3418009820f7e5594283b6
  | 6, 4, 3 => 0x2607e5ad428d02a98009825568d59428d06002607e5ad428bd155a6086df96b5aa5650a70027e7e5a65650a3258009821b7e5ad6410a600260909f96b48f1c9800981f9795ad428ba6002607e5ad42855079800981f96b559330726002607e5594288f0ed800981f96b5953a8ba6002838edf26b50a3418009cdf96b559418d0600279982166b559429800981f96b53d4790a6
  | 6, 4, 4 => 0x982427e5ad49d0a341c00981ad5650e09c1e6002606b5592e87209d800a0e1b839ad5650a6002608a5ad564f5341800981f96b5593407e6982427e5cd6b50a2e9c0098247859f96b50a6002607e5d370dad565800981f95650a340846001f96b959428d002da607e5ad565274288f70026073159428ba09d800a0df26b559418d0600260909f9428d00eda60909f96b5a1428d07
  | 6, 4, 5 => 0x2607e5ad5150a23d800981f9564ba1c83b69821b7e5ad5650a3cdc009821a7e5ad5650a6002607e5ad56d0a341800982556b50a34011600260859f96b50a15580086df96b50a1540d6002606b559428c909da6097a427e5ad428d07002608edf96b50a2e9800981f97655934072600283899f96b559341800981f96b5594a88f600283899f26b5593418009821b7e5ec4f50a6
  | 6, 4, 6 => 0x2606b50a3acd009d800982296b5903d4d0600260909ad520d01c9a6086df96b5855650a7002607e5ad565062e9800981f96b559428c46002607e5ad5650a07d800982426b50a09c1e6981f96b5594790a23dc00982067e5ad5650a6002837c9ad5650a331800981f96b5844610a6002607e5ad6215923d800981f96b559428cf6002607e53d428d00a9800982427e5ad4a8d06
  | 6, 4, 7 => 0x2607e5ad56538289800981f96b559480d06002607e559444d00d5800981f96b55946d0a6002737e5d95650a341800981f96b559428d5600260955e56710a341a608c1f96b55949d0a7002427e5ad428d9035800981f96b559428ce600260966166b559429800982427e5ad620d06002607e5ad61959341800981ad5650a31827600260879ad5650a341800981f95650a3243b6
  | 6, 4, 8 => 0x260841f96b559429800a0e6086dad5647260026086dad5650a001800981f95650a3183b6002607e5ad5c5591c98009b660859ad5650a60027d7e5ad5650a341800982166b5594e90a69821b7e5ad68959429c007e5e56b50a3400d6002777e5ad428d0155800981f96b554428ba6002607e5d956530429800982267e5ad564ba600260859ad5650a29d8007e5ad654ea3400d6
  | 6, 4, 9 => 0x2607e5b26b50a341800982427e5cd428af600260909f96b10a341800981f96b5424288f600260969f968159429800982426b50a3400e6002607e5ad428d0141800982375650a3403b6002607e5ad428e2129800981f96b50a3405460027c955f95650a3418009cdf96b5594e8d06a0e6096a1b6b559429c00981f96b50a2285560026091e166b50a341800981ad5750a340226
  | 6, 4, 10 => 0x981f96b559428d0221c009e5f96b54f3407260023b7e5ad428d0035800982166b50a340556981f96b55949d0a155c00982559090a3403b60027786df96b559429800981f96b5593404e6002606b559428ba21d800002606b5594281a50026d7e5ad6090a2e980000260859ad5653850026086dad5650a079800981f974dad564ba6002609021b6b5594298006b5593407209c0d6
  | 6, 4, 11 => 0x26086df96b50a155800981f9755ad564d06002607e5ad6650a3418009fa4f7e559428d0600260839f96b50a155800981f96b50a2e8816001f9564d01c83b035800982166b5a65650a60027c7e5ad428d015580098242815f96b50a6002607e5ad6090a255800982428a1ad428d060026089df96b559341800981f95650a2bc2f6002607e5ad6250a341800981f96b5591c8196
  | 6, 4, 12 => 0x2607e5ad5f50a341a6093e427e5ad428d0700260859ad5650a401800981f96b55941cd060026086df96b50a045800981ad4288f154276982427e5ad68d0a2e9c00981f96b58a428d06001f96b559418d0035a60956427e5ad428ba7002607e5d95650a2e9800981f96b558428d06002837ddad5650a3418009d1f96b559400c36002606b5594e0d009d800981f96b559428c76
  | 6, 4, 13 => 0x2606c159428d009180000260859cc5650a5002607e5ad5650a351800981f94288f1543b60027c86df96b559429800981f96b56842880600260909f96b50a365800982426b548428ba6001f96b554428d0035800899f96b5593400d6002737e5ad56500341800981f9565383403b60026086e166b559429800982376b588564d06002609460f7e55942980098216839ad5650a6
  | 6, 4, 14 => 0x1f974dad564d0035800981cc5650a34027600260946427e50a341800909f96b50a23c0d600260909f96b50a30d8007e5ad5650a3300d600260916376b5594298009825574d9c564d06002607e5ad609382e98009cdf96b559428c2600000982166b5591c9400981f96b5594550a6002607e5e56b50a341800982517e5594288f6002607e5ad654ea3418009f9f969959340726
  | 6, 4, 15 => 0x2607e5cc56538429800981ad5650a09c1d600260825ad5650a341800981ad564d01c82760026090a1b6b50a2d58009825386dad5650a6982427e5ad428f2341e607e5b45650a3404f7982547e5ad5650a341c00981ad5653a288276002607e5ad34072089a6086df96b559428fd7002608a5ad3d4d01558009824286dad428276002607e5ad6090a23d800981f96b50a3402b6
  | 6, 5, 0 => 0x2607e5ad5653a3b5800981f95653a2883b6001f976559428d0035a60909f96d1ad428d07002607e5ad564d01c5800982427e5ad4289560026090a1b7e50a0ed8009823b7e5ad428d060026070dad5650a09d8006b559428ba09c0d6002777e5ad5650a311800981f96b5643406b6002607e5ad5650a071a60949f96b559428d07981f9781593c0d023dc009b6427e5ad428ba6
  | 6, 5, 1 => 0x2736b559428d009d800981f96b55f428d06002607e5cc6090a2e9800981f96b559418d06002607e5c35650a0ed8007e559428ba0ec0d6002747e5ad5650023d8009822986dad564f56982427e5ad4890a341c00982397e5ad428d06002607e5ad428a8111800981ad56527428276002797e5ad53d0a2e9800981f9564d01c83b6002607e5ad564d010d800982127e5ad5650a6
  | 6, 5, 2 => 0x982587e5ad5650a341c00981ad5f90a340276002607e5ad428e12e9800981f9565274283b600274909f96b5003418009821b6b5775650a6002607e5ad6090a2a18007e5ad5650d340096002426b548428d0035a60925f96b559428d07002607e5ad608ba1c9800981ad56530428276002607e5ad654fb341800981fe7e5ad4288f6002607e5d04f50a341a60909f96b594428d07
  | 6, 5, 3 => 0x260909f96b5382e9800981ad5651e428276002607e5594c10a0ed800982467e5ad428d06002607e5ad56524429800981f96b560428d060026090a0f7e5ad429800982426b50a340396982427e5ad428ef341c009cdf95650a3403b6002607e5ad5110a341800981f96b554428d0600260899f96b559341800981f96b5594281b6002607e5ad5653a3c9800982166b559428a16
  | 6, 5, 4 => 0x260955e56b50a341800981f973159428af6001f96b55936472035800982427d5ad428d06002837c959428d00ed800982427e5ad4288f600283982166b559429800981f96b559394ba6002607e5ad514d01c9800a0e1b6b5594280d6002607e5ad5650a3318007e5ad5c5594280d6002607e5ad5653a3e9800981f95f90a3403b60027e7e5a65650a2e9800981ad5647209c1e6
  | 6, 5, 5 => 0x2607e5ad58cd01c9a6090a226b559428d07002606b53f428d009d800981f96b50a2e822600260865f96b5594298009b5f96b559428956002608f1f96b50a341800982047e5ad5650a69821b7e5ad5650a20de60909f96b5a5428d070026b7e5ad5650a2e9800981ad5650a340876002607e5594790a0ed800981f96b582428c66982427e5ad6990a2e9c00981f974dad564d06
  | 6, 5, 6 => 0x1f96b55942895229a608c1f96b559428d0700260909f97310a2e9800982166b59f5650a600260859ad60959429800981f96b583428cc600260859ad5650a2d1800981f9735592bc726002607e5d95650a3418007e5ad5650a0640d6002607e5ad565171f5800981f96b50a340816002607e5ad56519429800981ad5650a2e8276002607e5ad428d011d800981f9731ad6090a6
  | 6, 5, 7 => 0x260909ad5210a3418009825f7e5a3428d06002607f159428d00e5800982427e5ad2e872600260909ad5350a341a607e5ec4f50a3408f7002607e5ad5653830da607e5ec6d159428d07982427e5cd6b53a429c007e5ad5650a3403f60027e7e5ca5650a341800981f96b5593fcd06002607e5e75650a341800981f96b58452d0a6002607e559428ba0ed80000283839ad5650a5
  | 6, 5, 8 => 0x2607e5ad609383418008c9f96b559428d060026086df96b55941d800981f976590428d06002607fdf96b559341800982427e5ad428c960026d7e5ad565382e9800981f96b50a37cd06982427e5ca6b50a341c00981f96b50a340236002607e5ad564e41c980098216781ad5650a6002607e5e06b55949d800982216b559428d0600260815f96b5591c98009821b7e5d56b5596
  | 6, 5, 9 => 0x2607e5ad564d91c98009f1f9795ad428d06a1a60956426b50a341c00981f96b559428d16002606b4d01c85509d800a0e6086dad5650a6002777e5ad6110a341800982376b5594288f6002839820e6b559429800981f96b5715650a6002607e5ad5652a2e9800981f96b5594e095600260831ad5650a2e9800002166b5594280d5002647e5ad564d01c1800a1a3a7e5ad428d06
  | 6, 5, 10 => 0x2607e4d01c8550ed800981f96b559424d060026c9821b6b55942980098255909ad4288f6001ad5650a34027035800981f96b50a3403860026090a376b50a341800981f96b559428496002607e5ad621592e98007e5ad428d00880d60026086df9795ad4298009819c5650a3400e6002607e5ad5150a2e9800981f96b559428b060026086df96b5953a9800982427e5ad428c66
  | 6, 5, 11 => 0x26d7e5cc5650a2e9800981f96b5594281969821b7e5ad6ad59429c00981f96b506340556002607e559428d003d800981f96b50a3406c600260945f9564d01c98009e5f96b54f428d06001f96b55923c72035800982426b57b5210a6002607e5ad564c31c9800982357e5ad564fa6
  | 7, 0, 0 => 0x2607e5ea6b559428d0700260909ad5650a340277002606b559428d009c0d700265981f96b559428d070026d982427e5ad428d07002607e5ad5650a2e8ae7002607e5f26b559340727002607e5ad5210a34055700260909f96b53a428d07002607e5ad5650a340597002607e5cd6b559340727000007e559428d00ec0d6002607e5ad56543428d07001f96b559428f53400d70027e9821b7e5ad5650a70026d981f96b5594288f7
  | 7, 0, 1 => 0x2607e5ad67159428d0700260909f95650a3403b70026086df96b5595210a7002607e559428d00ec0d7002607e5ad5650a340537002607e5ad699594288f7000009f9f969959428d06002607e5ad565174288f700279981f96b54f428d07981f96b55953d0a340558002607e5e06b545428d07002607e5ad5650a3406770026086df96b559428ea7002607e5ad428d023c557002607e5ad65559340727002607e5ad5650a23c8a7
  | 7, 0, 2 => 0x981ad5650a340276002837e5f26b559428d0700260801f96b559340727002607e5ad5650a34051700000981f96b50a34022600272981f96b559428d070026086df96b5594288f7002607e5ad5653d428ba7002607e5ad428e2340557982297e5ad69959428d08002607e5ad56537428d07002607e5ad5650a4008f700260909f96b5a6428d07002607e559428d00ec337002607e5ec6b50a3405570000000260859ad5650a5
  | 7, 0, 3 => 0x981f96b5845650a34044800000981f95650a3403b6002607e5ad68559428d07002607e5ad56552428d07002607e5ad5650a3d4d0700000981f96b55923c7260026086df97b1ad5650a7002607e5ad5653a340a27002607e5ad428d02a0557001f96b559428d00340a70026090a1b7e5ad428d070027e981f969959428d07002606b559428f0340277002607e5ad61159428ba7002607e5ad5654c428d0700260909f96b50a400d07
  | 7, 0, 4 => 0x2607e5f26b559428ba7002607e5ad56527428d07002607e5ad5650a36cd07002607e5ad5650a340a57002608a5f96b559340727002607e5cd6b559428ba7002607e5ad5650a3402a7002607e5ad5650a340ac700000982427e5ad340726002607e559428f03403b70026b981f96b559428d0700260821f96b559428d07002607e5c36b559428d07001f96b559428d02e80d7002606b559428d009c207001f96b9ad5650a3400d7
  | 7, 0, 5 => 0x981f96b588564d0600000981f96b545428d06001f96b5594f50a3400d7002606b55953d0a34027700000981ad5650a09c1e600000981f96b5594a8d06002607e5ad6410a3d4d07002607e5ad56530428d07002607e5ad5650a3d0d0700279981f96b559340727002607e5ad65559428ba7002607e5f46b559428d070026086df96b559428a8700260955f96b559340727002607e5ad428d01544d700000981f96b582428ba6
  | 7, 0, 6 => 0x260955f967159428d0700284981f96b559428d07002607e5ad5650a340867002607e5ad5650a3400a7002607e5ad5650a340607002607e5ad5a159428d070026086df96b559428557002607e5cd6b5845650a79d2607e5ad5650a340058002607e55953d0a3403b7002607e5ad5650a340b97001f96b5845650a3400d7002607e5ad5651e428d07002607e5ad66d59428d0700260955ad67159428d07000007e5ad5650a3640d6
  | 7, 0, 7 => 0x2607e5ad56518428d07002606b559428d00ec277982537e5ad69959428d08001f97c9ad5650a3400d7002607e5ad5650a3640d700274982297e5ad564d0700278981f96b559428d07002607e5e06b5593c0d07002607e5ad5650a340ba7002607e5ae6b559428d07002608a5ad5650a3d4d07002607e5ad5650a340ae7001f9735ad5650a3400d700283981f96b5594288f7981f96b559428d023c83800000981f973559428af6
  | 7, 0, 8 => 0x260955f96b559428ba7a0e60955f96b559428d08002607e5ad6710a340557002606b559428d02d4277002607e5b06b559428d07002607e5ad56557428d07002607e5ad428d015453700000982057e5ad5650a6002607e5e56b559428d07002607e5c96b559428d07001f96b5955650a3400d7002608a5f96b559428ba7002607e5ad428d009c227002607e5ad655593a8d0700000982427e5ad428ba600283982427e5ad428d07
  | 7, 0, 9 => 0x9821b7e5ad69959428d08002607e5be6b559428d0700261981f96b559428d0700000981ad428d0154276002607e5ad63159428d07002607e559428d02d43b7002607e5ad5653d428d07002607e5ad428d0154517002607e5f66b559428d070026093df96b559428d07002607e559428d00ec27700279981f96b559428ba70026097df96b559428d07002606b559428d02882770026d981f96b559340727002607e5ad5653a340727
  | 7, 0, 10 => 0x260909f9781ad428d0700000981f9428d01543b6002607e5ad428f5340557002607e5ad66959428d07002607e5ad56521428d07002607e5ad5650a340a07002607e5ad61159428d070026086df96b59c5650a7002607e5e06b5594288f7002607e5ad5650a3b4d07002607e559428d02883b7002607e5b66b559428d07002608edf96b559428d07002607e5ad59159428d0700000981f96b559428d960027c7e5ad67159428d07
  | 7, 0, 11 => 0x2607e5f26b559428d07002607e5ad56554428d0700000909f96b50a3400d60027e981f96b554428d07000009b5f96b559428ba6002607e5ad56500340727000009821b6b559428b56002607e5ad5650a3c8d07002607e5cd6b559428d07002607e5ad64d59428d07000009821b6b55942827600000982517e559428d06000007e5ad5650a23c0d6002607e5ad4f50a3a8d0700000981f96b559428c36002607e5ad69959340727
  | 7, 0, 12 => 0x2607e5ad56522428d0700274981f96b5594e8d0700260859f96b559428ba7002607e5ad65559428d07002557e5ad5650a3400d7002607e5ad5650a3e8d07002607e5b46b559428d0700000981f96b559428956000009821b7e5594283b60026086df96b559428f57002607e5d06b559428d0700260936427e5ad428d07002607e5ad5650a3407d70026086df96b55934072700000981f96b582428d06002297e5ad5650a3400d7
  | 7, 0, 13 => 0x9820f7e5ad5650a6002607e5ad5650a3bcd0700000981fe7e5ad428d06002607e5ad6550a3a8d07981f96b559428ea3408f8000009d1f96b559400d0600260909f96b50a3400d7002607e5dd6b559428d070026d981f96b559428ba7002607e5ad5653a428ba7002607e5ad65159428d07002607e5ec6b53d428d07002607e5ad5650a2e8a7700260909f96b5594288f7002797e5ad5650a3400d7002607e5ad5650a23c0d7
  | 7, 0, 14 => 0x2607e5ad68159428d07002607e5ad69959428ba7002607e5ad5650a34061700264981f96b55934072700000981f96b5594288f600269981f96b559428d07002606b559428d01c8277002607e559428d00ec377002607e5ad428d02e8557981f96b559428d01544f8002607e5ad5650a34099700000981f96b5594e0ba6002607e5ad5650a410d0700286981f96b559428d0700260801f96b559428d07002606b559428d009c267
  | 7, 0, 15 => 0x2849821b7e5ad5650a7002777e5ad5653d428d0700260909f96b50a3c0d07002607e5ad5650a400ba7981f97b1ad5650a3408f8002607e559428d01c83b7002607e5ad611594e90a7002608a5f96b559428d0700000982427e5ad428d0600270981f96b559428d0700260859ad5650a340ba7002606b559428d02bc27700274981f96b559400d0700260909ad56548428d07002607e5ad5650a3c08f7002607e5ad6110a340a87
  | 7, 1, 0 => 0x260899f96b559428d0700283981f96b559340727002607e5ad5650a340007002607e5cd6b5594e90a70026d7e5ad5650a3400d700279981f96b559428d07002607e5ad4f50a340557001f96b5594e90a3400d700000981f973159428ba6002607e559428d02bc3b7002607e5ad68d59428d07002607e5ad5650a418d0700260955f96b559428d070026086df96b559428ba7002607e5ad5650f428d07002607e5ad5650a340807
  | 7, 1, 1 => 0x2607e5ad5650a3409e700260922427e5ad428d07002607e5ad5650a3401e7002797e5ad5654f428d07002607e5ad5654f4288f700000981f96b559428c9600260901f96b559428d07002607e5ca6b559428d07002607e5ad5ad59428d07002607e5e26b559428d07002607e5ad5ed59428d07002607e5ad5650a3403a7002607e5ad5650a340297002607e5ad6110a3405570027f981f96b559428d0700000981f96b5592e8726
  | 7, 1, 2 => 0x1f96b559429003400d70026090a3a7e5ad428d0700000982376b559428d06002607e5e56b59c428d07002607e5f26b50a34055700000981f96b559428c660026086df96b5845650a700274981ad5650a340277001f96b5a65650a3400d700260909f96b54f428d07002607e5cd6b50a340557002607e5d36b559428d070027b981f96b559428d079b6607e5ad5650a3400780026086df96b5594f50a7002607e5ad5652a340af7
  | 7, 1, 3 => 0x2607e5ad5650a23c3b7002607e5ad5650a2e8a17981f97b1ad5650a3405580000098255909ad428d060026086df9735ad5650a7001f96b559428d003409700260859f96b559428d07002607e5e06b5593407270021b7e5ad5650a3400d700274981f95650a3403b7002607e5cb6b559428d07002607e5ad5654b428d07002607e5ad5650a340017002607e5ad6550a340557002607e5de6b559428d07002607e5b46b50a340557
  | 7, 1, 4 => 0x982427e5ad5650a400d080027e981ad5650a340277002607e5ad5650a3f0d07002607e5ad5650a34022700260909f96b50a3403b7002607e5ad5650a2d48f70026086df96b5955650a70026086df96b559428fa7002607e559428d00ec3970026d981f96b559428d07002607e5ad5650a23c277002607e5ad5653a428d07000007e5ad564d01c80d6982427e5ad69959428d080026086df97c9ad5650a7002607e5ad5650a340a77
  | 7, 1, 5 => 0x2607e5ad56517428d0700260881f96b559428d07002607e5ad564d01c80d700260909f96b50a340a27002607e5ad62d59428d070027e981f95650a3403b700000981f96b50a23c556002607e5ad5650a3408a700000981f96b5594e0d0600260909f96b50a340b570026094df96b559428d07002607e5ad5650a378d07002607e5ad5650a2888f700283981f96b559428ba700260909f96b50a340277002607e5ad564d01c8707
  | 7, 1, 6 => 0x263981f96b559428d0700260835f96b559428d07002607e559428ea3403b700260955f96b50a340557002607e5ad5650a400d07002606b5595210a340277002607e5ad60959428ba7002607e5ad5650a340357002607e5ad5650a2e8b47002608a5f96b5593d4d07002608a5f96b50a340557002607e5ad5650a414d0700287981f96b559428d07002607e5ad69959428d0700260909f96b559340727002606b559428ea340277
  | 7, 1, 7 => 0x2608a61b7e5ad5650a7002607e5b96b5594288f7000009824286df96b50a6002607f1f95650a3403b7002607e5595210a3403b700000981f973159428d06002607e5e06b559428ba79821b7e5ad5650a3c0d08002606b559428d023c27700279981f96b50a340557002607e5ad5650a3400970026086df96b5a05650a7002607e5ad5dd59428d07002607e5d36b59c564d070026086df96b559428d0700260839f96b559428d07
  | 7, 1, 8 => 0x981f96b55949d0a6002799821b7e5ad5650a7002607e5ad5650a3404a70026082df96b559428d0700000981f970dad5650a6000007e5ad5650a2e80d6002609561b7e5ad5650a7002607e559428d023c3b7002837e5ad5650a3400d7002607e5ad564f0340727002607b1ad5650a34027700260969f96b559428d07002607e5ad564d01c86d700000981f96b559340726002607e5ad56545428d0700000981f96b5594e8a26
  | 7, 1, 9 => 0x260909f96b559428ba7002607e5d95650a3d4d07002607e5ad5650a2e80d700264981f96b559428d0700000981f96b57e428d0600000981f96b5594c10a6002607e5ad5650a3407a7002607e5615650a3403b7002606b559428d02a0277981f97b1ad5650a3402a8000009cdf96b559428d06002607e5ad5650a3407c7002607e5ad56527428f07002606b55d5650a340277002607e5ec5650a3403b7002608d5f96b559428d07
  | 7, 1, 10 => 0x26d981f96b50a34055700260909f96b50a34072700273981f96b559428d0700262981f96b559428d07002607e5ad5650a2bc8f7002607e5ad5653a3d4d07002607e5ad4e90a340557002607e5ad5650a340a17001f9781ad5650a3400d7002607e5ad5654f34072700000981f96b5594790a6002607e5ad5650a23c727002607e559428d02a03b7001f96b5594350a3400d700000a0df26b559428d0600274981f96b559428c37
  | 7, 1, 11 => 0x26d9821b7e5ad5650a7002607e5ad5650a3b8d07002607e559428d01543b70026086df96b5594e90a7002607e5ad5652a428d07002607e5ad5650a3c0ba7002607e5ad5650a39cd0700000981f96b559428ba6002607e5ad6113d428d0700283981f96b559428d0700283981f26b559428d07002607e5ad5650a23c83700260909f96b50a340af7002606b559428d01542770026086df96b55952d0a7002607e5594450a3403b7
  | 7, 1, 12 => 0x2607e5ad5650a3409f7002607e5ad565003d4d07002607e5ad42900340557002607e5ad5650a340b47002607e5ad564d01c8277002427e5ad5650a3400d7002607e5ad5650a340757002607e5ad5650a340b27002607e5eb6b559428d07002607e5ad564d01c83b7002607e5ad62159428d0700260815f96b5594288f70026c981f96b559428d07002607e5ad6990a340557002607e5ad5650a34044700275981f96b559428d07
  | 7, 1, 13 => 0x274982427e5ad428d07981f96b5845650a3408f8002607e5e06b559428d07002607e5ad5650a340a670026086df96b5a65650a7002607e5ad5650d428d07002607e5ad564d028872700274981f96b5594288f7981f96b5594f50a3408f8002608edf97c9ad428d070026086df96b50a340557981f9735ad5650a3402f8002607e5ad5650a34024700263981f96b50a340557002607e5ad564d02d4727002607e5ad60959428d07
  | 7, 1, 14 => 0x2607e5ad5650a3405b7001f96b559428f03400d7002607e5ad5f90a340b57002607f9f96b559428d07002607e5e96b559428d0700260899f97c9ad564d07000007e5ad5650a3400d69d260955f96b559428d08002607e5ad428d01544a70026086e0e7e5ad5650a7002607e5ad56532428d070026086df96b559429007000009825567159428d06002606b59c5650a340277002607e5ad5654f428ba700000981f96b4d01c8556
  | 7, 1, 15 => 0x2606b559428f5340277002607e5d96b559428d07981f96b5955650a3408f800000981f9781593c0d060027e9e5f96b559428d070027e981f96b5594288f70026096a1b7e5ad5650a7001f96b559428d0034087000009821b7e5ad564726002607e5ad5650a340707002607e5ad5650a3409d7002607e59c5650a3403b7001fa7e5ad5650a3400d7981f9735ad5650a3408f800000981ad428d009c22600260935f96b559428d07
  | 7, 2, 0 => 0x2607e5ad5650a2e8b57002607e5ad5650a3a88f7002607e559428f53403b7002607e5ad5650a2e8277002606b559428db340277982427e5ad5650a3c0d08002607e5ad5653c428d07002607e5ad5650a340337002608d61b7e5ad5650a7002607e5ad5650a2e83b700260909f96b559428d07002607e5ad5650a3403d70027e982427e5ad428d07002607e5ad5650a3400d70000098159428d00ec276002607e5ad5650a340077
  | 7, 2, 1 => 0x981f96b584428a860027e981f96b559428c97002607e5ad5650a3406d700000981f96b559428d0600260909f96b548428d0700279981f96b584428d0700000981f96b50a2e855600283981f96b50a340557002607e5ad564e634072700260909f96b50a3a8d07002607e5ad565484288f7002607e5ad5650a2e8a27002607e5ad56547428d07981f96b5594f50a340558001f96b55953d0a3400d7002607e5ad5c5594f50a7
  | 7, 2, 2 => 0x2839821b7e5ad5650a700260955f978159428d07002607e5ad5650a340207002607e5ec6b5594288f7981f9735ad5650a340558002607e5ad5650a340087002607e5f16b559428d0700260909f96b50a3408f7982227e5ad5650a3c0d08002607e5f76b559428d0700000982166b559428ba6002607e9f96b559428d07002607e5ad5650a340cc7002607e5ad5650a34040700260889f96b559428d07002607e5ad5650a3c0d07
  | 7, 2, 3 => 0x2607e5ad56538428ba7001f96b559428d02d40d7001f96b559428d009c0d7002607e5ad6a959428d07981f96d1ad5650a340558002606b559428d02e827700000981f96b590428d0600260909f97b1ad428d07002607e5ad6a559428d07001f96b559428d00ec0d7002607e5e86b559428d07002607e5ad5650a3a4d07982557e5ad5650a3408f8002747e5ad5650a400d07981f96b559428d023c808002607e5ad564d02bc727
  | 7, 2, 4 => 0x260909f96b50a340a87002607e5df6b559428d07002607e5ad5654f428d0700000981f96b5594281e600000981f97b13d428d0600260909f96b50a340b87002606c1ad5650a340277001f96b559428d02880d70026096df96b559428d07002607e559428d02e83b700000981f96b57b5650a600260956426b559428d07002607e5e06b50a34055700260909f96b50a3ecd0700260921f96b559428d07002607e5ad5650a2a08f7
  | 7, 2, 5 => 0x2607e5ad5650a23c557002839821b6b559428d0700274981f96b559340727002607e5ad5c559428d07002606b5845650a340277002607e5ad61559428d070026086df9781ad5650a700261981ad5650a340277002607e5ad5650a3402c7002608e9f96b559428d07002607e5d16b559428d07002606b5594f50a340277002607e5ad5650a3ccd07002607f9f96b50a340557000007e5ad428d01540d60027e7e5ad69959428d07
  | 7, 2, 6 => 0x2607e5ad5650a340277002607c9ad5650a340277982557e5ad5650a340558002607e5ad5650a2e8af7002607e5ad56513428d07002607e5ad5650a3403b700260909f96b50a34011700260735ad5650a340277002607e5845650a3403b700260909f96b50a340557002607e5ad428d01540d7002607e5ad5650a2e872700000982167e5ad5650a60000086df96b5594280d6002607e5594f50a3403b7002607e5ad5650a40cd07
  | 7, 2, 7 => 0x2607e5bf6b559428d0700000981f96b5594288a6002607e5ad621594f4d070027e981f96b559340727002839d1f96b559428d0700265981f96b5594288f7002607e5f25650a3403b70026090a1b7e5ad5650a7002607e5ad5650a340a270026086df96b5594280d7000009ddf96b559428d06002607e5cd5650a3403b7002606b5955650a340277002607e5ad5650a340b57002607e5ef6b559428d07002607e5ad5650a340197
  | 7, 2, 8 => 0x9821b7e5ad5650a600260909f96b59c428d07000009820e7e5ad5650a6001f96b559428d01c80d7000009f1f96b559428d06002607e5ad564ea34072700277981f96b559428d0700000982166b559428d06002607e5ad671594288f7981f96b5a65650a3408f8981f9781ad5650a340728002607e5ad428f034055700000981f96b50a340116002607e5955650a3403b7002607e5ad5650a340b3700000981f96b50a340556
  | 7, 2, 9 => 0x2607e5ad5650a3d48f7002608a5ad5650a340277002607e5ad564d023c72700000982426b50a340276002607e5ad56538428d07002607e5b96b559428d07002607e5cd6b559428af7002839f9f96b559428d07002607e5ad5653b428d07001f96b559428d02bc0d70026086df96b559428f07002607e5ad5f959428d0700000981ad5650a23c276002607e5ad56548340727002607e5ad5650a09c1e700274981f96b559428ba7
  | 7, 2, 10 => 0x279981ad5650a340277002608a5f95650a3403b700000982427e50a3403b600260895f96b559428d07002607e5ad5650a3400e700260909f96b50a3d4d07002607e5ec6b559340727002607e5ad5650a340037002607e5ad5650a340b7700260955ad5650a340277002606b55943d0a340277002607e5ad5650a340ad70027c981f96b559428d07002607e5ad53d0a340557002607e5ad63959428d0700000981f95650a23c3b6
  | 7, 2, 11 => 0x2606b559428d009c1e700279981f95650a3403b7002608a1f96b559428d07002607e5ad5650a3402670026086df96b55953d0a7001f96b559428d00340b7002607e5ad5650a398d07002607e5ad5650a34037700260955f95650a3403b7002607e5ad5650a2e8957002607e5e06b595564d070027e981f96b559428ba700000982296b5593d4d06002607e5ad5651e428ea7002609221b7e5ad5650a7002607e5ad6090a340ba7
  | 7, 2, 12 => 0x2607e5ad5650a340af700260945f96b559428d07002607e5ad44d0a340557002607e5ad428d01543b7002607e5ad5650a3a8ba700283981f96b559418d07002607e559428d00ec3a7001f96b559428d93400d700281981f96b559428d07002607e5ad5650a340727002607e5ad5653a428a27002747e5ad5650a3400d7002607e5ad564d01c86b7002607e5ad564d01c86f7981f96b5a65650a340558002607e5ad564d02a0727
  | 7, 2, 13 => 0x26086df96b5594283b7002607e5ad564d01c8557002607e5ad5650a2e88f7001f96b559428d00340c7002607e5cd5650a340af7002607e5ad5650a3408379fa607e5e06b559428d08002607e5ad428d0288557002607e5ad5650a23c867002607e5ad5b159428d07002607e5ad6a159428d07002607e5ad428d02d4557002607e5ad5a1594288f7002607e5ad56548428ba700267981f96b559428d07002607e5ad428d0154277
  | 7, 2, 14 => 0x26086df96b559428a27002606b559428d009c227002607e5ad56536428d0700260815f96b559428d07002607e5ec6b559428ba70026d981ad5650a3402770026086df96b559428b57002606b5594e90a34027700260909f96b50a340ba70027e7e5ad5650a3400d7002608a5f9781ad564d07002607e5ad5650a3407870026086df96b5594281970026086df96b55942827700260945f97c959428d0700283981f96b559428cc7
  | 7, 2, 15 => 0x2607e5ad611594288f7981f9781ad5650a3408f89fa60909f96b559428d08002607e5ad5650a340147002607e5ad5650a364d070026097e427e5ad428d070027a981f96b559428d07002607e5ad5650a2e8a8700274981f96b559428d07001f96b559428ea3400d7002607e5ad5653d4288f70026d981f95650a3403b7000009821b7e5ad428556002607e5ad60559428d07002607e5594e90a3403b7002607e5ad5650a3400b7
  | 7, 3, 0 => 0x2607e5ad67159340727002607e5a65650a3403b700000981f9795ad428d06001f96b559428d023c0d7002607e5ad5650a3403970026083df97c9ad5650a7002606b55942900340277002607e5ad5650a340c3700000981f96b5953a8d0600260909f96b584428d07002607e5ad564d01c8677002607e5ad5650a3404f7001f96b5595210a3400d700260909f96b53d428d07002607e559428de3403b7002606b5a65650a340277
  | 7, 3, 1 => 0x260909f9735ad428d07002607e5ad5650a2e8557001f97b1ad5650a3400d7002607e5ad5650a23c7d7002607e559429003403b7002607e5ad5650a340977002607e5ad5650a340057002607e5f56b559428d07002607e5f26b5594288f70026d7e5ad5650a340ba7002607e559428d00ec357002607e5c36b59c5650a70026086dad5650a340b57002607e5ad5650a3400c7002607e5cd6b5594288f70026086dad5650a340277
  | 7, 3, 2 => 0x1f96b55c5650a3400d700260909f96b595428d07002607e5ad5650a3402f7982427e5ad5650a3408f8981f96b559428d023c0d8000009823b7e5ad428d06002607e5ad61159428a8700260909f97c9ad428d07002607e5ad655594288f7002607e5ad5650a3409570026086df95650a3403b7002607e5ad5652c428d070027e981f96b559428d0700000981ad564d01c8276002607e5cc6b559428ba7002607e5ad6ad59428d07
  | 7, 3, 3 => 0x2607f1f96b559428d070026083df96b559428d07002607e5ad56548428d07002607e5ad5654d428d07002608ddad5653d428d07002607e5ad64159428d07002607e5ad428d02bc55700000981f96b559418d06002607e5ad5650a3a8d07002607e5ad5650a340417001f96b559428d02a00d700000981f9564d01c83b60027e981f973559428d07002607e5e06b5594e8d07002607e5ad564f5340727002607e5ad428d01c8557
  | 7, 3, 4 => 0x981f96b559428f03408f800000981f96b559428cc6002607e5ad53d3d428d070026086df96b559428af7002607e5ec5653d428d0700286982427e5ad428d07002607e5ad5650a3408f7002607e5e05650a3c0d07002607e5ad56530428f57002607e5ad5650a3a0d07002737e5ad5650a3d4d070026086df96b559428727002607e5ad56538340ba700000981f96b554428d0600000982267e5ad564d06002607e5ad64959428d07
  | 7, 3, 5 => 0x262981f95650a3403b700283981ad5650a3402770026090a297e5ad428d07002607e5ad58559428d07002607e5ad5650a388d0700260955f96b5594288f7002608ddf96b559428d07002607e5ad5650a23c807002607e5ec6b559428d07002607e5e06b559400d07002608a5f96b5594288f700000981f974dad564d0600000982427e5ad4288f6002607e5ad67159428ba7001f96b559428d01540d7002607e5ad56553428d07
  | 7, 3, 6 => 0x282981f96b559428d07002607e5ad564d02e872700260909f96b5a3428d07982558a5f96b559428d08002607e5ad57159428d07002607e5ad57559428d07002607e5ad5650a340b8700260956427e5ad428d0700000981f976559428d0600274981f96b50a340557002607e5ad5650a3409b700279981f96b5594288f7002607e5cc5650a340ba7002607e5ad5ed595210a7002607e5ad5650a3ecd0700000981ad5650a2e8276
  | 7, 3, 7 => 0x2607e5ad60159428d07002606b559428d009c247002749821b7e5ad5650a7002607e5ad56511428d070027e982557e559428d0700000982426b548428d06981f96b55953d0a3408f8002607e5ad5650a340c97002607e5ad5650a3406b700000981f95650a2e83b6002607e5ad5650a3d4ba7002607e5ad5650a3406f7002607e5ad428d01544f700283981f95650a3403b700279982427e5ad428d07002607e5ad5650a340a87
  | 7, 3, 8 => 0x2607e5b66b559340727002607e5ad59159340727002607e5cc6b559428d07002607e5ad5650a3405570027e981f96b50a34055700000a0e6086dad5650a6002607e5e36b559428d07002607e5ad5653d34072700000981f96b5715650a600260781ad5650a340277002607e5ad5d959428d07001f96b59c5650a3400d7002607e5ad5650a340c67002607e5ad5650a3404d700285981f96b559428d07002607e5bc6b559428d07
  | 7, 3, 9 => 0x981f96b55942819600279981f96b559428c67002607e5ad428ea340557002607e5ad5653a4288f7000009e5f96b54f428d06002607e5e05650a3403b7000006b559428d009c0d6002607e5ad61159340727981f96b559428f0340558002607e5ad5650a340117
  | 8, 0, 0 => 0x981f96b5594e90a341e79981f96b559428d07982557e5ad5650a341e608a5f96b559428d0700260909f96b50a341800981f96b5594288f6981f96b5955650a341e607e5f26b559428d07981f9735ad5650a341e607e5ad61159428d07981f96b5594f50a341e607e5ad5650a340ba7002607e559428d00eda607e5ad5650a3d4d07002606b559428d009da607e5ad67159428d07
  | 8, 0, 1 => 0x981f96b559428d009de607e5ad5650a3403b7981f96b55953d0a341e607e5ad5650a3c0d07002607e5ad5650a341a60909f96b559428d07981f96b559428d0035c007e5ad5650a3400d6981f9781ad5650a341c00981f96b559428ba6a0e607e5ad5650a341c00981f96b5593407269821b7e5ad5650a341e607e5ad5650a400d07981f96b5a65650a341e6d981f96b559428d07
  | 8, 0, 2 => 0x981f96b559428d0155e607e5ad5650a340a87981f97b1ad5650a341e607e5ad5650a3408f7981f96b5595210a341e607e5ad5650a3a8d079fa607e5ad5650a341e74981f96b559428d07981f96b559428d02bde607e5ad5650a3407270026086df96b559429800981f96b50a340556981f96b559428d0289e607e5ad5650a340b57
  | 9, 0, 0 => 0x981f96b559428d06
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
  | 0, 0 => 0x71c718e48000fffffffff0003ffc0f81c4000fffffffff00000ffff803c000fffffffff0003ffc007ffc000000ffffff
  | 0, 1 => 0xfffffc007ffc3ff000001fff0003ffffffffc000fff0000000000003ff8000000fc0001ff00000003f07e38000e38e39c6d
  | 0, 2 => 0xf0000007180003c0000001ff0ff0fffc0f81c7fc300003e071fffc003ffffffc3f03fffe00ff0fc003ff803fc3f000ffe00f
  | 0, 3 => 0x38e38e71b4000000e39c6d0000000000003fffffffffffffffc71c718e4bfff000fffffffffc000718e4bfff000000000
  | 0, 4 => 0xfffc003fffffffff000000000f000003ff8003c00000ffe0000f03f00007fc03c0000001ff000f0003f07e3803c000fc1f8e
  | 0, 5 => 0xffc71c000e4bfc3fff03e0710fffffc007ffc3c3fff000071f0fc0ffff803c03f03f00000ffffffffffffffffffff000000
  | 0, 6 => 0xf03f00007fc003c000fc1f8e00f0000007e38000e38e39c6d00038e00071b7fff1c71c63920ffc71c718e483fffff001fff
  | 0, 7 => 0xfffc000000003c00fffffe0000fffffffffffc3ff000ffe0000fffffc007ffc3ff0000000000003ffc0000003c0fc0001ff0
  | 0, 8 => 0xf0fc01fff803fc3f1c71c6392f0fc0ffff803fc3f0071c6002ff0fffc0f81c7c3f03fffe00ff00c0fc0f8007ffffffffffff
  | 0, 9 => 0xf000003ff800003c000fc1f8e00f0003f00038000e38e39c6d00000e38e71b4000038e3800dfffc71c718e4bfff0071c6392
  | 0, 10 => 0xf0fc7ffff8e7fc3fffffffffff0fc0ffff803fc3f000ffe000f0fc000000003c0003fffe00000000fc000003c3c000ffe00e
  | 0, 11 => 0xfffc000000000000fff000000ff03f03ffffc3ffffffffe07ffffc0fffffffc3c003f001ff0f0fffffffffffc3ffc0001ff0
  | 0, 12 => 0x38e00e0187fff1c71c6012fffc71c018e4bfc3fff006071fffc71c718e4bfc3fff03e071ff0c71c018043ffffffffffff
  | 0, 13 => 0x3ffc000003c00000ffe000f0000000f80003c0fc0001ff00f03f000001c0000e38e3806d00038e00e71b4000e38e39c6d
  | 0, 14 => 0xfffc00000000003cffffc1f8eff0fffffffffffc3000fc1f8eff0fffffffffffc3fff03e071ff0fffc000003fc3000000000
  | 0, 15 => 0xf0000707e3803c000fc1f8e00f0000700e0bffffffffe07f0ff3f03f001fbffffff03fffff0f00000ffe3bffffffffffff
  | 1, 0 => 0x3ffc0000000001c7000000f0f0000718e0bc00000ffe000f0000007180003c01c0001ff00f03f00007fc03c01c0000390
  | 1, 1 => 0xfffc71c718e4bfff1c7000000fffc000718003fff1c0000390fffc000700e0bfff000000000f00071c7180003c01c7000390
  | 1, 2 => 0xfffc71ffffffc0001c7e39c6dffffffffffffffffe38e39c6dffffffc7f8fcffff1ffffe39fffffffc71fffffff1c7ffffff
  | 1, 3 => 0x3800000000000001c00ffffffc7f8fcc03ce381f83e3fffc7ffff8e7c3c01f8e3839dffffffc71ffffc00e381c7c6d
  | 1, 4 => 0xe000000000000000000003fc31c7e07c1c00000038e71b4000000e01c0c0000000000000000000000000
  | 1, 5 => 0x38e00000000000000000000000000000000e00e01c6cf0ff81c71f1883c0e00001ff000038038e71b4000e00001c60
  | 1, 6 => 0x38e3807033fffe381c639200038e000000000000000000000038038e7180000000e39c0c0ffc71f8e0e48000000e39c6d
  | 1, 7 => 0x71c718e48000e3803806100000e38e0034000e38001c6d00000038e71b400000000000000038e38e0000000e38001c60
  | 1, 8 => 0x38038071b0000e00001c60000380000000000000000000000000038070300000000000000000003800000000000001c00
  | 1, 9 => 0x38e38e0000000e38001c6000038e3807030000e3800000000038038e7180000000e39c0c00000038e0000000000000000
  | 1, 10 => 0x38e3fff1b4000ff8e39ffd00038e3fe7fbc000fffe3fc7d00038fffff1bc000fffe39fff00038e3fffffc000e38e39c6d
  | 1, 11 => 0xf0ff8ffff803c3fffffe39fff0fffffc007ffc000fffe39c6dffff8e3fffffffff000ffffff0003ffffffffc000fffe39c6d
  | 1, 12 => 0x3fc3fffe3fc7dff0fffc0f81c4000fffe39c6dff0ffff8f81c7c3fe3ffffc6ff0fc0ffff803c000e3fe39c6d
  | 1, 13 => 0x3807e33c0303f03ff810f00000007fc0000000001f800000000000000000000000000
  | 1, 14 => 0xff0c0000f81c4000fffffffff00000000000000000000000000000003f07e00000000fc1c0c0f0fffff001c4000000fc0000
  | 1, 15 => 0x3f07e00000000001f800000003f07030000000fc00000000000007e00000000e01c0c000000000000003c0001c0382
  | 2, 0 => 0xf000380703003c00000000000f0003f0000003c000001f8000f000380703003cfff03e07100f0000007e3803c000000000
  | 2, 1 => 0xfffc003fffffc03c000ff9fef00f3ffffffffc03c000ffff8e00f0003fffffc03c000fc1f8e00f0003f0000003c000001f80
  | 2, 2 => 0xfffc71ff1fe7bfff1c71c6392fffc71ff18e4bfff1c71c7f92f0fc0fffffe3fc3f03fffe00f0fffffff07ffc3fffff001fff
  | 2, 3 => 0xf0003f07e38000e38e39fed0000000007e00000e38e39c6d0000000000000000e38e39c6d00038e38e71b4000e00001fe0
  | 2, 4 => 0x38e3fe71b4000000fc000000038e38e71b400000000000000038e38e71b4000000ff800000f3803f07fb803c000fc1f8e
  | 2, 5 => 0xe38e39c6d0000000000000000e3800000000038e3fe7fb403c000ff9f8e00f0003f07e3803c000fc1f8e
  | 2, 6 => 0xf38e38e71b403c00000000000038e3fe7fb4000e38ff9c6d00038e38e7fb403ce38fc1f8e00f0003f07e38000e38e39c6d
  | 2, 7 => 0xf00000007fc0000fffffffff0000000000000000000000000000000000000003ce38ff9fef00f0003fe7e3803c000fc1f8e
  | 2, 8 => 0xe00001fe00000000007e0000000000000000038000071803c01c000039000fc0fc00003ffff000ffffff
  | 2, 9 => 0xf00000000000000fc0001f800003f00000000000fc0001f800003f00007180000fc0000000f0fff03ff803c000fc0000000
  | 2, 10 => 0xf03f000000003c0000001f800f038000071803c00000000000f00000007e003c0e00001c600f000ffff803c3c0000001ff0
  | 2, 11 => 0xf03fe0007ff43c3fff001ff1fffff03fffffc3c0fffffffff0f03ffc007fc03c0fff001fff0f03f00007fc03c0fc0000000
  | 2, 12 => 0xf03f1c007fc3ffffc71c6392fffc71c718e4bfc3fff03fff10f03ffc007fc3fc3fff03e0710fffffc007ffc3c0fff001ff0
  | 2, 13 => 0x38e38e71b400000000000000038e38e71b4000000e380000f03f03807ff03c0fc0001ff00f03f00007fc3ffffc71c7ff2
  | 2, 14 => 0x3fe00000003c0fc0e39ff00f03f00007fc03c0fc0001ff000038e38e7fb4000000001f8000038e38e71b4000000000000
  | 2, 15 => 0x3fe38e71b43c0ff8001ff00f03f00007fc0000ff8e39fed0003fe38e71b4000fc000000000038e38e71b4000000000000
  | 3, 0 => 0xf0003f07e3803c000fc1f8e0000003f000003c0ff8e39ffd0f03fe0007fc03c0fc0001ff00f038e38e71b43c0000000000
  | 3, 1 => 0xf03f00007fc003cfc0fc1f8e00f0003f07e38000fc00000000f03f03f07fc03c0fc0001ff00f03f00007fc003c000fc1f8e
  | 3, 2 => 0xf0003fe7e38000e38ff9c6d0ff3f03f07ff83fcfc0001ff00ff0003f07e383fc0000000000f03f00007fc03c0fc0001ff0
  | 3, 3 => 0x3ff000001fff0003ffffffffc00000000000000000000000003fcff8ff9fff0f03fe0007fc0000ff8e39c6d
  | 3, 4 => 0xf003ffc007fffc000000000000000003f000000000000000000000000000000000000ff80000000003f00000000000e38000
  | 3, 5 => 0xf0fc003ff803fc00ffffffffff000003ff8003c00000000000f000000000003c00000000000f000003f00003c00000e38000
  | 3, 6 => 0xfffc71c718e4bfc3fffffe071ff0fffc0f81c7c3f03fffe00ff0000ffff8003c3f03fffe00ff0fc01fff800bfff000ffffff
  | 3, 7 => 0x38e0000003c00e00fffc60f000003ff8003c00000fffc0cf000003ff8003c00000ffe000fffc71fff8e4bc001c7ffe000
  | 3, 8 => 0x38e3fe71b4000e38e39c6d0000000000000000e38ff9c6d00038e38e71b400000000000000038e38e71b4000000000000
  | 3, 9 => 0xf000003ff8003c00000ffe000f0038e3fff1b7c00000ffe000f0038e38e71b7c00000000000f0038e3ff8003c00000ffe000
  | 3, 10 => 0xf0003f07e38000000001f8000f0003fe7e3803c000fc1f8e00f0003f07e3803c000fc1f8e0000000000003c00000ffff80
  | 3, 11 => 0xf0f0003ff8003c3c000fc1f8ef0f0000000003c00000ffff80f000003fff033c00000ffe000f000003ff8003c00000ffe000
  | 3, 12 => 0xf000003ff80003c0fc0001ff00f03f00007fc03c0fc0001ff00003f00000003c3ce38ffffef00038e38e71b7c3c000ffff8e
  | 3, 13 => 0xff03fe3fffff43c0ff8001ff00003fe38e71b7fc0fc0fffff0ff00003ff8003fc0fc0001ff0ff00000000003c00fc0ffe000
  | 3, 14 => 0xfc00000000000000000000000e380000000000003fffffc000000000000fff3f03fffff83c0fc0001ff0
  | 3, 15 => 0xff0fffc0f81c7c3ffffffe00ff0fc0ffff803c3fffff001fff0fffffc007ffc000fffffffff0003ffc000000000000000000
  | 4, 0 => 0x3ffc000003ffffffffffffffffffc718e4bffffff000000fffc71c718e4bfff000000000f003ffc718003fc3fff03e071
  | 4, 1 => 0x38e38e71b40000000000000003fff8e0000000fff0000000003ffc007180000fff0000000003ffc000000000fffe01c0c
  | 4, 2 => 0x3fff807030000fff00000000038e38e71b4000000e380000003fe38e71b4000fc0001c6000038e38e71b4000000e01c0c
  | 4, 3 => 0x3ffc000000000fff000000f0fffffff803c000fffffffff0003fff8e71b4000fffe380000003ffc007180000fff000000
  | 4, 4 => 0xf0003f07e3803c000fc1f8e00f0000000000000ffffc1f800003ffff07030000ffffc00000003ffc000000000fff001f80
  | 4, 5 => 0x3ffff00000000fffe39c6d0003ffc000000000fffff80000003fff8e7fb4000fff00000000f3ffff07e3803cfff000000
  | 4, 6 => 0x3ffc000000000fff00000000f3ffffe7fbc03cffffc1f8e00f0003f07e3803c0000000000003ffffe7fb4000fffff9c6d
  | 4, 7 => 0xf03f00007fc03c00000000000f03f00007fc03c0ff8001ff00f03f00007fc03c00000000000003ffc007e00000fff000000
  | 4, 8 => 0xf03ffc007fc03c0fc0001ff00003fff8e71b4000fff0000000003ffc0000003c0fff001ff00f03ffc0000003c0fff000000
  | 4, 9 => 0xf000000000000000fffff9c6d0ff3ffff07ff83fcfff001ff00f03ffff07fc03c0fff001ff00003ffff000003c0fffe39ffd
  | 4, 10 => 0xf000003ff8003c00000000000f003fffff8003c00fff000000f003ffc000003c00000ffe000f000003ff8003c00000fc0000
  | 4, 11 => 0xff03fffffffc3fc0fff001ff0ff03ffc000003fc0000000000f0f3ffffffe3bc00ffffffc6df003fffff8003c00fff000000
  | 4, 12 => 0xfffc003807033fff000000000fffc71c718e4bffffff03e071fffc0ffff803fffffff001ffffffc003fffffffff000000000
  | 4, 13 => 0xfffc000000003fff000000000ffff8e38e71b7fffe38000000fffc0038e0003fff000000000ffff800007183fff000000000
  | 4, 14 => 0xfffc000000003fff000000000ffff8e3fe7fbffff000fc1f8efffc000000003fff000fc0000fffc000000003fff000001f80
  | 4, 15 => 0xffff8e3fff1b7fff000ffe000fffc000000003fff000000000fffff03f07ffbfffff8e39ffdfffff00007fc3ffffc0000000
  | 5, 0 => 0xfffffffff8003ffffff001ff0ffffffff07e3bffffffe39c6dffffffc000003ffffc0fffff0fffc003fffe3bfff000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x30c31864800049225e4b000012480780c000025b494906000006d25001800024924adb6000092400241800000024a4b0
  | 0, 1 => 0x334924006d3c0cd0000012490001b6db7b6d80006db4949060001249b792c00006c024adb00000925b03618000618618c24
  | 0, 2 => 0x644000050824118800024a6b055052480f81c554100002a0713374002484924c1501bdb400f3054002480024810000100000
  | 0, 3 => 0x11158638e71b4445000a2946911140020841259986db7defb6666030c718e4999800034a6b06660000508a41998000100200
  | 0, 4 => 0x7774002dadbe5ddd000921249744124bff92c1d10000b6a4b04721b0092ffc11c800024b6f02270927f07e3889c000b41688
  | 0, 5 => 0xaa8514000c0974392402a0710b3e49000492424392400004130dc0b648003c02702d00000f7775b6ffffffdddd6dbdb5b4f
  | 0, 6 => 0xb22d00006d008bc249b41f8e02b0924006c38445a28a29c6d01168a0006135bba1451423920aa871c318e482aa34d000b06
  | 0, 7 => 0x7ffe492484925f32b6db6adb60bbfffdb7fffc2efdb66df6f90bbedb4006d3c2ef924001249088adb40024193c8b4024bff0
  | 0, 8 => 0xb0dc01e69002e8320c71c6192a0c807d65001a832007184002990e4d80d0106c17036934009900c0d80d0005fffb6db6bfff
  | 0, 9 => 0xb04004b6d00008bc249d81b0e20d0027600038445a38c3184d11140e38e51b4405038c3000daae851c610c0b9ba0071c6292
  | 0, 10 => 0xb0dc3ff7d867ec3727fdb490fb0dc0ff6d003ec37036db4009b0dc092480026c3203fdb400680880fd25001ac3401bdb400e
  | 0, 11 => 0xbbfe492484926222b7f494906bb62d4b6d6d02e7793fdb404ff7fc0ffffdbff1ea03f6df6f6b0ddbffffb6fec376e4b6adb9
  | 0, 12 => 0x11070c00e0187b32187186012cea871c018c4b3439a6006051ee68618518a4330259601e030cc08618018042effb7fdb5b4f
  | 0, 13 => 0x880b6d8050003d10492b7e4b0d4012480f80c13c8d8024b6f04d036000281c0445c38c3806d11178e00e61b4445c30a39469
  | 0, 14 => 0xff7e492484926a9edb6b55688dd0fffdbfb7df743b6d6e0dc7dd0f6d89f93c7743db603e071dd0f6d80d0107743924020041
  | 0, 15 => 0x22f0924706e388b82497c0f8622e0104700e0bf77dbfdbe07f6dd36276281fb7effff03fb7fd6b1b6c0fecfbfdfdb6b7f6f9
  | 1, 0 => 0x8889f7d25241a2221c7084102e6e030c718e4b9104927de4b0e4402087182413c81c024b7f04e21f0092bec13881c0042390
  | 1, 1 => 0xeee871c718e4bbba1c7184302eee8618718a43bba1c4142390eee8514700e0bbba104100200ecc871c71864b3aa1c70c6392
  | 1, 2 => 0xfffc71efbdfee6671c7aad56beee9f7df7bedbbba71c718e24eee975c778ecbbba1df5d6396eee8f3c71ae5bbba1c73ce7b2
  | 1, 3 => 0x3801000000200201c00ffef7dc7f8fcccf9c711f83e3fefc7ff7d8e7d78d1f8c7239deffefbc71ef7f955aaa1c78dd
  | 1, 4 => 0x102000004100000e00000800000100082108330638ee07c1c11148238a71b4004208e01c0c0010002004020000208400804
  | 1, 5 => 0x10010438e10804000008200000001041040000044e08e09c6ca1cb81ce371891c8e0024bef011178028a71a4040e00209c60
  | 1, 6 => 0x138e3847031998e38552a9400038e104201000082000000011038438e7180404618e39c2c1aa95578e1c88445410e39469
  | 1, 7 => 0x111638e39c76c445c3083906911160e30c4134445a2882184d11160828a51a444582082104910038e38e3090040e38619c64
  | 1, 8 => 0x11178a38a71b4445e20a29c691117882086124445c20a2946911168a3887134445a28c2184d1116083885124445a20a21c49
  | 1, 9 => 0x11178e38e71b4445e38e39c6d11178e38c7134445e38c3184d11178c38e71a4445e38e39c6d11170c38e51a4445c30c31049
  | 1, 10 => 0x1117aebbff3f4445ef8e7bdfd11179e7be77bc445ebae3fc7d11178efaf71bc445e79e39d6f11178e39ef3f4445e38e39c6d
  | 1, 11 => 0xb0df8ff6d203c6eff7de39f6f1bbedb6086d3c667f7de39d6f77778e3defbf5ddd820b6b6f91117befbff7fc445efbebdd6f
  | 1, 12 => 0x901203747fbee3fc7ddd1f6da0fc1e6647fbee3dc6ddd0f6db8f91c6c77e3ffbdc6fb1de0ff6d413e467e3febdc6f
  | 1, 13 => 0x20400024000000000004800000230923907e3248b276275f81472090092ffc0088240241f800220000004800000240000900
  | 1, 14 => 0x55849252aa5dc0206db6dedb600809252024180200000000002260903f07e00814208fc1c8c294e493f01304810000fc0480
  | 1, 15 => 0x22e0927f07e188b8249fc1f8620d0927f07638830249fc0d8602a0925b07e18024249e81d0e00909272064388b82495c0b86
  | 2, 0 => 0x22f0927e07c388bc249d81b0e22f0003f05a208bc240b41f8822f0823c078308bc49291f23822f0926406c388bc000901208
  | 2, 1 => 0x77f4927fafffccfd249fe9fef22f1b6ff7fef88bc6dbfdffbe22f0927f2fef88bc249fc1f8e22f0927f07e388bc249fc1f8e
  | 2, 2 => 0xeef8f3ff1fe7bbba3cf5c6b96eee871ff19e4bbba3c73c7f92b2fc9fffd7e3ec3727fdb490f2bfedb7f07f3c2efb6d481b4f
  | 2, 3 => 0x22f1927f27eb84cde78e79fed1336982987f244cde38e39e6d1336082084924445e78e39d6d11178e39e73b40c8e40249fe0
  | 2, 4 => 0x31578e3fe73b4c55820fe14c931578e3ce71b4c5582092104911178e3ae71b4c10410ff84a023f3927f27fb88fca49fc1fce
  | 2, 5 => 0x11969a728653c465e38e39c6d1196082084124020e7949090633779e3fe7fb4cbc659ff9fae32f0927f87e388bc659fd1f8e
  | 2, 6 => 0x33f78e3ce79b4cfd82092124933f79e7fe7fbcc75e79ff9def13b79e7be7fbc8bce79fd1f8e22f29a7f07e38465e79eb9d6f
  | 2, 7 => 0x472120092dbc11006db6dedb644012009292c11000000000000001200000000cfde79ff9fef33f79e7fe7fbccfda69fe1fcf
  | 2, 8 => 0x8024000000011c8ec024bff04621b0092fec118848024b6b04503a0092f3c13885c024a7b0449d2b49292fdddd480b6b6f9
  | 2, 9 => 0x4f22400004901388fc024bfb04c03f0092b6c0288fc0241f800903f00827580240fc00019403857f02482424200fc0000900
  | 2, 10 => 0x4f23f00006d013c8fc024bff04f23e0092fbc13c8d8024b6f04f22d00907f013c8f00209e604f2246d2549193c890024b6f0
  | 2, 11 => 0x4f37fa092fff53cbfe424bff17f77f02daffe53c8fdb6dfff64f23f6db7ffd93c8fc924bff64f23f0092ffc13c8fc024bff0
  | 2, 12 => 0xcfabf1cb3ffcbbbafc71c6b92eee971cf39ecb7cbff627fff1cf2bfd897ffc3743db627e4f14fbffb492fffd3eafed24bff6
  | 2, 13 => 0x55178e38e71b55458208210491117ae38e71b5500490e7a4b04f33f2392fff13ccfc0a4bff84f23f2192ffd3bfafc73cfff2
  | 2, 14 => 0x803fe10424117c8fd0e7bff05f23f029affc13c8fd065bff05737be39efff55cdee0a6bff95517ae39ef3f5545ca0a6b4f9
  | 2, 15 => 0x5d17fe39ef7f53c8ff865bff44f23f8092ffc06cdff8e79fed1917fe38e75b4645fe08219491917ce38e71b4645920821049
  | 3, 0 => 0x66f0927f07e388bc6c9fc1f8e6441203f292c17cdff8e7bffd5f37fe39efff57cdfe0a6bff95f37ce38e79b57cd920821249
  | 3, 1 => 0x4fa3f0092ffc0abcfc9fc1f8e2af2d27f07e38220fc94809066f63f03f2ffc1bd8fc0b4bff04f23f01b2ffc19bc6c9fcbfbe
  | 3, 2 => 0x76f1b67fefef9d55eb8ffbcfd6ff3f27f2fff9bfcfc0b4bff86ff2d27f07f39bfc9009012484fb3f27b2fff93e8fc96cbff6
  | 3, 3 => 0x900124b2d00020cd4924952498001b6db7b6da0004924940008000000000001ffdff9ffbfff4fa3fe5b6ffd8665ff9eb9d6f
  | 3, 4 => 0xf44092648241bd10000920000e44124bf792c3910492fde4b0c401249b792c2c10492ffc4a0a04124bf51202400492ebc420
  | 3, 5 => 0xf45524bff92e7d106dbffedb6f44124bff92c3d10492ffe4b0f44124b6d0003d10480b6a4b0f440003f81203d10410f38420
  | 3, 6 => 0xeee975d758e4bf53db6ffe4f1dd0f6d92f81c7d374bfffe4bff4c92ffff92dac374bfdb400ff4c925fff92cbddd492fff6f9
  | 3, 7 => 0x8003ae9252013d50e92fffcf0f54324bffd3c3d1469afffcbcf45124bffd2e3d1069affecb4fee975fff9ecbf325d7ffe5b2
  | 3, 8 => 0xf557aebfff3f7545ebaeffcfdd5172cbbfd3e6c55ebaffdced9117aebaf71b6445cb2cb504991178e38e71b6445820821049
  | 3, 9 => 0xf66124bffdac3d106d2ffedb0f557aebfff3f7d55cb2fff4f9f5578e3ce71b7d55820921049f443aebffb2d3d10cb2ffe4b0
  | 3, 10 => 0xe6f1b6ff7fefb1a86db6dffb6b2f1b6fff7ebacbc6dbff5f8ea2f1b6ff57e3a8bc249fc1f8e8081b6d25241bd986d2ffffb0
  | 3, 11 => 0xf6f124bffdae3dbc249fe1f8ef6f0002484823db86dbffffb6f4d1b6ffff6fbd346dbfffdbef4c1b6fffb6dbd30492ffe4b0
  | 3, 12 => 0xfc4364bff92c37c8fd2effff0cf23f49b7ffc33c8fc024bff08803f49252403dfdefbffffff9197befaf75bfdbc6dbffffbe
  | 3, 13 => 0xff77febfffff73c8ffa6dfff49917febaf75b7fd8fd2fffff0ff6364bffdbc3fd8fc0b6bff0ff62402484903f10fd2ffedb0
  | 3, 14 => 0x888b6d9250002222fe4000900888adb520241a222f3c410804888a4909292c2222924000000fff3f6ffffffb3e8fdb6dfff6
  | 3, 15 => 0xdd8f6d80f81c6e37fffdb490fb8de4ff6d003e2effff495b4f8bbedb4006d3e222fff6dedb6888bffd25241a222fff494906
  | 4, 0 => 0x889bfff25643bbbafff7defb6eeebffd75ae5bbbafff594b06eeea79c718e4bbba924100200eccbffd75a65b763fff4be977
  | 4, 1 => 0x999fcf38e71b6667924821049988bfffaf349a622fffcb4906898bffda7759a262fff495946888bffda7349a226fffe95d0e
  | 4, 2 => 0x999ffffad753e667fffcb594f999fefbaf71b6667db6ebd469999fff38e75b6667fe4a29d69999fdf7ae75be667b6dea1d4f
  | 4, 3 => 0x8aabffd256c1a222fff6d4d86b9dffff6d653e667fffeffdff999ffffaf75be667fffebdd6f999ffffaf75be667fffebdd6f
  | 4, 4 => 0xaafbffff57e3aabeb6dfc1f8eaafa492404822abaffffd5f86a8dbffff5763aa32ffffd4d86a8cbfff65241a2aafff6d5f86
  | 4, 5 => 0xb9dfffffd773ee77ffffbdd6fb9dffff6d653ee32fffffcda69bbffffbf7fbe6effffcb5b4faafbffff57e3aabefffd95b0e
  | 4, 6 => 0xcc8bffdb7b6db322fff494906bbfffffff7fbeefffffff5fcfbbfedb7f87f3eeff924921249bbfffffff7fbee77fffffddef
  | 4, 7 => 0xcfabfd9b7ffc33eadb66df6f0cfabfb5b2ffdb3eaffc65bff4cfabf9092ffc33ea924001240ceabffdb7fedb3aafff6dffb6
  | 4, 8 => 0xdfbffffbfffff7effe4a6bff9dd9ffffbff7ff767fffeffdffdd9ffff2d653f3eafff6dfff6cfabffdb7ffdb3eafff495b46
  | 4, 9 => 0xfcca492480003f77ffffffdffeffbffff7fffbbfeffffdfffeefebffff7ffdbbfaffffdfff6eccbffff7b6db7effffefffff
  | 4, 10 => 0xfddf6dbffd3e7f77924921049fccbfffffb6dbf32fffffedb6fccbfff6d241bf32fffffedb6fccb6dbff92c3f32b6dfe0d86
  | 4, 11 => 0xffebfffffffdbffaffffffff6ffebfff6d6d1bffa924921240fefbffffffefbf77ffffffdfffddfffffff7fff77fffdb594f
  | 4, 12 => 0xfffecb3c87937fffb2cd21a4dfffe79e79cf6ffffdb693f279fffe4ff6d493ffffb6d921b4ffffe492dadbe7fff924921249
  | 4, 13 => 0xfffed92486d27fff924b616c9ffffcf3ce79b7ffff3cd31a4dffff4d3ce59a7fffd34d31249ffffc92ca79a7fffd24b29669
  | 4, 14 => 0xffff692dadbe7fffda4921249ffffdf7fe7fbffffb6dfe1fcffffedb7686d3ffff924fe16c9fffe493684927fffb64b61fc9
  | 4, 15 => 0xffffefbfffbf7fffdb6fff6f9ffff6dbffdbe7fffdb6db5249fffffb7fafffffffffcf7bffdfffff92daffe7ffffe4921b49
  | 5, 0 => 0xfffffffffffffffffffffffffffffffffd7f3ffffffffbdf6ffffffff6d6d3ffffff6fffff9fffffffffffffffffffdb5b4f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 648 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wjoin_576_648 : ∀ i, 576 ≤ i → i < 648 → wireDOK i = true := range_split wjoin_576_624 wcheck_624
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_576 : ∀ i, 384 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_576
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_384_648 : ∀ i, 384 ≤ i → i < 648 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_648
private theorem wjoin_0_648 : ∀ i, 0 ≤ i → i < 648 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_648
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 648 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_648 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 648 then wireAt i else 0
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
private theorem z5_c9 : span (Z 5) 30 288 = true := by decide +kernel
private theorem z5_b9 : ∀ i, 288 ≤ i → i < 318 → Z 5 i = true := span_ok z5_c9
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 5 i = true := range_split z5_b4 z5_b5
private theorem z5_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 5 i = true := range_split z5_b6 z5_b7
private theorem z5_m0_4 : ∀ i, 256 ≤ i → i < 318 → Z 5 i = true := range_split z5_b8 z5_b9
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 5 i = true := range_split z5_m0_2 z5_m0_3
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5_m3_0 : ∀ i, 0 ≤ i → i < 318 → Z 5 i = true := range_split z5_m2_0 z5_m0_4
private theorem z5 : ∀ i, 0 ≤ i → i < 318 → Z 5 i = true := z5_m3_0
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
private theorem z6_c45 : span (Z 6) 28 1440 = true := by decide +kernel
private theorem z6_b45 : ∀ i, 1440 ≤ i → i < 1468 → Z 6 i = true := span_ok z6_c45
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
private theorem z6_m0_22 : ∀ i, 1408 ≤ i → i < 1468 → Z 6 i = true := range_split z6_b44 z6_b45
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
private theorem z6_m2_5 : ∀ i, 1280 ≤ i → i < 1468 → Z 6 i = true := range_split z6_m1_10 z6_m0_22
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m3_2 : ∀ i, 1024 ≤ i → i < 1468 → Z 6 i = true := range_split z6_m2_4 z6_m2_5
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 1468 → Z 6 i = true := range_split z6_m4_0 z6_m3_2
private theorem z6 : ∀ i, 0 ≤ i → i < 1468 → Z 6 i = true := z6_m5_0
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
private theorem z7_c28 : span (Z 7) 26 896 = true := by decide +kernel
private theorem z7_b28 : ∀ i, 896 ≤ i → i < 922 → Z 7 i = true := span_ok z7_c28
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
private theorem z7_m2_3 : ∀ i, 768 ≤ i → i < 922 → Z 7 i = true := range_split z7_m1_6 z7_b28
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 922 → Z 7 i = true := range_split z7_m2_2 z7_m2_3
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 922 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7 : ∀ i, 0 ≤ i → i < 922 → Z 7 i = true := z7_m4_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446742884000264192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742884000264192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446742884000264192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [4, 12]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [11, 15]⟩, ⟨.and, [6, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282344974675716237489022017860534272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340282344974675716237489022017860534272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282344974675716237489022017860534272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282344974675716237489022017860534272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_113802__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340282344974675716237489022017860534272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (12 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y true) ≠ renamed (Fin.snoc y' true) :=
    ⟨fun i => (12 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_113802__k11.GateElim.gate_elim 6 renamed true u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18446742884000264192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18446742884000264192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_113802__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_113802__k11

theorem PEqualNP.Outside.V_meta_113802__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282344974675716237489022017860534272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282344974675716237489022017860534272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_113802__k11.Seven.upper, PEqualNP.Outside.V_meta_113802__k11.Seven.lower⟩
