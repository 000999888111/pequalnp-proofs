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

namespace PEqualNP.Outside.V_meta_112415__k11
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
def goal_63 : Nat := 0xffeca000c0000000ffeca000c0000000ffeca000c0000000ffeca000c0000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(13, 45), (14, 30), (15, 31), (15, 47), (18, 50), (19, 51), (21, 53), (22, 30), (22, 54), (23, 31), (23, 55), (24, 56), (25, 57), (26, 30), (26, 58), (27, 31), (27, 59), (28, 30), (28, 60), (29, 31), (29, 61), (34, 50), (35, 51), (37, 45), (37, 53), (38, 54), (39, 47), (39, 55), (40, 56), (41, 45), (41, 57), (42, 58), (43, 47), (43, 59), (44, 45), (44, 60), (46, 47), (46, 62), (48, 50), (48, 56), (49, 51), (49, 53), (49, 57), (52, 53), (52, 54), (52, 60)]
def r1sG : List Nat := [13, 14, 15, 15, 18, 19, 21, 22, 22, 23, 23, 24, 25, 26, 26, 27, 27, 28, 28, 29, 29, 34, 35, 37, 37, 38, 39, 39, 40, 41, 41, 42, 43, 43, 44, 44, 46, 46, 48, 48, 49, 49, 49, 52, 52, 52]
def r2sG : List Nat := [45, 30, 31, 47, 50, 51, 53, 30, 54, 31, 55, 56, 57, 30, 58, 31, 59, 30, 60, 31, 61, 50, 51, 45, 53, 54, 47, 55, 56, 45, 57, 58, 47, 59, 45, 60, 47, 62, 50, 56, 51, 53, 57, 53, 54, 60]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [57342883802421, 29897757564466, 42945767349805, 16609363242270, 32109563359800, 29786423964958, 54001080081973, 47490110665272, 25512594255154, 16618104174622, 29897757367858, 57398600215858, 50702914303262, 25486993534238, 47343880773165, 57359945511480, 50745864369453, 25354017323038, 50693753609784, 50694324368670, 43006282576429, 29812243903006, 57372830414136, 32054216833069]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 7
  | 5 => 298
  | 6 => 1469
  | 7 => 928
  | 8 => 46
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf36d4279eae20abd8038b5bf7f165c647525703a3c5b36291fbd59ea
  | 5, 0 => 0x2c9686ad2a8dbb5e2a09e528291d4eae2864791c27d740212726855e26fa691926a6da4926a353892588bfe72249b8ef215aa3442144ccd321394d8b210111c11fcacef91fc611111f44884e1f139f521e5d289f1e2438241caa710f1c6103031b8c0f311a36c6fe18865f4d1870e68517c9b03c178c6b57170a0ac616ec3b1015ee4e40154d757c1426e2ec13a7b7b612f01297122080bc119c794110d76d95104f0ba2100b267a0ffe242d0eb7eb2b0eb4b6e00e7033040dbcae2c0bf6c54109c1d96308cbc01408c8595a0874a7d60849e03e084252de0524cb0404bcc70504a6f094041930c10394f2be0300865902e3a55d0208b0e300a4a14d007c54ae
  | 5, 1 => 0x62573a7462531cc861f1e89d60e58a955fd9e9c25f32447a5e56b7345b9bdfe25b809d355ada441c5a08481d59f2b0ab59b8a66c57bccbeb56f7330955b366ce55a113235520743453bf8522515079bc4ffaa5d14f920fea4f29cdb14e8535de4cffb9e448ea7d824880ec0348774f9f480b48c1479de19f470625e446a6ba4145e673ea457fa444456701af44ba2e444447ae5643984558429676bf418de9ad40c33f263fe954fe3e400e993dd729ca3dc192583d6a6bde3d2cd9cb3cb47fc93c753dcd3c4103943bcd510f3b9dfcb83b821b443b70da7335c6986c35435f2034ff8f0b3298c17d31d7d84f31b5bc2b307185e530380ba0301453042ca09de6
  | 5, 2 => 0xa4232440a41a7673a3b16bc4a3925c28a1c44ee1a1997e9aa17a1a099f275c559cb677be9b6677679ac129d197a02bbe958bda359531faad93fb258a936d23ed925df52d91b0dafd91236645903d0ac78d278fcb8c4b3e8e8b4465568a88da658a23a10f87d918ad864a631f853cc14a8471d22383ac1cfc8354ed2281c241ed7f6b5b8e7e234d927db3c38c7d4753227d1c29eb7c627f697c31cb7c7bd020b97bba89477b3a32957aed95b07957b42878edfdf67659f05b7512febe7477ff1072764bc6723eef627072c5236f69e3be6f0007fd6e8685166db310ee6cf94bb76b761da26b3b3c6e6926b544691784e968adf37165d6d85563a4022362845029
  | 5, 3 => 0xd5b94996d4f71ba8d4bdb681d4205f7ed2a68e0bd28c9502d142cf4fd12d44a6d009e73ccecb8ed3ccee6667ccee4a34cbce2cd8cbc8e274c9f3ced3c86f3b1dc640e245c50eb80fc5031748c4731161c4379ff6c3158424c2ebeed2c222749dc1bfa92cc14d293ec0c21526bfc1f778bf23eb71bf10ef9abe8d7509be63ad04be59b839bde4a9f4bdc8ba0ebc506f0eb87a9522b721c3dfb5a4e6efb4e83a35b36c0afdb33ecca6b2cc4cb8b1cfd6ecb1648057b0eed91bb0b68054afa7c44faf500badaf4c5beeade16594adac9025ab732be0a9985a6ba963d4f5a905a175a84ab352a7d19724a7d1379aa7ccaa23a75acaf7a6c021c2a66d583da643b7a5
  | 5, 4 => 0xfffb6142ff7979cffeaef001fd6ea8f9fcbe428afbe8830efaaa51a8f8057c73f709db77f5da8c4ef52fc760f36d4a3bf2f2f485f2f2dc26f2f26180f23f14b1f21f19ecf14992b6f12839fbef2a7141eed7433fec2de3d5eb8abd9dea05ebb4e8e1ae46e7fa00c7e727e803e7186c38e465b81ee4478808e3b2ab02e1528627e003fdcbdd6172b9dcc8463edc3b7e8dda87a714d9ce2080d9ae6e0cd769ce4bd75bc975d5c28e2b
  | 6, 0 => 0xd23a4fa0ceed2df0ce0e7820cb26ec30cac3f430c8aade10c4cfba40c2ff2a20be45d6c0be3ffc30babf0350bab00b30b9658c30b7c4e350b0f92d609e33d1b08df58de08cea7750890e91d088fc13e0889bb030871fc6c084b23b007e8fdfb076544d307441a2a06fc084b06b688fe06b19df906aa83e806a0f18c06945a98067c6af70625450a0580ac9d0578b830053de0eb0500f12404cda60004bcc705048465f50425e6190404033803f56bc603e762c7036480d70328857a0268e32c024772a9020c9175020885bc01d3dad301d1a7a201cfc98501b0da2c01a5ad6501915bcb015e878b012a192c00f8bbe600f5e29e00d2cec20081e95100094a57
  | 6, 1 => 0x17b01df217a4fc3a1766b2a617442904173201d6172fbdb516f2b7131631d0491627d0d1161c129c15ad423315231f5a1501900414fbe9f214d4e9af14ba439b14b67c2e1495a71414800fa21450c3d01444ffe614390a69140f8b8113d1216f13c5cf1a13bea2711388ab8e1357029e1334f6891333d470130068031257206612529928119f051411912a05117c6c9f11647fb01120eaba10db8f9d10b44504108d6dfb1065cf8310583fa8103cb77710306e621010531a0fc293cc0f86ef6d0f85ffeb0f7157fb0f2d224d0f25242b0f1d4f220eea920e0ec97f570e62efad0e38b01a0de3c6b80ddef9b40ddbb0630dd920b80dc9ed240dbc8ad60d898078
  | 6, 2 => 0x215bed4a21394d8b211edef6211687b820f75b5a20f4f61620cce047209e212c2083005a2079e93120232cb22012dee11ffca32d1ff381511face0891fa9db7a1f87832b1f87460b1f06bf6b1ef4fbe41eaa6db41e94d6421e19118e1e080dae1d9b67cf1d9998ed1d93bedd1d7e276b1d70ab011d6937b61d65378b1d5b138f1d5416331d2b5d6f1d1bb8261d186b471d0e2be01ca879d21c3e218e1c1389a81c01cdd81b722db31b63f21b1ae4c6e51ade1e521ab036231a6b01df1a26422919c2bfe61995abc919801457197916fb195fc4ba195d11de1939724f190f85b218fa1c5218f7901a18a5700018865f4d184b8856181fff1e17e84e8417b577ad
  | 6, 3 => 0x2d06d4eb2cd656902cd4fb9f2cb2a2cb2c6fcbe02c4ad57d2be61b3c2bdc6d1a2bce28e12ba593ef2b8f08662ae09e972aceb5e62a6b9e032a3e78f42a25a1182a24ac5929e98c4a2986c81e297ec3c129504b02294a1b82293ab3902934841028e4717228834bb52881dc0228752437286fd6452860e3f2282edca627f4bb4c27b4092e27b20afd277174222703204026b7adad26acd48f2686b2d4265693b4264d853d262c23dc25fe661125d5c2eb25939c4725826ef325279742250324b124a018cd23c3623923b7c92e2399e48a23844d1823657fba2355a23b2332c8b52301588722ff1e5d22c321492225c94e222366d921dbbd2a21c625b8218f8b69
  | 6, 4 => 0x39d715a539d5d0ac38f2d4203882791f381b167138167ae63812bc17378b21f737334e0e372ec033372947ae3708de1e3700066336f346ac36a04e4a369cb653363250b436253b8435bd609135a90238359e051435676a72355a3f8f34ff4d9c34ecdbd434d3cd2334ce342b34477e94343038db33905d713387ccc53335b1f23334e2be332e550833201ef332889f603255c253321213ce31cb3db93146f45730f2750030d9089d30cbe07c3098a7a1305a5ddd3059663c3058c0652fd5548a2fbb95322f7745ae2f5ab2ba2e8a1c342e6cbbee2e6976b92e63948d2e5ce8c32e416c892e30d4252dd3b0c72d5221432d40990a2d2b4a3a2d15d1722d15b2c8
  | 6, 5 => 0x45492157452209ab44bc1bd744ba2e4444a77b0d44a5e0ed44a080a444920245447fdc734447ae5643f18ef8434afcaa432d97ad43054ed942bb22d842692cb741d0b38c41ac7d9641676f02411f391140af2504409922bb405800653ff6179c3fc192263f6dc2573f598c363f4d2ac13f331af23ef819793e652c663e606ae23e34a48a3e3495853e275b273e1787fc3dfc6d5f3ddade863dcee1bd3d75b7c83d6abc863d6a6bde3d5525143d1019ec3d0964093d03a79b3ce31c9c3cb0bb203ca8d1573c9b23ae3c998df33c88317d3c631bf23c585c8b3c4abcc83c0eb80e3bc17c103ae911df3a9a58ff3a7849183a4db8bb3a3ec4f93a12ae1d39efcfc4
  | 6, 6 => 0x4def34be4dea550b4d94e8e84d7f81104d69bcbb4d5425494d4ed8184d4e38404d3606c54d0e0a514d0522bd4cf69ca44ce105324cca02a64cc978274c973cc44c90df3d4c6370904c4ec5324c4a26764b6f44bd4b3cfb964b367c5a4afac5024af430674aee035f4ae52d904ade30344a718d064a5bf5944a56fd984a3fb90b4a1021ad49b38f0749aa6efd49363034490a157348dc2ce348d004074895a3e947c02e224768e364476781d1475281cd474b72004745c13046e95f6c46e9288d46e501f346d93eaa46c37d5746c276fb46ade5e5469a77254677a632463e5320460a130b45ecefed45e673ea45d88fcf45ae1bfe45aa191f455c568f455665ca
  | 6, 7 => 0x5890fe3357936a2d577bc008575a7dd1575614875722f9d856dca13856cf1f1956934c7f5672e7af5605320655b4877655a11323557ba261550abdec54facecc54d31b0054b5fefb549a0f15548d40e65485cacc546fa0ed544c680f5448f6175428fe365415a57f541366c4540c696853d9e84553b3228f5346aa8052f41fe152e5fe1d52384ea75205b3f851d9883e51c21e1151b63498515e6cf9511fcf9451042cd050ec5f4450c3a06450723bfc502fe9645018a23e501631724fdd36e14fbf89bc4fbdfb324fbb12c84fb45ece4fa863c04f9097724f6cd6a04f5a5bb44f4bea294f3e422f4eedba2b4ed852534ed841634ebb874b4e4335134e24dc4f
  | 6, 8 => 0x6343286f6315827162eade4c62d75178628acc2c627534ba6269df11624a6bf461bfe5ea61aa4e78615ffae8614757af61466fcf6145574c61313ef8612fbfda61104d2d61040a3a60f263af60c1f82260bfcbf360bd36536093b994604a91e85ff46bb55ff120485fe8d8e95fdfc4e75fd341775fb4ab965f4090245f336b3a5f32447a5f23304a5ee1a3815e4ce12b5e047cd25dda99f75dc0b3195d9e1a625d70589f5c8091a95c6f92b05c22b63d5c04c5af5b80a65b5b4934de5b4466685ac537665abdb0d15ab5643b5aaf9ff45a9feb735a9fccc95a67f1405a4a35135a3ab9d05a1a98785a14b5e0597009a05965d6dd59261f8158c3bd3f58980891
  | 6, 9 => 0x6d07e3fc6cd739f56c9a44756c3aae256c2e63206c204b5c6c138ede6c08eb346be2a0816bdd55766b9577d26b8b966a6b748c796b6be00d6b3b45946b3b3c6e6b324e146b00f3086af1b4856ae111526ad09ef86a937e0a6a8d10fd6a7784b66a77798b6a5b304c69ee0527695fe4d2692ce4c469014ccf68fc363068b085336814ae6b68142456679aee0e671e27a76710b3c066d0fe6c6659dae1664c1a9c66484b3c6632b3ca662d86e86628f90d65d63a9a65acf12965ab14d865ab0aa86581a1616564cbee64cf164964a4742f648dba39644cb143644229cf643bdc2a6403955063e39d6f63ce24a763ce05fd63cc1f8063767e4c6371a4396354f842
  | 6, 10 => 0x78c0927c789a8bc1788e6d49788d0a7c77c33c61779a970a776f804177629181773da9087730f7cf77225c2376e3448f76d552d276a6f2ed7697a14d76603bd6763d4b5e763d172c762b42507603b31c7601fb9d75f1962675ee1baa75e39846758349f8757b05b3754db8f974fd45bd74fb71a574dc2a3674c3104073c1b73e738e49c9737d9e1e722597be7206a3bd71fdff9971a325ef715b5fcd715731eb7154627170e8ab1970caec66709f758770924b2e70778bd6704b9525703d8e666fe90ba56fdbf20d6fbd4e816fbb97076fa29ee66f8047b06ea524106e9c42ba6e67fb316e5ffa506e5031856e3f9ba66de88ffb6dc5ca206d58b99b6d4340d3
  | 6, 11 => 0x833ea177832abff282e5648582cb632782c6d54c82c5e5ca82b5cbb582b2b9ec82b13dda82aa407e8284e8cd82435bd3822a77ed81f8d22381f7e2f181e4888481e036f78193a21c81759f608115ff0681029ce380e153bc80d625bd808bda1d806be23c804b21bb802683fb801533007ff2d4817f8f54a47f8ce1837f4fc0ba7f1ebb9f7f199e6d7eada4507e685c9b7dfc55fd7df821b07de4a6ad7dc42c327d7629697d36d36a7d1381c27c948efd7c882c217c7b64437c711db67c696c817b370d257aa259117a8400097a3223ef7a2ddffc7a205e4e79feb24f79fd4a7279dcfad579baccb2797bc0af7928344579025e3078ef740f78eaae9c78c4e622
  | 6, 12 => 0x8d68c8a58d5331338c6e553a8c6cdaab8c38497f8c22ca0a8bce3e3c8bb322018b4465568b2a03508b05d7708af03ffe8ae92c2b8a91fc518a71e7b58a3e9f4289e0fe6889b7e9ab89b1ba2b89affc2a8950959a8921a23c88b86f8e88a54dd58884cad2887b31b58865b8ed88659a438847cad2883bcfd1878245b7876e7b378764f81d875f26c0875c9fc4875536438735fe30872a8f31870e083b86f3200386ee53f286a86abd8654e000861b183485e4d3c685d6baf385d23bc385add12884f91ec584bd147584b6e1fc84a4658f848462518478f1b3846abfbb8459391a83fda87983edf39383cd53da83bd106a83ae8fff83a5c4918398f88d836edaab
  | 6, 13 => 0x97707cc79758a7fa972b49bc971f9756970ee7459702e51d96da11df96a22b229698181c961a90139601fc7395f2c4f695e808399569885d956870619551033e949861fc94649efa945f04c8945ed8439456a94c944b4dba9432c4619408ef4b93dd364993bf2c8b939ead0993957d8f938889679387f3139352764a930eec5892e3794a9281748592808503926bfbbd926bdd13923b4d4391e5172691c45f669183b67291760406917300679156398190dff35d9093fc129075970e90539ba68ffae1398fc15fa18f7a8c0f8f58018a8f4951688f4780bc8ed6d17a8ebfe1518eaf431b8df2a6788dd4abe98dd142508dc931968d87724e8d7d9de38d69dee8
  | 6, 14 => 0xa25f8e54a258083ca2134456a210f606a137312ea107b81fa0c89a53a07a0ca7a074ef02a06b3019a0570c04a055b751a05598a7a04e9b4ba03036479ffcced99fc5028c9fb2a57e9fa9cfbd9f99ae619f90bdbe9f8abb5c9f5d440c9eceee459ebdaad29eb5cfe19eaceaa39e96ae629e7e13369e7a808a9e687bc49e4e20699dd25b2f9d07c8ca9ce920829cbc28c69c79a0d59c64f7779c3e1d799bbc97de9bbafde49b41a0529b3834b99b1a84369b0c8a479ad845e29ac7bd519a9475c89a91fdfd9a8472b59a6137be9a2c86ee99f75bf7994aa4de993e4bf0993d5a9198f4454498bb67c1988bdc3d98594b8498465a7d97f66f0a97eb23e5977a19f6
  | 6, 15 => 0xabb598f2ab954ab2ab857787ab759d1dab68a6f1ab6263abab326613aad92bafaacf6b57aabbbd70aa35f153aa0c4fd3aa08b27ea9fe2a3ba9f65c2ca9f38682a9e238aca93f0c6fa8fb1b0aa8f8eb29a8bef6f2a8b72938a870f621a7af5e17a7876473a780d10ba76714d6a76625afa74832bda7402b2ea7352ac6a72b1c00a71550b8a6fe2c77a6dc7b81a6cf7934a6c9593ca6c6e40fa67597d1a65cca5ba655c5eaa6402e78a63840f7a60e9a5ba5f068aaa5894032a5860be7a55a74b0a54039ada52d92a2a5037682a4f8b519a45e2542a3c03731a3711472a3501cc8a33050cca32e1e4fa2f6125ca2f2bc3fa2c27d31a2875fbea2845312a2822732
  | 6, 16 => 0xb587f407b53933beb51e74c3b4de47eeb4b3b0bbb4a9ac4fb4a888c2b4944b49b4909cdfb47eb3d7b47a33c7b36c0afdb3487eb5b321bfb6b31d9618b3082e40b2f9fbd7b2e55436b23e9c82b1fb0419b1b009b6b1acf4cfb18b9d34b17f4a1cb179608bb0fce107b0b59da7b0b4d9f3b0a0e424b0954e0ab094842fb075012cb04949e8b043c4f8b03a8612b025cf52b02599dbb010568ab01037e0aff18c23afc950deaf455a95af09b952af08c9d0aed641f4ae898d7eae82f365ae761a3eae1a46bfae169a89adfd30f1add15b64ad5e3b4dacf202e9acb904a5ac9c265eac65d5f9ac532d11ac4a9aa3ac37cd3bac05f031abf5954babcfc589abc22377
  | 6, 17 => 0xc0fcb5a1c0e1bb62c0dda536c0703ce0c0507792c013db1cc003e921bfb89599bf8cf89ebf3f03b7bf3a1c52bf176b9dbe4c855bbe4b7f02be251f1ebde7287ebdd1f6bdbd50df20bd336f56bd1e8435bd17e8e6bd0ea93fbcf785dabcf374e6bcec778abcdfff23bca2df68bc82cd3abc75785abc73d320bc478920bc254964bbfb204bbb9df1ffbb77577ebb2cd60fbb1e73e5bb1d02e4bb185cc9bb0ab1c1bab9d668ba7213bfba50f917b9e573e4b9e31327b9cb3344b844c7e7b8391510b7cc6bbeb7b86075b7b29f24b7a2c903b78887c6b74203acb709cdf7b7055a36b6ca632db68a4ec4b630370ab6043ba0b5ec19c2b5ca5f92b5c86647b5a724e5
  | 6, 18 => 0xcbd0e412cbcd9f62cb6d6a53cb674dedcb5c7530cb50eaf2cb2769bdcb078697caf4afa6caaf166ccaa5f5ceca6a4f5aca0f04f8c9e8c5f0c9883325c968eb78c92249cbc8fd91fbc8f46d55c8e55ee7c8d6c0e0c861adecc83ab4abc81835dbc813795cc7fde1eac7f3b449c7af3e81c719b06ec6e5a80bc6cedb9cc6afe9e5c6656fcec660faa0c63b577dc606effbc5e4f8b0c5de68a4c5a0bc33c59c8622c596c768c58dec40c5812ff6c57a8edcc535ef32c4f8b4ddc462f2bcc4573584c44b3c18c444b9b7c3eeda54c3de076dc3b221dbc367357bc33d36f0c2faa69ac2f26ad5c2e50f28c2d4eaadc2ac769ac24e3043c2278493c1b0f6e7c17ab148
  | 6, 19 => 0xd7a547b1d7a3211ed794942dd775e161d75cce08d72b0c30d70c055fd6f7dcf9d6f41cafd6e9ac51d6c76f17d6859cf8d66b51c5d643a811d62b9a69d61a96fad6169237d5ff7197d5c17eb9d49a26f2d48eede0d48aae64d4813af0d459d9bfd42d2643d3dfdfebd3ca4879d3bb1c89d3a8cfb7d38a77c7d36e230ad36cc114d36aaea6d33f3190d31faac6d312589bd3011eefd2ce36d3d2ce1349d2a19f05d290528dd28c9502d25e0e47d24421bfd2422f7ad1fba9c4d1d895e8d15bca1bd123383dd0d63964d069b8bfd03fda5ccfe7f674cec98ebace88e505cdfd96b0cd537ae8ccae141fcc989b57cc5fb16fcc5a1f5acc0328d4cbf33513cbe336d4
  | 6, 20 => 0xe3bdc9cfe35187d1e3451700e33301d0e32f9e38e32e73f5e321e133e3120e08e2da49ffe28233c5e24d6482e21c3aa4e1bf96cce1933521e1091038e0e91857e0d380e5e07e4a0ce047c9dbe044ca92e03b2f70df771945df580298df5374bddf332520df0a453fde86162fde47b8f6ddfb9ed0ddb835e9ddb20669dd780f48dd5061ecdd2e1100dd0e191fdcf881addcd8bc5fdc8c2deedc0f5572dc078996dbb244cbdb9a336ddb8b834bdb70220adb6c606cdb2f4ed8dae18d5dda5e0d86da537008da499a3bd9c9a431d9b42b69d90a4097d8fdbd27d8eb2bd5d8d3c869d8bcdf9bd8af0c8ed87318dbd801cf71d7f553e4d7ecf578d7badf23d7b0afd5
  | 6, 21 => 0xf1385405f118a607f0c74a18f0c0b67ef054d6b3f0026914eff505e1efeea7d8efee5f03efd04255ef9cf205ef9b0472ef370ff6ef0e13f6ee4b6999ee086729eddcaf22edd0674eedc88810ed1ce0b4ecf0a546ecddf78fec84bbd5ec469e9cec40473ceb955f74eb82ec2beb735b7feb70c905eb6d7619eb60b92eeae56036ea5e3483ea18acbfe9f56816e9eff5dce957ad7ee8ee5800e8e2d05ee8b6f010e8b1101ce880ea3de83d2b9ce833c792e6c6a498e6bd83fde683354be641985ce5ff32e7e5b06b86e59f57d4e598f35be597b23ee55cd9d3e546899ce535fe94e50916fee507d126e4e2f30fe4d0671ae49990a6e46836a8e4162ea8e405556d
  | 6, 22 => 0xffcd5bcdff7150baff63f199ff62afe9ff628eccfed977edfebe1ccbfe46eaa6fe22bd51fe1b79eefe0fd99afe08e54afdfb2e21fd37faa6fd1cb711fcf7cf8afcd77fedfc93b9f8fc194883fbe8830efbcd3572fb2b683efad88e56fac1ce00fa81fc75fa407ab6f9ecece6f972815df8ce71c0f8c33da4f88d4e8ff865492af813c818f7f7cad5f7de6ad3f7b39e94f777e805f70d7b72f6cbef38f68d1db6f6782336f66aa5d1f6678070f636a42ff61a9dc8f58341b2f50128d5f4933023f48d1ed8f398411ff36d4a3bf3521ca4f2e9132ef296c63cf26d34e9f251f23cf219efbff1e52944f1d2a76df19d343af13b4365
  | 7, 0 => 0xec4739d0eaedc2b0e6bec110e239eb20df434990d8bff020cfc97570cb26ec30cac3f430c6db15d0c5108db0c1f0e000bbdcae60b8506bb0b1211600ab417a50a4423ee0a3766280a0eeda609559fcd092efea209252d2c090f95ba08a9cc26089f33cb0889bb03086460ee07fa652907ca88f707978f740758a4b0072cc77206fc084b06edc883068b8800065f23a30625450a05fd5b9805963a690580a2f7053de0eb05314f570521868c04d5ab2904b5c5ac04971f27048961b6041f65f1040f9ee50298d1d7027df79d025ceb71024753ff020c91750143c50101423917010f494e00fce9f100f5e29e00d2cec200bf5a2e00ab104000a9b6ee00276699
  | 7, 1 => 0x216351582151742e20cce04720c46e7420bdcc172061d50f20426ff6203d2ca4203c839220349f492012dee11fe5ed231fd30aa21face0891e3e72911e268b4a1dc4750a1d96888e1ca116c71c4d369a1babc2941b75ba961abf489a1ab8ea191a8c5d501a6b01df1a3cac251a0381c218fbccf418723762184b8856173d374316be2ba416a993be1660a9ab162b893614ba503714b33fef148099ea145da40e13d3d5aa13b45aae137a88fd13659f5c1318f67212718a341252c7fe12518a1a11f189ee11cf33d111bc967a1162bb26110e5d161109cf3b10ba07d310a735d6108d6dfb107e9cd91073d4a310645627105b00a6104edd5f0f1d4f220ee46b7e
  | 7, 2 => 0x317830773155c7bc30f9371a30cbe07c30ad9865305e65283058c065302f7f702ff722cb2f7ab1342e5ce8c32dfc90ef2dd3b0c72da2f9af2d2b4a3a2d15b2c82cec9af42c7a8afd2b60b1d12b5a38e42b3059cf2addca162ada44522ac462452aac4f872a9081922a7002102a25a11829a703d0299997342962d87d29504b02293ab39028f9ea3a28d748e828b66c2d28a752cd2844556e27f476ae27bd9fd727b687b82783a86726e9630d26d3559c26c4925a269d98d625f1c52f25d677f7253d100a2527789824fc49b024de89592484a3232458c7552452cdc42427675d241d4e53241544ca23c76841233e2fb2228477082264100421bd913e21929846
  | 7, 3 => 0x41d1bbf6416bc30e4136a7ba40cf7f42405b27603faa0f863f904bf93f594dd23f3fdaf63f1cb4233f08f0b43ef8d7bc3eb2b85e3e3740d13e325e973e275b273e1787fc3e0563833df6bcbe3dc3e2e03d96b8da3d624ab33d4cb3413d37f9163cc5ed543c87552c3c118eb43bca0a203bb48dc83b4b41b53b2f7a493b2b78583aca590b39084ce838ed93633882791f3800e7bd37f376e3378b21f73747a33c3728610b3726a6e33635668a361062af35ee7aef35a0434c35847f2a354283933499b06f340c034a33efb1fa33cfe40333c9d70033c0338b33ab47e9337bd49d335c07e333476ffd33201ef332b9f64d328c7aad3237c45431fb38f831b123d5
  | 7, 4 => 0x50ce331750c8629350b4682e507949fc506dc042505828d05040efe9500fc61b5004196a4fed32064f161cee4eedba2b4e160cb64e0075444def34be4cf333df4ce293504c94ff0a4c7f67984c6370904c2c42b44c06b8254a3abaf44a1f669f49f6935349f314bd49d7509b49aa6efd49a63be64926913c490ff18948f330194887870648509f2348476cbe47f8152347ce360e47cd49bb47b89e9c4769b0084745c130470a126f46e95f6c46e268c946aad186468a39f045ecefed45dd3277455ae2854554486c453eb0fa45315ed0452209ab44a77b0d443626984421c37643839dd5437ad2c443511705434afcaa4318d0d442d74538422a5d5742037672
  | 7, 5 => 0x613ba46160f571d2608d6d446059882c6058469f60507374603a407f6018af03600317915fd341775fa7d13f5f8f9c1d5ee98ae25ecc520e5ea5d7675e75f30c5e6e6bde5e3d3ec55e0f9ee25e099f4d5df407db5d1606c25cf912485cf762715c9d32895c64ad2c5c5f41475c5e339a5c49674a5c04c5af5bfab1675acdc93c5ac0007d5ab5643b5a9fccc95a2630c3596a63ac5965d6dd591f854a58f343c758c48c98584e7c46584c064f5800af935795b1c456e5014556b6aa0b56a42bcf566162e955e5e1475597d1b05547b9d854ebfe0954d31b0053d9c15753c9293d53a382e3530589cf529f66c25283cb5c51f3fa1b51940cc75153fc53513ad299
  | 7, 6 => 0x75a50a60758f9198753e177d751d4ba073ca491a73c9d6b47333f1ae7235adef7220167d720dae277202970771c040997189da48717442d67147ddb070caec66709395f4704d82d870300dc96fbc80dc6f5bd5f76f2c12466f1dcb1d6e67fb316e1475e36dba8b396d58b99b6d508f746d2c97716d1adc806bdd55766bd916aa6b528ff76b51130e6a7a24be6a108697698ccbd569312ed5672bcafc6710b3c06645b3a5662d86e86628f90d65fdd91265ea6b2765cf800f65b1cc9d65440bea6503916164de2bae648dba396424cfef6403955063e804d863e39d6f63ce05fd62ec02f962c48a1a62a9da606222d9da61f8bec461e3275261ae9954617cb57a
  | 7, 7 => 0x8786864c871e73af871cce6686e89b8e868fea9e8654e00085a4aeb3856bdd2585678de28533794e851cbea0850f19b084b43a9184a986b683cd53da83b40fc983af4c968285997581e036f781c9af7b81a360e5812502fb8115ff06804e352d800c08e37ed86a567ec4ae837e6f39f97e6820437e584d187d934e117d7db69f7d483bb77ce1ccf97cd795267cd087ee7c70acdb7c4e6ee57c45ad7e7c30160c7c12c6ab7bbdec157baac2f97ba446cd7b3afd9f7b301d977aee79cd7ae1cc027a3f5b7a7a3e34e079a3ccf5793b9221793b0ec87925775678ed8fab78e5caf7788a0f2b77c869c377a4d5ec7778a69a7733446677255e1c77161f9975e39846
  | 7, 8 => 0x99a208f7997ef51b997cdd4f99595eda9949cbf999330d2b98eb3ddb98c0fff4983672d697f66f0a978f8c239716e5d696f293b496d76d9f96a2744c95fd810195267c5e94f982ed94f7acee94f0857b94c9b8e994664602945f04c893dd017f93d864889387f3139306df0192f177299281748592808503926bdd139242e69f922d4f2d9224dfdb91e51726917853b2904ea41b901a8c909016d4c2900c538b8f8d1c798f4780bc8eab8a668e2d73338dc45a808d69d10f8d5e72bd8d13ca228ca504ad8c2ce74c8c2983ba8b9539878b5ee6068b5e8acf8af4ea418a778e518a3e9f4289b7e9ab899b077d898ed1d7896d46be88a54dd5887b31b5884a1a7e
  | 7, 9 => 0xab759d1daaca9169aab824efaaa2ac27aa62649ba98c50e3a9578f43a9399454a9219e7ba8f8eb29a835d4b7a7fcc245a7e72ad3a792c680a77d2f0ea727e641a6efb4ada68f712fa66b02e7a65cca5ba60b22fda5bbe715a547fd17a52eefeda4ce7f55a49b422ba4656b12a45ad57fa3c0adf6a39bc60fa34c9010a33b3f73a2c412e4a264a4c8a2421a9da228bd1ea1e0e7dda1537116a13c7f5ea0da3fd3a08bd44aa06b3019a05598a7a04e9b4ba0451f0a9fa82ea49f58456f9f47bbb29e7a808a9e0905099e0448249dcdfd5f9dc9e95c9cec116c9cd679fa9cc9eb919cb62c479c296cd39c172ec79b1a84369afd85b69ab8b7ce9a2c86ee99eeea24
  | 7, 10 => 0xc0703ce0c05c9a54c0162ac8c003e921be855e35be713df6bdc03678bdb3e450bd8d1813bd27e8bbbd1e4c92bca54e74bc5d01e8bc434c84bc2d8309bc1b571dbbe6bb7ebbe597f1bbd0007fbb8024b6bb1d02e4baf3eb10ba963ebeba26f742b9fe2550b9cdc7a0b9586fefb917a88ab8bf053ab8a9277db7f033fdb78d1571b7760c77b74b3e38b74203acb6c4d658b665dce9b630370ab6245d62b511a1d5b4b8b3c8b43a8cbdb4368c92b3df80e7b32ec8b4b1679528b151fdb6b0d55eebb025cf52b01eb719b010568ab01037e0afa94676af455a95aec04cbbae9f33ceae898d7eae7dab5fae5d2921adbee75dacfc9db3acfa5fb3abd1ce00abadfb45
  | 7, 11 => 0xd29d4c98d1fce127d1f178f1d1c02167d14559c6d0bfbff8cfcea77fcfab6502cf14380ccee2f620cec24d60ce5e7691ce1679b9cdffe65ccd974070ccae141fcc35c40ccba5222acb54035dcafd6bbdcaf3b50fcaae8294ca5cc39cca472c2aca3c7572c927175ac9202378c880bef6c86faa3fc85a12cdc8261d77c81ab465c756012ec74e1866c74069bcc730abb0c71353fdc6d6c48fc6a6a991c5dfd410c5d77093c5c1d921c5906acac5622e4dc54ce7a6c54bd80dc5475b0fc532d206c4cc410ec44b3c18c4421c25c4222444c40e18f6c3f5a761c3c4d2fec32c5e84c3210f03c2605d6dc216fef1c200fca8c18aba8dc11f18b5c0913df2c0804dac
  | 7, 12 => 0xe334c597e2da49ffe27d7739e26bf825e1933521e16a1d4de15485dbe1470e65e1077c27e08f6067df1e7feedeee27ecde5f78ecde00f521ddfaecbadde2ecacddba8595ddb835e9ddb3e078ddb3449cdd64d1eddd53a166dcfb0037dcccb1b4dcc7593ddcad4c27dcaa4c93dc743a4adc657821dc2d1153dc07c560dbacb6aadbab524fdb8b834bdb44c7a0db399693dab80af6da86b7b4da1fed82d9c9a431d9a4faf1d9a2ad71d93dbef1d8e0665fd8d24cefd8b486f5d8af0c8ed7f553e4d70322bed62ae13dd6046ff9d5ca0780d5c7ae39d5bfeeb8d541c232d5067746d4bf11f7d4a036c4d4823c91d3c8b82fd392c3c9d37a265ed36cc114d3460116
  | 7, 13 => 0xf738a0e1f6a2d07af6782336f672b767f62e76c6f529912bf50128d5f48b452bf365d986f2efe03bf2e9132ef2bffb5af2bf0bd8f2b3260af2aa8548f226975ef2184e9af1ca359af1c331a0f101ad9ef0e60ae7f0cdc61bf066946ef050fcfcf002dfd9f0026914efea776eef860791ef0e13f6ef0811efeecf8610ee4d150fee2bd2d8ee0a67aded80b709ed66da21ec8750edebfb57f7eafad8feeae4bbcbeaddbe6fea351cafea18acbfe9e711a8e909a3aee8f85e2ae8e3d4aae8b9b88ae8937318e78db220e6c6a498e64adac5e5e68811e5c8a6d5e5bf0f32e5a9966ae535fe94e4bbaa12e4716d0fe3ce87efe3b8f07de3b4f0e8e34b1fe9e3451700
  | 7, 14 => 0xffd2a1d6ffc22430ffbd0a64ff7b92f2ff63f199fdf88911fd53b015fcf7cf8afcd77fedfc3620f5fbdf5e92fbb216adfb75c936fb579f69fa9f5b04fa8d6fedfa5861d4fa42ca62fa0a7bdbfa0265aef9ce9059f9bc3353f978b0ddf91bc0fbf918b0a2f8e49492f8d00aecf7f7cad5f7d55f41f78bea83f76d0a1af74446be
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410eb025cf52b01037e0adbee75dabd1ce00aab824efa93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804e352d75e3984675a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe094745c130455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000cccccccc00000000aaaaaaaa00000000555555550000000033333333000000000f0f0f0f0000000000ff00ff000000000000ffff
  | 0, 1 => 0xffffffffff000000ff000000ff00000000ffffffff00000000ffffff0000000000fffff0f000000000ffffaaaa00000000ffff000000000000ff00ff00
  | 0, 2 => 0xf0f00000f0f00000cccc0000cccc0000aaaa0000aaaa00005555ffffffff0000555500005555000033330000333300000f0fffffffff00000f0f00000f0f
  | 0, 3 => 0xffff0f0fffff0000ffff00ffffff0000ffff0000ffff0000ffff0000ff000000ffff0000f0f00000ffff0000cccc0000ffff000000000000ff000000ff00
  | 0, 4 => 0x55555500555555005500550055005500330033333333330033003300330033000f000f000f000f0000ffffffffffff0000ffffffff00000000ffff3333ffff
  | 0, 5 => 0xff00f000ff00f000ff00aa00ff00aa00ff000000ff000000f000f000f000f000cc00cccccccccc00cc00cc00cc00cc00aaaaaa00aaaaaa00aa00aa00aa00aa
  | 0, 6 => 0xff00ff33ff33ff00ff00ff0fff0fff00ff00ff00ffffff00ff00ff00ff00ff00ff00ff00ff000000ff00ff00f000f000ff00ff00cc00cc00ff00ff00000000
  | 0, 7 => 0x505050505050505030303030303030300ffffff00ffffff00ffff0000ffff0000ff55ff00ff55ff00ff0fff00ff0fff00ff00ffffffffff00ff00ffff00ff00
  | 0, 8 => 0xf0f00000f0f00000f0a0f0a0f0a0f0a0f000f000f000f000e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a0505050555555555050505050f0f0f0f
  | 0, 9 => 0xf0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0f0f0f000f000f0f0f0f0c0c0c0c0f0f0f0f000000000f0f0f000f0f0f000f0f0a0a0f0f0a0a
  | 0, 10 => 0xf0fffff0f0fffff0f0ff0f00f0ff0f00f0f5f5f0f0f5f5f0f0f0fff0f0f0fff0f0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0f3f3f3f3f0f0f0f0f0fff0fff
  | 0, 11 => 0x1f1f1f1f1f1f1f1f1111555511115555111111115555555511111111111111110fff0fff0fff0fff0ff00ff00ff00ff00f5f5f5f0f5f5f5f0f5f0f5f0f5f0f5f
  | 0, 12 => 0x333330303333303033332222333322223333000033330000330033003300330030303030303030302222aaaa2222aaaa22222222222222221f1f5f5f1f1f5f5f
  | 0, 13 => 0x3333333333ff33ff333333333333ffff333333333333333333333333333300003333333333003300333333333030303033333333000000003333330033333300
  | 0, 14 => 0x3333ffff3333ffff3333cccc3333cccc333377773333777733333f3f33333f3f333333ff333333ff33333333ffffffff33333333cccccccc333333333f3f3f3f
  | 0, 15 => 0x50505050f0f0f0f05050505050505050505050500000000044444444444444443f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c33ff33ff33ff33ff33cc33cc33cc33cc
  | 1, 0 => 0x55555555000000005555550055555500555550505555505055550000555500005550555055505550550055005500550055000000550000005454545454545454
  | 1, 1 => 0x555555555f5f5f5f5555555555ff55ff555555555555ffff55555555555555555555555555550000555555555500550055555555505050505555555544444444
  | 1, 2 => 0x555f555f555f555f5555ffff5555ffff5555aaaa5555aaaa55555f5f55555f5f555555ff555555ff55555555ffffffff55555555aaaaaaaa5555555577777777
  | 1, 3 => 0x5f5f5f5f0f0f0f0f5f5f5f5f000000005f5f00005f5f00005a5a5a5a5a5a5a5a575757575757575755ff55ff55ff55ff55aa55aa55aa55aa5577557755775577
  | 1, 4 => 0x8888000088880000880088008800880080808080808080807777777777777777777700007777000066666666666666665f5f5f5fffffffff5f5f5f5f5f5f5f5f
  | 1, 5 => 0xa0a0a0a080808080a0a0a0a000000000a0a0a000a0a0a000a0a00000a0a00000a000a000a000a000999999999999999988888888888888888888888800000000
  | 1, 6 => 0xa0a0a0a0f0f0f0f0a0a0a0a0f0f0a0a0a0a0a0a0f0a0f0a0a0a0a0a0e0e0e0e0a0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0a0a00000a0a0a0a0a000a000
  | 1, 7 => 0xa8a8a8a800000000a8a8a0a0a8a8a0a0a8a0a8a0a8a0a8a0a5a5a5a5a5a5a5a5a2a2a2a2a2a2a2a2a0aaa0aaa0aaa0aaa0a0aaaaa0a0aaaaa0a0a0a0ffffffff
  | 1, 8 => 0xaa55aa55aa55aa55aa22aa22aa22aa22aa00aa00aa00aa00aa00aa0000000000aa000000aa000000a8a8a8a8a8a8a8a8a8a8a8a8a0a0a0a0a8a8a8a888888888
  | 1, 9 => 0xaaa8aaa8aaa8aaa8aaa0aaa0aaa0aaa0aaa0aaa0aa00aa00aaa0aaa0a0a0a0a0aaa0aaa000000000aaa0aa00aaa0aa00aaa0a0a0aaa0a0a0aa88aa88aa88aa88
  | 1, 10 => 0xaaaaa0a0aaaa0000aaaaa0a0a0a0a0a0aaaaa0a000000000aaaaa000aaaaa000aaaa8888aaaa8888aaaa5555aaaa5555aaaa0000aaaa0000aaaa000000000000
  | 1, 11 => 0xaaaaaaa0aaaaaaa0aaaaaa88aaaaaa88aaaaaa00aaaaaa00aaaaaa00aaaa0000aaaaaa00aa00aa00aaaaaa0000000000aaaaa8a8aaaaa8a8aaaaa0a0aaaaa0a0
  | 1, 12 => 0xaaaaaaaa88008800aaaaaaaa80808080aaaaaaaa55555555aaaaaaaa22222222aaaaaaaa0a0a0a0aaaaaaaaa00aa00aaaaaaaaaa0000aaaaaaaaaaaa00000000
  | 1, 13 => 0xaaaaaaaaaa00aa00aaaaaaaaaa000000aaaaaaaaa8a8a8a8aaaaaaaaa0a0a0a0aaaaaaaaa0a00000aaaaaaaaa000a000aaaaaaaa88888888aaaaaaaa88880000
  | 1, 14 => 0xaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0aaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaaaa0aaa0aaaaaaaaaa88aa88
  | 1, 15 => 0xaaaaaaaaffffffffaaaaaaaaffffaaaaaaaaaaaaffaaffaaaaaaaaaafafafafaaaaaaaaaeeeeeeeeaaaaaaaabbbbbbbbaaaaaaaaafafafafaaaaaaaaaaffaaff
  | 2, 0 => 0xaeaeaeaeaeaeaeaeababababababababaaffaaffaaffaaffaaeeaaeeaaeeaaeeaaafaaafaaafaaafaaaaffffaaaaffffaaaaafafaaaaafafaaaaaaffaaaaaaff
  | 2, 1 => 0xbbbbbbbbbbbbbbbbafafafafffffffffafafafafafafafafafafafafaaaaaaaaafafafaf0f0f0f0fafafafaf00000000afafaaaaafafaaaaafaaafaaafaaafaa
  | 2, 2 => 0xcc000000cc000000c8c8c8c8c8c8c8c8c3c3c3c3c3c3c3c3c0ccc0ccc0ccc0ccc0c0c0c0c0c0c0c0c0c0c0c000000000c0c00000c0c00000c000c000c000c000
  | 2, 3 => 0xcccc0000cc000000cccc0000c0c00000cccc000000000000ccc0ccc0ccc0ccc0cc88cc88cc88cc88cc33cc33cc33cc33cc00cc00cc00cc00cc00cc0000000000
  | 2, 4 => 0xcccc8800cccc8800cccc8080cccc8080cccc4444cccc4444cccc3333cccc3333cccc0c0ccccc0c0ccccc00cccccc00cccccc0000cccccccccccc0000cccc0000
  | 2, 5 => 0xcccccc00cc00cc00ccccc8c8ccccc8c8ccccc0c0ccccc0c0ccccc0c0cccc0000ccccc0c0c0c0c0c0ccccc000ccccc000cccc8888cccc8888cccc8888cccc0000
  | 2, 6 => 0xccccccccc000c000cccccccc88888888cccccccc33333333cccccccc00000000ccccccc0ccccccc0cccccc88cccccc88cccccc00cccccc00cccccc00cccc0000
  | 2, 7 => 0xcccccccccccc0000ccccccccccc0ccc0cccccccccc88cc88cccccccccc00cc00cccccccccc000000ccccccccc8c8c8c8ccccccccc0c0c0c0ccccccccc0c00000
  | 2, 8 => 0xccccccccffffffffcccccccccfcfcfcfccccccccccffccffccccccccccccffffcccccccccccccccccccccccccccccc00ccccccccccccc0c0cccccccccccc8888
  | 2, 9 => 0xccccffffccccffffccccffffccccccccccccffccccccffccccccfcfcccccfcfccccceeeecccceeeeccccddddccccddddcccccfcfcccccfcfccccccffccccccff
  | 2, 10 => 0xe0e0a0a0c0c00000e0a0e0a0e0a0e0a0e0a0a0a0e0a0a0a0dddddddddddddddddddd5555dddd5555cfcfcfcfcfcfcfcfcfcccfcccfcccfccccffccffccffccff
  | 2, 11 => 0xececececccccccccececa0a0ececa0a0ececa0a0cccc0000eaeaeaeaeaeaeaeaeaeaaaaaeaeaaaaae0e0e0e0e0e0e0e0e0e0e0e0c0c0c0c0e0e0a0a0e0e0a0a0
  | 2, 12 => 0xeeeeaaaa00000000eeee0000eeee0000eecceecceecceecceecceecccccccccceeaaeeaaeeaaeeaaeeaaaaaaeeaaaaaaee00ee00ee00ee00ecececececececec
  | 2, 13 => 0xeeeeeeeeeeeeeeeeeeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeee00000000eeeecccceeeecccceeeeaaaaeeeeaaaaeeeeaaaacccc0000eeeeaaaaaaaaaaaa
  | 2, 14 => 0xf0a0f000f0a0f000f0a0a0a0f0a0a0a0f0a0a0a0f0000000f030f030f030f030f00ff00ff00ff00ff000f000f000f000f000f00000000000f0000000f0000000
  | 2, 15 => 0xf0f00f0ff0f00f0ff0f00000f0f00000f0f0000000000000f0e0f0e0f0e0f0e0f0e0a0a0f0e0a0a0f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f0a0f0a0f000f000
  | 3, 0 => 0xf0f0f000f0f0f000f0f0f000f0f00000f0f0f000f000f000f0f0e0e0f0f0e0e0f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f0a0a0f0f00000f0f0a000f0f0a000
  | 3, 1 => 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c00000f0f0f0f0c000c000f0f0f0f0a0a0a0a0f0f0f0f00f0f0f0ff0f0f0f000000000f0f0f0c0f0f0f0c0f0f0f0a0f0f0f0a0
  | 3, 2 => 0xf0f0f0f0f0f0c0c0f0f0f0f0f0f0a0a0f0f0f0f0f0f00000f0f0f0f0f0c0f0c0f0f0f0f0f0a0f0a0f0f0f0f0f000f000f0f0f0f0f0000000f0f0f0f0e0e0e0e0
  | 3, 3 => 0xf0f0f5f5f0f0f5f5f0f0f0fff0f0f0fff0f0f0f0fffffffff0f0f0f0f3f3f3f3f0f0f0f0f0fff0fff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f000
  | 3, 4 => 0xf5f5f5f5f0f0f0f0f3f3f3f3f3f3f3f3f300f300f300f300f1f1f1f1f1f1f1f1f0fff0fff0fff0fff0fcf0fcf0fcf0fcf0f5f0f5f0f5f0f5f0f0fffff0f0ffff
  | 3, 5 => 0xfafaaaaafafaaaaafafa0000fafa0000faf0faf0faf0faf0faaafaaafaaafaaafaaaaaaafaaaaaaafa00fa00fa00fa00f8f8f8f8f8f8f8f8f5f5f5f5f5f5f5f5
  | 3, 6 => 0xfcccfcccfcccfcccfcccfcccccccccccfc00fc00fc00fc00fafafafafafafafafafafafaf0f0f0f0fafafafaaaaaaaaafafafafa00000000fafaf0f0fafaf0f0
  | 3, 7 => 0xfcfcfcfcf0f0f0f0fcfcfcfcccccccccfcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0fcfcccccfcfcccccfcfc0000fcfc0000fcf0fcf0fcf0fcf0
  | 3, 8 => 0xff00aa00ff00aa00ff00aa00ff000000ff00a000ff00a000ff0000ffff0000ffff000000ff000000ff00000000000000fefefefefefefefefcfcfcfcfcfcfcfc
  | 3, 9 => 0xff00ff0000000000ff00fc00ff00fc00ff00fa00ff00fa00ff00f000ff00f000ff00f000ff000000ff00f000f000f000ff00ee00ff00ee00ff00cc00ff00cc00
  | 3, 10 => 0xff00ff00f000f000ff00ff00f0000000ff00ff00ee00ee00ff00ff00cc00cc00ff00ff00cc000000ff00ff00c000c000ff00ff00aa00aa00ff00ff0000ff00ff
  | 3, 11 => 0xff00ff00ff00ffffff00ff00ff00ff00ff00ff00ff00f000ff00ff00ff00cc00ff00ff00ff00aa00ff00ff00ff000000ff00ff00fc00fc00ff00ff00fa00fa00
  | 3, 12 => 0xff0fff0fff0fff0fff0cff0cff0cff0cff00ffffff00ffffff00ff55ff00ff55ff00ff0fff00ff0fff00ff00ffffffffff00ff00ff33ff33ff00ff00ff0fff0f
  | 3, 13 => 0xffaa0000ffaa0000ffa0ffa0ffa0ffa0ffa0a0a0ffa0a0a0ff88ff88ff88ff88ff55ff55ff55ff55ff555555ff555555ff33ff33ff33ff33ff33ff3333333333
  | 3, 14 => 0xffaaffaaff00ff00ffaaffaaaaaaaaaaffaaffaa00000000ffaaff00ffaaff00ffaaaaaaffaaaaaaffaaaaaaff000000ffaaaaaaaaaaaaaaffaaaaaa00000000
  | 3, 15 => 0xffccff00ff00ff00ffccff00cccc0000ffccccccffccccccffccccccccccccccffcc0000ffcc0000ffcc0000cccc0000ffc0ffc0ffc0ffc0ffaaffaaffaaffaa
  | 4, 0 => 0xffeeaaaaffeeaaaaffeeaaaa00000000ffee0000ffee0000ffccffccffccffccffccffccff00ff00ffccffccccccccccffccffcc00000000ffccff00ffccff00
  | 4, 1 => 0xfff0fff0f0f0f0f0fff0fff000000000fff0ff00fff0ff00fff0f0f0fff0f0f0fff0f0f0f0f0f0f0fff00000fff00000ffeeffeeffeeffeeffeeffee00000000
  | 4, 2 => 0xffff00000000ffffffff000000000000fffcfffcfffcfffcfffcfffc00000000fffc0000fffc0000fffafffafffafffafff0fff0fff0fff0fff0fff0ff00ff00
  | 4, 3 => 0xffff0000f0f00000ffff0000f0000000ffff0000eeee0000ffff0000cccc0000ffff0000cc000000ffff0000c0c00000ffff0000aaaa0000ffff000055550000
  | 4, 4 => 0xffff0000ffff00ffffff0000ffff0000ffff0000fff00000ffff0000ffcc0000ffff0000ffaa0000ffff0000ff000000ffff0000fcfc0000ffff0000fafa0000
  | 4, 5 => 0xffff5555ffff5555ffff555555555555ffff3333ffff3333ffff0f0fffff0f0fffff00ffffff00ffffff0000ffffffffffff0000ffff3333ffff0000ffff0f0f
  | 4, 6 => 0xffffaaaaffff0000ffffaaaaaaaaaaaaffffaaaa00000000ffffaa00ffffaa00ffffaa0000000000ffffa0a0ffffa0a0ffffa0a000000000ffff8888ffff8888
  | 4, 7 => 0xffffeeee00000000ffffccccffffccccffffccccffff0000ffffccccccccccccffffcccc00000000ffffcc00ffffcc00ffffc0c0ffffc0c0ffffaaaaffffaaaa
  | 4, 8 => 0xfffff0f0fffff0f0fffff0f0ffff0000fffff0f0f0f0f0f0fffff0f000000000fffff000fffff000fffff000f000f000fffff00000000000ffffeeeeffffeeee
  | 4, 9 => 0xffffff00ffffff00ffffff00ffff0000ffffff00ff00ff00ffffff0000000000fffffcfcfffffcfcfffffcfc00000000fffffafafffffafafffffafa00000000
  | 4, 10 => 0xffffffff000000ffffffffff00000000fffffff0fffffff0fffffff000000000ffffffccffffffccffffffcc00000000ffffffaaffffffaaffffffaa00000000
  | 4, 11 => 0xffffffff88888888ffffffff55555555ffffffff33333333ffffffff0f0f0f0fffffffff00ff00ffffffffff0000ffffffffffff00005555ffffffff00000f0f
  | 4, 12 => 0xffffffffccccccccffffffffcccc0000ffffffffcc00cc00ffffffffc0c0c0c0ffffffffaaaaaaaaffffffffaaaa0000ffffffffaa00aa00ffffffffa0a0a0a0
  | 4, 13 => 0xffffffffff00ff00ffffffffff000000fffffffffcfcfcfcfffffffffafafafafffffffff0f0f0f0fffffffff0f00000fffffffff000f000ffffffffeeeeeeee
  | 4, 14 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffaaaaffffffffffff0000fffffffffff0fff0ffffffffffccffccffffffffffaaffaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x859de6655d4859de5d5434879cf50cb24931c35d9434859d650cb24859de55d204859de55d434
  | 5, 0, 0 => 0x24c70d9950c8c500226779584800d500256899a550cb250022673d994f0e05002166652038034500256899de57911500256899de50cbc5002447797e50cf6500216779995a54350022675d8a4e4f650022273d9950ce0500256899de50c9c500256899de579135002267419950cf6500226819de665435002447797e4b4f65
  | 5, 0, 1 => 0x2167799550cb150021f7798a3d86d5859cf70d9950ce060021674d99480f650024c70d9950cb250025670d994c4dd5001de629433d81f5002567317e4b4f650021c751994d0f650025687dde480b2500256899de4dcb2500264899de4d0b2500256899d850cb2500216769993d86d589a167f1de664e06002167599950cf65
  | 5, 0, 2 => 0x256899de664a25002167699950ce05002568997350cf6500256899de664aa5002567bd99480c5500256899c75e5435002447317e50cf650024170d9950cf650022680599464e05001de5f9433d811500256899de56120500256859de5612050021677999480e850023b77999480e050021e73d9950cf6500226778b71b40d5
  | 5, 0, 3 => 0x2567797650c1d50025682972480f65002167c9de665435002167799550cf25002568f9de56120500256899993d878500216665433d835500256899de55d43500256899de2dc6d50021f7798a50ce0500226779432d80d500216779954fcf65002447797e480f6500216779995a52050022273d9950cf65002567799950cd25
  | 5, 0, 4 => 0x24c70d9950cdd500256899d72c86d500256899de5612950023571d9950cd150025670d874c4f650025687dde4e4b25002167798650cf6500256899de50cb6500226779392c80d500216779994fcf250024c7cdc3665435002567317e480f65002568997650c3450024c70d993d86d500256899432c8365002357bdde665435
  | 5, 0, 5 => 0x226779432dc0d50021b73d9950cf650023577999480d1500256899de4e4b250021f7798a50cf6500256899de55d20500256899de4e4a050024c70d9950ce0500256899de450b2500256899c7569435002567799950c9550022273d99480f650022273d433d84e5002167699950cf650021c779994d0e95002167799150cf65
  | 5, 0, 6 => 0x256899de50cb750025687dde50cae5001da665433d8225002567119950cf6500222665433d839500216655433d834500256779993d8765002447797e50cd5500256899ed5c943500256899433d85a50021677999480925002167799938077500226751994d0e05002417797e50cf65002167798e50cf6500269899cf50cb25
  | 5, 0, 7 => 0x256899de50c595002567797f50cf650025687dd750cb250021f7798a480f6500226779993d87150024c70d9950cf65001de665433d821500256899de4e0b250022675d432c80d500235779995994350021676999480f6500216769433d84e50021f7798a50cae500256665433d83c500256879de50cb250025689a025c8b25
  | 5, 0, 8 => 0x2267518f4d0f6500256899de480b750025687d432c834500216779994a0e050021672d9950cf650021977999480e0500256869de50cb2500256899de56929595a167797e480b2600256899d750cb2589a16809de664e0600256899d750ca0500235779994a4d150024c70d8750cf65002167798e480f6500226779202dc0d5
  | 5, 0, 9 => 0x859f0779c366543600256899de55543500222809cf664f65859fb7799950ce06002167799550c8c500256899d650cb25002167799959d2050024c70d99480f650024c70d433d84e50021c805de664f65001c3665433d80f50022673d924f0f65002568995850c345002267799950c915002567795850c1d50022273d9250cf65
  | 5, 0, 10 => 0x25671d99480d1500256779584801d500256899de4acb25002167798150ce0500216769994fcf650021f7798a4e4f650021677999480e050022273d994f0f6500256881de50cb2500256899d7480b25002167799550cb250021c779994d0e0500256899de5d86d5002167699550cf650026a859de50cb25002445f9433d8345
  | 5, 0, 11 => 0x226779432e007500244779433d8575002267797650c0d500216779953d86d50025693dc35d9435001de6652038022500216779433d84f50023370d9950cf6500256899de478b25002357798250cd1500256899de555205002267794327c0d5002568995848034500256899de50c605002167699950cf250025687dde478b25
  | 5, 0, 12 => 0x226779994d4f65002447797e50c8c5002167798150cf6595a267e9de664e06002177799950cf65002317797e50cb25002167797e50cae50025689999468f6500256899de454f650021e7798a50cf650025671d9959943500216779203804e500256899de50c9f5002167f9de664f6500256899de4e4ae50021f779433d8535
  | 5, 0, 13 => 0x21677999480ae500256779392c81d500256899142c8345001cf665433d81e5002447797e50cb25002447797e50cd850025671d994a4d15002167799550ce0500256899de5d943500256899d74e4b250021f75d8a50cf6500256899de4806050025684d7250cf6500256899ca50cb2500226665433d83850021c7798f4d0f65
  | 5, 0, 14 => 0x256899c75d943500256899de3d87a500226779432d00d50025687dde2c86d50024c70d9950cda5002267799950ce550022650cb70d00d50024c70d994c4f6500256899392c83450021f629433d834500256779432c81f500256899de2c8705002167199950ce05001de50cb70740d50021a7798a50cf6500216779994fce05
  | 5, 0, 15 => 0x256899de5607750022273d9950cb2500256899de50cb450025689a04440b2500256899432dc345002167799550cf6500256899de4e8b2500235899de5e543500256899de5d920500256779432dc1d500256899d750cae500256899de5606d50025670d99480dd50022273d9950c8c500226779432d40d500256899d250cb25
  | 5, 1, 0 => 0x25677999490f65002447797e50ce050025675d432c81d50021f7798a478f650021f779432c80d5002568999950cc7595a42899de50cb2600226805de63cf65002167199950cf650022673d994f0ef500256899de5ed43500256899a52c86d500256899de50cb5500256779433d85650022273d9950cef5002447797e3d86d5
  | 5, 1, 1 => 0x25670d87480f650025687dde50cb2500226779433d8525002568999950c99500235899de5694350022273d993d86d500256899de5d54350025687dde50ca05002167699950cb250021677995480f650021f7798a50c8c5002267795850c0d50024c665433d83d5002268517250cf65001de655433d8225002167699950c8c5
  | 5, 1, 2 => 0x226751994d0e950021677999480f250021f7798a50cec50022273d9947cf65002267798b50cf6500256899de56143500256899de6655d50021f7798a50cb250021674d9950cf65002317797e50cf65
  | 6, 0, 0 => 0x95a16779995f9203d9c0095a2675d9950cf6695a267799950ce0211e5689a1677999480b2700263899de664e01b580095a04665193d81d600256899de66543335800959de6656a4801d600256899de48cf613980095a38779993446d600256899f366543315800899de665433d80a600256899d4665433d98008999950cf60d00d600256899de50cf62dd80095a267799950ceb6
  | 6, 0, 1 => 0x256899de665273d980095a267798250cf6600256899995a9200d180095a4d70d9950cf6600256899de66543339a5689a167799950cc270025a899de66543381800002447797e50cf6500256869de665433d980095a26779992486d60022a77999480f60358008d6267799950c8c600256899de75d432c980095a2677992480f660024c899de6654338180095a267799950ce86
  | 6, 0, 2 => 0x256899de66543389800959de665433d81c600226779992c86d03580095a26779b6664f6695a16779c3665433d9c00959de6652d3d81d600256899de6654e3d980095a26779434204e600256899de6654341180095a1f665433d83460026f899cf665433d980095a2677999480f2600256899de5f1433d980095a267799950d07600256899de50cf2139800959de6654f2301d6
  | 6, 0, 3 => 0x235899de665432c980095a477317e50cf6600256899de6656850d800959de665433d81d600226859de6654338180095a26809de3d84e600256899994b4f60d180095a267798f4d0f6600256911de5f9433d980095a26779995a54360025677999480e0075800959de664f61941d600256779433804e07580095a2677999498f66002567797250cb207580095a327799950cac6
  | 6, 0, 4 => 0x256899993d8650d180095a2650ce013834600256871de664f61b580093e4c70d9950cf6600256899de6648c1b580095a265c9432c834600256899c9665433d980095a2682dde50cf660025693d9950cf60f580095a267799050cf660022677999484f603580095a26779433d8556002568999950d050a180095a26779ac50cb2600256899d463d433d9800959de6d1432c81d6
  | 6, 0, 5 => 0x2568bdde6654321180095a477797e480f6600256899f07799950d80095a267799950cbb600256899b450cb20d1800959de665431f81d60026789a01779993d980095a267799956d436002568999950cf60d180095a26779a750c8c6002267e19950cc50358009ae56899de50cae60025689a115c943339a56899de665432b84e7002567799953cb207580095a2666520380346
  | 6, 0, 6 => 0x2568b1de50cf611d80095a2277999480f6600256889de50cf613980095a26779994346d6002447799950cf607580095a267d19950cc5600256899de6647718980095a267999950cf6600256899c76654334580095a2a77999480f66002568e9de665203d9800959de61d433d81d600226805de6654338180095a267599950cf6600256899de4c4f613980095a2677999514f66
  | 6, 0, 7 => 0x2568999950cf60bd80095a115c9433d81d6002568999950cba0d1a568ba267799950cf67002568998750cf60d180095a2673d9250cf6600256899de664d81b5a56899de665433d841700256899de664a01b580095a2675d433d8b2600256899da664f61b580095a2676d9950cf6600256899e8779993d980095a26665431f83460026b899de629432b980095a2678d9950cf66
  | 6, 0, 8 => 0x256899ee6654331580077999480f60740d6001de50cf61381d035800959de63d433d81d600256899de4f0f613980095a267799950cd9600260899de6654338180095a26779994c0f6600256899c7609433d98009ce167799950c8c60025e899de6654321d80000256899de56120500256899de664b21b580091226665433d834600256899de6648c1dd80095a267799950cb96
  | 6, 0, 9 => 0x2568998f50cf60d180095a267799550cb160021677999655433d980095a267159950cf660026b95a2675d432c980095a26779825bd4360025686dde665433d9800899de665433f40d60026b899de629203d9a2685a0e7799950cf6795a2673dc366543381c0095a2674d99480f6600267899de6653438180095a26779993bc6d6002267799950cff0358009aa167799950cf66
  | 6, 0, 10 => 0x273859da665433d9800959c7665433d81d600256899de665203a180095a26779993b06d600256899d7665203d980095a2675d433d84e6002267799950ce903580095a267799950caf600256899de6654340580095a2677999484f6600256899d4665203d980095a26751433d84e600226665203d83403580095a26779132c86d60026995a26779432c9800899433d84e0d00d6
  | 6, 0, 11 => 0x256899de65d433d98000022273d9950cf6500256899de5c1432c980095a26779992c8776002568ddde6654334580095a207799950cf660024c899de665433d98008e1de665433440d600256871de6654338180095a26779b050cb2600256899de611433d980095a267e19950cc5600256899dd665433d980095a267797e2c86d695a267799950cf6211c0095a267799950c886
  | 6, 0, 12 => 0x2567319950cf607580095a26779993d825600256899de665252318009be2673d99480f660026f899cf50cf6139800899de665432480d695a267794344cb21edc0095a267794341c4e6002267799950ce008980095a267799950ce6600256899de609203d98009ce167799950cb26002567799950cae07580095a2677999480ce600256899de50cce13980095a267795650cf66
  | 6, 0, 13 => 0x26b959de50cb207580095a2677999590e060024c899de61d433d980095a267699950ce0600256899de6654322580095a267799250cb0600256899de6654320d80095a26779432c8026002267799950cff01580095a267799950cf16002568999950cae0d180095a26779995a8a9600256899de6654321580095a267799950ce1695a16779c3665203d9c0095a267799950cf96
  | 6, 0, 14 => 0x256899e0665433d9800899de675433d807600256899de6553f3d980095a26779995a12060025677999480f607580089a1677999480e0600256779433d84e07580089a16779433804e695a16779b9665433d9c0095a26779c35d943600256899de6656948180095a267799943c616002567799950c8707580095a2273d9950cf6695a1f859de665433d9c0095a26779994acf66
  | 6, 0, 15 => 0x256899de689433d980095a26811de63cf660025689a105c9433d98008de167799950ce060025693dc36654323180095a266654321c3460025690dc3665433d980095a267799350cf6600256899de665433f580095a267788c1b44e60026b95a2650cb20d180095a267799950d09600256899de63d432bd8008d626779993d86d60025687dde6651e3d980095a267799950cff6
  | 6, 1, 0 => 0x2568d1de6654334580095a267859950cf66002567797950cf6075800959de664f61dc6560021c7799950cf603580095a26779993d8676002568999950cf60d5800899de665432300d6002567bdde665203d980095a267359950cf6600256899de665433a580095a267799956d20600256899cf6653c3d980095a26665203d83460025685999480f60d180095a2650cf6138346
  | 6, 1, 1 => 0x25689a046651923180095a26779993d86e600256899de66543249a5689a167f1de664f6700256899de6a9432c980095a267a5993d86460021673dc3665433d980095a267c9de66543600256899f37797650d80095a267790d1b44e600263899de6654338180095a267798550cf6600256899de655433c980095a26799433d84e6002568e1de66543345a5689a167797250cb27
  | 6, 1, 2 => 0x2267799950cd8035800859de665203d8e060026f8999950cf60e580095a327799950cd160025693dc3665432c9800899de665432800d6002267799950ce021d8009962673d9950cf66002267699950cf603580095a26778b21b44e60025687dde665432318009599950c8c0d01d6002568e1ef7799950d800899de665434340d600256899de6651e3d980095a265e5433d8346
  | 6, 1, 3 => 0x256899de6652d23180095a26779994fcf2695a1673dc3665433d9c0099e26779994d0f6600256899a350cf60b180095a26779993086d600226851de665433d9800899de665432c80d600256899f3779991b5800899de664e01b40d60022a7799950cf6025800899de665203fc0d695a26861de665433d9c00899de50cff1380d600256899de50cf616180095a268397250cf66
  | 6, 1, 4 => 0x2267794344cb203580095a267e1433144e600256899de6656f291800899de665433d80f60025689a04665192c980095a3b77999480f6695a2677999480f6211c0095a267799952cf6600235899de6654338180095a267c5de66543600256899de63d433a580095a2677999580a9695a267799950cb21a5c0095a267799950c62695a267799950cb2291c00899de665433bc0d6
  | 6, 1, 5 => 0x257899de665433d9800899de665433b00d600256871de665433d980095a267799950c8c60025687dde665432c980095a2677999534f660026c95a26779432c98009599950cb20d01d60024c899de665203d9800002167699950cf650024c899de50cf613980095a2677999230656002568f999480f60d180095a267798650cf6600256899de6656a1b580095a267e199480c56
  | 6, 1, 6 => 0x256899de664dd1b580095a26779994b4d8600250899de665433d9800899de665343d8036002568f5de665203d9800959de665203d81960025689a01665193d98008c6267799950cb2600226859de665432b98009ce16779993d86d600256899de50cb2115800859de665433d8006002267797e50cb203580095a267797950cc5695a26859de6652f3d9c00959de6654f3801d6
  | 6, 1, 7 => 0x267899de63d343d980095a267799950ca0600256899de61d4323180000256899de4e4b2500256899da665433d980095a1f7799950cec600256899de685433d980095a167699950cf6600256899f7665433118000021f7798a50cf6500256899de645433d980095a267799950d0d6002568e1c76654334580095a26779994b4b2600256899f85e54331580091a167799950cf66
  | 6, 1, 8 => 0x256899de6652c3d980095a267799950c94600256899de665203fd80095a257799950cf6600256899de50cff13980095a26779993d86a600256899de6655850d80095a26779992c865600256899de609293d980095a267799950cd8600000899de50cb7035400959de480f61381d600256899de6656a1dd800912267799950c8c600256899de6654a3d980095a2677999590f66
  | 6, 1, 9 => 0x256899d7665393d980095a26480f613834600256899de665433bd80095a267799950c9760025689a115c943231800959de6654f3d816600256899de665431f580095a268557250cf6600256899ca665433d980095a26779434244e60026b899de629393d980095a26779b350cae600256899de569432a580095a267799950cb2600256899de664e01b5a5689a167799950cae7
  | 6, 1, 10 => 0x256899de665443d980095a267794344cb2600260899de665432b98007799953cf60740d60025687dde629433d980095a268357250cf6600256889de649433d9800899de665202300d600235899f87799950d80095a1c7798f50cf6600226779432304e03580095a267798f50c8c600256899de665203a580095a26779433a44e600237859de665433d980095a267794344ca06
  | 6, 1, 11 => 0x256899de665433b180095a267798750cb2600256899de5f943361800912267799950cd8600263899de6652038180098e26779433804e600256899de664a917180095a267799950cdc600256899c36654337580095a26779432dc0d600256899de66d433d980095a3877999480d16002568e1de50cd113980095a267797e50ca0600252899de665433d9800959de665293d81d6
  | 6, 1, 12 => 0x256899de601433d980095a267799948092600256899de6654340d80095a267799938077600256899de50c9213980095a26779993d874600256899de665433c180095a2677999544f6600244779995f9433d9a56899de665432c89d700256899de5f9432c9800912267799950cb2600256859de5f9432c980095a267799f50cf6600256899de639433d980095a26779994ecf66
  | 6, 1, 13 => 0x25693dc3664f61b580095a268457250cb2600256899de6654339d800959de701133d81d600256899de50d112c980093a167799950cf6600256899de66543305800959de569433d81d600256891de665433d980095a2671d9950c8c600273859de6654338180095a26665293d834600256899de665463d9800899de50d0d1380d600256899de6493c3d980095a267797250cce6
  | 6, 1, 14 => 0x226779993d86d035800959de665393d81d60025689999450f60d180095a1d7799950cf660025693df370d9950d80098a267799950ce0600256899de691433d9800899de6656f2a40d60022677999480b203580099e26779993d872600226779432c84e03580095a267798f50cb260025677999480f604980095a26665433d832600256899de625433d9800959de655433d81d6
  | 6, 1, 15 => 0x256899994e4f60d1800959de665433d81f600256899de68d432c980095a2677943434b26002267799950cc203580095a437797e50cf6600256899de6652018980095a26655433d834600256899de664f61c1800899f37799950c0d600256899cc6654323180095a26701133d83460000095a26779432dd40095a267799950c29600267899de4d0f613980095a26569433d8346
  | 6, 2, 0 => 0x256871de665203d9800959993d86d0d01d600256899de6652023180095a1c779433d84e600256859de6652023180095a26779432304e695a267799950cdd24dc0095a26779994c8f660026f899cf649433d980095a2671d9950cb2600256899de681432c980095a26779993d875600235899de665433d980095a2677999488f6600256899d9665433d980095a2680999464f66
  | 6, 2, 1 => 0x931c3665433d940095a4f70d9950cdd6002267799950cb303580095a267797650cf6600256899de6655e50d80095a267319950cd8600256899de6ad9950d800899de664f61dc0d60025689a02751993d980095a267799950cd4600256779994fcf6075800899de6656a50c0d6002567799953cf6075800899de665432e00d695a267799950ce00fdc0095a1f779993d86d6
  | 6, 2, 2 => 0x2267799950cdd03580095a26779432c843600256899de50cf61118008ce267799950cf6600256899de5e54323180095a267795a50cc56002567799950cf606980095a266653f3d834600256899de700f61ed800959de649433d81d600256899de6652043580095a266654f3d834600256899de50d0d13980095a26811993d879600256899d2665433d980095a267319950cb26
  | 6, 2, 3 => 0x2567799950cf207580095a267799956120600256899de5c8b21b580095a26779523d843600256899de6652036180095a26779433604e6002568e1de6656650d80095a26779ad50cb2600256899de6652028180095a26779432804e60026b899de50cf614d80095a22779994f0f6600256899e4665433d980095a2676999480f66002568e1de6654325980095a26769433d84e6
  | 6, 2, 4 => 0x2567797e50cf604180095a26779b42c86d6002267799950ce001180095a26779a62c86d600256899de664f61b580095a267799950cd7600256899de6654328580095a4f70d9950ce0600256899de6656f2a580095a2677999480b2600256859de665202c980095a26779432c84e6002568999250cf60d18009be26809cf664f6600256899de3806d13980095a267799954d436
  | 6, 2, 5 => 0x256899de664e41b580095a26779994e8f6600256899de665413d980095a26665433c834600256899de6654330980095a267799959d43600256931c3665433d980095a267799950c90600256899de665203bd80095a26779433bc4e600256899f37799950d800899de665433800d600256899de69d433d980095a26779993d86b695a26665433d8c5209c0095a267b99950cab6
  | 6, 2, 6 => 0x256899de61cf61b580095a2681199464e060025689a04665103d980095a267798e480f6600266859de665433d980095a3e779994808c600256899de665203b1800899de665433f00d600256899de50cec13980095a267799450cf6600256899de5e5432c980095a267799950c8b600256809de664f607580095a267792044cb2600256899de6647e1b5a56899de66543380a47
  | 6, 2, 7 => 0x25689a02664f60d180095a26751994d0f660025687dde665433818008d62671d9950cf6600256899de50d1330980091226779993d86d600256665433803407580095a26665433d833600256899de544f613980095a26779995a943600256899de6654326d80095a267797e480b2600256899de50cf61258009be2273d9950cf6600256899de665432e180000256899d750cb25
  | 6, 2, 8 => 0x235899de6656f50d800966267799950cf6600256899de6651f3d980095a26779993186d600256779994c4f607580095a26845723d86d60025689a077799950d80095a267799950cb3600273859de665433d980095a2677920444b2600256899c35c9432c98009a6267798a50cf660026b899d7629433d980095a2683dde50cb2600256899de664f61dd80095a16779993d8776
  | 6, 2, 9 => 0x256899de6094334580095a26665313d83460024f70d9950cf603580095a475f9433d834600216779cf665203d980095a26779994b4e0600226778f61b44e035800959de665203d865600256899de63cf61b580095a267799950ccf600256899de6654337580095a26695993d86d600226859de655433d980099626779994d0f660026f899cf6653c3d980095a38779994a4d16
  | 6, 2, 10 => 0x932267799950cf6231c0095a2672d9950cf6600256899de60d432c98008d62677999480f6600256779994f0f607580095a267719950cf6600235899de50cf613980095a267799950ce0695a267e19950cc5231c00959de665433d81b600256899de50cb211d80095a22665433d834600256899de6654343180095a26779993806560025689a00665173d980095a3e77999480b26
  | 6, 2, 11 => 0x226779995a92003580095a0a77999480f660026b7798a50cf6075800959de53cf61381d600256899de665433b9800899de50cb203407600256899de61d4337580095a2671d993d86d600256899de4808c139800899de629433d802695a267799950ce0101c0095a237799950cf6695a42899de665433d9c0095a26779994a0e0600256899c361d433d980095a26779743d86d6
  | 6, 2, 12 => 0x25675d9950cf607580095a26779995792060021f7799950cf603580095a267799950cfc6002567799950cd104d800959d4665433d81d600256899de664ae1b5800665433d8340740d600256899994f0f60d1800899cf665433d801695a26859de665393d9c0095a2677999494f6600256899f371d9950d80095a2677999530f660022681199464f603580095a267795850d206
  | 6, 2, 13 => 0x256899de5a95850d80095a267799950c9e6002567799950cf6081800959de665433381d600256899de66529231800969de665433801d600256899de6654309d80095a2677999524f6600244899de6654338180095a3e779993d877689a16779bd665433d9c0095a267799957cb2600256899de61d4338180095a26731993d86d600256899de4810d1398009ae26629433d8346
  | 6, 2, 14 => 0x25693dc3665433d980095a26779a750c8760025677999538f607580095a26778f61b44e6002567799950d0205580089a167799950cf260025689a115c94338180095a267796f2a44e600256899de480b213980095a267799921c6d60026f73d9950cf607580095a26779433d846600256899de665534818009ae56899de2c86d600226779994b4f6035800959de609433d81d6
  | 6, 2, 15 => 0x256899de7011323180095a26609433d83460025c899de50cf612980095a267cdde6652060022677999480e0035800899de664f61940d600256899f37794313980095a26665433d83b600226779433804e03580095a267798f50ce0600256899de5694323180095a2666543338346002267797250cb203580095a267799958943600256899de6654323d800899de665433d8146
  | 6, 3, 0 => 0x256899de664f61a18009cdde665433d822695a26859de649433d9c00899de6d1432c80d695a267edde66543381c0095a267559950cf66002568999950d040d180095a267799550c8c600256899de581132c980095a267795c50cb26002267799950cf603580093226779994c4f6600256899de6652030980095a327797e50cb2600256899de50cc213980095a267799959d206
  | 6, 3, 1 => 0x226779433fcb703580095a26779433d84d600256899de44cf60f980095a26779432c807600256899de5e4f61b580095a26779994a4b2600256899de635433d980095a26779432c85b60025b8999950cf60c1a56899f0779c366543795a267799950cf6291c0095a26779994e48c6002568999950ce20d1800859de665433801d60024c899de66543369800899de665433f80d6
  | 6, 3, 2 => 0x256899de3d8771398009599950cf60d01d6002268599950ce00d180095a267799950d0a600256899de6f1133d980095a267799950cf8600256899c76654338180095a2681199464f660025693dc361d433d980095a26779995a920600256859de6656a48180095a267796a50c4e600256779992306d075800899de665431f80d600256899de6654322980099a1677999480f66
  | 6, 3, 3 => 0x256899de6652037580095a26779433744e600256899de6656e2a180095a26779c044cb2600231899de665433d980095a266648c1b434695a26879de665433d9c0095a267795a50cb2600000859de6652038140095a26779bd44cf6600273859de665203d98009ce16779433d84e600256899da655433d98009aa56899de50cb26002267798750cf603580095a1f7799950cf66
  | 6, 3, 4 => 0x2568c1de665203d980095a267797250ca0600256899de665431fd80095a267b97250cb2600256899de665392c980095a26779994b4f660021f77999629433d980089a115c9433d80d600256899de6f1113d9a5689a16809de664f6700256899de6653f23180095a267319950ce0600266899de6651d3d980095a267799550cb260025689a04751993d980095a267799953c8c6
  | 6, 3, 5 => 0x256899e750cf611580095a2677999480e0600256899de664f619580095a1677999480e0600256899de50ce013980095a26779b450ca0600256899de5c9432c980095a2680199464f6600256899de50d0c139800959de664b21b41d60025689a1f779432c980095a267799250c8c6002567799950cb9075800899de63d433d80d6002267799950cb7035a56899de665433d8987
  | 6, 3, 6 => 0x256899fc779993d980095a26769994fcf6600256899de6d1432c980095a47779433d857600256899de5e14338180095a26779994a0f6600256915de5f9433d980095a2677943458b2689a16779c266543381c0095a45899de50cb2600256899de699432c98007799950cff0740d60025689a1150cf616d80095a267799950cf6600256865de665203d9800959de665433d81e6
  | 6, 3, 7 => 0x226665433fc3403580095a4e70d9950cf660025689dde665433d980095a26779433fcb7600256899de6654339180095a26779994fcb2600244899de6652d3d9800899c7665433d80d600256899de6654f2c980095a287799950cf6600256899de665483d980095a26779994e4ec695a22859de665433d9c0095a267e19950c9a600256899de665433f980095a26664b21b4346
  | 6, 3, 8 => 0x25689a027799923180095a267799250cb2600256899de665432e980095a267798750cf660024c7799950cf60758008d626779994a4f66002267799950cae035800959f8665433141d60023b899de66543381a56899de665434348c700256899de5e54338180095a3e779995a92060024a899de665433d980095a267799950c7e600256899f871d9950d80095a267798150ce06
  | 6, 3, 9 => 0x24c8999950cf60d180095a267799950cca600256899de649433bd80095a267798a4e4f6600256899de6654336d80095a267799950cf36002568b5de664f619580095a267796a561206002267319950cf603580095a267519950ce9600256899da665433c9800912267799950cf6600256899ed7799950da5e89a167799950cf6795a26859de6653c3d9c0095a26779993d8736
  | 6, 3, 10 => 0x256899ef66543315800859de6297e50cf6600256899de50cf617d80095a266959950cf660025691dde5f943231800899de6654321c0d600256899ff665433d98009ae26779432c80d6002568d1c3665433d980095a267799950cc66002567799950ce107580095a26779995892060025693dc3665203d980095a268457250cf660025693dc350cf613980095a1f779433d8b26
  | 6, 3, 11 => 0x2568f9de6652038180095a267799650cf6695a167edde665433d9c0095a2677d9950cf6600256899de6654323980095a26779994c48c600256899de6654338d80095a267799950cbe600256899de6652f3d9800899de665203d80d600256899de6fd432c9800859de665203d80d600226779433d84e03580095a267798f50cf6600256899de665432dda5689a1675d9950cf67
  | 6, 3, 12 => 0x26b95a1f779432c980095a26811193d84e600256899de5a92013980095a26779434e4b2695a267797e50cb2231c0095a26809de664b2600256899de6656a29d800959de665433fc1d600256899de6654342da5689a167799950cce7002568e1de60943345a56899de665203d8a4700244899de5f9433d980095a227799950c8c600256899de664f60ad80097e267799950ce06
  | 6, 3, 13 => 0x256899ce665433d9800959de665433a41d60025687dde665203d980095a26779994dcf6600256899de561433d980095a1f779433d84e6002267797950cf603580095a2671d9950cf6600256665203d834075800959433d84e0d01d600256899de50d0a13980095a267799950c5e600267899d4665343d980099226779994d0f6600256899d8665433d980095a267797450cf66
  | 6, 3, 14 => 0x256899de50ca01f980095a267799950c8d600256899de568f61b580095a267799950cae60025691dde5f9432c980095a26779433d84f600256899de5bd5a2a580095a2680d99464f66001de665432301d03580095a26665433d837600256899de6653c23180095a477797e50cd8600256885de665433d980095a26779bb50cf6600256899cc6652d3d980095a26665433fc346
  | 6, 3, 15 => 0x256889de665432c980095a1c7519950cf6600256899d46654323180095a267319950cf6695a267797e50cb2281c008999950c8c0d00d600256899de6655f38180095a26665433a434600256899de654f61b580095a26665193d824600256899de665312c980095a26689433d834600256871de665343d980099256899de50cb26002637799950ce00758009ae267798a50c8c6
  | 6, 4, 0 => 0x256889de665433bd80095a267794344cae600256899fe779993d980098e2666543380346002568e19950cd10d180095a267ad9950c82600256899de6654321980095a2675d9950c8c60026b95a2677943281a5689a1682dde50cf67002567799950c9207580095a26779c044cc2600256899de50cb21f980095a268297250cf6600256899de4b4f613980095a26779995a9296
  | 6, 4, 1 => 0x23e77999480f603580095a26779994f8f66002267799950cff38180095a2677999480f66002568999950c920d180095a1677999480f6600256899de50cf613980095a267799950d06600256815de665433d980095a267799950c87600256899de480e013980095a26778f61944e68d6267799950cf6231c009ae56899de50cb2600256899de5c9202c980095a26779994b8f66
  | 6, 4, 2 => 0x256899de6653c3bd800969de665433d819600256899de6a5432c980095a267797850cf6600256899de5c94330980099dde665343d81d60026f899cf6654323180095a26779af50cb2600258899de665433d980095a26779b4480b26001de665432c81d03580095a267798250c8c600256899de5f9432b980095a26779994f0b26002267799950cf604580095a267798850cf66
  | 6, 4, 3 => 0x267899994d0f60d1800959de6654b3d81d600256899de605433d98009ba167799950cf6600256899d4665432c98009ce167799550cf660021677999629203d980095a26779994807e600226665432c83403580095a26779431f84e600256899de679433d980000256899de5d943500256919de5f9433d98009ae267798a50cb2600256899cc5f9433d9800912267319950cf66
  | 6, 4, 4 => 0x256899de648f61b58009122677999480f6600256899de6654333180091226779433d84e600256899de50cf6145800959de665432301d600256899de50cf6141800959de6654d3d81d600256899de61d203d980095a2683d7250cf6600256899de5e5433d980095a267a9de665436002267799950ce002580095a2675d9950cb2600256899de66529381800952267799950cf66
  | 6, 4, 5 => 0x256899ff665203d9a56899f37799950c8c7002267799950cf603180095a1c665433d834600256899de664f21b580095a26665432303460025689a115c9203d980095a26779c044ce060026f899cf665432c980095a267799950c80600256899de56943381800889de73d9950cf6600256899de609432c98009ae267798a50cec600256899de4d1132c9800899de665433ec0d6
  | 6, 4, 6 => 0x2567699950cf607580095a267794338c4e695a2f7799950cf6211c009be2673d9950cef600256899de665202f980095a26665433d82e600256899de66543301800899de480f61380d600256899de63d203d980095a2671d995bd43600256899de6654337d80095a267799950cc96002567799950d0d07580095a2675d9950cec695a16779c3665432c9c0095a267799550ce06
  | 6, 4, 7 => 0x236899de6654338180095a267795950ce0600216779995f943381800959de665432c81d6002568999950d0d0d1800959de664e01b41d6002568f9de665203d980095a267794342c4e6002568a5de665433d980089a2273d9950cf6600256899de665262c9800959de665433601d6002567799950ca0075800899e2665433d808600273859de6653f3d980095a26779994e4e06
  | 6, 4, 8 => 0x2568999950cb20d180095a265c9433d823600256899993806d0d180095a26779bb480f6600226779994a4f603580095a2677958480f6600256899d7629433d980095a2671d99480f66002568999950cd80d180095a2671d433d84e6002567799950cef07580095a26779994805e600256899cf5c9432c980095a2666543280346002567799953d203d9a56899de70d4344cb27
  | 6, 4, 9 => 0x25677999480f608980095a267199950ce0695a267799950cdd231c0095a477797e3d86d695a26859de6652b3d9c0095a26779433d854600256899de6653f38180095a267799950cea600256899de665202b9800959de50d132c81d600256899de50cae13980095a3c77999480f6600256899de6654f3818009ce167799950cf2600256899de665432b580095a267799950cf56
  | 6, 4, 10 => 0x256899de6494338180095a22779993d86d600226779c044cf603580095a26779995b8a9600256899de6655f3d980095a26665503d82a6002267795a50cf6035800959de5f9432c81d600256899cc665203d980095a26731433d84e600256899de665433ed80095a267799950cf46002567799950cec07580095a26665433d836600235899de6654334580095a26665433bc346
  | 6, 4, 11 => 0x226779994e4f603580095a267794321c4e600256779a050cf605d800899de665433d80b60024c899de6654323180095a267e9de664f660026b95a26779202c980095a267798750cad6002568999950cec0d180095a1c811de664f6600256899de6654343980095a26779ae50cb26002267799550cf603580089a167799950c9260025c95a26779432c980095a2650d132c8346
  | 6, 4, 12 => 0x2568999950cc509980095a267159950cb260026b899de628f61b580095a267796044cf66002568c9de5f9433d9a2685a017799950cf6795a26859de615433d9c00779993d86d0740d600256899de5e9432c980095a26779203d84e600256859de480f613980095a267794343442600256899de50cf61318008d6267798250cf66002568997e50cb20d180095a2677999480876
  | 6, 4, 13 => 0x95a267799950cb2211c00959de681432c81d6002267799953cf603580095a2675d993d86d600256899de661433d980099e26779994d0e9600256899de5e5203d980095a267799950ced6002357799950cf6075800002167799550cf650025689a027799938180095a267799950c9360025687dde665393d980095a26751993d86d600226664f61b43403580095a267799950cde6
  | 6, 4, 14 => 0x216779da665433d980095a26665433d83a689a16779cf66543381c0095a267799950cbd600256899de665403d9800932267799950cb2600256899a350cb20d180095a26779be44cf6600256889de6651f3d9800959de665202301d600256779432304e07580095a26779994c4dd600256899de50cb21ed800899de6653f3d80d600256899de665432c180095a26779994a4f66
  | 6, 4, 15 => 0x256899432304e0d180095a267799950cbf600256899de665143d980095a26779a850c7e60025691dde5f94338180095a26779823d86d6002267799250cf6035a56899de665433d85d700256899de6656029580095a267799950cb1600266899de665343d980095a26779993d8666002358999950cf60d180095a26779993386d60025689999488f60d180095a268317250cf66
  | 6, 5, 0 => 0x256889de6654338180095a267799950cd6600256899de655433d980095a167799550cf66002566654f3d834075800959de50d0d1381d60025689a04779132c980095a26779994c4e06002568e2267797950d80095a26779c044cf6600256871de665433a58009be2673d993d86d600256899de569433d9800959e5665433d818600256899994808c0d180095a267799950cfa6
  | 6, 5, 1 => 0x256899de66543355800959de6656f2a41d60025677999480b2075800959de50cb21381d600256899434344e0d180095a3e779203d84e600256899de50cf612180095a26779bf44cf6695a4c899de665432c9c0095a267b97250cf6600256899de665393d980089a167699950cf660026a899de629433d9a56859f3779c3665437002568e5de665203d9800899de665433c80d6
  | 6, 5, 2 => 0x256899432c84e0d180095a26779993d86c600226809de664f603580095a2677943440b26002567799950cc2075a56899de665433d8817002567cdde665430758007799950ce00740d600256899de6653c38180095a26779a63d863600256899de565433d980095a267799957cae600241899de665433d9800959de664f61b41d600226859de664e01b58009a62673d9950cf66
  | 6, 5, 3 => 0x216779c36654338180095a267519950ce0600256899de6653f3d980095a267cd9950c34600256859de6653f3d98008999950ce00d00d600267871de665343d980099e26779994d08c600256899de6654f3d980095a26779992ec6d60022687dde629433d980095a26779432c83f60026b899de6294338180095a26664f61b434600256899995bca90d180095a26665202c8346
  | 6, 5, 4 => 0x25689a045c9432c9a5689a167299950cf6700256899de6cd432c9800899de665473d806600256899de671433d98009ba2673d9950cf66002477797e50cf6035a5689a167799950cb2700256899de665233d9800959de6656a50c1d600244899de6654335580095a4f70d994c4f6600245899de629433d980095a2675d9950ce06002568999950cc20d180095a267199950cf66
  | 6, 5, 5 => 0x256899993d8770d180095a267799950cf26002567799950cdd07580095a26779995bd2960026f899cf6654338180095a26779994f4f6600256899995a9430d180095a1c7799950c8c600256899de6652a3d980095a267798250ce06002227799950cf6035a56899de665433d8a3700256899de649433d9800899de665313d80d600256779993d87707580095a2671d994a4f66
  | 6, 5, 6 => 0x256899de5dd433d980095a266654337434600256879de665433d9800899de6653c3d80d600261899de66543381a5689a167797e50cb270025689a02665723d980095a26665433d831600267899de665342c9800922267799950cf66002167799950d2038180095a267dd9950cc5600226779993fc6d0358009ce16665433d834600256899de66543421a56859de70d9950ce07
  | 6, 5, 7 => 0x2568ddde6654334180095a267e1993146d600226779433d8b703580095a477797e4b4f660024d899cf665433d980095a26809de664f6600256899de4a4f613980095a26779995507c600226865de6654338180095a26779993d86f695a267798750cf6231c0095a26779393d8b2600256899da66543231800959de665433801d600256899de50cb215d80098e267799950c926
  | 6, 5, 8 => 0x2267799950cce03580095a477797e50cf6600256899de569203d980095a2b665433d82d600256899de5c9432b98000025687dde50cb2500256899de665333d980095a2666543380346002267799950c9221d80095a26779994e0f660022675d9950cf6035800959de6654c3d81d600256871de665432c980093226779993d86d600256899de66543401800899d4665433d80d6
  | 6, 5, 9 => 0x25687dd7665433d980095a267799950cda600256899da665432c980095a26779393d84e600256889de665433d9800931de70d9950cf6600256899f87798250d8008fe267799950cf6600256899de50cf612d80095a267799a50cf660026b95a26779392c980095a26779994c4f66002267798250cf603580095a2677995480f66002388d5de665433458009ae1f7798a50cf66
  | 6, 5, 10 => 0x24c899c3665433d980095a26779874c4f66001de665433d81d03580095a26779994f0f6600247911de5f9433d9800959c3665433d80e60000095a267795850d656899c7665433d88c700256899de664ff1b5800992267798a50cf6600256899de665433dd80095a38899de56943600256778f61b44e075a5685a0a7799950cf6789a16811de66543381c0097626779993d8696
  | 6, 5, 11 => 0x95a267793f3d84e60025684dde665433d98009ae267798a50cf6600226779992306d03580095a267794f3d84e600256899de664e91b580089a087799950cf6600256899d3665433d980095a267799950ccb600256898f61b44e0d1800932267799950cdd600256899de665423d980095a26779995d9436
  | 7, 0, 0 => 0x25e95a267799950cf6700256899de66543380c470025689a16779993d86d700256899de6657e480f6700256899de5f9433d84e70000095a2675d9950cf6600256899de665433d853795a267799950cf63448c800256899de6f199480f6700256899f8779993d86d70000095a267519950cf66000008999950cf60d00d600256899de6657950cf6700256899de66534464f67002267799950d203d80d70026395a267799950c8c7
  | 7, 0, 1 => 0x9be2673d9950cf6600256899de6655450c8c70026b95a267798a50cf6795a2677999629433d84e80000095a267798250cf6600256899de665433d861700256899de665203d88c700256899de50cf62304e70000095a267799950cce600256899de66520444f6700256899c36657250cf6700256899de701993d86d700256899de665432308770025689a0f7799950cf670025691dde665433d81d7002567799950cf60740d7
  | 7, 0, 2 => 0x256899de6656d50cf6700256899de665434d08c795a26779c3665433d83d80026395a267799950cb27002568999950cf60d02870025689a1177999480f670025689a11779433d84e700256899de6656f50cb2700256899de70d9950cf6700256859de70d9950cf670025691e26665433d8347002568999950cf60d00d700256899de665433d84a700256899de665432c8ae700256899de7019950cc2700256899de73d9950c8c7
  | 7, 0, 3 => 0x256899de665203d8b2700256899de50cf62c84e7002267799950cf60340770026f95a2673d9950cf67002567799950d193d81d700256899de6d19950ce0700256899de6658350cf6700000959de665433d81d60000089a167799950ce060027389a167799950cf67002568b626779993d86d700256899de665433d84770026595a267799950cf67002568e2267799950c8c700256899de6657250ce0700256899de50d0d3d84e7
  | 7, 0, 4 => 0x256899de665433d8c27002568999950d193d83470026195a267799950cf67002568c2267799950cf6700256899f37799950cf67002267799950cf63800d7002567799950cf607416700226789de665433d80d70000095a26665433d834600256899de7219950cf6700256899de6658c50cf6700256899de66543480f6700256899de73d9950cb2700256859de66543480f670000095a26779992306d600256899de6656f3d8a97
  | 7, 0, 5 => 0x256899de6656a50cf6700256899de66543474f670026b95a26779993d86d700256899de7019950ce070025689a197799950cf67002568e2267799950cb270025693e26779993d86d700256899de50cf61384370025689a167799950ce0700256899de6656350cf6700256899de66543408f6700256899de665434d0b2700256899de665433d8ab7002568fa26779993d86d700256899f87799950ce0700256899de665433d8237
  | 7, 0, 6 => 0x256899de665433d85b700256899de6a19950cf6795a267799950cf63148c80025689999629433d834700256899de665433d8dd700226779b4665433d80d700256899de6655c50cf6700256899de7099950cf670025693dde70d9950cf6700000899de665433fc0d695a267799950cf62306d8002568ca267799950cb2700226779995c9433d80d70025677999629433d81d70000095a26779992c86d600256899de665203d84e7
  | 7, 0, 7 => 0x26a95a267799950cf670025689a0477999464f6700000932267799950cf6600256899de665433d8e070025693e267799950cdd700256899e27799950cf67002568f9de66543480f6700256899de665433d8c47002267e1de665433d80d70027395a267799950c8c70000095a267e19950cc560025693e2670d9950cf670027495a267799950cf6700256899de665433d884795a2685a047799950cf6800256899de665433d8077
  | 7, 0, 8 => 0x256899de70d99480f6700256899de70d433d84e7002567799950cf63441d700256899e57799950cf6795a2f899de665433d88c800256899de6659550cf6700256899de50cf61384a70025689a0c7799950cf6700256899f47799950cf6700226779c0665433d80d7002568fa267799950ce0700256899de7019944cf6700256899de6655a50cf67002567799950cf60d01d700226859de665433d80d700256899de665433fc0d7
  | 7, 0, 9 => 0x959de50cf61381d600256899de6e59950cf67002568999950cf634434700256899de6657250cf6700256899de50cf61384770025689a1f7799950cf6700256932267799950cf67002568999950cf60d01d70026b95a267799950ce0700256956267799950cf67002567799950cf62a41d7002388d6267799950cf670027395a267699950cf670026395a26779993d86d700256899de6656f3d86d70025693e267799950ce07
  | 7, 0, 10 => 0x256899de50d203d84e700256899de7059950cf6700256899de6656050cf6700256899de665433d8a7700256899de6d19950cf670025689a047799950c8c700256899de66543458f67002568999950cf62a434700256899e97799950cf6700256916267799950cf6700256899de6999950cf670000095a267799950cff600256899ee7799950cf670025a95a267799950cf670027395a267799950cb2700000959de665203d81d6
  | 7, 0, 11 => 0x25689a167799950cf6700256899de6659250cf670026f95a267799250cf670000098e267799950ce0600256899de665343d86d700256899de5f97250cf670000095a387799950cd1600256899de6654346cf6700256899f87799950cf6700256899de6f99950cf6700000899de665432300d695a26859de6657d50cf680000095a267799950ce9600256899de73d993d86d70000095a26665203d83460000095a2650cf6138346
  | 7, 0, 12 => 0x256899de66543344c570025689a047799950cb27002568de267799950ce0700256899de7019950cf6700256899de665432c8ac70024f899de665433d80d700256899de665434a4f6700256899e77799950cf6700256899de6656a480f6700256899de66520474f670000095a267799950c92695a26859de66543464f6800256899f97799950cf6700256899de665433d87c7002568e226779993d86d70023e899de665433d80d7
  | 7, 0, 13 => 0x256899de66543460f6700256899cf70d9950cf6700256899de7014344cf670000099e26779994d0f660025689a017799950cf670026395a267799950ce0700000899de665432c80d600256899de6656f50ce0700256899de6fd9950cf670025689a117797250cf6700256899de66543380ae700226859de6658a50cf670025691e267799950c8c70026b899de665433d80d700256899de665432300d700256899de6656150cf67
  | 7, 0, 14 => 0x95a267799950c8c60026095a267799950cf67002567799950cf61b41d70025691e267799950cd87002568999950cf60d02c700256899de665203d8e0700256899de50cf63804e795a26859de6658a50cf6800256899de5c9433d8b2700256899de665433d89a70026b95a1f7799950cf6700256899de665434e4f670027695a267799950cf67002568b6267799950cf6795a26779995f9433d88c8002567799950cf6074197
  | 7, 0, 15 => 0x2568999950cf61b4347002568fa267799950cf670026795a267519950cf670026495a267799950cf67002567799950cf63141d70026795a26779994d0f670025691dde6657e50cf6700256899de665434648c700256899de6d1433d8b270025691e267799950cb2700256899de71d9950cf6700256899de73d9950ce0700256899de665432c80d700256899de665433d85c70025d95a26779993d86d70000095a1c7799950cf66
  | 7, 1, 0 => 0x26b95a267799950cf6700256899de66572480f6700256899de5c9433d84e700226779995bd433d80d70000095a267799950ca060000095a267699950cf66002568999950cf631434700256899de7319950cf6700256899de665434fcf670025693e267799950cf67002568e2267799950ce070000095a267799950d0d600256899de6654f50cf6700256899de665433d87e70026f95a227799950cf6700256899de665434d0e07
  | 7, 1, 1 => 0x256899de66543464b2700256899de6bd9950cf6700256899de665433d830700256899de665203d8a7700256899de6d199480f6700256899de665433d822700256899de6d1433d84e70027095a267799950cf670000095a267799950cb260026f95a26779994f0f670000095a26779993806d6002568f2267799950cf670027395a26779993d86d700256899de665433d80070000095a267799950cd8600263899de665433d80d7
  | 7, 1, 2 => 0x226779cf665433d80d700256899f877999480f6700256899f8779433d84e70000095a267794344cb2600256899fd7799950cf670026d95a267799950cf6700256899de665433d8a570025693e267798750cf6700256899de665433d81570026b899de6658a50cf6700256899de6658a50c8c70000095a267799950cef60025691a267799950cf6700256899f57799950cf6700256899de6a59950cf670025689a097799950cf67
  | 7, 1, 3 => 0x26795a26665433d834700256899f67799950cf6700256899de6658250cf6700256899de665433d801700256899de70199480f6700256899de701433d84e70025689a027799950cf6795a267799950cf62304e800256899e7779433d84e7002267799950d343d80d700256899de6653444cf670000095a267797e50cb260025689a1677999480f670025689a16779433d84e70000095a267799950cec600267959de665433d81d7
  | 7, 1, 4 => 0x256899de665433448c7002568999950cf60d02d70026395a267799950cf6700256899de665432301d700256899de6656f50cf6700000899de664f61b40d600256899de665433d8ae700256899de6654323034700256899de66543380a8700256899de6658a50cb2700256899f87797950cf67002568e2267e1de665437002267799950cf6034067002568de267799950cf670025689a04779993d86d700238899de665433d80d7
  | 7, 1, 5 => 0x26f95a26665433d83470000095a26779994808c60000095a26779432304e600256899de665433d88770026b95a26779433d8b27000008d6267799950cf6600256899cf6657250cf670025693a267799950cf6700256899de66543414f6700256899de665432a48c795a26779c36654344cf680027395a267799950ce0700256899de664f61b46970026f959de665433d81d700256899de665434c4f6700256899de665433d8177
  | 7, 1, 6 => 0x256899de66543380d070025689a117799950cce795a26779c3665433d88c8002568fa2677999480f67002568fa26779433d84e700256899de665434f0f670027795a267799950cf6700256899de665432c834700256899de73d9950cf670025691e26779993d86d7002567799950d133d81d700256899de6655450cf67002568e6267799950cf6700000959de6654f3d81d600256899de664f61b40d700256899de6e19950cf67
  | 7, 1, 7 => 0x256899de6b99950cf67002568e2267799950cf67002568d6267799950cf670025c95a267799950cf67002568d2267799950cf670026795a26811de664f67002568999950d133d83470025693e2677999480f670025693e26779433d84e70000095a26779434344e600256899de665434d0f6700256899de66543344b2700256779995f9433d81d700256899de6cd9950ce0700256899de665433d82a700256899de665432c81d7
  | 7, 1, 8 => 0x95a4d89a167799950cf6800256899de664f61b46470000095a26779993d86d600256899de6657a50cf670000095a26779995bca9600256899eb7799950c8c70000095a2677999480b260000095a26779432c84e6002568ae26665433d834700256899995f9433d83470025689a047799950ce07002567799950cf62301d70026b95a2677999480f670026b95a26779433d84e700256899de665433d806700256899de665432c8a97
  | 7, 1, 9 => 0x256899a3665433d8347002567799950cf62c81d700256899de665433d87b700256779a0665433d81d70025689a11665433d834700256902267799950cf6700256899de665433d84270000095a267799950cc26002568ca267799950cf670000095a267cdde66543600000899de665433800d6002568999950cf623034700273899de665433d80d700256899de665193d86d700256845de665433d81d700256946267799950cf67
  | 7, 1, 10 => 0x226811de665433d80d700256899de6658a3d86d795a267799950cf63149a80025689a047799944cf6700256899de665432306d7002568999950cf62c8347002267799951d433d80d7000009ce167799950cf660026795a267799950ce970025691e267799950ce070000095a26779993d877600256899de665433800d70025d95a267799950cf6795a267799950d193d87980000095a26779995a943600256899de665433d8797
  | 7, 1, 11 => 0x27395a267799950cf670027395a167799950cf6700256899de6654323082795a267799950cf6230848002568e22671d9950cf67002567799950cf61381d70025689999541433d83470026395a2677999480f670026395a26779433d84e70026695a267799950cf670025b95a267799950cf6700256899de665433148c700256899de6656f480f6700256899de5bd433d84e700256899de665433d8a870000095a267799950cdd6
  | 7, 1, 12 => 0x256899de664f61b434700256899de6dd9950cf67002568be267799950c8c70026295a267799950cf6700256899de73d99480f6700256899de73d433d84e700256899de665433d83f70026895a267799950cf6700256899de665432c86d700256899de6654345cf67002568999950cf6138347002568e226779995bd43700256899de6656550cf6700256899de66543464e0700256899de66543440f670000095a267799950ce06
  | 7, 1, 13 => 0x256899de665433d81870025c95a26779433d84e700256899de664f63446d70025689a046657250cf6700256899de6cd9950cf6700256899de665433d8a6700256899de66534480f6700256899de50d343d84e700256899de665433d8d0700256899de664f61b41d79be5689a167799950cf6800247899de665433d80d700256899de665433d872700256899de665433d8c8700256899de66543314b270025689a107799950cf67
  | 7, 1, 14 => 0x95a26859de6657e50cf6800256899de6656b50cf670000095a4f70d9950cf6600256779c3665433d81d700256899de6658a50ce0795a26859de6654344cf680000095a26778f61b44e60025689a047799950cf6700256899de665433d8ac700256899de6654750cf6700256899de664f62a46d700256899de7017250cf670026795a1c7799950cf670026795a267799950c8c7002568e22677999480f67002568e226779433d84e7
  | 7, 1, 15 => 0x26795a267799950cb270025691e26779994b4f67002267799950cf603405795a26859de665433d88c800256899de665433d869700256899de665433d8a4700256899c3665433d83470022a899de665433d80d795a267e1de665433d88c80025692e267799950cf6700256899de665433d8577002267799950d193d80d7002568b2267799950cf670025689a0e7799950cf6700000899de665433d80d600256899de50cf6138427
  | 7, 2, 0 => 0x2567799950d023d81d700256899de6657150cf6700256899de665433d828700256899de665433803470025691e267799950cf6700256899de665433d839700256899de665433d80d795a2685a117799950cf680000095a1f7799950cf66000009599950cf60d01d600256899de665433d8047002567799950d203d81d70025689a007799950cf670000095a2681199464f660000095a26779995a92060026f95a267799950c8c7
  | 7, 2, 1 => 0x27395a26779433d84e700256899de6650f3d86d70000095a267797250cb260026f95a267799950cb2700256899de6657e50c8c700256899de66543380a9795a26859de665433d8b2800256899de6657d50cf670022677999629433d80d70000095a26779994b4f660026695a2677999480f6700256899de66543380d1700256899de6654344c8c7002568999950d203d83470026b95a26779994e4f6700256899de665433801d7
  | 7, 2, 2 => 0x2568aa267799950cf6700256899de665433d8f2700256899de665433d83d7002568ea267799950cf6700256899de66543464f6700256899de6652045cf670000095a26779b450cb260026f95a267799950cef700256899de665433d86470000095a267799950cf660025691e267797e50cf6700247912267799950cf670000095a2677999480e060000095a26779993d86560000095a26779433804e60027395a2677999480f67
  | 7, 2, 3 => 0x256899de7519950cf67002267799950cf60d00d700256899de6657e50cb2700256899de5bd5a50cf670025689a0d7799950cf6700256899de66543448f6795a4f899de665433d88c800267899de665434d0f6700256899de664f63146d70000095a267799950c7e600256899de665433d81670025689a117799950c8c700256899de6654344cb2700256899de665433d80570025689a157799950cf670025689a227799950cf67
  | 7, 2, 4 => 0x95a268457250cf6600256795de665433d81d7002267799950cf62a40d70025694e267799950cf67002568999950cf63803470025689a0477999480f670025689a04779433d84e700256926267799950cf6700256899de665432c88c700256899de6656e50ce07002267799950cf63440d700000912267799950cf66002267799950cf60740d700256899de75d9950cf670000095a267798750cf66002567799950cf63801d7
  | 7, 2, 5 => 0x25a959de665433d81d700256899de665433d824700256912267799950cf6700256899fb7799950cf6700256779995c9433d81d700256899de66543470f67002568b226779433d84e7002568e226779994a4f6795a267799950cf62a4a4800000899de665203d80d600000899de50cf61380d60000095a267798f50cf660025689a117799950cb270026f899de73d9950cf670025689a037799950cf6700256899de6658a50cf67
  | 7, 2, 6 => 0x256899de6297e50cf6795a26859de70d9950cf680025693e26779994c4f670000095a2671d9950cf660025689a0077999480f6700256899995c9433d834700256899de665434d8f6700256899de665432304e70026795a26779993d86d700256899de6b19950cf6700256899de6294344cf6700256779b4665433d81d700256899de665432c8a0700256899c3665433d8c570025691e267319950cf6700256899de6d59950cf67
  | 7, 2, 7 => 0x95a267319950cf6600256899de665433d813700256899de665433d81d700256859de665433d81d700256899de665434344e700256899de66543380c5700256899de6655250cf6700256899de665433d8347002567e1de665433d81d70000095a267799950cae600256899b4665433d83470025691e2677999480f670025691e26779433d84e700256899de665203d80d700256899de50cf61380d700256899de665433806d7
  | 7, 2, 8 => 0x95a2677999480f6600256899de665433d8ce70000095a1677999480f660000095a26779433d84e600256899ef7799950cf670000095a267799950c8760026f95a26779993d86d70025e95a267799950c8c7000009ae56899de50cb260025689a16665433d834700256899de665432c84e700256899de665433d8a9700256899f8665433d834700256779c0665433d81d700256899de665433d8d170025689a127799950cf67
  | 7, 2, 9 => 0x2267799950cf63140d700256899de6c19950cf6700000959de665432301d600256899de6657e3d86d795a38899de665433d88c80000095a267797950cf660026795a267799950ce07002267799950cf61b40d700256899de6658a50cae700256899de665133d86d70026995a267799950cf670026b95a2675d9950cf6700256899de70d9950c8c700256899de66520464f6700256899de50d193d84e700256899c0665433d8347
  | 7, 2, 10 => 0x27395a267799550cf6700256899de6658a480f6700256899de629433d84e700256899de6e99950cf670000095a266654323034600256899de665434808c7002568f9de665433d81d795a267799950d133d87b800256899de664f62306d700256899de6656e50cf6700256899eb7799950cf670025689a02779cf664f6700256899f87799950cc5795a26859de7099950cf6800256899de6657050cf6700226859de665433d8e07
  | 7, 2, 11 => 0x959de665432c81d600256899de665433809270026f95a267799950ce070000095a3e77999480f660026b959de665433d81d7002568fa26665433d8347002568ee267799950cf6700256899de665433d80e70025689a11779993d86d700256899de665433d802700256899de665433d8d370025693dde665433d81d700256899de70d9950cb27002567799953d433d81d700256899de665433d8c370026e95a267799950cf67
  | 7, 2, 12 => 0x256899de665433d86d70000095a26665432c834600256899de6656f50ca9700256899de66543480b2700267899de665433d80d700256899de664f61b463700256899de664f61b465700256899de664f62c86d7002567799950cf60741570026b95a26665433d8347002568f6267799950cf6700256899de665433d8197002267799950cf603408700256899de6654343cf6700256899de665433d82c70025693e26665433d8347
  | 7, 2, 13 => 0x256899de665203d81d70025f95a267799950cf6700256899de50cf61381d700256899de665433d8c5700256936267799950cf6700256899de665432c8ab795a26859de6657250cf6800256899de549433d84e700256899de665203d834700256899de50cf613834700256899de6654344ce070027395a26779994fcf67002568999950cf60d0307002267799950cff3d80d70027195a267799950cf6700256899cf66543464f67
  | 7, 2, 14 => 0x27395a267799950cf2700256899de664f61b44e700256899de665433808c7002267799950cf603409700256899f8665433d8c5700256899de665433d882700256899de665203d8a9700256899de50cf62a44e700256899de6654323084700256899de6a99950cf6700256899de7459950cf6795a4589a167799950cf6800256899de665203d8d1700256899de50cf63444e700256899de6a19950c8c700256899de6657e50ce07
  | 7, 2, 15 => 0x26395a26665433d834700256899de6c99950cf6700256899995bd433d834795a26859de7019950cf6800256899de665433d80870024f932267799950cf67002567799950cf607417700256899de6656c50cf67002568be267799950cf670025689a117799950ce0700263959de665433d81d7002568e2267799950cd1700256779995bd433d81d70026f899de665433d80d700256899de665433d87770000095a26779203d84e6
  | 7, 3, 0 => 0x256899de664f61b461700256899de665433d845700226779995f9433d80d7002568999950d053d834700256779cf665433d81d700256899de6d19950c8c700256899de665433d812700256899de665433fcf6795a26779c3665434d0f680026c95a267799950cf6700256899de66543380b270026795a267799950cf67002568e2267798250cf67002267799950d133d80d70000095a26779994a4f6600256899de6657250c8c7
  | 7, 3, 1 => 0x2568999950cf60d02a70000095a26779994e4f6600256899f3779c3665437002568e1de665433d8d1700256899de665433d809700256899f87799950c8c7002568e1de665433d81d70000095a267799550cf6600256899de70d993d86d700256899cf665433d8347002267799950cf62300d700256899de665433d82d7002567799950d343d81d700256899de665433d8e970000095a26779c044cf660000095a267795a50cf66
  | 7, 3, 2 => 0x26f95a267799950cf6700000959de664f61b41d600256899de6656f50cc5700256899f77799950ce0700256899ee7799950cb2700256899de7699950cf6700256899de665433804e700226845de665433d80d700256899de665432307c7002568999950d343d834700256899de665433d896700256899de6657250cb2700256899de665433d80370025689a1c7799950cf670025689a167799950c8c700263899de665433d8e07
  | 7, 3, 3 => 0x256899de6654344cf670000095a267799953cf6600256899de665433d83e7002267799950cf62c80d70000095a26664f61b434600256899de665203d86d700256899de50cf61b44e7002267799d665433d80d700256899de665433d82670026795a267798f50cf6700256899de6656050cb2700256899de6d19950cb2700256899de7019950c8c700256899de665433d8927002568e226665433d834700256899de6656650cf67
  | 7, 3, 4 => 0x256899de66543444f6700256899de7019950cb270000095a267799250cf6600256899de6f59950cf67002568ae267799950cf67002568da267799950cf6700256899de6657e50cf6700256859de6657e50cf670025689a167799950cb2700256899de6658750cf6700256899de6f19950cf6700256899de665203d8c5700256899de50cf63144e700256899f87799950cb279ae5689a167799950cf680000095a26779994fcf66
  | 7, 3, 5 => 0x256899de66543434f670025693e267799950c8c70025690e267799950cf6700256899de665432307e70025689a117799950cf67002568fa267799950c8c700256899de70d9950ce07002267799950cf61380d700256899de6658f50cf6700256899de665203d87770000095a267799950cf2600256899de6297250cf670025689a116657250cf6700256899de665433d88c70025689a0466543464f6700256899de6656a50d207
  | 7, 3, 6 => 0x27295a267799950cf6700256899de664f63806d70026095a267799950cb2700256899de6759950cf6700256899de6819950cf6700256899de665433d8d870026795a2677999480f670026795a26779433d84e700256899de665433d8a070000095a26809de664f660026b95a267799950c8c700256899de665434b4f6700000959de665433801d60025b95a26665433d834700273959de665433d81d700256899de68d9950cf67
  | 7, 3, 7 => 0x25693e267799950cb2700256899de6c59950cf670000095a26779994c4f66002567799950cf607418700256899de6655050cf67002568fa267799950cb270000095a477797e50cf6600256899de665433d8ef700226859de73d9950cf6700256899de665433d86370000095a266654338034600256899de66543480e0700256899de665433d865700256899de50cf61384570027395a26665433d834700256899de665433d8b27
  | 7, 3, 8 => 0x26f95a2677999480f670026f95a26779433d84e700256899de6654f3d81d70025689a0a7799950cf6700256899de5f9433d8b2700256899de665723d86d700256811de665433d81d700256899de6b59950cf670026b95a267799950cb2700226779c3665433d80d700256899de665433d8ec70000095a227799950cf6600256899de665433d84370027595a267799950cf6700256899ec7799950cf6700256899de50d133d8b27
  | 7, 3, 9 => 0x256899de6652044cf670026b95a267799950cec700256899de50d133d84e700256899de6656f50c8c7000009ae267798a50cf6600256899de665432c8a570025689a04665433d8347000007799950cf60740d60000095a26779994f0f6600256899de6d1993d86d700256899de665433d810700256899e9779993d86d700256899de699993d86d700256899f77799950cf6700256899de665433d84e795a26859de73d9950cf68
  | 8, 0, 0 => 0x95a26779995bd433d9c0095a267799950cb269ae56899de665433d9e5693e267799950cf6795a3e899de665433d9c0095a267799950c8c695a26779c0665433d9e5689a167799950cf6795a267e1de665433d9e56899de6d19950cf6795a26779995c9433d9e56899de665433d8e07002568999950cf60d1a56899de66543480f67002567799950cf6075a56899de70d9950cf67
  | 8, 0, 1 => 0x95a267799950cf6075e56899de665433d834795a2677999629433d9e56899de66543464f6700256899de665433d9a5691e267799950cf6795a267799950cf6035c00899de665433d80d695a26811de665433d9c0095a267799950ce069ce56899de665433d9c0095a26779993d86d695a38899de665433d9e56899de665434d0f6795a26779cf665433d9e6395a267799950cf67
  | 8, 0, 2 => 0x95a267799950cf6139e56899de665433d8b2795a26845de665433d9e56899de665433d88c795a26779995f9433d9e56899de6654344cf679be56899de665433d9e6795a267799950cf6795a267799950cf6315e56899de665433d86d700256899de665203d980095a26779433d84e695a267799950cf62a5e56899de665433d8d17
  | 9, 0, 0 => 0x95a267799950cf66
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
  | 0, 0 => 0x781f3c0000001e7be0000006659b4000000669920000007861040000001f830000000001fc00000000000f
  | 0, 1 => 0x3ffffffc0000fe000000000007ffffc000001fffff0000007ffffc000001ffffd0000007fffc0000001ff80f
  | 0, 2 => 0xf03e00003c0338e60000e000db700003403c923fffff00f24880000800c71800001000fc1fffffc003f0600000
  | 0, 3 => 0xffff87e0fc03fffe007ff00ffff80003c03fffe0000f00ffff80003c03fffe0000e00ffff80000003ff000000f
  | 0, 4 => 0xe3f24880064b8c002200190ff0006786107fc0018000401f00018000c003fffffffff00ffffffffc003ffffe184f
  | 0, 5 => 0xff003e001fc3fc00dc007f0ff0000001fc38000f8007c0000039879ef80000e6007b01c0db70019b47000dc00660
  | 0, 6 => 0xff003ff87fc7fc00fe1fff0ff003f801ffffc00fe007f0ff003f801fc3fc00fe007c0ff003f801ec3fc00fe00000
  | 0, 7 => 0x3024081a0407c070001800ffffff801fffffff00007fffff27f801fcbfc3ffe007f0ff003ffffffffc00ffff80f
  | 0, 8 => 0x1f000007e0c0703f041f820000fc007e000703e061f030000e018780c07036041902003024099a6480c09021f830
  | 0, 9 => 0x1f0fc187e0fc7c3f061f8301f0fc187e0c07c3f061f8001f0fc18780c07c3f06000001f0fc007e0c07c36041f830
  | 0, 10 => 0x1fffff87e0fc7fc0f81f83f1fffc987e0c87c3ffe1f8301f0fc1fffffc7c3f07e07cf1f0fc1ffe1c47c3f061fff0
  | 0, 11 => 0xff3fc19fe0c38fc92260802e3304019a64b8cc10060800ff0fff87ffc3803ff81ffc0ffffc987e6cbfc3f261f9b0
  | 0, 12 => 0xff3006786107fc0619e1841ff000078610000c701e1801e030067801047036dd8104d1c0186604107ffff267f832
  | 0, 13 => 0xff31c6787fc7fcc719e184fff31c6786107fcc719e1840ff31c6786007fcc719e0041ff31c6000003fcc701e1841
  | 0, 14 => 0xfffffff8613fff38e7e184efff3cef8610ffcff1fe1841ff31fff86107fcc719fffffff31c6079efbfcc719ff871
  | 0, 15 => 0xe0f008781f3f83c02060182e0f00800000003082206192ff3fc7ffe1c780f81ffe071ff31fff87fc400c7e7e1fb1
  | 1, 0 => 0xe3f2488000038fc90066992e3f00819a64b8c000066990e0f24819a60803c9006680200000019a00383c82266192
  | 1, 1 => 0xe3f2489fe6cb8fc92266ff2e3f24899a67f8fc92266992e3f24899a6438fc92266802e3f24898060b8fc92206192
  | 1, 2 => 0xfff24999a6cb8ffffe6699fe30db719a6778fff2666992e3f27f99a64b8fc923fffffe3f248e659b78fc923e79d3
  | 1, 3 => 0xffffc987e0c3ffff2600000ff00001fe6c3f3f624791a2fff3c899e64bffc9fe66ff21cf27719b98bffc93a669d2
  | 1, 4 => 0x618800030001800c000030001833ffcf3be79d3ff000079e740730e3b871d3ffffc9ffffffffff267f9b2
  | 1, 5 => 0x360018300000d800000000000601934000001806400000006000378cf1c478e2c000c310618b00030c400000
  | 1, 6 => 0x36781f3c0000d9e07cd00003678193c0000d9807cf0000366659b40000d98064d0000366019000000d98000d
  | 1, 7 => 0xc370000000000d99866d000c366619340c09db86e5d1c01b66059347000dd8066d000db76019340000d9fffff
  | 1, 8 => 0xe30d88e646747036199904d000d80664034003600000000000006640000030dd9866d000c376019340030dc1862c
  | 1, 9 => 0xdb76659b40036d99964d000db66640340036d98064d000db60000000036019964d0000366659340036c59962d
  | 1, 10 => 0x1c00366659807000d98064d1c00360000007000019966d1c0c316659b073c923996621c000066598070000000000
  | 1, 11 => 0x1c0db66659b47036c59966d1c0d806659b4703601996601c0d80664034703600000001c0c376659b47000d99966d
  | 1, 12 => 0x1c0db70600307036dc0060c1c0db719a6487036dd810411c0db70640807036dc006601c0db70000347036dc00000
  | 1, 13 => 0x1c0db76640347036dd990001c0db76619b47036dd8064d1c0db76019007036dd8000d1c0db70618b07036dc18620
  | 1, 14 => 0x1c0db76659bc7036dd9966d1c0db76659b47036dd9966d1c0db76659b07036dd996601c0db76659347036dd9962d
  | 1, 15 => 0x1c0db77ffffc7036ddffffd1c0db77ff9bc7036ddf97ef1c0db767dffc7036ddf9e6d1c0db767f9f47036dd997fd
  | 2, 0 => 0x1c0fb7e7d9f47c37dd99e6dff0dbfe65ff47036ff997fd1f0db7e659f473ffff9966f1c0ff7e659b47036ff9966d
  | 2, 1 => 0xff3df77e79b47c3fdffffff1f0ff7e7f9f47c3fdf9966d1f0ff787e0c07c3fde000001f0db767f9f4703fdd9fe6d
  | 2, 2 => 0x780000330e4187ae1fc1f8007e380300e6007be00c038001e380300e000000000000001e000300000000e
  | 2, 3 => 0x78000000000007800000000000000338e01e78e00ce310798bbff38181e04e00ce0007803803380000000
  | 2, 4 => 0xc00079ef00000c01e7bc00c208879ec800c7181e7b1000e01879ec00000e61e7b0000000079ef80000001e7b0
  | 2, 5 => 0xce000780380330e41e7be00c038079ef80300e01e7b000c038001e380300001e7be000c31079ef00030c41e7b0
  | 2, 6 => 0xce398000380338e61862c00ce39f861040338e60000000ce38079ef80338c41e7be00ce00079ef80338001e7b0
  | 2, 7 => 0xce39879ec00338e61e78e00ce398798b80338e61e00e00ce398780000338e6187ae00ce39801e380338e600780
  | 2, 8 => 0xce39fffffc0338e61ffbe00ce39879ff80338e61e7bf00ce39879ef80338e61e7be00ce39879ef80338e61e7bc
  | 2, 9 => 0xffff879efc03fffe1e7be00fff9879efc03f8fe1e7bf00cfbf879efc03f9e61e7be00cff9879ef80338fe1e7be
  | 2, 10 => 0x36001e000300d98064f0000366019378ff9e67efbee3f2489fbec87f3fe61ffbe00cff987fefbff38fe1e7fe
  | 2, 11 => 0xce3f879ef80000d99e7fd000036079ec07336fd997ef1c0db7665fb40300f9807cf00c03e001e380000d9807cd
  | 2, 12 => 0x1c0db70000007000019f7f000cfb9e7defc033ee61e7be1ccfb767d9bc7036dd9f66d00cf8067c03c0338ff9e7ff
  | 2, 13 => 0x1ccfbfe7dffc733efe1e7be1ccfbfe659b4733efe000001cce39e7dff87036dd9f7fd1c0db7079ec07036dd9966d
  | 2, 14 => 0xf00078193c0000d9e064d00003678000383c019e004f1ff001f800fc03c001e000f00f000000000000001e0000
  | 2, 15 => 0xe00fc1f81f03800001e07c0e0000000000003c0f9e07cf000036781f3403c0e1e078f00f03678193c03c0d9e000f
  | 3, 0 => 0xe0f000781f3f83c001e07c0e0f00078003f8300f9e07cfe0c038781f3b8000d9e07cde00036781f03800001e07cd
  | 3, 1 => 0xe0f03e001e3b83c0f800780e0f03e00003b83c0f98064de0f03e07e0c383c0f800000e0f038781f3f83c0d9e07cf
  | 3, 2 => 0xe0f03e781f3b83c0f9e07cde0f03e781f0383c0f9e078fe0f03e78193f83c0f9e000fe0f03e78000383c0f9807cf
  | 3, 3 => 0xe0f27ef81f3f83c0ffe07cfe0f03e7fffff83c0f9e1fcfe0f03e781fff83c0f9e07cfe0f03e781f3f83c0f9e07cf
  | 3, 4 => 0xe3f27ef81f3fffc7f9e1fcf00f1c078603f8fc1f9e0fcffff03ff81fff83c0ffe07ffe3f03ef81f7f83ffffe07cf
  | 3, 5 => 0xfc0db77e5fb7f00001f97e0e0fdbe7e5f3c73f6ddf966f1c0db77e59b403f601f900fe0fc3f7e1fbf8fc9fbe6fdf
  | 3, 6 => 0xfe39ff9efc03f8e61e7be00fe007f803ff3f6fdf97effcfdbf781f3ff3f6fd9966dfcfdbf000003f3c0f9f97ef
  | 3, 7 => 0xe0fe3ff81f3f83f8fe1e7bee0fe3f80000383c0f9fe7ffe0f03e781f3f8338e7fe7fee000007f9fc383f8f9fe7cf
  | 3, 8 => 0xd807fe034003601ff8000000007fe0340000ffff8000000007fe00000000000000fcffbfffdfff83f8fffe7ff
  | 3, 9 => 0xffc000000003f801ff80f00fd807fe03c03c001ff80f00f0007fe00003c001e000f00cf807fe03c033801ff80e
  | 3, 10 => 0xffc078003c03ff01e000000ffc067c03c03ff001e00e00ffc007800003ff000000e00ffc066403403ff00007f0
  | 3, 11 => 0xffc07fe03c03ff01ff80f00ffc07fe03c03ff01ff80e00ffc07fe03403ff01ff80000ffc07f803c03ff01f900f
  | 3, 12 => 0x1fffc1ffe0fc03ff07ff83f00ffffffe03c03ff23ff80f00ffc1ffe03c03ff01fffff00ffc07fe13c03ff01ff83f
  | 3, 13 => 0x1c00007ff98003ffd9ffe4f0000367ff93403ffc5ffe2fe3ffc8ffe67f8fc923ff992ffffc67fe13fffff19e1841
  | 3, 14 => 0x1cfff77fe03c73ffdd9966d1cfff700000073ff01ffe6f1c0db77ff9b47036ddff8001c0db76659b47036dc00000
  | 3, 15 => 0xffc07fe03c03ff001e7b000ce39fffef80338e61e7be0000007ffec00000001e7b000fff87ffe3c73ffddffe6f
  | 4, 0 => 0x1c0db77ffff47036dc000001c00007fffc003ffe7fffbf00fff9ffe03c03ffe61e7be00fff980000003ff01fffbf
  | 4, 1 => 0xe0fffe781f3f83fff800000e0ffc07fff3f83c0f9fffcfe0f03e781f3f800001fffc01cfffffffffc73fffe00000
  | 4, 2 => 0xff000000003ffc000000000e0ffffffffff83fffe00000e000007fffc3f3fffdfffefe0fffe7fff3f83fff9ff80f
  | 4, 3 => 0xff0000781f03fc0001e0000ff000067dfc3fc00001e7b0ff0000078003fc000000780ff0000665983fc000066990
  | 4, 4 => 0xff00007fffc3fc0001ffff0ff00007fff03fc0001fffb0ff00007ff983fc0001ff800ff00007f9fc3fc0001f97e0
  | 4, 5 => 0xfff248ffffcbffc92266992ff31c67fffc7fc3f07ffff0ff003fffffc3fc0001fffffff00007fffc7fc0001ffff0
  | 4, 6 => 0xff0db77fffc3fc36dd9966dff0db7000003fc3601ffffdff0d80000003fc00d9ffffdff0036000003fc30c5ffffc
  | 4, 7 => 0xffcfbf800003ff38e7ffffeffce39ffffc3ff38e61e7beffce39800003ff3801ffffeffc0387ffffbfc36ddffffd
  | 4, 8 => 0xfff03e7fffffffc0f9ffff0fff03e781f3fffc0f800000fff0007fffffffc001e000ffff000000003ff3efffffff
  | 4, 9 => 0xffffc07fffffffff01ffff0ffffc07fe03fffff0000000fffe3ffffffffff8fe00000fffdbf7ffffffff6fc00000
  | 4, 10 => 0xffffff800003fffffe00000fffffe7ffffffffff800000fffff9ffffffffffe600000fffff77fffffffffdc00000
  | 4, 11 => 0xffffff8618b3fffffe66992fffffff86107fffffe1f830ffffff801fc3fffffe0000fffffff80000bfffffe00000
  | 4, 12 => 0xffffff879efbfffffe1e7b0ffffff87803bfffffe0078effffffe659b7ffffff99660ffffffe64037ffffff8064d
  | 4, 13 => 0xffffffffe03fffffffff800ffffffff9ffffffffff97effffffff81f3fffffffe07c0fffffff8003fffffff9f7ff
  | 4, 14 => 0xffffffffffffffffffffffffffffffffffbffffffffffdffffffffffc3fffffffffcffffffffffeffffffffffe6f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2a8a18000000aa286000000220810000000220820000000000000000000000000000000000000000000000
  | 0, 1 => 0x2a8a18000000000000000002a8a18000000aa2860000002a8a18000000aa2860000002a8a18000000aa286
  | 0, 2 => 0x549200002401104000008005492000024000000aa286000000000000004208000010000002a8a1800000000000
  | 0, 3 => 0x549200002401524800009005492000024015248000090054920000240152480000900549200002401524800009
  | 0, 4 => 0x41000880044104002200110280004000100a00010000400500018000c0015248aa28f0054922a8a3c01524800009
  | 0, 5 => 0x6d002d8015c1b400b6005706d002d8015c1a000b000540450029aa9ed91400a6005302c54b70011a4b0009400460
  | 0, 6 => 0x6d002d8015c1b400b6005706d002d8015c1b400b6005706d002d8015c1b400b6005706d002d8015c1b400b600570
  | 0, 7 => 0x30240812040480500018006d54bf8015e5b552fe005796d002d8015c1b400b6005706d002daa9fd9b400b6aa7f6
  | 0, 8 => 0x170b418560c0582d0415820120b40056000542c0615030050a018500c05024041102003024089a2480c090204810
  | 0, 9 => 0x170b418560c05c2d0615830170b418560c05c2d0615830170b418560c05c2d0615830170b418560c05c2d0615830
  | 0, 10 => 0x175fd38560e45d7f4e15839170b418560c05c2d0615830170b41afead85c2d06bfab6170b418560c05c2d0615830
  | 0, 11 => 0x972b419560c20881004080082204018a20a088100408007f0b6d8575c1e82db015d40570b498564c15c2d2615930
  | 0, 12 => 0xba31c6506106e8c71941841ba214450610248c70941801a83086500104e15659010493811864041065cad0655830
  | 0, 13 => 0xba31c6506106e8c71941841ba31c6506106e8c71941841ba31c6506106e8c71941841ba31c6506106e8c71941841
  | 0, 14 => 0xba75d6506126e9955141848ba31c6506106e8c71941841ba31c6506106e8c719ebac7ba31c67aeb1ee8c71941841
  | 0, 15 => 0xc0a0083a8e1b02802062182c0a00810040106082226192bf3bc7d561c6b4ea1f54071ff31efd075c75cc7af41d31
  | 1, 0 => 0xc3a2489124430e892266992c3a24899a64b0e892266992c2a24819a60a0a89006688282a24019a20b06882266192
  | 1, 1 => 0xc3a24899a64b0e892266992c3a24899a64b0e892266992c3a24899a64b0e892266992c3a24899a64b0e892266992
  | 1, 2 => 0xc7a24999a6cb0fdb6a6699bc3f6da99a66f0e892266992c3a24899a64b0e8922eeb96c3a248b32c530e892266992
  | 1, 3 => 0xd7ab499564c35ead2655930d7ab499de6cb52a424731a2d3a34899e64bbe89b666df2aea26519b38bae8932669d2
  | 1, 4 => 0x408212618900130409820c004430221833eecf3b679d3fba34cd9e749e64e3b271d3d7ab49bfeedb5ead26779b2
  | 1, 5 => 0x2854b6621934a152d9004492854b6621934a000918864400549262083619b1c4d8e2c044c312618b01130c410428
  | 1, 6 => 0x2854b66a9b3ca152d9aa6cf2854b66a9b3ca152d9aa6cf2854b6621934a152d98864d2854b6621934a152d98864d
  | 1, 7 => 0x2c5cb74411a4b172dd9866d285cb6661934ad5bdb8ce5d3855b6625934b152dd8866d2854b6621934a152d9aa6cf
  | 1, 8 => 0x515d9ae64c74e176599924d105d9266483441764911009100900664810b172dd9866d2c5cb76619b4b172dd9866d
  | 1, 9 => 0x3c5db76659b4e176d99964d385db6665934e176d99964d385db6445124e176d99964d385db66659345176cd9962d
  | 1, 10 => 0x3c5db76659b4f176dd9966d3c5db74451a4f176dd9966d3c4d356659b0f02495996643c0925665990f0249511460
  | 1, 11 => 0x3c5db76659b4f176dd9966d3c5db76659b4f176dd9966d3c5db76659b4f176dd114693c5db76659b4f176dd9966d
  | 1, 12 => 0x3c5db76659b4f176dd9966d3c5db74cd3acf176dd114693c5db74451a4f176dd114693c5db74451a4f176dd11469
  | 1, 13 => 0x3c5db76659b4f176dd9966d3c5db76659b4f176dd9966d3c5db76659b4f176dd9966d3c5db76659b4f176dd9966d
  | 1, 14 => 0x3c5db76659b4f176dd9966d3c5db76659b4f176dd9966d3c5db76659b4f176dd9966d3c5db76659b4f176dd9966d
  | 1, 15 => 0x3c5db76edbbcf176ddbb6ef3c5db76edbbcf176ddbb6ef3c5db76edbbcf176dd9966d3c5db76659b4f176dd9966d
  | 2, 0 => 0x3d5fb7e759f4f977dd99e6d7d5dbfe65df5f576ff9977d3d5db7e659f4f176dd9966d3c5db76659b4f176dd9966d
  | 2, 1 => 0xbe7df77679b4fd7fdfbfeff3f5ff7e779f4fd7fdf9de7d3f5ff7c571e4fd7fdf15c793f5ff7e779f4f97fdd9de6d
  | 2, 2 => 0x8a002f8a191330e4ba7ae52c5782afe391710e6aa7be40c4382a9e390310e0005084080282a9e18031040aa28e
  | 2, 3 => 0x458a29af9ed91628a6be7b6458a298514c10338e0be78e04ce312f9ab8a33850be2ce00ce102f8a3803384014008
  | 2, 4 => 0x45ce39af9ef91738e6be7be458a29af9ed9166aaebe7b7458a29af9ed91628a6be7b6458a29af9ed91628a6be7b6
  | 2, 5 => 0x45ce39af9ef91738e6be7be45ce39af9ef91738e6be7be45ce39af9ef91738e6be7be45ce39af9ef91738e6be7be
  | 2, 6 => 0x45ce39af9ef91738e69c73c45ce398514e11738e61453845ce39af9ef91738e6be7be45ce39af9ef91738e6be7be
  | 2, 7 => 0x45ce39af9ef91738e6be7be45ce39af9ef91738e6be7be45ce39af9ef91738e6be7be45ce39af9ef91738e6be7be
  | 2, 8 => 0x45ce39af9ef91738e6be7be45ce39af9ef91738e6be7be45ce39af9ef91738e6be7be45ce39af9ef91738e6be7be
  | 2, 9 => 0x45debbaf9efd177aeebe7bf45debbaf9efd177aeebe7bf45debbaf9efd1738e6be7be45ce39af9ef91738e6be7be
  | 2, 10 => 0x68d4be6a9f3ca352d9aa6cf28d4b66a9b3f1fb9e6fefbec7aa69bfbed95f3de6bffbe57cf79affef9b738f6be7fe
  | 2, 11 => 0x6ddebfef9ffdb77affbe7ff6ddebfef9ffdf376fdbb7ef7cddbf6edfbda352f9aa7cf68d4be6a9f3da352f9aa7cf
  | 2, 12 => 0x7ddfbfc555e5f62cb7bf7f655dfbbefdefd577eefbf7bf3cdfb76fdbbcf37eddbf6ef10df926fca3db77affbe7ff
  | 2, 13 => 0x7ddfbfefdffdf77effbf7ff7ddfbfe75df5f77eff155797dcf3defdff9f77effbf7ff7ddfbfefdffdf77eff9d77d
  | 2, 14 => 0xa8f4b67a9b3ea3d2d9ea6cfa8f4b67a9b3ea3d259ea2cf85f493fa8afe03d249ea28f80f492500026028001ea286
  | 2, 15 => 0xe8a02c7a9f1ba280b1ea7c6e8a02c501503a3d2f9ea7cfe8f4be7a9f3f03d2e9ea78fa8f4b67a9b3ea3d2d9ea6cf
  | 3, 0 => 0xe8f4be7a9f3fa3d2f9ea7cfe8f4be7a9f3fa3d2f9ea7cfe8e43c7a9f3ba3d2f9ea7cfe8f4be7a9f3fa3d2f9ea7cf
  | 3, 1 => 0xe8f4be7a9f3fa3d2f9ea7cfe8f4be7a9f3fa3d2f9c874de8f4be501527a3d2f940549e8f4be7a9f3fa3d2f9ea7cf
  | 3, 2 => 0xe8f4be7a9f3fa3d2f9ea7cfe8f4be7a9f3fa3d2f9ea7cfe8f4be7a9f3fa3d2f9ea7cfe8f4be7a9f3fa3d2f9ea7cf
  | 3, 3 => 0xe8f4be7a9f3fa3d2f9ea7cfe8f4be7a9f3fa3d2f9ea7cfe8f4be7a9f3fa3d2f9ea7cfe8f4be7a9f3fa3d2f9ea7cf
  | 3, 4 => 0xebf6fefbbf7febd7f9ebfcf92f5d27aea3fabd3f9eafcfedf4bffa9fffb7d2ffea7ffe9f4befa9f7fa3d2f9ea7cf
  | 3, 5 => 0xfcfdbf7edfbff2a4b5fb7e6f8fdbe7edf3ef3f6ddfb6efbcfdb77edbbe43f649fb28fecfcbf7e9fbfafdbfbeefdf
  | 3, 6 => 0xc5febbff9eff17faeffe7bf80fe927f8a3ff3f6fdfb7effcfdbf7edfbff3f6fdd976dfcfdbf5455a7f3f6fdfb7ef
  | 3, 7 => 0xedfebfff9fffb7fafffe7ffedfebfd515e7b7fafffe7ffedfebfff9fffb7b8f7fe7feedaa2dff9fdba3faf9fe7cf
  | 3, 8 => 0x92ffd27fea3e4bff49ffa8f92ffd27fea3e4aad01ffa8692ab407fea1a4aad0155800fdffbfffdfffb7fafffe7ff
  | 3, 9 => 0x92ffd25560264bff49ffa8f92ffd27fea3e4bff49ffa8f92ffd27fea3e4bff49ffa8f92ffd27fea3e4bbd41ffa8e
  | 3, 10 => 0x92ffd27fea3e4bff49ffa8f92ffd27fea3e4bff49ffa8f92ffd27fea3e4bff49ffa8f92ffd27768364bff4955809
  | 3, 11 => 0x92ffd27fea3e4bff49ffa8f92ffd27fea3e4bff49ffa8f92ffd27fea3e4bff49ffa8f92ffd27fea3e4bff49ffa8f
  | 3, 12 => 0x97ffd3ffeafe5fff4fffabf92ffd27fea3e4bff49ffa8f92ffd27fea3e4bff49ffa8f92ffd27fea3e4bff49ffa8f
  | 3, 13 => 0xbeab657ffb9aebffd9ffecfbafff67ffb3e5bffcdffeafd3ffdaffee7f4ead23ffb96baffd67feb3eebff5955849
  | 3, 14 => 0xbefff77ffbbefbffdddde6dbefff75571a6fbffddffeefbefff77ffbbefbffddffeefbefff77779b6fbffdd55c69
  | 3, 15 => 0xd7fffbfffeff5fffeffffbfd7ef79fffefb5fbde7fffbed7ab69fffedb5eada7fffb6d2fffa7ffe3efbffddffeef
  | 4, 0 => 0xffffffffffffffffff55d79ffab6dffffdb5fffeffffbfd7fffbfffeff5fffeffffbfd7fffbd574e75fffeffffbf
  | 4, 1 => 0xfafffe7fff3febfff955d49fafffe7fff3febfff9fffcffafffe7fff3feaadb1fffc6ffffffffffffffffff55d79
  | 4, 2 => 0xffab6dd575c3feadb755d70ffffffffffffffffff55d79ffab6dffffdbfbfffdfffeffafffe7fff3febfff9fffcf
  | 4, 3 => 0xffab6dffffdbfeadb7ffff6ffab6dffffdbfeadb7ffff6ffab6dffffdbfeadb7ffff6ffab6df77dd3feadb777df2
  | 4, 4 => 0xffab6dffffdbfeadb7ffff6ffab6dffffdbfeadb7ffff6ffab6dffffdbfeadb7ffff6ffab6dffffdbfeadb7ffff6
  | 4, 5 => 0xffab6dffffdbfeadb777df2ffbbefffffdffeadb7ffff6ffab6dffffdbfeadb7ffff6ffab6dffffdbfeadb7ffff6
  | 4, 6 => 0xffffffffffffffffffddf7dffffffd575e7fffffffffffffffffd575e7fffffffffffffffffd575e7ffbdf7ffffe
  | 4, 7 => 0xffffffd575e7ffbdf7ffffeffef7dfffffbffbdf7ffffeffef7dd575e3ffbdf7ffffeffef7dfffffbfffffffffff
  | 4, 8 => 0xfffffffffffffffffffffffffffffffffffffffff55d79fffffffffffffffffffffffffffffd575e7fffffffffff
  | 4, 9 => 0xfffffffffffffffffffffffffffffffffffffffff55d79ffffffffffffffffff55d79ffffffffffffffffff55d79
  | 4, 10 => 0xffffffd575e7ffffff55d79ffffffffffffffffff55d79ffffffffffffffffff55d79ffffffffffffffffff55d79
  | 4, 11 => 0xfffffff77df7ffffff77dfbffffffd575e7ffffff55d79ffffffd575e7ffffff55d79ffffffd575e7ffffff55d79
  | 4, 12 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffff77df7ffffffddf7dfffffff77df7ffffffddf7d
  | 4, 13 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 4, 14 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 632 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_624 : ∀ i, 624 ≤ i → i < 632 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 8 624 = true)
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
private theorem wjoin_576_632 : ∀ i, 576 ≤ i → i < 632 → wireDOK i = true := range_split wjoin_576_624 wcheck_624
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_576 : ∀ i, 384 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_576
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_384_632 : ∀ i, 384 ≤ i → i < 632 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_632
private theorem wjoin_0_632 : ∀ i, 0 ≤ i → i < 632 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_632
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 632 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_632 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 632 then wireAt i else 0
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
private theorem z4_c0 : span (Z 4) 7 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok z4_c0
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := z4_b0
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
private theorem z5_c9 : span (Z 5) 10 288 = true := by decide +kernel
private theorem z5_b9 : ∀ i, 288 ≤ i → i < 298 → Z 5 i = true := span_ok z5_c9
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 5 i = true := range_split z5_b4 z5_b5
private theorem z5_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 5 i = true := range_split z5_b6 z5_b7
private theorem z5_m0_4 : ∀ i, 256 ≤ i → i < 298 → Z 5 i = true := range_split z5_b8 z5_b9
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 5 i = true := range_split z5_m0_2 z5_m0_3
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5_m3_0 : ∀ i, 0 ≤ i → i < 298 → Z 5 i = true := range_split z5_m2_0 z5_m0_4
private theorem z5 : ∀ i, 0 ≤ i → i < 298 → Z 5 i = true := z5_m3_0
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
private theorem z6_c45 : span (Z 6) 29 1440 = true := by decide +kernel
private theorem z6_b45 : ∀ i, 1440 ≤ i → i < 1469 → Z 6 i = true := span_ok z6_c45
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
private theorem z6_m0_22 : ∀ i, 1408 ≤ i → i < 1469 → Z 6 i = true := range_split z6_b44 z6_b45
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
private theorem z6_m2_5 : ∀ i, 1280 ≤ i → i < 1469 → Z 6 i = true := range_split z6_m1_10 z6_m0_22
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m3_2 : ∀ i, 1024 ≤ i → i < 1469 → Z 6 i = true := range_split z6_m2_4 z6_m2_5
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 1469 → Z 6 i = true := range_split z6_m4_0 z6_m3_2
private theorem z6 : ∀ i, 0 ≤ i → i < 1469 → Z 6 i = true := z6_m5_0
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
private theorem z7_m2_3 : ∀ i, 768 ≤ i → i < 928 → Z 7 i = true := range_split z7_m1_6 z7_b28
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 928 → Z 7 i = true := range_split z7_m2_2 z7_m2_3
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 928 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7 : ∀ i, 0 ≤ i → i < 928 → Z 7 i = true := z7_m4_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18441290499257008128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441290499257008128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18441290499257008128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [0, 10]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [1, 12]⟩, ⟨.and, [4, 13]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [9, 15]⟩, ⟨.and, [6, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340181766228725473063770082260547534848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340181766228725473063770082260547534848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340181766228725473063770082260547534848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340181766228725473063770082260547534848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_112415__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340181766228725473063770082260547534848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (30 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y true) ≠ renamed (Fin.snoc y' true) :=
    ⟨fun i => (30 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_112415__k11.GateElim.gate_elim 6 renamed true u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18441290499257008128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18441290499257008128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_112415__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_112415__k11

theorem PEqualNP.Outside.V_meta_112415__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340181766228725473063770082260547534848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340181766228725473063770082260547534848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_112415__k11.Seven.upper, PEqualNP.Outside.V_meta_112415__k11.Seven.lower⟩
