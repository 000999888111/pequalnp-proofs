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

namespace PEqualNP.Outside.V_meta_112637__k11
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
def goal_63 : Nat := 0xffffeac0fe000000ffffeac0fe000000ffffeac0fe000000ffffeac0fe000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(6, 38), (7, 39), (9, 25), (9, 41), (10, 26), (11, 27), (11, 43), (12, 28), (13, 29), (13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (16, 48), (17, 25), (17, 49), (18, 26), (18, 50), (19, 27), (19, 51), (20, 28), (20, 52), (21, 29), (21, 53), (22, 30), (22, 54), (23, 31), (23, 55), (24, 25), (24, 26), (24, 28), (24, 56), (32, 48), (33, 41), (33, 49), (34, 38), (34, 50), (35, 39), (35, 43), (35, 51), (36, 38), (36, 52), (37, 39), (37, 45), (37, 53), (40, 41), (40, 56), (42, 43), (42, 46), (42, 58), (44, 45), (44, 46), (44, 60)]
def r1sG : List Nat := [6, 7, 9, 9, 10, 11, 11, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 24, 24, 32, 33, 33, 34, 34, 35, 35, 35, 36, 36, 37, 37, 37, 40, 40, 42, 42, 42, 44, 44, 44]
def r2sG : List Nat := [38, 39, 25, 41, 26, 27, 43, 28, 29, 45, 30, 46, 31, 47, 48, 25, 49, 26, 50, 27, 51, 28, 52, 29, 53, 30, 54, 31, 55, 25, 26, 28, 56, 48, 41, 49, 38, 50, 39, 43, 51, 38, 52, 39, 45, 53, 41, 56, 43, 46, 58, 45, 46, 60]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [40780968827952, 40832658447398, 16596461431065, 25469746424090, 48443340501030, 38547719071273, 26577964773404, 25469561871398, 16596494331930, 16682058783017, 25353815404570, 26487653017884, 16592049023260, 26453326178585, 40746742263849, 26453293472281, 46360616906778, 26539344274970, 26568922044720, 16596494522905, 26453443618330, 26453444472857, 25478369456156]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 4
  | 5 => 100
  | 6 => 954
  | 7 => 785
  | 8 => 44
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb0ceb8e752dc43902412116f158e78d7
  | 5, 0 => 0xa3183af1a15a59d593af989c9378c50b8d278fcb8a88da658a3b13ba8718922786ec014f83ac1cfc832aa86e7ee8beab7bcffc4d79feac8077bd8484775df2ee77499f227659f05b7647eb0b7477ff1070af504c6b805169683d523e66ff00a564be07b66383ac8662531cc85fd9e9c25eb419c95e56b7345d6a306757bccbeb576800d3516313c5515079bc5040f24c4f29cdb14ea0337a48ea7d824892a4424031ed883e400e993c8e9dcf3b5238703a844fc1389efe503836241428cb0d6427d74021210111c11fcacef91f44884e1f139f5216809ef1147be7a512b6d5f20ee17f680524cb04049bcbb8041e0d0f031831af030086590208b0e300430dd7
  | 5, 1 => 0xfcbe428afb096a52f38473a0f2f2f485f2f2dc26ef542109e81386ebe727e803e32e9745e2f4638be163166ce1528627def5f2b5dea89b25dd32b55cda0f83d0d858e7b2d769ce4bd4b01c2ecfe4af2bca2d18c8c50eb80fc3d292cec3158424c2b41934c265901db9194e11b57a3a60b0b68054af500badab732be0aab4a7e2a905a175a8e7fe4ca84ab352a4fa0404
  | 6, 0 => 0x10130d2d0f8149560f6adb3d0f4cb4460f3e842d0f1d4f220ec97f570eb3078d0eabf9e60e62efad0e38b01a0dff27980dd920b80d8980780d6c005c0ce0e7820cb26ec30c9536490c4cfba40bed97cd0b38ebe60ad0faae0aa8196609dde17509db0d92098ce866094735c208d010fd08cea77508896db0087e210f0871fc6c085a476c0808e292076544d3073d06f2073a1e580705ff0506fc084b06b19df906a0f18c05d132ca05c3a142058270f10578b830053de0eb04a2b7d3049ea066046db57b03bc4e1f03542181032c26c102fc949b0276de4e025e508401d1a7a201cfc98501b0da2c015e878b012a192c00d2cec2009a58ef0083fc0b007ce06b
  | 6, 1 => 0x21c625b8215bed4a2114f33020f75b5a20ee334f209e212c20428baf20232cb22012dee11ffca32d1fcdac661faaa9621f87832b1f87460b1f1d5d6b1f01a0ae1eac8e6b1d5b138f1cc21ae81c72435c1c4fd5821b2e92191ab036231a7543dd19c2bfe61995accb19801457195fc4ba18f7901a18e71bb018a57000180f632b17a4fc3a179426ee174baffd16f4bd9116e7c4d316c82cb9169a44a515c7d8c515ad4233154334ae15231f5a1513497c14fa456f14b67c2e14800fa2147ca21714390a6913c5cf1a13bf9aa5130cc59b128c7367127fcc1a1257206612529928116d304411647fb01162bd6b10b445041094c6c3108d6dfb10583fa810306e62
  | 6, 2 => 0x34477e94343d7f8c337d025e3334e2be332e5508331d4d4f3246196d321213ce31f968553174cb8a315a4b0830cf848730cbe07c30acd89e305a5ddd3058c0653020e8262fbb95322f24acca2e6976b92e672da42e63948d2e5ce8c32e30d4252d1d0b902d15b2c82cd4fb9f2c6fcbe02bdc6d1a2ba593ef2b9218bf2b2d316e2b0586a02ae931522a5e4fbe29e98c4a2986c81e29427218293ab390291e187f291d7b1628787444287524372860e3f227b7198727a490b42799e10d278c8ba327858d412761067a274262f9270e321a2686b2d4264d853d262f3b9c262c23dc2583c122254d64432392f85423844d1822aa2c5a227d76022251588f224712a0
  | 6, 3 => 0x45aa01d445846c29455665ca44d3bb3144a77b0d449202454471ded443f18ef843c88dbf432d97ad432ceb2741d0b38c411f39114114ea4140e4399240af25044095061240174a3b3f72ef1b3f6dc2573f4d2ac13eeb2bb73ecf576d3e5889e93e2197f13e1787fc3e13f52c3dc1e23a3d0964093ce31c9c3c9b23ae3c998df33c55f1333b97efe33b1789a53ae911df3ae7d0a73ae393553a3ec4f939f7657e39efcfc439d715a539d5d0ac398166223958205138fbb4fd38e43aef38d81a4f3882791f383c03dd381b167137866f1137856c1e3758db6637548046372947ae3725ce8536fb740936b3d5e136a75b3735c9ccf035bd6091353ea5f834ecdbd4
  | 6, 4 => 0x55b487765545d1d3550abdec54da633554d31b00546fa0ed5448f6175415a57f53d9e84553bc11e75346aa8052f41fe152e5fe1d52d83cd95290449e5257248351d9883e51c3ae41519647f4518c985251430c2951042cd050ec5f44501631724fbb12c84f9097724f6cd6a04f17c0474ea54b154ea3d3374e24dc4f4dddbd3a4ddd40bb4d54c2514d5425494d4ed8184d4e38404d3606c54d0522bd4ce105324cc978274c90df3d4c0777b84b86fea84b367c5a4b3556a24aef72714ae52d904abd6c394ab798c449aa6efd4979c31949363034490a157348e048ae48dc2ce348cbcb90481a67fe4771761f476695b34700bd5b46e501f346c276fb466e751a
  | 6, 5 => 0x66c6b028668018586659dae16632b3ca65acf1296581a1616564cbee65382343652973c364f4f3c264cf1649648dba396403955063cc1f8063a95cdc6370b3346354f8426343286f62d7517862c92c5362ac4624629186a06269df11624a9f34624a6bf4621e531d6176eefd615ffae8614757af61466fcf61313ef8612fbfda61104d2d605f4d41604a91e86023d3335ff46bb55ff120485fce5da45fc9a70c5fb4ab965f23304a5ea06e705dc0b3195d9d2f0e5d06d9565d017bdb5c6f92b05c22b63d5b4ba1255b419de15abdb0d15a9fccc95a82c9205a3ab9d05951222e5948ee2a592bda1e591c32c0591381dd5770157456cf1f1956b8adc2565d0121
  | 6, 6 => 0x78eaae9c788e6d4977c9e2ae77c33c6177b4fdfc7785fd28776291817730f7cf76e3448f760d33a87601fb9d75f1962675ea0aa77546442574fd45bd749da2637362fa857237ac4e722597be7206a3bd71e56b91715b5fcd71571922713f41d670e8ab1970caec667094df4c707dbe0470778bd6704b95256fde726c6fc9baf06fbd6a8e6fbb97076f8e87076f8047b06f6bc4636eeef0fd6e75901b6e67fb316e3f9ba66e11995d6d7a72e66cfd091c6cbc1b146c6352d66c0cf96f6c08eb346bdd55766b6be00d6afd88186ae811116a937e0a6a7784b66a5b304c6a5b179069cf5e96695fe4d2692d3cc668d60ea468c940dd6814ae6b679aee0e671e27a7
  | 6, 7 => 0x89e2b31789b7e9ab899ab1318950959a8921a23c88a54dd588659a438847cad2882bd408878245b787613c02875f26c0875c9fc48759805b87409c618718922786ee53f2864adbad86193d1785d58be585bfb1f985a6dfa2859f625c8587a68e85266f5f8513690484bd147584a4658f846abfbb8459391a842b52f383cd53da833ea177833ccb0882e5648582b2b9ec82435bd381f8d22381ebdfc581e036f781831c858115ff0681029ce380bfad44808bda1d802683fb7f9264fd7f8d50a47f8ce1837ee97d907e685c9b7dc90b447dc42c327d36d36a7d08a3037c696c817c27ba5f7ae098ff7abb30ec7a3223ef7a2ddffc79fd4a7279dcfad579baccb2
  | 6, 8 => 0x970ee74596ef79b796a22b22969b27b3969ade5895a1d794957a51329569885d949861fc94649efa945f04c8945ed843944c28d993fa3879938889679387f31393733b599356fb8993245ae9930eec589306338592f45d1992e3794a92d7056692c0287b923b4d4391d02bb991a67efe915fe6f3915639819144d80e913376dd90e8430a9067e28e9061013a90583bbe901f3941900200c78fc3eaba8f867e048f7401858f48c3a58f4780bc8ebfe1518ead54228e2e2dd98e24c11f8e03bf888dd4abe98db6df418db529bc8d827fa68d5331338d3597ea8c6bdf208c66b7398c22ca0a8bcca44d8bb440378af03ffe8ae92c2b8a90f3578a27aab28a271f01
  | 6, 9 => 0xa9b615bea93f0c6fa8b72938a7af5e17a791a954a7876473a76714d6a7402b2ea6d91a4fa65cca5ba6402e78a60e9a5ba52d92a2a413ad02a37fa95fa34e9104a343322fa28d7855a2875fbea26fb27aa25d8f3aa258083ca252df2ba210f606a1550e8fa137312ea109bfc6a0c89a53a05598a79fc5028c9fbca0009f90bdbe9f900f289f5d440c9f4c8d889edc08d19ed1fe9e9ebdaad29eb7a3689eb5cfe19e7a808a9e687bc49e2917319d717e7a9d6fc8f59d07c8ca9ce920829cd3274e9c79a0d59c64f7779c3e1d799b718e509b3834b99a2a9fda99e249eb996f2f4d9955506a9941429c993d5a9198f8281698594b849838bfd69758a7fa972b49bc
  | 6, 10 => 0xba3f65f1b9f80dc2b99766f6b9829e9cb8d98466b8391510b7fb9545b7ed4b8fb7d870d8b7cc6bbeb74203acb72f1013b709cdf7b5dd9537b5a724e5b587f407b5058be7b4de47eeb4a9ac4fb459fb2eb41ceda0b4124c57b3487eb5b33e9bdfb2f9fbd7b2e55436b2cad819b2b2d4fab298777bb22aedb1b20295ffb1acf4cfb1a676a3b18b9d34b184f7d2b10c37ddb1072594b0c28d96b07efbf6b04949e8b043c4f8b01037e0afa13e39ae8c9dd7ae761a3eae2ec3cbae1a46bfade3b66aadd15b64ad5e3b4dacf202e9acb904a5acab29c2ac371333ac0ec2d1abcfc589ab6263abab455871ab0ef50faacf6b57aabbbd70aa8ddf53a9f65c2ca9f38682
  | 6, 11 => 0xcc5fb16fcc5a1f5acb6d6a53ca6bfb37ca4b97b1ca30b0e2ca0f04f8c9dcccb0c9c0b707c8fd91fbc8fc2275c8f46d55c8ce6585c861adecc7f3b449c7af3e81c7a76919c71c2625c6afe9e5c65e3ff9c606effbc5ebaa19c5938cacc56ca22bc53a2607c50fd29fc4f8b4ddc4bce472c4573584c444b9b7c42541b4c2e50f28c2d4eaadc26d7433c184527ac183ea12c16115dcc14a5b8ec094a830c07d2ccfc003e921bf17dff2be4b7f02be251f1ebe1ba272be1a6529bde87088bdd1f6bdbd8bd2cabd50df20bd1e8435bd0ea93fbcdfff23bcbad3a3bca2df68bc51f8d3bc44e4cdbbca9038bb1e73e5bb1d02e4bae1668cbaca3eaabac14ac4ba98ebcc
  | 6, 12 => 0xe07e4a0ce0015e6edf0b5072df0a453fddb835e9dd9afd6fdd2e1100dca9a128dc8c2deedc60c454db6c606cdb58270ddb15c103dae18d5dda80909dda5e0d86d9fc28ebd9e6d6b2d9c9a431d8f6c28dd8da3da0d8af0c8ed8997d34d84718c9d801cf71d7ecf578d7beaccdd7a547b1d7884408d775e161d70c055fd6e942bbd6c76f17d643a811d5c70b38d5620d4dd48eede0d46c1991d3ca4879d38a77c7d3011eefd27ce222d2534c70d24421bfd1d895e8d1a7b54bd15bca1bd159b388d123383dd1194668d0fec72ed07c1b35d069b8bfd04f4769d046bf35ce9abd74ce71e443ce1e4839cdfd96b0cdd912c5cdd641abcd6f5d7ccce1b1b3ccd6a789
  | 6, 13 => 0xef492c0bef370ff6eee96a41eee49c29ee70bfd5ee086729edd55083edd0674eed559ca8ed1ce0b4ecf0a546ece3ed54ecd78c36ec696376eba47f2aeb955f74eb735b7feb6d7619ead0603cea9b73f1ea5e8678ea18acbfe9f56816e9eff5dce9c195fce908ee1ce90050a8e8ee5800e8e2d05ee8daec6fe83d2b9ce832a85be81386ebe788c630e7879311e75718fce6ea679ae6c6a498e6a3e1f4e692b722e689cb6ce65b3ebbe632b7aee5e696c4e5c296c6e598f35be572c578e55cd9d3e546899ce507d126e5004e88e4953cd9e486fa67e47faa4ae4098050e405556de3451700e3120e08e21c3aa4e210d099e1933521e11ef245e1091038e1077c27
  | 6, 14 => 0xffe1985effcd5bcdffbed04cffacf1c7ff982a3aff6cf4caff63f199ff62afe9ff55dffafee8feb7fe1b79eefe08e54afcf7cf8afcd77fedfc7258b5fc194883fbeef878fb7b3aa1fb7326b3fb633f7efac1ce00fa407ab6fa072445f95062c4f945d08bf8ce71c0f8c920f4f8baefe1f8a57719f7f7cad5f7b6d36cf777e805f72fdda0f719df12f6cbef38f6b8ca74f68b4d0af6846db8f6561caff6122ec1f583fd83f58341b2f50128d5f4e4012df48d1ed8f3521ca4f2ef1263f2ecd598f19d343af118a607f0e5e0b0f0d3738cf0c0b67ef0354225f026f925efeea7d8efd04255ef924ed6
  | 7, 0 => 0x12718a3412518a1a11f189ee11cf33d111bc967a1162bb26110e5d161109cf3b10ba07d310a735d6108d6dfb107e9cd91073d4a3106456270f1d4f220ee46b7e0eaedc2b0e6bec110e239eb20df434990d8bff020cfc97570cb26ec30c9536490c6db15d0c5108db0c1f0e000bbdcae60b8506bb0ab417a50a4423ee0a376628092efea20916179c090f95ba089f33cb0889bb03086460ee07fa652907ca88f7072cc77206fc084b06edc883068b8800065beee505fd5b980580a2f7053de0eb0516515404d5ab2904b5c5ac04971f27048961b6041f65f1040f9ee5027df79d024753ff0143c50100fce9f100d2cec200bf5a2e00ab104000a9b6ee00276699
  | 7, 1 => 0x280f9e2127f476ae27bd9fd72783a86726e9630d26c4925a269d98d625f1c52f2527789824fc49b024de89592458c7552452cdc42427675d241d4e53241544ca233e2fb22284770822641004224712a021bd913e216e0155216351582151742e20c46e7420bdcc172061d50f20426ff6203d2ca4203c839220349f492012dee11fe5ed231fd30aa21fcdac661face0891e268b4a1dc4750a1d96888e1d919b581c4fd5821c4d369a1babc2941b75ba961abf489a1ab8ea191a8c5d501a3cac251995accb18fbccf41872376216f4bd9116beacff16be2ba416a993be1660a9ab14ba5037148099ea145da40e1426c87513bcccb013b45aae137a88fd1318f672
  | 7, 2 => 0x3aca590b3a90ed8d39a0948539084ce838ed936338d81a4f3882791f3800e7bd37f376e3375480463747a33c3728610b3726a6e33686c9cc35ee7aef35a0434c35847f2a354283933499b06f33cfe40333c0338b33ab47e93380075e337bd49d328c7aad3237c454320176c331fb38f831b123d5317830773155c7bc30f9371a30cbe07c30ad98653058c065304e092f302f7f702ff722cb2f7ab1342e672da42e5ce8c32dd41b8d2da2f9af2d15b2c82cec9af42c7a8afd2b60b1d12b5a38e42b3059cf2ae931522addca162ada44522ac462452aac4f872a9081922a70021029a703d029999734293ab39028f9ea3a28d748e828b66c2d28a752cd2844556e
  | 7, 3 => 0x4cf333df4ce293504c7f67984c2c42b44c06b8254a9d762e4a7891e54a3abaf449f6935349f314bd49d7509b49aa6efd49a63be64926913c490ff18948f3301948dff8e748509f2348476cbe47cd49bb47b89e9c4769b008470a126f46e268c946aad186468a39f045dd3277455ae285453eb0fa45315ed044f5657844a77b0d445a49b8443626984421c37643839dd5437ad2c44318d0d442d74538422a5d5741d1bbf641b38e97416bc30e4114ea4140cf7f42405b27603faa0f863f904bf93f594dd23f3fdaf63f08f0b43e3740d13e325e973e1787fc3e0563833df6bcbe3d96b8da3d4cb3413c87552c3bca0a203bb48dc83b4b41b53b2b78583ae7d0a7
  | 7, 4 => 0x6403955063e804d862ec02f962c48a1a6222d9da61e3275261ae9954613ba46160f571d2608d6d446059882c6058469f603a407f600317915fa7d13f5ee98ae25ea5d7675e3d3ec55e099f4d5df407db5d1606c25cf912485c9d32895c909a9e5c64ad2c5c5f41475c5e339a5c49674a5bfab1675b419de15acdc93c5ac0007d5a9fccc95a2630c358f343c758c48c98584e7c465795b1c456e5014556b6aa0b56a42bcf566162e955e5e1475597d1b05547b9d854ebfe0954d31b0053d9c15753c9293d51f3fa1b51940cc75153fc53513ad29950ce331750c8629350b4682e507949fc505828d05040efe95004196a4fed32064e0075444dbd02604d94237d
  | 7, 5 => 0x7ba446cd7b3afd9f7b301d977aee79cd7ae1cc027a3f5b7a7a3e34e079a3ccf5793b92217925775678ed8fab78e5caf778b717d978247a4177c869c377a4d5ec7778a69a7733446677161f9975a50a60758f9198754f335c753e177d73ca491a73c9d6b47333f1ae7220167d720dae277202970771c04099717442d67147ddb070caec66709395f47051442e704d82d86fde726c6f5bd5f76f2c12466f1dcb1d6e86f1a16e67fb316d2c97716cbc1b146bfca8066bdd55766bd916aa6b528ff76b51130e6a7a24be6a108697698ccbd569312ed5672bcafc668268046645b3a565fdd91265ea6b2765cf800f65b1cc9d65440bea64de2bae648dba396424cfef
  | 7, 6 => 0x9224dfdb91a67efe9167163a904ea41b900c538b8f8d1c798f4780bc8e2d73338dc45a808d69d10f8ca504ad8c2ce74c8c2983ba8b5ee6068b5e8acf8af4ea4189b7e9ab899b077d898ed1d7896d46be88a54dd5884a1a7e871e73af871cce6686e89b8e868fea9e8654e00085a4aeb3856bdd258533794e851cbea0850f19b08505f60184b43a9184a986b684941f588438049883cd53da83b40fc983673d7382c568298285997581e3a36a81e036f781c9af7b81752d298115ff06804e352d800c08e37ed86a567ec4ae837e584d187df19bd27d7db69f7d76abdf7d483bb77ce1ccf97cd795267c70acdb7c4e6ee57c45ad7e7c30160c7c12c6ab7bbdec15
  | 7, 7 => 0xa5bbe715a547fd17a52eefeda4ce7f55a49b422ba45ad57fa39bc60fa33b3f73a2c412e4a291472fa264a4c8a2421a9da228bd1ea1e0e7dda1537116a13c7f5ea05598a79fbca0009fb13b5a9fa82ea49f58456f9f47bbb29e7a808a9e0905099e0448249dcdfd5f9dc9e95c9d6fc8f59cd679fa9cc9eb919cb62c479c172ec79be0d8e19afd85b69ab8b7ce9a8478e99a14481b99eeea2499e249eb99a208f7997ef51b9955506a9949cbf999330d2b992c389698c0fff4983672d6978f8c239716e5d696d76d9f96a2744c95fd8101957a513295267c5e94f982ed94f7acee94f0857b94c9b8e9945f04c893dd017f93d864889387f3139306df01922d4f2d
  | 7, 8 => 0xbdb3e450bd8d1813bd27e8bbbd1e4c92bd158983bca54e74bc97c672bc434c84bc2d8309bc1b571dbbe6bb7ebbd0007fbb8024b6bb1d02e4baf3eb10ba963ebeba72233dba4012e6ba26f742b9fe2550b9cdc7a0b9586fefb8bf053ab7f033fdb7760c77b74b3e38b74203acb6c4d658b665dce9b511a1d5b43a8cbdb4368c92b3f83c3eb32ec8b4b17e4e9cb151fdb6b0d55eebb01eb719b01037e0afa94676aec04cbbae9f33ceae8c9dd7ae7dab5fade3b66aadbee75dad78ba00acfc9db3acfa5fb3abd1ce00abadfb45aaca9169aab824efaaa2ac27a98c50e3a9578f43a9399454a9219e7ba9050f13a835d4b7a7e72ad3a77d2f0ea6efb4ada65cca5b
  | 7, 9 => 0xd29d4c98d1fce127d1f178f1d14559c6d04f4769cfcea77fcfab6502cf14380ccec24d60ce5e7691ce22c4f4ce1679b9cdffe65ccdd641abcd974070cc576b08cc42b533cc35c40ccba5222acb54035dcafd6bbdcaf3b50fcaae8294ca472c2aca3c7572ca33a57dc927175ac9202378c85a12cdc8261d77c74e1866c74069bcc730abb0c71353fdc5dfd410c5c1d921c5622e4dc54f379bc54ce7a6c54bd80dc5475b0fc4cc410ec4421c25c40e18f6c3f5a761c3c4d2fec39557abc33703dec32c5e84c3210f03c26d7433c2605d6dc216fef1c200fca8c18aba8dc11f18b5c0cd5560c0913df2c0804dacc003e921bf8b44f0be855e35be713df6bdc03678
  | 7, 10 => 0xe56514f8e4bbaa12e4716d0fe3b8f07de3451700e334c597e27d7739e26f020fe26bf825e2355674e1933521e173b94ee16a1d4de15485dbe1470e65e117b3d2e1077c27e0015e6edeee27ecde5fb41fde5f78ecde00f521ddfaecbadde2ecacddba8595ddb835e9ddb3e078dd53a166dcccb1b4dcc7593ddcad4c27dcaa4c93dc657821dc2d1153dc07c560dbacb6aadbab524fdb399693dab80af6da86b7b4da1fed82d9c9a431d9a4faf1d9a2ad71d93dbef1d8e0665fd8d80e0bd8d24cefd8b486f5d8af0c8ed878299ed70322bed62ae13dd6046ff9d5fe3bfcd5ca0780d5c7ae39d5bfeeb8d541c232d5067746d4a036c4d3c8b82fd37a265ed3460116
  | 7, 11 => 0xfa0265aef9bc3353f978b0ddf91bc0fbf8e49492f8d00aecf8baefe1f7f7cad5f7d55f41f78bea83f76d0a1af6a2d07af672b767f62e76c6f5013eedf50128d5f500897ef48b452bf2efe03bf2bf0bd8f2b3260af2aa8548f2a2b254f226975ef2184e9af1ca359af101ad9ef0e60ae7f0cdc61bf050fcfcf002dfd9efea776eefa6e514ef860791ef0811efeecf8610ee4d150fee2bd2d8ee0a67aded80b709ed66da21ed559ca8ec8750edec60ff4aebfb57f7eae4bbcbeaddbe6feadcbe92ea18acbfe9e711a8e9bd5441e920290ee909a3aee8f85e2ae8e3d4aae8b9b88ae8937318e86fb3aee6c6a498e6a3e1f4e64adac5e5e68811e5c8a6d5e5bf0f32
  | 7, 12 => 0xfffb26d5ffd2a1d6ffbd0a64ff7b92f2ff63f199fea9ff6bfe6ceccffd53b015fcf7cf8afcd77fedfc3620f5fbdf5e92fbb216adfb75c936fb579f69fa9f5b04fa42ca62
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410eb01037e0adbee75dabd1ce00aab824efa93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804e352d75a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e741c4fd582108d6dfb106456270cb26ec3089f33cb
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000cccccccc00000000aaaaaaaa00000000555555550000000033333333000000000f0f0f0f0000000000ff00ff000000000000ffff
  | 0, 1 => 0x33330000333300000f0f0f0f0f0f00000f0f00000f0f000000ff00ff00ff000000ff000000ff00000000ffffffff00000000ffff000000000000ff00ff00
  | 0, 2 => 0xf0f00000f0f00000cccccccccccc0000cccc0000cccc0000aaaaaaaaaaaa0000aaaa0000aaaa000055555555555500005555000055550000333333333333
  | 0, 3 => 0xffffffff00000000ffff00ffffff0000ffff0000ffff0000ffff0000ff000000ffff000000000000ff00ff00ff000000ff000000ff000000f0f0f0f0f0f0
  | 0, 4 => 0xf000f000f000f000cc00cc00cc00cc00aa00aa00aa00aa005500550055005500550055000000000033003300330033000f000f000f000f0000ffffffffffff
  | 0, 5 => 0xff00ffffffffff00ff00ffff00ff0000ff00ff00ffffff00ff00ff00ff00ff00ff00ff00ff000000ff00ff0000000000ff00aa00ff00aa00ff000000ff0000
  | 0, 6 => 0x5050f0f05050f0f0505050505050505030333330303333303030f0f03030f0f030303030303030300ffffff00ffffff00ffff0000ffff0000ff55ff00ff55ff
  | 0, 7 => 0xf0c0f0c0f0c0f0c0f000f000f000f000c0ccccc0c0ccccc0c0c0c0c0c0c0c0c0a0aaaaa0a0aaaaa0a0a0a0a0a0a0a0a050f050f050f050f0505555505055555
  | 0, 8 => 0xf0f0f0f0fff0fff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0f0f0f000f000f0f0f0f000000000f0f0c0c0f0f0c0c0f0f00000f0f0000
  | 0, 9 => 0xfff0fff0fff0fff0ff00ff00ff00ff00f3f0f3f0f3f0f3f0f0fffff0f0fffff0f0ff0f00f0ff0f00f0f3f3f0f0f3f3f0f0f0f0fffffffff0f0f0f0ff0f0f0f0
  | 0, 10 => 0x2a2a2a2a2a2a2a2a2222aaaa2222aaaa222222222222222215151515151515151133113311331133111155551111555511113333111133331111111111111111
  | 0, 11 => 0x3333333333003300333333330000000033333030333330303333000033330000333033303330333033003300330033003030f0f03030f0f03030303030303030
  | 0, 12 => 0x3333cccc3333cccc33333f3f33333f3f33333333ffffffff33333333cccccccc3333333333ff33ff333333333333ffff33333333333333333333333333330000
  | 0, 13 => 0x4444cccc4444cccc44444444444444443f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c33ff33ff33ff33ff33cc33cc33cc33cc333f333f333f333f3333ffff3333ffff
  | 0, 14 => 0x555500005555000055505550555055505544554455445544550055005500550050f050f050f050f05050f0f05050f0f0505050505050505044cc44cc44cc44cc
  | 0, 15 => 0x55555555aaaaaaaa5555555555ff55ff555555555555ffff55555555555555555555555555550000555555555500550055555555000000005555550055555500
  | 1, 0 => 0x55ff55ff55ff55ff55aa55aa55aa55aa5577557755775577555f555f555f555f5555ffff5555ffff5555aaaa5555aaaa555555ff555555ff55555555ffffffff
  | 1, 1 => 0x8888888800000000888800008888000088008800880088008080808080808080777777777777777766666666666666665f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a
  | 1, 2 => 0xa8a8a8a8a8a8a8a8a5a5a5a5a5a5a5a5a0a0a0a0a0a0a0a0a0a0a0a000000000a0a00000a0a00000a000a000a000a00099999999999999998888888888888888
  | 1, 3 => 0xaa0aaa0aaa0aaa0aaa00aaaaaa00aaaaaa00aa00ff00ff00aa00aa00aaaaaaaaaa00aa00aa00aa00aa00aa00aa000000aa00aa0000000000aa000000aa000000
  | 1, 4 => 0xaaa0aaa0aa00aa00aaa0aa00aaa0aa00aa88aa88aa88aa88aa88aa88aa00aa00aa88aa00aa88aa00aa80aa80aa80aa80aa55aa55aa55aa55aa22aa22aa22aa22
  | 1, 5 => 0xaaaaaa00aa00aa00aaaaa0a0aaaaa0a0aaaa8888aaaa8888aaaa5555aaaa5555aaaa0000aaaa0000aaaa000000000000aaa8aaa8aaa8aaa8aaa0aaa0aaa0aaa0
  | 1, 6 => 0xaaaaaaaa55555555aaaaaaaa22222222aaaaaaaa0a0a0a0aaaaaaaaa00000000aaaaaaa0aaaaaaa0aaaaaa88aaaaaa88aaaaaa00aaaaaa00aaaaaa00aaaa0000
  | 1, 7 => 0xaaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaaaa0aaa0aaaaaaaaaa88aa88aaaaaaaaaa00aa00aaaaaaaaaa000000aaaaaaaaa0a0a0a0aaaaaaaa88888888
  | 1, 8 => 0xaaaaaaaaffffffffaaaaaaaafafafafaaaaaaaaaeeeeeeeeaaaaaaaaaaffaaffaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0
  | 1, 9 => 0xaaffaaffaaaaaaaaaaffaaaaaaffaaaaaafaaafaaafaaafaaaeeaaeeaaeeaaeeaabbaabbaabbaabbaaafaaafaaafaaafaaaaffffaaaaffffaaaaaaffaaaaaaff
  | 1, 10 => 0xc000c000c000c000bbbbbbbbbbbbbbbbbbbb3333bbbb3333bb33bb33bb33bb33afafafafafafafafafaf0f0fafaf0f0faf0faf0faf0faf0faaffaaffaaffaaff
  | 1, 11 => 0xc8c8c8c8c8c8c8c8c4c4c4c4c4c4c4c4c3c3c3c3c3c3c3c3c0c0c0c0f0f0f0f0c0c0c0c0ccccccccc0c0c0c0c0c0c0c0c0c0c0c000000000c0c00000c0c00000
  | 1, 12 => 0xccc0ccc0cc00cc00ccc0c0c0ccc0c0c0cc88cc88cc88cc88cc33cc33cc33cc33cc00cccccc00cccccc00cc00cc00cc00cc00cc0000000000cc000000cc000000
  | 1, 13 => 0xccccc0c0ccccc0c0ccccc0c0cccc0000cccc8888cccc8888cccc3333cccc3333cccc0000cccc0000cccc000000000000ccc8ccc8ccc8ccc8ccc0ccc0ccc0ccc0
  | 1, 14 => 0xcccccccc88888888cccccccc44444444cccccccc33333333cccccccc0c0c0c0ccccccccc00000000ccccccc0ccccccc0cccccc00cccccc00ccccc8c8ccccc8c8
  | 1, 15 => 0xccccccccccccc0c0cccccccccccc8888cccccccccccc0000ccccccccccc0ccc0cccccccccc88cc88cccccccccc00cc00cccccccccc000000ccccccccc0c0c0c0
  | 2, 0 => 0xcccccfcfcccccfcfccccccccffffffffccccccccfcfcfcfccccccccceeeeeeeeccccccccccffccffccccccccccccffffcccccccccccccccccccccccccccccc00
  | 2, 1 => 0xcfcfcfcfcfcfcfcfcfcfcfcfcccccccccfcf0f0fcfcf0f0fcececececececececcffccffccffccffccffccccccffcccccccfcccfcccfcccfccccffffccccffff
  | 2, 2 => 0xeac0eac0eac0eac0eaaaeaaaeaaaeaaaea00ea00ea00ea00e0e0e0e0e0e0e0e0dddddddddddddddddddd5555dddd5555d5d5d5d5d5d5d5d5d0d0d0d0d0d0d0d0
  | 2, 3 => 0xee00ee00ee00ee00ee00aa00ee00aa00ececececececececececccccececcccceccceccceccceccceaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaaeaeaaaaaeaeaaaaa
  | 2, 4 => 0xeeee0000eeee0000eecceecceecceecceecceecccccccccceecceac0eecceac0eecccccceecccccceeccaa00eeccaa00eeaaeeaaeeaaeeaaeeaaaaaaeeaaaaaa
  | 2, 5 => 0xeeeeeeeeaaaaaaaaeeeeeeee00000000eeeeeecceeeeeecceeeeeaeaeeeeeaeaeeeecccceeeecccceeeecccccccccccceeeeaaaaeeeeaaaaeeeeaaaaaaaaaaaa
  | 2, 6 => 0xf0a0f0a0f0a0f0a0f00ff00ff00ff00ff000f0f0f000f0f0f000f000f000f000f000f00000000000f0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeecccccccc
  | 2, 7 => 0xf0f0a0a0f0f0a0a0f0f00f0ff0f00f0ff0f00000f0f00000f0f0000000000000f0e0f0e0f0e0f0e0f0c0f0c0f0c0f0c0f0c0f0c0f000f000f0c0c0c0f0c0c0c0
  | 2, 8 => 0xf0f0f0f030303030f0f0f0f00f0f0f0ff0f0f0f000000000f0f0f0c0f0f0f0c0f0f0f000f0f0f000f0f0e0e0f0f0e0e0f0f0c0c0f0f0c0c0f0f0c0c0f0f00000
  | 2, 9 => 0xf0f0f0f0f0f00000f0f0f0f0f0c0f0c0f0f0f0f0f0a0f0a0f0f0f0f0f000f000f0f0f0f0f0000000f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f050505050
  | 2, 10 => 0xf0f0f0f0fcfcfcfcf0f0f0f0fafafafaf0f0f0f0f0fff0fff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f0f0f0f0c0c0f0f0f0f0f0f0a0a0
  | 2, 11 => 0xf3f33333f3f33333f2f2f2f2f2f2f2f2f0fff0fff0fff0fff0fff0f0f0fff0f0f0f3f0f3f0f3f0f3f0f0fffff0f0fffff0f0f3f3f0f0f3f3f0f0f0f0ffffffff
  | 2, 12 => 0xfa00aa00fa00aa00f8f8f8f8f8f8f8f8f8f8f0f0f8f8f0f0f8f0f8f0f8f0f8f0f5f5f5f5f5f5f5f5f5f55555f5f55555f3f3f3f3f3f3f3f3f3f3f3f3f0f0f0f0
  | 2, 13 => 0xfaf0faf0faf0faf0faf0faf0f0f0f0f0faf0f0f0faf0f0f0faf0eac0faf0eac0faf0aa00faf0aa00faaafaaafaaafaaafaaaaaaafaaaaaaafa00fa00fa00fa00
  | 2, 14 => 0xfafafafa00000000fafafaf0fafafaf0fafaf0f0fafaf0f0fafaf0f0f0f0f0f0fafaeaeafafaeaeafafaaaaafafaaaaafafaaaaaaaaaaaaafafa0000fafa0000
  | 2, 15 => 0xfcf0fcf0fcf0fcf0fcf0f0f0fcf0f0f0fcccfcccfcccfcccfcccccccfcccccccfc00fc00fc00fc00fafafafafafafafafafafafaf0f0f0f0fafafafaaaaaaaaa
  | 3, 0 => 0xfcfcfcfcccccccccfcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0fcfcccccfcfcccccfcfcccccccccccccfcfcc0c0fcfcc0c0fcfc0000fcfc0000
  | 3, 1 => 0xfefefefefefefefefefef0f0fefef0f0fefeccccfefeccccfefeaaaafefeaaaafe00fe00fe00fe00fe00aa00fe00aa00fcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0
  | 3, 2 => 0xff00ee00ff00ee00ff00cc00ff00cc00ff00aa00ff00aa00ff00aa00ff000000ff00aa00aa00aa00ff0000ffff0000ffff000000ff000000ff00000000000000
  | 3, 3 => 0xff00ff00ff000000ff00ff00f000f000ff00ff00cc00cc00ff00ff00aa00aa00ff00ff0000ff00ffff00ff0000000000ff00fa00ff00fa00ff00f000ff00f000
  | 3, 4 => 0xff00ffffff00ffffff00ff55ff00ff55ff00ff00ffffffffff00ff00ff00ffffff00ff00ff00ff00ff00ff00ff00f000ff00ff00ff00cc00ff00ff00ff00aa00
  | 3, 5 => 0xffaaaaaaaaaaaaaaffaa0000ffaa0000ffa0ffa0ffa0ffa0ff88ff88ff88ff88ff55ff55ff55ff55ff55ff55ff00ff00ff33ff33ff33ff33ff0fff0fff0fff0f
  | 3, 6 => 0xffc0ffc0ff00ff00ffaaffaaffaaffaaffaaffaaff00ff00ffaaffaaaaaaaaaaffaaffaa00000000ffaaff00ffaaff00ffaaff00ff00ff00ffaaaaaaffaaaaaa
  | 3, 7 => 0xffccffccccccccccffccffcc00000000ffccff00ffccff00ffccff00ff00ff00ffccccccffccccccffccccccccccccccffcc0000ffcc0000ffc0ffc0ffc0ffc0
  | 3, 8 => 0xfff0ff00fff0ff00fff0ff00ff00ff00fff0f0f0fff0f0f0fff0f0f0f0f0f0f0fff00000fff00000ffeeffeeffeeffeeffccffccffccffccffccffccff00ff00
  | 3, 9 => 0xffff00000000ffffffff000000000000fffcfffcfffcfffcfffafffafffafffafff0fff0fff0fff0fff0fff0ff00ff00fff0fff0f0f0f0f0fff0fff000000000
  | 3, 10 => 0xffff0000ffff0000ffff0000fff00000ffff0000ffcc0000ffff0000ffaa0000ffff0000ff000000ffff0000f0f00000ffff0000cccc0000ffff0000aaaa0000
  | 3, 11 => 0xffff3333ffff3333ffff333333333333ffff0f0fffff0f0fffff0f0f0f0f0f0fffff00ffffff00ffffff00ff00ff00ffffff0000ffffffffffff0000ffff00ff
  | 3, 12 => 0xffffaa00ffff0000ffffaa00faf0aa00ffffaa00eeccaa00ffffaa00aa00aa00ffffa0a0ffffa0a0ffff8888ffff8888ffff5555ffff5555ffff555555555555
  | 3, 13 => 0xffffc0c000000000ffffaaaaffffaaaaffffaaaaffff0000ffffaaaafafaaaaaffffaaaaeeeeaaaaffffaaaaaaaaaaaaffffaaaa00000000ffffaa00ffffaa00
  | 3, 14 => 0xffffccccffff0000ffffccccfcfcccccffffcccceeeeccccffffccccccccccccffffcccc00000000ffffcc00ffffcc00ffffc0c0ffffc0c0ffffc0c0ffff0000
  | 3, 15 => 0xfffff0f0fcfcf0f0fffff0f0fafaf0f0fffff0f0f0f0f0f0fffff0f000000000fffff000fffff000ffffeeeeffffeeeeffffeeee00000000ffffccccffffcccc
  | 4, 0 => 0xffffff00ffff0000ffffff00ff00ff00ffffff0000000000fffffcfcfffffcfcfffffafafffffafafffffafa00000000fffff0f0fffff0f0fffff0f0ffff0000
  | 4, 1 => 0xffffffff0000ffffffffffff00000000fffffff0fffffff0fffffff000000000ffffffccffffffccffffffcc00000000ffffffaaffffffaaffffff00ffffff00
  | 4, 2 => 0xffffffffaa00aa00ffffffffaa000000ffffffffa0a0a0a0ffffffff88888888ffffffff55555555ffffffff33333333ffffffff0f0f0f0fffffffff00ff00ff
  | 4, 3 => 0xffffffffeeeeeeeeffffffffccccccccffffffffcccc0000ffffffffcc00cc00ffffffffcc000000ffffffffc0c0c0c0ffffffffaaaaaaaaffffffffaaaa0000
  | 4, 4 => 0xffffffffff00ff00ffffffffff000000fffffffffcfcfcfcfffffffffafafafafffffffff0f0f0f0fffffffff0f00000fffffffff000f000fffffffff0000000
  | 4, 5 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffaaaaffffffffffff0000fffffffffff0fff0ffffffffffccffccffffffffffaaffaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x839d75ed174839d35bd264899e454d014839d7628da4
  | 5, 0, 0 => 0x20e75d533086a50020e68d53404ac50020e75da354c8a50020e75d36404c250020e75da354c9150020e75d955bd0150020e7c1a3624c250022b819ea54d0150020e7a1915bd0150020e75da34049650020e74d0126c4550020e75d6f4982c50020e74d6f4049b50020e75da3404885001d766d53404c250020e68d6f4981d5
  | 5, 0, 1 => 0x20e75da35b10150020e74d533e89b50020e64953404c250020e75da34983950020e68d533086750020e75da35c8ef50020e75d013084e5839d768d89374c260020e75d4c3e89b50020e68d534048250020e74d53404b150020e74d4c4049b50020e75da350529500227839d75bd2650020e75d7b3689b50020e801a360cc25
  | 5, 0, 2 => 0x20e7a19154d265001d768d534047f50022b791a354d015001d36694c404c250020e75d8a54d0150020e74d534989b50020e74d53404af50020e751534049b50020e75d343a0a850020e75d915bd2650020e68d3e404c25001d768d533086450020e75d3a388a55001a354d013081f50020e74d534048750020e54d01308315
  | 5, 0, 3 => 0x20e75da354d2450020e75da35912650020e75da3604c250020e75d683a0c25001ce67d533f4c25001d3669533e8c250020e75d9554d2b50020e75da35bd2650020e79da35bd015001ce67d4f404c250020e54d0126c1e50020e75d9554d2650020e75d343a09b5839d768d53404a160020e7919154d015001d768d6f4980a5
  | 5, 0, 4 => 0x20e7dda3614c250020e75da33086c5839e575da354d016001d768d53404b750020e75da35bd1b50020e75d3a47cc250020e74d5326c6150020e75da35bd255001d754d013082e5001d768d533d4c25001cf68d53404c250020e75d3a3889b50020e75d53390c250020e7c5a3600c250020e75da3374c2500226739534049b5
  | 5, 0, 5 => 0x20e75d534048650020e79da354d2650020e74d534049b50020e68d533b0c250020e75da35d92d50021779da354d0150020e75da35bc5350020e75d53404a15839e675da354d0160020e7419554d015002167a1a354d0150020e75da3625175001d354d0126c0a50020e68d013084b50020e75d955d50150020e75da3630da5
  | 5, 0, 6 => 0x1d768d46404c250020e75da35b92650020e75d8b368c25001d768d01308485
  | 6, 0, 0 => 0x20e75da3404d1309800839d768d7a54d266839d768d53404d01f1c00839f475da33084560020e75da354d2c3bd800839d768d89504c26002237f1d768d01309800865d768d532d06160020e70553388c2075800839d768d53404a760020e7b9a354cab185800839d76c1534049b6001d754d013082c029800839d7659534049b60020e68d5338cc2075800839d768d0126c396
  | 6, 0, 1 => 0x20e75da35bc9b185800839d768d10404c260020e75da354d01331800839d768d534b1016001d768d53498c2029800839d768d38404c260022775d9a54d01309800839d768d3b404c260020e75da3404be115800839d768d8354c7c60020e75da3614f3309a0e7bdd768d53404c270020e8199154d01309800839d768d53404a860020e75da354d2b2d1800839d768d57404c26
  | 6, 0, 2 => 0x20e68d53404c207580075da354d0126c0a60020e75d533bcc20b1800839ea75da354c6160020e75da359501309800839a354d0121c1d60020e8219154d0126d800839d768c9b184456001d768d3a404c2029800839ee68d75404ab60022b819ce54d01309800839d768d53404ce60020e68d53404c207180083a0175da360cc260020e78dd768d7a405800839a354cef3081d6
  | 6, 0, 3 => 0x1d768d5340474029800839d768d0121c7360020e75da3404c20d1800839d768d53404cb60020e821d354d01309800839d768d531f06160020e75d9754d01309800839d77053a388c260020e75d53404870b1800839d7711a3404c260020e82153404c20c9800839d768d534045460020e75d53404d0095800839a35e9012541d60020e75da352101309800839d768d534a1016
  | 6, 0, 4 => 0x20e75db254d0126d800839d765553404ab60020e75d915bd0126d800839a3615013081d6001d768d534acc2029800839534049b0b01d60020e75da354d03309800839e168d534047760020e75dc154ce226d800839d75e9012542c60020e75da3404c21cd800839d768d534610160020e75da354d0c309800839d754d013082c6001d76d9534049b029800839d772d34404a86
  | 6, 0, 5 => 0x20e72d34404c2075a0e75da354d013082370020e75da35d5011f1800839d768d53498c260020e75d85404c20b1800839e768d53404c260020e68d7254d010758008adea739a354d0160020e75d9f54cc2185800839d76450126c4560020e75da054d01309800839d768d534988760020e75da754d0126d800839dd68d013084060020e74da3404c2115800839d768d534043b6
  | 6, 0, 6 => 0x20675d53404c202980075d01308450b00a60020e75d534989b0b1800839d768d83514c260020e75da354d0126d80075d53404d00b00a60020e75da354cbb185800839d75c9534042c60020e75dad54d0126d800839d768d3a404c26001a3404c21141d029800839d768cfa3084560022b739a354d011f1800839a354d2626c1d60021375da354d011e5800839d768d533bc9b6
  | 6, 0, 7 => 0x20e75da3404a8115800839d768d51404c2600227839d75310126d800839ed68d53404ab60020e75da354d233098007b9a354d012ac0a60020e75da35bd012a1800839d768d42404c260020e75db654d0126d800839d768953404c260020e75da354d011d1800839ff75da3404c260022b7399f54d013098008399554d013081d60020e75da35f4da309800839f068d53404c26
  | 6, 0, 8 => 0x20e7a19154d0126d800839d768d9354d0160020e75dcb4d10126d800839a354d013401d60020e75da354d011d980075da354d0131c0560020e75da35ad53405800839d768d53404bd60020e75da354d22405800839d768d53404cf60020e75da35053130980089dd7669013084560020e75da36150126d800839d768d6e404c2600227839d754d012c5800839d768d534acc26
  | 6, 0, 9 => 0x20e75da363153405800839d754d013402c60020e7add768d5340580075da3561013080760020e75da353cfd309800839d768d013084d60020e68d0130845075800839d77055347cc26001d768d0126c45029800839d768d013087260020e75da354cd6155800839d366953404c260020e68d6f404c2075a0e75da3624da308337001d768d6f4049b029800839d768d534c48f6
  | 6, 0, 10 => 0x20e75d53404871d1800839e868d53404ab60020e75d9554d0126d800839d768d533085d60020e819d754d01309800839d754d013082d6001d768d534047c029800839d766553404c260020e75da3430c2115800839d7404c21142c60020e75dca4d10130980083a08645534047c60020e75da353501309800839d768c7c1844560020e75d6f404c20b18007a9d768d534040a6
  | 6, 0, 11 => 0x20e54d011f02c075800839d7661534049b60020e75da3498c2115800839d7705533887c60020e75da354cc2189800839fd7d1d768cc2600227839d354d0126d800839d76a5533085a60020e75da35bd26309800839d768d534c4a56001d768d533a0c2029800839d768d6d404c260021975da354d012d1800839d767d534049a60020e75da353d012f9800839ee68d53404ab6
  | 6, 0, 12 => 0x21e75da354cf330980083a0168d80404c260020e75d5d404c209d80083a01749a3404c2600228839d754d0126d80083a0675d53404af60020e75da35bd0126d800765a354d0130809600227839d754cfa26d800839d768d533787c6001d768d53410c2029800839d768d534a8c26001d768d01370c202980089dd754d013082f60020e771d768d0130980075d9f54d013080a6
  | 6, 0, 13 => 0x20e75da340474115800839a3505013081d60020e75db65bd0126d800839d76bda354d0160020e7a9d768d53405800839d76e153388c260020e75da354d01159800839d768d533d8c26001d768d53404bb029800839d768d533bc7c60020e75da354cfd2f9800839ee75da354d2660020e791d768d53405a1e839d7645534049b70020e7a1d768d53499800839d768d0126c456
  | 6, 0, 14 => 0x20e75d534049b005800839e868d534049860020e75d41404c20b18008adce68d53308616001ce68d53404c2001800839d772d68404c260020e75da34acc2115800839d768d533083d60020e75da354cc2041800839d768d534047c60020e75da354d0128d800839d768d753086160020e7e1533acc20b1800839d768d534a46160020e75db64049b115800839d768d534c48b6
  | 6, 0, 15 => 0x20e75da354cc21c1800839d768d01370c260020e75da354d25309800839ee75da354d2b60020e75d9f54d01309800839ce67d53404c260020e75da3615011f1800839d768d4b404c260020e75da354c871c1800839ee65553404ab600227839d754d0121d800839d768d532c4616001d768d533ccc200d800839d768d533a0c260020e75da354d1a185800839f768d533acc26
  | 6, 1, 0 => 0x20e75da35d9012c580083a0175da35c90160020e75da354d012ed800839a354d012941d60020e75da354d01211800839d772d344047c60020e75d53404d026d800839a354d083081560020e7e1a354ceb26d800839d768d7b368c260020e75d01340450b1800839f675da354cc2600227839534049b075800839d768d533b8c260020e759a354d01309800839d768d53410c26
  | 6, 1, 1 => 0x20e75da354d1e405800839d754d012942c60021975da3404b4115800839d768d532405060020e75da354d012c1800839d764553404b160020e75da355501309800839ee68d012ac4560020a75da354d01309800839d768d53408c260020e75dcb4d0e830980075da360d533080a60020e74da353101309800839d768d414049b60020e819d7404c211580075da34047c1140a6
  | 6, 1, 2 => 0x20e68d89368c2075800839f175da3624c260020e75da35910126d800839d768d5340457600227839d754d2626d800839d568d53404c260020e75d9554d011f1800839d768d4c3e8c260020e75da354d01329800839d768d533086660020e75da354d012f1800839d768d75404b460020e75d8b54d01309800839d768d53404a260020e75da354cf9309800839d768d0d404c26
  | 6, 1, 3 => 0x20e75d89368c20b1800839d768d7354d0160021e75da33ccc2115800839d768d534988d6001d768d5330861029800861d768d53404b46001d768d534c490029800879d768d533086560020e68d533acc203d800839d768d53498a560020e75da351101309800839a353d013081d60020e8219154cc2185800881d768d53404c260020e75da354d1b309800839d768d7a404a86
  | 6, 1, 4 => 0x1d768d534a501029800839d768d534a4da60020e75da360d5330980083953308610b01d60020e75da34047c115800839d768d53404cd60022775d9a53101309800839d768d534047560021675da354d01309800839fd68d013081d60020e75da35bd011f180086dd768d53404c260020e7a9d768d01115800839d753d013082c60020e75da357d53309800839d768d3a404a56
  | 6, 1, 5 => 0x1d768d53404b1029800839d768d83368c260020e75d533f4c20b180075da354d1a4040a60020e75da3624c21b5800839a3531013081d60020e7d1a354cc2075800839d768d534043860020e75dc154cc21ad80083a0864553404b160020e75da35c945405800839d768d6954d0160020e75da33a0c2115800839fd75d013082c6001d768d75404c2029800839a354cfd3081d6
  | 6, 1, 6 => 0x20e75da354d12405800839a354d012f81d60020e75da343cc20f1800839d768d53398c260020e75da354c87185800839d768d4f4049b60020e7b9a354d27405800839d768d473086160020e75da35bd012558008420e75d534049b60020e75da3624da26d80088dd768d013084960020e74da354cfa309800839d769953404c260020e7b9a354d0120d800839d767d01308456
  | 6, 1, 7 => 0x89a2375da354d01309c00839a354c9b1841d60020e8159154d01309800839d768d012ec4560020e75da354cc217d800839a34f5013080d60020e75da35e895185800839d7571013082c60020e75da360d7254da0e75dd168d534049b7001d768d53404b4011800839d768d533086160020e75da354d31241800839d7531013082c60020e7d1d754cc20b1800839d768d41388c26
  | 6, 1, 8 => 0x20e75da354d2940580089dd366953404c260020e75dca54d0126d800839d768d853086160020e7e1a354ceb1f180075da354d013180a60020e75da353901309800839d754c9b1842c6839d768d534049b091c00839d768d534047b60020e75da354d0a309800839d76c553404c260020e7f5d768d0126d800839d768d532d86160020e75da354cff309800839d754d012f82c6
  | 6, 1, 9 => 0x20e75da3578c2185800839d768d532806160020e75da35310126d800839d772d343086160020e7d1d768d5326d800839d768d53350c260020e75da35c9531858008adce68d53404c260022175da351501309800839d7645534048760020e75da35d901309800839d768d414047c60020e75da35d501309800839e075da354d0160020e75da354cfd26d800839d754d013082b6
  | 6, 1, 10 => 0x20e75da354d312b5800839d768d854a50160020864553404c202980083a014f5013082c60020e645534049b07580075da3308611140a60020e75da363553309800839d768d533085360020e75da354d012a5800839d768d53404b16002197a5d768d5340580083a0168d70404c260021c75da354cf330980089dd7669533e8c260020e75da354d1a405800839d76a9534047c6
  | 6, 1, 11 => 0x1d770553388c202980088da3515013081d60020e75da360cc2115800839d768d53404ba60020e75da3404c20e580075d53404c22740a60020e75d9554cc218580075da3515013080260020e751a354d01309800839d768d533083560020e68d533e8c2075800839d768553404c260020e75da350101309800839d768d35404c260020e74d53404c20b1800839a354d012781d6
  | 6, 1, 12 => 0x1d768d533bcc2029800839d768d533406160020e68d53404a807580083a0168d3d4049b60020e75da354d07309800839f868d533086860020e75da3404c212980088dd7515013082c60020e75d9154d2626d80083a067f5d7404c260020e75da34e931309800839d768d53404c660020e68d53404ab04580054d013082c0740a60020e75d533e8c20b180075d9a54d01308016
  | 6, 1, 13 => 0x20e75da3624da1f1800839d768d6f4049260021175da3404c2109800839d754d013083060020e75d53404a80b1800839d768d53481016001d768d534048702980083a0864553404c260020e819f475d53309800839d768cc21844560020e68d53404c904d800839d368d534049b60020e75da34c49011580089d9a54d013081d60020e75da35bcc2185800839d768d534049a6
  | 6, 1, 14 => 0x21075d53404c20a9800839d768d534989060020e75dd354d0126d800839d754d013382c6001a354d0126c1d029800839d768d7154d0160020e75da354cfa26d800839d768d8254cc260020e75da354cc21bd800839d754d0126c3260022b68d53404c208180075da35e9012540a60020e75d53404cc0b1800839d768d4f4047c60020e75da35cd4140580075da354d013080a6
  | 6, 1, 15 => 0x20e75db754d0130980083953404c20b01d6001d754d0126c2c029800839d768d85368c260020e75da354d01311800839d770553388c260020e75da34a501115800839a354c7c1841d60022375da35150126d800839d768d534047a60020e7f5ea75da3405800839d768d013084460020e75da3368c20cd800839d768d5338cc260020e75d53404c22758000020e75da35bd265
  | 6, 2, 0 => 0x20e75da354cfd1f180075da3559013080a6001d768d7254d01029800839f868d5349cc260020e75da3404b1115800839d768d013449b60020e75da354cde309800839d768d1a4044560020e75d531f0610b1800839f8745a354cc260020e75da34d0e83098008adce68d013084560020e75d9f53d01309800839fd75da34047c6001d768d85404c2029800839d768d83504c26
  | 6, 2, 1 => 0x20e75da35bd012d1800839d768d5b404c260020e75da35bd01265a0e7a9d768d534047c70020e68d53498c207580075da354d2626c0a60022775d9a54d0126d800839d768d53438c260020e75dc054d0126d800839ee75da35d50160020e75da354cef30980075dcb4d1013080a60020e75da3624d9309800839d768d7a3a0c260020e69d534049b075800839f47a9d768d536
  | 6, 2, 2 => 0x20e75da3504c2185800839d75ed534049b60020e75d955e953405800839a354d013081e60020e75da35e9012b9800839d354d013089b60020e75da8404c20f980083a0674d53404c260020e68d3a404c2075800839d768d7a4048960020e75d53404c2069800839d768d534048760020e75da354d2d2c5800839d768d4c4047c60020e75da351d01309800839f475da354c7c6
  | 6, 2, 3 => 0x20e75da354d012d9800839d768d3d3bcc26001d765553404c2029800839d74e9013082c60021e7cdd768d53309800839d768d853bcc260020e68d534049b075800839d76d9534048760020e75dba68d53309800839d767d533f4c260020e75da35e90125580083a0168d013084c60020e75da358953405800839d754d263082c60020e75dcb404c213d800839d768d53404c26
  | 6, 2, 4 => 0x20e75da354d012bd800839d768d53404bf60020e77da354cc2171800839a354d2b3081d60020e75d9f54d012f9800839d768d0126c7360020e75da361501309800839d768d53470c260020e75d534049b0b1800839ee741a354d0160020e6d9534049b075800839a354d011d01d60020e7e1a354d293ad800839d768d013080e60020e81d9154d01309800839d868d53404c26
  | 6, 2, 5 => 0x20e79da354d0126d800839d76f153404c260020e75d534acc20b180089e0e75d5326c616001d768d6f404c2029800839e864553404c260020e75da357901309800839d768d53404a060020e75dcb4d10130980083a0864501308456001d768d53404d0029800839d768d56404c260020e75da35c953405800839d768d53404a660020e75da3531012ed800839d754d011d02c6
  | 6, 2, 6 => 0x20e75da3404c2105800839d768d72404da60020e74da354d011f180087a0e75da3504c260020e75da34e90126d800839d768d50404c260020e75d53404cf0b1800839d769153404c260020e75da354ca5185800839d768d534047e60020e75da354cc2145800839d768d53404b56001d768d0130845029800839d76b9534049b60020e75da354d2626d80083a0168d3d4047c6
  | 6, 2, 7 => 0x20e75da354d2326d800839d768d534047d60020e75da3404c2119800839d770153388c260020e81953404c207580068d534047c0740a60020e75da354cfa1f1800839d768d84404c260020e75da354d19405800839d765553404c260020e404c21142c075800839d768d534045260020e75dc1388c211580083953404d00b01d60020e75db654d2626d800839d768d53445016
  | 6, 2, 8 => 0x21975d53404b40b1800839ee54d012ac2c60020e75dab54d011d1800839d768d534047860020e75da35bd0121d80089a0e75d534049b60020e75da3438c2115800839d768cef308456001d754d011f02c029800839d768d6e4049b60020e75da354d2b26d800839d768d4f3086160020e75d53388c2089a23839d7645534049b70021968d53404b407580088dd768d454047c6
  | 6, 2, 9 => 0x1d754d0126c0a02180089dd7669534047c60020e7b1d768d53405a0e75dd268d534049b70020e7f5d768cc218580075da354d012700a60020e68d6f4049b0758007e1a354ceb3080a60020e75da354cfc309800839d768d01308456839d768d89368c21b5c00839d768d6f404c260020e75da354cf0309800839d768d0121c4560020e74da354d012ed800839d768d53404d06
  | 6, 2, 10 => 0x20e75da36251a369800899ce68d53404c260022b739a353d01309800839d75bd0126c2c60020e75da354d2d309800839ea68d534041d60020e801a34f501309a0e745a364553404c270020e75da354cfa2ed80083da354d013081b60020e75da354ce82a180075da3505013080a60020e75da3441011f1800839d768d6754d0160020e68d0126c45075800879a354cf33081d6
  | 6, 2, 11 => 0x20e68d533a0c2075800839d768d724044560020e75da35b50126d800839f875da354d2960020e75da354cc205980075da354d013140a60020e75da3521011f1800839ea75d534042c60020e769d754d01309800839d768d4c3086160020e68d534047c07580083a0675d534049b60020e75da3404c211d800839d74049b1142c60020c75da354d01309800879d754cf33082c6
  | 6, 2, 12 => 0x219839d765553405800839d768d012d44560022775d9a54d012ed800839d754d013082960020e75d9554d3140580083a0168d834f4c260020e75da354d012cd800839d768d533d0c260020e75da34989b115800839d768d534550160020e75da354cbe185800839d754d011f02c60022b7f5ce68d01309800839d754d0126c7460020e75da35bd2626d800839d768d3a388c26
  | 6, 2, 13 => 0x20e68d53404bb075800839d768d41404c260020e75da354d261f18008adf4739a354cc260020e75d534049b021800879d768d533cc9b6001d768d53404a5029800839d768d534049c60020e7e1a354ceb309800839ee68d534acab6001d769553404c20218008adce68d533f4c260022775d534049b029800839d754ce83082c60020e75da354d012918008399f54d013081d6
  | 6, 2, 14 => 0x20e789d768d534c5800839d768d7c54cc260020e75d53404bb0b1800839f868d853acc260020e805a34f4c2185800839f168d3d404c260020e75da354d01051800839d770553388a560020e75daa54d01309800839d768d6f4c50160022b739a354d012f9800839d768d7a4510160020e75da354d01305800839d74d1013082160020e75da34e9011f1800839d765501308456
  | 6, 2, 15 => 0x20e75da3404d30e9800839d768d013084360020e68d5a404c205d800839d768d013404560020e75da3580c2185800839d768d533085b6001d768d4f404c2029800839d768d533a09b60020e75d9154c9b185800839d368d533086160020e75d534049b0a180075da3624da3080a60020e75da359101309800839d754d0b3082660020e75da354d01315800839d768d53404c06
  | 6, 3, 0 => 0x20e75d534049b091800839ee75da35bd0160020e75da35f901309800839e875da35bd0160022375da3514c2185800839d768d53404a56001fd75da3404c2029800839f575da354cc260020e75da354c9b1c1800839d768d534949b6001a354cc21841d029800839d768d80368c2600227839d754d0126d800839d767d534049b60020e75da3404c20fd800839d768d534ac7c6
  | 6, 3, 1 => 0x21d75da354cf3309800839d768d532a06160020e819ea75d53405800839d768d74404c260020e75da354cfe309800839a360d533081d60020e68d011f04507580075da354cfd3080a60020e75da354901309800839d768d8e404c2600227815d754d01309800839d768d53404816001d754cc21842c029800839d768d6f54d2660020e75da354d012c9800839d768d8f368c26
  | 6, 3, 2 => 0x20e75da354d0127d800839d768d343bcc260020e75da353d0130980083a0675d534047c60020e75da33d0c2115800839d768d89368c260020e7e1a360153309800839d760d533082c60022775d9a54cc2185800839a754d013081960020e75da354d293cd800839d74047c1142c60020e75d53404cd0b1800839d768d63404716001d768d4c404c20298007d1d768d533080a6
  | 6, 3, 3 => 0x20e75da354cc2181800839fd75da3404c260020e75da3504eb309800839d768d613085860020e68d533086107580075da354c9b1840a60020e68d534c490075800839d768d533086960020e7e1a33acc2115800839d768d7a3bcc260022275da351501309800839d768d5346c9b6001d768d5336cc2029800839f168d533acc260020e75da354d0930980075da354d012f80a6
  | 6, 3, 4 => 0x20168d3d404c2029800839a354d294041d60020e75da3624ef309800839d768d5345d0160020e75da354cf61f1800839d76e134404c260020e75da360d5326d800839d765153404c260020e75da354cfd309800879d768d533cc7c60020e75da3404950d9800859d768d534049b60020e75d53308610b1800839d768d534c4df60020e75d534c4900b1a0e75da354d01308247
  | 6, 3, 5 => 0x839d354d0126d400839d76b1534049b60020e7e1d768d85309800839d768d6f4990160020e75da34e501309800839d768d4c404c260020e7d1d768d53309800839d768d7a4c4da60020e75da354d01049800839d768d53354c260020e75d53428c20b1800839a35d5013081d60020e7b9a35c15340580075da354d063080660020e75da354d01215800899d766953404c26
  | 6, 3, 6 => 0x20e75db554d0126d8008adce54d013082c60020e75da354cdb309800839d768d3a30861600227839d74049b115800839d768d53404be60020e68d53404b1075800839d768d534c4ed60020e75d75404c20b1800839a354d1a4041d6001d7645534049b029800839d768d533ecc260020e75d534a5010b180089e0e75d6f4049b6001d368d53404c2029800839d768d5c404c26
  | 6, 3, 7 => 0x20e75da356501309800839d767d534047c60020e7e1a3504eb309800839d768d013083760020e68d35404c2075800865d768d534048060020e7f9d768d01309800839d754d012c42c60020e75da354c9b18580075da354cfa3080a60021775da354d012d1800839d754d1a4042c60020e75da3404a511580085dd768d534049960020e75da354ce81f1800809d768d53404c26
  | 6, 3, 8 => 0x20e805a34f50130980075da355d013080a60020e76d53404c20a1800839d768d533c8c260020e75dc654d01309800839d768d7a4fd0160020e75da354d01321800839d76d95326c61600225839d768cda309800839d768d531d06160020e805a34f4ef309800839d768d5339cc26001d768d53414c2029800839d768d5344c6e60020e75da354cc218d800839d768d53459016
  | 6, 3, 9 => 0x20e75da354d26265800839d7645534049b60020e7399154d0126d800839d368d53404c260020e75da354cd426d8007e5d768d53404c260022b739a354d0126d800839de75da354cc260020e75da355101309800839d768d01348c2600223839d768cef309800839d768d0127c4560020e75da3404c2061800839d768d7a4049460020e75da35d50126d80075da354d012a00a6
  | 6, 3, 10 => 0x20e75cc2184450b1800839d768d53400c26001a354d013081d029800839d768d533e8c260020e75da354ce93098008399154d013080b60020e75d53340610b1800839d768d754acc260020e75da354d01279a0e75da354d013402470020e75da354d0130d800839a3308611141d60020e75da354c9b14d800839d768d53498b460020e75da358101309800849d768d533085e6
  | 6, 3, 11 => 0x20e75da354d05309800839d768cfd3084560020e75d53404c2031800839d768d7f368c260020e75da3404c216580083a0675d533086160022375da35150130980075da354c7c1840a6839d268d9154d01309c0083a0168d724f5016
  | 7, 0, 0 => 0x20e75da354d0126c8d70020e75da3625533086170020e75da354d011f07970020e75dc968d53404c270020e805a354d013081d70020e68d53404c20740a700213839d768d53404c270020e75dce68d533086170020e75da34f5013084570020e75da354d013084970020e75db668d533086170000075d53404c20b00a60020e75da354d37404c270020e75da354cf3388c27001d768d53404eb3080a700219839d768d534047c7
  | 7, 0, 1 => 0x20e75d53404c20b02570020e75dc168d534049b70020e75dcb68d013084570020e75da364553404c270020e739a364553404c270020e805d754d013082c70020e75d53404c20b00a70020e75da354d013084270020e75da3669534047c70000089dd766953404c260020e75da354d134047c700223839d768d45404c270020e75dc168d3a404c270020e75da354d013085570020e75da3404c21f045700000839d768d53404a86
  | 7, 0, 2 => 0x20e75da3404c2254457001d768d53404c202807700227839d766953404c270020e68d53404e23081d70020e75da35e953404b470020e75da354d41404c2700000839a354d013081d60000075da354d0126c0a60022b75dce68d53404c270020e77dd768d533086170020e75da354d013084070021c839d768d53404c270020e7b9d768d534047c70020e75da3404d33084570020e75da354d2f404c270020e75da354d013cc7c7
  | 7, 0, 3 => 0x20e7e1d768d533086170020e75da354d013082170020e75da354d013089770020e75d53404e23082c700217839d768d53404c270020e789d768d53404c270020e75db068d53404c27001d768d53404c22d00a70020e68d53404c2074157001d7695a354d013080a700000839d754d013082c60020e75da365953404c270020e75da354d49404c270020e75da354d013acc2700000839d768d531f06160020e75da354d31308907
  | 7, 0, 4 => 0x839d768d3a404c26001d768d534d1013080a70020e68d53515013081d700000839d768d53498c260020e75da3615013acc270020e75da354d29404c270020e75da354d013a8c2700223839d768d533086170020e75dd068d53404c270020e821d768d533086170020e75da3404c21143c70020e805d768d534049b70020e75da354d0126c0a70020e75da354d21404c270020e75da354d01324c270020e75da354d01308927
  | 7, 0, 5 => 0x20e821d764553404c270022c839d768d53404c2700000839d768d534047460020e75da354d013087770020e75da354d013080770020e75da354d013084f70020e75da358d53404c270020e75da354d013889b700000839d768d534049b60020e75d53515013082c70020e75da354d01308b17001d768d7a54d013080a70020e75da354d1a404c270020e75da364153404c270020e821a364553404c27839d768d53404c21f0618
  | 7, 0, 6 => 0x20e75da362553368c270020e75da354d14404c270020e68d53404c20b01d700000839d768d534acc26001d7739a354d013080a70021e839f875da354cc2700222839d768d53404c270020e75dc168d53388c270020e75da354d01308b470020e821d768d53404b170020e75da568d53404c270020e7e1a354d013acc270020e75da354d01308997001d76d9a354d013080a70022b839d768d534047c700000839d76d9534049b6
  | 7, 0, 7 => 0x20e75da354d454049b70020e815d768d53404c270020e75d53404c20b01d70020e835d768d53404c270020e68d53404c22401d70022b839d767d53404c2700219839d768d533086170020e75da354d313086170020e75da3645013084570020e68d53404c22ac1d70020e75da768d53404c270020e75da354d4f404c270020e75da3404c21144270020e75dc568d53404c270020e75db268d53404c27001d768d8954d013080a7
  | 7, 0, 8 => 0x20e75da35e953404c2700000839d754d013402c60020e75dc168d534047c70020e75da354d0137cc270020e75d53404c22402c70020e75da968d53404c270020e7f5d768d53404c270020e75da358553404c270020e75dad68d53404c270020f839d768d53404c2700000839a3404c21141d60020e75da360153404c270020e75d53404c22ac2c70020e75da354d34404c270020e75da3404c21144070020e75dd268d53404c27
  | 7, 0, 9 => 0x865d768d53404b460020e75da354cf330861700000839ee68d53404ab60020e75da35e901368c270020e75da354d01394c270020e75db668d53404c270020e75da361d53404c270000083a0675d53404c260000075da354d011f00a60020e75da34d101368c270020e75da36695330861700000839d7404c21142c60020e75da3404eb3084570020e75da363d53404c270020e75da354d1d404c270020e75da354d013088e7
  | 7, 0, 10 => 0x20e75da354d011f00a70020e75da354d1f404c270020e75da354d012ac9b70020e75da362553404c270020875da354d013080a70020e75da354d013b4c270020e75da354d0126c1d70020e75da868d53404c270020e75db868d53404c270020e75da354d013086e70020e75da354d0126c2c70020e7b9d768d53308617001f875da354d013080a70020e75dce68d53404c270020e75da354d4c404c2700227839d768d4c404c27
  | 7, 0, 11 => 0x20e75da354d01384c270020e75da354d2b308ab70020e75dcb68d7a404c270020e75d9a64553404c270020e75da362501368c2700000839d768d0126c45600000879d768d533ccc260020e75dbe68d53404c2700219839d768d53404b4700000839d768d6f4049b60020e75da354d31404b470020e75da362153404c270020e75dcb68d34404c270020e75da354d0126c9070020e805d768d534047c70022375da354d013080a7
  | 7, 0, 12 => 0x20e75da354d013887c70020e75da35e9013089570020e75da365553404c270020e75da354d0130850700212839d768d5330861700000839d768d534047c600215839d768d53404c270020e68d53404c21841d70020e75d53404c20b02770020e75da3404c22d04570020e75da354d013088770020e75da354d013e0c270022e839d768d53404c270020e77dd768d53404c270020e68d53404c20741b700000839ea75da354d016
  | 7, 0, 13 => 0x20e75da354d31368c270020e75d53404c226c2c70020e75da366153404c270020e75da354d013f4c270020e821d768d53404c270020e75da354d08404c270020e75da354d0130871700227839d368d53404c270020e75d53404c21842c70020e75da35e9534c50170020e7e1d768d53404c2700000839d768d533a0c260021a839d768d53404c270020e68d53404c226c1d70021e839d768d533ccc270020e805a354d3d404c27
  | 7, 0, 14 => 0x87a0e75da364553404c280020e75da35c953404c270020e75da354d013082a70020e75da354d013082070020e75da35e90130845700228839d768d53404c2700227839d768d533e8c270020e7d1d768d53404c270022b839d768d533086170020e75da354d013080070021975da354d013080a700223839d768d53404c270020e75da34d101308457001d768d534c5013080a70020e75da354d0126c98700000839d767d53404c26
  | 7, 0, 15 => 0x21e839a354d013081d7001d768d9a54d013080a70020e75db668d013084570020e75dbb68d53404c2700225839d768d53404c270020e75da354d263089b700223839d768d01368c270020e75da354d013088c70020e75da354d013081370022375da354d45404c270020e75da354d454047c700000839d768d53404bb60020e801d768d53404c270020e75db368d53404c270020e75da359953404c270020e75dc268d53404c27
  | 7, 1, 0 => 0x20e75da354d011f02c7001d768d53404c20280670020e7b5d768d53404c270020e75dc168d53308617001ee75da354d013080a70021e839d754d013082c70020e75db468d53404c270020e75da354d3f404c270020e75da354d013080170020e75da3625013084570020e75dbf68d53404c270020e75da868d01308457001d768d53404f33080a70020e75dce68d013084570020e7b9d768d7a54d0170020e75da354d0126c617
  | 7, 1, 1 => 0x839d768d011f04560020e75da354d013087970020e81dd768d53404c270020e75da354d01340c270020e75da354d012407c70020e75da354cc21845e700227839a354d013081d70020e75da354d013c4c270020e75da354d013081770020e75da354d012ac7c70020e75d53404c20b028700219839d768d53404c270020e75da354d011f01d70020e75da354d31404c270000075da354cc21840a60020e75da354d01308947
  | 7, 1, 2 => 0x20e75da354d013082670020e75dcb68d53404a870020e7e1d768d533acc270020e7e1d768d013084570020e75da354d013e8c270022f839d768d53404c270020e75da366953404c270021e839d768d534049b70020e805d768d533086170020e68d53404da3081d70020e75da354d13404c270020e7c5d768d53404c270020e75da354cc21840a700000839d768d8354cc260020e75da35fd53404c2700227839d754d013082c7
  | 7, 1, 3 => 0x839d768d534c49060020e75dab68d534047c70020e76dd754d013082c70020e75d534f5013082c70020e68d53404c21f01d700223839d768d013084570020e75da354d013080670020e75da35c153404c270020e7b9d768d53404c270020e7a5d768d53404c2700211839d768d53404c270020e7a1d768d53404c270020e75d53404da3082c70020e821d768d013084570020e75da354d013ccc270020e68d534f5013081d7
  | 7, 1, 4 => 0x20e68d53404c22541d70020e75da354d013086d70020e68d5a54d013081d70020e75dcb54d013082c70020e7e9d768d53404c270020e75da354d013083a700227839d768d534049b70020e78dd768d53404c270020e75d53404c21f02c70022b75da354d013080a70020e75da354ce23086170020e72da354d013081d70020e825d768d53404c270020e75da354cc21845a700000839d768d533086160020e75da354d3a404c27
  | 7, 1, 5 => 0x839d768d53404b16001d7705a354d013080a70020e7e1d768d41404c270020e75da354d4530861700000839d768d534690160020e75da354d011f06170020e75d53404c22542c7001d768d53419013080a70020e75da354d3d4049b7000008adce68d53404c2600212839d768d53404c2700000839d768d75404c260020e75da354d013689b700000839d768d534a50160020e75da354d013086b70020e75d5d54d013082c7
  | 7, 1, 6 => 0x20e7b9d768d534c50170020e75da354d26404c270020e75da354d0135cc270022b839d768d53404c270022b839ce68d53404c270020e75dcb68d534049b70020e75da354d011f07470020e7b9d765553404c270020e68d53404c21141d70020e75d5342d013082c700219839d768d013084570021d839d768d53404c2700210839d768d53404c270020e75da354d0126c7c70020e75da34c5013084570020e75da354d013088f7
  | 7, 1, 7 => 0x20175da354d013080a70020e75da354d013086570020e75da354d01308a570020e75da354d0126c9570020e75dca68d53404c270020e75da354cc21842c70020e75da35f553404c270020e785d768d534047c700218839d768d53404c270020e75da3669013084570020e75da354d013083670021f839d768d53404c2700227839d754d013089b700219839ee75da354d0170020e75da354d01380c270020e75d53404c21142c7
  | 7, 1, 8 => 0x20e75da354d013089370020e75da354d06404c270020e75da354cc22406170021e839d768d534047c70020e7f5d7739a3404c270020e7b9d768d01308457839d76d9a354d013082480020e75da354d0130819700211839d768d013084570020e75da354cc22ac6170020e75da35e553404c270020e75da354d013088d70020e75da354cf33acc270020e75da3404f33084570020e75da354d01308aa70020e75da354cc21841d7
  | 7, 1, 9 => 0x20e75da35d501308ab70020e775d768d53404c270020e75dc868d53404c270020e7d1d7739a354cc270020e75da354ce2368c270000075da354d013080a60020e75da3404c21143a70020e75da354d0126c457839d768d8954d013083380020e75da354d2b404c270020e75da35bd534049b70000083a0864553404c260020e68d9154d013081d70020e7e1d768d8954cc2700000839d768cc21844560020e75dc168d53404c27
  | 7, 1, 10 => 0x83953404c20b01d60020e75da354d013080470020e68d53404eb3081d70020e75dbd68d53404c2700000839d770553388c2600227839d768d534047c70020e805d768d533bcc27001d768d53404c2028057839d7739a354d013087c80020e75da354d013085e70020e75da354d013088b70020e75d9154d013082c7001d975da354d013080a70020e811d768d53404c270020e75da354d013084c7001d768d53404e23080a7
  | 7, 1, 11 => 0x20e75da354cd630861700000839d768d534048760020e75da3645534049b70020e75da354d3d4047c70020e75da354d3c404c27001d768d53515013080a700000839d768d533bcc260020e75da354d012d0ab70020e75da354d013687c70020e75d53404eb3082c70020e68d53404c93081d70020e75da354d33404c270020e75da354d013082570020e805d768d53404c270020e75da354d013082f70020e75da354d013080a7
  | 7, 1, 12 => 0x20e75dcb68d534047c70020e75da354d013080570020e75dcd68d53404c270020e75dd368d53404c2700000839a354d0126c1d60020e765d768d53404c270020e75da354d01308be70020e75da354d013083270020e7c9d768d53404c270020e75da354d01388c2700000839d768d7a40495600227839d768d53404bb70020e75da354d013085a700000839d768d53404c260020e805d768d3d404c270022b839d768d01308457
  | 7, 1, 13 => 0x20e75da354d0126c927001d768d53404c20740a70020e75da367953404c2700217839d768d534049b70020e75dcb68d533a0c270020e68d53404c22d01d700000839d768d85404c260020e75da367553404c27001d768d53404c20b00a700000839d754d0126c2c60020e75dc768d53404c270020e75da354d01364c270020e75da354d013ac9b70021e75da354d013ccc270020e75da354cc226c6170020e75da354d01308157
  | 7, 1, 14 => 0x75da3404c21140a600000839d768d534989b60020e75da3625533ccc270022775da366953404c270020e75dc068d53404c270020e75da354d45404c2700000839d772d34404c260020e69da354d013081d7001d768d53404c22400a70020e82dd768d53404c270020e75d53404c22d02c700000839d768d7254d0160020e75dc168d013084570020e80dd768d53404c270020e75da354d012547c7001d768d53404c22ac0a7
  | 7, 1, 15 => 0x20e75d534d1013082c70020e75da354d013dcc270020e75da354d011f04570021e839d768d533086170020e75da35a953404c270020e68d7a54d013081d70020e75d9154d013089b70020e75da35ed53404c270020f839a354d013081d70020e7e1d768d534c4c270020e75da354d013082270020e7f1d768d53404c270020e75db968d53404c270020e68d534d1013081d70020e75da354d013a0c270020e775d768d01308457
  | 7, 2, 0 => 0x20e68d8954d013081d70020e75da354d01308ab70020e75dcc68d53404c270020e75da354d013081170020e75da354d013081d70020e739a354d013081d70020e75da354d012d09b70020e75da354d0f404c270020e75da354d013082c70020e6d9a354d013081d70020e75da354d0126c9970020e75d7a54d013082c70020e805d768d013084570020e75da3404c21140a70020e75da35153d404c2700000839d765553404c26
  | 7, 2, 1 => 0x20e75da35e9534049b70020e75da3645534047c70020e75da354d344049b70020e75da3404e23084570020e75d8954d013082c70020e75da354d01308a8700000839d768d013084560020e75dae68d53404c2700227839d768d5330861700213839d768d534047c700000839d768d6f404c260020e75dce54d013082c700000839d768d53404d060020e75da354d013089070020e75da360d534f4c270020e75db654d013082c7
  | 7, 2, 2 => 0x88e0e75da364553404c280020e75dce68d534049b7839d768d53404da3086d80020e75da354cc21f06170020e75da354d30404c270020e75dab68d53404c270020e75db668d534049b70020e75da354d32404c27001d768d53404c226c0a70020e75da35d553404c2700000839a354d011f01d60020e75da354d3d308617839ee75da354d013087c8001d768d53404c21840a70020e75da354cda30861700221839d768d53404c27
  | 7, 2, 3 => 0x20e75da354d013080b70020e75dcb68d533086170020e75da354d013080270020e75da354d01308ad70020e75dc168d53404a570020e821a354d013081d70020e75da3625534049b70020e68d53421013081d70020e75da354d0130898700226839d768d53404c270022b839d768d4f404c270020e75da3515013084570020e75da360d53404c2700000839d754d011f02c60020e75da354d013ac7c70020e7e1a354d013081d7
  | 7, 2, 4 => 0x20e75da354cc22546170020e68d53404c207413700000839d768d41404c2600223839d754d013082c70020e7ddd768d53404c270020e75da354d013081b7001d768d53404c20280870020e75da354d01358c270020e75da354d313ccc270020e75da354d013082770020e821d754d013082c700000839f868d533acc260020e75da354d1a404da700223839a354d013081d70020e7e1d754d013082c70020e7cdd768d53404c27
  | 7, 2, 5 => 0x20e75da354d013089b70020e819d768d53404c270020e75da343d013084570020e75da3404c21142c70022b839d768d533f4c270020e75da354d0126c8770020e75d53404c20b02a7001d768d53404c73080a700229839d768d53404c270020e75da354d013086170020e75da354d314049070021e75da354d013080a70020e75da354cc21845870020e75da354cc21845c70020e75da354d013402c70021e839d768d53368c27
  | 7, 2, 6 => 0x20e821d768d534049b70022b839d768d53404be70020e75da354cc21844570020e75da354d012d07c7001d768d53404c20280970020e75db654d013089b70020e75da354d013087470020e75da3404c22404570020e75da354d011f07770020e7e1d768d534049b70020e75da35a153404c270020e75da367153404c270020e75da3404c22ac4570020e75da358d534047c700214839d768d53404c270020e75da3404c21141d7
  | 7, 2, 7 => 0x219839d754d013082c70020e75da35e153404c270020e75d534c5013082c70020e75da354d0130808700000839d768d53404a560020e68d53404c20741770020e75da354d2e404c270020e785d768d53404c2700219839a354d013081d70020e7b9d768d53404ab700223839d768d534049b70020e68d534c5013081d70022775da354d013080a70000089e0e75d534049b60020e75da354d013086870020e819d773953404c27
  | 7, 2, 8 => 0x20e75da354d01308b8700000839d768d89368c260020e805d768d7a404c270020e75da354cc21845570020e75da354d013083e7001d768d534f5013080a70020e805d768d34404c270020e75d53404d03082c70020e68d9a54d013081d70020e75da35e9534047c70020e75da354d013080f70020e75da354d0131cc2700224839d768d53404c270021e839d768d53404c27001d768d53404da3080a70020e75da354d344047c7
  | 7, 2, 9 => 0x20e75da354d013080370020e75dd168d53404c270020e75dce68d534047c70021975da354d01308b470020e75d53404c20b02670020e7b9a354d01308ab70020e75da354d013080970020e75db668d534047c70020e7b9a354d013081d700000839d768d4f404c260020e75da3645533086170020e75d9a54d013082c7001d768d53404c21f00a70020e75da354d013082870020e7a9d7739a354d0170020e68d53404f33081d7
  | 7, 2, 10 => 0x20e75da354d0130824700000839fd75da3404c260020e75da35e95340495700219839d768d534049b70020e75da3625534047c70020e75da354d013088070020e7b9d754d013082c70020e75da354d27404c2700227839d768d53404c2700000839a354cc21841d60020e75da354d314049b70020e75da367d53404c27001d772da354d013080a70020e75da354d011f06e70020e75d53404f33082c70020e75da354d01308837
  | 7, 2, 11 => 0x20e75da3669534049b70020e75da354d43404c270020e75da361553404c270020e75da3404c226c45700000839d768d533f4c260020e75da354d01368c270020e75da354d013083370020e7e1d768d53388c27001d768d53404c22540a70020e75da35bd013089b700000839d754cc21842c60020e75dc168d534c4c270020e75da354ceb3086170020e75da3404c2184457001d768d5854d013080a70020e805d768d89404c27
  | 7, 2, 12 => 0x839d768d53404be60020e75da351534404c270020e7b9d768d534049b70020e7a1d768d534049b70020e75dcb54d34404c270020e75da354d013087c70020e75dc154d01388c270020e75da354d29404eb70020e75da354d01360c270020e75da354d013cc9b700000839d768d4c404c2600000839f475da354cc260020e75da361953404c270020e76dd768d53404c270020e7a9d768d53404c270020e75da354d3d404c27
  | 7, 2, 13 => 0x20e75da35c9534f50170020e75da354d013bcc2700210839d754d013082c70022b839a354d013081d70020e75da357553404c270020e75da354d0134cc270020e821d768d534047c70020e7edd768d53404c270020e75da354d011f071700000839d768d5326c6160020e75dcb68d53404c270020e75da35e945404c270020e7e1d768d534047c7001d768d53404c21140a70020e75da354d4a404c270020e75da34f501368c27
  | 7, 2, 14 => 0x20e75da362545404c270020e75da354d01308bb70020e75da354d013085870020e75da354d013085c70020e75da3404c21143e70022b839d754d013082c70022383a0175da3404c270020e75da354d013089570022a839d768d53404c270020e75da354cc22d06170020e75da356153404c270020e75da356953404c270020e75da354d01308ae70021e839d768d013084570020e75da354d0130889700223839d768d534047c7
  | 7, 2, 15 => 0x20e75dc368d53404c270020e75da354d343086170020e705a354d013081d70020e75da35bd53404c27001d768d9154d013080a70020e75da354d01308b9700000839d7645534049b600000839d368d53404c260020e75da354d013083c70022d839d768d53404c270020e75dac68d53404c270020e75da35dd53404c270020e68d53404c20741970020e75da354d0b404c270022783a0875d53404c270000083a0168d3d404c26
  | 7, 3, 0 => 0x20e75da354ceb368c270020e75da3404da3084570020e75da354d314047c70000088dd768d45404c26839d768d53404c21f02c80022b839d768d534049b70020e75dc154d013082c70000068d53404c20740a600000839d768d533e8c260020e75da35e9533086170020e75da354d013080d70020e75da968d533086170020e75da3585533086170020e75db568d53404c270020e75da354d0130845700227839d768d01308457
  | 7, 3, 1 => 0x20e75da354d264049b7
  | 8, 0, 0 => 0x839d768d534c501309e23839d768d53404c2783a0875da354d01309e0e7e1d768d53404c270020e75da354d011f1a0e75da362553404c27839d7739a354d01309e0e75db668d53404c27839d768d7a54d01309e0e75da354d34404c27839d768d53404c22d1c00839d768d534049b60020e75d53404c20b1a0e75da354d013acc270020e68d53404c2075a0e75da364553404c27
  | 8, 0, 1 => 0x839d768d53404c22ade0e75da354d013081d7839d768d53404c20b1e0e75da354d45404c27839d768d53404e2309c00839d768d53404c2683a0175da354d01309e0e75da354d013080a7001d768d53404c2029a0e75dc168d53404c278ae0e75da354d01309c00839d768d53308616839ee75da354d01309e0e75da354d013ccc27839d768d9a54d01309e19839d768d53404c27
  | 8, 0, 2 => 0x839d768d53404c2115e0e75da354d01308957839d772da354d01309e0e75da354d013087c7839d768d534f501309e0e75da354d01368c2789e0e75da354d01309e1e839d768d53404c27839d768d53404c226de0e75da354d013086170020e75da3404c2115a0e75da354d01308907
  | 9, 0, 0 => 0x839d768d53404c26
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
  | 0, 0 => 0x7f80fe0c000001e1e3c730000006666cdb800001e6664c9100000787870e3000001e01fc07c0000007fff000c0000000003fff
  | 0, 1 => 0xe3f83800000e307c1ffe01fc07c1f07f8000001f003ffe1fffc00300fff80000000c00001ffffffff000007ffff000000001e0003ffc
  | 0, 2 => 0xe0f8000000fe0c701f01e1e3c731c07c00000f1cc039cc1999b36e00e7300000cdbbfc633e6664c91ff18c8000032478fe0fe1e1c38c
  | 0, 3 => 0xffffffffff0003ffffe1ffffffffffff80000ffffffffe00003ffcfffff800000003fc001e0003ffcff00000000fff383e001fe03f83
  | 0, 4 => 0xf8007f80000c001f01e1e000300e7306666000800632066640010018c80000000003e0e01e1c0000007f8007f0003fffffffffffff
  | 0, 5 => 0xfffffffffffc03fffe0003ffc00fff87ffffffc03ffe1fffc00300fff87fff000003ffe0000000000e7307fff0008000001fffc000
  | 0, 6 => 0x1f07ff801901f07c033e0064010e3f83f80070e307c1ffe001c07c03003f80070033ffffe1fffffffff00007ffffff3ffffe1fffcc93
  | 0, 7 => 0x1f07c7807801f07c001e000007c1c07c00078f1cc701f0001e007000e7300066cdb8001cc0019806c1f07ff807f0043fc633e0064c91
  | 0, 8 => 0x1f07ffffff01fc7c1ffe01fffff1f07ff807f01f07c1ffe01fc0001f07ff800001f07c1fe000000001c07c7807f01c000001e01fc000
  | 0, 9 => 0x1fffffffff01fc7fe01ffe0007f1fffff87ff01f3fffffe01fffffe0f807807ffe0ffffffe01fc3fc1f07fffffffffc7c1fe1fe03f83
  | 0, 10 => 0xe73006660db0039cc0181b36e00e03006060c33fc633e0664090e3f83f87870203fc633e0604c91e3f83f81810e338c603e0604080
  | 0, 11 => 0xe3f83f80000e338fe0e00000000e0f80787870e0000001e1e1c000e3f80787800e338c001e000038ce0f8000780fe0f83e0001e00380
  | 0, 12 => 0x1c07c78787f1cffffffe1e1c3fce3f83fffffffff8fe0e1e1e3c73e3f83fffff0e3f8fe0fe1e1ffffe3f83f87870e338fe0fe1e1c000
  | 0, 13 => 0x1c07c01818f1cc7003006060c11ffffff87ff0ff3f3ff001fe03f0e3ffffffff0e3f8c1f1fe1e038fe3ffff87ff0e33fffffe1e1ffff
  | 0, 14 => 0x799990003fc601e6600c91ff00c798183247fc001e0000c90e0f8007f80320f83e0006603f83e0180019803204701f01e1e0c13
  | 0, 15 => 0xff18c86666cdbbfc633ffffcc93ff18cf9999fffffc633e6664c91ff18cf99990003fc633e0000c90ff18c800000003fc001e6664c90
  | 1, 0 => 0xffffffffff324fff9cdf9998c92fff8ff9f9f3247fc7ffe67fcc91ffffff9999fffc039cde666736effffff9999324ffc633ffffffff
  | 1, 1 => 0x7000000000000000181800000000000000c1800000018003002fff8ff9f9f3e747383c07878f1dff1fff99ff33f7807cc06798ced
  | 1, 2 => 0xe7006660cd887f833f986731200e0006600cc080380000000000000000660000000000000003300e31f0fe1e1c388001c018183062
  | 1, 3 => 0x7300066cdb0039cc0000336e0000078000fff0000001999b36e0000000000cdb00000000000000000000000000000000000000000
  | 1, 4 => 0xe0000000cdb0000001980336c0007006060cdb8001c00000336c0000006060cdb0000001800336e0018c81999cdb40380c0181b36c
  | 1, 5 => 0xcdb0038001999b3020007006666c18bfc63219998c9100000066660000000000000000000e7006660cdb8038001980336e
  | 1, 6 => 0xe73799993244039cc0181830c00e730006601b0039cc0000000000e0006666cdb8001c01999b36e0000006666cdb00000019998000
  | 1, 7 => 0xe7306666c188039cc1999800000e7306600cdb8039cc1818336e00e7300000cdb0039cc0000000000e7306600cc08039cc18183062
  | 1, 8 => 0xe737fffffffc039cc1ff9bfef00e7307e7efdfc039cc1ffff36f00e7306666fffc039cc1999b36e00e7306666cdb0039cc1999b302
  | 1, 9 => 0xfff86666cdb8039cc1ffff36e00ff307fe6cdbc039fc1f9fb36f00ff3867e7cdb8039fe199ff36efffff86666fffc03ffe1999b36f
  | 1, 10 => 0xf0038ffcff9f9f3eee3f83fe7e70e338fe0fe1e1f3ec1fe7ffe67fcdf87c1fff99fc07c1f07ff807fcdf003ffe1ffff36f
  | 1, 11 => 0x7007860f18c700301e063c1303003ff807f03c000001fe03f830000007878f1cc000001e003c0300000000000000000001e000000
  | 1, 12 => 0x1c00000000f1c0000001e003c031c07006060f1c873e0e01e1fc701c07c00000f1cc7000000003c701c0000000000000000000000000
  | 1, 13 => 0x7878f00c000001e1e00000007007878c18b8fe0e1e1e038c0000007878000000000000000001c07007860f1cc700001e003c73
  | 1, 14 => 0x1c07c06060c188701f006060c111c07c787870e30701f0001e00701c07c000000000700001e1e3c731c00007878f1c0001c01e1e3c63
  | 1, 15 => 0x1c07c07878f00c701f01e1e30621c07c078780000701f01e003c731c07c06060f1c8701f000003c701c07c000000000701f01e003c03
  | 2, 0 => 0x1f07f87878f1fc701f1ffffffff1c07c07ff8ffcc701f01f9fbf7f1c07c07ffff1cc701f01e1e3fff1c07c07878f1cc701f01e1e3c70
  | 2, 1 => 0x1f07fff87ff1fc7c1fe1e1e3c731f07fff87f01f0701fc1e1fbc7f1cfff87ffff1cc701f01ffffc731c07f8787ff1cfffffe1e1e3fff
  | 2, 2 => 0x7800fdbc039cc1999bf6e0000000000fdb0038001f803f03ff1fcff9f9f3cffc633fe7e4c91ff18cff999f24f806001e603c83
  | 2, 3 => 0x1c00000000fdf0000000000336c1ce7c07e78fdcc701f01f9e3c731c07c07878fdcc039cc1f99bf6f00e7306666cdb8039cc1f99b36e
  | 2, 4 => 0x7e7e0000701f01e1e3f7f1c07c07878f1cc000001e1e3f6f1c07c07878f1cc000001e1e336c1ce7306666fdf8039cc1999b36e
  | 2, 5 => 0x1ce7f06666cdb8739fc000000001c07c07e7efdfc039cc1f9fbf6f1c07c07e7ef1cc701f01e1e3c7300e7307e7ecdb8039cc1999b36e
  | 2, 6 => 0xe0e0006600fe0b801fe001fff80e0f8000000fe0f8000000003f80e000000000000000000000000001ce7f07e7efdfc739fc1e1e3c73
  | 2, 7 => 0xe0007f80cc087c1fe1fe0007c0000007f8000000000000000000e0e0007e00fe0f800001e003f83e000000000fe00000001e003c03
  | 2, 8 => 0xe0f80007800e0383e01e01fc07ce0f80000000003800001fe03f83e000007f80fe00038001fe03f030000007f80f00c000001fe00000
  | 2, 9 => 0xe0f8007f80000383e001e003f83e0f8006600fe0b83e0000003f80e0f8000000000383e001e003c03e0f8006600cc0b83e0006600c81
  | 2, 10 => 0xe0f8007ff8ffcf83e001ff9bfefe0f8007ffffe0f83e001fe03fffe0f8007f80fe0f83e001fe03f80e0f8007f80f00f83e001fe03302
  | 2, 11 => 0xe3f83fff870e3383e0c1fe1bf8fe0fff87ffffe0f83e001fffff83e0f8387f87fe0fffffe1fe03fffe3f8387f80fe3f83e01ffffffff
  | 2, 12 => 0xcdb383fc01ff83fe3e0f8007fe0fe0f83e001fe03fe3fff8cfff99fe4ffc633ffe64c91e3f83fff87fe3f8fe0e1fe03f83
  | 2, 13 => 0xe0f8007f80ffbf83e001fe03f83e0f8007f80fe0c000001fe03f6f0000007f80cdb3839cc1999bfee00e7306666cdbb8000000003fec
  | 2, 14 => 0xe0ff300000000383e001ff9bfefe0f8007fe6fe0f83e001fe03f8300e7307fe6fdbc039cc1ff9b36e00e7306666cdb8000001ff98000
  | 2, 15 => 0xfcf8007f80ffcf83e001fe03f83fc07c07878ffcc701f01e1e3c73fc00000000ffc383fcc1ff9bfefe0ff307f80fe0f83fcc1999b36e
  | 3, 0 => 0xfcffc07878f1cff3ff000000000e0f8007ff8fe0f83e001fe03f831c07c07ff8f1cc701f01e1e3c730000007ff8f00c000001ffe0000
  | 3, 1 => 0xfcfff07ffeffff83e001fffbf831c07c07ffef1cc039cc1fffb36efc00000000fff0000000000336cfcffc07ff8ffcff3ff01fe03f83
  | 3, 2 => 0x1c00078000fdf070001e0003c700000078000cdb000001e00000000000000000cdb003fffe0000003000007800000000000000000000
  | 3, 3 => 0xff000780000003fc00000003f80ff00000000f1c3fc0000000336cff00007fff000ffc00000000000e000078000ffb380001e0003f80
  | 3, 4 => 0xffffff8000fffffc633e0003ffdff0007fffffffffc001e0003fffff00078000fff3fc001e0003f80ff00078000f1c3fc001e000336c
  | 3, 5 => 0xe7306666cdb800001f9998000ffe007e600fffbfc1c1f8183ffeff18cf9999fff7fc633e0003ffcfff83f8787fff3fc1ffe01ffffc
  | 3, 6 => 0xff00078000fff3ff9cdf999bffeffe7378000fff3ff9cc1999b36effe73000000003fc001f999bffcff00078000fff0039cdf999b36e
  | 3, 7 => 0xff07c07878f1cffc1f000000000ff0007f878fff3fc001e0003ffc1c07c7f878f1cc701f01e1e3c73000007f8780003fc001fe003fff
  | 3, 8 => 0xff0007ff80fff3fc001e0003ffce0f807ff80fe0f83e001fe03f83000007ff800003ff9fdff9fbfffff07c7f878fffffc1f1e0003ffc
  | 3, 9 => 0xfffc0000000000000ffffc7fff8fffffffcdfff9bffffff807ff80ffffffe01e0003ffcfff8007f80fe0fffe0000000000
  | 3, 10 => 0x7ffff000000001ffe00000000007f878000000001f999800000000780000000000001fe00000000000787800000000019998000
  | 3, 11 => 0xe3f83fffff0e338fe0fe1e1c38c1f07ffffff01f07c1ffe01fc07c00ffffffff000c03ffe1fffc003000007fffffffc00001ffffc003
  | 3, 12 => 0x7ffff0000000001fe0336c0000007878cdb0000000000336c00e007ffffcc08001c1fffff062ff18cfffff3247fc633e6664c91
  | 3, 13 => 0x39cdfffff36e00e737ffff0000039cc1ff9b36e00e7307e7ecdb8039cc1999b36e00e7300000000000001fffff36c
  | 3, 14 => 0x1c07c7ffff0000701f01ffe3c731c07c07e7ef1cc701f01e1e3c731c07c00000000070001fffffc70000007fffff00c00001ffffc000
  | 3, 15 => 0xe0f8007ff8fe0f83e001ff9bf83e0f8007f80fe0f83e0000000000e00007fffffe00739fdffffff7f1ce7f000000000701f1fffffc73
  | 4, 0 => 0xff0007ffff0003fc001e0003ffcff000000000003f3ff1fffffff3e0ff37ffffffbf83fcc00000000e0f807fffffe0f83e01ffffc000
  | 4, 1 => 0xfffff80000ffffffffe00000000fff807ffffffffffe0000000000ff07c7fffffffffc1f000000000ffe737fffffffbfc001fffffffc
  | 4, 2 => 0xfffff80000cdb3ffffe00000000fffff86600cc0bffffe18183062ffffff99993247fffffe1e1c38cffffff807f01f3ffffe1fffc003
  | 4, 3 => 0xfffff87e7efdffffffe1e1e3c73fffff878780003ffffe00003c70fffff800000003ffffe1e003c03fffff86666cdbbffffe19998000
  | 4, 4 => 0xffffff8000fff3fffffe0000000fffff87ff8ffcfffffe1ff9bfeffffff87f80fe0fffffe1fe00000fffff80000fe03ffffe00000000
  | 4, 5 => 0xfffffffffffff3fffffffffff83fffffffffff1cfffffffffff36effffffffff0003fffffffe03ffffffffff878ffffffffff999bffe
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x22a805600000004a0a1430000000a222449000000c22204900000028282061000000600a8034000000000000000000000000000
  | 0, 1 => 0x2140100000082014084600a807c0502100000012000a50000000030029400000000c00000eaaa95b4000003aaaa56d000000eaaa95b4
  | 0, 2 => 0x6869400000a80d30ad04a0a3c734c2b400000a10c958c42888b36e2563100000892920210c2220c914808400000200485004a0a0838c
  | 0, 3 => 0x6d6b53aaaafffdb5ad400002a4b6d6b500000a92db5ad400002a4b6d6b500000a92db5084eaaabffc6d42100000a921a1a508aa03f83
  | 0, 4 => 0xb9405500000c00b701414000300a5204444000800632044440010018c8111100040240a014140000004a800550001b5ad4eaaabfff
  | 0, 5 => 0xbdebffff56dc02f7affffd5b700bde85555000c02f7a1555400300bde85555000c02f7a1555400300b5a8555500080252a15554000
  | 0, 6 => 0x17029d00190160480234006401023403c800708301c08f2001c04c03003c80070031b7ffe15556a4b6dd6b85555a92122f7a15554803
  | 0, 7 => 0x170695807a01f05c085600a807c5c2fc10078a1cc501a0401e0070256730806689b81418c2019806c1204ad005d00416823340064811
  | 0, 8 => 0x1706bd807f01f05c1af601fc07c1706bd807f01f05c1af601fc07c1706bd807f01f05c1af001540481606ad807f01d04812b601fc034
  | 0, 9 => 0x17bffdd57f01fc5eed5754a807f1796bd857f01f1fdbff601fea7f7a6ded807fa8dcdd1af601fc27c1706bfaaff57f05c1af8ab555c8
  | 0, 10 => 0x25c63086660db0978cc2181a34e21c03086060c3248423c066409082902e058502032861380604881a3501e01810a220840380604080
  | 0, 11 => 0xa3d03e87870e328f40f01414208a2d02e87870e120a40ba1e1c184a3d01687820e328d005a0a0838ce8f9420780ae0e8340081e00380
  | 0, 12 => 0xcebb6e8787a71e9f48fa1e1c3cca3d03fafaf5ef28f40f4b4b5638a3d03e87870e328f40fa1e1c38ca3d03e87870e328f40fa1e1c38c
  | 0, 13 => 0x5c2bc11818b14d6023046060c11b7d6bf87ff0ff2d35a0c1fe03f0a3fdfed7d70e3e8db75b4b4838fa3d4be87d70e33bfedfa1e1ebcf
  | 0, 14 => 0x92108f1999124368611c6620c91da08c71898324768001c2220c90c8b9425d80320fa1e5086602e83c818421980320560b7056160c13
  | 0, 15 => 0xda18ccb333649768633c6664c91da18cf1999324768633c6664c91da18cf1999324768633c6664c91da18cc1111200768423c6664c90
  | 1, 0 => 0xdabdef5ddd324f6a949d3330c92da98ef1d9d32476873bc6774c91ff7bdf1999bb6eddce7c66666dada39cf1999324f68633eeeeddb5
  | 1, 1 => 0x427004040810800100181810200402002020c1800084018003002fbd8ff9f9f3e75e723c67878f1ddf1eff99ff33f73479ca6798ced
  | 1, 2 => 0x24e7006660cd88cb8635986731220e1006600cc08838401100220200800066004400810000880330086370e61e1c388109c018183062
  | 1, 3 => 0x254630a266cdb0958c42888b36e254213aaaadff0950842888b36c254210a222cdb0950842888b36c254210000089200000028889124
  | 1, 4 => 0x25e310e622cdb8970843988b36c256710e262cdb8959c43898b36e254610e262cdb0958c43888b36e255ad8b333cdb49708c2989b36c
  | 1, 5 => 0x25c630e666cdb0839483999b32604a720e666c5992231839999925008420e6664490021081111000025e710e662cdb8978c43988b36e
  | 1, 6 => 0x25e7334ccc9b68979cc3191a34e25e730c46689b8979cc1111224a25e730e666cdb8979cc3999b36e25c630e666cdb09718c3999b36c
  | 1, 7 => 0x25e730e666cdb8979cc3999b36e25e730e666cdb8979cc3999b36e25e730e666cdb8979cc3999b36e25e7306644cd28979cc1919326a
  | 1, 8 => 0x25e733eeeedff8979ccbbb9b7ee25e731ee6eddf8979cc3999b36e25e730e666cdb8979cc3999b36e25e730e666cdb8979cc3999b36e
  | 1, 9 => 0x25fff8f777cdbc97dee3dddf36e25ff70f766cdbc97bfc3d9db36f25f738e767cdb8979ee399df36e6def70e666edbc97bdc3999b36f
  | 1, 10 => 0x4800002800f0029fdcfb9f9f3eea3d43ee7e74eb29f48fa9e9f3ec37e7bde67fcdf85e1af799fd17c3746bda27fcdf097ffe3dddf36f
  | 1, 11 => 0x4c2f407860f18d60a705e063c134b297cf807f03d20a509ea03d834829417828f0cd20a501e003c034829405000a00c000001e001400
  | 1, 12 => 0x5c2b417828f1cd60a505e0a3c335c27016868f1c97248a4b4b7c705c2b412828f1cd700804a0a3c705c02000000a100400004a0a1430
  | 1, 13 => 0x582dc17878f0cd60b705e1e3c331427817878d1c8c51245e1e1638100481787850c040120141400005c2f417868f1cd70ad05e0a3c73
  | 1, 14 => 0x5c2fc07070e18d70bf056162c535c2fc2d2d2a71d70bf0541e28735c2fc05050a10d70bf05e1e3c735c06817878f1c170bf05e1e3c73
  | 1, 15 => 0x5c2fc17878f1cd70bf05e1e3c735c2fc17878f1cd70bf05e1e3c735c2fc17878f1cd70bf05e1e3c735c2fc17878f1cd70bf01e143c43
  | 2, 0 => 0x5d2fd17878f1ed70bf0febebdf75c2fc37af8f7cd70bf07e9ebd775c2fc17878f1cd70bf05e1e3c735c2fc17878f1cd70bf05e1e3c73
  | 2, 1 => 0x5f2ffdf87ff1fd7cbff5e1f7c7b1706bdf87f51f174bfc7e1fbc7f5cbfe97d7df1cd72ffa5f5f7c735c2fe9787df1cdf5bf45e1e3e7b
  | 2, 2 => 0x6d6b50fa22fdbdb79cc3b99bf6e6d4210aa22fdb1a3a501f803f03de3fcf79f9f3cf68733de7e5cb1da39cf7999f24f20e509e603c83
  | 2, 3 => 0x7d4211aa2afdf0d50846a8ab77c7cefc17e78fdcd72bf05f9e3d737c6fc17a78fdcdb7bdc3f99bf6f6def70f666edbc979cc3f99b76e
  | 2, 4 => 0x1084a1fe7e54d1f5bf47e9ebf7f7d6fd17878f9edf5bf47e9ebf7f5c2fc1fa7af5dcd51a47e9eb77c7de731ee6efdf8d79cc7b9bb77e
  | 2, 5 => 0x7deff0f676edbdf7bfc15152a4b7deff1fe7efdfdf7bfc7f9fbf7f5cafe1fe7ef5dd72bf85f1f3c7335e7b1fe7eddf8d79ec3d9db36e
  | 2, 6 => 0xe8e1026e80fe0ba112a8ab57f80e869422a80fe0fa10008aa03f80e840000000a802000008aa015807deff1fe7efdfdf7bfc5f1f3e7b
  | 2, 7 => 0xa0f1027f80de0a164849fe015c88090027f8056020240015400000e8e9427e80fe0fa1a509ea03f83e869427a80fe0f20a509ea03d83
  | 2, 8 => 0xe8f9425780ae0fa3e50754aaa37e8f9405500a80fa3e509fe03f83e8d0027f80fe03a3e509fe03f83c8b9427f80f60f22e509fe03d83
  | 2, 9 => 0xe8f9427f80fe0fa3e509fe03f83e8f9427f80fe0fa3e509fe03f83e8f9427f80fe0fa3e501f403e03e8f9407700ec0fa3e5097602e83
  | 2, 10 => 0xe8f9437fa8fecfa3e50bfe8bfa7e8f9427f80fe0fa3e509fe03f83e8f9427f80fe0fa3e509fe03f83e8f9427f80fe0fa3e509fe03f83
  | 2, 11 => 0xa3d03eff875e33a7e5cbfe1bf8fe8fdea7fd5fe0fa3f7a9ff57f83e8f96a7f85fe0fb7ed49fe03fcbe9f9527f80fe2fa3e50ffeabfb7
  | 2, 12 => 0xa54212aaa2dfb3b3fd09ff83fe3e8fd427fe0fe8fb3ed09fe83fe3faf9cf7f99fe4f6a633dfe65d91ebf97eff87fe3fafe5f9fe17f8b
  | 2, 13 => 0xedfb52ffa2ffbfb7ed49fe03fcbe8f942ffa2fe9fb7ed4bfe8bfefa5d212ffa2dfb3b79ccbbb9bfeea5e732eee6dfbbb5084aaa8bfec
  | 2, 14 => 0xedff705544a92fb7fdcbff9bfefe8fd62ffe6fe9fa3f589ff13f83edff72ffe6ffbe97dccbff9b7eea5f730f766cdba02508bff995a4
  | 2, 15 => 0xfcfb437fa8ffcfe3e50dfea3fb3fc6fc37af8ffcf70bf0debe3df3fc42032aa8ffc3b7fdcbff9bfefedff727fc4ff2fb7fdc3dd9bb6f
  | 3, 0 => 0xfcffc17d78f9cff3ff015542a43f8fdc37ff8fecfe3f709ff43f83dcbfc37ff8f7cf72ff05f5e3c73d8bdc37ff8f6ce42520dffe15b0
  | 3, 1 => 0xfdfff3fffeffffe3f78ffffbfb7dcbfe3fffef7ded7decffffb7fefd4213aaaafff2d5084eaaab7fcfcffc37ff8ffcff3ff09ff43fc3
  | 3, 2 => 0xff4217aaaafff378081eaaabdf4b74217aaaadff2dd085eaaab7fcb74214a222cdb248a51eaaa95b7920007aaaa56d24800100000000
  | 3, 3 => 0xff4217aaaafff3fd0858aa03fc8ff42152828f9e3fd0852888bb6cff42140000a923fd08500002a48ff4217aaaafff3e9001eaaabfb4
  | 3, 4 => 0xff6b57aaaafffffd295eaaabffdff4217aaaafff3fd085eaaabffcff4217aaaafff3fd085eaaabffcff4217aaaafff3fd085eaaabffc
  | 3, 5 => 0xb7e734e666cdba4a109fbbb95b4ffe317eeaafffbfd9c5fababffeff5adfbbbbfff7fd6b7eeeefffdffd23fafaffff3fd1afeabffffc
  | 3, 6 => 0xff6b57faaaffffff9cdfbbbbffeffe737eeeefffbff9cd3999bb6effe7344444a92bff18dfbbbbffcffc637eeeefff2df9cdfbbbb7fe
  | 3, 7 => 0xff6fd57878f9effdbf514142a4bff4697fafafff3fd1a5febebffcde2fc7fafaf7df78bf15e1e3c73920487fafa56d3fdad5feaabfff
  | 3, 8 => 0xffd217ffaafff3ff485ffeabffcfaf947ffaafedfebe519fe03f83929007ffaa56d3ffbfdffbfbfffff6fd7fafafffffdbf5febebfff
  | 3, 9 => 0x9294ac555500024a52b15554000ffffd7fffafffffffddfffbbffffffb57ffaaffffffed5ffeabffffffb567f80ff2fffed515402a4b
  | 3, 10 => 0x9294afffff56d24a52bffffd5b49294afffff56d24a52bffffd5b49294afffff56d24a52b9ff555809294ad7d7d50c24a52b3dddd124
  | 3, 11 => 0xb3d4bfffff5ef2cf52fb5f5c38c9796bfffff57f25e5af755fc07c92bdefffff56de4af7b155540039294afffff56d24a52bffffd5b4
  | 3, 12 => 0xb7d6bfffffdff2df5afbffdf7ecb7d6bdff7fddf2df5af3dddf36cb2f5afffffdeda5adebfffff5f6da9cefffff76d76a73bd7774c91
  | 3, 13 => 0xdabdec5555a00edfdeffffff7feb7f7bfffffdffadfdefbffdf7eeb7f7bdff7fddfadfdef3dddf36eb7f7bc5555892adf5affffff7fc
  | 3, 14 => 0xdebfeffffff7df7affbdfff7df3debfedff7ff5df7affb5f5f7c73debfec5555a10f7a5abfffffdf4dabdeffffff6df6af7bfffffdb7
  | 3, 15 => 0xfafdef7ffdfecfebf7bbffdffa7fafdee7fd5fe0febf7b15556a03fad4affffffed3ffffffffffffffffffc5555a92f7affbfffffdf7
  | 4, 0 => 0xffd6bffffffff3ff5affffffffcffd6bc5555a923fbffbfffffff7fffffffffffffffffff15556a4bfafdeffffffedfebf7bffffffb7
  | 4, 1 => 0xfffffc5555a92ffffff15556a4bfffffffffffffffffff15556a4bfffffffffffffffffff15556a4bfff7bffffffffbff5affffffffc
  | 4, 2 => 0xfffffcf777edbffffff3dddfb6ffffffc7755ed2ffffff1d5d7a6bffffff5dddbb6ffffffb5f5ebcffffffdd57fa9fffffff15556a4b
  | 4, 3 => 0xfffffdff7ffdfffffff5f5f7e7bfffffd7d7df9effffff5f5f7e7bfffffd7d7df9effffff1f557e4bfffffcf777edbffffff3dddfb6f
  | 4, 4 => 0xfffffffffffffffffffffffffffffffff7ffdffeffffffbffdffeffffffe7fd5ff2ffffff9ff57fcbfffffe7fd5ff2ffffff9ff57fcb
  | 4, 5 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 560 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_552 : ∀ i, 552 ≤ i → i < 560 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 8 552 = true)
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
private theorem wjoin_528_560 : ∀ i, 528 ≤ i → i < 560 → wireDOK i = true := range_split wcheck_528 wcheck_552
private theorem wjoin_0_96 : ∀ i, 0 ≤ i → i < 96 → wireDOK i = true := range_split wjoin_0_48 wjoin_48_96
private theorem wjoin_96_192 : ∀ i, 96 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_96_144 wjoin_144_192
private theorem wjoin_192_288 : ∀ i, 192 ≤ i → i < 288 → wireDOK i = true := range_split wjoin_192_240 wjoin_240_288
private theorem wjoin_288_384 : ∀ i, 288 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_288_336 wjoin_336_384
private theorem wjoin_384_480 : ∀ i, 384 ≤ i → i < 480 → wireDOK i = true := range_split wjoin_384_432 wjoin_432_480
private theorem wjoin_480_560 : ∀ i, 480 ≤ i → i < 560 → wireDOK i = true := range_split wjoin_480_528 wjoin_528_560
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_560 : ∀ i, 384 ≤ i → i < 560 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_560
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_0_560 : ∀ i, 0 ≤ i → i < 560 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_560
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 560 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_560 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 560 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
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
private theorem z5_c3 : span (Z 5) 4 96 = true := by decide +kernel
private theorem z5_b3 : ∀ i, 96 ≤ i → i < 100 → Z 5 i = true := span_ok z5_c3
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 100 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 100 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5 : ∀ i, 0 ≤ i → i < 100 → Z 5 i = true := z5_m1_0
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
private theorem z6_c29 : span (Z 6) 26 928 = true := by decide +kernel
private theorem z6_b29 : ∀ i, 928 ≤ i → i < 954 → Z 6 i = true := span_ok z6_c29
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
private theorem z6_m0_14 : ∀ i, 896 ≤ i → i < 954 → Z 6 i = true := range_split z6_b28 z6_b29
private theorem z6_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 6 i = true := range_split z6_m0_0 z6_m0_1
private theorem z6_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 6 i = true := range_split z6_m0_2 z6_m0_3
private theorem z6_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 6 i = true := range_split z6_m0_4 z6_m0_5
private theorem z6_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 6 i = true := range_split z6_m0_6 z6_m0_7
private theorem z6_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 6 i = true := range_split z6_m0_8 z6_m0_9
private theorem z6_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 6 i = true := range_split z6_m0_10 z6_m0_11
private theorem z6_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 6 i = true := range_split z6_m0_12 z6_m0_13
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 954 → Z 6 i = true := range_split z6_m1_6 z6_m0_14
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 954 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 954 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6 : ∀ i, 0 ≤ i → i < 954 → Z 6 i = true := z6_m4_0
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
private theorem z7_c24 : span (Z 7) 17 768 = true := by decide +kernel
private theorem z7_b24 : ∀ i, 768 ≤ i → i < 785 → Z 7 i = true := span_ok z7_c24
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
private theorem z7_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 7 i = true := range_split z7_m0_0 z7_m0_1
private theorem z7_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 7 i = true := range_split z7_m0_2 z7_m0_3
private theorem z7_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 7 i = true := range_split z7_m0_4 z7_m0_5
private theorem z7_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 7 i = true := range_split z7_m0_6 z7_m0_7
private theorem z7_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 7 i = true := range_split z7_m0_8 z7_m0_9
private theorem z7_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 7 i = true := range_split z7_m0_10 z7_m0_11
private theorem z7_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 7 i = true := range_split z7_m1_0 z7_m1_1
private theorem z7_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 7 i = true := range_split z7_m1_2 z7_m1_3
private theorem z7_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 7 i = true := range_split z7_m1_4 z7_m1_5
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 785 → Z 7 i = true := range_split z7_m2_2 z7_b24
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 785 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7 : ∀ i, 0 ≤ i → i < 785 → Z 7 i = true := z7_m4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c0 : span (Z 8) 32 0 = true := by decide +kernel
private theorem z8_b0 : ∀ i, 0 ≤ i → i < 32 → Z 8 i = true := span_ok z8_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c1 : span (Z 8) 12 32 = true := by decide +kernel
private theorem z8_b1 : ∀ i, 32 ≤ i → i < 44 → Z 8 i = true := span_ok z8_c1
private theorem z8_m0_0 : ∀ i, 0 ≤ i → i < 44 → Z 8 i = true := range_split z8_b0 z8_b1
private theorem z8 : ∀ i, 0 ≤ i → i < 44 → Z 8 i = true := z8_m0_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446720713348874240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446720713348874240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446720713348874240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [3, 11]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [4, 13]⟩, ⟨.and, [5, 14]⟩, ⟨.or, [12, 15]⟩, ⟨.and, [6, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281935998343578359999746008772771840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340281935998343578359999746008772771840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281935998343578359999746008772771840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281935998343578359999746008772771840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_112637__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340281935998343578359999746008772771840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (25 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y true) ≠ renamed (Fin.snoc y' true) :=
    ⟨fun i => (25 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_112637__k11.GateElim.gate_elim 6 renamed true u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18446720713348874240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18446720713348874240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_112637__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_112637__k11

theorem PEqualNP.Outside.V_meta_112637__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281935998343578359999746008772771840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281935998343578359999746008772771840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_112637__k11.Seven.upper, PEqualNP.Outside.V_meta_112637__k11.Seven.lower⟩
