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

namespace PEqualNP.Outside.V_meta_109578__k11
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
def goal_63 : Nat := 0xfffffaf0ffc0c000fffffaf0ffc0c000fffffaf0ffc0c000fffffaf0ffc0c000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(4, 36), (5, 37), (6, 14), (6, 22), (6, 38), (7, 15), (7, 23), (7, 39), (8, 24), (9, 25), (9, 41), (10, 14), (10, 26), (11, 15), (11, 27), (11, 43), (12, 14), (12, 28), (12, 44), (13, 15), (13, 29), (13, 45), (16, 24), (16, 48), (17, 25), (17, 49), (18, 22), (18, 26), (18, 50), (19, 23), (19, 27), (19, 51), (20, 22), (20, 28), (20, 52), (21, 23), (21, 29), (21, 53), (32, 36), (32, 48), (33, 37), (33, 41), (33, 49), (34, 38), (34, 50), (35, 39), (35, 43), (35, 51), (40, 41), (40, 44), (40, 56), (42, 43), (42, 46), (42, 58)]
def r1sG : List Nat := [4, 5, 6, 6, 6, 7, 7, 7, 8, 9, 9, 10, 10, 11, 11, 11, 12, 12, 12, 13, 13, 13, 16, 16, 17, 17, 18, 18, 18, 19, 19, 19, 20, 20, 20, 21, 21, 21, 32, 32, 33, 33, 33, 34, 34, 35, 35, 35, 40, 40, 40, 42, 42, 42]
def r2sG : List Nat := [36, 37, 14, 22, 38, 15, 23, 39, 24, 25, 41, 14, 26, 15, 27, 43, 14, 28, 44, 15, 29, 45, 24, 48, 25, 49, 22, 26, 50, 23, 27, 51, 22, 28, 52, 23, 29, 53, 36, 48, 37, 41, 49, 38, 50, 39, 43, 51, 41, 44, 56, 43, 46, 58]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [7752769869326, 46261279987760, 7877291939364, 14444093383721, 20921491271702, 7877559919630, 14474225264932, 38539097020457, 12184940582424, 23120029423638, 21071329109040, 23240388259876, 38664001169705, 23137107715120, 12125282248974, 20921004726294, 46360582559780, 23146169116942, 14474159593001, 23270352496944, 46261211631128, 46235678414377, 14384435833110, 12176821070102, 14474258818084, 38573320312880, 46360582565902, 38573286762788, 38539095450665, 23270251702576, 46330134140969, 46329930585641, 12245272110121, 38539061899305, 46209873352718, 23120029421078, 7847259025444, 23240254171440]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 6
  | 4 => 71
  | 5 => 569
  | 6 => 2252
  | 7 => 1115
  | 8 => 49
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd1aabcf5c2ce4db071c8fbf844654831212df5e01ddd497a
  | 4, 0 => 0xefd5d95aed3caaa9e8378577e6ac5482e261b93edcaab50ed3bdf143cce9d36dcc434d9bca4f8206c97f7a1ac7959a66c76a2636c398072dc007bdd6bca18d17b7c1d6b6b51f3a1bae595421a9f572f5a6f2d189a183b56d93ba62178e058a4e8de6e01b8d107257894e76bc88e7e796834950e2809a964c7e75eb977afa843679f641ab792d485d76cf201e72c0a24e72a06b20714f2759711c095e6b7cbbe16b320a8f63db073d518266724eade6cc4e59d7c83a86e96f380c7e293669fcd32fd81f5a2fbab3f82bad439c28305aa8280e710c27a9a3c12718261623f84c71186f77ee1692249215009a361485e0fb0e6b53dd094fe39006b598ea01fdb3dd
  | 4, 1 => 0xfdac4478fb13a2c5f6486a94f5a0841ff3fcaeb4f1cccb5bf157919f
  | 5, 0 => 0x1fab13241f44884e1f3dd3c31f139f521e4861fc1db5c9421daea5831d6dc2b41d530dc91d1d05cb1c6693cf1bb1a25b1b9971b31af01c941abf5c0e1aa8e61a1a75657a189cc739186576d917fb957c179f826916d01a6515bfb5fe1412b43113c4833113b7b09e137abb8d12d43bff12bd12f712b6d5f212b5a84b12b11a70122ea17f11ba506c117c56b0113969a311358f63104011900f6d317e0e1cd7ad0ddc53a20da1b59d0d68e6d00d4754720bc05a880bb96cbc09eeb55a09819644098012db08d3959208236d600731585e06d686620550fc1b0524cb0405164a6a0497e8870488d402041f7068030086590208b0e301d995da0115ab6a00da57b7
  | 5, 1 => 0x3c7416ef3b0adc883ae2ade03a8d466639a5a62438dd87e83887db5b37e31af13773bcd7377070fe3647af3e36400b0e362328e0351cd25e351850f533d91fbe339d68b832db537831eea44331d0314a311be75a30761d1a30629cc0305628233055753d3022d4f52fcc3d412e68585a2e5a08882e2e1f672de2d8a32d351f362d29eed42cd7a5042cd62d9e2ca8138b2bbff4552bba336e2a1132cb29f9a75329f455c9296b128b29230bfd284918632817149c27d74021272001d726bad88226a1ee7d249f9f962361e9f0228afdab2279b7892277b230226bb9a9225551f422502aca21e477d9210111c120f02e9c20b6c78d20b54006200619751fcacef9
  | 5, 2 => 0x558a41e35526ebc85455c51d53864dda533b57fc5310c1ed52fdff3e52fa530d52ef6a4152e21dce52c8f6af519f39d9515079bc50c16c7350b4cd03507fae454f29cdb14df7bc474d981e1b4be994d24baf57e14b9dde884b11a8c44a879aa74a47e59f49f7ea5849d4175a48ed18da48ea7d8248a266fa488a7e6f4851900447f0fd97478f61b84770f2ed46c025d1462961fb46024e7745eb697d45dd71cd45cfa2aa45b2cbd94534d1c645299c6a44f887b54439c5664411917f435622b44263bbde420272954173a05340c50f0c40b4894640b03be9401014763f8b4f2d3f280fe93e400e993e2ea0613da3ed8c3d4ca5da3d473ed33d1ce3193ced1db1
  | 5, 3 => 0x6d2389436c448f086be7568b6b4f46866b2bee176b0f1fe86a4aae686a26cc4768d316316831541067e2009b67a5244767150d37670aeb8365e091526576b5c4655c4a75653827de64e30fa1640b702f63ca250f63ab71dd63523c3e629cbd07628a934462531cc86234b87961ff91d4617be219608dd4985fd9e9c25f23f1d95ef10dce5e6c24505e56b7345e4035795e3395865d78d50d5d3cce135cbf48105c2cb7525bcd7bf85ba6779f5ba2b0715b6c556c5b55a23a5ae8a6755ad07c695a6bd7cd5a6a6e375a11cf9e5997178e598eb69358cd1bed5828a71d5800cfe157bccbeb579ede1b57614d12574a00f1572d3b7e568358e655aa3b4155a559b8
  | 5, 4 => 0x9113cf409034e0f98f05989c8ebdc70c8e9344ac8de3a0ef8d8f9d8a8d5ff2c88d2df4a18ae71bc88aa5cfac889d55b3886f9b58885ddca387d90bee8761980f86bdb19884ae3cc5844404198438d13884110de28378a138834ffdf782dd68be82ca7b368248101b814b58577f29c0687f0f8ba07e3b42167e17f8107e036f157dcb1b007d4acdff7cf5acb47cd768cc7c35a2397b2b8c737a94dae07a5f727f7a5e630e79feac8079d6a98277dc24c077c853b077c08484779c9fd47712d30b770d8fb576f086da7659f05b7647eb0b7616fb60744515087441cc4473dc5ec273955ebe730c56d672be49a670334684701f8e40700d18096fa6b8706f673e81
  | 5, 5 => 0xaeff21aaaeb22a6faea34096ae9a3698ae1a67f0ad658d59ad5af025aca76541ac71dc9eabf14eecab732be0ab3f1031ab367849aa87f783a9dd1feca97ff0eda914f2cea9121bbda905a175a8812d04a84ab352a80eabcda705e876a6f2d189a6428d60a61bf908a613afbfa60220b4a5f0195ca5639beba4a07f81a3eda754a3cd772aa3c14915a38cbafea22dbf08a1896050a056f8eda00154059fd842c49f7134919f2d60db9f1946309eac27739e8f8c769e7136c69e3e25229e3598789daaee209d94666c9b9635599b72b98e9ae46e5b9a9a078198d39fb998655223980eedf396a0ce229624f45d95807f8d93c120c79395d482924ff42591a3693f
  | 5, 6 => 0xcac892f6caa132f1ca3d1a8bc9604f1dc93a6cdac8d7f6e5c861cc8cc7a2affac74f9255c6f32342c6c3dc54c69d9356c5e0c0d1c53f5757c50eb80fc4c85a38c44b9ca8c3158424c307c95fc23e362dc15e62e9c157c1a2c13ef147c0df054cc0880aeec081bda9c0527765bf3af904bf2cca27bdba042ebd736ca9bd26b012bd158f5ebccd95e2bcc6d318bc62047abc4f72f4bc42737dbc1372a9bbdf054abbdb878fba63c861b9df04f6b95a2742b93a9026b91d57acb80d281eb7d063b9b794f31cb726f5eab584b81eb544887ab3bf20cbb3bbc1c8b38429aeb2b29a28b2af8576b207e867b1dad432b1c6024eb0b68054b097c048afceeb9caf500bad
  | 5, 7 => 0xe2f4638be2cb65e3e15f0f9fe1528627e1311fe0e011e360dfa84056dfa237efdf799e76df5b6bc3df172ce8ddfb9bfedd6aa4c4dd5401dfdd32b55cdce0e1c8dc93adc6dc5fc633dbc738b7db5d6a58daef4f07dae50a26da7e0c97da5bd22ad94790b4d8c0690ed7c50d6cd77152b5d769ce4bd764653ad6e67121d6adc27bd694317bd67a718ad66b19a7d5ae661fd44f7bd9d41715d5d4063be1d3a42c5cd318f1c5d2b93243d272da9dd0f2415fd0bb8341d0747ca1d065e48fd0163cd5cfc4220acf873fc0cee6c793cea5f74bce0520facd9c1200cd85292dcd0d0aebcca526facc9b0044cc55cdc9cc3b3d9dcc31fcddcbce11e2cbaa6bf9cace628f
  | 5, 8 => 0xffbfdc16ffbd6a7fff6b5552fd8ff8bdfd8c4e33fcf3676ffcbe428afc9610d0fc7a79a7fbf4f803fb524b72fb272dcdfb0f432efadcd97afac30c30fa775621f9f88315f9eabbb1f9b23e74f8e80b00f8933e2df873226af8557a71f84a1baff83ac388f69fa40df6433f11f6329060f5270d4ff4a21abcf31a1358f2f2f485f2f2dc26f2d9d676f195bea5f181f4adf0c71b84eebd2faded711a38ed0e361eebbef9e8eb24b60beb10b50ceabf6234ea9fa95fe947ba17e9431f1be92d6bc7e8ecd173e76ff20ae727e803e642375ee574e94de4c933b9e413c62be35f741fe34c8e45
  | 6, 0 => 0x7ae848407a4b282076544d3073d06f2071e494006fc084b06aa428206a973f706a0f18c0623cba805848790053de0eb052442f5052083e7050a1fca04eed3bb04d91b3504c24e3a04acf974046f8cc1045a31c504566b8f0451d9650435a0250431f85c0425e619041fddb2041ed5b4040f9ee503f7a40b03c9b34a039424b80354218103521989033d4fa7032c26c103210a5e031da0fe02fc949b028e06ff0268e32c025e5084025da04a021ff31301d1a7a201cfc98501cb6eda01b0da2c01b052b50195e08d01741f6c0170127f015e878b015e2b910148469b011524d30110f0d100d2cec2009a58ef008473600044de7a002290b300151d2800094a57
  | 6, 1 => 0xddef9b40dd920b80dd5ef0e0db48cdb0d8c2bd40d8980780d7d93350d73b5410d5989820d5296360d28bfdc0d17f10f0cee109c0ce0e7820cd73c8e0cd3b9220cb26ec30c9a4f440c9536490c948dea0c8aade10c4cfba40c2ff2a20bed97cd0be3ffc30bdbd5160bbe21310b9658c30b8506bb0b3716a10b334bd70b1d022d0aeb6f990ae7db880ad0faae0aa819660a9ed4870a642bcd0a608e050a3b9de90a27df5f09ed0cb709dde17509db0e5609d94d8e09643866095cae8a094735c209447f51093cf1d709308a85092553ec092434f609229f6d0918bc0108df58de08d010fd088fc13e0885999c087600ac0871fc6c084de90c084b23b00846951a
  | 6, 2 => 0x13d3174313b16cef13a1ad8d1388ab8e13671a09133c75d6133622cf13225d3a131c54d31310ed281300680312e452081299b3c4129149cc128f886a128f11a5127fcc1a126d6a0c1262e9ec1252992811bb5fe511912a05116d304411647fb0112d956e10db8f9d10ce1ec310c2d2d710b445041094c6c3108d6dfb107504ce105afeac10583fa81050560c1045747f103aa9c11030e22410306e6210130d2d0fe1a8740fb6d44e0f812a900f7157fb0f4cb4460f41559b0f3e842d0f3bf8150f1d4f220ec97f570eabf9e60e8ba1f30e7a64700e715a300e6fec5d0e696beb0e62efad0e5f270a0e3db8130e38b01a0e23ab2d0e2208050dff27980de3c6b8
  | 6, 3 => 0x1b35e8b91b34538a1b2ebe321b2e92191af864b31aea0eee1ade1e521ab036231aaa911e1a9c97461a7543dd1a6b01df1a69057c1a577d0119dd435619c2bfe61993ecc719801457197916fb194477d51939724f1904cbc71903006a18f7901a18da589618b965df18a8ff3f18a57000184038d5180f632b17b577ad17a4fc3a178f167e178dd166177c844017634af217616bc017442904172c9edc16c82cb9169a44a5168a56a816764e001672af001642b0ca1631d049161d341f1602441e15c7d8c51584d33a156585c31544c3a6153f610f1501900414e81fe014d9ca7014b67c2e14936987147ca2171478c2a514421bd71440bb0014390a6913ef796e
  | 6, 4 => 0x2251588f222d2bc322094a8b21f09a2a21c625b821971085215bed4a20f75b5a20ee334f209e212c2092e6042087576820836f582080b2b8207d6396203a2c2b2038b5822012dee1200c28942001fb171ffca32d1fddb2491fcdac661fc70c141fc1d7dc1fa9db7a1f84781b1f40b1f31f1467ed1f01a0ae1ef4fbe41ead63031eac8e6b1e61c7a21e46412c1e397f181e19c6431e19118e1df8574c1de9dcf51dde4a661dd579531dcb34721dc13c901d9998ed1d6436e31d5b138f1d5416331d53c7651d41fc761d3209da1d2ffa051d059f1f1cc7c1721c83fe771c7200081c4fd5821c37c9811c1b380d1c1389a81bfc24501bc2692f1ba8e2631b793bd5
  | 6, 5 => 0x291d7b1629167dba28fcdfcd28c57cdb28a600a228752437286fd645285ba725284665fe27f4bb4c27bc713127b20afd2761067a274262f9272ac92d271c0af9270e321a270041c426e2c29f26c3e2b626c2cbf526b7adad26b68635269c47762686b2d42682897026755d23264d853d262f3b9c262c23dc2621347c260614fc25bfb28025be15cd2583c12225826ef3256dec5a254d6443254a09ad2532ea6b250324b124eaf54e24ac9576248bcd4a247d35e92468e73024441c45243361de2418bf8f23fcbb1023c3623923b8b181239bf488239759de23844d1823708f7423657fba235f77532346acc222ff1e5d228e6aa22288623b227d7602226bb9a9
  | 6, 6 => 0x3058c0653055753d303e0e913020e8262fbb95322f7c77152f7ab92d2f6f14e72f3f17542f25560b2f08af502f085c782ed712c62ea1ec212e6976b92e672da42e5ce8c32e4a73772e4278472e3d29142e30d4252e1e3c662e13582c2df5eb342df173052ddc7acf2dd3b0c72da58c802d85d3ab2d1d0b902d15b2c82cd7a5042cd656902cc8467a2c6fcbe02c4ad57d2c3046c52bce28e12bc607db2bc438932ba593ef2b74ada12b2d316e2b0d419d2b0586a02afed15f2ae931522ae09e972ae06e7b2ac38aef2a5e4fbe2a5e33db2a5da1ce2a561c562a25a1182a12a1d929e98c4a29d6dfe129acad442993631c2988b0dc29765569293ab390292639f4
  | 6, 7 => 0x3918baac38d81a4f38ca7f2e388b7c393882791f381b167137e7076937a610c037866f1137856c1e377d0ba43758db6637334e0e372ec033372947ae36fb740936f346ac36dce18836a75b373601638435e098fc35dbd3b535bd60913575707e3571c985355a3f8f353ea5f8352ecc8334fc960134c87da2346c45043468c8f334686829344a042034477e94344749bd343d7f8c343038db339ae0f83334e2be33292e0733266d1933201ef3331d4d4f331a168c32b211fe328f0b85327ceb59321213ce31fe0d0531f93b9e31edca90315a4b08315627e83146f45731066b1730fbee6230ee74cb30cf848730cbe07c30a56afb308dc9bb308c36d730843acc
  | 6, 8 => 0x41d0b38c41ccbdbf419aab8e417e354b415e26f64151da4c411f39114114ea4140fae40140effb6140e4399240bba6ab40b4894640b1df4a4095061240174a3b401014763fa6ae2d3f8917d63f6dc2573f4d2ac13f349da03e804b943e3740d13e3495853e2197f13e1787fc3e13f52c3e121ee63dbba3253da9367c3d5d806d3d40ee4f3d0964093ce31c9c3c9b23ae3c998df33c8aadd03c5ea9663c55f1333c1ba7e53c144d0b3c075b133beae5fe3b63a42e3b3045fb3b1828e53ae911df3ae7d0a73ae393553ad0183e3ace85f93aa243643aa20b103a9a58ff3a8ed1a33a8941343a3ec4f939efcfc439d715a5395e6935395820513957c87e39506fb6
  | 6, 9 => 0x4b1234654b0933624aef72714ae52d904ade30344adb10304aba525d4a7193ec4a5d6e934a5bf5944a0e18784a079a6349f681c449d4a19249aa6efd499de2bf4979c319493630344919086e490a157348e048ae48e0107b48dc2ce348cbcb904866a60f47fcf26e47dc1fad47a13865479e02204771761f4768e364476781d14759807a475281cd4737352d472143284700bd5b46e95f6c46c276fb46ade5e5469a772546621d9c4656d159464e58e3462fc52f462b3754462a2a5a46073f5146024e7745ae86af45a6b8fc4572d42b455665ca4549215744f5bbd744b4c397447fdc734426e43d43c6392d43bb798643a44fc6432ceb2742d6fa7b41eccbc2
  | 6, 10 => 0x52e5fe1d52d83cd952cab72252c2bfe952b7f0a75295d8ff52916cdf5268ddc95205b3f851fdb54b51d9883e51c8501851c27ee0518c985251554ac751042cd050fac8c250f3d63550cd2aad50c3a06450bd7cb650a658f4509722af507fae45505e8cc2502fe964502849da4fe0b0b34fbb12c84fa863c04fa25b594f921ee24f9097724f8a8f274f6cd6a04f5a5bb44f4d4ca74f2ad7144ea3ff434ea3d3374e9551954e6a39784e3aeacd4e36b7ce4e11a42f4def34be4ddd40bb4d9404604d793c804d54c2514d5425494d4ed8184d4e38404ce105324c41a5474c0777b84bf13adc4be88e4d4bdf93bd4bcfdd154bc75c214bc1fa4c4b31b3d74b2aa582
  | 6, 11 => 0x5a67f1405a4a35135a4708c059bb741d598f40cb598eb6935979cd845951222e5948ee2a592bda1e591381dd5912f29d5890fe3358732acb5859ef6358040cce57dc1a7b57d2d91757cfdb9a5799dad3577fa7ce57701574574a00f15740465256e07d96569dbf2156934c7f5672e7af56301aa355f3d46d55f0b3b355e6ae0255e5d68d55e00d4b55d8b48355d024dc55c1b5b755b48776559bd297559744bc558775be557ba2615575c704555e94bd555a0b965545d1d35514cbcb550abdec54dbb4e454da633554d31b0054b5fefb549a0f155485cacc546fa0ed5448f6175415a57f53d9e845539b2a7153639fec53624b25535b9afd53589a2d5310c1ed
  | 6, 12 => 0x63465a256343286f6304bac562fb132762d7517862d0424562c92c5362ac7ec562ac4624629cbd076269df1162697a54626026a8624a6bf46223fe0f621e531d61e2753e61878c31617bf9d66176eefd615ffae861313ef8612e8c48612d94b761104d2d60e511ce60da495e60c3e9626082eddc6051c1e8603d4ddc603938156023d333600330175ff46bb55fce5da45fc9a70c5fb4ab965f83559f5f686caa5f642c385f4cbe1b5f23304a5efa38285e82967f5dd646e05dc0b3195d9d2f0e5d9673555d06d9565c6c73625c3f76e45c3c62325c2a66c35c22b63d5b9e40915b6021595b4ba1255b2f8bbf5b0f21b05abdb0d15aae4c025a9fccc95a82c920
  | 6, 13 => 0x6b00f3086afd88186adfeef66ac32f9a6a937e0a6a7784b66a77798b6a5b304c6a5b179069cf5e9669ba27f2699d45c4695fe4d26958dadc692ce4c468f336c768ee81da68d60ea468c940dd68b08533684a3f196814ae6b681424566806c501679aee0e67751411671e27a766fddc9a66f9818866d0fe6c66b38cce6693a9cb6680185866571e47664c1a9c6632b3ca662d86e86628f90d65ccf43a65a6801c65a1b73d65a14d3b659f76c76581a1616564cbee6551e3f565514d53652de1ac6518378f64dfbe9564cf164964caa225648dba396486675a64678459645365ba643bdc2a6403955063cf922163a95cdc63a192d263767e4c6371a4396354f842
  | 6, 14 => 0x737d9e1e7348c70c733b9f8972e4e7ad72d83a9972b5b260726e1b5a722597be7206a3bd71dc0a2971cf7c7271c0409971a8bd4571a325ef716c39a8715b5fcd71546271714e82a670e8ab1970caec6670963a597094e4687094df4c707e0a17703d8d15701b844b700823b76fde726c6fc9baf06fbdcf506fbb97076fa29ee66f8047b06f6cfdc96f6bc4636eee904b6ebaee2e6ea7c7856ea524106e75901b6e73eedb6e67fb316ddd8f946db1567c6d327b946d186a206d07e3fc6cfadccd6ce63a986cba84516c6c52136c6352d66c138ede6bf6acb06bec80e66be7568b6be2a0816bdd55766ba5b0ff6ba416546b999e6d6b50fa1b6b4559a86b139113
  | 6, 15 => 0x7b95745d7b77141a7b26f0ea7af77c187ae498617ae098ff7ab6cd4e7a9a8e2f7a7d55b57a5d56697a3223ef7a2ddffc79fd4a7279cbbf4879baccb2798b140179578eb17950fec67926355a791436eb7909532c78eaae9c78ca4b8378c8c111788e6d497854bdc07827cc857810c32377c33c6177b8fdbf779c9fd47785fd287766c828775fc3917730f7cf771adf5076bfe6e5767f7a397662980b7617859875f1962675e3984675c9bd8f75bf7187758349f8757c8f797571053f756cde63755c5676752b5266750cfe99750bec8c750ac3d874b59e4e74add00a749da263746e26a77461430f74556fb2742a58cd73b8cd1373b6ac4373aa2f2d738a315a
  | 6, 16 => 0x82b13dda82aa407e82435bd381f8d22381f7e2f181ebdfc581e036f781da28c281831c8581759f6081611e938115ff068114caad81029ce380d625bd80d561e9809fa5f5808bda1d8082700e8057d6ee8050d992804f83a1804b21bb803eebfd802683fb8011cfdf800ed15f7fb6138e7f960c2f7f9580077f8d50a47f8ce1837f78e9f47f5baad87f4005a57f26fb997f17fb6c7f137b2e7ee97d907ed7a67c7e7cbed17e758d677e685c9b7e2e0a067de4a6ad7ddbc63f7dc90b447dc42c327d7629697d72073c7d36d36a7cef36237cda06b57cd6dda47ca64ce07c8c76107c696c817c6735be7c26f14c7c1be95c7c0f114a7bd502e87bbda2687ba5712c
  | 6, 17 => 0x882df5cc882bd40887b7621e87b277288799548b878245b787613c02875c9fc4874118d187409c61871a62ca8719c60587006abe86ee53f286b574e086b25e3c868aded1867d3797865c3ab2864adbad86431393863c4b93862636f0861b183486188c4c85f987dc85e4d3c685d58be585c92b7c85bfb1f985b2a79685ae79a885add12885a6dfa285a0a7a98587a68e853ca85884f91ec584f622e584e89ce184bd147584a4c8ce84a4658f848e1e57847c4d18846d7b4d846abfbb8427d92283da7b5d83d798bb83cd53da83cd50778396663583661999834ffdf7834b4d2e83441bde833ea177833ccb0882f6ba2d82f63ec282e5648582d5c4b682b5cbb5
  | 6, 18 => 0x8f3df72d8ef934e88ee7445a8eccf6678ebfe1518e9f30e18e8408d48e644ef68e03bf888dfc2aed8de8cc398de5f4b18dd8c83c8db529bc8d7d9de38d5331338d52b23b8d50bbf48d1d29358d162bd98d1134728cde14a48cd781548cc53a928c91f6758c88fafd8c6e553a8c6bdf208c66b7398c46141d8c22ca0a8bff0d798bcca44d8ba2c4018b7aecc58b4211188b2a03508b208d568af03ffe8ae4a6d18adb69f68acaaaa68a9f379a8a90f3578a42a6f88a37f4ee89f38b8489e2b31789dbd34189b7e9ab899b077d899ab131896e7f658950959a8921a23c88ed998488d3531a88c39c1988b532b688a54dd588659a43885aacca8853214b8847cad2
  | 6, 19 => 0x95e0d62995c8481a95b5f30b95aed55d95807f8d957a51329579aeb89569885d956870619545b3bd95367d1f952d84f894f5fefd949861fc945f04c8945ed843944c28d994281a8693e3dbb193a3241d93957d8f938889679387f313935187099303805892f8097f92e3794a92d496d392c07c2892bcdcb392b159669294944c926bdd1392473095923b4d439211fbaf920b31a291e49b4391d02bb991c45f6691a67efe916aa19a915b5115913376dd90f4a3c290dff35d90be98c490aa6d4790a217fc9093fc129083d81e90583bbe90571a8c901276278fd048e28fcf141a8fc3eaba8fc3e4568fbce6fa8f867e048f7401858f5b1dec8f4798dc8f4780bc
  | 6, 20 => 0x9cd3274e9ccb56669cc730ca9cbc28c69c97162c9c79a0d59c64f7779c4fe18a9c4d33159c45082f9c3e1d799be5e6819bb415229b6f75cd9b4bbc149b3daacc9b1f412b9b0f680f9b0ed1699af6e1a49aad46d89a9a07819a9475c89a91fdfd9a11fa2699974f5499903105995aae369955506a9941429c993d5a91992f0a04990f725098f8281698f0d2a898da40c398b244c298af3619986d7d4f9868164898594b849845e7359838bfd6980e8c94980dc08497eb23e597cf08c697972465978ac60d9770bcdc97707cc7974f65e9974441f3970ee74596f89760969ade5896855558967d50c8964765fe962182489616d9eb9601fc7395f5585f95f2c4f6
  | 6, 21 => 0xa42185e1a4140be6a413ad02a3ab55e4a3a4d841a3a2a797a35f9fd5a3501cc8a34e9104a34c049aa2f7c798a2dd8223a2959dd3a2845312a2822732a25f8e54a252df2ba2494682a22be5fda1d92415a1c19de8a1bb5144a1550e8fa138dcc6a137312ea1326563a10c40f2a107b81fa0fe1d20a0c89a53a0be871da05598a7a04e9b4ba04686a99f90bdbe9f900f289f8abb5c9f7e838f9f5d440c9f1ada149f15bd259f1280a39edc08d19eb5cfe19eb3a6449eb399dd9eaeb8c19eaceaa39e8973859e7a808a9e687bc49e306dd19e2917319dfae9869de4668c9dc023059d9fe5119d704a089d6fc8f59d5ddd8e9d5202199d07c8ca9d0005a59cd7c86e
  | 6, 22 => 0xaad92bafaabbbd70aab09c49aa9e0b5faa8cefefaa8b4e93aa84546aaa67e611a9f65c2ca9f38682a9d900c1a9c5e82fa9b615bea97f509da9688a41a9526ca4a93f0c6fa93b8917a90b9588a8e18891a8d97d79a8cbc291a8c6bb9ea88a08e4a8860ce2a84e4975a849960da83fa4ada81e522aa7b44508a7a8aed2a791a954a7876473a7413c57a7402b2ea72b1c00a7277c67a719dc19a70a29ada6fe2c77a6f23cd6a6d91a4fa6cf8c91a6b33699a6b04f5ba69dbdd1a688a08aa659fc6ba64154b5a640d54ca6402e78a622ed8ca620007da60e9a5ba5f1f7dda5bcd138a58a7978a5894032a582e753a52d92a2a51ae2c5a4e5bc20a46cdf88a4620c65
  | 6, 23 => 0xb18b9d34b184f7d2b16fdd3fb1072594b0c28d96b0be351ab0b05f53b0819fafb05185b0b04949e8b043c4f8b03a8612b02599dbb01037e0af855c3aaf847677af455a95af399e33af18d220af167653aeffabe2aebf4213ae9fcc4dae761a3eae2ec3cbae0ef7c4ade3b66aadd87ff2add15b64ad84b975ad5e3b4dad597841ad438979ad2be02bacf762b0acf202e9accb79afacb904a5aca9b182ac905595ac87f557ac4a9aa3ac44923cac3dd80eac2ad0f3ac27b00eac16dbadac0ec2d1abffa768abcfc589abb9407daba085baab89a2ccab78ae7eab6ed3deab6263abab5641a4ab455871ab3aa168ab38dbe7ab326613ab3257b1ab31f666ab19a095
  | 6, 24 => 0xb8d577e2b8c2e8eab8ad7f39b8a0601eb868ec57b8391510b80a1764b7ed4b8fb7d870d8b7bdb280b7b2ee1cb7b29f24b7a9b469b78887c6b7836db8b77da585b7634e0bb755253db74203acb72f1013b6ee5cecb6c44d14b6819facb677fa86b6149ba4b6043ba0b5dd9537b5c22cffb5ac9716b5a724e5b587f407b57eb71bb5777071b552fd2eb53e01f7b527552eb51561aeb5058be7b4f3c0b6b4cb32d2b4bd2932b46aa33fb4124c57b3629e77b34f48c2b33b6ccfb32484f2b319ff4bb310aa4eb2f301d6b2e55436b2cad819b2ac420db2a3dd4cb29f1eb8b2850406b22aedb1b20295ffb1d4294db1acf4cfb1a676a3b197cf92b195278db19214f4
  | 6, 25 => 0xc07d2ccfc04fae0ec013db1cc003e921c0039cb5bfd040cabfcef5f8bfbd9318bf818b26bf2582a5bef7e71bbeb38962be934fb4be521a44be4b7f02be1ba272be1a6529bde87088bde7287ebd7b052cbd515fedbd50df20bd448d5abd336f56bd1e8435bd158f5ebd08b85bbcec778abce777c6bca2df68bc4af4cebc155405bc03baedbbf3e96cbbca9038bbaeac0dbb9e01f2bb9df1ffbb867953bb1e73e5bb1d02e4bb0ab1c1bae1668cbae11e44baca3eaabac24f0cba5d63faba44c94eba3f65f1ba38bd30ba1cce43b9f80dc2b9f061d2b9e99bd0b9e5d7d3b9cd3d68b9cb3344b9be2bf9b99a8280b99766f6b93a9026b905f100b8f060e6b8d98466
  | 6, 26 => 0xc719b06ec7174f45c709aed7c6ff2340c6b6768ac6afe9e5c6a3b830c69b0de9c65fd4c7c652b378c63b577dc61e8356c606effbc5eb77fec5d17f93c59c8622c599f085c5938cacc5769d1cc56ca22bc56c6881c54edd83c54c2219c53a2607c52e3a67c52444d2c4f8b4ddc4ec75fcc4d91c6cc4c7e97ac4bce472c4914adcc4573584c444b9b7c4300942c41f24f3c3eeda54c3d57869c386462ec363215ac3522b85c33b7b66c2eedc89c2ec9da0c2e24138c2db43dcc2d4eaadc27fb580c25d03a1c243841ec24355a5c237e3f0c22bc2f8c20b2c20c1d53774c183ea12c16115dcc14dc08dc14a5b8ec12c5f25c109ba6ec107291bc0fe225cc094a830
  | 6, 27 => 0xce0cb97dcdfd96b0cdd641abcdcf0cb5cdbf8c0bcd5888fbcd4c8fd7cd380d04cd28d144cd21904bccf475fcccef356ccceec6acccc8eefcccc1ed15cca526facc5fb16fcc3a7a0ecbd0e412cbcd9f62cb72cf32cb6d6a53cb6c4364cb54035dcb4065b5cb386321caf4afa6caccc18dcac03323ca9bbd7dca8ab1a8ca821623ca7fc677ca6bfb37ca30b0e2ca1aeb06c9e53fd7c9dda500c9dcccb0c94923acc937efe0c9189a62c9068fe8c8ff8727c8fa9c71c8f46d55c8e55ee7c8d7f6e5c8d6c0e0c8d6b27ec8c77534c861adecc85313d9c841854ac8404328c83b68bac828ca87c7f3b449c7f0881dc7b194f6c7af48afc7af3e81c765667dc71c2625
  | 6, 28 => 0xd3dd6a0ad3ccbd61d3ca4879d3bb1c89d3b30d2cd38df0dcd3813285d36b7282d3011eefd2ed4bbbd2eb5175d2e49aafd2ce36d3d2b9bc7bd2a19f05d29ce071d27b0670d276c3c5d25e850cd25e0e47d2534c70d24421bfd234dbe3d1ffb53ed1ebc2e8d1eb53aad1e0eaddd1d895e8d1d6cc77d1d0a598d1a3f158d19883dbd192e946d18fd6add17c0583d1678902d15bca1bd1348cf6d123383dd102c2cfd0fec72ed0ef8261d0dd1eb3d0d65934d075c7d6d0747275d069b8bfd04f4769d046bf35d0280ac1cfd61482cfccad55cf6faa1dcf4507c7cf42962bcf3c2a5fcf10523dcefd3637ce7d85b8ce5ac5afce496112ce36b077ce2d2e4bce1e4839
  | 6, 29 => 0xda5e0d86da5bd22ada45ffc3da02db64d9fc28ebd9bcaa44d99fdf10d9984439d986f86ed97c3d98d97a133ed951d175d903c2e5d8f6c28dd8e398f2d8d3c869d8d3399bd8b54c6dd8af0c8ed88ea7e8d884918bd87739cbd86ba574d866a9d9d85cf002d801cf71d7ecf578d7bafc23d7b87b32d7b0afd5d7a547b1d794942dd7884408d7806947d7766248d775e161d75ce420d75cce08d75a51cbd70fb9b9d6f7dcf9d6e942bbd6c33523d694bbb3d64bba7dd64774e7d643a811d634f047d5c70b38d5c144a9d5bfeeb8d5620d4dd53e8d90d5218509d5037d34d503671cd4fd6b31d4d1ca1cd493f687d47f9568d459d9bfd4111879d4038888d3eb92d8
  | 6, 30 => 0xe1d2be43e1c8cf7be1c8b963e1bf96cce1933521e1576112e12b4448e11ef245e1091038e1077c27e0f78d89e0f07366e0d50d09e090f86de0580566e0496c6de047c9dbe030ee42e00fa2b1e0015e6ee0001163dfebf982df662fe0df580298df5374bddf31e557df147c1edf0a453fdf009a85decbc8ebde9978adde7d03d4de7c5fa5de2b48bdde0a3a45de0051daddecb329ddb835e9ddaab533dd9afd6fdd859ac0dd7a362cdd573cd0dd2e1100dcfa0dd1dcc9f9a2dca9a128dc8c2deedc7f442edc5fc633dc523903dc404a56dc3b3906dc331ca6dc078996dc02d297db8c67d2db8b834bdb15c103db07e93fdae18d5ddacda37ada80909dda6924ad
  | 6, 31 => 0xe9ffccc4e9f56816e9eff5dce9e5e0c2e9cf6fdfe9bf6018e998859de957ad7ee945fffbe939e943e928b7ace908ee1ce8f85e2ae8e84b00e8e2d05ee8d06baee8b1101ce788c630e75b022ce754bd06e724024ae6fe4692e6f1d9b2e6cb31f4e6bd83fde6a3e1f4e6921d42e689cb6ce66b4418e6380eb1e5c296c6e59f57d4e598f35be597b23ee572c578e546899ce5401f32e5292aa5e507d126e4d0671ae4b7ebd3e4953cd9e46f8a9ce46f7484e411dd2ce3cbb7b2e3489015e33fb3c4e33301d0e32e73f5e3120e08e2cd9d63e2a6c823e29091b2e28aa149e27d7739e2575edde257233ae235a5a9e22e762ae22e4709e21c3aa4e210d099e1dc4a37
  | 6, 32 => 0xf02f1c02f002f427f0026914efeea7d8efbb2d48efb579d5ef924ed6ef5806eaef4c0852ef49b5cfef0e13f6eed23d48eec703b6eec1b166eeb67926ee86d226ee856471ee69d441ee692faaee5cba10ee484ac1ee37a30dee181b7aee086729edf3e471edef1a14ede604ffedd0674eeda8a30ced9a5f50ed7399e7ed57a0a5ed559ca8ed28660eecf0a546ece3ed54ecd78c36ecc34a38ecc34713ecb4ad0aec977490ec97431cec696376ec661b39ec2b8227ebf5631aebedbbdfebe02e10ebc46f2ceba47f2aeb955f74eb874502eb735b7feb70c905eb6d7619ead0603ceaa23a4deaa112ceea9fa95fea94fe4aea87845bea5e8678ea46da05ea18acbf
  | 6, 33 => 0xf821d21ff81648ecf813c818f7759eb3f72fdda0f719df12f70d7b72f7032e77f6d32e34f6846db8f6782336f66d5357f66a53faf660091df6561caff60545d0f5bf0662f58341b2f582fd0ff5516cfcf5392904f503743ff50128d5f4ac2c9af48d1ed8f486daccf486283cf3dafe7ff3c398d9f3a89d57f38dfe05f37dea94f3521ca4f347af54f31a1358f2ef1263f2ecd598f2e9132ef2e0340cf296c63cf261d15ef20e2435f1f0c3f0f1e91563f1e303e8f1c8d2f0f1ba14d8f1b57346f19d343af1569b54f148371cf1385405f12f2f11f118a607f0e5c91bf0e324a5f0d72f73f0d3738cf0cc9062f0c0b67ef0afaa15f08fac42f047b2c6f0411a71
  | 6, 34 => 0xfed977edfebdea76fe487f73fe3526a8fe22bd51fe1b79eefe1b4fd5fe182bdcfe08e54afdf1981bfd6d7347fd56547afd54fe89fd337163fd193d3afcf7cf8afccb5bb4fcbdba03fc7258b5fc606629fc5213c9fc24eccafc23a1b0fc20ba72fc194883fc0381f8fbeef878fbbd2346fbb4d9fdfbb00253fb872f22fb83545afb82ba9cfb7326b3fb6b10b0fb633f7efb3bb51ffb2c1695fb2b683efb0411dcfaf3526afad88e56fac1ce00fab15b8bfa80feb0fa805d0ffa6d4026fa4e3850fa407ab6fa3df938f9ba6bfdf9b5a12af98ed192f97b5542f979ff51f92c6c34f9276cabf923d1ecf8ce71c0f89c901cf88ed988f88d4e8ff8855b74f842771c
  | 6, 35 => 0xfffbb9aaffe9bb3bffdf2998ffcfeaadffc156f6ffbed04cffacf1c7ffac19c1ff6cf4caff63f199ff62afe9fee8feb7
  | 7, 0 => 0xec8db060eaedc2b0e6bec110e239eb20df434990dd5ef0e0d8bff020cfc97570cee109c0cb26ec30c9536490c6db15d0c5108db0c1f0e000bbe21310bbdcae60b8506bb0b3298160b1211600ab417a50a4423ee0a3b9de90a3766280a2d9449092efea20916179c090f95ba08b8aa74089f33cb086460ee084bb7c307fa652907ca88f7072cc77206fc084b06edc883068b880005fd5b9805c16e280580a2f7053de0eb05165154050d062a04d5ab2904b5c5ac04971f27048961b6041f65f1040f9ee5032f52740298d1d7027df79d024753ff0170127f0143c5010142391700fce9f100d2cec200c6acbb00bf5a2e00a9b6ee00472e260028900600276699
  | 7, 1 => 0x1e3fc1051e268b4a1e19c6431dc4750a1d96888e1d919b581d2c03951cbeb3591ca116c71c4fd5821c4d369a1babc2941b75ba961abf489a1ab8ea191a9ea57e1a8c5d501a6b01df1a3cac2519421b8b18fbccf418723762184038d51824b7dc17a1d4e016be2ba416a993be1660a9ab162b8936157dfcbb14ba503714b33fef148099ea14791392145da40e1426c87513d3d5aa13d2224a13bcccb013b45aae137a88fd1318f67212718a341252c7fe12518a1a11f189ee11cf33d111bc967a117a6ebe1162bb26110e5d161109cf3b10ba07d310a735d6108d6dfb107e9cd91073d4a3106456271032ba230ff961120f1d4f220f13f97e0efed3900ee46b7e
  | 7, 2 => 0x2aac4f872a9081922a7002102a25a1182a0b016e29a703d029999734293ab3902939234628f9ea3a28d748e828b66c2d28a752cd2844556e280f9e2127f476ae27bd9fd727b687b82783a867271c0af926e9630d269d98d625f1c52f25d677f7255d20cc2527789824fc49b024de89592484a3232458c7552452cdc4243361de2427675d241d4e53241544ca23c76841237d110b23625cbf233e2fb2228477082264100421fac65c21bd913e21929846216e0155216351582151742e20e67c2620c46e7420bdcc17209774912061d50f20426ff6203d2ca4203c839220349f49201eedab2012dee11fe5ed231fd30aa21fcdac661face0891f656e7a1e46412c
  | 7, 3 => 0x3747a33c3728610b3726a6e33686c9cc3635668a35ee7aef35a0434c359a0ff735847f2a3542839334ee3c5034c92e343499b06f33efb1fa33cfe40333c0338b33ab47e93380075e337bd49d332af0ac33201ef3331a168c32f0feb832e91e7332dbd398328c7aad3237c45432227313320176c331fb38f831b123d5317830773155c7bc30da0ebd30cbe07c30ad98653058c06530426352303e0e91303dcaf1302f7f702ff722cb2f7ab1342f3f17542e672da42e5ce8c32e33539c2dd3b0c72da2f9af2d85d3ab2d6758192d15b2c82cec9af42c7a8afd2c08f66c2be3a8ff2b60b1d12b5a38e42b3059cf2b2bdc5c2ae931522addca162ada44522ac46245
  | 7, 4 => 0x46aad186468a39f045dd3277455ae285453eb0fa45315ed045061d5f44f56578445a49b8443626984426e43d4421c37643839dd5437ad2c4435117054318d0d442d74538425fb333425f623e4203767241f7bc0441d1bbf641b38e9741a8a422416bc30e4114ea4140f7b01940cf7f42405b2760401014763faa0f863f904bf93f594dd23f3fdaf63f08f0b43ef8d7bc3e7195ec3e3740d13e325e973e1787fc3e0563833df6bcbe3d96b8da3d4cb3413c9f70d03c87552c3bf8b6693beae5fe3bca0a203bb48dc83b51c5b73b4b41b53b2f7a493b2b78583ae7d0a73aca590b39e381c639a906a338ed936338d81a4f38a530ae3882791f3800e7bd37f376e3
  | 7, 5 => 0x55a748a75597d1b05547b9d854ebfe0954d31b005404d90853d9c15753c9293d53a382e35283cb5c51f3fa1b51940cc751554ac75153fc53513ad29950ce331750c8629350b4682e507949fc5063bd81505828d05040efe9500fc61b5004196a4fed32064f161cee4eaf84f14e3aeacd4e0334ef4e0075444def34be4dbd02604d94237d4cf333df4ce293504c7f67984c6f61cd4c2c42b44c0b7e384c06b8254bc1fa4c4bb7b2f94baae61a4b4314be4a3abaf449f6935349f314bd49d7509b49aa6efd49a63be6496505ac4964c3174926913c4919086e490ff18948f3301948509f2348476cbe47cd49bb47b89e9c479702754769b00846e95f6c46e268c9
  | 7, 6 => 0x63f86b9f63e804d863cf922162ec02f962c48a1a62a9da60626c9aee624424396222d9da61e3275261ae995461959945613ba4616104fc9760f571d2608d6d446059882c6058469f6051c1e860507374603a407f600317915fa7d13f5f4cbe1b5ee98ae25ecc520e5ea5d7675e6e6bde5e3d3ec55e0f9ee25e099f4d5df407db5d1606c25cf912485c9d32895c909a9e5c64ad2c5c5f41475c5e339a5c49674a5bfab1675bf09d825acdc93c5ac0007d5a9fccc95a2630c359faba2859e8706d598f40cb598009fc58f343c758e8093e58c48c98584e7c465800af935795b1c456e5014556b6aa0b56a42bcf566162e9565c8c945637f07a55e5e14755e5d68d
  | 7, 7 => 0x738a315a734110bf733b9f897333f1ae7306f3a572e8feaf72b5b26072b011097220167d720dae277202970771c04099717442d67147ddb070caec667094e468709395f4704d82d86fde726c6fbdcf506fbc80dc6f5bd5f76f2c12466f1dcb1d6e86f1a16e67fb316e1475e36dba8b396d508f746d2c97716d15c5bb6bfca8066bdd55766bd916aa6b61244d6b528ff76b51130e6af728886a7a24be6a108697698ccbd569312ed567e78b16672bcafc66846b48668268046645b3a5662d86e86628f90d66077b5565fdd91265ea6b2765d4c13e65cf800f65b5203965b1cc9d65a14d3b6551e3f565440bea6513560f64de2bae648dba396424cfef64039550
  | 7, 8 => 0x81a360e5819149778115ff0680a0c4e68050d992804f83a1804e352d800c08e37f49f9f97f29db1a7ed86a567ec4ae837e584d187e26d7447df19bd27d7db69f7d76abdf7d483bb77ce1ccf97cd795267c70acdb7c4e6ee57c30160c7c26f14c7c12c6ab7bbdec157ba446cd7b885a3e7b3afd9f7b301d977aee79cd7ae1cc027acd31b57a6335f07a3f5b7a7a3e34e079a4473e79a3ccf5793b92217925775678ed8fab78e5caf778b717d97826769478247a4177c869c377bc7acf77a4d5ec7778a69a7733446677255e1c77161f997634d98b75e3984675a50a60758f91987562ec51755c5676754f335c753e177d751d4ba074cbf73074bf20bf73c9d6b4
  | 7, 9 => 0x90127627900c538b8f8d75078f8d1c798f4780bc8ee8e5178eb607618e2d73338dc45a808dc125a48d69d10f8d5e72bd8d13ca228ca504ad8c2ce74c8c2983ba8c0f4c408bd40c478bbdd7668b9539878b5ee6068b5e8acf8af4ea418aba63368a9f379a89b7e9ab899b077d89917c1f898ed1d7896d46be89404f1a893bd29b88a54dd588a158da884a1a7e87d0b47b87a82f6b871e73af871cce66871a62ca86e89b8e868fea9e8654e00085a4aeb3856bdd2585678de28533794e851cbea0850f19b084b43a9184a986b684941f588438049883cd53da83b40fc983673d73831a15d582f63ec282c5682982859975823479d081e3a36a81e036f781c9af7b
  | 7, 10 => 0x9dc9e95c9d6fc8f59d2d330c9cd7c86e9cd679fa9cc9eb919cb62c479c296cd39c172ec79be0d8e19b4019af9afd85b69acb4d9c9ab8b7ce9a8677eb9a8478e99a26709e9a14481b99eeea2499cf20bc99a208f7997ef51b9955506a9949cbf999330d2b992c389698eb3ddb98c0fff498a7e00398995e8e98758bd39847b04f983672d69831b2f1978f8c23977fb57d9716e5d696dc2e2596d76d9f96a2744c9616d9eb960124e295fd8101957a513295267c5e94f982ed94f7acee94f0857b94c9b8e9945f04c894281a8693dd017f93d864889387f3139306df0192b15966926bdd13922d4f2d9224dfdb91a67efe9167163a907c9566904ea41b901a8c90
  | 7, 11 => 0xb01037e0afa94676af969bdaaf455a95aec04cbbae9f33ceae7dab5fadeb8e97ade3b66aadbee75dad8192d2acfc9db3acfa5fb3abd1ce00abadfb45aba085baab083cc7aaca9169aab824efaaa2ac27aa5c6920a98c50e3a9578f43a9399454a9219e7ba9050f13a835d4b7a7e72ad3a77d2f0ea732e9f7a727e641a6b33699a66b02e7a659fc6ba5bbe715a582e753a5499956a547fd17a52eefeda4ce7f55a49b422ba4656b12a45ad57fa33b3f73a2daddbea2c412e4a264a4c8a2421a9da228bd1ea1e0e7dda1537116a13c7f5ea05598a7a04e9b4b9fa82ea49f7e838f9f58456f9f47bbb29f15bd259e7a808a9e0dbd169e0905099e0448249dcdfd5f
  | 7, 12 => 0xbf569422be855e35be713df6bdc03678bdbcc3dcbdb3e450bd8d1813bd27e8bbbd1e4c92bd158983bca54e74bc97c672bc67b668bc4af4cebc434c84bc2f4f9abc2d8309bc1b571dbbd0007fbb8024b6bb1d02e4baf3eb10ba963ebeba4012e6b9fe2550b9cdc7a0b9586fefb917a88ab8bf053ab8b6c53cb8b0067bb7f033fdb7760c77b7634e0bb7604e59b756617ab74b3e38b74203acb6c4d658b69ef75fb665dce9b645ef01b6245d62b6149ba4b5eea7e8b5ac9716b5777071b5183c56b511a1d5b4f3c0b6b43a8cbdb4368c92b3f83c3eb32ec8b4b20d9da0b1ce9eb1b193d19cb1928328b17e4e9cb1679528b151fdb6b0d55eebb030705fb01eb719
  | 7, 13 => 0xcd28d144cc898f34cc576b08cc42b533cc35c40ccbc63ce5cba5222acb9fab22cb54035dcb157577cafd6bbdcaf3b50fcadffcb6caae8294ca9bbd7dca821623ca472c2aca3c7572ca33a57dc927175ac9202378c8fa9c71c85a12cdc8261d77c81ab465c74e1866c74069bcc730abb0c71353fdc60e06e4c5dfd410c5c1d921c5c14d79c5906acac551dce4c54f379bc54ce7a6c54bd80dc5475b0fc51cb283c4cc410ec4421c25c40e18f6c3f5a761c3c4d2fec39557abc33703dec32c5e84c3210f03c2605d6dc216fef1c200fca8c1d46443c18aba8dc167c752c11f18b5c0913df2c09048bdc0804dacc05c9a54c0162ac8c003e921bfd79ce2bf8b44f0
  | 7, 14 => 0xdafbf2fedab80af6daa1994bda86b7b4da1fed82d9a4faf1d9a2ad71d9984439d94ee17bd93dbef1d8e0665fd8d80e0bd8d3399bd8d24cefd8b486f5d8af0c8ed866a9d9d801bec7d7e7565fd78e28cad70322bed62ae13dd6046ff9d5ca0780d5c7ae39d5bfeeb8d5bea044d5917888d541c232d52d5ae1d5067746d4a036c4d4823c91d3c8b82fd37a265ed3460116d29d4c98d29ce071d2869fc0d228d5a5d1fce127d1f178f1d18fd6add14559c6d04f4769d04b8feecffc5625cfcea77fcfab6502cf764727cf3c2a5fcf14380ccee2f620cec24d60ce5e7691ce22c4f4ce1679b9ce0cb97dcdffe65ccdf37e53cdd641abcd974070cd5739facd44cd80
  | 7, 15 => 0xea0da6b3e9c00856e9bd5441e920290ee909a3aee8f85e2ae8e3d4aae8b9b88ae8a17212e8937318e86fb3aee766eb92e758e99fe6cbbc2ce6a3e1f4e64adac5e5e68811e5c8a6d5e5bf0f32e56514f8e4bbaa12e4716d0fe3b8f07de36a6108e334c597e27d7739e26bf825e235a5a9e194e30de1933521e16a1d4de15485dbe1470e65e1077c27e0cf511de090f86de08f6067e0655558e0015e6edeee27ecde5fb41fde5f78ecde00f521ddfaecbadde2ecacddba8595ddb835e9ddb3e078ddb3449cdd53a166dcfb0037dcccb1b4dcc7593ddcad4c27dcaa4c93dc657821dc2d1153dc07c560dbf59c9cdbacb6aadbab524fdb8b834bdb44c7a0db399693
  | 7, 16 => 0xf979ff51f978b0ddf91bc0fbf8e49492f8dd09adf8d00aecf80d7f7af7d55f41f78bea83f76d0a1af6a2d07af6782336f672b767f65560c0f62e76c6f566c459f5013eedf50128d5f4b826c9f48b452bf36c26d6f2efe03bf2e9132ef2bffb5af2bf0bd8f2b3260af2aa8548f2a2b254f2764df7f226975ef2184e9af1e91563f1ca359af1b57346f101ad9ef0e60ae7f0cdc61bf08fac42f066946ef050fcfcf002dfd9f0026914efea776eefa6e514ef860791ef0e13f6ef0811efeecf8610ee4d150fee2bd2d8ee0a67adedf56e48ed80b709ed66da21ed559ca8ecb4ad0aec8750edebfb57f7ebedbbdfeafad8feeae4bbcbeaddbe6fea3a2400ea18acbf
  | 7, 17 => 0xfffbb9aafffb26d5ffe9bb3bffd2a1d6ffc22430ffbd0a64ff9b4bc7ff7b92f2ff63f199fea9ff6bfe6ceccffd54fe89fd53b015fd2be6b5fcf7cf8afc5213c9fc3620f5fc20ba72fbdf5e92fbb216adfb75c936fb579f69fa9f5b04fa42ca62fa0265aef9bc3353f9ba6bfd
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410eb6149ba4b01037e0adbee75dabd1ce00aab824efa93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da82f63ec2804f83a1804e352d75e3984675a50a60738a315a648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e741c4fd582108d6dfb106456270cb26ec3089f33cb
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x55555555000000003f3f3f3f00000000333333330000000030303030000000000f0f0f0f0000000000ffffff0000000000ff00ff000000000000ffff
  | 0, 1 => 0xff000000ff00000000ffffffff00000000ffff000000000000ff00ff0000000000f0f0f0f000000000cccccccc00000000c0c0c0c000000000aaaaaaaa
  | 0, 2 => 0x33330000333300000f0f0f0f0f0f00000f0f0000ffff00000f0f00000f0f00000a0a00000a0a00000505ffffffff0000050500000505000000ff00ff00ff
  | 0, 3 => 0x55ff000055ff00005555ffffffff0000555555555555000055550000ffff0000555500005555000055550000000000005500000055000000333333333333
  | 0, 4 => 0xf0f00000f0f00000cccccccccccc0000cccc0000cccc0000aaaaaaaaaaaa0000aaaa0000aaaa0000aaaa000000000000aa000000aa00000055ff0000ffff
  | 0, 5 => 0xffffffffffff0000ffffffff00000000ffff0000ffff0000ffff000000000000ff00ff00ff000000ff000000ff000000fafa0000fafa0000f0f0f0f0f0f0
  | 0, 6 => 0x550055555555550055005500550055003333330033333300330033333333330033003300330033000f0f0f000f0f0f000f000f00ff00ff000f000f000f000f
  | 0, 7 => 0xf0f0f000f0f0f000f000f000f000f000cccccc00cccccc00cc00cccccccccc00cc00cc00cc00cc00aaaaaa00aaaaaa00aa00aa00aa00aa0055555500555555
  | 0, 8 => 0xffff0000ffff0000ff55ff00ff55ff00ff05ff00ff05ff00ff00ffffffffff00ff00ffff00ff0000ff00ff00ff00ff00ff00ff0000000000ff000000ff0000
  | 0, 9 => 0x5050505050505050505050500000000050005000500050003033333030333330303030333333333030303030303030300ffffff00ffffff00ffffff00000000
  | 0, 10 => 0x50f050f0f0f0f0f050f050f050f050f050555550505555505050505ffffffff050505055555555505050505373737370505050515151515050505050f0f0f0f
  | 0, 11 => 0xa0aaaaa0a0aaaaa0a0a0a0aaaaaaaaa0a0a0a0a2a2a2a2a0a0a0a0a0a0a0a0a0a0a0a0a000000000a000a000a000a0005ff05ff05ff05ff0555055505550555
  | 0, 12 => 0xf0f0a0a0f0f0a0a0f0f0000ffff00000f0f00000f0f00000f000f00ff00ff000f000f000f000f000c0c0c0ccccccccc0c0c0c0c0c0c0c0c0aaa0aaa0aaa0aaa
  | 0, 13 => 0xf0ff0f00f0ff0f00f0f5f5f0f0f5f5f0f0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0f3f3f3f3f0f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0f0f0f0f00000000
  | 0, 14 => 0x111155551111555511113333111133331111111155555555111111113333333311111111111111110fff0fff0fff0fff0ff00ff00ff00ff00f0fffff0f0fffff
  | 0, 15 => 0x30303030303030302a2a2a2a2a2a2a2a2222aaaa2222aaaa2222222222222222151515153f3f3f3f151515151515151513131313131313131155115511551155
  | 1, 0 => 0x33333333303030303333333300000000333333003333330033333030333330303333000033330000333033303330333033003300330033003232323232323232
  | 1, 1 => 0x33333f3f33333f3f333333ff333333ff33333333ffffffff33333333cccccccc3333333377777777333333333f3f3f3f33333333333333333333333333003300
  | 1, 2 => 0x3a3a3a3a3a3a3a3a373737373737373733ff33ff33ff33ff33cc33cc33cc33cc333f333f333f333f3333ffff3333ffff3333cccc3333cccc3333777733337777
  | 1, 3 => 0x55005500ff00ff0055005500550055005500550000000000505050505050505044444444cccccccc44444444444444443f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c
  | 1, 4 => 0x55555555444444445555555500000000555555005555550055555050555550505555444455554444555500005555000055505550555055505544554455445544
  | 1, 5 => 0x5555555577777777555555555f5f5f5f5555555555ff55ff555555555555ffff5555555555555555555555555555000055555555550055005555555550505050
  | 1, 6 => 0x5555ffff5555ffff5555aaaa5555aaaa555577775555777755555f5f55555f5f555555ff555555ff55555555ffffffff55555555cccccccc55555555aaaaaaaa
  | 1, 7 => 0x575757575757575755ff55ffffffffff55ff55ff55ff55ff55ff55ff00ff00ff55ff55ff0000000055aa55aa55aa55aa5577557755775577555f555f555f555f
  | 1, 8 => 0x8888888800000000888800008888000088008800880088008080808080808080777777777777777766666666666666665f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a
  | 1, 9 => 0xa0a0a0a000000000a0a00000a0a00000a000a000a000a00099999999999999998a8a8a8a8a8a8a8a8888aaaa8888aaaa88888888cccccccc8888888888888888
  | 1, 10 => 0xaa00aa0088008800aa00aa0000000000aa000000aa000000a8a8a8a8a8a8a8a8a5a5a5a5a5a5a5a5a0a0aaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a0a0a080808080
  | 1, 11 => 0xaa0aaa0aaa0aaa0aaa00aaaaaa00aaaaaa00aa00ffffffffaa00aa00ff00ff00aa00aa00aaaaaaaaaa00aa00aa00aa00aa00aa00aa000000aa00aa00a000a000
  | 1, 12 => 0xaa88aa88aa88aa88aa88aa88aa00aa00aa88aa8888888888aa88aa8800000000aa88aa00aa88aa00aa80aa80aa80aa80aa55aa55aa55aa55aa22aa22aa22aa22
  | 1, 13 => 0xaaaa000000000000aaa8aaa8aaa8aaa8aaa0aaa0aaa0aaa0aaa0aaa0aa80aa80aaa0aaa0aa00aa00aaa0aaa0a0a0a0a0aaa0aaa000000000aaa0aa00aaa0aa00
  | 1, 14 => 0xaaaaaa00aaaa0000aaaaaa00aa00aa00aaaaaa0000000000aaaaa0a0aaaaa0a0aaaa8888aaaa8888aaaa5555aaaa5555aaaa0a0aaaaa0a0aaaaa0000aaaa0000
  | 1, 15 => 0xaaaaaaaa22222222aaaaaaaa0a0a0a0aaaaaaaaa00aa00aaaaaaaaaa0000aaaaaaaaaaaa00000000aaaaaaa0aaaaaaa0aaaaaa88aaaaaa88aaaaaa00aaaaaa00
  | 2, 0 => 0xaaaaaaaa88888888aaaaaaaa88880000aaaaaaaa88008800aaaaaaaa80808080aaaaaaaa80800000aaaaaaaa80008000aaaaaaaa55555555aaaaaaaa33333333
  | 2, 1 => 0xaaaaaaaaaaa0aaa0aaaaaaaaaa88aa88aaaaaaaaaa00aa00aaaaaaaaaa000000aaaaaaaaa8a8a8a8aaaaaaaaa0a0a0a0aaaaaaaaa0a00000aaaaaaaaa000a000
  | 2, 2 => 0xaaaaaaaaafafafafaaaaaaaaaaffaaffaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0aaaaaaaaaaaa8888aaaaaaaaaaaa0000
  | 2, 3 => 0xaaaaaaffaaaaaaffaaaaaaaaffffffffaaaaaaaaffffaaaaaaaaaaaaffaaffaaaaaaaaaafafafafaaaaaaaaaeeeeeeeeaaaaaaaaccccccccaaaaaaaabbbbbbbb
  | 2, 4 => 0xaaffaaff00000000aaffaaaaaaffaaaaaafaaafaaafaaafaaaeeaaeeaaeeaaeeaabbaabbaabbaabbaaafaaafaaafaaafaaaaffffaaaaffffaaaafafaaaaafafa
  | 2, 5 => 0xbabababababababababababa30303030afafafafafafafafafafaaaaafafaaaaaaffaaffffffffffaaffaaffaaffaaffaaffaaffaaaaaaaaaaffaaff00ff00ff
  | 2, 6 => 0xc0c0c0c0c0c0c0c0c0c0c0c000000000c0c0c000c0c0c000c0c00000c0c00000c000c000c000c000bbbbbbbbbbbbbbbbbbbbbbbb33333333bbbbaaaabbbbaaaa
  | 2, 7 => 0xc5c5c5c5c5c5c5c5c4c4c4c4c4c4c4c4c3c3c3c3c3c3c3c3c0ccc0ccc0ccc0ccc0c0f0f0c0c0f0f0c0c0f0f0c0c0c0c0c0c0ccccc0c0ccccc0c0c0c0cccccccc
  | 2, 8 => 0xcc00cc0000000000cc000000cc000000cacacacacacacacac8c8c8c8c8c8c8c8c8c8c8c8c0c0c0c0c8c8c0c0c8c8c0c0c8c0c8c0c8c0c8c0c8c0c8c0c0c0c0c0
  | 2, 9 => 0xccc0ccc0ccc0ccc0ccc0ccc0c0c0c0c0ccc0cc00ccc0cc00ccc0c0c0ccc0c0c0cc88cc88cc88cc88cc33cc33cc33cc33cc00cc00cccccccccc00cc00cc00cc00
  | 2, 10 => 0xccccc0c0c0c0c0c0ccccc000ccccc000cccc8888cccc8888cccc3333cccc3333cccc0000cccccccccccc0000cccc0000cccc000000000000ccc8ccc8ccc8ccc8
  | 2, 11 => 0xcccccccc88888888cccccccc33333333cccccccc00000000ccccccc0ccccccc0cccccc88cccccc88cccccc00cccccc00ccccc8c8ccccc8c8ccccc0c0ccccc0c0
  | 2, 12 => 0xcccccccccccccccccccccccccccccc00ccccccccccccc0c0cccccccccccc0000ccccccccccc0ccc0cccccccccc00cc00ccccccccc8c8c8c8ccccccccc0c0c0c0
  | 2, 13 => 0xccffccffcccccccccccfcccfcccfcccfccccffffccccffffccccffffcccccccccccccfcfcccccfcfccccccffccccccffccccccccffffffffcccccccccfcfcfcf
  | 2, 14 => 0xd5d5d5d5c0c0c0c0cfcfcfcfcfcfcfcfcfcfcfcfcccccccccfcfcccccfcfcccccfcccfcccfcccfcccececececececececdcdcdcdcdcdcdcdccffccffccffccff
  | 2, 15 => 0xe0e0e0e0e0e0e0e0e0e0e0e0c0c0c0c0ddddddddddddddddddddddddccccccccdddddddd55555555dddd5555dddd5555dd55dd55dd55dd55d5d5d5d5d5d5d5d5
  | 3, 0 => 0xeaeaaaaac0c00000eaea0000c0c00000eac0eac0eac0eac0eac0eac0c0c0c0c0eaaaeaaaeaaaeaaaeaaaeaaac000c000ea00ea00ea00ea00ea00ea00c000c000
  | 3, 1 => 0xeaeaeaeaeac0c0c0eaeaeaeac8c8c8c8eaeaeaeac0c0c0c0eaeaeaeaaaaaaaaaeaeaeaea00000000eaeaeaaac0c0c000eaeaea00c0c0c000eaeaaaaaeaeaaaaa
  | 3, 2 => 0xeeccaa00eeccaa00eeaaeeaaeeaaeeaaeeaaaaaaeeaaaaaaee00ee00ee00ee00ee00aa00ee00aa00ececececececececececececcccccccceaeaeaeaeaeaeaea
  | 3, 3 => 0xeeeeaaaaeeeeaaaaeeeeaaaacccc0000eeeeaaaaaaaaaaaaeeeeaaaa00000000eeee0000eeee0000eecceecceecceecceecceecccccccccceecccccceecccccc
  | 3, 4 => 0xeeeeeeeeeeeeeeeeeeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeee00000000eeeeeaeaeeeeeaeaeeeeeaeaccccc0c0eeeecccceeeecccceeeecccccccccccc
  | 3, 5 => 0xf0c0f0c0c0c0c0c0f0c0c0c0f0c0c0c0f0a0f0a0f0a0f0a0f00ff00ff00ff00ff000f000f000f000f000f000c000c000f000f00000000000f0000000f0000000
  | 3, 6 => 0xf0f0c0c0f0f0c0c0f0f0c0c0c0c0c0c0f0f0a0a0f0f0a0a0f0f00f0ff0f00f0ff0f00000f0f00000f0f00000c0c00000f0f0000000000000f0c0f0c0f0c0f0c0
  | 3, 7 => 0xf0f0f0f0e0e0e0e0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c000f0f0f0f0a0a0a0a0f0f0f0f030303030f0f0f0f00f0f0f0ff0f0f0f000000000f0f0f000f0f0f000
  | 3, 8 => 0xf0f0f0f0f3f3f3f3f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f0f0f0f0c0c0f0f0f0f0f0f00000f0f0f0f0f0c0f0c0f0f0f0f0f0c0c0c0f0f0f0f0f000f000
  | 3, 9 => 0xf333f333f333f333f0fff0fff0fff0fff0fff0ff00ff00fff0f0fffff0f0fffff0f0ffff0000fffff0f0fafaf0f0fafaf0f0f5f5f0f0f5f5f0f0f0f0ffffffff
  | 3, 10 => 0xf5f5f5f500000000f5f55555f5f55555f5f0f5f0f5f0f5f0f555f555f555f555f500f500f500f500f3f3f3f3f3f3f3f3f3f3f3f333333333f3f3f0f0f3f3f0f0
  | 3, 11 => 0xf8f8f8f8f8f8f8f8f5fff5fff5fff5fff5f5f5f5fffffffff5f5f5f5f5f5f5f5f5f5f5f5f0f0f0f0f5f5f5f5d5d5d5d5f5f5f5f5c4c4c4c4f5f5f5f555555555
  | 3, 12 => 0xfaaaaaaafaaaaaaafa00fa00ff00ff00fa00fa00fa00fa00fa00fa00f000f000fa00fa00ea00ea00fa00fa00aa00aa00fa00fa0000000000fa00aa00fa00aa00
  | 3, 13 => 0xfaeafaeafaeafaeafac8fac8fac8fac8fac8fac8c8c8c8c8faaafaaafaaafaaafaaafaaaf000f000faaafaaaeaaaeaaafaaafaaaaaaaaaaafaaafaaa00000000
  | 3, 14 => 0xfaf0faf0f0f0f0f0faf0faf0eac0eac0faf0faf0c8c0c8c0faf0faf0c0c0c0c0faf0faf0aa00aa00faf0faf000000000faf0f0f0faf0f0f0faf0aa00faf0aa00
  | 3, 15 => 0xfafaaaaaeaeaaaaafafaaaaaaaaaaaaafafaaaaa00000000fafa0000fafa0000faf8faf8faf8faf8faf0faf0faf0faf0faf0faf0faf0f0f0faf0faf0fa00fa00
  | 4, 0 => 0xfafafaf0f0f0f0f0fafafaaafafafaaafafafa00fafafa00fafaf0f0fafaf0f0fafaf0f0f0f0f0f0fafaeaeafafaeaeafafaaaaafafaaaaafafaaaaaf0f00000
  | 4, 1 => 0xfafafafaeaeaeaeafafafafac8c8c8c8fafafafac0c0c0c0fafafafaaaaaaaaafafafafa50505050fafafafa32323232fafafafa00000000fafafaf0fafafaf0
  | 4, 2 => 0xfafafafafafaf0f0fafafafafafaaaaafafafafafafa0000fafafafafaf0faf0fafafafafaaafaaafafafafafa00fa00fafafafaf8f8f8f8fafafafaf0f0f0f0
  | 4, 3 => 0xfcccfcccfcccfcccfcccfcccccccccccfcccccccfcccccccfc00fc00fc00fc00fafffafffafffafffafffaff00000000fafafafafffffffffafafafafafafafa
  | 4, 4 => 0xfcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0fcfcccccfcfcccccfcfcccccccccccccfcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0f0f0fcf0f0f0
  | 4, 5 => 0xff00000000000000fefefefefefefefefefefefeccccccccfefefafafefefafafefeaaaafefeaaaafcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfccccccccc
  | 4, 6 => 0xff00aa00ff00aa00ff00aa00ff000000ff00aa00aa00aa00ff00aa0000000000ff005500ff005500ff0000ffff0000ffff000000ffffffffff000000ff000000
  | 4, 7 => 0xff00fa00ff00ea00ff00f000ff00f000ff00ee00ff00ee00ff00ea00ff00ea00ff00ea00ff00c000ff00cc00ff00cc00ff00c000ff00c000ff00aa00ff00ff00
  | 4, 8 => 0xff00ff00f000f000ff00ff00cc00cc00ff00ff00c000c000ff00ff00aa00aa00ff00ff0000ff00ffff00ff0000000000ff00fa00ff00fa00ff00fa00ff00f000
  | 4, 9 => 0xff0fff0fff0fff0fff0f0f0fff0f0f0fff00ffffff00ffffff00ff00ffffffffff00ff00ff00ff00ff00ff00ff00f000ff00ff00ff00cc00ff00ff00ff000000
  | 4, 10 => 0xff88ff88ff88ff88ff55ff55ff55ff55ff55ff55ff00ff00ff55ff5555555555ff555555ff555555ff33ff33ff33ff33ff33ff3333333333ff333333ff333333
  | 4, 11 => 0xffaafaaaffaafaaaffaaaaaaffaaaaaaffaaaaaaff000000ffaaaaaaaaaaaaaaffaaaaaa00000000ffaa0000ffaa0000ffa0ffa0ffa0ffa0ffa0ffa0ff00ff00
  | 4, 12 => 0xffc0eac0ffc0c0c0ffc0c0c0ffc0c0c0ffaaffaaffaaffaaffaaffaaff00ff00ffaaffaaaaaaaaaaffaaffaa00000000ffaaff00ffaaff00ffaaff00ff00ff00
  | 4, 13 => 0xffccccccccccccccffccaa88ffccaa88ffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ffc0ffc0c0c0ffc0ffc0ff00ff00ffc0ffc0c0c0c0c0ffc0ff00ffc0ff00
  | 4, 14 => 0xffccffccffccffccffccffccffccccccffccffccff00ff00ffccffccccccccccffccffcc00000000ffccff00ffccff00ffccff00ff00ff00ffccccccffcccccc
  | 4, 15 => 0xfff0aaa0fff0aaa0fff00000fff00000ffeeffeeffeeffeeffeeffeeccccccccffeeaaaaffeeaaaaffeaffeaffc0ffc0ffeaff00ffc0ff00ffeaeaeaffc0c0c0
  | 5, 0 => 0xfff0ff00ff00ff00fff0faf0fff0faf0fff0faf0fff0f0f0fff0faf0f0f0f0f0fff0f0f0fff0f0f0fff0f0f0ffc0c0c0fff0f0f0f0f0f0f0fff0f0f0ccc0c0c0
  | 5, 1 => 0xfff0fff0fff0fff0fff0fff0ffc0ffc0fff0fff0ff00ff00fff0fff0f0f0f0f0fff0fff0ccc0ccc0fff0fff000000000fff0ff00fff0ff00fff0ff00ffc0ff00
  | 5, 2 => 0xffff0000aaaa0000ffff00000000ffffffff000000000000fffcfffcfffcfffcfffcfffcccccccccfffafffafffafffafffafafafffafafafffaaaaafffaaaaa
  | 5, 3 => 0xffff00ff00ff00ffffff0000ffffffffffff0000ffff0000ffff0000fff00000ffff0000ffcc0000ffff0000ff000000ffff0000f0f00000ffff0000cccc0000
  | 5, 4 => 0xffff5500ffff5500ffff3333ffff3333ffff333333333333ffff0f0fffff0f0fffff0f0f0f0f0f0fffff0a0affff0a0affff0505ffff0505ffff00ffffff00ff
  | 5, 5 => 0xffffa0a0ffff0000ffff8888ffff8888ffff55ffffff55ffffff5555ffffffffffff5555ffff5555ffff5555ffff0000ffff555555555555ffff555500000000
  | 5, 6 => 0xffffaaa0ffffaaa0ffffaaa0ffff0000ffffaa88ffffaa88ffffaa00ffffaa00ffffaa00ffff0000ffffaa00aa00aa00ffffaa0000000000ffffa0a0ffffa0a0
  | 5, 7 => 0xffffaaaaffaaaaaaffffaaaaff00aa00ffffaaaafafaaaaaffffaaaaf0f0a0a0ffffaaaaeeeeaaaaffffaaaacccc8888ffffaaaaaaaaaaaaffffaaaa00000000
  | 5, 8 => 0xffffc000ffffc000ffffaaffffffaaffffffaaaaffffffffffffaaaaffffaaaaffffaaaaffffaa00ffffaaaaffffa0a0ffffaaaaffff8888ffffaaaaffff0000
  | 5, 9 => 0xffffccccffff0000ffffccccffccccccffffccccccccccccffffcccc00000000ffffcc00ffffcc00ffffc0c0ffffc0c0ffffc0c0ffff0000ffffc0c0c0c0c0c0
  | 5, 10 => 0xffffeeeeffffeeeeffffeeeeccccccccffffeaeaffffeaeaffffeaeaffffc0c0ffffeaeac0c0c0c0ffffea00ffffea00ffffea00ffffc000ffffccccffffcccc
  | 5, 11 => 0xfffff0f0ff00f000fffff0f0f0f0f0f0fffff0f0ccccc0c0fffff0f0c0c0c0c0fffff0f000000000fffff000fffff000fffff000ffffc000fffff000ffff0000
  | 5, 12 => 0xfffffaaafffffaaafffffa00fffffa00fffffa00ffff0000fffff5f5fffff5f5fffff0f0fffff0f0fffff0f0ffffc0c0fffff0f0ffff0000fffff0f0fff0f0f0
  | 5, 13 => 0xfffffafaccccc8c8fffffafac0c0c0c0fffffafaaaaaaaaafffffafa00000000fffffaf0fffffaf0fffffaf0ffff0000fffffaf0f0f0f0f0fffffaf000000000
  | 5, 14 => 0xfffffafafffffafafffffafafffff0f0fffffafaffffeaeafffffafaffffaaaafffffafaffff0000fffffafaff00fa00fffffafafafafafafffffafaf0f0f0f0
  | 5, 15 => 0xffffff00ffff0000ffffff00ff00ff00ffffff00cccccc00ffffff00c0c0c000ffffff0000000000fffffefeccccccccfffffcfcfffffcfcfffffcfccccccccc
  | 6, 0 => 0xfffffff0fffffff0fffffff0ff00ff00fffffff000000000ffffffccffffffccffffffccccccccccffffffaaffffffaaffffffaaff00ff00ffffff00ffffff00
  | 6, 1 => 0xffffffff33333333ffffffff30303030ffffffff0f0f0f0fffffffff00ff00ffffffffff0000ffffffffffff00005555ffffffff00000000fffffffaff00ff00
  | 6, 2 => 0xffffffffaa00aa00ffffffffaa000000ffffffffa0a0a0a0ffffffff88888888ffffffff55555555ffffffff50505050ffffffff44444444ffffffff3f3f3f3f
  | 6, 3 => 0xffffffffcc000000ffffffffc8c8c8c8ffffffffc0c0c0c0ffffffffc0c0c000ffffffffc0c00000ffffffffc000c000ffffffffaaaaaaaaffffffffaaaa0000
  | 6, 4 => 0xffffffffccccccccffffffffcccccc00ffffffffccccc0c0ffffffffccccc000ffffffffcccc0000ffffffffccc0ccc0ffffffffccc0cc00ffffffffcc00cc00
  | 6, 5 => 0xfffffffffafafafafffffffffa00fa00fffffffff0f0f0f0fffffffff0f00000fffffffff000f000fffffffff0000000ffffffffeeeeeeeeffffffffcfcfcfcf
  | 6, 6 => 0xfffffffffff0fff0ffffffffffccffccffffffffffccccccffffffffffaaffaaffffffffff00ff00ffffffffff00c000ffffffffff000000fffffffffcfcfcfc
  | 6, 7 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffaaaaffffffffffff0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xbbae192cf33acdbe3cceea4dcee1b4e4b3cce9d7d0f1dbaa4b3
  | 4, 0, 0 => 0x309a76416f9000c76e192cda4c6a9d92dc6635400c26d9a39144c269d92dbd3ed400cce9d7c937400309b864b635000c76e145042400309ace4b6f9000b6e9d92d8d4c269d92dc6625731a764b7e9375002febcdc659d000ccee5719674c269d9e5c6635400ccf27a75f74
  | 4, 0, 1 => 0xc269d92dc6629400a75be3700e400309a764b7d1000cceb39d1c64cc69d92dc663d709a763b7198d50031da768d831000b86b892d3740029d92dbe49d309b464b7198d50031db864b2ad000c769d92df34c269d9e24b719400c76e192e0c4002d3a764b6e5000c76e192d044
  | 4, 0, 2 => 0xc269d99a4b7e9400b6ec092d37400309c0282451000ba29d92d3740031db864b451309a768e92e0d50031db864b861309b8a9d92e0d50031d92d14055309b1e4b7198d50031db864b3ed000c269d6f8dc40031db864b641000b864b45006400333a76747dd331a764b7198d5
  | 4, 0, 3 => 0xc269d8edc64dd400bb29d92dbe40029d6f927109000c26e2a21144c26d192dc64dd400cc6e67196740031da764b7c9000cceea71967400333a75be359000c769da361840031db86c492d000ce2dc92d14400309baa4b4dd309a766792dc6500309a763f6f9000c6ee292d144
  | 4, 0, 4 => 0xbb2e192d37400333c769d7e9000ccf27acdc640031db868d45131ba764b7198d5c269d9a1c6635400c76f4b864b4
  | 5, 0, 0 => 0x32cc9ee392d145c7709a764b71981600309a764b719a250031db864b59d14500309b8e9d92d8d5c9309a764b71914600309a764b59cd35002e8a764b719675c269d92dc641ca7600309a76886f914500309a768e6a914500309a764b59cc050029d90dc659d14500309a764b2ac6b500309a764b835c6500331c025e719675
  | 5, 0, 1 => 0x31aa764b6f9145002eca764b718895002f3a564b7196750030992d3a4502d50029d719672f00e5002dbb024b71967500309a764b7e56750031da764b7198b500309a764b835be500309a764b7dd405c269da3a4b6f8fb600309a764b7192e50031aa766c71914500309a768f7ad67500309ada4b719675c2700a764b7198d6
  | 5, 0, 2 => 0xce31db8e4b4dd146c26b8a764b7195a600309a764b6f99f500309ba69d92d6750031da75b945042500309a75c659c45500309bf630719145c7709b1e4b7191460031d92db94502d500333c769d718da500309abe4b84167500309a764b6f8af50029d718dc3240e500338bfab971967500309a765e92dbe50029d92dbe3ec0e5
  | 5, 0, 3 => 0x31da764b70d14500309a75ac59d14500309a764b771be500309a764b718cc5c269d92dbe368ab600309ace4b7199950030992dc659c20500333c26b371967500309a764b6f8f850029d92e186f80e500309a764b6f990500327a75c649c42500309a763e7e967500338a564b6f914500309a764b6e58d500309a768d831375
  | 5, 0, 4 => 0x309a765884167500309a764b78dbe50031da764b6e4da500309baa4b71967500309a76496f914500309a75c6370c9500309a764b6f8fb5002dba764b4dcfb5c26caa764b7198d600309a764b6f8d650030992dc659cf2500309a75c659cbc500327bb29d92dc65c269d9764b71937600309b8e9d90537500309a764b718c25
  | 5, 0, 5 => 0xcc69d92dc64dcda600309a764b861be500309b864b6413750031da764b701145cce9d825e571967600309a764b829c650031da764b6e5045c269d99a4b718fb6ccf1da766c71914600309a764b7dd99500333c269d7dd67500309a768f7916750031da768d71914500309a75c645094500309a764b6f8515c82b8a764b719676
  | 5, 0, 6 => 0xc9f09b12ab92dc6600309b864b4dcfb500309ace4b719a65c269d71967370ab600309a764b83cd0500309a764b719845ccf1da764b6f914600309b9a307196750029d92dbe4500e5002eca764b719375c269d92dbe41cab600309c02306f914500309a764b7a9be50031da764b831b9500309a764b718b1500309b664b6f9145
  | 5, 0, 7 => 0x2eca764b71958500309ace64719675ccf1dc029d7191460029d718dc0380a500309a764b3ec6b500331ad24b7196750032da764b7c9675c269d92dc64d4fb60030992d37450155c6a9d92dc64dcfb60029d92e0e7180e5003096f9141082d5c269d92dbe450076ccf09a763771937600309a768292d14500309a764b7d9be5
  | 5, 0, 8 => 0x2f0a764b6e56750030992dbe3682d500309a764b769be5002e192d374500e5002eca764b71967500309a764b8ddbe500309a764b6f9145c26f2a764b71967600309a764b59c5750030992dc659cb6500309a764b6f8bd500309a764b7dda65ccf09a764b7e937600309b864b861375c269d92dc663533600309ace4b718895
  | 5, 0, 9 => 0x309a764b6fd0750029d92d141ac0e50032db864b8a114500309a76647dd675c26d4a764b71937600309a764b839c6500309bae9d92d37500309a75be368425001c659cdc0b40e500309a764b6f5145c269d92dc66358660031da764b6e4ab50031db869d92d145c26c0aae4b71967600309a764b8606b50029d92e0f6f80e5
  | 5, 0, 10 => 0x30992dc64509150029d869c659c42500309a764b7198e500327c26b392dc6500309a764b7e960500309a764b6f823500309c023671967500309b024b80d67500309a75c63700a500309a764b805be50029d92dc66340e500309a764b6f911500309a756745071500309a764b7dc895c269d92dfa4dcab60029d719673740c5
  | 5, 0, 11 => 0x309719673702d500309b7ac092d67500309a76417188950030992dbe41c2d500309b029d92dbe500309a764b83dbe5c26b4aae4b719676ccf09a75f871967600309a768092d145002c4a764b6f80e500309a764b839be5c831da764b719146003098c9c659d14500331c02c47196750031dc269d92dfa500309b864b4dd145
  | 5, 0, 12 => 0x309a764b6f92a50032db868d59d14500309a764b838d150032ba764b6f914500309a764b7198d5002ecb864b71967500309b864b6f9145c269d92dbe41caf6003097196745047500327c269d92df7500309a75be41c42500309a764b4506b500309a764b719005c26e3a764b63537600309a764b7b5c65c269d92dc6609376
  | 5, 0, 13 => 0x309b964b71967500309a76377195a50024b719674502e5c26fca764b71914600309a6e4671914500333a7669719145002eca764b59c6a5ccf09a75c6605376002b392dc659c0e500309a764b6f8a65ce309b8a4b6f9146002eca764b719595c6e9d92dc64dd03600309ace4b719375cca9d92dc64dd146c269d92dc6635486
  | 5, 0, 14 => 0xc269d9ea4b7198d6ce333a764b6f91460031db264b719145ccf09a75e47196760030992dbe2ac2d500309a764b7187b500327c269d905c6500309b129d92dbe500309a764b8386a50030992db459d14500309ae29d92dbe500309ad29d92dbe500331a764b6f914500309a764b7ed3750029d92dc64508c5002b8a764b6e5375
  | 5, 0, 15 => 0x309b1e6c7191450030992dfa4dc2d500309ace4b719675c7709a764b795c66c269d92dc64dc67600309a764b8617e500309a764b83c6b5ccf09c02c071967600309a764b6f85c5c269d92e307e93760029d92df759c0e500309a75be2ac425c26e3a764b63567600309a764b7dd375c269d95a4b6f914600333a764b6f8fb5
  | 5, 1, 0 => 0x309a764b7194550031da764b6e59050029d92dc659cb0500338aca4b71967500309a764b6346a500331c028359d1450029d92db945006500309a768d8613750029d905c659c0e500309b86c492d37500309a7641719375c8709a764b71914600309a75fa4dc42500338b7acd92d145cc69d92dfa71967600309bbe9d92dc65
  | 5, 1, 1 => 0xc269d92dc6534fb600309a764b7c93750031da764b6e4fb500309a764b6f8e7500333a7674718d65c269d92dc663580600309a764b6f84f500309a764b7e899500333c269d6f8da5c269d92dc659ce1600309b129d92c6b5c269d92dbe3ecab6002eca764b71944500309aea9d92dbe500309a764b7dd675c269d92dbe450a76
  | 5, 1, 2 => 0xcc69d92dc64dcfb600309a764b81d675c269d92e0b71967600309a764b6f918500338b6e4b4dd14500309a768f79537500309a7641719675c8f20a764b71914600333a75f2719675c269d92e186f8ab6c26e3a764b61537600309a764b6f90b500309a7641719585cce9d92e0971937600309a764b841be500309b4e9d92dc65
  | 5, 1, 3 => 0x2dea764b825675ccf09a764b839c66c269d92dbe4504a600309a768d6f9145002dba764b84167500338bfac4719675c269d92dbe45036600309a764b718525002ecb7a9d92d675cceeca764b71967600309b729d92d145cc69d92dc64dd0c600309ace4b59c6a5c6a9d92dc64dd02600333bfec47196750031da764b861b95
  | 5, 1, 4 => 0x29d718dc2240e50031db6e9d92d1450030992dbe3ec2d5c269d92e0e718ab600309bd2e192d3750031da764b6e5145c26c792dc64dcfb6c269d8e5c64dcda600309a764b4e914500309a764b6f9105bb29d92dc659cab6c269d92dbe450ab6c269d9ae4b71914600309a764b5146a500309a764b7051450031da764b825c65
  | 5, 1, 5 => 0x309a763d719555ccf09a764b7198d600309bfac0719675002ecb8e4b6cd675ccf09c029d6f9146c26e2a764b6f8da6c26d2a764b71937600309a764159c6a500309a75be3ec42500309b868d4dd14500309b864b84167500327a764b71927500309a764b7fdbe500309bde9d92dbe500309a764171959500309a764b6f8ec5
  | 5, 1, 6 => 0x309b864b581145c9b09a764b718fb600309a75c6529145c269d92e0f6f8ab600309a764b4f5145c2700b024b71937600331a75e571967500000c76e192d14400309a764b7b1be500333a75e1719675ccf00a76097196760030992e186f82d5c26e192d37450ab600309b8ec092d37500333c269d7e937500338cceb4719675
  | 5, 1, 7 => 0xc269d92dc6634ab6c269d92e097195a600309a764b719775c269d92dc66353460031dc26e192d14500309a75c63708950029d6f9141080e500327a75c63700e500309a764b6f81b5c22eca764b7196760029692dc659d14500309c02839c1145c26e2a768e92d14600309c025d71967500309a76186f84250024b6f9140b40e5
  | 5, 1, 8 => 0x29d92dc64640e500309a764b845be50029d8e1c659c0e500338b224b71914500309a764b7d5c6500331a764b70514500333a76426f91450031db864b6e5145c771aa764b71914600309a764b821375c26e2a764b6f907600309a764b6f8ed50029d71967450435c4f09a764b6f9146ccf27c269d795c660029d92dc6579145
  | 5, 1, 9 => 0x309a75be45042500309b069d92dbe500309b8e4b80167500327c269d718dc500309a764b8417e500309a764b4dc5650029d719373700e500309a764b6f85d5c26caa764b7e937600309a7641719445002ec92dc659c2d50031ca764b7191450030992dbe4502d50029d92dbe3680e5c26c4a764b6f8ab600338bfade59d145
  | 5, 1, 10 => 0x29d799c659c0e50029d92dc659d01500309a760e71842500309a76377195b5c269d9924b7198d6c26b392dc659cab6c269d92e3671937600309c026671914500309a768692d375c7309a764b71914600309a6249719145ccf09a75e57193760030992e0e7182d5002eca75c659c42500309a763c7193750031db129d92db95
  | 5, 1, 11 => 0x338c76e392d1450029d92dbe41c0e5c269d92dc659d01600309a7683905675c269d92dc661d37600309a764b6f8da500309ace7492dc65c26d4a764b7198d600309a764b7191950029d92dbe4780e50032ca764b6f9145002e1ae24b719675cce9d92e0971944600309a763871967500309a764b4509850030992dbe0b4235
  | 5, 1, 12 => 0x31da766a71914500309a764b6f904500309b8a4b6c9145c269d92e307198d600309a763c71967500309a76866ad67500309b8537450425c269d92df759cab60029d719673700e500309a76656f8da500309a764b6f89e50030992e0f6f82d500309a764b6f8a7500309a75c64dcdc500309a768379567500309a764b795be5
  | 5, 1, 13 => 0x309a75c6634425002fabb29d92dc65c269d92dc663552600309a768d84167500309a75141ac42500309a767492df7500309a75e671967500309a764b831be500309a764b1ac5d50030992dc66342d5c269d719673700760029d92e1a71967500309aae9d92dbe50030992d141ac2d5c269d99a4b718da600309a760f6f8425
  | 5, 1, 14 => 0xccf09a768e6f914600309a75c659cdc500309b124b6f82d5002eca764171967500309bfa9d6f91450029d92dbe2ac0e50031ba764b6f914500309a764b6f907500309b864b4dcda5c269d905c659cab600309b864b45099500309a75be4a84250030992d674506f500309bd69d92dbe500309aee9d92dbe500309a764b6f91e5
  | 5, 1, 15 => 0x317ace4b71967500309a768492d675c26e6a764b71937600309a75c659ce15c7709a764b8ddc6600309a764b3686b500309a764b6f8b2500309b129d6f8425002fea760971967500333ace4271967500309a764b6f8d7500309b0260719675002ecb8e9d92d37500319a764b6f8fb500316ad24b71967500309b124b6f8f05
  | 5, 2, 0 => 0x309a766e71948500333a76427dd675c269d92dbe45073600309a764b6f8ab50031da768d6e5145c9b09b129d92dc660029d59cdc1a80e500309acdc659c42500309ae69d92dbe50030992dc6551145ce31db2a4b71914600309a764071967500309b8e416cd67500309b864b8313750029d92dfa4dc0e500309a768592d675
  | 5, 2, 1 => 0x31db864b4dd14500309b2a6871914500309a764b6f90d500309a764b7193f500309a75f759c42500309a764b7e93750029d92d674506c500309a75c659cba5c269d92dc64f514600309a764b41c6b50031db864b7191450030992df759c2d5c269d92dc66ad8d60031ea764b825c650029d92dc659c1250032dc9ee192d145
  | 5, 2, 2 => 0x309a764b6f90e5c269d92dc667937600309a764b71897500309b864b4dcab500309ace4b7dd67500309a764b7e9be500309a764b6f90a500338ac64b719675c26e2a764b6f8fb6c269d92dc660137600309a75673706a5c269d9b24b7198d60031bb2a4b71914500309a764b765c6500309a764b825be500309a764b7cd375
  | 5, 2, 3 => 0xc6e9d92dc64dcfb600333c9e9d718d6500309a764b7e9585c269d9a1c64dcfb600309a6e4b6f914500338c9ede92d1450029d92dba59d1450031da764b4506d500309905c659c2d5
  | 6, 0, 0 => 0x309a764b7f5c659db33c269d92e1871944700309a764b6f9a7451800c269d92dc64500a600309b124b718f0225800c9f09a764b711146c269d92dc659d141d9c00c269d92dc659cd86c26e192dc659d142adc00a75c659d141080e600309a763a71967369800c26e3b024b71967600309b124b718890b5800c269d92dc662137600327c269d995c6369800c269d92dc659d096
  | 6, 0, 1 => 0xc269d92dc659d2a2adc00cceffa75c659d14600309a767692dc6451800c26cda764b4506a600309a764b7192f1fd800c7709b129d92dc6600309a764b719a3561800c26deb129d92d67600309a764b71967419800cb6dba764b59d14600309abe4b719673ed800c6709a764b6f914600319a764b718fb225800c2677719484502d600309a764b75dc659d800c269d92dc659ceb6
  | 6, 0, 2 => 0x309a764b7dd673ed800c26c4a768d71967600309a768f7b1ab59d800c269d92dc663514600309a76778e9c6451b09a766c92dc64dcfb700309a764b7dd67359800c9f09aae9d92dc66c269d92dc659d14281c00c269d92dc62c889600309b129d71889109800c269d92dc6698ab6c4f09a764b71967451c00c269d92dc659d2f60030992dc66f9140b5b09b129d92dc659c367
  | 6, 0, 3 => 0x30992dc64dc2d08d800c269d719be45042600309a764b71967491800c269d92dc668d67600327c269d92e0c719800cce9d909c659d14600319a764b825c659d800c269d92dc645062600309a764b59d101a9800c269d92dc659c59600309a764b76dc659d800c269d92dc659ced6c26b4a764b719674ddc00c269d92dc65104f6c26c4a764b71967129c00c269d92dc6368056
  | 6, 0, 4 => 0x309b8e7e92d67451800c9f0992d141a82d600309b36c4a764b719800c269d92e426f914600309a764b6f9aa451800c26a1a764b71967600327c269d92dbe369800c269d92dc659cfd600309a764b71967499800c269d92e1e7191460024b719670b423039800c269d9c24b4506a60030992dc6561140b5800c2703a764b71914600309a764b7196c451800c269d92dc64c5146
  | 6, 0, 5 => 0x327c269d7192a109b09ad29d92dc659cab70030992dc659cbd0b5800c27008c1c659cda600309a764b845c659db31a764b71967450ab700327c26bba764b719800c269d92dc645099600327c269d92dc6479800c26b3a764b71967600309a764b368891a9b09a764b7197c450ab70029d92dc64dd1e039800c269d92e1859c5c600338bfa9d71967451800ce2fea55c659d146
  | 6, 0, 6 => 0x30992dc659d140b5b09b129d92dc64dc6a70029d92dc659cda039800c26e3a764b64137600309a767492d141a9800c269d7195845042600309a764b6f95d451800c26b9a764b71889600309a764b7199e59d800c264b719141fc2d600309a764b71937369800c264b59cfb1a82d6c26c4a764b719672adc00c269d92dc659c1a6ce31da764b71937451f09ae29d92dc659cab7
  | 6, 0, 7 => 0x29d92dc654d14039800c269d719674a839600327c269d92dc641d800c269d92de571937600309a764b7716713d800c264b861673442d600309b129d92dbe451b09a764b7b1c659c58700331a767092dc6451800c264b8ddc659c2d600309a764b821c659d800c9f09a75141a84260030fc269d92dc6451800c269d92dc667567600309bde9d92dc6565b09a764b861c6510ab7
  | 6, 0, 8 => 0x309a764b718ab225800c269d8f5c659d14600309a75c659cbd109800a764b795c659c0e600309b129d9c24b719800c26f7a764b59c6a600309b264b71937451800c9f09bfa9d71914600309a768192d67451800c9e9d92dc62ac0e60029d92d141a80e029800c2700719674504960029d71967478dc039800bb2c4a764b71967600309a764b719671e9800c269d92dbf59d146
  | 6, 0, 9 => 0x327c26c492dc63c1800a7665719673680e600309a764b719672f9800c26c1a764b719676c269d71967368ab279c00c269d92d762ac6a600309a768f6ad673b5800a764b719672780e600309a764b71941369800c269d719141fc42600309a766571937369800c269d59cfb1a842600309a764b7196748d800c9f09b124b7182d600309c029a71967451800c269d92dc64dc9e6
  | 6, 0, 10 => 0x30971967368420b5800c269d92dc64dd046c269d92dc659cda01dc00c26ab92dc659ca26c269d92dc659cab171c00c269d96e4b71967600309a767771948369800c269d8616734442600309a763771967109800c9e9d9ce4b71914600327c669d92dc63ed800c26fea75c659cfb600309a764b7198859d800c269d92dc65c914600309a75c659d14109800c3f09a764b718ff6
  | 6, 0, 11 => 0xc26e3a764b905c659df09a764b719c059cfb700309aae9d92dc64dd800c26cb92dc654914600309a764b719be369800c264b719394502d600309ad69d92dc659d800c9f09a764b718b2600327c26c4a75c6109b23c269d92dc652114700309a764b569141a9800cb709b864b59d14600309b8e9d92d373ed800c9f09a764b718d76c26c4a764b71967305c00c26c4a767492dc66
  | 6, 0, 12 => 0x338ae69592dc659d800c269d961c659cfb600309a764b71974451b09c029d92dc64dcfb7c269d92e18771672adc00c269d9464b719146c269d9b24b719673edc00c269d92def71967600309a924b59d14195b09a764b719673ec9a700309a764b7196717d800aae9d92dc659c0e6002c4a764b7180e029b09a764b71967450aa700309a766171967369b09a764b71967450a37
  | 6, 0, 13 => 0x309b8a9d92dbe451800c26e3b124b6cd6760032db864b6e567451800c269d92dc659c5660029d92e0c71967039b09aa69d92dc659d14700309a764b71967329800c26b392dc659d1460030992e01719670b5800c269d92e0c719376c269d92dc659d142fdc00c269d92dc641c05600309a764b7b1671a9b09a764b71967450537c26e3a764b795c659dc00c264b861671a82d6
  | 6, 0, 14 => 0x309a764b7193747980092d674506a0b40e60030992dbe59d140b5b09b8e9d92d674dcda700315a764b719673ed800c26c4a764b7195a600309a764b719a03ed800ce29592dc659cab600327c269d92cda1a9800c26f3a764b7196760030992d374506a0b5800c4e9d92dc659ca660030992dc659c2d08d800c269d92dc6560da600309a764b71967349800c268f6ad674502d6
  | 6, 0, 15 => 0x309a75c659d28109800c269d9a1c64dd14600309bfa9d861c659d800a75c659d2a1080e600309a7641861c659d800c9f09ae69d92dc6600327a764b7195d3ed800c269d92dc6434896c269d955c659d142adc00c9f09a764b6f907600309a760171967109800a764b719674780e6caf09a764b7b1c659dc00c269d719374a842600309a761859c6a109800c269d965c659cda6
  | 6, 1, 0 => 0x309a764b861c6201800c269d92dc64dd076c269d9c24b71914225c00c269d9b1c64cd14600309b8e9d92e184dd800c269d92e0971889600309a75374506a109800c269d92d671a81b600309a764b71967369800c2706a75c659d14600309a75c659c4208d800a764b719674700e600309a764b905c659db33c269d92e1071967700309a768692dc659d800c269d92dc63687f6
  | 6, 1, 1 => 0x2fea75c659d14039800c26e7a764b71967600309a764b795c659db27c269d92dc645073700327c269d92dc62ad800a764b7196741c0e600309a764b4506a029800c269da362871914600309a75c659d1e371800c26fea75c64dd1460029d92dc64dcab039800c269d92dd059d14600309a764b71953451800c6e9d92dc64dd1460029d59d141a842039800c269d6f967450426
  | 6, 1, 2 => 0xc269d92dc659d1e01dc00c269d995c659cda6c269d92dc6511142adc00c26af92dc659d14600309a764a71967451800c26c092dc659c2d600309a764b71967279800c26c492dc64dcf06002c5a764b71967039800c269d92dc659ca76002c492dc659c2d039800c269d92dfa71889600309a764b450991fd800c26c992dc659d14600309a764b7190a225800c26c492dc64dc2d6
  | 6, 1, 3 => 0x333c269d719673e1800ce309a764b6f914600309a7665795c659d800cb6c4a764b6e567600309a764b59ced1a9800c26f792dfc71967600309a764b71167451800c26c092dc659cf0600309a764b71998451800b124b719673c00e6c269d92dc659cfb1cdc00c269d71967450646002e3a764b4dd14039800c269d92ddd71967600309a764b6e5904dd800c669d92dc64dcfb6
  | 6, 1, 4 => 0x338c26de92d67451800c26c4a764b7180a600309a764b719140d1800c26c0a75c659c42600333c769d92dc6451800c269d92dc659ce5600333a764259d141a9800c269d92dc653cfb60029d92dc659cb2039800b129d719671080e6ccf09a75c659cda2adc00c269d92dc659d04600309a764b719372c9800c26c4a75c64dc42600309a764b7dd6745180000309a764b6f8fb5
  | 6, 1, 5 => 0xc269d92dc659ce72adf33c269d92dc658114700309a764b7199759d800c269d92dc659cfc600329c269d92dbe451800c269d92dc659d29600327a764b861c6575b09a764b719673ec9c700309a764b7196745d800c269d92dc66f9076c269d92e28719142adf1bc269d92dc64dd14700309a764b719674c1800c269d92de27196760030992dc659c2d0a5800c26aba764b719676
  | 6, 1, 6 => 0x30992dc659d2a0b5b09a764b841c659cab700333c269d71967359800c269d92d142646a600309a764b7e937369800c269d92dc659ca8600309a764b718ab015b13c26c4a764b71967700309a764b71967285800c269d92db94dcfb6cce9d92e18825c659dc00a764b7196747808600309a764b7c1c659d800c269d92dc659d0f60029d92dc64680e029800c269d92dde719676
  | 6, 1, 7 => 0x29d92d673686a039800c269d92dbe59cda600309bde9d92dc6511b09a764b7196745038700309b85c659d14109800c269d92dc64c87c60030992dc659ca60b5b20c269d92dc654914700309a764b4dcda1a9800c269d92dc655d146c269d92dc656914225c00c269d92dc6664fb600309a764b8d5c659d800c269da3dab59cda600309a764b71999359800c269d92e0c719676
  | 6, 1, 8 => 0x327c269d92dbe2adb33c7709a764b71914700309aee9d92dc659d800c9f09a764b41c6a600309a764b7191412d800c26b9a764b71937600309a764b71967479800c26f9a764b4dd1460029d92dc859d1402d800c269d92dc6640c8600327c269d92dc6435800c26a4a764b4dd14600333b129d909c659d800c3f09a764b4506a60030992d674506a0b5800c7b09a764b861c66
  | 6, 1, 9 => 0x309a767792dbe451800c26c4a764b71899600309c0230719672ad800c269d719672984260029d92dc6698fb039800c269d92dc659d1c600309a766871967451800c9f09a764b825c6600309a764b2ac891a9800c269d92dc65d8fb6002b9a764b71967039800c269da3a4b6f914600309a764b8adc659db09a764b861c659c73700309a75c659d2a109800c269d92dc659d2c6
  | 6, 1, 10 => 0x29d92dc659cab039b20c26c4a764b71967700309ade9d92dc659d800c9f09a764b7e9c6600309a764171967451800cc64b719674502d6c26caa764b719373edc00c6e9d92dc659d14600327c269d92dc6429800c269d92e187194f600309a764b7196741db09a764b7193745073700309a764b719372ad800c269d92d724506a600309a75674506a10980000309a764b861be5
  | 6, 1, 11 => 0x309b124b719673c18000029d92dbe4500e500309b8e9d92d37451800c269d719672f49e600309ad24b719673c1800c26c5a764b7196760030fc26c4a764b719800c9f09a764b7190e600309b124b719670b5800c269d92e1b719676c269da0e4b59d142adc00cce9da29c659d14600309ae24b719670b5800c26b492dc659c2d600309a764b71914211800c26fea75c659d146
  | 6, 1, 12 => 0x309a765271914205800c269da0e7092d14600331a75c659d14109800c269d92d744506a60029d92dc653d14039800c26c4a763d71967600309a765d92dc659d800c9f09a6e4b719146c269d92dc6581142adc00c269d92e186e537600309a764b7c567451800c669d92dc659cfb60032cc26e392d67451800c264b861c65102d600309a764b71914201800c269d92e13719676
  | 6, 1, 13 => 0x309b864b71967369800c26bea764b71967600309719672ac420b5800c269d92dc659c4e600309a763e71967369800c26c496a4b71967600309b8e4b70d67451800c269d9ddc6520ab600309a765871967451800c269d92dc659c19600309a764b719672c9800c26deb369d92d14600309b129d71967109800c26b8a75c659c42600309a764b7196735d800c26b4a75c659c426
  | 6, 1, 14 => 0x29d92d674786a039800c269da468392d67600309a764b719a0451b1dc269d92dc6450ab700309a764b861c65d9800c269d92dc64680a600333a75c659d14111800c264b719671702d6c26dea764b59d142adc00a764b719673eca6600309a8e9d92d67451800c269d92dc66f8ab600309ace4b909c659d800c264b59c6a0b42360029d92db94dd14039800c269d861c6510426
  | 6, 1, 15 => 0x309a764b71937435800c269d92d673686a6c26b9a764b71967075c00bb2e3a764b71967600327a764b7195d451800c269d739674503e600309b8e9d92dbe451b09a768d71967450ab700309b8e9992d67451800cd309a75c659cda600309a764b6f914039800c26fea75c659cf6600309a765e92dc6225800a764b718fb2240e60029e92dc659d14035800c269d92dc64f8ab6
  | 6, 2, 0 => 0x309ae69d92dc659d800c269d9b1c652114600339ae29d92dc659d800c269d92de559c6a600309a764b85dc659d800c9f09a764b2ac6a600309a764b6f96741d800c269d92e3371967600327a764b71914029800c269d92dc659c7d60029d92dc659d0d039800c269d92dc6560ab60029d92dc65d914039800c26b2a764b71967600309a764b71972171800c269d71967170426
  | 6, 2, 1 => 0x309a764b718ab1fd800c26d07195245042600309a764b7199f225800c269d995673686a600309a764b719a730d800ca309a764b7191460031ec269d92dc6451800c269d92d672786a6ccf09bde9d92dc659df09b369d92dc6450ab70029d92e0971967039800c269d92dc6698fb600309a764b719a6359800c269d92e097193760032da764b8a1b9451800c269d9724b719676
  | 6, 2, 2 => 0xc269d92dbe451400c269d92dd8719676c269d92dc659d102adc00ce29592dc64508960029592dc659d14001800c26e192e0c7196760029d92dfa71967039b09a764b719674507370029d92dc659d0a039800c269d92dc645018600309a764b719672ad800c269d92dc659ce3600309a764b71937389800cc69d92dc659cda600309a764b7e9c64dd800c269d92dc64dd0a6
  | 6, 2, 3 => 0x309a764b718f8225800c269d92dfa7194160029d92e1871889039800c264b71967450666c269d9c24b719142adc00c269d92dbe5211460029d92dc657514015800c269d92dc653d14600309a764b719371f9b09b8e9d92dc65d914700309a764b71990225800c26aba764b59c6a600000bb29d92dc659d400c269d92e427dd67600309a75c659cda005800c26b492dc659cd56
  | 6, 2, 4 => 0xc269d92e0e719400ccf09a763771967600309ab69d92dc659db09a767492dc6450ab700309a764b71999451800c9e9d92dbe575146c7709a764b915c6451c00c26c6a75c659c42600309a766471967359800c269d92db94dd1460030992dc6511140b5800c269d92ddc71889600309a764b831671a9800ccf09a75c659cbd600309a75c659d27109800ceb09a624b719146
  | 6, 2, 5 => 0xc26f7a764b719672adc00c269d92e1059ccf60030992dc659c4f0b5800c26dba764b4dd14600333c25c659cda0b5800c269d92dc63ec89600309a724b71967451800c269d92d674786a600309a764b7191421d800c269d92dc635889600309a764b861c6699800c9f09a764b718af600327c269d97a4b719800c9e9d92dc63ec0e600309a764b919be451800c9f0fa764b719146
  | 6, 2, 6 => 0x30992dc659ce70b5800c269d92dc659cb8600309a764b71976451800c269da3dab59cab600309a75c659d2a369b09a764b719374ccfb70030992dc65b514095800c26d092dc6548da60030992e28719140b5800c269d92d763ec6a600309bb29d92dc659d800c269d7194445042600309a766692dc6451800c269d59d2a1a842600309a764b59d2c1a9800cb69d92db9581146
  | 6, 2, 7 => 0x309a75c659c4f109b27c26e2a764b71914700309bfa9d59d141a9800a764b59cab1a80e600309a764b6f9672adb09ae29d92dc66ad6770030992e10719670b5b09b8e4b6cd67450ab700327c269d92dc2451800c269d92d6741c6a600309a764b4dcab1a9800c264b729c659c2d6002f7bb29d92dc659d800a764b719a64500e600309a764b71967435800c269d92dc659c116
  | 6, 2, 8 => 0x309a764b59d3b451800c269d7196739c42600319a764b59cfb1a9800c269d92dc632073600309a764b719673dd800c26c492d673c06a600309a762871914109800c269da3dab53d146c26dfa764b71967451f09a764b7195a450ab700327c269d92dc667d800c269d92dbe6e514600309b124b59c6a0b5800c269d92e0971967600309a7660719673ed800c26f6a764b719676
  | 6, 2, 9 => 0x309a764b7191423db09a764b795c659c89700309a764b71967439800c269d92dc65cd14600309b829d92d67451b09a764b7b1c659cab70030fa764b71914015800c269d92dc659ce2600309a761071967109800ce327a564b71914600309a764b7e9c659d800c269d92d764dd1460032da768d6e567451800c269d92dc659d0a600309a764b7199359d800c269d92dc659c606
  | 6, 2, 10 => 0xc2701ae29d92dc659dc00c26feb129d71967600327c269d92dc63e1800ce29592dc659cfb600309b129d905c659d800c269d92dd471967600327a764b861c603980000309b864b4dd14500309a768d719673ad800c269d92dc65a114600310c269d92dc6451800c9f09a764b71990600309a764b71967489800c269d92d672c86a600309b129d59c6a109800a764b719904dc0e6
  | 6, 2, 11 => 0x309c023071914225800caa9d92dc659d14600309b8ec4a764b4dd800c268392d674502d600327c269d92ddc719800c269d92dc64503d600309a764b7b9c659d800c269d92e185d86a600309a764b71967415800c264b59c6a1702d60030992e2a4dd140b5800c26d09b64b719146c9f09a764b718da2adc00c269d92dc659c7e600309a764b861c6225800c269b92dc659d146
  | 6, 2, 12 => 0x309a764b861c6585800c269d92dc6668c560029d92dc645089039800c264b719604502d600309a75c64f114109800c270097a3071967600318a764b719673ed800a764b719a73200e600327a764b71914235800c264b7195245017600309b12ab92dc659d800c269d92dc6510da600309bdee392db359d800c269d92df371967600309a764b7e9674dd80000309a764b83dbe5
  | 6, 2, 13 => 0x327c269d92dc63ed800c269d92d721a85c600309a75671a85c109800c269d92dc645035600309a764b6f914109800c269d8a93745042600309a765e92dc64dd800a764b719373ec0e600309a764b71935451800c269d92dc659c3a6c2700b129d92dc64ddc00c9f09a764b718d6600309a764b795c6511800c269d92e027196760031aa764b71937451800c9e9d92d5d4506a6
  | 6, 2, 14 => 0xc26aba764b71967369f09a7656719674509e7c9f09b8a9d92dbe451f09a764b71967450a57c269d92dc659d141e1c00c26b9a764b59c6a600000c269d92d141ad400c269d92dbe4502d6c269d92dc6450ab029c00c269da0d6745042600309a764b71914229800a765e92dc659c0e600309b864b719672ad800c9f09a7649719146ccf09a764b71937369c00a764b5d9141a80e6
  | 6, 2, 15 => 0xc269d92dc659cf82cdc00c269d92dc656d14600309a764b6f914321800c770992dc64502d600309a764b719a645180000309a764b7198d50029d92dc659d14009800c269d92dc659ca0600316a764b71967451800c26de92d674502d60031fa764b71967451800ca309a764b4506a600309a75c658114109800c269d92da63ec6a600309a764b6f9143c1800c269d92e28718da6
  | 6, 3, 0 => 0x31dc269d71914109800c26dea7567450426cce9d909c659d142adc00c26e192db94dd146c6b09a764b71937451c00c269d92e044dd1460029d92dc667d67039800c269d92dc659c9d600309a35c659d140b5800c269d92dc667d37600338a564b861c659d800c9ec4a764b7195d60030971914224420b5b09a764b719673b4ab700309a764b59cab1a9800c269d92dc659d256
  | 6, 3, 1 => 0x29d92dc664167039800a764b861c64dc0e600309a764b8a914265800c26cd92dc64502d600309a764b71967155800c269d9ddc645095600331a764b719672ad800c269d92dc62c89b600309a764b71967085800c269d92dc664137600309c0230719673e1800c269d92dc65f0ab600309a764b718fb015800ce29592dc64dd14600309a764b79dc659d800c269d92d4f4506a6
  | 6, 3, 2 => 0x327c27008c1c6451800c269d92dc659ce46c8f09a764b71937451c00c269d92e2a4dcda60032da764b59d141b5800c26c492dc659cb76c269d92dc64dcda2adf09ae29d92e377196770029d92dc659cf8039b09a765392dc659d14700309a764b71914011b09b129d92dc659c7370029d92dc6478c9039800c9f09a764b861c6600325c269d92dc6451800c269d92dc64dcf86
  | 6, 3, 3 => 0xc9f09a764b719072adc00c264b719674402d6ccf09a75c66ad67369c00a764b771c659c0e600309a764b5d914185800c269d92e28831c6600309a764b7194c451800c9f09a764b6f8fb600309a764b718bd22580000309b129d92dbe500309b124b7199b59d800c26d6a764b71914600309a768392d67369800c269d92dfa59cd1600309a764b771c64dd800c3309a75c659cda6
  | 6, 3, 4 => 0x3099c24b719140b5800c269d92dc659c2260029d92dc659cfb01d800c269d92dc64dcd6600309a764b71914225800c26f7a764b6d567600309afe9d92dc659d800c269d92dc6580da600309c0230719673ed800c269d92dc669cc8600327a764b71914039800c26cda75c645042600309b129d92dc653d800cce9d9d24271914600309a764b3ec891a9800c269d92dc65e9676
  | 6, 3, 5 => 0x30992dc6368890b5b27c269d92dc6450c3700309a764b719672bd800c269d92d674346a600309a765e92dc659d800a764b719673ec0e6c269d92dc659ced2e1c00c6a9d92dc659d1460029d92dc659cd6039800c269d92d764506a6c2700ae29d92dc659dc00c264b6cd6745014600309a764b860d1225800c269d92dc64dcfb60029d92dc659cdc039800c269d92e37718896
  | 6, 3, 6 => 0x309a764b861c6015800c269d981c659d14600309b7a9d92d67369b09a764b719673ecc3700309a764b825671a9800c269d92dc63fc89600309a764b71961451800c269d92e0671967600309a764b71965451b33c269d861e571967700309a75c659d10109800ccf09ad29d71967600309a764b755c659d800c269d92dc667167600309b129d92db94ddb09a764b719484dcfb7
  | 6, 3, 7 => 0x309a7677719483ed800c269da35c659cda60024b719140b40e029800c269d92dfa59c6a600309b424b719522ad800a764b7196746c0e600309a764b59d0a1a9800c269d92dc259d14600309a75c636889109b09a764b7196736836700327c25c6450420b5b27c269d92dc645007700309a764b719672a9800c7709a764b718da6003099d24b719140b5800c269d9c1c6450426
  | 6, 3, 8 => 0x309a764b7197632d800c26c0a764b719a660029d92dc64500e015800c26a9a764b71967600309719673ec420b5b09a764b719673ec077c269d92dc659d140ddc0000309ace4b71967500309a764b5cd141a9800c269d92dc667d67600309b129d92dc65d9b33c269d719c059cda700309a764b771c64f9800c269d92dc659c536c269d92dc659cda129c00c26f792dc659c2d6
  | 6, 3, 9 => 0x309a768f6ad14225800c269d92dc66bd14600309b369d92dc6369800c26f7a75c659c4260029d719141080e029800c27008c21871967600309a767b92dc659d800c269d92e0171889600309a764b719672ed800ce29592dc659d14600309a764b860891a9800c264b719674802d600309a764b71967071800c9f09a764b861be600309a767471914109800c269d92dc66f8fb6
  | 6, 3, 10 => 0x309a764b6f914225800c27008c1c64dd14600309a764b719673b9800c269d92dc659cf8600327a764b6f914039800a764b861c659c0e600319ae29d92dc659d800c269d92dc659c46600309a764b7191e325800c269d92dc62242360031dc269d92dc6411800c269d92dc664167600309a7655719672ad800c269d92e1871937600309a764b718e0225800c264b7195a4502d6
  | 6, 3, 11 => 0x309a75c656914109b33c769d92dc64dd1470029d92dc64dd14039800c264b7b1c659c2d6c26e3a764b59d373edc00c269d92ddc71967600327c269d92cfb1a9800c0230719674500e600309b8db359d14109800c269d92dc65d85c600336c269d92dbe451b09a764b71967368ab700327c269d92dc62f5800c269d92dc6560fb600309a764b719674ad800a764b450891a80e6
  | 6, 3, 12 => 0x309a764b71967359800c269d92dc6510ab600309a764b718fb1fd800c269d92dc659cdc600309be29d92dc6451800c269d9c24b718da60030992d374502d09d800c264b719673782d600309b7a9d92d57451800c9f09a764b860d1600338c26e392d37451800c9f09a764b8ddc6600309a764b6f914369b09a764b795c659cab700309a764b7196f451800c9f09a764b719146
  | 6, 3, 13 => 0x309a764b861c66f9800b129d92dc62240e60029d92db959d1400d800c269d92dc659cf1600309a75ec71967109800c2618719671082d6c269d92e187196701dc00c269d92da64506a600309a764971967451800c269d92dc659cfb600309a768d831c659db1dc269d92dc66ad147c269d995c659cda2adc00c9f0992dc63682d600309a764b6f914341800c269d9de18719486
  | 6, 3, 14 => 0x327c269d718da109800c269d9a9c64dd1460030971937450420b5800c264b719670b41b6c269d92dc64dd1401dc00a7677719484500e600309a767492dc6369800c269da424b7196760032d92db959d140b5800c26c8a764b719146c9f09b8e9d92dbe451c00c269d92e1271967600309a764b71967431800c26c0a764b71889600000c269d92df759d400a75c659d143700e6
  | 6, 3, 15 => 0x309a764b719bb451800c269d92de871967600309b8e9d905c659db09b129d92dc659c6e70029d92dc66f914039800c26feb7a9d59d146ccf09a764b84dc659dc00c264b719140b40a60029d92dc63680e029b09a764b7197645089700309a764b7196746d800c264b719673c01b6001c659d141082d039800c269d92e28718ab60029d909c659d14005800cd709a764b719146
  | 6, 4, 0 => 0x2dba764b719673ed800c9f09a764b805c6600309b424b71914249800c269d719671081b600327c269d92e181a9800c26c4a764b7195b600309b864b71914225b09a764b831c659cab70032da75b959d14109800c9f09a764b71911600309a764b71914015800c26c4a764b719a6600309a764b861c6561800c269d92d904dc6a600309a764b7196719db09a768992dc659cfb7
  | 6, 4, 1 => 0x309a764b861c61fd800c269d92dc650cfb600309a764b7195a369800c269d92dc63ec74600327c269d92dc608db2ec269d92e1871967700309a764b7192a225800c26e3a764b84167600327c269da3dab451800c269d719141080a60030992dc659ced0b5800c269da3e4b86137600309a764b719670e1b09a764b719674508b700309b8e4b6cd67369800c269d92dc65ad146
  | 6, 4, 2 => 0xc269d9524b71967451c00c269d92da73206a600309a765092dc6451800c9e9d92d141a80e600327c269d92dbe451800c269d92e1871967600309a764b718a6225800c269d92dc659c5a600333909c659d140b5800c269d9d24b718e5600309a8a9d92dc659d800c269d97e4b719676c269d92dc659d1e2adf1dc269d9b24b71914700309a764b71967365800a764b719584500e6
  | 6, 4, 3 => 0x29d92d673ec6a039800c269d92dbe59cfb600309a75c659ced109800c269d92dc665567600309a764b719672b9800a764b719672f40e600309c023071967451800c269d92d373ec6a600309bfacda75c6451800c264b7196c4502d6c269d92e09795c659dc00c269d92d142246a600309a764b719372f5800c264b7196748423600309a768f6ad673edb09a764b8c1c64dcda7
  | 6, 4, 4 => 0xccf1da764b71967451f09bfa9d71967450ab70029d92dc659d14039800c269d92e184dcd1600309a764b8ddc64dd800c264b719142642d600000c269d905c659d733c269d92dc64dd0d7c269d92dc659d072adc00c269d92e2a4dcab600309a764b7e967335800a764b719141fc0e600309a764b71937451800c369d92d6745068600309a764b825c6511800c269d97a4b59c6a6
  | 6, 4, 5 => 0x29d92dc659d1d039800c269d92dfe7196760029d92e3171967451800c269d92e2371914600309a764b6f91441d800c269d92dc645085600309b5ac4a764b719800c264b719373682d60033892dc659d140bdb09a764b719904dc7a70029d92e1859cd1039800c26d6ae29d92dc66c269d92dc65e567451c00a764b8ddc659c0e600309a75c659d24109800c269da0e4b59cab6
  | 6, 4, 6 => 0x327c269d92e0f719800c26b4a764b71889600327b129d92dc6039800c269d92dc6668c8600327c269d92e0e719b19a764b719673ecab70029d92dc84dd14039800c269d92dc6580ab60030fc264b719140b5800cc69d92dc645089600309a75c659cfd109800c269d71967498426c26c492dc659cf02adc0092dc659cda0b40e60032fa764b825c659db09b8e9d92d37450ab7
  | 6, 4, 7 => 0x309b129d92d761a9800cb69d92db959cda600309a75cd71967451800cce9d921c659d14600331a765e92dc659d800c269d92dc659ca9600309b7ab9a764b59d800c269d92d374504a600309a75c645099109800c269d71967450dc600309b129d92dc6225800c269d92dc650514600327c264b719070b5800c329d7196745041600327c26c0a764b719800c26b8a764b718896
  | 6, 4, 8 => 0x309a764b815c659d800c25c659d141082d6c269d92dc659d1401dc00a75c659cda1080e600309a764b5d8cb1a9800c269d92e264dd14600309a764b71967459800c269d92dbe45005600309b8e9d92d60451800c269d7193736842600309a769892dbe451800c269d9ddc652114600309a764b67d671a9800c26f0a764b7196760029d92dc64780e029800c264b718ab2242d6
  | 6, 4, 9 => 0x309b429892dc6451800c9f09b864b719146c9f09a764b719072bdc00c269da3e186ad67600309a764b89d37451800c7709a764b718ab600338a564b59d141a9b09bee9d92dc656914700327c269d71907109a9d92dc659cfb2aca6700309a764b719be451800c26dea764b59cab600333c269d92dbe451800c269d92dc63680a60030fc269d71914109800c269d9a9c659d146
  | 6, 4, 10 => 0x309b569d92dc64dd800c269d92dc62245c60029d92e1859c6a039800c269d92e186f96760032bc9e9d92dc6451800c269d92e01719376c4f09a764b71967369c00c269da35c659cab600309bde9d905c659d800c26b492e3071967600309a764b719a631d800c269d92dc64f914600309a764b641671a9800c269d92e184dc6a600309a75c62ac89109b09b8e9d92e37719677
  | 6, 4, 11 => 0x309a764b771671a9800c269d92dc669d07600309b624b71967451800cce9d92e097196760029da3dab59d14039800c26f7b8e9d92d37600309a764b7193708d800c269d92d761a85c600309b36b9a764b719800c26e192dc659cfb600309a768f6ad37451800c9f09a764b7192a60031dc26e3a764b451800a764b805c659c0e600309a7677919c6451800c269d92d673e06a6
  | 6, 4, 12 => 0x338ae29d92dc659d800a764b6f9674500e6c7709c029d92dc6451f09ae69d92dc659cab70030992dc659cca0b5800c9f09a764b4506a600309a764b851c659db38c26ca92dc64dd14700333a764271967369800a764b4dd141a80e600309a764b6f937451800c269d92dc65d514600309a767571967369800a764b7196708c0e600327c269d92dc6299800c269d92dc6561146
  | 6, 4, 13 => 0x309a764b59cfb1a9800c269d92dbe6cd14600309a764b86167305800c26a8a764b71967600309a764b71967135800c269d92d673586a600309a75c659d140ad800c269d9c9c652114600309a764b719672f5b09a764b719674501d7c269d92dc6698fb2adc00c26cda764b718ab600338b129592dc659d800c264b719673482d600309a764b8b609719800c269d8ddc66ad676
  | 6, 4, 14 => 0x309a764b759c659d800c269d92e37719676c269d92dc659d141e5c00c269d92d673c46a60024b719674782d039800c269da3d6745072600309a764b71967451800c9f09a764b83dbe600309a764b718da265800cb69d92e0c6e567600309a764f59d1418d800c269da35b94dd14600309a764b841b959d800c269d92dc65e137600309a764b719141fd800c264b71967450156
  | 6, 4, 15 => 0x309a764b72137451800b129d92dc64dc0e60030fc269d92dc6369800c9f09ae29d92dc6600309a764b6f9142ad800c264b719673682d600327c26b4a764b719800c269d995c659cbd600309a764b71967475800c25c659c420b4236c269d92dc6641671e9c00c269d92de971967600331c9e9d92dc6451800c269d9be4b71914600309a764b86167345800c26e392d67450706
  | 6, 5, 0 => 0x327c269d92d141ad800c264b795c659c2d60029d7196747842039800cc69d92dc659cfb600327c264b718ab0b5800c269d92dc659cff6002c0a764b71967039800c9ecca764b719146c269d92dc653d142adc00c269d9c24b718ab600309a764b7198c4dd800c26c0a764b71937600327c26c4a764b719800c269d92dc65a914600309a764b7adc659d800c269d92dc65810a6
  | 6, 5, 1 => 0x309a768f92dbe451800c264b719672782d600333c9e9d92dc63ed800c269d92dfa6ad676ce333c9e9d92dc6451c00c269d92d141a8056ccf09a764b7e9c659dc00c26e192e1871967600309b424b7199f549800c269d92d671a867600309a764b59d14059b09a764b719764504a700309a764b7191e029800c269d9963771967600309a764b4dd141fd800c269d92e10719a66
  | 6, 5, 2 => 0x327c269d718ab109b09b2a9d9b24b71914700309b864b71937451800cd731a764b7191460029d92dc659cdd0398000031da764b6e514500309a764b71914239800c269d9d24b718ab600309a764b71939451b09a764b6e537450ab7c2b09b129d92dc659df27c269d95a4b71914700309a75c659cda109800c26c4a5e4b71967600309995c659cda0b5800cc69d92dc659d0c6
  | 6, 5, 3 => 0x309a75c659c9e109800c269d92dc645074600309a764b59c6a169800c269d92db958114600309a8a9d92d671a9800c269d92dc659cf6600309a764b71967445b09a764b7197b59d14700327c269d92dc6171800a764b718ab0380a600309a9a4b7191420d800b864b719674500e6c269d95a4b719673edc00c269d92dc653514600309a75e571967109800c269d92e18719596
  | 6, 5, 4 => 0xc269d92dc65d9142adc00c269da3dab59d14600309c023059d141a9800c269d92dc659d2860029d92dc659d2a039800c269d92dfa4dd14600309b569d92dc659d800c269da49e571967600309a764b83dc66f9800c26ab92dc659c1b600309a764b805c659d800c26ab92dc659c2d600309a764b719374a9800c269d92dc659ce8600309a764b71943451800c269d92e1859c6a6
  | 6, 5, 5 => 0x309a764b6f967451800c264b831c659c2d600309b8e4b6cd672ad800c26b392dc659cda60029d92dc659ca6039800c269d92d374506a600309a767171967451b09a764b71967434ab700309a764b7196708d800c269d92dc62244f600333c269d718da225800c269d92dc659ce0600309a764b71937299800c26c4a764b71805600309a764b6f914345800c264b719673f02d6
  | 6, 5, 6 => 0x309a75c659d29109800c26dda764b71914600309a764b718fb26d800c269d92dc64506b60031dc269d92db9451800cc69d92e1871967600309a764b718e7225800c26aba75c659c42600309a764b719672b5b09a764b825c659cab700309bae9d92dc659d800c269d92dc6568ab6caf09a764b861c659dc00c269d92dc659cfe600309a764b4dd14051800a764b59d141a80e6
  | 6, 5, 7 => 0x309a760c71967109800ceb09a764b6f914600309719674a8420b5b09a764b7e9c659cab7caf09a764b71937451c00c26c4a764b2246a6c269d92dc659d0a2adc00c264b719674782d600309a764b7197859d800cc7008c1c659d14600309a764b861ad59d800c9f09b129d92dbe600309a764b841c6225800c269d92dc64503c600314a764b719673ed800c26d092dc6548fb6
  | 6, 5, 8 => 0xc4b09a764b71967451c00c269d92e0e7196760030959d141a8420b5800c269d92d374506d6c269d95a4b861c659dc00c269d92dc659c776002b8a764b71967039800ad29d92dc659c0e600309a764b861c65c5800c769d92dc657514600309b129d92dc64dd800c269d9dd484506a600309ae29d92dc64dd800c26b4a764b71937600309c02c48c1c659d800cc69d92dc64dd146
  | 6, 5, 9 => 0x24b719672ac2d039b09a764b7196745058700309a764b89567451800c269d7196747842600309a764b6f9141a9800c269da3dc059d14600309a764b71942451800c264b7196741c2d600309a764b71990511800c269d92dc663167600309a768c92e1859d800c26c0a764b7196760030992dc64dcab0b5800c26c0a564b71967600309a764b83dc659d800b129d92dc659c0e6
  | 6, 5, 10 => 0x309a764b719672b1800c269d92dc6635376c26c4aae4b719672adf09b129d92dc659cc3700309a768392d4c451800ce333a75c659cda6c269d95a4b71937451c00c26f1a764b71967600327a764b719a4451b09a764b719374507a7c269d92e3971937451c00c269d92dc659c5b6ce333a764b71937451c00c269d92dc659c5460029d92e1871944039800c26fe719674502d6
  | 6, 5, 11 => 0x309a75c659d07109800c269d71948450336c269d92dc659d102b1c00c269da0e4b450896c9f09a764b7191429dc00c269d719372ac426ccf27c269d92e18719c00c269d92dc659cdd60031992dc659cfb0b5800cb69d92db959cab600309a764b2246a171b09a764b831c659c53700309a764b71998369b33c269d92dc664137700309b8e4b4dd140b5b1dc26caa764b719147
  | 6, 5, 12 => 0x309a764b718ab029800c269d92d584506a600309a764b71937171800c26e192dc659d146cc709a764b71937451f09a764b7196741caf700309c029d8ddc659d800a75c659cab1080e6c9f09a764b718fb2adc00c269d92df759cda600327c26baa764b719800c269d92dc660537600309a764b719913ed800c269d92dc65f8fb600309b129d9ddc6521800c269d92dc659c296
  | 6, 5, 13 => 0x309b8e9d4dd14109800c26c4a764b719be600309a764b719443ed800c269d959c659c9e600309b424b861c6549800c269d92dc659ca5600309a764b4dd141a1800a764b719671700e600309a764b719b6451800c264b719672c82d600309b11c659c420b5800c269da0e5e92d67600309a761b71967109b09b129d92dc659c07700309a764b7196727d800c269d92d754506a6
  | 6, 5, 14 => 0x309a764b71967299800c269d92d141fc6a600309a764b7196707db27c26aba764b719147c269d92dc6699142adc00c269d92e1671967600309a764b6f9141ad800c269d92dc656514600309a764b59cbd1a9800c9f09a764b7184f600309a764b719674a9800ccf27c269d718da600319a75c659cfb109800c269d92e0071967600309b11c659cf0109b27c26c4a764b7181b7
  | 6, 5, 15 => 0x333a7642719672ad800c26bda764b719676c26aba764b719673edc00c26dea764b4508960029d92dc659cdb039800c26e192d674dd14600309a764b8dd671a9b09a764b71967450b5700327c269d92dc639d800b424b719524500e600309a764b71963451800a764b71967478fb600309a75c659cb2109800c269d92d674506a6c4709a764b71967451f33c269d92dc64dcfb7
  | 6, 6, 0 => 0x309b2a4b71934451800ca709a764b7190760030b92dc659d140b1800c269d92dc653ced600309a764b861bc59d800c9f09a764b7190b600327c26c4a764b1a9800c269d92de471967600309a764b781c659d800c264b59cda1a82d600309b129d92dc6561800c9e4b7195d4502d60029d719673680e031800c269d92e28718fb6c9f09a764b6f914225c00c9f09a764b841c66
  | 6, 6, 1 => 0x309ad29d92dc659d800c269d92dbc4dd14600309b129d92dc61fd800c269d92e306f91460030992dc6698fb0b5800c269d92e2a64137600331a764b71967451800c269d92dc62ac996c269d92dc6641372adc00c269d92dc65f114600309ae64b719670b5800c269d92e1871896600309a764b83dbe59d800c269da35c6450896c27008c1c659d14225c00c269d9a64b719146
  | 6, 6, 2 => 0x309a764b861c6511800c269d92dc659ccb60030992dc659cab0b5800c26fea75c659cda6c26b8a764b71967521c00ccf09a75c659ced6c26fea764b71937451c00c26c792dc64dd14600309b129d92dc659d800c269d94e4b71967600309a75673686a109b27c269d92e18718ab700309ae29d92dc659d800c169d92dc659d14600327a75c657514109800cb709a764b7e9676
  | 6, 6, 3 => 0x327c269d92c6a171800c269d92dc65c514600309a764b8b9c6511800c2700b024b7196760030ec269d92dc6451800a764b719674680e600309a764b7194e451800c26b9a75c659c42600309a7e9d71967451800c269d92e0359cfb600327c269d92dc6461800c269d92dc659cea600309a764b7198b4dd800c269d92d674506b600309b8e9d92d14265800c3f09a764b718ab6
  | 6, 6, 4 => 0x30992dc653d140b5800c269d92dc6450066c269d92dc64dd14279c00c269d92e0159c6a6ccf09a764b861c64ddf09a76777194845089700309a768f8f967451800c269d92dc66356760032da764b6e567429800c269d92dd371967600327c269da0e4b451800c269d92df159cda600000c264b6f9140b5400c26e3a764b4dcda600309a75c6698fb109800c269d92dc6450266
  | 6, 6, 5 => 0x309a764b8a218719800c269da0e4b59cfb600309a764b7198159d800c269d92dfb71967600309a764b59c6a08db09a765e92dc659cab700338c769d92dc6451800c269d92dc644089600309a75c659cab109800c269d92e2a4dcfb600338b7a9592d67451800a764b719444500e600309a75c659cda279b09a764b719373ecab7c269d92dc64dd343edc00ae29d92dc66e5676
  | 6, 6, 6 => 0x309a75c653d14109800c269d92dc659ce6600309a764b719603ed800c269d92dc64dc4f60030992db94dd140b5800c269d92d673f86a600333c269d71937369b09aae4b71967450a2700333a76427196743580000309a75be45042500309ac69d92dc659d800c269d92dbe5491460031dc269d92dc6641800c269d92dc659cfa600309a764b71967171800c26e4a764b719676
  | 6, 6, 7 => 0x309a764b7196736d800c269d92dc64600560030992dc63ec890b5800c26d092dc654914600327c26dea764b451800c269d92dc64509b600309a764b861dc59d800c269d92dc64dce760029d92e2871914039800c9e9d92e27719146c6713a764b71967451c00c269da2e4b71914600309a767097a4b719800a764b7196713c0e60029d931c659d14031800cce9d719673680e6
  | 6, 6, 8 => 0x309b7a9d92d673ed800c264b719764502d6ccf09a764b849c659dc00c9f09a768d71914600309a764b7ddc659d800c26c4a764b4dc6a60029d92e1071967039800ce2cda564b71914600309a75c659cda031b09a764b7199f59cab700327a764b7195d369800c269d6e537450426c9f09a764b719140d9c00c26c4a768f6ad67600309a764b841c64dd800a764b7196739c0e6
  | 6, 6, 9 => 0x309a764b7196744d800c269d6ad6745030600309a769392dc6451b1dc269d92dc64cd14700309a75c63ec89109800c26c3a764b719676c4e9d92dc659d14299f09a764b719673ec367c269d92e307e9c659dc00c26c0a764b59c6a600309bde9d92dc6225800c7709a764b718fb6002c4a764b59c6a039800c26c4a764b6f96760030992dc659d0d0b5b27c269d92dc64504a7
  | 6, 6, 10 => 0x327c269d92dc7451800c269d92dc659c24600309a764b8aa184dd800c269d9ddc6520e76c269d92e3771967225f09a764b7199059cab700309a764b8b618719800c269d955c659d146c269d92e18719372adc00c26aca764b71967600338a564b71967441800c264b825c659c2d6c269d92dc659cfb129c00c269d92d671a85b600309a764b8617f59d800c269da35c659cfb6
  | 6, 6, 11 => 0x30992dc659d0a0b5b09a764b719b859cfb700309b1e4b71967451b09a764b7196736873700326c269d92dc6451800c269d719674344260030992d674ed140b5800c269d92dc645096600309a768392e1859d800c269d92dc6640c46c269d92dc659cf82adc00c269d7197645042600309b8e4b6cd14225b09a764b7196745088700309a764b7196749d800c269d92dc659d086
  | 6, 6, 12 => 0x309a764b71991451800c269d92dc65f914600309a760971967109800c269d719704503b600309a764b861c6581800c269d92d371a85c600309a764b718991f9800c269d92dc662d67600309b864b59d141a9800c269d92dc659d1a600309c02838c167451800c264b72dc659d14600309b1a9d92dc659d800c269d92dc659d1260030992dfa719670b5800c269d92e1d719146
  | 6, 6, 13 => 0x30992e18718890b5800c269d92d674a86a600309a764b71914209800c9f09a764b7191060029d92dc6450c9039800a768392d674500e600309a764b7194f369800a764b7191403809600309a764b70d37451800a764b59c6a1700e600309a768392d37451800c26cda764b718fb6c9f09a764b719142adc00a764b8a9374500e600309a764b719a632180000309a764b6f8da5
  | 6, 6, 14 => 0x309a764b59d2d171800cc700a75c659d1460029d92dc658114039800c269d92d672986a600309a764b86144345800c264b7316745027600309a764b6e514265b09a764b719673ecab700309a75fa71967109800c26baa764b71967600309a75c659d0a109b09a764b71967358ab700309a764b7b1c6225800c269d92dc6511146c269d92dc659d1429df33c269d92e18719677
  | 6, 6, 15 => 0x309a764b7196713d80092dc6450890b40e600333c269d71967369b09a764b861c659c36700309a764e92d67451800c7709a764b861c6600309a764b6f9143ed800c2702a7637719676ccf09a764b71937451f09a766492dc64dcfb700309a9e9d92dc659db09ae29d92dc659c1b700309a764b6e537369800c26dea764b861676c269d92e4871937451c000029d719673700e5
  | 6, 7, 0 => 0x2dea764b59d14039800c269d92dc65f0a6600309a764b8b1c659d800ccf09a75e571967600309b7a9d92d37451b09a764b861c659c4a7c26e3a766c92d37451c00c269d92e2871914600327c264b718fb0b5800c269da361871967600309b124b7196708d800c269d861c622442600309a767092dc63ed800c269d92dc745005600309b86c492dc659d800c269d92dc6664da6
  | 6, 7, 1 => 0xc269d92dbe59d14225c00c269d92e1071967600331a764b59d141a9b09a764b71967450a1700309a764b719673e5800c26cea764b71914600309a75c659cda0d9800c26c4a764b71959600309a764b88167451800c269d92dc62241b600309a764b729c659d800c769d92dc64500e6c269d92dc64dd140d9f09a764b71967450a470032da764b6e514225800c269d92dc659ce76
  | 6, 7, 2 => 0x29da35c659d14039800cdb09a7646719146c269d92dc659cfb305c00c269d9d24b718fb600333bee9d71967451800c269d92dc659cb3600309ae29d92d671a9800c26b4a764b59c6a6c269d92dc64dd14129c00c9f09bde9d92dc6600309a764b71976369800a75c6450891080e600309a767492dc6359800c269d92e3671967600309a768d71937451b09a764b71967450a87
  | 6, 7, 3 => 0x309a764b59ccb1a9800c269d719673700e60030992d672ac6a0b5800c269d92dc6568f8600309bb69d92dc659d800a764b865c659c0e6ccf09a766c71937451c00c26cda764b861c6600309a764b71567451800ce29a92dc659d14600327c269d718fb109800c8b09a764b71914600327a764b7195d41d800c264b719a64502d600309a764b7196742d800c26c4a764b59c6a6
  | 6, 7, 4 => 0x309bfab9a75c659db27c269d92dbe450ab7c269d92e18719672adc00c269d92e0359d14600309a764b6f9ab451800c269d92dc659c5e6ccf27c2700a75c6451c00c9f09b8e4b6cd14600309a764b7192f225b33c269d92dc66f9147ce309b8e4b59d37451f09b2a9d92dc64dcda700309a764b8a137451800a764b718fb0380a600309a764b719854dd800c269d92e185106a6
  | 6, 7, 5 => 0x309a75c659d25109800cc6c4a764b71967600309a764b855c659d800c269d92ddc59c9c6ccf09c029d719673edc00c26e392db359cfb600309bf69d92dc6451800c9f09a764b450696c269d92dc659d141d5c00b369d92dc64500e6caf09b129d92dc659dc00c269d719a6450426c269d92dc659d14131c00c269d92dc659c13600309a764b718ed225800c269d92dc04dd146
  | 6, 7, 6 => 0x309a764b59c6a171800c269d9c24b861c6600309a764b8a937451800c264b719670b421600309a764b8b5c6451800c264b719904dc2d600309a764b7c9c659db09a764b71937450ab7002eca764b861c659d800cce9d909c645089600309935c659d140a9800c269d92e0c6e537600309a764b861be451800c269d92dc659d18600309a75672ac6a109800c269d92dc64f1146
  | 6, 7, 7 => 0x29d92dc659d1003980000309a764b6f907500309c02708c1c6451b33c269d92e1471967700309a764b7196737d800c9f09a764b7b1c6600309a764b71914325800c269da0e4b59d14600309a764b71937441800c9f0992e187182d6ccf09a764b71958451f09a764b73dc659d14700309a764b71914025800c26fea75c659cab600309a767f92dc659d800c269d92dc6568fb6
  | 6, 7, 8 => 0x309a766592dbe45180000309a75c659cdc500309a75c664137109800c269d92d67450326c26c4a764b71967241c00a767092dc64500e600309a764b8a537451800c269d92e286f914600309a767c92dc6451800c269d92dc65811460029d92dc64e114039800c269d92e1071943600309b2a4b71952451800c26e3a764b4dcab600309a764b7196e451b09a764b8c1c64dcfb7
  | 6, 7, 9 => 0x30992dc64dcfb0b5800c269d92dc659c1e60030992dc659c2d089800c269da564b6f914600309bd29d92dc659d800c264b719142242d600309a764b8620e719800a764b718da2240e6c7709b8e9d92d37451c00c26ffb124b71967600327c269d861c6109800c264b719a73202d60032792dc64502d039800c269d9d24b861c6600309a764b7191424d800c26d092d524506a6
  | 6, 7, 10 => 0x29d9d24b71914039b09c02e3a764b4dd147c269d92dc66f9142adc00c26dea764b59d14600309a768f92e1059d800c9f09a764b7181b60032dc9e9d92db9451800c265e92dc659c2d60024b719673ec2d039800ce2db92dc659d1460031da764b71936451800c269d92dd24507f600309a764b719834dd800c264b5d9141a82d600309a768f795c659d800a764b861c60380a6
  | 6, 7, 11 => 0xc7709a764b71948451f33c2700a761871967700309b8e4b861b359d800cb69d92db959cfb600309a75c645089109800c26f7a764b71937600309af29d92dc659d800c269d92dc669d44600309a75c669cc8109b09a764b7196745036700309a765571967299b09a764b825c66ad67700327a75c645042039800c7709a764b71914600309a764b8a9be451b33c9f09b129d92dc67
  | 6, 7, 12 => 0x309a765e71967109800a75c659cfb1080e600327a764b7195d2ad800c269d9ba4b71967600309a75764506a109800c26d0b124b7195260029da564b825c659db09a764b719674504a700309a75c64dcfb109800c269d92dc6698da600309a768d71967451800bde9d92dc659c0e6c269d92dc6549373edc00c269d92d673444f600316a764b71967369b09a764b7193e450ab7
  | 6, 7, 13 => 0x29d92dc65a514029800c269d92dc759d14600309a764b719672e5800b8e4b6cd674500e600327c269d92dc63b5800c769d92dc66e51460030992dc667d670b5800c27008c1c6569146c269d92dc6561142adc00c269d92dc6615676ccf09c029d71937451c00c26e392db34dd146c9f13c269d92dc6451c00c269d92dc63ec0a600309a764b865c659d800c269d92e187195a6
  | 6, 7, 14 => 0x309a764b71956451800c269d95dc659cda6c269d92e4571937451c00c26e192e2871914600309a764b511141a9800ccf27a764271914600320a764b719673ed800c269d92dc6634fb60029d92dc656914039800c26cda764b71914600309a764b71990265800c269d92dc659c1d6c4f09a764b719673edf31a764b7196745089700309b124b7f1c659d800c269d92e1059cd16
  | 6, 7, 15 => 0x29d92dec71967039800c264b719673e02d600309a764b719a7555800c269d92dc659c506c269d92e1859cd12adc0092e18719670b40e6c269d92e37719672adc00cce9d909c659cfb60030992dc62242d08d800c269d92e1871950600309a764b7b1c64dd800c264b7199059c2d6c269d92dc659d142adc00c264b861c64dc2d600309a75c667d67109800cce9d909c659cd66
  | 6, 8, 0 => 0x309a764b8a1141a9800c269d92dc653cab6002eca764b71967451b27c26c4a764b718ab700309a766471967369800a764b7191e2240e600338a55c659d14109800c269d92dc64e114600309a764b719313ed800c9f09a764b845c6600000c269d92dbe2ad400c269d92d671a84f6c269d92dd871967451c00ccf09a75673686a60031da764b6e537451800c269d92dc659d106
  | 6, 8, 1 => 0x309a764b718da225800c26c4a764b71944600317a764b719673ed800c269d7199059c42600309a764b59ce71a9800c269d861c64dc42600309a764b6f9b2451800c9f0992dc64502d600327a764b718da039800c269d92dc63ec99600317a764b7196735980092dc64dd140b40e60032da764b861b959d800a764b719494500e600309a767092dc6451800c264b771c659c2d6
  | 6, 8, 2 => 0x309b869d92d37451800c269d92dc971967600309a764b5d8da1a9800c26e3a764b53d14600309b0a9d92dc659d800c269d92e187180a600309a764b841671a9800c669d92dc659cb2600309b429d92dbe451800c269d92ddf4dd14600327c269d92dbf451800c269d719673e042600309bde9d92dc6561800a7618719671080e600309aaa9d92dc659d800c7709a764b6f9146
  | 6, 8, 3 => 0x29d92dc659c1b039800c2700a764b6f914600309a767492dc6451800c269d92dc65f49a600309a75dc71967109b33c26c4a764b71937700309a764b7198359d800c269d92dc64dc1b600309a764b795c6225800c3f09a764b718fb60030992dc659cfb0b5800cb69d92db94dd14600309a764b74114225800c269d92dd171914600309a764b6e5372ad800c264b719673582d6
  | 6, 8, 4 => 0x309a764b7196747d800c269d92dc66b9146c26d092dc654914225c00c26c092dc659cef6c9f09a764b719142bdc00c269d995c6368896ccf09b029d92dc659dc00c269d92e0e719146c4f09a764b861c659dc00c269d92dc627889600309a769192dc659d800c26e392db356114600309a75c65bd14109800c9f09a75c645042600327c26c1a764b719800a75c64dd141080e6
  | 6, 8, 5 => 0x309a764b7195c451800c269d92dc65c44f600000c269d92dfa4dd400c269da1dc659d14600309a764b861b559d800c269d719673ec426c269d92e01719672adc00a764b719672c8a6600309a75c659cd6109800c269d92e3471967600309b9a9d92dc659d800c26f7a764b7196760032dc269d92dbe451800c26c4a764b8a1c66c269d92dc659d142d1c00a764b719140380a6
  | 6, 8, 6 => 0xc269d92dbe59d142adc00a764b719673b40e600309a764b71930225800c264b719140b405600309aae9d92dc6225800c26f1b7a9d92d67600309b8e4b6cd67451800c269d92dc64dced600309a81c659d14101800c269d92dc659d206c269d92dc659cab08dc00c269d92dc669907600333a7642861c659d800c269d92dc65d8ab60029d92dc659d14121b13c269d92dc64dd147
  | 6, 8, 7 => 0x309a764b831c6225b33c269d92dc659d2a700309a764b581141a9800c269d7196745031600338a564b71967369800c26a5a764b71914600309a764b59d141a5800c269d92e1871899600319a764b719a63ed800c269d92d6737c6a600309a764b7195a451800cb69d92e0971967600333a764271937451b09b029d92dc659d37700309a764b59d140a1800c26f4b864b719676
  | 6, 8, 8 => 0x30992d142246a0b5800cb327a764b71914600309a764b7b1c659d800c3f09a764b861c6600338c26b492dc659d800c9f0992dbe4502d60030992e18719670b5800c269d7191410805600309a764b719a62c9800c26b392dc659cfb60030fa764b71914219800c26b392dc659cd6600330c269d92dbe451800c269d92dc659cf56c8309a764b861c659dc00c9f0992dc60b4236
  | 6, 8, 9 => 0x309b8e9d92dfa59d800c269d92dc659cde6c269d97a4b719670e1f09a764b719674a836700309b129d92e2a4ddb20c269d92dc64dd14700309a764b7191e225800cc69da0e4b59d146c26c4a764b719372adc00c769d92db959d14600309a764b71967455800c269d8c1e57196760029d92dc645099039b09a764b719ab4dcfb700327a764b7191e039800c26e1a35c659d146
  | 6, 8, 10 => 0x309a764b59d140fd800c269d8ddc659d48600309a764b71950451800c269d92dc659c58600327c269d92dc6369800c26c4a768392d676c26c0a764b719672adc00c264b719374502d6003098c1c659d1403d800a764b719373680e600309a75c64a889109800c269d92de1719676c2700a764b825c659dc00c269d92dc6525146c269d92dd471967451c00c269d92d37450276
  | 6, 8, 11 => 0x309a764b71907225800c269da35674506a600327c269d92de5719800c26d7a764b71955600309a764b719673a5800c269d450891a842600327a764b71907039800c26c4a764b71960600309a764b71966451800c269d92e0f6f914600309a764b719371e9800c9f09a75be45042600309a761871967109800c3e9d92dc64500e60031dc269d92d141a980092dc659d140b40e6
  | 6, 8, 12 => 0x309a75c64dd14109800c269d92dc659c1b6ccf09ae29d92dc659dc00c9f09a764b7189e600333c269d7e9c659d800c269d7196745010600309a764b88537451800c9f09a764b718a7600309bfa9d71914225800cb69d92db959d1460029d92dc62ac89039800c26e392e016cd676
  | 7, 0, 0 => 0x313c269d92dc659d147c269d92dc659d14320ab800309a764b719673ecd6700309a769592dc645089700309a764b6cd674506a700000c269d92dc64500a600309a764b719674506d7c269d92dc659d143c0ab800309a766592dc645089700000a75c659d141080e600327c269d92dc6450fb700309a764b719ad59d1470029d92dc659d524500e700333c26c4a764b719677c269d92dc659d142ac2d800319c269d92dc659cab7
  | 7, 0, 1 => 0x309a764b7196745068700309a764b909c659cab700000cce9d909c659d14600309a764b7197d59cab70032dc269d92db959d14700309a764b719674507c700309b129d92dc659d37700309a764b59d142ac6a700000c269d92dc659ced600309a764b71967368c57c9f09a764b7196745089800309a764b8a9c645089700309a764b719672aca6700309a768c92dc659d14700309b8e4b719674502d70030992dc659d140b40e7
  | 7, 0, 2 => 0x309b129d92dc659cab700327c269d92e1871914700309a764b719ab59cfb700309a764b59d2d4506a700309a764b719a559d14700000c269d92dc645099600309a764b71967574ab700309a764b719904dd14700309a75c659d1410839700309a767792dc659cda700309a768f92d674506a700327c269d92dc66ad14700309a764b8c1c659d14700309b8e9d7196745042700309b129d92dc66cd67700309a75c659d141080e7
  | 7, 0, 3 => 0xc269d95a4b71967450ab800309a764b59d143446a70029d92dc659d140380b700333c269d909c659d1470030992dc659d484502d700000c9f09a764b71907600309a764b861c659cfb700309a764b719b759d14700000c3f09a764b71914600000c264b719674502d600000a764b719673680e600338a769592dc659d14700309a9a9d92dc645089700309a764b7196745065700000c269d92dc64dcda600320c269d92dc659d147
  | 7, 0, 4 => 0x327c269da564b71914700309aba9d92dc659d14700309a765e92dc659d1470029d92dc659d143ec0e70030992dc659d140b42570029d9324b719674500e700000c269d7196745042600309a764b8e9c659d14700309a764b719bc59d14700309a764b7196754914700309a764b71937450fb700327c269d9964b71914700000c269d92dc62ac89600309b129da3e4b719677ccf09a764b7196745089800309a764b719a7450c87
  | 7, 0, 5 => 0x309c029d92dc6450897c269d92dc659d3745089800309a764b59d141a861700309b8e9d92dc659cda700309a769592dc659cfb700327c269d92e2a71914700309a764b719673680e700309a764b7199659d14700309a764b7196748514700309a764b71967450cd700309b429d92dc645089700309a766592dc659cfb700309a764b7196745030700309a764b71967450d4700309a75c659d4845042700317c269d92dc659d147
  | 7, 0, 6 => 0x309c024b8c1c659d14700000a764b719674780e6c269d92dc659d142ac89800309a764b8ba187196770029d92dc66ad674500e70030992dc66e5674502d700000c264b719670b423600309a764b719ab4dd14700309a764b861c659d44700309a764b7199f59d14700309a764b719675451470032dc269d92dc645089700309a764b8a9c659cfb700309a764b861c66ad67700309a769792dc659d14700309b129d92dc659cd17
  | 7, 0, 7 => 0x309a769592e1871967700309a764b719674500b700000c9f09a764b718ab600309a764b7196745072700309a764b771c659d14700309a764b71967520da700309b129d92dc659c6a700309a766592e18719677c269d92dc659d14368ab800000c269d92dc659cda600309a75c66e56745042700309a764b71967450f870029d92e18719674500e700309a764b7199059d14700309a764b8bdc659d14700309a764b861c64dd147
  | 7, 0, 8 => 0x309a764b71967450fb700309c029d92dc659cf8700309a764b8aa1871967700309a764c92dc659d14700309b424b7196754914700309a764b71967450d670029d9964b719674500e700338c269d92dc659cab7c269d92dc659d142ac9e800000c269d995c659cda600309c029d8c1c659d14700339c269d92dc659d14700000c269d92dc659c9e600309a764b71967450a2700309a766592dc64dd14700000c269d92de5719676
  | 7, 0, 9 => 0x309a768392dc659d14700309a766192dc659d1470029d92e2a719674500e700309b429d92dc659cfb700327c2700a764b71914700309a764b719671a85c700309a764b8a9c64dd14700309a764b7197f59d1470030992dc659d141082d700309a766c92dc64dd1470029da564b719674500e700309a764b719674780e700327c26d0a764b7191470032cc269d92dc659d14700309a767792dc652114700309a769592dc64dd147
  | 7, 0, 10 => 0x309a75c659d141082d70032dc269d92dc659cfb700309c1e9d92dc659d14700000c269d92e0c7196760030992dc659d143202d700319c269d92dc645089700309a764b719a745089700309c029d92dc659cfb70032dc9f09a764b71914700309a764b8c1674506a70030992dc659d143c02d700309a764d92dc659d147c26aba764b71967450ab800309a764b719c359d14700309a764b59d141a868700000c26aba764b719676
  | 7, 0, 11 => 0x309a765292dc659d14700309b7a9d92dc659d14700309a764b749c659d14700000c269d92dc659d1e600331a764b8c1c659d14700309a765992dc659d1470030bc269d92dc659d14700000c264b59d141a82d6c9f09a764b71967450ab800309a764b889c659d14700309a75c659d143c042700309a764b719ab59d14700309a764b59d141a865700309a769992dc659d14700309a764b719b959cda700309bee9d92dc659d147
  | 7, 0, 12 => 0x309a764b909c645089700000c269d92dc64dcab6ccf09a764b719674dd14800000c269d59d141a842600309a764b59d524506a700309a764b8b9c659d14700330c9f09a764b719147c269d92dc659d142246a800309a764b7199259d14700309a764b71967450c6700309a764b861c659d14700309b129d92e3071967700000c269d719674a842600309a767792dc659cab700309a764b7196751114700309a75c659d14320427
  | 7, 0, 13 => 0x309a764b719c059d14700309b429d92dc64dd14700000c669d92dc659cfb600309a764b7195d45089700000c26c492dc659cf0600309c029d92e1871967700000c26e3a764b4dd1460031dc269d92dc64dd14700309a764b7196752d14700309a766592dc659d14700309a764b8a1c659d14700000c26c492dc659c2d600000c26fea75c659d14600000a764b719672ac0e600309b429d92e1871967700000c269d92dc659d076
  | 7, 0, 14 => 0x309a764b7196755514700309a764b719673682d700309a764f92dc659d147ccf09a764b71967450ab800000c269d92dc659cb2600000c26c4a75c659c42600309b129d92dc659d52700309c029d92dc64dd14700309a764b831c66e567700309a766c92dc659d14700309a764b719674509a70032dc269d92e1871967700309a764b7196736842700309b129d92dc6450897002d0a764b719674500e700309a769592dc659d147
  | 7, 0, 15 => 0x309a764b719a759cfb700309a764b8a5c659d14700309a768f92dab59d14700309a764b71967368c8700309a764b719673eccf700309b8e9d92dc659cab70032da764b719674500e700327c6709a764b71914700309a764b719672ac0e700309a764b7199459d14700327c269d92dc669d1470032dc269d92dc64dd14700309a764b719673c0da700309b029d92dc659cfb700309a764b8a9c659d14700300a764b719674500e7
  | 7, 1, 0 => 0x309a764b719675811470033bc269d92dc659d147c2700b8e9d92dc659d14800309a9a9d92dc659d147c269d92dc66cd67450ab80030992dc659d140b42c700000c26b9a764b71967600309a764b7196751d147c269d92e307196745089800309a764b71937450c4700309a764b8a9674dd14700000c269d92d673686a6c269d92dc659d37450ab800000c9e9d92dc657514600309a767392dc659d14700319c269d92dc659cfb7
  | 7, 1, 1 => 0x309a764b71967520ab700309a764b86167450d1700309a764b8ddc659d14700309a764b909c659cfb700309a764b909c659cd6700309a764b719674507370030fc269d92dc645089700000c269d92dc659cab600315c269d92dc659d1470030992dc659d142242d700309a75c659d141083e700309a764b59d143ec6a700327c269d92e4271914700309a764b71967450bd7c26e3a764b8f9c659d14800000c269d92dc6698fb6
  | 7, 1, 2 => 0x309a764b719674509c700339c26c4a764b71967700319c269d92e1871967700309a764b71967574fb7c269da3e4b71967450ab800309a75c659d1422442700309a764b861c669d677c269d92dc659d5245089800309b429d92dc659d14700000c269d92dc653d14600327c26c4a764b7191470031dc269d92dc659d1470030992dc659d143682d70000000309a764b6f914500327c269d92dc657514700309b8e4b719b359d147
  | 7, 1, 3 => 0x338c269d92dc645089700309a764b7196745000700319a764b719674500e70032dc269d92dc659d14700309a764b6ad674506a70029d92dc669d674500e700319c269d92dc64dd14700309a764b71967368d5700309a764b719a74dd14700309a75c659d1436842700000c269d92db94dd14600309a764b8f9c659d14700309a764b7196759114700309c029d92dc659d14700309b129d92dc659cfb700309a764b7196d59d147
  | 7, 1, 4 => 0xc269d92dc659d0d600309b869d92dc659d147caf09a764b719ab59d14800309a764b90a1871967700309a766292dc659d14700000c269d92dc65d914600309a764b77dc659d14700309a767d92dc659d14700309a764b805c659d14700309a764b7196745041700309a764b719674502f700309a764b861674506a7c269d92dc659d14344ab800334c269d92dc659d14700000c269d92dc63ec89600309b369d92dc659d147
  | 7, 1, 5 => 0x309a764b7196736889700327c264b719674502d70029d92e42719674500e700309a766592d674506a700309a764b861c659d5d700309a767092dc659d14700309a764b909c64dd14700330c269d92dc659d14700000c269d92e0971967600309b2a9d92dc64dd147c6709a764b7196745007800309b129d92dc66ad67700309a764b71967450c4700309a764b719674502370032da764b719b959d14700309a764b719b959cab7
  | 7, 1, 6 => 0x309a766392dc659d14700309a764b719b559d14700309a764b7196745001700309b129d92dc64dd14700309a764b8a9674506a700309a767492dc659d147c269d92dc659d142ac6a800309a764f92d674506a70029d92dc659d5d4500e700309a764b7195d4dd14700309a768392e3059d14700000c269d92dfa71967600309a764b861fc71967700309a769592d674506a700000c269d92dc659d0a600309b129d92e18719677
  | 7, 1, 7 => 0x338c9f09a764b71914700319c269d92dc659d14700309a764b719672ac2d700309a764b719a759d14700000a764b719142240e600309b129da564b71967700309a764b71967450cf700309a764b719672ac42700309a764b719673ecc7700309b129d9964b7196770029d92dc659d140380a700309b029d92dc659d14700000c269d92e1871889600309a767792dc6450897002c4a764b719674500e700327c269d71967450427
  | 7, 1, 8 => 0xc269d92dc6699146c4f09a764b71967450ab800309bfe9d92dc659d14700329c9f09a764b71914700309a764b719674a914700309a764b71967320ab700338c269d92dc659cfb700309a764b7191422486700333c264b719674502d700309a764b7196756914700309a764b7196745027700309a764b719673c0ab700309b129d92e2a71967700309b129d92dc659d55700309a75c659d1410840700000c9f09a764b718fb6
  | 7, 1, 9 => 0x309a764b719675891470033cc269d92dc659d14700309a764b909c659d14700327c269d92dc659cda700309b8e9d92dc64508970030992dc659d374502d700309a764b7197d59d14700309b2a9d92dc659d14700309a764b719142240e7c269d94a4b7196745089800309a764b885c659d14700333c269d7196745042700000c269d92d672ac6a600309a764b71967450a67c269d92dc66ad6745089800309a764b71937450997
  | 7, 1, 10 => 0x30dc269d92dc659d14700309ad29d92dc659d14700000c9f09a764b861c6600327c269d9de4b71914700309a75c659d3745042700309c029d92d674506a700309a764b7196757514700000c269d92dc66413760030992dc66cd674502d700309a764b841c659cfb700309a764b719674503b700309a764b719673ecef700309a768f92dc659ced7c269d92e3071967450ab800309b429d92dc654914700309b429d92d674506a7
  | 7, 1, 11 => 0x309b42c4a764b71967700309a765692dc659cab700000c9e9d92dc64500e600309a829d7196745042700309a75c66cd6745042700309a767792dc659cfb700338c269d92e1871967700309a764b861c65111470030992dc659d142ac2d70032dc269d92d674506a700309a764b719674500a700309b129d92e3771967700309a764b7f1c659d14700309a767092e3071914700309b129d92dc659d14700309ae29d92dc659d147
  | 7, 1, 12 => 0xa764b719673ec0e600309c02c4a764b71967700309a75c659d142ac42700338a764b719674500e7c269d92dc659d52450ab800309a764b7194845089700309a764b861c659c4f700309a3e4b719674502d700000c269d92d764506a600000c269d92dc64dcfb600309c0a9d92dc659d14700338c269d92dc64dd14700309a764b7191422481700000c269d92dc645089600309a764b719b059d14700000c269d92dc669cc86
  | 7, 1, 13 => 0xc269d92dc667d67600309a764b7196745095700327c26e3a764b71914700309a75ce719674504270030992dc659d143442d700327c269d92dc64500e700309a764b719674509970030992dcc719674502d700309a768f7196745042700309b5e9d92dc659d1470032dc26c4a764b71967700309a764b719674505c700309a764b719374cd14700333c269d92dc659cda700309ac29d92dc659d14700000c269d97a4b719676
  | 7, 1, 14 => 0x29d9de4b719674500e700309a764b719b945089700000c269d92dc664167600000c269d92e1871937600309a767792dc64dd14700309a764b719672ac89700309a75c659d143444270029d92dc65a5674500e700309a764b719b359cda700000ce29592dc659d14600327c269d92dc659d07700309b8e9d92dc659cfb700309a764b719673ec0e70030fc269d92dc659d14700309a767792e1871967700309a764b719674dcda7
  | 7, 1, 15 => 0xc9f09a764b71914600309b129d92dc66d567700000a764b719374500e600309a75c65c167450427c269d92ddc71967450ab8ccf09a764b719ab59d14800000c269d92ddc719676c26d0a764b7196745089800319c269d92d674506a700323c269d92dc659d1470030cc269d92dc659d14700309a764b71967368ab700309a764b69d674506a700309a764b71967450c7700000c269d92dc659cf8600000a764b861c659c0e6
  | 7, 2, 0 => 0x309b129d92dc669d67700309a764b7199a59d14700309a764b71967520fb700309a764b719674cd147c269d92dc659d143ecab800000c269d92dc659cfb600338c269d92dc659d14700338c269592dc659d147ccf09a764b861c659d14800000c269d92dc659cd6600309a768f92dc659cda700309a764b719672ac9e7c269d92dc659d142aca2800327c269d92dc6521147c2700a764b719674508980030992dc659d141a82d7
  | 7, 2, 1 => 0x309b8e9d92dc64dd14700309a764b719374500e700309a764b7191422442700309a764b87dc659d14700327c269d92e4671914700309aae9d92dc659cab700318c269d92dc659d14700309a764b909674506a700309a764b719674504f700329c269d92dc659d14700333c269d71967450da700309b8e9d92e1871967700319c26c4a764b71967700309a764b7196751914700309a764b861c659c0e700309a75c659d141a8427
  | 7, 2, 2 => 0xc269d9964b7196745036800309a764b719674502a70030dc269d92d674506a700309a764b719143c089700309a764b841c659d14700309a764b71967450c5700309a764b59d5d4506a700000c269d92dc645005600309a764b71967450ef700309a764b719142242d7002e3a764b719674500e7ccf09a764b719c059d14800309a764b719674508d700309a764b71967450e7700309a764b71967368d1700309a768d92dc659d147
  | 7, 2, 3 => 0x309a764b719b959cfb700309a764b861c659d48700000c269d92d142246a6c269d92e1871967450ab800000c9f09a764b6f914600000c269d92e1871967600309a767792dc659d14700309a764b71967450ce700327c269d92dc66e514700309b129d92e4271967700309a764b7196959d14700309a764b7191432089700327c269d92dc659cab7c269d92dc66ad67450ab800309b7a9da564b59d14700309b129d92d674506a7
  | 7, 2, 4 => 0x29d92dc659d484500e700309a929d92dc659d14700309a768a92dc659d14700309b369da564b71914700309a764b719484dd14700000a764b719674500e600309a764b59d141a85c700309a764b719673686a700309b12b8a764b71967700000c269d92dc64dd146c269d92e2a719674504a800309a764b719a159d14700309b129d92dc659d5d700309a764b7e9c659cda700000c27008c1c659d1460030992e30719674502d7
  | 7, 2, 5 => 0xc269d9ddc652114600309a764b719374d914700333c269d92dc659cab700309c0ac4a764b719677c269d92dc659d142ac9a800309b8e9d92dc65611470029d92dc659d1403808700000c26c4a764b718896c269da564b71967450ab800309a764b7196745086700309a764b71967450c3700309a7630719674504270029ea764b719674500e7c269d9964b71967450ab800309be69d92dc659d14700309a764b71967450707
  | 7, 2, 6 => 0x309a764b861c66e567700327c269d92dc6450f0700309b5ec4a764b71967700309a764b719673ec42700309b8e9d92dc659d14700309a764b7196745044700309a764b719674500e700327c269d92dc64502d700000c269d92dc66f914600000c25c659d141082d600309a764b7196745007700309bde9d92e187196770030992dc659d524502d700309a767292dc659d147c269d92e2a71967450ab800327c269d92dc6450427
  | 7, 2, 7 => 0xc9f09a764b4506a600309a764b719b159d147ccf2dc269d92dc659d1480029d92dc66e5674500e700000c269d92dc656114600309a764b7b1c66ad67700309a764b719b94dd14700309a764b719673ecf0700309a764b719674dcab700327c269d92dc6450c8700309a75c659d524504270032dc269d92dc658114700309a764b719673ec2d70030992dc659d214502d700309a764b719a959d14700309a764b71967450397
  | 7, 2, 8 => 0x309a764b7196752114700000c269d92e1859cd1600000c269d92e3771967600333c269d92dc659d0d700309a764b7196745081700000c269d92dc659d14600309b8e9d92db359d14700000c269d92dc64507f600000c269d92d673ec6a600338c269d92d674506a700309a764b7193245089700000c269d92dc659cbd600309a764b8c1c659cda700309b8e9d92d674dd14700309a764b719b359cab700309a764b719673ecc87
  | 7, 2, 9 => 0x309a764b7191436889700338c26c4a764b71967700309a764b7196745025700309a764b861c659c2d700309a768f92dc659cab7c26d0a764b71967450ab800309a764b7196745008700309a769492dc659d14700000c9f09b129d92dc6600309a764b861c659c42700309a769a92dc659d14700000c264b719673682d600309a7a9d92dc659d14700309a764b7196745110700309a764b7196745049700309b2e9d92dc659d147
  | 7, 2, 10 => 0x309a764b719374502d700309a768f92dc653d1470030992dc659d143ec2d700309b8e9da3e4b59d14700309a764b919c659d1470029d92dc659d141080e700000c269d7196736842600309a768992dc659d14700309a764b719674d914700309a764b71967548da7c2700a764b71967450ab800327a764b7196757514700309a764b7193745042700309a764b861c659cf0700309a769292e18719677c269d92dc659d142ac9c8
  | 7, 2, 11 => 0x309a75c659d143ec42700000c269d92e0171967600309a764b71937450c8700000c269d92e1859c6a600309a767792d674506a700309bde9d92dc659d14700309a764b71967344ab700309a764b719a659cfb70029d92dc659d143c00e700309a764b71967368cd700309a764b71937450f070029d92dc659d140b40e7cb709a764b71967450ab800309a764b91dc659d14700309a764b861c659cc8700317c269d92dc659cda7
  | 7, 2, 12 => 0x309a766d92dc659d1470030992dc66ad674502d700309a764b7196753d14700309a929d92d674506a700000a764b59d141a80e600000c269d92dbe59d14600333a764b909c659d14700000c269d92d374506a600309a767592dc659d14700309a764b719b959d14700000c269d92dc659c23600000c269da3dab59d14600333c269da3dc659d147003099364b719674502d70029d92dc659d143200e700309c129d92dc659d147
  | 7, 2, 13 => 0x309c029d92dc656914700000b129d92dc659c0e600309a75c66ad6745042700000c26c4a764b71937600336c9f09a764b71914700309a764b7196757d14700309a764b719672ac6a700327c269d92dc645089700309a764b7b1c659d14700309a764b6e5674dd1470030992e18719674502d700309a764b871c659d14700309b129d9de4b7196770030bc264b719674502d700309a764b7196745033700309b6e9d92dc659d147
  | 7, 2, 14 => 0xc6709a764b71967450ab800309a764b719674501b700309a764b719674502d700309a564b719674502d7c269d92dc669d67450ab800309a764b719673ecda700309a764b7197659d14700309a764b71967450427003099964b719674502d700309a764b71967368d6700309a76187196745042700309b8e9d92d674506a700309a764b59d141a80e700327c269d92dc6450da700309a764b719673ec89700000c26c0a764b719676
  | 7, 2, 15 => 0xc269d92d674506a600309a765a92dc659d147c269d92dc659d142aca6800000c269d92dc659ca6600333c269d92dc645089700313c269d92dc659cab700309a76957196745042700309b8ec4a764b71967700000c269d92dc659d2a600309a764b71967450c8700309b129d92dc659c0e700309a7665719674504270030992e2a719674502d700309a764b71967450f0700309a769292dc659d14700000c26e192dc659d146
  | 7, 3, 0 => 0x29d92dc659d142240e700000cc69d92dc659d14600309a764b719374508970032bc269d92dc659d14700309a764b861c659cda700309a764b8c1c659cab7c269d92e4271967450ab8c269d92dc65f567450ab800309a764b861c659c897c269d9de4b7196745089800309a764b719ab59cda700309a764b7195252114700309a764b59d484506a700309a762a7196745042700309a764b719764506a700309a764b71967450ed7
  | 7, 3, 1 => 0x29d92dc659d143680e700000c269d92e1871944600309b864b719b959d14700309b129d92dc659d48700309a764b811c659d14700000c264b719672ac2d600309a764b719b345089700309a764b71937450da7c26c4a764b71967450ab800309a764b719670b423700327c269d92dc659cfb700000c26c4a764b71967600309a764b861e571967700000c26b8a764b71967600000c26b4a764b719676c269d92dc659d5d450ab8
  | 7, 3, 2 => 0x309a764b71967450d5700331c269d92dc659d14700309a764b6e5674506a700309a764b891c659d14700000c269d719672ac42600309a764b71967548ab700309b424b719674502d700309a769592dc659cda700309a764b719142ac89700309a764b719a659d14700309a765692dc659d14700309a767492e4271914700309a766592dc659cda700327c269d92dc645107700338cce9d92dc659d14700309a764b719a859d147
  | 7, 3, 3 => 0x309bdec4a764b7196770032dc264b719674502d700309b429d7196745042700309b329d92dc659d14700333c9f09a764b71914700309a764b719674500f700309a768f92dc645089700309a764b7196745003700309a764b71967450f3700309a767792dc659ce7700309c024b719674502d700309a764b8a9c659cda700327c269d92dc645005700000c269d92dc659c5c60030992dc65b5674502d700327c269da624b719147
  | 7, 3, 4 => 0x30992dc659d140b42370032dc269d7196745042700309b3e9d92dc659d14700309a764b719674502c700309b129d92dc66e56770029d92dc659d140380c70032fc269d92e1871967700309a764b719674c914700309a764b719674503e700327c269d92e1871967700309c029d7196745042700309a764b719673ecb2700333c269d92dc659cfb700000c26d092dc6549146ce333c269d92dc659d14800309a764b7199059d377
  | 7, 3, 5 => 0x327c269d92dc66cd14700309a764b719674dcfb7ce309a764b719674dd14800309a764b71967368bd700309a75c659d141084170029d92dc659d1e4500e700336c269d92dc659d147c269d92dc659d1422481800309a764b7196745089700309a764b719a759cc8700327a764b719674500e700309a764b719142247f700309a764b7191422483700309a764b719674a842700327c269d92dc64dd14700309a764b71914344897
  | 7, 3, 6 => 0x309a764b59d143206a700309a764b719672aca2700309b429d92dc659cda700309a764b795c659d14700309a764b911c659d14700327c269d92dc6450ab700309a764b59d143c06a700309a764b771c659cab700309a764b719b359cfb700314c269d92dc659d14700309a764b59d141a82d700309a764b71967450da700309bfa9d92dc659d147c269d92dc659d4845089800309a764b5d9674506a700309a764b59d141a8427
  | 7, 3, 7 => 0x333c269d92dc64dd14700327c269da3e4b71914700309bfa9da55c659d14700309c029d92dc659cda700338c269d92dc659d10700309b129d92dc659c42700309a764b719142246a7c9f09b8e9d92dc659d14800309a764b719673ecab7ce309a764b71967450ab80029d92dc659d140380d700309a766571967450da700327c269d92dc66f914700309a764b719674509e700000c269d92dc651114600333c269d92e18719677
  | 7, 3, 8 => 0x309a764b719a459d14700338c26e392dc659d14700000c269d92e2871914600309aae9d92dc659d14700309a768f92dc659cfb700319c264b719674502d700309b129d92dc659cf070032dc269d92dc659cda70030992dc669d674502d700000c269d92dc659c4f600333a764b719674500e700309b429d9de4b71914700000ccf09a75c659cda600309a764b7196745092700309b129d92dc659c1b700309b129d92dc659c2d7
  | 7, 3, 9 => 0x309a764b719673ecd1700327c269d92dc659d1470029d92dc659d374500e700309a764b719ab59cab700319c269d7196745042700000c26c4a764b59c6a600309a764b861c66cd67700327c269d92dc6450d1700309a764b831c659d14700309a75c669d6745042700000c269d92e1071967600309a764b719674500c700000c269d92dc659ce7600309b129d92dc659cc8700309a764b861c659d3770030992dc659d140b4277
  | 7, 3, 10 => 0x309a764b71937450ab700309a764b719374d1147c2700bee9d92dc659d1480033ac9f09a764b71914700309a764b719142247c700309a764b719674506370029d92dc66cd674500e700309a75c659d2a4504270030992e42719674502d700309a764b861c659cab7c269d9de4b71967450ab8ccf09b8e9d92dc659d14800309a764b7196745017700309a764b719b34dd14700309a764b719674791470032fc269d92dc659d147
  | 7, 3, 11 => 0x309a764b8a1c66e514700309a764b719674500d700327c269d92dc64506a700309a766592dc659cab700309b124b719674502d700309a764b8c1c645089700309a76427196745042700000c269da0e4b59d14600309a768f92e187196770029d92dc659d142ac0e700309a764b7196745040700309ae69da564b71967700000c269d92d671a85c60030992dc659d5d4502d700309a764b7196745107700000c269d92e2a4dd146
  | 7, 3, 12 => 0x309a766492dc659cfb700309a764b921c659d14700309a764b719673ec6a70029da3e4b719674500e700309a764b719672ac9a700309a75c659d5d45042700309a764b71967450b7700309a764b7196745005700309a769892dc659d14700309a769592dc659cab700309a768f92dc64dd14700319a764b71967450fb700309a75c659d141083b700000c269d92dc658114600309a765e92e3071967700309b124b71967450f07
  | 7, 3, 13 => 0x29d92dc8719674500e700309a764b71967450367c26e3a764b71967450ab800000c7709a764b71914600327c269d92dbe59d147c269d92dc659d142ac0e800000c26dea764b59d14600309a764b861c659cd1700319c269d92dc659cda700309a764b8a9c659cab700309a764b71967450b2700309b129d7196745042700309a764b7199b59d14700333c269d92dc659d14700000c264b719142242d600309a764b719a759cda7
  | 7, 3, 14 => 0x309a829d92dc659d14700309ae69d92dc659d14700309a764b719b359d14700309a764b909c659cda700309a764b719b859d14700309a764b899c659d14700309a764b59d143686a700309a764b8620971967700309a764b719674dd14700309a764b719674504a70029d92dc659d143440e700000c269da35c659d14600309a764b71937450d1700000c269d7191422442600309a764b7195245089700309a764b59d142246a7
  | 7, 3, 15 => 0x309a764b719374506a700309bdee3a764b71967700309b129d92dc659cda700309ad29d92dc659cda700309a768f719ab59d14700309a764b71967450ab700309a76777196752114700309a764b7199f59d52700327c269d92e3071914700309a764b719674d114700309a764b71967574da700309a764b861c659c6a700309b129d92dc659c89700309a764b719a6450fb700000c26cda764b71914600309a764b89dc659d147
  | 7, 4, 0 => 0x309a764b739c659d14700309a764b719674b514700309c029d92dc659cab700309a768d719b959d14700309b6a9d92dc659d14700309a764b719672ac9c700000c269d92dc636889600000c9f0992dc64502d600309a768f92dc659d14700309b429d92dc659cab700000c269d9c24b71914600309a764b8c1c659cfb70029d92dc659d141a80e700309a764b719be59d147c269d92dc659d48450ab800000c269d92dc659d106
  | 7, 4, 1 => 0x309a764b719143ec89700000a764b719140380a600309a764b721c659d14700309a764b731c659d14700309a764b71967450f4700000c9f09a75c645042600327c269d92dc654914700327c269d92d674506a700309a764b71967450c1700000c269d9d24b7191460032dc269d92dc659cab700309a764b805c66cd67700309a764b7196756114700000c264b719673ec2d60030cc269d7196745042700338c264b719674502d7
  | 7, 4, 2 => 0x333c2700a75c659d14700000c26e392db359d146c269d92dc66e567450ab800309a764b719674510d7ccf09a764b7196745042800309a764b719674507f700000c269d719673ec42600309a764b71967548fb700309a764b7196745083700309a764b59d141a863700338c269d719674504270032dc26e3a764b59d147c26e3a764b719674506a800309a764b71967450d1700337c269d92dc659d14700000c26f7a764b719676
  | 7, 4, 3 => 0xc264b861c659c2d6003099de4b719674502d700309a764b7e9c659d1470029d92e30719674500e700309a764b719140380a700309a764b719674510a700309a764b8c1c64dd14700309a764b719674506170033ac269d92dc659d14700309a765792dc659d14700309a764b825c659d14700000c269d92dc65691460030992dc659d140b42a700327c26c4a764b71967700309a764b7197059d14700309a764b8c218719677
  | 7, 4, 4 => 0xc269d861c659c42600309a76777196745042700309a764b861c659d5270000092dc659d140b40e600000c9f09a764b718da600309a764b861c645089700000c264b719374502d600309a764b7196745014700309a765292dc645089700309a764b749c645089700309a766492dc659d14700309a764b719674506a700333c269d92d674506a700309a767e92dc659d14700309a764b719ab45089700000c269d92dec719676
  | 7, 4, 5 => 0xc269d7193745042600309a764b7199a59cda700000c269d92dc659c1b600309a764b719524dd1470032dc269d92dc659d0a700309a764b59d374506a7c269d92dc669d6745073800309a764b719a759cab700000cb69d92db959d146c269d92dc659d142ac42800338c269d92dc659cda7
  | 8, 0, 0 => 0xc269d92dc669d67451f2dc269d92dc659d147c2700a764b71967451f09b429d92dc659d14700309a764b719672adb09a764b8a9c659d147c269da564b71967451f09a766592dc659d147c269d92e1871967451f09a764b719ab59d147c269d92dc659d143edc00c269d92dc659cda600309a75c659d14109b09a764b719675491470030992dc659d140b5b09a764b8c1c659d147
  | 8, 0, 1 => 0xc269d92dc659d48451c00c269d92dc659d146c26e3a764b71967451f09a764b719674500e70029d92dc659d14039800c269d92dc64dd14600309a764b861c659db09a767792dc659d14700309a764b719673edb38c269d92dc659d14700327c269d92dc6451800c269d92dc6450896c26c4a764b71967451f09a764b71967575147c269d92e4271967451f19c269d92dc659d147
  | 8, 0, 2 => 0xc269d92dc659d14345f09a768f92dc659d147c269d92dc659d142adf09a764b719b359d147c269d92dc659d37451f33c269d92dc659d147c9f09a764b71967451f09a764b71967450da7c269d92dc659d14225c00c26c4a764b71967600309a764b59d141a9b09a764b71967450c87c269d92dc659d143c1f09a764b719674502d7c269d92dc659d14109f09a764b719b959d147
  | 8, 0, 3 => 0x309a764b719674506a7
  | 9, 0, 0 => 0xc269d92dc659d146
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
  | 0, 0 => 0x1c731c64740003fffffff030000fc0ffc1c0c0003f003f0003000003ff03fc000003fffffffff0000ffff0003fc00000003fffff
  | 0, 1 => 0x3ff00000003fc0003fffffffff0000ffff00000000000003fff000000fc00fc03fc00000fc00f8fc000000000003f000038e338e6e2
  | 0, 2 => 0x1c1f0000fc1c0ffffc0ffc0ff00ffff0000fffffffffc00000ff00039c0000039803f18fffffffffffc6300000064000ffffffc000ff
  | 0, 3 => 0xffff00001c67fff18fffffffffffc631c731c6477f18c0003ffffffc6300001c6477f18c000000000fc0000001c6400707ff03ff0703
  | 0, 4 => 0xfc03ff8f800fc00f8fce3e0000003e3f00e738e338e6e2039c0000e39b880e7000000000000000000e39803fffc0003fffff
  | 0, 5 => 0xfffffffffffffffffffffc00000ffff0000fffffffffc000000000fc000000fffc03f0000003fff00039c0000ff9bfc0003f003f00ff
  | 0, 6 => 0x631c731c6474018c71cc0001d1c1ffc0ffc1c0c007ff03ff0703001ffc0f00000ffffc0ffc0ff0003ffffff0003fc0ffc0ffc00000
  | 0, 7 => 0xfc00fc03fc0003f000000ffe3e003f003e3f00f800fc00f8fc03e003f00003f00e738e338e6e2039ce38c00038bf18c71cc7191d
  | 0, 8 => 0xfc00fffffffc03fffffffc719ffffffffff0067fc0ffffffffffff03ff0000fffc000ffffffc000ff03ff00000000000003fffc00000
  | 0, 9 => 0xfc630073006403f18c000000000fc000000006400707c003ff07031c1ffc0ffc1c0c707c003c00700fffffffffffffffffc000000000
  | 0, 10 => 0xffff03ff03fc03fffc0ffc01900fc6300731c6477f18fffffffffffc631c731c6477f18ff1fff1f03fc631c731c6407f18c0ffc0ff00
  | 0, 11 => 0x39c038ce39b880e738e338e6e2039ce38ce398080e700e300e600039c0000000000000000000e600ffffffff0067fff18c71cc0191d
  | 0, 12 => 0x39c03ff0398000003fffc00000000003ff000003f0000003fff00fc00000003fc038f800fc00f8fce3e003f003e0000e738e300e6e2
  | 0, 13 => 0x3fffc03fffffc0ffc7ff1dfffffffffffffffffff003f00fffffffffffffc0ffffc0ffc0ff00ffff03f003e003fffc000000000
  | 0, 14 => 0xfc631c031c6474707c700ff07031c031c731c6474700ff03ff07031c031c031c0407fffffffc0fffffc00fc0003fffffffc0ffffffff
  | 0, 15 => 0xfc00fc000c0e738e338e602039ce00ce39b880073803380602fc63fffffffc0ff18c71cc719011c1f1c0f1c1c04718c71cc7011d
  | 1, 0 => 0x1c1ffc00fc000c707c0000000001c00fc0ffc1c000003f03ff00030000fc0f0000007003f003f07031c000000fc1c000073f033f0603
  | 1, 1 => 0xfffffc0ffffc0c7ffff03ff07ff1c1ffffffffffc707c0fc00f8fc1c1ffc7ffc7c7c707ffffffff031c1ffc0ffc1c0c707c0003f0700
  | 1, 2 => 0x39cff8cff980ff1fff1fff1f031ffffffffc1ffc7f800fc3f07fc1ffffffffc1c0ffffff03ffffffe3e0fc0f03e3f3f1fff03ff1f1f
  | 1, 3 => 0xfc000000fffc03f000000071900fc000000000000000070007001de06003f003e3f3818001c00181cfffffffffffc0f8f83ffc3ff803
  | 1, 4 => 0xfc630070006073f18c000000000fc001c731c6400000071cc7001de0601c73006070000071cc00000fc001c001c6477f18001c07191c
  | 1, 5 => 0xfc63fc7ffc7c7ff18c7ffc7ff1dfc63ffff1c67fff18c71cfffffffc631c731c6477f18c71cc00000fc6300001c6403f18c70007001d
  | 1, 6 => 0xffff1c73fffffc0e7071cf8e6e2fc7f1c73fc7c7ffffc71cc7ff1dffff1c731c67fff18fffffffffffc6303f003e3f3f18f8e338e6e2
  | 1, 7 => 0xfc7f1c7f1c7c77fffffffffffffffffffff1c67fffffffffc000ffffff0000000003fe738e30719e2fc7ffc7f1c647ffffc7ffc7191d
  | 1, 8 => 0x380000000000000000e00000000000000003800000000000000e0fc7ffc7ffc7c7f81f381f381e1effff1fff1ffc740e707e307e61d
  | 1, 9 => 0x380000000000000000e000007e0c7e0c7e1e1039c038c039b800e700e038e6e2038003f003e3f00e000e000e0e0
  | 1, 10 => 0x380000000000000000000000000000000e038e038e0e2fc63e073e067880e7380038e6e20000e000e0038800000000000e0
  | 1, 11 => 0x39c038ce398000e7000038e6e20000fffffffffc00000003fff000000e38ce39b88000000038e600000000000000000000000380000
  | 1, 12 => 0x3800380e39b800e0000038e600038003800383800e0000000000000000380e39800000000038e6e000631c73e39874007380338e602
  | 1, 13 => 0xe038e038e6e20000e000e39b88000000038e6e000000000e3980000038003800e200000000000000000380038e600
  | 1, 14 => 0xe38c000000000000038e6000000000000000000038e33800e20380e38c038383f18f8e307191d039ce38c03980000038e3000000
  | 1, 15 => 0x39ce00ce018080e700e300e600039ce38c0003880e7000038e6e2039c000000000000038e338e6e20380e38ce39b8000038e338e600
  | 2, 0 => 0x39c03800383800e700e0000000039c00000380000e700000000e0039c00000000000e70000000000039c1c731c64740e73f03ff0703
  | 2, 1 => 0x39ce000e39b880e700e038e6e0039c0000e398000e70000000000039ce380e383880e738003800e2039ce0000000000e70000380000
  | 2, 2 => 0x39ce3ffe3ff880e73ffff8e6ff039ce38cfffffc0e738e338e6e2039ce38ce398000e738e33800e2039ce38c0383800e738e3000000
  | 2, 3 => 0x3ffe38ce39bfc0e73fffffffff039cffffe39b880e738e33fffe2039cff8cff9bfc0e738ff38fefe039c03f003e3f00e73fe3ffe7e3
  | 2, 4 => 0x3ff00000000000e73ffff8e6e2039cff8ce39bfc0ff38ff38e6fe039fff8fe39b8c0fff8fff8e6e2ffffe38cfffffc0e738e33fe6ff
  | 2, 5 => 0x39cff8cff9b8c0e73f003f0003ffffe3ffe3ff880e738fff8e6e203fffffffffffc0fffffff8e6ff03ffe38ce39b880ffffffc000ff
  | 2, 6 => 0x3f00000000000000000000000000000000000000000000000000000007e7ffe3ffe7e31f9ffc0ffc1c0c0e73fe3f8e6e2
  | 2, 7 => 0xfc6300730067f3818001c0018fc1c1f000f001ff00f800fc0000fc00000000fc03fc00000000000fce3e0000003e3f000000fc00f8fc
  | 2, 8 => 0xe00000000000000000000000000039c038c039bf00e000e000e0fc038000000003f000000e00000fc000000000383f000000000000fc
  | 2, 9 => 0xe000000003e3f380000000000fce000000003e00000000000000fce380038003e383807ff03c0f803e00003f003e3f3800000000f800
  | 2, 10 => 0x3f000000fc000000038003f0038380707c0fc3f0703000003f003e3f000000fc000000000000000000038e000e000f8fc
  | 2, 11 => 0xe3e003800383838f83f03ff0703e3e0000000000380000fc00f8fce38003f003e38380000fc00f800038003f00383f000000fc0000fc
  | 2, 12 => 0xe3e003f003e3f38f800fc00f800e3e003f00003f38f800fc000000e3e0000003e3f38f8000000f800e3e003800383f38f800000000fc
  | 2, 13 => 0xe3ff03f003e3f38ffc0ffc0f8fcffff03f0fffffffffc0fc00f8fcffff03f003fff38ffc0fc00f8ffe3e0ffffffffff8f800ffc0fffc
  | 2, 14 => 0xfc6300000003f3fffc0ffc0fffcffff03f003e3f38f800ffc0f8fcffe003f003fff38ff00ff00fefcffe303f303e7f38ffffffc0f8ff
  | 2, 15 => 0xe000e003f800000000000fcffe31ff31fe7f7ff8c0fc00f8fcffe31c731c6477f18c7fcc7191dfc631c731fe477f18c71cc719fd
  | 3, 0 => 0x39c0000000000000000000000000000000e39bf000000000000fc039ce38ce39b880e7000000000000000000e398000000000000000
  | 3, 1 => 0x39c00000003f00e700e000e0fc039c00000003f00e738e338e6e2039c00000000000e70000000000000000000000000e738e338e6e2
  | 3, 2 => 0x3f0e398038e738e338fee2039ce38ce39b8b800000038fe0000000000e398038f838fc38f8fee3e003f003e3f00e738e338e6fe
  | 3, 3 => 0x39ce3fce39b880e700fc000000039ce38ce39b880e700000000000000e3fc0000038f800fc38fefce3e003f003e3f38f800fc00f8fc
  | 3, 4 => 0xe3fce3fce3fbfb8ff00fc00f8fce3fce38ce39b8b8ff0000000000039ce3fce39bf80e700fc0000fce3e0e3fc03e3f38f800fc00f8fc
  | 3, 5 => 0x3f000000000000fc0000e000fc03880ffc0ffff000000000000fc00000000000000000000000000000000000000000000
  | 3, 6 => 0xfc000003f000000000000fc0000fc00e0038bfffff0000ff000000fc0000000000000000000000000000000000000000003f00fc
  | 3, 7 => 0xe000e003f800000000000fc0000000000000000038003800e20000fc00fc000c00000ffc0ff00000000000000000003f003f0000
  | 3, 8 => 0xfc0ffc1ffc0003f003f00ff0000fc00fc00000003f000000fc0000fc0000000000000003f00fc000000000003f000000003f0000
  | 3, 9 => 0x1c1ffc0ffc1c0c0ffffffff00ff03ffffff0003fffffff003fffffffff0000fffffc0e73f003fe6fffc63fc00fc67fc0003fffffffff
  | 3, 10 => 0xfc630000000003f18ff1cc7191dfc00fc00fc67fff18c71cff191dfc000000fc6400707ff03ff07ff1c1ffc0ffc1c0c0003f03ff00ff
  | 3, 11 => 0x380ff80ff83fffffffffff19fffc63fffffffffff18ff1cff19fffc63fc00fc03fff18c71cc719fdfc6300700063f3f18c71cc7191d
  | 3, 12 => 0x39ce38ce39b8800000003fff0000000000ff980000000003f000000000000e39800000000038e60000000000000000000000038e600
  | 3, 13 => 0x39ce38cff9bf80e000e03fe6fc038003800383f00e738e33fe6e2039c0000fc00000e738e338e6e2039ce38ce39b880e70000000000
  | 3, 14 => 0xfc00fc03fc000000038e6fc000000000383f000000000000fc00000000e3980000000000000000000fc00fc03fc0003f0038e600
  | 3, 15 => 0x39ce38ce39b880e738e338e6e2039c00000000000003fe30000000380ff80ff9bfc0003f003fe6ff0000fc00fc03fc00000003fe600
  | 4, 0 => 0xfc00fc03fc0e73fe33fe6e20000ff8cff98000003fe33f00ff0000fc00fc03fc0e73fe338e6fe039cff8ce39b880e73f00000000
  | 4, 1 => 0x39ce38ce39bf80e700e000e0fc039c00000003f00e738e338e6e2039c1c001c00740e73f033f0603039c00000000000003fe33fe6ff
  | 4, 2 => 0x39cff8cfc03fc0e73fe338e6e2039cff8c0000000e73f003fe6ff039ce38cff9b880e700003fe600039cff80ff83fc0e73f003f00ff
  | 4, 3 => 0xe3e003f0ffe3f38f800fc00f8fce3e003f003e3f380000003ff80003ffffffff9bfc0ffc000000000039cfffffffffc0e73fe33fe6ff
  | 4, 4 => 0xe3e000000000000003ffc3f00ff0000fc00fc03ff8f83ffc00f8fce3e003f003e3f00003ffc000000e000fc00ffe3fc0003f003f00ff
  | 4, 5 => 0x38ff3fff3ffeffe3fc03f003e3f00e73fff3fe6ff039cfffce39b8b8f83ffc3ff8ffe3e0fc00fc03ff8f800fc00f8fc
  | 4, 6 => 0xe39800000000000000000000000e398000000000000000fc0000001c64000ffc0000000ff0000fffffffffc0000000000000
  | 4, 7 => 0xe3980000000003f0000e0000000e3f800000000038e60000000000000003800000000f8000000000000000000000003fff00
  | 4, 8 => 0xfc000000fc0003f00000000f800fc000000000003f00000038e600fc00ffff0003fff00000000000000000000ff980000000003f0000
  | 4, 9 => 0xffff03fffffc03fffc0ffc0ff00ffff0000fffffff003ffffffffffc000000fffc03f0000003f0000fc00000003e003f000000000000
  | 4, 10 => 0xff800380ffff83f18c71cffff1dfc630000fffc03f18c71cc7191dfc631c731c6477f07ff03ffff03fc1ffc0ffc1c0c707ff03ff0703
  | 4, 11 => 0x39ce38cff9b880e738e338e6e2039c00000000000e738e338e6e2039c000000000000038e3000000fc00e000ffff8bf0000003fff00
  | 4, 12 => 0x3f000000000000fcff9ce38cffff8bfe700003fff00ff9ce38ce39b8bfe70000000000fc00e38cfffc03f0000003fff00
  | 4, 13 => 0xe3e003f003e3f00e000fc38e6e0000003f0000003f0000003ffffcfc0000000003f3f0000003fff00fc0000000003f3f0000003fff00
  | 4, 14 => 0xffe003f0fffff3ff800fc00f8fcffe00000fffc03ff800fc00f8fcffe00000000003f0000fc3fff00fc000000fffc038f800fc00f8fc
  | 4, 15 => 0xfc00e39b880003f00000000fffce3fcfffffbfff00fc00f8fc039ce3fce39b8bfe700003ffffcfc000000fffc000e700000000fc
  | 5, 0 => 0xfc000000fffc000003f003fe6ff0000fc00fc03fc0003f003f00ff0000fc00fc03fc00000000000fc0000fc00fc03fc00000000000fc
  | 5, 1 => 0xfc00fc00fffffff0000003ffffcfc000000fffc03f003f003f00fffc00000003e3f3f000000000000fc00fc00fffc03f0000003fff00
  | 5, 2 => 0xe38c00000000000003fffff00000000000003ff83ffc3fffffffe003f003e3f3fe73fe33fffff039cff8cff9bfc0e73fe338e6e2
  | 5, 3 => 0x3ffffff0003fc0003fffffffff0000ffff0000000003f00000000000003f000000000000000000000000fc0000000000000fc000000
  | 5, 4 => 0xfc00ffff1c6400707ffffff07031c1ffc0ffc1c0ffffffffc0ff00ffff03ff03fc000e73fffc0e600fc63ffff0064000ffffffc000ff
  | 5, 5 => 0xffff0000000e03fffc0e0e0ffffffff1c67fff18fffffffffffc63ffff1c6477f18ffffc00000fc631c731c6477f18c000000000
  | 5, 6 => 0xffffe39b880003fffc000000380ffffe39b800003ffff8e6000000ffff000000000000038e600000000000000000003ffff800e2
  | 5, 7 => 0x39ce38ce39b880e7000038e600039cff8ce39b880e73f003800e2039ce3fce39b880e700fc00e0e0039ce38ce39b880e70000000000
  | 5, 8 => 0xffff0000000fffffff8e6ff039cfffffffffc0e73ffff8e6e2039cffffe398000e73ffff800e2039cffff0383800e73fffc00000
  | 5, 9 => 0xe3e0ffff0000038f800fc00f8fce3e003f003e3f38f80000000000e000ffff03e0000003fffc000fc0000ffff00000000000000000fc
  | 5, 10 => 0xe3fcffffe3fbfb8ff00fc00f8fc039cffffe39bf80e73fffc000fc039c00000003f00003ffff8e6000000ffff0000038f83fffc0f8fc
  | 5, 11 => 0xfc00000003f003f00ff000003f00003f000000000000fc000000000000000003fffff00000000ffff0000000003fffc00000
  | 5, 12 => 0x39cffffff9b880003fffffe6000000ffff000003f18ffffff19ff0000fffffc03fc0003fffc000fc0000ffff0000000003f003f00ff
  | 5, 13 => 0x39c03f00383f00e700000000fc039ce38ce39b880e700000000000000ffffff9bfc0003fffc000000000fc00fc03fc0000000000000
  | 5, 14 => 0x39cffffff9bfc0e73fffff00ff039cffffe39bf80e73ffff8e6e2039cffff0000000e700003fe600039cff8cff9bfc0e73f003f00ff
  | 5, 15 => 0xfc00ffff000003f0000003fff00fc0003f003e003f000000000000fc0000000000038ff00fc00f8fce3e0ffffffe3ff8f800fc00f8fc
  | 6, 0 => 0xfc00fffffffffff0000003fff00fc000000000003ff83ffffffffcffe003f003e3f3fe73fffffffe2ff9c0000fffc03f003fffffff00
  | 6, 1 => 0xfffffc0ffc1c0ffffff003f0003ffff03ff03fc03fffffffc000ffffff0000fffffffffc00007191dffff0000000003fe700003fff00
  | 6, 2 => 0xffff0000e39803fffc000000000ffffe000e0038bfffc0e000e0e0ffff1c731c6477fffc70007001dffff0070006073fffffffffff03
  | 6, 3 => 0xffff0000000003fffc0e000e0fcffff00000003f3fffc000000000ffff0000000003fffc000000000ffffe38ce39b8bffff8e3000000
  | 6, 4 => 0xffff03f003e3f3fffc0fc00f800ffff03f00003f3fffc0fc000000ffff03f0000003fffc00000f8fcffff000003e003fffc00000f800
  | 6, 5 => 0xffffff8cff9bfffffc0003fe600fffffc00fc03fffffff00000000ffff0000fc0003fffc000000000ffffe3fce3fbfbfffc0ffc0fffc
  | 6, 6 => 0xfffffc00fffffffffc0fc3ffffcffff03f003e3f3ffff8e33fffe2ffff0000fffc03fffc000000000ffff0000000003ffffffc3ff8ff
  | 6, 7 => 0x3fffffffffff00fffffffffc03fffffffffc0f8fcffffffffe39b8bfffffffc00000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc310c6430000124952530000004805480c00000120012000000000125014c00000092409286c000024900001200000000092824
  | 0, 1 => 0xa5000000024c0001b6d5b7b6c00006db5494d2000012495b7b2400006c906ca1b0000096c09786c0000249024a1b00001861186260
  | 0, 2 => 0xc0d000090100c942004940d7002508000026b0909420000008400250800000210000001b6d5b7b6c0000000000000002949240000db
  | 0, 3 => 0x48a5000014225d2085b6d5f7b7d48210c311c647520840000d2835482100001420552084000040011480000001420103035201760703
  | 0, 4 => 0x48a50000b4a2dd868096c09f8fc61a0000026a2d0963186138e6e2258c0000a29288963000020848225080000a2908122940000d28b7
  | 0, 5 => 0x6dad6db5fffffdb6b5b6d76d7db6dad0000b6b2ddb6b40002484936d084925fffc91b4200002dac246dad0000b6b2dd2295b243f28ff
  | 0, 6 => 0x631c730c6474018c5148000190c1f900a90100c005f603d203030017900a00000c9d68092808400025226da0001200948092800000
  | 0, 7 => 0x48a5b490b4a3fc0296d240000db63e026d026a3f00b809fc0978fc02e026d00003609e728a228a4e20294a288000309218c51485081d
  | 0, 8 => 0x6f5ab6dab6b1b12bdedb68508df02f7b6da00036c0bdffffdb7bff02f7db6f6deedc0bdedb68000db02f7924a00024c094adb6800048
  | 0, 9 => 0x90420063004402410801080000090000021004400707c003e40703141a480f481c005068003c007006fffb6dab6b3fdbffe492a48493
  | 0, 10 => 0x9252036f014c02494809ac01100d86300631464564109b7ddb7b6c90420c730c64324109219d21300904208630844024108059c05300
  | 0, 11 => 0x279c030ca39a889c618e318e6602718430c4318009c600c300c60027180208021000942004100c60092f7b6fb00476e418c51cc01119
  | 0, 12 => 0xb75a036f035c024949bffd253489252036f014c02d4212495bff24b5080125035c028d009fc09f86ca34003600340009e728e300c6c2
  | 0, 13 => 0xdaf7036fb5eedffdec0dbc5df15b75a6fff6ffdb2dd69bb69bac6cb75a4b6f4b5c02dd680dbc0d700b75a036a035002dd68092808400
  | 0, 14 => 0x582318031c2454703c600e6050318031c331c6434600d601d6030118031803180406dffedffc0d7dbb5adb5b5035f6ffffc0dbedffb7
  | 0, 15 => 0x805d800d8000c9c730c330c602259cc00ce29a88107300330060298435967594c06610c618c611011c1b180f181c04618c714c60119
  | 1, 0 => 0x1c1fd80ad8100c707e402a404031c1ad80fd81c00605f603f603031012d80f480c0070376017607031c084805d81c003077603360603
  | 1, 1 => 0x3d1fd80fda1c0c72ff603f607931c1ffdbffdfdbc707ed6ead7c6f1c1fdc3fdc7c3c707f64bf657031c1fd80fd81c0c707f603f60703
  | 1, 2 => 0x2f1ddb0cdb180e717f61bf617031efffedfd81f6c7ba1bb57607d81e5fda4fd81c0df6ff603ffafb771b2d80f6eaed170ff603f70f17
  | 1, 3 => 0xd80049257dec936000208471904d8000000100001208470407081dc06025f025e1f3018011c01181cbf5fdb6fdb5c0ead176d836d003
  | 1, 4 => 0xd8631472146077618c410840011d8421c731c6433618c71cc7191dd0621c730c6472410871cc21108d8211c311c6477618031c47191c
  | 1, 5 => 0xd8635c775c6c77618c75dc75b1dd8633cf31c6577618c71ccf393dd8631c731c6477618c71cc61119d86318631c6457618c71487081d
  | 1, 6 => 0xfdef1c73bef6fed73871ceab5aadc6f1c739c747ff5ac71cc79d1dd8e71c731c667f618df7ddf7b7dd86335f235e1f7618dc719c6271
  | 1, 7 => 0xdc7b1c7f1c7c776bdffffdf7bffdaf7befb1c677f6bdedb68400dbdaf7924a10024f6a52aaa4719c6d8779c7b1c647f69cc79ec7191d
  | 1, 8 => 0x2380020002020008008e00040402100010023808002008200820e0dc7fdc7fdc7c7f11f311f311e1eff7b1f7f1f7c75bce47c707ce1d
  | 1, 9 => 0x848000800208000382010004000004000e08080ee0cee0cee1e12798238c239b809e308e028e4e2238027b027e3b08e008e008e0e0
  | 1, 10 => 0x25080100a390809420000208400000041044108008e138e038e0e290c6e0e3e0c788963382038a4e20084e080e0838802128202820e2
  | 1, 11 => 0x2718430ce39880963104138e6a225086db5effdb094212497bff2425086184e39980942104138e62025084104c31800942100038a420
  | 1, 12 => 0x27886384e39b809e210c138e6a027882380a393809e2008020848027086384e39980962186138e6e0256b5556e398e4947304338e622
  | 1, 13 => 0x21082080000009e338e138e6e2258ce184e39b88963386138e6e2258cc104e39a88963382038a4e2258c8000821208942386138e660
  | 1, 14 => 0x2718e38cc319009c630c338e620271882088210000a538e33862e22390e38c638b8128c78e3154a552718e38c43190008438e3104240
  | 1, 15 => 0x279cc20cc21a089e720c320c682279ca2888213089e7208228a4a2279c82088212089e738e338e6e22798e38ce39b809c638e338e660
  | 2, 0 => 0x279ca388a393889e728e220c4c2279c8308a392889e728a228a4e2279ca2888213089e7208228a4a2279c8e398e76389e73283728782
  | 2, 1 => 0x279ce38ce39b889e738e338e6e2279cc30ce39a889e730c330c682279ce388e393889e738a238a4e2279ce288c213089e7308238a4a2
  | 2, 2 => 0x279ce3ade3df889e739e738e6ea279ce38ce7bb989e738e338e6e2279ce38ce39b889e738e338e6e2279ce38ce39b889e738e330c6c2
  | 2, 3 => 0x27bde38ce39bcc9e73bef7bffee279cefbdebdfa89e73aeb7bffe6279cef9cefbbb89e739ef39feee279ca7b8a7f3b89e73ae37ae7e2
  | 2, 4 => 0x27ff924a82124c9f7bdf7b8e6ea27bdf79ce39bec9ff39f738e6fa279ff38ee39b8c9f7b8f3b8e6e26fbde38cf7bbddbef78e33deef7
  | 2, 5 => 0x2f9dfb8cfb9b8cbe77682368483b7dee3efe3df8adf7b8fbf8f7e227ffffffeffffc9fffdf7b8e6fb27fff3cee39bcc9ffedb6a084db
  | 2, 6 => 0x40a0249024a3f102800000000904000249024a1b000009240000484000000024a090fe7fee3fee7e33f9fda0fda1e0cde7bee3fae7e2
  | 2, 7 => 0xd0e224f324e7f3038093c0938fc54ba249f24bff10b809b40928fc48a52490b4a3fd22949242d28ff61a0249026a3f1028096c0978fc
  | 2, 8 => 0xe1000000020002000004800500067b8279c27bbf18e809e409e8fc63a0269026a3f10a809e40968fc61a0259027a3f1868092409a8fc
  | 2, 9 => 0xe1a025b027e3f3868092409a8fce10025b027e1b3028096c0978fce38023a027e393845e44a89f827e10025b027e1b3840004809f824
  | 2, 10 => 0xc2e026d024a3f309009fc09786ca3c027f023c3a239349fc24544b824027f025e1b209009fc005048824002400000038e809ec09f8fc
  | 2, 11 => 0xe3e023c02383c38f81291528390e3e002400202438f809fc09f8fce3c027f027e3b38d009fc09f86ce3e027f027e3f30b809fc0978fc
  | 2, 12 => 0xe3e027f027e3f38f809fc09f8fce3e027f027e3f38f809fc00d0d8e3e027f027e3f38f800d809f8b4e3e027d027a3f38f809b409a8fc
  | 2, 13 => 0xe3f7b7fa27e3ff8fc89fe89f8fcefed27f0b7f3ffbfb49fc2dfcffe7e827f027f3f38f949fc09f8ffe3e06ff56feff38f809fd49fbfc
  | 2, 14 => 0xd8e334d234a3f7dfe89ffc9fffcf7fa27fa27f3f3cfc89ffc9fbfcf7e827f527fff39fe09ff09fefcf3e227f327e7f38fdedfe89f8ff
  | 2, 15 => 0x40a4e490e4a3f902929242928fefbe33ff33fe7f7ef8cdfc8df8fdfbe31e731e6677698cffcc7595df9631d733fe4f7638cf3ccf39fd
  | 3, 0 => 0x279ca69882132808429a600004865a86594e7bbf196a092429acfc679ce38ce7bb999e7208229aca665084104e7b891942000029ac24
  | 3, 1 => 0x67bce79ce7bbf99ef29e629ecfe67bca698a6b3f99ef38e338e6f267bc82088212499e729a629acee6718a698a6b1b09e739e738e6ea
  | 3, 2 => 0xa74867f4e3d9a39e738eb39fee6a79ce3ace3db8b942104939fe24a5084124e3d8838f939fc39f8fee3e4a7f0a7e3f99ef39e739eefe
  | 3, 3 => 0xa7dce7fce3dbaa9f729fe20d4caa7dce3cce39b8a9f720922084828250e7fc4149239fa19fd39fefce7e827f0a7f3f38f819fd19fafc
  | 3, 4 => 0xe7fce7fce7fbfb9ff29fe29fcfee7fce3cce39bcb9ff2092208492e7fce7fce7fbfb9ff29fe29fcfee3f0e7fc67ebf38fc29fe09f8fc
  | 3, 5 => 0x48a02490b4a3f10281b241b28fc4884e880fca3992949292bf282448004800fca09120000002d2824480000009000000001200120000
  | 3, 6 => 0x40a0fc906ca3f10282d240928fc0084fc90e883a89423f241284480000fc904801200002d24000048000090000000012281b243f28fc
  | 3, 7 => 0x48a5f490f4a3fd2296d242d28ff48a5b490b4a3fd2297c203c20f348a5d800d8024d229644964539348a5900090024d2003f243f286c
  | 3, 8 => 0x48a5fc95fcaffd2297f243f28ff48a5fc90fca3fd2297f243f28ff48a5fc90d8036d2297f243f28ff48a5fc90fca3fd22976003f28b7
  | 3, 9 => 0x5c1fd80ffcbc9d2bdffb6bf28ff4af7b6da90036db6b7f243facff6dad9000b6b2ddb6b7f243facff48a5fc90fca3fd2297f6d7f7bff
  | 3, 10 => 0xd8e7904290024f618ff3cd7195dd8a5fcb1fce7ff618d71cff393dd8004821fce49172fff27ff2fff5cbfd80fd81e4d62dff27ff2bff
  | 3, 11 => 0x6ba5ff90ffa3ff6bdffbeff39ffd8e7fdf7fdefff639ff3cff39ffd8e7fcd2fca3ff639ef3cef39ffd8e7b4f2b4e3ff639e71ce7199f
  | 3, 12 => 0x279ceb8ceb9b89b4212497fff246d084904ffb891b4212003fac246d084104f7b891b4210413ce6206d08000092100094212413ae620
  | 3, 13 => 0x6fbcef9cffbbf9bea1be53feefc6fa82790b7b3f1be73ae33feee66f9cca08feb299be738e33deee66f9ce38cf39b89be72082248482
  | 3, 14 => 0x6dadfc90feb3fdb6b7d653deeff6dadb590b7b3fdb6b6d242dacff6dadd104f39acdb6b640024849348a5fd94fdabfc9423f653ae668
  | 3, 15 => 0x279cf79ce39ba89e73ce338e6e2279c92088212080843fe71242486fadff94ffbbfdb6b7f653feeff6dadfd94ffbbfdb6b76413feeb7
  | 4, 0 => 0x6fbdfe98feb3fdbe73fe73feeee6f18ff9cffb9b12ad7fe73f6aff4ab5fe98fca3fd9ef3fe73beefe279cff9ceb9ba89e73fa63284ca
  | 4, 1 => 0x6fbdf79cf7bbfdbef6de62decff6fbdb698b6b3fdbef7ce33ce6f36fbd9e189e327dbef76833686936fbd920892124dbef7fe73feeff
  | 4, 2 => 0x6fbdff9cffbbfdbef7fe73ee6fb6fbdff9cdb1b6dbef7fe73feeff6fbdfb8cffbbddbef76c33feeb76fbdff98ffb3fdbef7fa63facff
  | 4, 3 => 0xebe06ff0ffe3f3af809fc2df8fce3e06ff06fe3f3a4012483ff8246fffffdeffbbfdbffe492a484936fbdffbdfffffdbef7fe73feeff
  | 4, 4 => 0xebe5924092024f2b97ffc3f78ffcae5fed0fca3ff8f83ffc1bf8fce3e0b7f027e3f20903ffc125048e9a5fdb0ffe3ff2297f6c3f78ff
  | 4, 5 => 0x90000000000003bff7fff3ffeffeffdb7f8b7f3ffbff7fff3ffeffa7dcfffcebdbabaf97ffc3ff8ffebe5fed0fea3ffaf96dfc2df8ff
  | 4, 6 => 0xb5084925ebdc82d42124972d700b5084104e39882d420000208400d80049255d6c12429524952539390006db56dedb24001249525300
  | 4, 7 => 0xfd084925fffc9360012497f7b24f5084925effc93d4212497bff24f5084925effc93c4012495bfb24d00049256dec92d4212497bff24
  | 4, 8 => 0xfd084800feb093f4200482dfc24fd080000b6b093f4210413ce620fd082490921123f420000248400fd084925fffc93f4212497fff24
  | 4, 9 => 0xff5a4b6ffffc92dd692dbd2d700fdad4925fffedff421b6d7fff6cfd084925fffc93f4212497fff24fd084925fffc93f42124976d700
  | 4, 10 => 0xff886ba5ffff93f5ad75dffff3dfd6b5967fffcd7f5ac71ce79d1dd8635d775d6c77f47f64bffff27fd1fd80fda1c0e707f64bf65703
  | 4, 11 => 0xff9cebadffff9ade73aeb7af7e2b79ccb2dcb5e0ade738e338e6e2b79c820882120a4843aeb525340fd8ce9a5ffff9bf6332497fffa6
  | 4, 12 => 0xf5a86db5effff34281b6d5b7bfcff9cebadffff9bfe732cb7fffa6ff9ce38cf39b8bfe72082248482ff18ebadfffd93fc632cb7fff24
  | 4, 13 => 0xf3e027f027e3f2df21bfd7af7e892406ff5494d23f6a1b6d7ffffcfda86db5fffff3f6a12497fffb4fda82490b6b3f3f421b6d7fff6c
  | 4, 14 => 0xffe86ff5fffff3ffa1bfd7ffffcffe84b65fffed3ffa09fc2dfcfcffe80240921243fd21bfd7fff6cff484b65fffc93cf81bfd5bfbfc
  | 4, 15 => 0xb58cfdb5ebdfaa4003f6d525348fffceffdfffffbfff29fe2dfcfeb7dceffdebdfabfef3bef7ffffeff18efbdfffdb3def3bef7bfffe
  | 5, 0 => 0xfd08d925fffc93f6b7f6d7ffffffdadfdb5fffffff6b7f243facffd8a5fdb5fdefff6297f6d7f7bffd8a5fc90fca3ff6296d6c2d78ff
  | 5, 1 => 0xfdadfdb5fffffff6b7f6d7ffffffdadd925fffedff6b7f243facfffdadb5b0b7f3fff6b6400248493fd08fdb5fffdb3f423f6d7fff6c
  | 5, 2 => 0x9252f3ce410902494a4928928249252924a000003ffb7ffd7fffffffedb7f0b7f3fffef7fef7fffffffbdffbdfffffede73fef7af7ea
  | 5, 3 => 0x92f7b6da00036e494bfffdb7b6c9252ffff494d22494bfffd253489252ffff494d22494b6dbd253009252feda480122494adfe805048
  | 5, 4 => 0xda52ffff5d6d32797fffff6574b9e5fda4fd81c0edd6bfffd2d748b75a936f035c02dd6bfffd2d7489252ffff494d224bdffffd253db
  | 5, 5 => 0x92d6ffffc94f2acf4bfffdaf3e8daf7ffff5d6f7f69cffffdf7b7dda73ffff5d6d7769cffffd65359da739e7b1c647769ce492840011
  | 5, 6 => 0xb7deffffebdfaadf7bffff2d7cab7daffffebdfa2dd6bffffaf768b75affffcb5d22dd6b4d3b8e620b75a924a8210024b5bffffa73ea
  | 5, 7 => 0xb7defbefebdf8adf7b6dbfaf7a2b7deffdeeb9baadf7bfb6baa4eab7def7fee3dbaadf7adfea8f4eab7def3cee39b8adf7a492a08482
  | 5, 8 => 0xd252ffff6dedb2dfffffffaf7fbb7deffffefffbadf7bffffaf7eab7deffffebdfaadf7bffffaf7eab7deffffebdfaadf7bffff2d7ca
  | 5, 9 => 0xf3f2ffff4b4f63cfcbfffdbfbfcf3f2b7fa27e3f3cfca492808090f352ffff6fedb34bcbfffdb7bfcd2f2ffff494f634bcadb68928fc
  | 5, 10 => 0xf7feffffeffffbdffadfea9fcfef7feffffeffffbdffbffffbfffef7feb6daa6b3fbdd6bffffbff6cf75affffeffdb3cfcbfffdbfbfc
  | 5, 11 => 0xdaf7db6ffdeedf6bdffb6bf28ffdaf7b7fab5e3ff6bdedb6ad28ffdaf7924a90024f694bfffff7b6cda52fffffdedb3694bffff65348
  | 5, 12 => 0xffdeffffffffbbfd6bfffffff6cff5affffdb5d236bdffffff7bffdaf7fffffdefff6bdffffff7bffdaf7ffffd94f6f6bdffffff7bff
  | 5, 13 => 0xffffb7fab7f3fffffedb6adacfffffff3cef39bcffffe492a48493ffffffffffffffffffffff6d7dbfffffedafeb3fffffe492a48493
  | 5, 14 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffef7fbffffffffdb5f6fffff6dbffffb7ffffffdeffbbfffffffb6bfacff
  | 5, 15 => 0xff5affffdb5d23fd6b6dbffff24ff5ab7fab7f1b3fd6adb6adac6cff5a924a921003fffedfeadfcfffbf7ffffffefffefdedfeadf8ff
  | 6, 0 => 0xffffffffffffffffff6dbffffb7ffff924a92124fffebffffffffcfffab7fab7f3f3ff7bfffffffeeffdedb6ffffe9bfd6bfffffff6c
  | 6, 1 => 0xffffda4fda1e4fffff692b68493ffff936f935e4ffffedb6a484dbffff924ab6b2dffffe492a58c97ffff924a92124fffff6dbffffb7
  | 6, 2 => 0xffffd34ef39acfffff4d3b4c693fffff2caf293cffffecf2ace4f3ffff9e7b9e767ffffe796a78c9fffff967a96727fffff6dbf6d793
  | 6, 3 => 0xffff936a93524ffffedf6adecffffffb6dab6b3fffffedb6adacffffffb6da92136ffffe492adacb7fffff3cef39bcfffffcf3b4c6d3
  | 6, 4 => 0xffffb7fab7f3fffffedfeadfcffffffb7fab7f3fffffedfeadfcffffffb7fa93536ffffedfeadfcffffffb7fab7f3fffffe4daadfcb7
  | 6, 5 => 0xffffffdeffbbffffff6d3bfeeb7fffffedafeb3fffffffb6b684dbffffda4afeb2dfffff692b68493fffff7fef7fbfffffedffedffff
  | 6, 6 => 0xfffffffffffffffffffffffffffffffffffffffffffffefbfffff7ffffdb6ffffedfffff6dbffffb7ffffdb6fdb5e4fffffffebffcff
  | 6, 7 => 0x3fffffffffffffffffffffffffffffffffffffffffffffffffbdfefffffffff6d7db
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 829 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_816 : ∀ i, 816 ≤ i → i < 829 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 13 816 = true)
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
private theorem wjoin_0_96 : ∀ i, 0 ≤ i → i < 96 → wireDOK i = true := range_split wjoin_0_48 wjoin_48_96
private theorem wjoin_96_192 : ∀ i, 96 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_96_144 wjoin_144_192
private theorem wjoin_192_288 : ∀ i, 192 ≤ i → i < 288 → wireDOK i = true := range_split wjoin_192_240 wjoin_240_288
private theorem wjoin_288_384 : ∀ i, 288 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_288_336 wjoin_336_384
private theorem wjoin_384_480 : ∀ i, 384 ≤ i → i < 480 → wireDOK i = true := range_split wjoin_384_432 wjoin_432_480
private theorem wjoin_480_576 : ∀ i, 480 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_480_528 wjoin_528_576
private theorem wjoin_576_672 : ∀ i, 576 ≤ i → i < 672 → wireDOK i = true := range_split wjoin_576_624 wjoin_624_672
private theorem wjoin_672_768 : ∀ i, 672 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_672_720 wjoin_720_768
private theorem wjoin_768_829 : ∀ i, 768 ≤ i → i < 829 → wireDOK i = true := range_split wjoin_768_816 wcheck_816
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_576 : ∀ i, 384 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_576
private theorem wjoin_576_768 : ∀ i, 576 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_576_672 wjoin_672_768
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_384_768 : ∀ i, 384 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_768
private theorem wjoin_0_768 : ∀ i, 0 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_768
private theorem wjoin_0_829 : ∀ i, 0 ≤ i → i < 829 → wireDOK i = true := range_split wjoin_0_768 wjoin_768_829
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 829 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_829 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 829 then wireAt i else 0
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_c0 : span (Z 3) 6 0 = true := by decide +kernel
private theorem z3_b0 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok z3_c0
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := z3_b0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c0 : span (Z 4) 32 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 32 → Z 4 i = true := span_ok z4_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c1 : span (Z 4) 32 32 = true := by decide +kernel
private theorem z4_b1 : ∀ i, 32 ≤ i → i < 64 → Z 4 i = true := span_ok z4_c1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c2 : span (Z 4) 7 64 = true := by decide +kernel
private theorem z4_b2 : ∀ i, 64 ≤ i → i < 71 → Z 4 i = true := span_ok z4_c2
private theorem z4_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 4 i = true := range_split z4_b0 z4_b1
private theorem z4_m1_0 : ∀ i, 0 ≤ i → i < 71 → Z 4 i = true := range_split z4_m0_0 z4_b2
private theorem z4 : ∀ i, 0 ≤ i → i < 71 → Z 4 i = true := z4_m1_0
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
private theorem z5_c17 : span (Z 5) 25 544 = true := by decide +kernel
private theorem z5_b17 : ∀ i, 544 ≤ i → i < 569 → Z 5 i = true := span_ok z5_c17
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 5 i = true := range_split z5_b4 z5_b5
private theorem z5_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 5 i = true := range_split z5_b6 z5_b7
private theorem z5_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 5 i = true := range_split z5_b8 z5_b9
private theorem z5_m0_5 : ∀ i, 320 ≤ i → i < 384 → Z 5 i = true := range_split z5_b10 z5_b11
private theorem z5_m0_6 : ∀ i, 384 ≤ i → i < 448 → Z 5 i = true := range_split z5_b12 z5_b13
private theorem z5_m0_7 : ∀ i, 448 ≤ i → i < 512 → Z 5 i = true := range_split z5_b14 z5_b15
private theorem z5_m0_8 : ∀ i, 512 ≤ i → i < 569 → Z 5 i = true := range_split z5_b16 z5_b17
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 5 i = true := range_split z5_m0_2 z5_m0_3
private theorem z5_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 5 i = true := range_split z5_m0_4 z5_m0_5
private theorem z5_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 5 i = true := range_split z5_m0_6 z5_m0_7
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 5 i = true := range_split z5_m1_2 z5_m1_3
private theorem z5_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 5 i = true := range_split z5_m2_0 z5_m2_1
private theorem z5_m4_0 : ∀ i, 0 ≤ i → i < 569 → Z 5 i = true := range_split z5_m3_0 z5_m0_8
private theorem z5 : ∀ i, 0 ≤ i → i < 569 → Z 5 i = true := z5_m4_0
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
private theorem z6_c70 : span (Z 6) 12 2240 = true := by decide +kernel
private theorem z6_b70 : ∀ i, 2240 ≤ i → i < 2252 → Z 6 i = true := span_ok z6_c70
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
private theorem z6_m1_17 : ∀ i, 2176 ≤ i → i < 2252 → Z 6 i = true := range_split z6_m0_34 z6_b70
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 6 i = true := range_split z6_m1_8 z6_m1_9
private theorem z6_m2_5 : ∀ i, 1280 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m1_10 z6_m1_11
private theorem z6_m2_6 : ∀ i, 1536 ≤ i → i < 1792 → Z 6 i = true := range_split z6_m1_12 z6_m1_13
private theorem z6_m2_7 : ∀ i, 1792 ≤ i → i < 2048 → Z 6 i = true := range_split z6_m1_14 z6_m1_15
private theorem z6_m2_8 : ∀ i, 2048 ≤ i → i < 2252 → Z 6 i = true := range_split z6_m1_16 z6_m1_17
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m3_2 : ∀ i, 1024 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m2_4 z6_m2_5
private theorem z6_m3_3 : ∀ i, 1536 ≤ i → i < 2048 → Z 6 i = true := range_split z6_m2_6 z6_m2_7
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m4_1 : ∀ i, 1024 ≤ i → i < 2048 → Z 6 i = true := range_split z6_m3_2 z6_m3_3
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 2048 → Z 6 i = true := range_split z6_m4_0 z6_m4_1
private theorem z6_m6_0 : ∀ i, 0 ≤ i → i < 2252 → Z 6 i = true := range_split z6_m5_0 z6_m2_8
private theorem z6 : ∀ i, 0 ≤ i → i < 2252 → Z 6 i = true := z6_m6_0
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
private theorem z7_c34 : span (Z 7) 27 1088 = true := by decide +kernel
private theorem z7_b34 : ∀ i, 1088 ≤ i → i < 1115 → Z 7 i = true := span_ok z7_c34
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
private theorem z7_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 7 i = true := range_split z7_m0_0 z7_m0_1
private theorem z7_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 7 i = true := range_split z7_m0_2 z7_m0_3
private theorem z7_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 7 i = true := range_split z7_m0_4 z7_m0_5
private theorem z7_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 7 i = true := range_split z7_m0_6 z7_m0_7
private theorem z7_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 7 i = true := range_split z7_m0_8 z7_m0_9
private theorem z7_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 7 i = true := range_split z7_m0_10 z7_m0_11
private theorem z7_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 7 i = true := range_split z7_m0_12 z7_m0_13
private theorem z7_m1_7 : ∀ i, 896 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m0_14 z7_m0_15
private theorem z7_m1_8 : ∀ i, 1024 ≤ i → i < 1115 → Z 7 i = true := range_split z7_m0_16 z7_b34
private theorem z7_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 7 i = true := range_split z7_m1_0 z7_m1_1
private theorem z7_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 7 i = true := range_split z7_m1_2 z7_m1_3
private theorem z7_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 7 i = true := range_split z7_m1_4 z7_m1_5
private theorem z7_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m1_6 z7_m1_7
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m2_2 z7_m2_3
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7_m5_0 : ∀ i, 0 ≤ i → i < 1115 → Z 7 i = true := range_split z7_m4_0 z7_m1_8
private theorem z7 : ∀ i, 0 ≤ i → i < 1115 → Z 7 i = true := z7_m5_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446738511722758144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446738511722758144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446738511722758144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [7, 11]⟩, ⟨.and, [9, 12]⟩, ⟨.or, [4, 13]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [6, 15]⟩, ⟨.and, [14, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282264320391542932966798497052360704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340282264320391542932966798497052360704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282264320391542932966798497052360704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282264320391542932966798497052360704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_109578__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340282264320391542932966798497052360704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (14 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y true) ≠ renamed (Fin.snoc y' true) :=
    ⟨fun i => (14 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_109578__k11.GateElim.gate_elim 6 renamed true u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18446738511722758144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18446738511722758144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_109578__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_109578__k11

theorem PEqualNP.Outside.V_meta_109578__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282264320391542932966798497052360704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282264320391542932966798497052360704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_109578__k11.Seven.upper, PEqualNP.Outside.V_meta_109578__k11.Seven.lower⟩
