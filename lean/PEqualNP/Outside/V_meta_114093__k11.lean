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

namespace PEqualNP.Outside.V_meta_114093__k11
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
def goal_63 : Nat := 0xfffffff8ffc0c000fffffff8ffc0c000fffffff8ffc0c000fffffff8ffc0c000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(3, 35), (4, 36), (5, 37), (6, 14), (6, 22), (6, 38), (7, 15), (7, 23), (7, 39), (8, 24), (8, 40), (9, 25), (9, 41), (10, 14), (10, 26), (10, 42), (11, 15), (11, 27), (11, 43), (12, 14), (12, 28), (12, 44), (13, 15), (13, 29), (13, 45), (16, 24), (16, 48), (17, 25), (17, 49), (18, 22), (18, 26), (18, 50), (19, 23), (19, 27), (19, 51), (20, 22), (20, 28), (20, 52), (21, 23), (21, 29), (21, 53), (32, 36), (32, 40), (32, 48), (33, 35), (33, 37), (33, 41), (33, 49), (34, 35), (34, 38), (34, 42), (34, 50)]
def r1sG : List Nat := [3, 4, 5, 6, 6, 6, 7, 7, 7, 8, 8, 9, 9, 10, 10, 10, 11, 11, 11, 12, 12, 12, 13, 13, 13, 16, 16, 17, 17, 18, 18, 18, 19, 19, 19, 20, 20, 20, 21, 21, 21, 32, 32, 32, 33, 33, 33, 33, 34, 34, 34, 34]
def r2sG : List Nat := [35, 36, 37, 14, 22, 38, 15, 23, 39, 24, 40, 25, 41, 14, 26, 42, 15, 27, 43, 14, 28, 44, 15, 29, 45, 24, 48, 25, 49, 22, 26, 50, 23, 27, 51, 22, 28, 52, 23, 29, 53, 36, 40, 48, 35, 37, 41, 49, 35, 38, 42, 50]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [36340073764904, 23231798325284, 12125265471502, 12236582555171, 37465186572336, 36314302263331, 14435570557732, 23146152339480, 12236480193320, 14324271880206, 37465219408944, 14439865526308, 14439799852584, 37465118608920, 7786995390488, 7842932200996, 21032810321443, 23235992758320, 37439785870350, 14324069835790, 7843183076131, 23120029423638, 36365675272240, 14341451752470, 37413645592598, 36374398247716, 20972898363416, 14375474564622, 36425804489507, 7786961833494, 21037321823011, 37430993891368, 7838536044067, 37465555674134, 12184942024216]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 2
  | 4 => 22
  | 5 => 418
  | 6 => 1927
  | 7 => 1044
  | 8 => 48
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf4f1d91e058114cc
  | 4, 0 => 0xfce33ecbf7b7a7ddf789ec9af63dbee9f17f5799e899ad1de37e6067d4aefccabfa89efabb805778ba67b81eaf0df1889e7eb5da77b032bd76b1ea7d7622ea9a4cde0f944c1d77484a162fb442ff71412a2b16a01648efa5
  | 5, 0 => 0x210111c1201d88dd1fcacef91fc31d6c1fbae74f1f9a34311f44884e1f139f521f0469a91cfb5dff1c015a301bba37bb1b6edf471afc54701a860731173c77e51694497c15eadde715e68d4715cdfbb91486bb81144518e31398d523137abb8d130a065b12c2deda12b6d5f212a296b912700d301265f9e311efb7c8116eae4f1100deb610906915101791a0100048160fdbf8460fa1cb8e0f5750d40ea774440e45ba490e132b330bff98820bb96cbc0a2ec8fd09f0259d07f69bbd0731585e067b6c160524cb04051c7e7004d9c9fc04d69da904682a5e045a49ac040873c5039544100300865902d6f5a702532a7e0224abf70208b0e300da57b7008f6a2d
  | 5, 1 => 0x4a879aa748ea7d8247dc1fad47d7fd4347a8089047a5b3c6478f9a8e4782381a4770f2ed472f4402472081d746c025d1463af03f430e43e6422ca1dc41d6e34e4126b4f2405aa1b33f0a66273ef548d63ed5d0fa3e6dd8973e400e993e3ad75b3dc6784d3cae9b063c5cbf843c51c1f93c432c1c3c3c27ee3b8cae763b71d5ea3b0adc883966f4e83924f59f39217f6b3910dde0388d69cc38427c8837d379f636522a833552931e3353a4ad332d2e7131d6caa53117db252ebf08e22e34c3e22c888ce32c818f872c6ed9cd2c6bad7a2c35d5092b0719cb2aad74c628c4dc2b2893da952890ae4227d7402126a1ee7d2685ead3252b5b3324d21d4c215c1829
  | 5, 2 => 0x74451508732794d472ef28e570fcf023700d18096f24aa5f6f244f266ee3c8ae6e6899e56e19c7546db550806d4cf3226d2dc7ef6cf4b8c36c3452aa6b56f85e6b49ab276b44e11469991599697fa73d677d170465cb3875654c635d650e79d26470713b62ca46d862531cc8621b2051608dd4985ff4b2545fd9e9c25f37aae65e56b7345d6706d45ce551e85c840ffe5c7e9d965bc96f4e5a6a6e375927943b5905af27581e88ec57bccbeb56dabce755aa3b415526ebc85510068b53753b2c528151c75217a5bb5213f3eb51e7411551918287515079bc50c16c734ffa2bf54f4248964f29cdb14db29d914c7736f94c21a3244b474daf4abd08af4ab73cbe
  | 5, 3 => 0x9b2f90409a7dcb629a0791c89995394698e562ff98bfb2a3987eaefd982ee5599802ca1896774fde958e9f3d94e4b36b94558b0894355970932efc8791867d8c90429321903116d28de3a0ef8d05c2fe8c393b088c2860108bcc6c4d8b96e5d58a149f268a13cbb6892ac3c687fc2b3587df3d2b87d90bee87d89f7886fcfbea86bcb0a5869a8cae863276ba85e59b8d84fc16a5842f73f983a52ef98380e6fe82565e6881d4a82a81341d118121176d809abef87f5226277eefea177e0612dc7cd768cc7cbfbfc079a37874796bce8278cc322377f9fc1377abfcaf76a7a6de768730e176798e257659f05b7598177e7581a301752b526674a4e1b7745090b9
  | 5, 4 => 0xbc4f8156bc38bf96bb8392bdba9a21e0ba8f9916ba6f29e1b99814c9b98afda2b948a704b800434bb7d063b9b78fdd08b65e4db5b5c6ceb6b56da7ccb5083d58b38aea52b34fd4f2b31d5154b2ff94abb257cc1ab0e76160b0b68054b05e1780af695ee5af663292af500badaf47845facf121c9ac1a0a43abcce891abc483caab732be0ab3f1031aa87f783aa2c0761a914f2cea905a175a86dd56ea84ab352a7e98492a701ed9ea6c0aaada59a9b9ca5493e76a4c91aeaa43d8e85a38cbafea0a8fd91a0a37847a01e5fe09faebfac9fab93599f66ff469f1946309dc1a2c99dae2f3b9d8ae1fe9d22b6939cc062379c2fcf219c09e4919ba3886f9b3b426b
  | 5, 5 => 0xe6a134dde46f5cc4e416d9b4e3ab8dcee264903ee228194be200e2a2e1528627e032918cdfaa12bddf303d6ade4aabd2de14de5cddfb9bfedd12319edc2ca006daad167ad9ae409bd91f1a67d8fc62e3d8c458cbd80b27c4d769ce4bd74ef84bd6b13c92d69fb622d5ae661fd4a28179d43c46c4d2bad0b0d170deeace96fd6fcdfde975cdc529bdcbf1a3b2cabbfe37ca6a350dca53a30dca3d1a8bca29c91ac9cb2d52c7ce1594c6f91501c6a01f0dc61ce3cfc513c9c3c50eb80fc36f7279c3158424c2ef079dc2b4ead5c1e7b20ac1c6d95ec1b63fb1c0e147c6c013becebff37411bfd5cc61bfc252c4bf02c991bec597c7be72e73fbcc6d318bc630316
  | 5, 6 => 0xff72302aff3a8b08fe936eb4fd2ee658fcbe428afc94e0f7fa9aef6df99f8d4ff948915bf914554ff8681d40f83bfc84f764e76cf66aec50f5aa5404f3daa4d7f35df354f31c566ef3012397f2f2f485f2f2dc26f220aa00f21f2f77ed80ebc4ec558534ebe7baf5eabf2669ea80d5c6e97947f2e9424f6ae7f8da04e740917be727e803e6b20de7
  | 6, 0 => 0x87600ac084de90c07f69bbd07e8fdfb073d06f2072c6d1f070a282406fc084b06b8d5dc06aa428206a973f706a6587206a0f18c0683a34e05cfeca305a0c981058487900572e7a9055db73c052083e704d91b3504c24e3a04acf974045c690e045a31c50431f85c0425e619041fddb2040f9ee504031eb703f7a40b03cc4e7a0395441003521989033d4fa7032c26c102de112f028e06ff0282d72b0268e32c02620266025e5084025da04a0254242a021bc7850207778201f4ed6b01d7fe9c01d1a7a201cfc98501cb6eda01bb348101b052b501abc213015e878b0110f0d100d2cec200cd251700bc979400847360008169d600454ffe0044de7a00094a57
  | 6, 1 => 0xfa4b9670f78671a0f7157fb0f4cb4460f3e842d0f1d4f220ed4a1ab0ecdba470ec96f1a0eabf4f00e7a64700e7799c10e715a300e62efad0e38b01a0e35ce700dff27980dfd394e0de3c6b80dd920b80dd09ea60d8c2bd40d8980780d63db320d5989820d2695480ce0e7820cd73c8e0cd3b9220cb26ec30c8aade10c8129690c2ff2a20bed97cd0be3ffc30bc915af0bbfb28e0b9658c30b8506bb0b3716a10b1d022d0aaa7d3a0aa967960a9ed4870a642bcd0a52c0180a501be10a2480380a0feb1309df4d9a09db0e5609643866095cae8a094735c209463a1209447f5109308a8509253ed809229f6d090e501408df58de08d010fd088fc13e0885999c
  | 6, 2 => 0x178dd166177c8440177036be1768039c1766b2a617616bc01759970b17442904172c9edc1727de7d16c82cb9169a44a51682720416764e001642b0ca163e42871631d0491602441e15c7d8c51584d33a156585c315499e6c153f610f1501900414d9ca7014d739c214b67c2e1492531c147ca2171478c2a514249d7113f3a23013ef796e133c75d6133622cf1318cc4c12f1aae212e4520812a296b9128f11a5128d22c3125b452f12529928123d7664123aa32011e323be11d6648711bb5fe511912a05118661c711647fb010db8f9d10ca00bc10c2d2d710b44504108d6dfb107ccc2b105df8b210583fa81045747f100048160fd3a0d30fabb6c30fa7e5ba
  | 6, 3 => 0x1fddb2491fc37ff61fc1d7dc1fbae74f1fa9db7a1f84781b1f7949a41f6655fc1f5043851f1208151f0469a91f01a0ae1ef4fbe41eef67921eac8e6b1ea40c521e61c7a21e19118e1de9dcf51dc13c901d91fb121d6f3fd21d5b138f1d5569e41d5416331d53c7651d2a2b4e1cc7c1721cc442fa1cabdc391c7200081c37c9811c1b380d1c1389a81bd772991bc500281bc2692f1bba37bb1b4b35f61b3496431b2ebe321af6a3d61ae32a391ade1e521ac90d1a1ab036231a7543dd1a6b01df19e5543e19dd435619801457197916fb195d11de195ba19d1939724f1903006a18f7901a18b965df18a57000189626ae184038d517b577ad17a4fc3a1791da42
  | 6, 4 => 0x293ab39028fcdfcd28d0247728a600a228752437286fd64527df745227b20afd2748a479271c0af9270041c426b7adad269c4776266c06c0264d853d262c23dc262c001025bfb28025be15cd25826ef3254a09ad250324b124ac9576247d35e92449ded224441c45243361de2418bf8f23c3623923b8b18123b3cb3f239759de2391042423844d182375690e23657fba235f775322ff1e5d22ed074d227d76022251ff68222d90072219ec7622094a8b220256a921f09a2a21971085217c9061215bed4a2117784220fcad2520f75b5a20ee334f209e212c2092e604208757682080b2b82038b582202873352012dee1200c28942001fb171ffca32d1ff5872e
  | 6, 5 => 0x30fbee6230cf848730cbe07c30a56afb309c702a308dc9bb308c36d730843acc3058c0652fc59a5b2f7c77152f5a073d2f53ef9a2f3f17542f3723002f2376372f08af502f085c782ed712c62ec5bb312ebf08e22e85e4ec2e672da42e61a2d32e5ce8c32e4a73772e34c3e22e1e3c662e19b17d2df5eb342ddf11992dd3b0c72d7c113b2d15b2c82d12e1f82cd656902ca157c72c8e72332c6fcbe02c4ad57d2bce28e12bc607db2ba593ef2b7aafee2b2d316e2b0586a02affde8e2afed15f2ae09e972add4adb2a5e4fbe2a5da1ce2a43abb72a25a1182a12a1d92a10d2a929faa0ef29e98c4a29d6dfe129cdb0bc29c690752988b0dc295e1a1f2944d2ec
  | 6, 6 => 0x387ed2f33878d7be3850ba8d381b167138167ae6380a29743804c23c37f3088337e0ef8137a610c03787ac1e37866f113768b0a437334e0e372ec033372947ae370d76eb36f346ac36eb192b36dce18836ba137536b918a336a75b373626a5f935bdf35535bd60913575707e3571c985356c8890355c5a49355a3f8f353ea5f8353d475934c87da23468c8f33460a2d1344a042034477e94344749bd343038db33bb8756339ae0f8338db16c336a64763334e2be333277b333292e0733201ef3331d4d4f331a168c32c6875432b211fe326fcfc032631be5325dd8cc321213ce31fe0d0531f93b9e31f109a731edca9031d21407319c0e4f3146f457312796e4
  | 6, 7 => 0x41c98fc7419aab8e417e354b4163ba0f415e26f64158260c414f5b9b411f39114114b4ca40e4399240bc2a0240bba6ab4039bc5b3fb312a03fa6ae2d3f9183323f8917d63f6dc2573f4d2ac13f349da03ecc65433eb96c723e92487b3e6a56283e3740d13e3495853e2197f13e1787fc3d0964093ce31c9c3cdc011d3cd194b33c9b23ae3c998df33c7eef603c4bc4c33c432c1c3c35f8723c144d0b3c075b133bfa7f9b3bc31e663b819cd73b1828e53b0d862d3ae911df3ae7d0a73ad0183e3aa243643a9a58ff3a7849183a3ec4f93a1d5ef33a0d2d5f39f1db9939efcfc439d94ba639d5c64839b2701b397c2e2339506fb63918a00e38ca7f2e3882791f
  | 6, 8 => 0x4c8c33ec4c5b9c684c41a5474bd88e9d4bc75c214bc1fa4c4bb48a4d4b31b3d74b2aa5824b1234654affe19c4aef72714ae52d904ae1a1674ade30344adb10304aba525d4a7193ec4a5bf5944a079a6349aa6efd49a8fe61499de2bf4979c319497971f7490a157348ee625548dc2ce3488f05694866a60f48052aaa47faf9c947dc1fad47bcc7f547a13865479bd6974768e364476781d14759807a475281cd4737352d472d29ea4712f20746e95f6c46c276fb46ade5e5469df156469a77254684233f4661748a4572d42b455891e0455665ca4549215744f15a01447fdc73446326df43e6e4b443c6392d43bb798643a44fc6436c826a430e43e641f6af72
  | 6, 9 => 0x5415a57f53d9e845539b2a7153639fec53624b2552e5fe1d52d83cd952c2bfe952aeeac6529fba645295d8ff52916cdf5285bee1525db64c5205b3f851fdb54b51d9883e51c8501851918287518c9852518bc3c5515e6cf951554ac7511e182b51042cd050ff354a50f3d63550ef708950e9533d50cf540350cb2b7950c3a06450a658f45076c93b502fe9645018aa804fe716894fd014534fa863c04fa25b594f6cd6a04f5a5bb44f577c8a4f4d4ca74f4337e44f3fb9f84f2ad7144f11bffa4e9551954e93893b4e2f67324e21fb0c4e11a42f4def34be4da10eec4d9404604d793c804d54c2514d5425494d4ed8184d4d36414d0e54054ce105324cdf7b40
  | 6, 10 => 0x5d0ada5e5d06d9565c6c3a955c52ff2c5c22b63d5c0acb265b6021595b43d9fb5b2f8bbf5b0f21b05abdb0d15a9fccc95a82c9205a73293c5a4a35135a4708c059d783b559d038e15979cd845951222e5948ee2a5948d5da592e0344592bda1e5918e547591381dd5890fe33587984ba585cb54c584e7c4657d2d9175799dad3578abe42577015745766447b5756148756c745bf569dbf215694a49256934c7f567eff6f5672e7af56547068563d902e56301aa3561c13c355fa001055f030a755d8b48355d024dc55b48776557ba261555a0b965545d1d3550abdec54dbb4e454d6aa0e54d31b0054b5fefb549e8582549a0f155485cacc546fa0ed5448f617
  | 6, 11 => 0x6632b3ca662d86e86628f90d65ce415265a6801c6581a161657d22846564cbee6550e789654c635d6518378f64e4416864dfbe9564cf1649649790ec648dba396486675a64678459645746f164498495643bdc2a6403955063d3cae563a95cdc639c07b163767e4c6371a4396361f676635c27d36354f8426343286f62fb132762d7517862d0424562c1930362972e0a6269df1161878c31615ffae861313ef8610b916260e511ce60dfba3a60d32b0060c3e9626082eddc606e855d604e749d6023d3335ffbac6b5ff654bb5ff46bb55fe5ca5e5fce5da45fc9a70c5fb4ab965f83559f5f5c3e965f5887305efa38285e4e28745df0df425dc0b3195d453830
  | 6, 12 => 0x6dee67e16ddd8f946dc4ff846db550806db1567c6d34ec576d327b946d07e3fc6cff0e086cb350c06c73f9c46c6352d66c4deda66c138ede6bf6acb06bec80e66be2a0816bdd55766baead9e6b9577d26b8e682c6b76d88e6b618d8e6b56f85e6b50fa1b6b3c3e996b3869156b1badfa6b1391136b00f3086a937e0a6a7784b66a77798b6a5b304c69ed79d169b78ab9696691be695fe4d2692ce4c4691478b9690ea34068f336c768eb8fd168d60ea468d3848068ccb00268aad0e2684a3f19682f7f466814ae6b681424566806c50167bd829367ade17b67ab0e37679aee0e67569af6671e27a76710b3c067052be96704624e66d0fe6c6681e4f8664c1a9c
  | 6, 13 => 0x781e44287810c32377c6b1fc77c33c6177b8fdbf779c4eed775fc3917730f7cf771adf5076ed538b76bfe6e5767f7a397662980b7652266775f1962675e3984675c9bd8f75940a09758349f8756cde63755bad64752df171752b5266750ac3d8750a9f4874bcf4f1749da263747d759a74373a7b73abece1736e90817365bd0173577b2c72ede9d372e4e7ad72b5b26072a45890727e8ec5722597be7206a3bd71f2036e715b5fcd7154627170e8ab1970c6309b7094e4687094df4c703eceeb703d8d157028ecde701b844b6fde726c6f8047b06f6a48126f67b9d36f51d7c66f4b82346f34e2816eee904b6eba0fb56ea7c7856ea524106e75901b6e67fb31
  | 6, 14 => 0x8115ff0681029ce380dfe25880d625bd809fa5f5808bda1d8088678d8082700e80696249804f83a1804c32a8804b21bb802683fb8011cfdf800ed15f7ff96e247fe38c177fb6138e7f960c2f7f5baad87f42f07e7ed7a67c7ec1d68c7ea5e3427e598b9a7e4c1a387e3159a27e2239197de4a6ad7dd29fff7dd0ce477d36d36a7d24f7ed7cef36237cd6dda47ca64ce07c8c76107c696c817c442eb87c2ac5ef7c088cdf7bf8be907bbda2687b77141a7b4643357b2961077ae098ff7ad66d417a33a75f7a3223ef7a2ddffc79fd4a7279f7a0c779cbbf4879baccb27991bc0579715e36791436eb790fd28278eaae9c78c8c11178ba4529788e6d497838bd6a
  | 6, 15 => 0x88a54dd588659a43885aacca8847cad287fd623e87bb583487b7621e87b2772887a215718799548b878245b787613c02875f9e6c875c9fc48756ee26871a62ca86ee53f286d24f4086b25e3c868fea9e864adbad863c4b93861b183485f987dc85e4d3c685db58b285d58be585c92b7c85b2a79685add12885a6dfa285a0a7a985972e5d8587a68e855bc94d854ea94285164c9d84bd147584a4658f849dbfd0847c4d188441b93e8427d92283f54e9183da7b5d83d798bb83cd53da8398f88d83441bde833fd516833ea177831ffd5a830a29c582e5648582d5c4b682b5cbb582b13dda82aa407e81f8d22381f7e2f181e036f781a6c24881831c85812577bc
  | 6, 16 => 0x9211fbaf91e3f23191dcf4d591d02bb9919d30bc916aa19a913376dd90f4a3c290dff35d90bf2ac190a217fc9093fc129075958f90583bbe90571a8c9008da148fd048e28f68be378f5b1dec8f42f14c8f3ff0668f3df72d8efd8fb78ee7445a8ebfe1518eaa0ce78e8b1bd58e74c8688e747c228e2fcaea8e24b6c48e03bf888dfdd90d8dfc2aed8df2e4368db529bc8d9d670a8d7d9de38d50bbf48d1d29358d162bd98cd3e4698cc53a928c6e553a8c66b7398c22ca0a8bf354c18bcca44d8b7d14a98b68fce28b67f2148b4211188b2a03508b0dc3298b0d9f6e8af03ffe8acaaaa68a90f35789e2b31789b7e9ab899b077d8921a23c88d3531a88ca71bb
  | 6, 17 => 0x9c63a1369c4fe18a9c3e1d799be5e6819b3daacc9a91fdfd9a6137be9a11fa2699ee509c999031059970388c9941429c993d5a91992f0a04992b6b7b98e562ff9890d1ac9868164898594b849845e7359845862b9838bfd697eb23e597c74738979dde0e97707cc7976ccea8974f65e9970ee74596f8976096d9c68396bfc6b2969ade58967d50c896774fde9649a746962ced2c961cae0195f5585f95f48cce95f2c4f69569885d956870619545b3bd9533171e952d84f894d22807949861fc945f04c8945ed843944c28d993e3dbb193a3241d93957d8f938889679387f3139343bd6f92f8097f92e3794a92c07c289294944c926bdd13923b4d43921916fa
  | 6, 18 => 0xa552b688a52d92a2a490e4fca46cdf88a42185e1a3df32f3a3a2a797a35f9fd5a3501cc8a34e9104a34ccabba34c049aa32b6c76a2f7c798a2959dd3a2845312a2822732a25f8e54a23f3c8fa1fc9f03a1ec8581a1d6ee0fa1bb5144a19e916aa1550e8fa138dcc6a137312ea1326563a0c89a53a05598a7a04e9b4ba04686a99fb6a0c19f942cad9f90bdbe9f8abb5c9f5d440c9f1ada149f15bd259f1280a39eaceaa39e7a808a9e687bc49e45bb0e9e2f1b5b9de4668c9dc023059dbd4bc09dae2f3b9d704a089d6fc8f59d5ddd8e9d4932ce9d2edf449d0005a59cd7c86e9cc062379cbc28c69ca689659c974a639c97162c9c81b2f19c6bd0e49c64f777
  | 6, 19 => 0xac37cd3bac27b00eaba085baab96558dab6263abab32ee62ab326613ab31f666ab19a095aad9f96aaad92bafaac1c22eaabbbd70aab80fb7aaa89683aa9e0b5faa994619aa90e061aa4d5ccaaa0583ada9f65c2ca9f38682a9d900c1a9c5e82fa93f0c6fa91c932fa90b9588a8e2e7aba8bb79a0a88a08e4a83fa4ada7e9b3b7a7d8973ba7b51e29a7b44508a7a8aed2a791a954a7876473a742aeaba7402b2ea72b1c00a719dc19a6fe2c77a6f23cd6a6f02346a6d91a4fa6cf8c91a6b33699a6a23676a69dbdd1a688a08aa6821a40a66945c9a659fc6ba640d54ca6402e78a60e9a5ba5f45598a5f1f7dda5e78c65a5e73452a5c4e61ca58a7978a5894032
  | 6, 20 => 0xb521d369b5058be7b4f3c0b6b4e96069b46aa33fb4124c57b3acedfab38f5632b37d0259b3629e77b34f48c2b33b6ccfb32c20e1b30c88fab3057632b2e55436b2d771ebb2ac420db280d8f5b24e74b2b23e9c82b1d1ec5ab1d0095cb1acf4cfb197cf92b19242abb18b9d34b184f7d2b16fdd3fb1143695b1072594b0be351ab0ae4428b06b085db05185b0b04949e8b043c4f8b03a8612b02599dbb01037e0b0101bebaff18c23af695ee5af663292af5121a9af455a95aebf4213ae761a3eadd15b64ada9b0a7ada1eb12ad8d5eedad84b975ad5e3b4dacf762b0acf202e9accb79afac9ed1a0ac905595ac7be725ac79d0f8ac4a9aa3ac44923cac3dd80e
  | 6, 21 => 0xbde87088bde7287ebdab24b3bda89a98bda445c1bd836ce7bd50df20bd336f56bd1e8435bcf785dabcdb4307bccebb4cbc811ed7bc4af4cebc2a1707bc155405bc03baedbbf3e96cbbf2500fbbaeac0dbb9e01f2bb9df1ffbb764819bb1e73e5bb1d02e4bb0ab1c1bb03507abaed8d9bbae1668cbae11e44bacdffdbbab76028ba7213bfba6335bcba07fc03b9f80dc2b9e5d7d3b9cd3d68b9cb3344b9740067b96f96bfb8d98466b8c2e8eab8b723fbb8ad7f39b8a0601eb86f268ab8391510b837cc71b7ed4b8fb7d870d8b7bdb280b78887c6b7634e0bb755253db74203acb6ac6849b6915068b6149ba4b6067ccdb6043ba0b5d55331b5ac9716b587f407
  | 6, 22 => 0xc6b4ae5ac6afe9e5c6a3b830c69b0de9c6670782c65fd4c7c606effbc5b6af9cc59c8622c5938cacc5769d1cc56ca22bc54edd83c52444d2c4f8b4ddc4ec75fcc4d91c6cc4c7e97ac4bce472c4914adcc4573584c444b9b7c4300942c429391cc3eeda54c3d57869c386462ec34afc7cc33b7b66c2eedc89c2e24138c2db43dcc2d4eaadc2a6c748c26fd132c25d03a1c1d53774c183ea12c16c5fb5c155cd02c14dc08dc10baab8c107291bc0ed9045c0d93b04c0cf7cf1c0ca83e9c094a830c03daae7c013db1cc003e921c002d83fbfd3961bbfcef5f8bfbd9318bf818b26bf8142d2bf2582a5bef7e71bbebda37ebe934fb4be521a44be4b7f02be43ef97
  | 6, 23 => 0xcf468f73cf3c2a5fcefd3637cedb11a2ced4ccbfce7d85b8ce5ac5afce496112ce2d2e4bce0cb97dcdfd96b0cde81a04cdbf8c0bcd9eb74acd7c4423cd573a87cd4d26edcd380d04cd1aeffccd19dcd5ccefe047ccef356cccc8eefccc679555cc5fb16fcc3a7a0ecbd0e412cbcd9f62cbb96a99cb72cf32cb6d6a53cb54035dcb386321cb269dc3caf4afa6cae25581cac03323ca9bbd7dca7fc677ca3d6618ca29c91ac9e53fd7c9dda500c9a144ebc991aed4c9189a62c8ff8727c8f46d55c8e55ee7c8d6c0e0c8c77534c861adecc85313d9c83b68bac828ca87c7f3b449c7f0881dc7b194f6c7af3e81c71c2625c719b06ec709aed7c6e0ea3bc6c5dee2
  | 6, 24 => 0xd60d5102d5c70b38d5bfeeb8d5becfc7d59a6537d581b7a4d569d93bd5620d4dd542e5c5d5218509d4fd6b31d4f76b57d493f687d469742bd459d9bfd41679e9d3eb92d8d3e3d855d3dd6a0ad3ca4879d3c3ff33d3b30d2cd3988779d38df0dcd36b7282d325b03dd3218eabd3011eefd2ed4bbbd2d36c29d2ce9a8ad2ce36d3d2a19f05d29ce071d27b0670d25e0e47d2534c70d234dbe3d1d895e8d1d2ec3dd1926dd6d18fd6add18fb7f8d18e0e53d18dd6c1d17c0583d1678902d15bca1bd1348cf6d123383dd102c2cfd0fec72ed0ef8261d0dd1eb3d0747275d06f74abd069b8bfd04f4769d046bf35d036affcd0280ac1cfd61482cfadc700cf8a0909
  | 6, 25 => 0xdf0a453fde3adcd2de2b48bdde0a3a45ddf8d860ddecb329ddbe194dddb835e9dd7c1569dd7a362cdd2e1100dcc9f9a2dc94a494dc8c2deedc404a56dc331ca6dc078996dc02d297dbe3fdbfdb8b834bdb7409d2db07e93fdabf1459da86b7b4da85435ada7b5f73da5e0d86da45ffc3d9fc28ebd99fdf10d99b76ead9984439d960ce75d92de8d4d8f6c28dd8d3399bd8c36488d8b54c6dd8af0c8ed833f3e3d8323b7ed801cf71d7ecf578d7b0afd5d7a547b1d7a3211ed794942dd7896a74d7884408d7871233d7806947d778a424d7766248d775e161d775d268d75cce08d750a20ed6f7dcf9d6eb7a89d6e942bbd6c33523d68801e5d66fbae1d64774e7
  | 6, 26 => 0xe6742d63e66b4418e5d8ff68e5c42ea4e5c296c6e5b6865ae5a50fd1e59f57d4e598f35be597b23ee572c578e546899ce52e107de50bb6ebe507d126e4f96956e4c5bc9de4aedbe5e471e99fe460bd64e44ecd9ae4162ea8e3a85ddfe3875fe0e3489015e3433d8ae33301d0e32e73f5e3120e08e2ef4c4fe2e04f76e2cd9d63e291bda5e29091b2e235a5a9e22e762ae21c3aa4e1fe0030e1cac5ece1c8b963e1bf96cce1933521e190c29ee16d968be150b729e148ad8ce12b4448e11ef245e1091038e0c609b9e0580566e04e7595e047c9dbe03b2f70e0055f76e0015e6ee0001163dfac60a8df848669df7d60e7df65826edf580298df5374bddf31e557
  | 6, 27 => 0xee174f11ee086729ee00b23fedf3e471edef1a14edb37799ed9a5f50ed7399e7ed6e989ded28660eecf0a546ece3ed54ecd78c36ec2b8227ebedbbdfebe02e10ebdac57bebc54422ebc46f2ceb7d0f68eb735b7feb70c905eb6d7619eb60b92eeb2249b4ea94fe4aea87845bea812dcdea7f032fea18acbfea04092de9ffccc4e9ff0eade9fd8954e9fbbe01e9eff5dce9e5e0c2e9cf6fdfe9bf6018e9b237b0e958e648e957ad7ee945fffbe939e943e908ee1ce8f85e2ae8e2d05ee8d026c5e8784d90e8657f3ae861addde83b3bdfe788c630e75a127de754bd06e7535509e74409ade73ffacae724024ae718e391e6f0e511e6a3e1f4e68f825fe689cb6c
  | 6, 28 => 0xf630161df609a54af60545d0f5e608baf5bf0662f59df86ff582fd0ff55a79e4f5392904f503743ff50128d5f496cb4af48d1ed8f486daccf486283cf428106bf4170662f3eaeba1f3c398d9f3b62625f39f8672f38dfe05f347af54f32371f6f305966ef2ef1263f2ecd598f2e9132ef2e0340cf2bcf5dbf296c63cf261284cf24c5cdef23fb4abf21f2f77f1e91563f1c8d2f0f1ba14d8f1385405f1365513f118a607f11285def0f24b23f0d72f73f0cc9062f0bf849cf06c1d22f02f1c02f0026914efeea7d8efbb2d48efa6f7aeef924ed6ef102adcef0e13f6eed98017eec703b6eec1b166ee8e859cee862914ee69d441ee484ac1ee1892baee181b7a
  | 6, 29 => 0xfed977edfebdea76febcfa88fe9d9ed8fe7924f2fe40c84dfe3526a8fe1b79eefe182bdcfe12a015fe08e54afdf889b6fdd331f3fdd0f259fdcf0599fd54fe89fd4c2470fcfee90cfcf7cf8afccb5bb4fc7258b5fc606629fc24eccafc23a1b0fc194883fc0b271dfbb4d9fdfb7326b3fb6c3703fb57f77cfb3bb51ffb2b683efb0411dcfad88e56fac1ce00fab1533cfa4e3850fa407ab6f9f555b6f9d33f3ef9ba6bfdf979ff51f958e281f923e9d4f923d1ecf90e07c7f8f12599f8e35ce1f8ce71c0f8abbd26f88a61d5f83a78a0f821d21ff813c818f7fc4e9ff7fb6bf1f7a79a63f7759eb3f7517551f719df12f70d7b72f6846db8f66d5357f6561caf
  | 6, 30 => 0xffe9bb3bffbed04cff6cf4caff689443ff63f199ff62afe9fee8feb7
  | 7, 0 => 0x1073d4a3106456270f1d4f220f13f97e0ee46b7e0ec8db060eaedc2b0e9dd9ce0e7799c10e6bec110e239eb20df434990d8bff020cfc97570cb26ec30c6db15d0c5108db0c1f0e000bbdcae60b8506bb0b1211600ab417a50a4423ee0a376628092efea2090f95ba089f33cb086460ee084bb7c307fa652907ca88f70758a4b0072cc77206fc084b06edc883068b880005fd5b9805c16e280580a2f7050d062a04d5ab2904b5c5ac04971f27048961b6041fd705041f65f1040f9ee5032f527402de112f0298d1d7027df79d024753ff021bc78501f2afb10143c5010142391700fce9f100d2cec200cd251700bf5a2e00a9b6ee00472e260028900600276699
  | 7, 1 => 0x203d2ca4203c839220349f49201eedab2012dee11fe5ed231fd30aa21fbae74f1face0891f6655fc1e3fc1051e268b4a1dfb4ab11dc4750a1d96888e1d2c03951cbeb3591ca116c71c4d369a1babc2941b75ba961b27ec1c1abf489a1ab8ea191a8c5d501a6b01df1a44c5b71a3cac251a0e430b19421b8b18fbccf4188fb27018723762184038d517a1d4e016be2ba416a993be1660a9ab163e4287162b8936157dfcbb14ba503714b33fef148099ea145da40e13d3d5aa13d2224a13b45aae137a88fd1318f67212718a341252c7fe12518a1a123d766411f189ee11cf33d111bc967a1162bb26110e5d161109cf3b10ba07d310a735d6108d6dfb107e9cd9
  | 7, 2 => 0x2dd3b0c72da2f9af2d6758192d15b2c82cec9af42c7a8afd2b60b1d12b5a38e42b3059cf2b2bdc5c2addca162ada44522ac462452aac4f872a9081922a7002102a25a1182a0b016e29a703d029999734293ab3902939234628f9ea3a28d748e828b66c2d28a752cd2844556e27f476ae27bd9fd727b687b82783a8672777f9d2271c0af926e9630d269d98d625f1c52f25d677f7255e3d8d2527789824fc49b024de89592484a3232458c7552452cdc4243361de2427675d241d4e53241544ca23c7684123625cbf233e2fb223068a01228477082264100421bdd8fa21bd913e21929846216e0155216351582151742e20c46e74209774912061d50f20426ff6
  | 7, 3 => 0x3e0563833df6bcbe3d96b8da3d4cb3413c87552c3bca0a203bb48dc83b4b41b53b2f7a493b2b78583ae7d0a73aca590b3ab4eac63a8189a338f8099238ed936338a530ae3882791f3800e7bd37f376e33747a33c3728610b3726a6e336e93c0f36a436823686c9cc3635668a3626a5f935ee7aef35a0434c35847f2a3542839335092c4e34225f2a33efb1fa33cfe40333c0338b33ab47e9337bd49d332af0ac33201ef3331a168c32fa1c9832f0feb832dbd398328c7aad3237c4543222731331fb38f831b123d5317830773155c7bc30da0ebd30cbe07c30ad98653058c06530426352302f7f702ff722cb2f7ab1342f3f17542e672da42e5ce8c32e33539c
  | 7, 4 => 0x4d10a3b14cf333df4ce293504c8c33ec4c7f67984c6f61cd4c2c42b44c06b8254bc1fa4c4baae61a4b4314be4a3abaf449f6935349f314bd49d7509b49aa6efd49a63be64964c3174926913c490ff18948f3301948509f2348476cbe47cd49bb47b89e9c47970275478290824769b00847262b3a46e95f6c46e268c946aad186468a39f0467a579345dd3277455ae285453eb0fa45315ed0443626984421c37643839dd5437ad2c443511705431ed64b4318d0d442d74538425fb333425f623e4203767241f7bc0441d1bbf641b38e97416bc30e40cf7f42405b27603faa0f863f904bf93f594dd23f3fdaf63f08f0b43ef8d7bc3e3740d13e325e973e1787fc
  | 7, 5 => 0x5d1606c25cf912485c9d32895c64ad2c5c5f41475c5e339a5c49674a5bfab1675bdd6f095acdc93c5ac0007d5a9fccc95a2630c359cc82f1598009fc58f343c758c48c98584e7c465800af935795b1c456e5014556d2657456b6aa0b56a42bcf566162e9565c8c945637f07a561c13c355e5e1475597d1b05547b9d855152d4e54ebfe0954d31b005404d90853d9c15753cb1d3b53c9293d53a382e3528ae3b35283cb5c51f3fa1b51940cc751554ac75153fc53513ad29951362ac950ce331750c8629350b4682e507949fc5076c93b505828d05040efe9500fc61b5004196a4fed32064f161cee4eaf84f14e2b8c134e0334ef4e0075444def34be4dbd0260
  | 7, 6 => 0x6d15c5bb6bdd55766bd916aa6b528ff76b51130e6a7a24be6a56156d6a154a566a10869769f57920698ccbd569312ed568d3848067e78b16673363ea672bcafc6710b3c066c328366681e4f86645b3a5662d86e86628f90d66077b5565fdd91265ea6b2765d4c13e65cf800f65b5203965b1cc9d65440bea64de2bae648dba396424cfef6403955063f86b9f63e804d862ec02f962c48a1a62a9da60626c9aee624424396222d9da61e3275261ae995461959945617cb57a613ba4616104fc9760f571d2608d6d446059882c6058469f60507374603a407f600317915fa7d13f5ee98ae25ecc520e5ea5d7675e6e6bde5e4e28745e0f9ee25e099f4d5df407db
  | 7, 7 => 0x7ced3f907ce1ccf97cd795267c8343cb7c70acdb7c4e6ee57c30160c7c12c6ab7c088cdf7bbdec157ba446cd7b3afd9f7b301d977ae1cc027a3f5b7a7a3e34e079a3ccf5793b92217925775678ed8fab78e5caf77826769478247a4177f551e777c869c377bc7acf77a4d5ec7778a69a7733446677255e1c77161f997634d98b75e3984675a50a60758f9198755bad64753e177d751d4ba073c9d6b4734110bf7333f1ae7306f3a572b5b2607220167d720dae277202970771dc8eb771c04099717442d67147ddb07094e468709395f4704d82d86fde726c6fbc80dc6f5bd5f76f2c12466f1dcb1d6efccbdb6e67fb316e1475e36dba8b396d508f746d2c9771
  | 7, 8 => 0x8bbdd7668b9539878b5ee6068b5e8acf8af4ea4189b7e9ab899b077d89917c1f898ed1d7896d46be89404f1a88ca71bb88a54dd5884a1a7e87d0b47b87a82f6b879233e58756ee26871cce66871a62ca86e89b8e868fea9e865812738654e00085a4aeb3856bdd2585678de2854ea9428533794e851cbea085164c9d850f19b084b43a9184a986b684941f588402cd1183cd53da83b40fc9831d3b79831a15d582c5682982859975823479d081e036f781c9af7b81a360e5819149778115ff0680b8d94280a0c4e6804f83a1804e352d800c08e37ff96e247fe38c177fba74437f29db1a7ed86a567ec4ae837e584d187e26d7447df19bd27d7db69f7d483bb7
  | 7, 9 => 0x9c467e799c296cd39c172ec79afd85b69acb4d9c9ac7edde9ab8b7ce9ab057009a8677eb99eeea2499cf20bc99a208f7997ef51b9949cbf999330d2b98eb3ddb98c0fff498995e8e98758bd39847b04f983672d69831b2f1980c8a49978f8c23977fb57d9716e5d696dc2e2596d76d9f96a2744c960124e295fd810195267c5e94f982ed94f7acee94f0857b94c9b8e9945f04c893dd017f93d864889387f3139327a5489306df019286e5ae926bdd13922d4f2d9224dfdb90d6153c907c9566904ea41b901a8c90900c538b8f8d75078f8d1c798ee8e5178e2d73338dc45a808dc125a48d69d10f8d5e72bd8d13ca228ca504ad8c2ce74c8c2983ba8c0f4c40
  | 7, 10 => 0xacfa5fb3ac724a76abd1ce00abadfb45aba085baab083cc7aaca9169aab824efaaa2ac27aa5c6920a98c50e3a9578f43a9399454a9219e7ba835d4b7a7e72ad3a77d2f0ea727e641a6b33699a659fc6ba5e78c65a5bbe715a547fd17a52eefeda4ce7f55a49b422ba4656b12a45ad57fa33b3f73a326021fa2daddbea2c412e4a264a4c8a2421a9da228bd1ea1e0e7dda19e916aa1537116a13c7f5ea137a000a0ce4e93a05598a7a04e9b4b9fa82ea49f58456f9f4d40e79f47bbb29f15bd259e7a808a9e45bb0e9e2f1b5b9e0dbd169e0905099e0448249dcdfd5f9dc9e95c9d6fc8f59d60278a9d3c54cf9d2d330c9cd7c86e9cd679fa9cc9eb919cb62c47
  | 7, 11 => 0xbca54e74bc4af4cebc434c84bc2d8309bc1b571dbbd0007fbb8024b6bb1d02e4baf3eb10baed8d9bba963ebeba6335bcba07fc03b9fe2550b9cdc7a0b990d910b9586fefb917a88ab8bf053ab8b0067bb8660fa5b7f033fdb7d43899b7760c77b7634e0bb7604e59b756617ab74b3e38b74203acb6c4d658b665dce9b65a9a98b645ef01b6245d62b6149ba4b5eea7e8b5ac9716b5183c56b511a1d5b4f3c0b6b4b100a1b43a8cbdb4368c92b3f83c3eb32ec8b4b2d0f0e0b20d9da0b1ce9eb1b193d19cb151fdb6b0d55eebb0c1e12ab01eb719b01037e0afa94676af969bdaaf455a95aec04cbbae9f33ceae7dab5fadeb8e97adbee75dad8192d2acfc9db3
  | 7, 12 => 0xcc35c40ccbf350a5cbc63ce5cba5222acb54035dcb157577cafd6bbdcaf3b50fcaae8294ca9bbd7dca821623ca472c2aca3c7572c927175ac9202378c85a12cdc8261d77c81ab465c74e1866c74069bcc730abb0c71353fdc6670782c5dfd410c5c1d921c5906acac55711b9c551dce4c54ce7a6c54bd80dc5475b0fc4edefccc4cc410ec4421c25c40e18f6c3f5a761c3c4d2fec32c5e84c3210f03c2605d6dc216fef1c200fca8c1d46443c18aba8dc167c752c11f18b5c0913df2c09048bdc0804dacc05c9a54c021465fc0162ac8c003e921bfd79ce2bf8b44f0bf569422be855e35be713df6bdc03678bdb3e450bd8d1813bd27e8bbbd1e4c92bd158983
  | 7, 13 => 0xdb7409d2db44c7a0db399693dafbf2fedab80af6da86b7b4da1fed82d9a4faf1d9a2ad71d9984439d94ee17bd93dbef1d8e0665fd8d80e0bd8d3399bd8d24cefd8b486f5d8af0c8ed74d68bcd70322bed62ae13dd6046ff9d5ca0780d5c7ae39d5bfeeb8d5bea044d541c232d5067746d4c31f21d4a036c4d4823c91d3e3d855d3c8b82fd37a265ed3460116d29d4c98d29ce071d295d5b1d2869fc0d1fce127d1f178f1d18fd6add14559c6d04f4769d04b8feecffc5625cfcea77fcfab6502cf764727cf48df1fcf3c2a5fcf14380ccefdef5bcee2f620cec24d60ce5e7691ce1679b9ce0cb97dcdffe65ccdf37e53cd974070cd5739facd44cd80cc576b08
  | 7, 14 => 0xeba48d01eafad8feeae4bbcbeaddbe6fea3a2400ea18acbfe9c00856e9bd5441e909a3aee8f85e2ae8e3d4aae8b9b88ae8937318e766eb92e758e99fe74409ade6a3e1f4e64adac5e5e68811e5c8a6d5e5bf0f32e4fb287ce4bbaa12e4716d0fe3b8f07de3b4f0e8e36a6108e334c597e2e04f76e27d7739e26bf825e235a5a9e1933521e16a1d4de15485dbe148ad8ce1470e65e1077c27e0cf511de09dfbcce08f6067e0655558e0015e6edeee27ecde5f78ecde15aa77de00f521ddfaecbadde2ecacddba8595ddb835e9ddb3449cdd53a166dcfb0037dcccb1b4dcc7593ddcad4c27dcaa4c93dc657821dc2d1153dc07c560dbacb6aadbab524fdb8b834b
  | 7, 15 => 0xfa42ca62fa2d8d55fa0265aef9bc3353f9ba6bfdf979ff51f978b0ddf91bc0fbf8e49492f8d00aecf7d55f41f78bea83f76d0a1af6fa4ecdf6a2d07af672b767f65560c0f62e76c6f5aafe1cf566c459f5013eedf50128d5f4b826c9f48b452bf36c26d6f32371f6f2efe03bf2e9132ef2bffb5af2bf0bd8f2b3260af2aa8548f2a2b254f2764df7f24db3b8f24c5cdef226975ef2184e9af1e91563f1ca359af1a5004df101ad9ef0e60ae7f0cdc61bf050fcfcf002dfd9f0026914efea776eefa6e514efa45349ef860791ef0e13f6ef0811efeecf8610ee4d150fee2bd2d8ee0a67adedf56e48ed80b709ed66da21ec8750edec2db48eebfb57f7ebedbbdf
  | 7, 16 => 0xffe9bb3bffc22430ffbd0a64ff9b4bc7ff7b92f2ff63f199fea9ff6bfe40c84dfd54fe89fd53b015fd2be6b5fcf7cf8afc3620f5fbdf5e92fbb216adfb75c936fb579f69fab50422fa9f5b04fa4b085d
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410eb6149ba4b01037e0adbee75dabd1ce00aab824efa93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4185164c9d83cd53da804f83a1804e352d75e3984675a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb02de112f
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000aaaaaaaa00000000555555550000000033333333000000000f0f0f0f0000000000ffffff0000000000ff00ff000000000000ffff
  | 0, 1 => 0xff0000ffff000000ff000000ff000000aa000000aa000000550000005500000000ffffffff00000000ffff000000000000ff00ff0000000000f0f0f0f0
  | 0, 2 => 0x333333333333000033330000333300000f0f0f0f0f0f00000f0f0000ffff00000f0f00000f0f00000a0a00000a0a0000050500000505000000ff00ff00ff
  | 0, 3 => 0x77770000ffff000077770000777700005555ffffffff0000555555555555000055550000ffff000055550000555500005555000000000000444400004444
  | 0, 4 => 0xf0f0f0f0f0f00000f0f00000f0f00000cccccccccccc0000cccc0000cccc0000aaaaaaaaaaaa0000aaaa0000aaaa0000aaaa000000000000888800008888
  | 0, 5 => 0xffffffffffff0000ffffffff00000000ffff0000ffff0000ffff000000000000ffaa0000ffaa0000ff00ff00ff000000ff000000ff000000fafa0000fafa
  | 0, 6 => 0x330033333333330033003300330033000f0f0f000f0f0f000f000f0f0f0f0f000f000f00ff00ff000f000f000f000f000a000a000a000a0005000500050005
  | 0, 7 => 0x5555550055555500550055ffffffff00550055555555550055005500ff00ff0055005500550055005500550000000000440044004400440033333300333333
  | 0, 8 => 0xcc00cc00cc00cc00aaaaaa00aaaaaa00aa00aaaaaaaaaa00aa00aa00aa00aa00aa00aa0000000000880088008800880077007700ff00ff0077007700770077
  | 0, 9 => 0xff0000ffff000000ff000000ff000000fa00fa00fa00fa00f0f0f000f0f0f000f000f0f0f0f0f000f000f000f000f000cccccc00cccccc00cc00cccccccccc
  | 0, 10 => 0xffffff00ffffff00ffffff0000000000ffff0000ffff0000ff00ffffffffff00ff00ffff00ff0000ff00ff00ff00ff00ff00ff0000000000ff00aa00ff00aa
  | 0, 11 => 0x5050505ffffffff0505050555555555050505050f0f0f0f05050505050505050505050500000000040404040404040403030303333333330303030303030303
  | 0, 12 => 0xa0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0a000000000808080808080808070707070f0f0f0f070707070707070705550555055505550505555505055555
  | 0, 13 => 0xf0f00000f0f00000f0a0f0a0f0a0f0a0f000f00ff00ff000f000f000f000f000c0c0c0ccccccccc0c0c0c0c0c0c0c0c0aaa0aaa0aaa0aaa0a0aaaaa0a0aaaaa
  | 0, 14 => 0xf0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0f3f3f3f3f0f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0f0f0f0f000000000f0f0a0a0f0f0a0a0f0f0000ffff0000
  | 0, 15 => 0x11111111555555551111111133333333111111111111111111111111000000000fff0fff0fff0fff0ff00ff00ff00ff00f0fffff0f0fffff0f0ff0f00f0ff0f0
  | 1, 0 => 0x2a2a2a2a2a2a2a2a22aa22aa22aa22aa2222aaaa2222aaaa22222222222222221515151515151515131313131313131311551155115511551111555511115555
  | 1, 1 => 0x333333333f3f3f3f3333333333333333333333333030303033333333000000003333000033330000330033003300330032323232323232323030303030303030
  | 1, 2 => 0x33373337333733373333ffff3333ffff3333cccc3333cccc33337777333377773333373733333737333333773333337733333333ffffffff33333333cccccccc
  | 1, 3 => 0x44444444000000003f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c373737373f3f3f3f373737373737373733ff33ff33ff33ff33cc33cc33cc33cc3377337733773377
  | 1, 4 => 0x55550000555500005550555055505550554455445544554455005500550055005454545454545454505050505050505044444444cccccccc4444444444444444
  | 1, 5 => 0x55555555555500005555555555005500555555555050505055555555444444445555555500000000555555005555550055555050555550505555444455554444
  | 1, 6 => 0x555555ff555555ff55555555ffffffff55555555aaaaaaaa5555555577777777555555555f5f5f5f5555555555ff55ff555555555555ffff5555555555555555
  | 1, 7 => 0x55ff55ff55ff55ff55aa55aa55aa55aa5577557755775577555f555f555f555f5555ffff5555ffff5555aaaa5555aaaa555577775555777755555f5f55555f5f
  | 1, 8 => 0x77777777ffffffff77777777777777777777777733333333777777770000000066666666666666665f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a5757575757575757
  | 1, 9 => 0x88888888888888888888888888880000888888888800880088888888808080808888888800000000888800008888000088008800880088008080808080808080
  | 1, 10 => 0x99999999999999998a8a8a8a8a8a8a8a88aa88aa88aa88aa8888aaaa8888aaaa88888888ffffffff88888888cccccccc88888888c8c8c8c888888888aaaaaaaa
  | 1, 11 => 0xa888a888a888a888a5a5a5a5a5a5a5a5a0aaa0aaa0aaa0aaa0a0aaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a0a0a000000000a0a00000a0a00000a000a000a000a000
  | 1, 12 => 0xaa00aa00aa00aa00aa00aa0000000000aa000000aa000000a8a8a8a8a8a8a8a8a8a8a8a8a0a0a0a0a8a8a8a888888888a8a8a8a800000000a8a88888a8a88888
  | 1, 13 => 0xaa88aa88aa88aa88aa88aa88aa00aa00aa88aa8888888888aa88aa8800000000aa888888aa888888aa55aa55aa55aa55aa0aaa0aaa0aaa0aaa00aaaaaa00aaaa
  | 1, 14 => 0xaaaa888800000000aaaa5555aaaa5555aaaa0a0aaaaa0a0aaaaa00aaaaaa00aaaaaa0000aaaa0000aaaa000000000000aaa8aaa8aaa8aaa8aaa0aaa0aaa0aaa0
  | 1, 15 => 0xaaaaaaaa00000000aaaaaa88aaaaaa88aaaaaa00aaaaaa00aaaaa8a8aaaaa8a8aaaaa0a0aaaaa0a0aaaa8888aaaa8888aaaa8888aaaa0000aaaa888888888888
  | 2, 0 => 0xaaaaaaaa88880000aaaaaaaa88008800aaaaaaaa80808080aaaaaaaa55555555aaaaaaaa22222222aaaaaaaa0a0a0a0aaaaaaaaa00aa00aaaaaaaaaa0000aaaa
  | 2, 1 => 0xaaaaaaaaaa88aa88aaaaaaaaaa00aa00aaaaaaaaaa000000aaaaaaaaa8a8a8a8aaaaaaaaa0a0a0a0aaaaaaaaa0a00000aaaaaaaaa000a000aaaaaaaa88888888
  | 2, 2 => 0xaaaaaaaaaaffaaffaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0aaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaaaa0aaa0
  | 2, 3 => 0xaaaabbbb00000000aaaaaaaaffffffffaaaaaaaaffffaaaaaaaaaaaaffaaffaaaaaaaaaafafafafaaaaaaaaaeeeeeeeeaaaaaaaabbbbbbbbaaaaaaaaafafafaf
  | 2, 4 => 0xaaffaaaaaaffaaaaaafaaafaaafaaafaaabbaabbaabbaabbaabbaabb00000000aaaaffffaaaaffffaaaaffaaaaaaffaaaaaafafaaaaafafaaaaabbbbaaaabbbb
  | 2, 5 => 0xbabababababababaafafafafafafafafafafaaaaafafaaaaafaaafaaafaaafaaabababababababababababab03030303abababab00000000aaffaaffaaffaaff
  | 2, 6 => 0xbbbbbbbbffffffffbbbbbbbbbbbbbbbbbbbbbbbbaaaaaaaabbbbbbbb33333333bbbbbbbb11111111bbbbbbbb00000000bbbbaaaabbbbaaaabbaabbaabbaabbaa
  | 2, 7 => 0xc0c8c0c8c0c8c0c8c0c0f0f0c0c0f0f0c0c0ccccc0c0ccccc0c0c8c8c0c0c8c8c0c0c0c0c0c0c0c0c0c0c0c000000000c0c00000c0c00000c000c000c000c000
  | 2, 8 => 0xc8c80000c8c80000c888c888c888c888c800c800c800c800c7c7c7c7c7c7c7c7c4c4c4c4c4c4c4c4c3c3c3c3c3c3c3c3c0f0c0f0c0f0c0f0c0ccc0ccc0ccc0cc
  | 2, 9 => 0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c0c0c8c8c8c8c8c0c8c0c8c8c8c8c0c0c0c0c8c8c8c888888888c8c8c8c800000000c8c8c888c8c8c888c8c88888c8c88888
  | 2, 10 => 0xcc88cc8800000000cc888888cc888888cc44cc44cc44cc44cc33cc33cc33cc33cc00cc00cc00cc00cc00cc0000000000cc000000cc000000c8c8c8c8cccccccc
  | 2, 11 => 0xccc8ccc8c0c0c0c0ccc8cc88ccc8cc88ccc8c8c8ccc8c8c8ccc0ccc0ccc0ccc0cc88cc88cccccccccc88cc88cc88cc88cc88cc88cc00cc00cc88cc8888888888
  | 2, 12 => 0xcccc888800000000cccc4444cccc4444cccc3333cccc3333cccc0000cccc0000cccc000000000000ccc8ccc8ccc8ccc8ccc8ccc8ccc0ccc0ccc8ccc8c8c8c8c8
  | 2, 13 => 0xccccc8c8c8c8c8c8ccccc8c8c0c0c0c0ccccc888ccccc888ccccc0c0ccccc0c0cccc8888cccccccccccc8888cccc8888cccc8888cccc0000cccc888888888888
  | 2, 14 => 0xcccccccc33333333cccccccc00000000ccccccc8ccccccc8cccccc88cccccc88cccccc88cccccc00cccccc00cccccc00ccccc8c8ccccc8c8ccccc8c8ccccc0c0
  | 2, 15 => 0xcccccccccccccc00ccccccccccccc0c0cccccccccccc0000ccccccccccc0ccc0cccccccccc00cc00ccccccccc8c8c8c8ccccccccc0c0c0c0cccccccc88888888
  | 3, 0 => 0xcfcccfcccfcccfcccdcdcdcdcfcfcfcfcdcdcdcdcdcdcdcdccffccffccffccffccccffffccccffffccccccccffffffffcccccccccfcfcfcfcccccccccccccccc
  | 3, 1 => 0xddddddddddddddddddddddddccccccccdddddddd55555555dddd5555dddd5555dd55dd55dd55dd55d5d5d5d5d5d5d5d5cfcfcfcfcfcfcfcfcfcfcccccfcfcccc
  | 3, 2 => 0xececececcccccccceaeaeaeaeaeaeaeaeaeaeaeac0c0c0c0eaeaeaeaaaaaaaaaeaeaeaea00000000eaeaaaaaeaeaaaaaeaaaeaaaeaaaeaaae0e0e0e0e0e0e0e0
  | 3, 3 => 0xeecccccceecccccceeaaeeaaeeaaeeaaeeaaeeaacc00cc00eeaaeeaaaaaaaaaaeeaaeeaa00000000eeaaaaaaeeaaaaaaee00ee00ee00ee00ecececececececec
  | 3, 4 => 0xeeeeaaaaeeeeaaaaeeeeaaaacccc0000eeeeaaaaaaaaaaaaeeeeaaaa00000000eeee0000eeee0000eeeaeeeaeeeaeeeaeecceecceecceecceecceecccccccccc
  | 3, 5 => 0xeeeeeeeeeeeeeeeeeeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeee00000000eeeeeeaaeeeeeeaaeeeeeaeaeeeeeaeaeeeecccceeeecccceeeecccccccccccc
  | 3, 6 => 0xf0f00000f0f00000f0f0000000000000f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f00ff00ff00ff00ff000f000f000f000f000f00000000000f0000000f0000000
  | 3, 7 => 0xf0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f00f0f0f0ff0f0f0f000000000f0f0f000f0f0f000f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f00f0ff0f00f0f
  | 3, 8 => 0xf0f0f0f0f3f3f3f3f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f0f0f0f0c0c0f0f0f0f0f0f00000f0f0f0f0f0c0f0c0f0f0f0f0f000f000f0f0f0f0e0e0e0e0
  | 3, 9 => 0xf0fff0ff00ff00fff0faf0faf0faf0faf0f5f0f5f0f5f0f5f0f0fffff0f0fffff0f0ffff0000fffff0f0fafaf0f0fafaf0f0f5f5f0f0f5f5f0f0f0f0ffffffff
  | 3, 10 => 0xf555f555f555f555f4f4f4f4f4f4f4f4f3f3f3f3f3f3f3f3f3f3f3f333333333f3f3f3f300000000f3f3f0f0f3f3f0f0f3f0f3f0f3f0f3f0f0fff0fff0fff0ff
  | 3, 11 => 0xf888f888f888f888f7f7f7f7f7f7f7f7f5f5f5f5fffffffff5f5f5f5f5f5f5f5f5f5f5f5f0f0f0f0f5f5f5f555555555f5f5f5f500000000f5f55555f5f55555
  | 3, 12 => 0xfa00fa00fa00fa00f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0f8f8f8f8c8c8c8c8f8f8f8f8c0c0c0c0f8f8f8f888888888f8f8f8f800000000f8f88888f8f88888
  | 3, 13 => 0xfac8fac8fac8fac8fac8fac8c8c8c8c8fac8c8c8fac8c8c8faaafaaafaaafaaafaaafaaaf000f000faaafaaaaaaaaaaafaaafaaa00000000faaaaaaafaaaaaaa
  | 3, 14 => 0xfafaaaaa00000000fafa0000fafa0000faf8faf8faf8faf8faf8faf8f0f0f0f0faf0faf0faf0faf0faf0faf0f0f0f0f0faf0f0f0faf0f0f0faeafaeafaeafaea
  | 3, 15 => 0xfafaf0f0fafaf0f0fafaf0f0f0f0f0f0fafaeaeafafaeaeafafac8c8fafac8c8fafac8c8c8c8c8c8fafaaaaafafaaaaafafaaaaaf0f00000fafaaaaaaaaaaaaa
  | 4, 0 => 0xfafafafaf0f0f0f0fafafafaeaeaeaeafafafafac8c8c8c8fafafafaaaaaaaaafafafafa00000000fafafaaafafafaaafafaf8f8fafaf8f8fafaf8f8f0f0f0f0
  | 4, 1 => 0xfafafafafafaf0f0fafafafafafaaaaafafafafafafa0000fafafafafaf0faf0fafafafafaaafaaafafafafafa00fa00fafafafafa000000fafafafaf8f8f8f8
  | 4, 2 => 0xfcccfcccccccccccfcccccccfcccccccfca8fca8fca8fca8fc00fc00fc00fc00fbfbfbfbfbfbfbfbfbfbfbfb00000000fafafafafffffffffafafafafafafafa
  | 4, 3 => 0xfcfca8a8fcfca8a8fcfc0000fcfc0000fcf8fcf8fcf8fcf8fcf8fcf8f0f0f0f0fcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0fcf0f0f0fcf0f0f0fcccfcccfcccfccc
  | 4, 4 => 0xfcfcfcfcccccccccfcfcfcfc00000000fcfcf8f8fcfcf8f8fcfcf8f8f0f0f0f0fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0fcfcccccfcfcccccfcfccccccccccccc
  | 4, 5 => 0xff00000000000000fefefefefefefefefefefafafefefafafefeaaaafefeaaaafefafefafefafefafeaafeaafeaafeaafcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0
  | 4, 6 => 0xff00ff0000ff00ffff00ff0000000000ff00f000ff00f000ff00cc00ff00cc00ff00aa00ff00aa00ff0000ffff0000ffff000000ffffffffff000000ff000000
  | 4, 7 => 0xff00ff00ffffffffff00ff00ff00ff00ff00ff00ff00f000ff00ff00ff00cc00ff00ff00ff000000ff00ff00f000f000ff00ff00cc00cc00ff00ff00aa00aa00
  | 4, 8 => 0xff0fff0f0f0f0f0fff0f0f0fff0f0f0fff0aff0aff0aff0aff05ff05ff05ff05ff00ffffff00ffffff00ffff0000ffffff00ffaaff00ffaaff00ff55ff00ff55
  | 4, 9 => 0xff55ff5500000000ff555555ff555555ff44ff44ff44ff44ff33ff33ff33ff33ff33ff3333333333ff33ff3300000000ff333333ff333333ff0fff0fff0fff0f
  | 4, 10 => 0xff88ff8888888888ff88ff8800000000ff888888ff888888ff77ff77ff77ff77ff55ff55ffffffffff55ff55ff55ff55ff55ff55ff00ff00ff55ff5555555555
  | 4, 11 => 0xffaaaaaa00000000ffaa0000ffaa0000ffa8ffa8ffa8ffa8ffa8ffa8ff00ff00ffa0ffa0ffa0ffa0ffa0ffa0ff00ff00ff88ff88ff88ff88ff88ff88ff00ff00
  | 4, 12 => 0xffaaff00ffaaff00ffaaff00ff00ff00ffaafaaaffaafaaaffaaeeaaffaaeeaaffaacc88ffaacc88ffaaaaaaffaaaaaaffaaaaaaff000000ffaaaaaaaaaaaaaa
  | 4, 13 => 0xffaaffaafaaafaaaffaaffaaf0a0f0a0ffaaffaaeeaaeeaaffaaffaacc88cc88ffaaffaaaaaaaaaaffaaffaa00000000ffaaff88ffaaff88ffaaff88ff00ff00
  | 4, 14 => 0xffaaffaaffffffffffaaffaaffaaffaaffaaffaaffaaff00ffaaffaaffaaaaaaffaaffaaffaa0000ffaaffaaffa0ffa0ffaaffaaff88ff88ffaaffaaff00ff00
  | 4, 15 => 0xffc8ffc8ff00ff00ffc8ffc8c8c8c8c8ffc8c8c8ffc8c8c8ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ffc0ff00ffc0ff00ffbbffbbffbbffbbffbbffbb00000000
  | 5, 0 => 0xffccff88ff00ff00ffccff00ffccff00ffccff00ff00ff00ffccccccffccccccffccccccccccccccffccaa88ffccaa88ffcc0000ffcc0000ffc8ffc8ffc8ffc8
  | 5, 1 => 0xffeeaaaaffeeaaaaffeaffeaffeaffeaffccffccffccffccffccffccffccccccffccffccff00ff00ffccffccccccccccffccffcc00000000ffccff88ffccff88
  | 5, 2 => 0xfff0fff000000000fff0ff00fff0ff00fff0ff00ff00ff00fff0f0f0fff0f0f0fff0f0f0f0f0f0f0fff00000fff00000ffeeffeeffeeffeeffeeffaaffeeffaa
  | 5, 3 => 0xfff8fff8ff00ff00fff8fff8f0f0f0f0fff8fff800000000fff5fff5fff5fff5fff0fff0fff0fff0fff0fff0fff0f0f0fff0fff0ff00ff00fff0fff0f0f0f0f0
  | 5, 4 => 0xfffafffaf0f0f0f0fffafffaaaaaaaaafffafffa00000000fffaffaafffaffaafffafafafffafafafffafafaff000000fffaaaaafffaaaaafff8fff8fff8fff8
  | 5, 5 => 0xffff000000000000fffcfffcfffcfffcfffcfffcccccccccfffafffafffafffafffafffafff0fff0fffafffaffaaffaafffafffaff00ff00fffafffafafafafa
  | 5, 6 => 0xffff0000ffff0000ffff0000fff00000ffff0000ffcc0000ffff0000ff000000ffff0000f0f00000ffff0000cccc0000ffff0000aaaa0000ffff00000000ffff
  | 5, 7 => 0xffff0f0f0f0f0f0fffff0a0affff0a0affff0505ffff0505ffff00ffffff00ffffff00ff00ff00ffffff00aaffff00aaffff0055ffff0055ffff0000ffffffff
  | 5, 8 => 0xffff5555ffff0000ffff555555555555ffff555500000000ffff4444ffff4444ffff3333ffff3333ffff333333333333ffff333300000000ffff0f0fffff0f0f
  | 5, 9 => 0xffffa0a0ffff0000ffff8888ffff8888ffff8888ffff0000ffff888888888888ffff888800000000ffff7777ffff7777ffff5555ffffffffffff5555ffff5555
  | 5, 10 => 0xffffaaaa00000000ffffaa88ffffaa88ffffaa88ffff0000ffffaa00ffffaa00ffffaa00ffff0000ffffa8a8ffffa8a8ffffa8a8ffff0000ffffa0a0ffffa0a0
  | 5, 11 => 0xffffaaaaffff0000ffffaaaaffaaaaaaffffaaaaff00aa00ffffaaaafafaaaaaffffaaaaf0f0a0a0ffffaaaaeeeeaaaaffffaaaacccc8888ffffaaaaaaaaaaaa
  | 5, 12 => 0xffffc000ffffc000ffffbbbbffffbbbbffffbbbb00000000ffffaaaaffffffffffffaaaaffffaaaaffffaaaaffffaa00ffffaaaaffffa0a0ffffaaaaffff8888
  | 5, 13 => 0xffffcc88ffff0000ffffcc00ffffcc00ffffcc00ffff0000ffffc8c8ffffc8c8ffffc8c8ffff0000ffffc8c8c8c8c8c8ffffc0c0ffffc0c0ffffc0c0ffff0000
  | 5, 14 => 0xffffeeaaffffeeaaffffeaeaffffeaeaffffccccffffccccffffccccffff0000ffffccccffccccccffffccccccccccccffffcccc00000000ffffcc88ffffcc88
  | 5, 15 => 0xfffff0f0fffff0f0fffff0f0ffff0000fffff0f0fff0f0f0fffff0f0f0f0f0f0fffff0f000000000fffff000fffff000fffff000ffff0000ffffeeeeffffeeee
  | 6, 0 => 0xfffffafa00000000fffffaaafffffaaafffffaaaf000f000fffff8f8fffff8f8fffff8f8ffff0000fffff8f8f0f0f0f0fffff8f800000000fffff5f5fffff5f5
  | 6, 1 => 0xfffffcfcccccccccfffffafafffffafafffffafafffff0f0fffffafaffffaaaafffffafaffff0000fffffafafafafafafffffafaf0f0f0f0fffffafaaaaaaaaa
  | 6, 2 => 0xffffff88ff00ff00ffffff8800000000ffffff55ffffff55ffffff00ffffff00ffffff00ffff0000ffffff00ff00ff00ffffff0000000000fffffcfcfffffcfc
  | 6, 3 => 0xffffffaaffffaaaaffffffaaffff0000ffffffaaffaaffaaffffffaaff00ff00ffffffaaaaaaaaaaffffffaa00000000ffffff88ffffff88ffffff88ffff0000
  | 6, 4 => 0xfffffff0ffff0000fffffff0ff00ff00fffffff0f0f0f0f0fffffff000000000ffffffccffffffccffffffccccccccccffffffaaffffffaaffffffaaffffff00
  | 6, 5 => 0xfffffffafffffffafffffffa00000000fffffff8fffffff8fffffff8ffff0000fffffff8ff00ff00fffffff8f0f0f0f0fffffff800000000fffffff0fffffff0
  | 6, 6 => 0xffffffff33333333ffffffff0f0f0f0fffffffff05050505ffffffff00ff00ffffffffff00550055ffffffff0000ffffffffffff00005555ffffffff00000000
  | 6, 7 => 0xffffffffaaaaaaaaffffffffaaaa0000ffffffffaa00aa00ffffffffaa000000ffffffffa0a0a0a0ffffffff88888888ffffffff55555555ffffffff55005500
  | 6, 8 => 0xffffffffccccccccffffffffcccc0000ffffffffcc00cc00ffffffffcc000000ffffffffc8c8c8c8ffffffffc0c0c0c0ffffffffc0c00000ffffffffc000c000
  | 6, 9 => 0xffffffffff000000fffffffffcfcfcfcfffffffffafafafafffffffff0f0f0f0fffffffff0f00000fffffffff000f000fffffffff0000000ffffffffeeeeeeee
  | 6, 10 => 0xffffffffffffaaaaffffffffffff0000fffffffffff0fff0ffffffffffccffccffffffffffaaffaaffffffffff00ff00ffffffffff00f000ffffffffff00cc00
  | 6, 11 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffcccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xd0b038f8f42ade9f3
  | 4, 0, 0 => 0xd5b30bfe3e531730ade3e79944500330bfa3e531330cb23e7198050034fc51c653d000cc2b7a7d3b400330c0e3e4ed000cc2b78f9e3400330b363e6fd329ade3e71980500342ade9933d000d0ab78f9e140034fc51c65d1000cc2b7961bf4cc32baddc6601400d0afe8f8cf4
  | 4, 0, 1 => 0x356c5dc6601330caab78f980500356c49c653d000cc2b7a654c400352c4dc653d000d4b18719804
  | 5, 0, 0 => 0x330ade3e7193f500330ade3e600de500330ade3e801805cc2b78f9c65d0b06cc2b78f9bf33cb06cc2b78fa12719806cc2d7ade99719806cc2ceb223e71980600330ade3e71971500330ade3e600c1500330ade3e7195b500330bae3e71980500330ade3e719735002b78ddc66011550034fc526271980500330ade9b8f94c5
  | 5, 0, 1 => 0x330ade988f96050034fc51c6600ff500330ade3e8953b5002b78f9c653c0b500352c4dc6600b0500330961c66002d500330bc23e71964500330ade3e53074500330ade3e8053b500330c52307194f5002b78f9c626c0b500330ade9b7ad80500330ade9f71980500342ade3e6f0cf500330ade3e79580500342bfa3e601155
  | 5, 0, 2 => 0x330ade3e719755003307194f1482d500356c49c6600b05cc2b78f9c653c05600330ade3e7196e500330ade8a9c1c6500330ade3e6fce4500330b3e3e81d80500330b3ab78f9bf5cc2b78f9c653c8c600356c4ad8719805cc2b78f9c66013260034fc51c66010d500330c0ab78f980500330ade3e7196d500330ade3e7954c5
  | 5, 0, 3 => 0x3308f9c6600f6500330ade3e5c474500330ade3e718c350034fc527671980500330ade3e7194f5cc2cd8f9c6600b0600330addb360115500330ade3e718d75002b78f9c63480b500330ade3e700cf500330b563e71980500330ade3e7189b500352c4dc66010e50034fc521071980500330ade8771980500330ade3e7195f5
  | 5, 0, 4 => 0x2b78f94f1d00b500330ade3e6fd4f500330addc65d052500330addbf33c525cc2b78f9c6601336d5b42bfe3e60115600330ade9b6c94f500330ade3e7edc65003308f9c65d02d5003308f9bf33c2d500330addc645499500330ade5a81d80500330adea08f93b5d5b30ade3e7993b6cc2b78f9c634805600330ade3e7194e5
  | 5, 0, 5 => 0x330b4e7071980500330bae3e7194f5cc312ade6a71980600330baab78f9c65cc2b78fa07719866cc31ac4ab771980600330ade3e26c74500330bfa3e7194f500352c4dc64548e500330ade3e6fd6a5002b78f9e64ec0b5d4b30adea071980600330ade3e6fd5a500356c771271980500330ade3e718d250034fc51c6601155
  | 5, 0, 6 => 0x34fade3e7194f50032eade3e71980500330ade3e7954f500330ade8071945500330bb23e71964500330ade7f719805003308f9c6600ba500330c623e71980500342ade99601155003567198045410500356c49c64548e5d4b30ade3e7194c600330ade3e53c7450031271980454005002b78f8d21d00b500347ade58719765
  | 5, 0, 7 => 0x330b7e3e7f980500330add804547a5cc307ade3e71980600330ade3e8a54c500352c4dc6600ff5cc2e5ade3e719806cc2b78f9c6530b06cc32eade3e7198060034cbfa3e89d15500330b35c660052500330c4e3e7194f500330ade707c980500330ade988f94f500330ade3e7993b5002b78f9c63140b5002b78f9c65880b5
  | 5, 0, 8 => 0x330ade3e7b5c6500330ade3e6f94f500352c4e1071980500330ade3e718c5500330ade3e719625003308c9c66011550034fc52e371980500330ade3e795795cc316ade3e719806003308f9c645495500356c49c6600ff5cc2b78f9c6601296cc301ade3e71980600330ade3e3487450034fc518045474500330ade3e799bf5
  | 5, 0, 9 => 0x23e719804542e5cc2b78f9e5600b0600356c4a7671980500330ade9b6c962500330ade58719ae500330bcadf8f9c650034cbfa9960115500356c99c6601155cc2b78f9c65c4b0600356c4a10719805003307198045455500352c4e7671980500330ade3e7b9c6500330bf2df8f98050034fc871471980500330ade3e719705
  | 5, 0, 10 => 0x3308f9c65302d500330ade3e7193c500330ade70719a0500330ade3e6fce2500330ade587188e500330ade948f94f500352c4dc660115500330bfe3e6dd715cc31aade3e719746cc307ade3e719716003308f9b860115500330ade3e71892500330ade3e7d53b5cc307bfa3e719806002b78f9c6454905cc2b78f9c6601246
  | 5, 0, 11 => 0x34fc5294601155cc3138fa0371980600330ade3e6fccb5cc2b78fa0371985600356bf2f28f915500330addc653052500347b363e719765cc2b78f9c66011f600330ade997194f500330ade3e588745cc2b7a963e71980600330ade8d7199d5d3eb78fa0371980600330addc660041500330bf2b78f94f500356c49c6601155
  | 5, 0, 12 => 0x330ade3e6fcef5003308f9c65c42d500330ade3e7196f500330ade3e791c6500330ade3e8a14f500330b365871980500352c4e6b71980500330ade9e8f9805d5b30c123e71980600347cc2b7961c65002b78f9c6600b5500330ade6871980500330ade7f7194f5cc2b78f9c653cb0600330ade3e71897500330ade3e7195e5
  | 5, 0, 13 => 0x2b7961c66000b50034fc528471915500330ade3e791bf500330ade587193b500330adde5600525cc2b78f9c6348b06d3f1471980454b0600330addc64fc525cc2b7a763e71980600352c4d8045474500330bfe3e6dd4f5003308f9e56002d500330addc65c4525cc2b78f9c6600d76cc307ade3e7194f60034cade9989d155
  | 5, 0, 14 => 0xce730ade3e7194f600330b363e719ae500356c4ae3719805002b77194f1480b5cc2b78f9e64ec62600330b463e71980500352c4e986011550034cade3e6f14f500343ade3e7194a500330ade7d8f9c650023e7194f0b40b500330ade3e6fcc6500356c498045474500352c4ee371980500330ade3e71949500330ade88719535
  | 5, 0, 15 => 0x330b363e7188e500330ade8d719595d5b30b3a3e7193b6d0b30ade598f9c66003308f9c653c2d500330addc626c525cc2b78f9e64ecb060023e718d20b40b5c92b78f9c6600ff600330ade58719805002b78f9c65ac0b5003308f9c626c2d5cc307bf2b78f9806cc2b7a96988f980600352ade367194f5d4b30ade9b81d806
  | 5, 1, 0 => 0x342cc2b78f9e65002b78f9c63440b500330ade80719535002b78f9c65d00b5002b78f9bf33c0b500330bfeb78f94c500330bfa3e81d80500330c5230719745cc31aade3e7198060034fc51c6600cf5d3eb78fa0971980600330addc653c52500330bbe3e719805002b7718d21480b500330ade3e79979500330ade3e600635
  | 5, 1, 1 => 0x2b08f9c660115500330c5294a1115500330c526171980500347cc2cd8f9c6500330bfa3e5e515500330addc65511550034f719804540e500330ade3e509155003308f9c63482d5cc2b78f9c6588b06cc2b7a8a3e71980600356b2e3e71980500330ade3e7196b5cc2b7a963e7194f600330ade3e89180500330c4adf719805
  | 5, 1, 2 => 0xd0b30b3ab78f9c6600330ade3e6f14c500330ade7e8f9c6500330ade5860074500330ade3e7195d50034cade3e785805002b77198045453500330ade3e718d1500330ade3e71974500330ade3e6fccf5002b78f9c65dd15500330ade3e8a595500347ade3e79576500352c9dc660115500330b7e3e719a8500330addc6348525
  | 5, 1, 3 => 0x330ade3e81d975003308f9e64ec2d500330bd63e719a6500330c4ab77194f5cc325ade3e600ff6002cd8f9c66000b500330b363e7193b500330ade3e7194d500330add4f1d052500330ade3e7189c500356c4afc601155002b78f9c634c075cc2fe9aa3e71980600330ade58795805003308f94f1d02d500352ade56719805
  | 5, 1, 4 => 0x2b78f9c6601045d5b30bfe3e81d80600330ade3e89e07500356c49c660111500352c4e8a719155002b78f9c65400b500352ade98a2915500330adde64ec52500330c5eb771980500330bfa3e4eccf500330ade3e8753b500330bb23e71947500330ade3e6fcfa500356c4af271915500330bfe3e7e5805cc2b7a9699719806
  | 5, 1, 5 => 0x330ade3e795ae5cc2feb5e3e71980600330ade3e5d0745003308f9c65882d5cc2b78f9c653c7d600330ade3e7989e5cc2b78f9c660104600330b363e71980500330ade3e71961500352c7f1371980500330ade3e7893b500330ade3e33c75500330bf2b78f96f5cc31ac4e3e71980600330ade3e4549d5cc2b79e23e719806
  | 5, 1, 6 => 0x356c49c6600cf5cc2b78f9c66012a600330ade5c71980500330ade3e7948e50034fc51c6600b050031371980454015003308f98045478500330c12b78f93b500330ade3e4ec625cc2b7a963e71962600330ade9981d80500352c4dc6600cf5d5b30ade3e7194c6003147198045402500330ade3e71950500330addc6588525
  | 5, 1, 7 => 0xcc312ade03719806003308f9c64f02d5cc3278f9c6600ff6d5b30bfe3e4eccf6002b78f9c65300b500330ade3e7d180500330ade3e71893500330addc6600ea5cc305ade3e71980600330ade995e515500330c4e7071980500330ade989c1805d4b47cc2b7965c6600330b7e66719805cc313b5e3e719806cc2d7ade988f9806
  | 5, 1, 8 => 0xcc314ade3e7993b6002b78f98045476500330addc6600be500330ade3e87180500330ade3e7194c5d4b30ade597193b600352719804540f5cc2b7961c6600b06cc2fcade6a8f980600330ade3e71960500330b363e795805cc2ffade598f93b600347cc2b78f9e55cc32dade3e719806003308f9c659515500330b363e600745
  | 5, 1, 9 => 0xcc326addc6600ff6d0b30bfeb78f8cf6002b78f9bd601155cc319ade3e7193b600356abe3e7194f500330c0e3e71980500330bd63e71969500330ade598f9bf500330ade948f95d5002b78f9e56000b500330ade3e7953b500330ade994eccf500330ade3e7853b5002b78f9c65c40b5cc2b78f9c65305d6002b78f9c656c0b5
  | 5, 1, 10 => 0x3308f9c66001f50034fc51c64548e5
  | 6, 0, 0 => 0x33fade3e718ff239800cc28d719534542d600330ade3e765c6601800cc3278f9c660115600330ade3e7ddc6601800cc2b78f9c64ecfa600330b8e3e718f3239b30bfa3e71980454b07002b7719804545202d800cc2b7ab23e71980600330ade9b8f93b33d800cc2ffb7e3e719806003308f9c6600a00b5800cc2b7739c660052600330b8e3e7188e0b5800cc2b78f9c66010a6
  | 6, 0, 1 => 0xcc2b78f9c65c5400d4b13addc660115600330ade8c8f9c6455800cc2f2ade3e45474600330ade3e7198033d800cc2fcb8eb78f9806002b78f9c6600fa02d800cc2b78f9c660107600330ade8a9ae3e719800d32fbade3e60115600330b3e3e719803fd800cc2b77198056852600330ade7671980149800cc2b78f9c633c886003308f9c66016a0b5800d5b30ade3e7194f6
  | 6, 0, 2 => 0x330ade3e76dc6601800d3330ade3e799806cc2b7a963e841c6601c00cc2b78f9c653c5c600330ade3e7c9803fd800cc2e3ade9971980600330ade9b7b1b2601800cc2b77198028052600330ade8d8d1c6455b30ade3e71980454a5700330ade3e718b6239800cc2e3addc6238526ce730ade3e71980455c00d5b128f9c660115600330ade3e719804bd800cc2b78f936238746
  | 6, 0, 3 => 0x330ade848f9151d1800cc322ade3e71915600000cc2b78f9e5601400cc2b78f9804b074600330ade3e719aa601800cc2b78f9c62383b600330ade448f9c6601800d4ab78d9c660115600330ade3e71980311800cfeb78fa0371980600330ade3e719151ad800cc2caade3e71980600330ade3e601111d1800ade3e719804d80b600330addc66016a149800cc2b78f9c6600b96
  | 6, 0, 4 => 0x330ade3e71980169b30ca2b78f9c6600ff7cc2b78f9c6639152c1c00cc2b78fa1060066600356c4ab771980455800d5b12abdc6601156cc2b78f9c660136231c00cc2ffa4a3e60115600330bcae3ade3e719b30bfeb7a6e3e600cf700330af6b78f9c6601b30ade4a8f9c660115700330ade3e71980405800cc2b78f9c660127600330ade3e85dc64558008f9c66002d0880b6
  | 6, 0, 5 => 0x330ade3e6fd76455800cc2d8ade3e7188e600330ade3e719a6601800cc2b7a723e71980600330adeaca6db2601800cc23e600ff1d02d6cc2e3ade3e719802c1c00cc2b78f9c6600196cc2d7ade3e719802c1f30ade3e7198045460700330ade568f9c6601800cc2b78fa08719806d3eb78f9c6601152c1c00cc2b78f9e6600c86cc311ade3e719803fdf30adea59da3e719807
  | 6, 0, 6 => 0x330ade3e7198020d800cc2b78f9c660146600330ade3e70180455800cc2b7719804a044600330ade9b6c98033d800cc2b78f9dc6005c6003308fa10600db0b5b52cc2b7a6dc6600cf70034fade848f9c6455800cc319ade3e71980600330ade3e719a5601800cc30eade3e719716cc2b78fa107194f2c1c00cc23e719804542d600330ade8a8f9151d1800cc2b7a363e7194f6
  | 6, 0, 7 => 0x330ade3e6fd8033db30ade988f980454b0700330add803fc74149800cc2b78f9c660125600330c52b471980455800cc2b78f9c62c08e600330ade3e4eccf1d1800cc2b78f9c660094600330ade3e71979331b30b5eb7a6e3e71980700330b8eb7a123e719800cc2b794a3e71980600330c3ab78f9801d1800cc2b7a4e3e60115600330c51c66011515db30ade3e7198c601157
  | 6, 0, 8 => 0x330ade5f8f9c6601800cc2b79563e71980600330ade10600db149800d1eb7a263e71915600330ade9b9c1c6601800cc312addc6600ff600330ade3e71992601800cc2b77198045452600330ade9b8e980455b30c4e3e71980454b07002b79d9c6600e702d800cc2e0ade3e71980600000ade3e7194f02d730c86b78f9c6600b07002b78f98033c7402d800cc2b78f9c6601746
  | 6, 0, 9 => 0xcc2b78f9c6601152a1c00cc23e7193d4542d600330b5ab78f9c6601800cc2418f9c66002d6d2f30ade768f9c6601c00d3330bfa3e60115600330ade3e719804c9800cc2e3ade8a8f9c6600330ade9a8f980455800cc2b78f9c660120600330b223e7198029d800cc2b78f9c6600fa600330ade76949c6601800cc2b78f9c660122600330ade8d8f9c6569b30ade3e719802c0667
  | 6, 0, 10 => 0xcc2b78f9c660115179c00cc23e841801d02d600356b62af8f9c6601800cc2b7969c6600ff600330ade3e71988455b30c1ee3ade3e719807cc2b78fa10771802c1c00cc2b792e3e71915600330ade3e7c1c6601b30ade3e8da0371980700330b023e601151bdb30ade3e7e9c660060700330ade3e719801a1800b22b78f9c66000b6d1f30ade3e718cf239c00cc2b78fa13719806
  | 6, 0, 11 => 0x330bfee38f9b7601800d32fe8f9bc601156003309aa3e719800b5800cc313a2a3e71915600330addc6600dd149800ade3e811c66000b6003308f9e6719800b5b30b1ab78f9c660115700330ade3e71980351800cc2b78f9c653c0b600330b4e3e71980455800cc23e7e9c66002d600330ade98a2a3e455b30ade3e71980454c0700330ade3e7b1801d1800cc2b78f9c6601366
  | 6, 0, 12 => 0x330ade3e718c6281800cc2b7841801d05260023e601151d02d02d800cc23e6fd804542d600330ade3e719803f1800d4ab79ae367198060033bade3e719803fd800cc2b78f9c66a0ff600356abe3e719802c1800cc30bade3e71980600339ade3e719802adb30adea58f9c6601157003308f9c66002d089800cc2b78f9c6600dc600330a6db2601150b5800cc2ffade3e7194f6
  | 6, 0, 13 => 0x330addc660052089800ade3e719804700b6cc2b78f9c6600cb2c1f56d0ab78f9c6601157d4b30ade3e81dc6601c0000330ade3e7189b500330ade6a71980149800cc2b7799c660052600330c4ab7841c6601800cc2fe8f9c6600cf600330ade3e875c6601800d1eb78f9c65d8ff6003309da3e600740b5800cc2b78f9c64388e600330addfa71980149800ade3e719804780b6
  | 6, 0, 14 => 0x330c1ab78f9c6601800ade3e719804200b600330ade9989dc6455800cc2b78f9d260115600330ade598f9c6239800cc31fc4e3e719806002b7601151d05202d800cc2b7ab23e60074600330addbf60115149800cc2b78fa1071889600330ade458f9c6601800cc2b78fa037188e600330ade3e7194f51d800cc2b78f9c66003e600330ade3e60074069800cc326addc6601156
  | 6, 0, 15 => 0x330b7e3e719800b5800cc2b78f9c66006e6002e4ade3e7198002d80000330ade3e7194f500330ade3e719802b1800b8e3e719800b40b600330ade3e7194f529800cc2b78f98033c7460033090a3e71980455800cc26b8f9c66002d600000ade3e718d202d400cc2e88f9c660115600330ade3e7190b239800cc2c4ade3e71980600312addc66011502d800cc2b79d9801d0526
  | 6, 1, 0 => 0x330ade3e71180455800cc2b78f9c660148600330ade3e7195353d800cc2df8f9c6600f3600330ade3e7199f455800b8e3e719803cc0b6cc2b78f9c6600ff1f5c00cc2b7719804546d600330ade3e775c6601b30ade3e7198047805700330ade728f9c6601800cc2b79d9c6600e76cc2b78f9c653d152c1c00cc2cf8f9c660115600330ade3d71980455800cc312ade76719806
  | 6, 1, 1 => 0x330ade3e719804c1800d4ab78d98045474600330adeac8f9b4601800ade3e719802d80b6002e3addc66005202d800cc2b78f9c660105600330ade6b71980149800cc2b78f9f260115600330ade3e6011512d800cc2b78f9e5600cf600330ade3e789c6601800cc2b79d9e771980600330ade768e1c6601800d32e3ade3e6f180600330c3a3e7d9c6601800cc2b79c23e7188e6
  | 6, 1, 2 => 0x330ade3e718d202db30ade3e719803bcb07d4b30ade3e71979455c00cc2b78f9c660100600347ade3e841c65d9800cc2b78f9c6601186cc2b78fa27719152c1c00cc2b78f9c66013160034fade3e7198033d800cc23e719800b428600330b22b78f9c6601800d5b30bf23e60115600330ade3e719150dd800cc2dfaddc660052600330ade58719803fd800cc2b78f9c6600ed6
  | 6, 1, 3 => 0x3308f980454740b5800cc30eade3e7194f600343cc2b78f9c653d800cc2fe7198045452600330ade3e71936211800cc23e719802ac2d600330addc660052141800cc2b78f9c6680ff600330ade3e8a607601800cc2b78fa04719806cc2b78fa07719802c1c00cc2b78f9c6600ad6ce730b8eb78f9c6601c00ade3e719800ec0b6002b78f9c66011e019800cc2b78f9c6601106
  | 6, 1, 4 => 0x330ade3e719804b5800cc2b78f9c64d48e600330b6ab78f9c6601800cc2b78f9c645459600330c4e3e7198033d800cc2b78f9c66011e600330c42b78f93b455800d1eb79da3e7197660034acc2b7a6d80455800ade3e7218045408600330ade3e7199633d800cc2b78f9c65a9536cc2b78f9d371980455c00d4ae3ade3671980600330ade988f98033db30ade3e719a7600807
  | 6, 1, 5 => 0x352ade988d980455800cc2b7601151d0526d4b47cc2b78f9c633dc00cc2b7a363e6fd156cc328ade3e6013b455c00d1f30ade598f9c6600330c5230719802c1800cc2b7719802ac52600330ade3e71980471800cc2b79e9c660115600330ade3e2c08e1d1800cc2b78f9c66f14f6002d8ade3e7198002d800cc2b78fa2c71980600330ade528f9801d1b30ade3e841c66007d7
  | 6, 1, 6 => 0xcc2b7a523e601152c1c00d4ab7a5dc660115600330b5e3e719800b5800cc2b78f9803e874600000cc2b78f9c6349400cc2b78f9c660166600330c4ab771980455800d4b138d9c6601156002b78f9c6600b002db45cc2e3ade3e71980700000d3f1471980455400d3e3e719804542d600330aeab771980149800d06b78f9c6601156d5b30ade3e80dc6601c00cc2b78f9c6601086
  | 6, 1, 7 => 0xcc2b78f9c65e5152c1c00cc2b78f9f16011560033fade3e719803fd800d2f30bfe3e60115600330ade3e719803d1800cc23e841c653c2d600330ade3e71915225800cc2b78fa0b71980600330b8e3e719803cdb30ade768f9c66007d700330b92b78f9c6601800cc2f58f9c6590cf600330addc623852111800cc2e38f9c66002d6cc2b78f9c6600fa2e5c00cc2b79623e719806
  | 6, 1, 8 => 0x330bf2f2ade3e455800cc2e3addc660052600330ade3e601361d1800cc2d7addc660052600330c12b78f9c6601b30ade3e71980454ae7d0b30ade768f9c6601c00cc2b7931c64548a600330ade94a123e455800d3eb77198045452600356d4b1471980455800cc2b78f98845474600330ade3e71980189800cc2b78f9c6640cf600330ade618f9c6601b30ade3e80dc66005c7
  | 6, 1, 9 => 0x330addc660052109800cc23e600740b422600330ade107194f149800cc2b78f9c668980600330b76b78f9c6601800cc1c6600b01482d600330ade3e7198016d800cc2e397a3e71980600330adea68f9c6601800cc2ff8f9c360115600330c863e719800b5800cc2f2ade3e718f8600330ade8d719532c1800cc2988f9804542d600330ade5a71980455800cc2b78f9c6600b66
  | 6, 1, 10 => 0x330ade9860115149800ade3e6011e1d00b600330ade3e7194f0b5800cc2b7a8e948f9806d5b4ccc2ff8f980455f30ade3e719802c044700330ade3e719a8455800cc2b78f9c66003b600330ade758f9c6601800d4ab771980454546003308f9c6600660b5b30bf2b78f980454b0700330ade3e7194f149800d3f30c51c6601156002b78f9c6600ff2ad800cc2bfade3e601156
  | 6, 1, 11 => 0x330c865e8f9c6601800cc2b9ade3e719806d1f30ade3e718cf2c1c00cc2b7741804544a600330ade3e718e4239800cc2b78f9d14548e600330ade3e7194f3cd800cc3137198045452600330adeac8f9c653db30ade9971980454b0700330b3ab78f9c6239800cc2fface3e60115600330c86b771980149800cc2b798a3e7188e6002b78f9c63fc8e02d800ae23e719804540a6
  | 6, 1, 12 => 0x330ade3e83dc6601800cc2b78f9bf60108600330ade3e7199833d800cc2b78f9c6600856cc31aade768f9c6601c00cc2b78fa2a71980600330ade3e7194f33d800ade3e719804380b600330ade3e7199e239b30ade768f9c660051700330ade458f9801d1800cc2b78f9c6600e0600330addc660066149b56d4b30c51c6601157cc2d8ade3e71980071c00d1eb78f9c65d9156
  | 6, 1, 13 => 0x330ade76600e71d1800cc2b78f9c66bcc66d4b30ade3e7193b33dc00cc2b78f9801d06e600000cc2b78f94f1d1730adeaf9aa3e719807cc2f2ade3e719152c1c00ade3e80dc66000b600330ade598f9c64ed800cc2b7719801484d600330adeae8f93b455800d32b78fa276f115600330c7ab78f9c6601800cc2b79823e71980600330b62b78f9c6601800d5ed7ade3e719806
  | 6, 1, 14 => 0xcc2b78f9c6601112c1c00d5aaf8f9c64548e6002af8f9c660115001800cc2fe8fa04719806d5b30bfe3e7198033dc00cc2f58f9c6590fa600330ade3e89dc633db30b22b78f9c6600cf7cc2b78f9c6601151f5c00ade3e7198042c0b600330ade3e7191505d800cc2b78f9c6600b0600330bd5c659115149800cc2b78f9c669c8e600330ade3e71980081800ade598f9c66000b6
  | 6, 1, 15 => 0x330ade3e7198050d800ade3e841c62380b6003308f9c6601151c1800cc2b78f9c6600186cc2b7a123e719152c1c00cc2b7961c660115600330ade3e718cf281800ade3e71976454046002b78f9c6600d302d800cc2b78f9c66588e6002b79c23e7198002d800cc2c8ade3e600746cc2b78f9c6601364c9f30c1effade3e71980700330ade3e769c6601800cc23e7198032c2d6
  | 6, 2, 0 => 0x347cc2ceade3e719800ade768f9c62380b6cc2b7a2a3e719152c1c00cc2ce8f9c660164600330ade3e719a0455800d1eb78f9bf5d915600330ade3e71980335800cc2b79c1c6600e66cc2ffade598f9c6601f30ade3e719804c88e7003308f9c653d150b5800cc2b78f9dc7188e600330ade3e811801d1800cc2b77198032c52600000cc2b78f9e64ed400cc23e719804540f6
  | 6, 2, 1 => 0x330c1eb78f9c6601b30ade3e7193b33cb0700330addc653d15149800cc2f7ade3e71980600330ade3e6012d1d1800d32b78f9bc5e5156cc30eade3e719802c1c00cc2b78fa07600da6003308f9c66005c0b5800cc2b78f9e071980600347cc2b78f9c6391800cc2b78f9c63fc8e600330ada3e71980455800cc2b78f98047874600330bd2e38f9c6601800cc2b78f9c64548d6
  | 6, 2, 2 => 0x3308fa07719800b5b30bfe3e6dd80454b0700330ade3e601081d1800cc23e729c66002d600330ade3e71980439800cc2b78f9c660169600330ade3e71980045800cc23e719803bc2d60034ccc2b7a6580455800cc2b7a6db2600b0600330ade948f98033d800cc23e71983454246cc31aade3e71980455c00cc23e89dc64542d600330ade3e8a53b33d800cc2b7a423e719806
  | 6, 2, 3 => 0x330ade598f9c6601800cc2b78f9c660030600330ade2771915149800cc2b79da3e71974600330b8e3e600740b5800cc2b78fa03719806cc2b79da3e719802adc00cc2b7999c6600ff600330c36b78f9c6601800cc2b77198017052600353ade6a8f9c6601800cc312add80454746002b78f9802c07402d800cc2b78f9c65e4cf600330ade3e6fd802c1b30b5eb78f9c66c9807
  | 6, 2, 4 => 0x330ade0771980149800addc6600521100b6cc2b78f9c662980455f30c52b78f9e67198070034cade996f180455800cc2b78f9c66010b6cc31ac52b78f9c6601c00cc2b78f9c660069600330ade3e6013e455800cc2b7719803bc5260033fade3e600ff1d1800cc2b78f9c633c7d600330ade3e719805a1800cc23e718cf2382d600330b8e3e600f31d1b30ade3e719804d48c7
  | 6, 2, 5 => 0x330ade3e75dc6601800cc2b79c23e71980600330ade3e71981455b4ccc2b79aa3e71980700342cc2b78f9c633d800cc32fade3e71980600330ade3e600b61d1800cc2e3add801d052600330ade3e7198043d800cc2b78f9c661d15600330bf2b78f98033d800cc2fdade3e60115600330ade648f9c6601b42cc2b7a6e3e601157cc2b78f9ec719802c1c00cc2b79023e719806
  | 6, 2, 6 => 0x3308fa294ed150b5800cc2f5a063e71915600000cc2b78f9c6589400cc2b78f9c660087600330ade997198033d800cc2b78f9c6600e3600330ade3e841c6239b30c3b07ade3e71980700330ad63e71980455800cc2b78f9c653c8e600330c4ae3addc6601b30ade3e7198045480700330addc633c8e149800cc2b78f9c6600d3600330ade3e785c6601800d5aaf8f9c6600ff6
  | 6, 2, 7 => 0x347ade3e71915245800cc23e7196445416600330b8ec88f9c6601800cc2b78f9c653ce7600330c3aff8f9b7601800cc3148c1c64548e600349ade3e71980455800cc2948f9804542d600330ade3e600740ed800cc2b78f9c66ad80600330ade3e71915125800cc2b78f9ef71980600330ade3e795c6601800cc2b78f9c66014c600330ade3e71980419800cc23e600741982d6
  | 6, 2, 8 => 0x330add801d066149800cc2b78f9c645438600330ade294ed15149800cc2b78f9c660046600330ade3e79dc653d800cc2b78f9fd71980600347ade3e5d9151d1800cc2b78fa107197a600330ade748f9c6601800ade3e719152380b6003308f9c65e5150b5800cc23e719803182d600330addc650115149800cc31498a307198060033eade3e719803fd800ade3e719af33c0b6
  | 6, 2, 9 => 0x330addc6600d5149800cc2d8ade3e60074600330b363e719803fd800ade3e719803900b6002ceade3e7198002d800cc2b7a518045452600330c523b71980455800cc2b78f9c64548f600330ade3e7193b391800ade628f9c66000b600330ade3e7195a239b30adeac8f9c6600b0700330bfa3e719802c1800cc2b79da3e7188e600330bcab78f9c633d800cc2ceade3e7193b6
  | 6, 2, 10 => 0x330ade3e719804d5800cc2b78f9c65a88e6002b78f9c660115009800cc2b78f9c6600a560033cade3e71980455800cc31dade3e7198060033fade6a8f9c6601800cc2fc8f9804542d6002b78f9c66798002d800d12b78f9c660115600330addc65e515149800cc2b77198031852600330ade3e718a0239b30ade3e7198033cb07cc2b7949c660115291f30ade3e71980454aa7
  | 6, 2, 11 => 0x330add8050515149800cc2fcadd8045452600330ade3e719803dd800cc2b78f9fc719806002b78f9c669d8002d800d1f308f9c633c2d600330a65c6601150b5800cc2b7a123e718cf600356abe3e841c6601800d1ee3ade3e7197660033071915238520b5800cc2b78f9802c074600330ade3e71980499800cc23e719801102d600330ade3e71974455800cc2b78f9bf454cf6
  | 6, 2, 12 => 0x2b78f9c66598002d800d1f30ade3e7194f600356abe768f9c6601800cc2b78fa294549e600347cc2b7718cf149800cc2f28f9c64542d600330ade3e71980181800cc2b7a35c64549a60034fade3e719802c1800cc314ade3e71974600330ade8a8f9c633d800cc2b78f9c6638b0600330addc660052111800cc2b7a35c667953600330ade3e7a1c6601800cc2b78f9e64eccf6
  | 6, 2, 13 => 0x330ade3e625151a9800cc2b78fa27811c6600330ade3e71980559800cc2b7961c660176600330b8e3e719a3601800cc2b78f9c6600ec60034cade3e601151dd800cc2e38f9c6600bb6002b78f9c633c0b01db30ade4e8f9c6601157ce330ade3e71980455c00d3730ade3e7194f6cc2e3ade3e719801f5c00ade3e7191e3480b6003308f9c64d88e0b5800cc2ce8f9c6600ca6
  | 6, 2, 14 => 0x330c3ab78f9b9601800cc2deade3e71980600330bfe3e6dd8033d800cc2b77193623852600330c5230719803fd800cc2b78f9c66bccf600330ade3e719805c5800cc2f2addc6454526d1b30ade768f9c6601c00d4ab7a2a3671915600330ade3e3fc8e1d1800cc31bade3e719806d0b30b8eb78f9c6601c00cc2b78f9c6631806003308f9c6601110b5800ade3e771c66000b6
  | 6, 2, 15 => 0x330ade3e6010e1d1800cc2b798a3e719806002b78f9c6600ff02d800cc2b78f9c65c8cf600340ade3e71980455800cc23e6dd8045413600330c4e3e719802c1800cc2b78fa1036c8e600347cc2b78f9c656980000352c4dc660115500330a123e719150b5800d5b118f9c660115600330ade3e71980085800ade3e719803fc05600330ade988f9802c1800cc2b78f9c64548e6
  | 6, 3, 0 => 0x330b36b78f9c6601800cc2b78f9c640c8e600330ade3e7197a455800cc2b78fa0271980600330c52b79c1c6601b30ade3e719803e8b07cc2b79da52719802c1c00cc2b78f9c65f915600330ade3e71980101800cc2b77198044452600330ade3e71980391b30ade978f9c6600ff700330ade3e74580455800cc2b78f9c669180600330b3ab78f9c6601800cc2b78f9c6600b46
  | 6, 3, 1 => 0x330ade3e6010b1d1800cc2b78f9c260115600352cc2b78f9c653d800cc2b7ab23e71962600330ade3e805c6601800cc2b78f9c6600af600330a2a3e719150b5800cc2b79663e60074600330ade3e719802a1800cc2b7a11c6454526cc2b78f9c6600ff231c00cc2b7999c660115600330ade3e7199e601800d1f30ade3e7196a600330b2eb78f9c6601800cc2b78fa03600746
  | 6, 3, 2 => 0x330ade3e61d151d1800cc2b78f9c669d806cc2b78f9c6601362c1c00cc2b78f9c6600c0600352cc2b7a6180455800cc23e7193b33c2d600347ade3e7197632d80000356c49c660115500330ade3e71980179800cc2b79c63e71980600330ade3e895c6601b30c6ae3ade3e71980700330c3a3e719800b5800cc2b7a35c654cff600330bd63e719642c1800ade3e7198046c0b6
  | 6, 3, 3 => 0x330ade3e719800ad800cc2b78fa1023874600330addc66005210d800cc2b7a963e719806003308f9c6601210b5800cc2b78f9de71980600330ade3e7198006d800cc2b7a29c645452600330ade708f9801d1800cc2b78f9c66003a600352cc31371980455800cc2c6ade3e7198060023e7198033c2d02d800cc1c6600ff1482d6cc2b78f9c6600ff015f30ade3e719804543d7
  | 6, 3, 4 => 0x330ade3e7191e349800addc6600cf1480b600330ade3e7188e089800cc2b78f9c665980600330ade9b6c915239b30c871aade3e71980700330ade3e7194f4ed800cc2b77193b33c52600330ade6a8f9c6239800cc2b78f9e67188e600330c3ab771980149800d32b78f9bc600cf600330c5230841c6601800cc2b7a3e3e71980600330ade3e7e9c6239800d5aaf8f9c6601156
  | 6, 3, 5 => 0xcc2b78fa1071980231c00cc2b78f9c66001e6003308f9ec719800b5800cc2b78f9dc71980600330ade768f88e1d1800d5b30c49c6601156003148c1c66011502d800cc2ff6dd8045452600330ade3e719b753d800ade3e4548e1d00b600330ade3e6fd15239800cc2b78f9c6600f1600330ade3e718cf01d800ade3e841c66000b60033fb5eb78f9c6601800ade3e7198053c0b6
  | 6, 3, 6 => 0x330ade99811c6601800ade3e719805680b6cc2b79d9c6600e72c1c00cc2b7a3610719536002b79da3e7198002d800cc2b78f9c6600a1600330ade3e7194f2c1800cc30fade3e71915600330b363e71980455800cc2b78f9c65693b6003308f9c6600e80b5800cc2b7aae3e71980600330ade587198032d800cc2b795e3e71980600330c52768c1c6601b39cc2b78f9c6600cf7
  | 6, 3, 7 => 0xcc2b79da3e71980231c00cc2b78fa0a719806ccf30ade768f9c6601c00cc2b78f9c66010d600330b7eb78f9c6239800ade3e719802800b6002e3ade3e7188e02d800ade3e6f18045403600330ade3e719803d5800cc2b79ae3e7188e600330addec71980149800cc210719801482d6cc2b78fa1071980015c00d4ab78d9c6600cf600330ade3c71980455800cc2b78f9c6600ff6
  | 6, 3, 8 => 0x330ade8d9d9c654d800cc2b78f9c66011b6003308f9c6600f306980071980454520b40b600330ab23e719800b5800cc2b78fa27718b06002b78d9c660115005800cc2b78f9c633c9e600330ade3e7199d601800cc23e719800b41a6002b78f9c66016a02d800ade8d719534540b600330adea18f9c6601800cc2b7a6e3e7194f60034c8f9bc601150b5800cc2b78f9c65a93b6
  | 6, 3, 9 => 0xcc2b78f9c6601152ddc00cc2b7719801481a600330b8eb78f9c65d1800cc2fe8f9c64548e6cc2b78fa04719802c1c00d32b76f18045452600337cc2b78f9c633db30bfeb7a6e3e600ff7003308f9c6600cf0b5800cc2b78f9c66009b600330ade3e719801c5800cc2b78f9e9719806003309d9c6600520b5b30ade768f9c660005700330c4afcadd80455800cc2b760074148446
  | 6, 3, 10 => 0x330addc6600cf149800cc2b79963e719806cc2b78f9c66011e2c1c00cc2b78f9c6530ff6002b78f9c6600d202d800cc2ffade3e81d806cc2d7ade3e8d9c6601c00cc2b7a223e71980600330ade3e7194f36db30ade6b8f9c66003d700347cc2b78f9e6719800cc2b78f9c6600eb600330ade3e719800fd800cc2b7ab1c660052600330ade3e719800f1800cc2f58f9c6454966
  | 6, 3, 11 => 0x330ade3e4548e1d1800cc23e7198048c22600330ade708d9c6601800cc2b7a6db2600ff6cc2b79423e71980455c00cc2b78f9af33c74600330ade6c8f9c6601800cc2b79263e719156d4b30ade9b719803fdc00cc2b78fa10719806d5b30ade3e799c6601c00cc2b78f9c62ac8e6003528d9c6601150b5800cc2b7a2a3e718ed600330afab78f9c6601800cc2b78f9c66014f6
  | 6, 3, 12 => 0xcc2b78f9c6601082c1c00cc2b78f9ce71980600330ade3e8a53b2c1800cc2b78fa2b71980600330b3ab78f9801d1800cdab78f98045472600330ade3e80dc653d800cc2b798a3e600746002b78f9803fc7402d800cc2b78f9bf600ff600330ade3e7199a601800cc2b78f9c6600b3600330c523071980455800cc2b7a823e71980600330c4af2addc6455800cc321ade3e719746
  | 6, 3, 13 => 0x330ade3e7199c601800cc2b78fa2071915600330ade3e679801d1800cc2b78f9c66015a600330ade768f9c6601800d5a3e719804542f6002b78fa10600db02db30beeb78f9c6600ff7cc2b78f9c662d80455c00cc2b7aa23e71980600330ade948f9802c1800cc31cade3e719806d4b42ade3e71980455f30c4ab771980454b07002b78f9c66011502d800cc2b78f980390746
  | 6, 3, 14 => 0x334addc660115145800cc2b78f9c653c74600330b5eb78f9c6239b30ade3e719804548c700330ade3e719a133db3fade3e719803fcb0700330ade3e719792c1800d3eb78f9c64548e600330addc660101149b30adeaca963e71980700330addc660127149b30b8e3e719803ccb070034dade3e80dc6601800ade3e719804740b600330ade3e7e1c6601800ade3e8c5c6601156
  | 6, 3, 15 => 0x330ade8d71953455800cc2b78f9a760074600330c26b78f9c6601800cc23e718b02382d600348cc2b78f9c633d800cc2b78f9c660086600330addcf71980455800d4ab78edc66011560033094a3e719800b5800d3eb798a3e71980600330ade3e719802b9800cc2fcb62b78f980600330adeaa8f9c6601800cc2b78f93b45458600330ade3e71980281800cc2e3ade3e7188e6
  | 6, 4, 0 => 0x330ade5271980149800cc321ade3e7188e6003308f9c6600fa0b5800cc2b7a6e106c980600330ade3e8993b455800cc2b7a623e4548e6003308f9c6601220b5800d5aaf8f980454746ade3e719803fcb02adc00cc2fcade3e600b0600330ade7b71980455800cc1c6601151482d6cc2b78f9c660115015c00cc2b78f9c660117600330bfeb78f979455800cc2b78f9c66016a6
  | 6, 4, 1 => 0x330ade4d8f9c6601800cc2fe8f9c6600ff6d1eb78f9c65d9152c1c00ade3e7e9c66000b600330ade3e799c64ed800cc2b7a363971915600330ade3e7188e199800ade3e841801d00b600330ade3e841bf601800cc2b78f9df71980600330ade99719802c1800cc2b78f9c66b8cb600330ade3e659801d1800cc2b7718b023852600330c4e3e71915239800cc2f5aca3e719156
  | 6, 4, 2 => 0x330ade3e831c6601800cc23e719804d82d6002b78f9c66002202d800cc2b7719803e8526cc2b78f9c6601151f1c00cc2b78f9dc60074600330ade3e71980349800cc2f98f9c6601156002b7a6db26011502d800cc2b78f9c64d08e6002b79aa3e7198002db42cc2f5ade3e719157002b78f9e67198002d800cc2b78f9c660064600330ade7671999601800cc2f2b62b78f9c66
  | 6, 4, 3 => 0x330b16b78f9c6601800ade768f9801d00b600330ade768f9bf601800cc2b7719804542a600330ade3e719a933db30ade3e719804541c700330bcab78f9c62c1800d5ae3abe3e719806003308f9c6600dc0b5800cc2f0ade3e71980600356b5eb78f9c6601800ade3e6fd804540b600330ade698f9c6601b30b62b78f9c6600b07003308f9c6600d40b5800cc2b7a6e766c9806
  | 6, 4, 4 => 0x330ade3e8418036d800cc2ff8f98045479600330ade3e761c6601b30ade3e7198045482700330ade3e600f51d18008f9c66011e0b40b600330ade9b601151ed800cc2b78f9c660115600330addc660136149800d32b78fa046f180600330ade48601151b1800cc2b78fa076f1806003308f9c660115051800cc2b78f9803fc74600330ade3e84180309800cc2b78fa1f719806
  | 6, 4, 5 => 0x347bc6b78f9c6455800cc2b7a123e718b0600000cc2b7961c6601400cc2cd8f9c6601766002b79ae3e7198002db30bfeb79aa3e71980700330ade3e7adc6601b52cc2b78fa0371980700330ade3e7197942d800cc2b79d9c6600bf600330ade3e71980475800cc1c6600520b422600330ade3e795803fd800cc2b78f9ea71980600330ade3e8c1c653d800cc2b7a0e3e719156
  | 6, 4, 6 => 0x3308f98033c740b5800cc2fe8fa1071980600330bd63e719a7591800cc2b78f9801d0716d1730ade8d8f9c6455c00cc2b78f98045415600330ade768cdc6601800cc2b7a023e71980600330ade6d8f9c6601800addc66011e1480b600330ade3e718cb239800d3eb78f9c6600ff600330ade3e7198040d800b7eb78f9c66000b6cc328ade3e7198033df30ade3e718cf2c0a07
  | 6, 4, 7 => 0x330ade988f9803fdb30ade3e7198d60115700330b0e3e7191522d800bfa3e719804540b600330ade3e841c65c5800cc2b7a2a3e718b0600330ade3e71980375800cc2b78f9c64f515600330ade418f9c6601b31cc2e3ade3e71980700330ade3e71980115800cc2e3ac63e719806003309d9c6600e70b5800d3eb78f9c66010d600330adea78f9c6601800003308f9c653c2d5
  | 6, 4, 8 => 0x330c6ab78f9c6601800cc2c88f9c66001a600330ade3e7e9c6601800cc2c88f9c66002d600330c4e3e719803fd800cc2fe9da3e71980600330ade3e7194c455800cc2b78fa1060074600000cc2b77194f149400cc2b78f9bc5e515600330ade5971980325800cc2b78f9c65914f600330afab78f9801d1800cc2b78f98053c74600330add8033c74149800cc2b78f9c6601126
  | 6, 4, 9 => 0x330ade3e71980555800cc2ffade3e4eccf600330bfe3e6dd802c1800ade3e719802ac0b600330ade8571980455b30ade3e71980438b0700330ade3e71980089800cc2b78f9c62385c6003308f9c6601000b5800cc2b7a6db260115600330c5230601151d1800cc2b79aa3e71980600330ade3e799c6601800cc2f6ade3e71980600330adeac79dc6601800cc312addc6600cf6
  | 6, 4, 10 => 0x33aade3e719803fd800cc2f58f9c6590ff6cc314ade3e7193b33df30ade598f9c6600b0700330ade3e71964569800cc2b78f9805687460034fade3e841c6601800cc2b79da3e60074600330ade3e718ef239800cc2c8addc660052600330ade3e719802c9b30ade3e80dc6600b0700330ade3e71980409800ade3e601151d00b600330ade3e6fd80455800cc23e811c66002d6
  | 6, 4, 11 => 0x330ade3e6016a1d1800cc2b7a355345474600330ade8d9c1c6601800cc314b8e3071980600330ade0471980149800cc2b78f98028074600330b8eb78f88e1d1b30ade3e7198042cb07003308f9c66011e0b5800cc2b78f9c662980600330ade3e799804ed800d3f148c1c6601156d4b30ade9b6013b455c00cc2b78fa106d180600330ade3e81dc6239800cc2b78f9c6454486
  | 6, 4, 12 => 0x330ade3e71980565800cc2dfabe3e71980600330ade3e819c6601800d3eb79da3e71980600347cc2b78f9c632d800b8eb78f9c66000b600330ade3e815c6601800cc180454741482d600330ade3e71980201800cc2b793e3e719806002d7ade3e7198002d800cc2b79ae3e719806cc2b79c23e719802c1f4acc2b79da3e71980700330ade3e841c6615800d0ab78f9c65d9156
  | 6, 4, 13 => 0x347ade3e7197633d800cc3138fa1071980600330ade3e7198017d800ade3e841c653c0b600330c49c6601150b58008f9c6600b00b40b600330c82b78f9c6601800cc2b78fa2260115600330addc66011e149800cc2b7a6dc1601156003308f9c6601080b5800cc2b78f9c66594f600330ade478f980455800cc2b78f9c665180600330ade988fa10601800cc2dfade3e719806
  | 6, 4, 14 => 0x356cc2ce8f9c6601800cc2b7a6e3e719626002b7a623e6011502db30ade6a8f9c66f18070033f8f9c6600ff0b5800d32b78f9bc600b0600330ade3e23874199b30ade3e811c66005e700330ade3e719802c5b30b8eb78f9c66008c7cc2e3b223e719802c1f4fcc2b78fa1071980700330c87148c1c6601800cc30aade3e71980600330ade3e71980195800cc2cd8f9c6600cb6
  | 6, 4, 15 => 0x330ade3e8a53b391b30b8eb78f9c660005700330bfa3e71980455800cc2b7a62768f9806002b7719802c05202d800c4e3e719804540b600330ade3e719973fd800cc2e3ade8d71953600330ade3e719800a1800cc2b78f9c660050600330addc660108149800cc2b7aa2988f980600330addc654d150d9800cc2b78f9801d064600321ade3e7198002d800cc2b7a523e4548e6
  | 6, 5, 0 => 0x33faddc6600ff149b4fcc2b79da3e71980700330addc6600f4149b30ade3e7198033c7d700330ade3e7e5c6601800cc2e3719803cc52600330ade3e7194f3fd800cc2b7949c6600a4600330bd63e841c6591800cc2b78f9c6600816002b78f9c66006602d800cc3139da3e71980600330ade3e718c6239800cc23e719802d82d600330b8dc6600520b5800cc2b7a52628f9806
  | 6, 5, 1 => 0x330ade587198033d800cc2b78f9c6570cf600347cc2b78f9c63bd800bd63e719644540b600330ade3e7197c455800ade3e71980478ff600330addc6600b6149800cc2b78f98045474600330ade3e719800c5800cc2b78f9c66012b600000cc2b78f9c65d140000330ade3e6fccf5003308f9c66003b0b5800cc2b78f9c6600ab600330ade3e839c6601800cc2b78f9c65c5156
  | 6, 5, 2 => 0x330ade3e79580455800cc2b78fa106f9806cd730ade3e841c6601c00cc2b78f9c623844600330ade3e7998036db56cc2ff8f9c6600ff700330ade3e71980589800d1e3e719764542d600330ade3e89dc63fd800cc2f59da3e71964600352ade36719802c1800cc2dcade3e719806cc2c8ade3e719803fdc00cc2baade3e71980600330bf2b78f915239800cc2fe8f9804ed156
  | 6, 5, 3 => 0x330ade597198054d800cc2b78fa296593b60034fade3e71980455800cc2b78f9c66c94f600330ade3e7198e455800cc2d88f9c66002d6d5b30ade3e81dc6601f30ade768f9c66002c700330ade3e6f13b33d800cc2b78fa107189b600330ade3e819bf601800cc2b7a65c64548e600330addc6600520ed800cc2b78f9c653c9b600330ade518f9c6601800cca3e719804542c6
  | 6, 5, 4 => 0x330ade3e71980109800cc2d8addc660052600330aeeb771980455800cc2b78f9fe600ff600330ade3e601151d5800cc2b78fa107194f600330ade3e71980359800cc23e719802c02d6002b78f9c6600cb02d800cc2f5b7e3e71980600330b8eb78f9c6601800cc23e719800b420600330ade4e8f9c6601800cc2b78f9c64eccb600330b5eb78f9c6601800d1eb771976454526
  | 6, 5, 5 => 0x330ade3e7198028d800cc321ade3e71980600330ade988f980455800cc2b78f9fa60074600330ade9b8d580455800cc2b78f9c66558060034cade3e6f18042db30ade3e719af33cb0700330ade3e71980261800cc2b78f9c645425600330ade3e71985455800cc23e719804544f600330ade3e8b9c653d800cc314b7e3e71980600330ade3e7198933d800ade3e719804680b6
  | 6, 5, 6 => 0x330ade3e89e10719800cc2b7a523e600ff6cc2ceade3e719802c1c00cc2b78f9f571980600330ade3e60074089b30ade628f9c6600b0700347cc2b78f9c6319800cc2b78f9c64448e600330addc6600b0149800cc2b78fa294ecff600330b9ab78f9c6239800cc3138f9c660115600356bf2af8f980455800ade3e7194f4540b600330ade6a8f9801d1800cc2b78f9e6600746
  | 6, 5, 7 => 0x330ade3e719803b9800cc2b78f9c65e4ff600330adeaf8f9c653db56cc2b78f9c65e515700330ade3e719804d1b30ade3e719804c915700330ade3e601021d1b30b223e71980454a7700352ade3671980439800cc2b78f9c6600e2600330ade3e71980561b30c92b78f9c6601157cc2b78f9c6600e42c1c00cc2b78f9c660066600330ade768f9c653d800cc300ade3e719806
  | 6, 5, 8 => 0x330bb2b78f9c6601800cc23e718ff2382d600330bd63e71964455800cc2b78fa297194f600330ade3e7194f515800cc2b78fa1077180600330ade3e7193b3bd800ade3e89dc64540b6cc2ceade9b8f9c6601c00d1eb78fa26719156cff39ade3e71980455c00cc2b78f9c66004d600330ade8498a3e719800ade3e719801700b6002b78fdc660115025b30ade3e7199e600b07
  | 6, 5, 9 => 0x3308f9c66010e0b5b4acc2b7a6e3e60115700330ade6b8f9801d1800cc2fcade3e600ff6002b78fa077198002d800d5af2abe3e719156cc2d7ade3e719bc601c00cc2b798e3e719806cc2b78f9c669d802c1c00cc2b78f9c66003d600330b8eb7a6db2601b30ade3e719804d87d7cc2b78fa3080dc6601c00cc315ade3e71980600330ade768fa27719800ade3e719803bc0b6
  | 6, 5, 10 => 0xcc2b78f9c6600ff161c00cc2b78f9801d065600330ade3e84190601800cc2b7a65c6600ff600330ade3e71980451800cc2b76c98045432600330adead8f9c6455800ade3e718cf2380b600330addc63fc8e149800cc2e2ade3e719806ce6b78f9c6601152adc00cc2b7949c66003b600330b7eb78f9801d1800cc30eade3e7188e6002e3ade3e6007402d800cc2e3ade3e6fd806
  | 6, 5, 11 => 0xcc2b7a969b8f9c6601c00cc2b771980438526003308f9804f9150b5800cc2b78f9c64549b600330ade3e7198032d800cc2b7a523e84180600330bfe3e6dd15239800cc2598f9c66002d600330ade3e71980425800cc2b78f9c660023600330ade3e8a6104ed800cc2b7a35c654cef6cc2b78f9c6659802c1c00cc2c9ade3e71980600356abe3e71980445800cc23e80dc66002d6
  | 6, 5, 12 => 0x330ade3e719ae33d800cc2b78f9c665d15600330ade0371980149800cc2b77198445447600330ade3e841c65e5800cc2b78f9c664d80600330bfa3e601151d1800cc2b78f9c66011a600330c52948c180455800cc23e72dc660115600330ade3e7198044d800cc2b78fa16719156003308f9c66010b0b5800cc2e78f9c66011560034fc523e71980455800cc2b78f9c6600cc6
  | 6, 5, 13 => 0x330b66b78f9c6601800cc2b7a52768f980600330addc66010b149800cc2b78f9c64ecc6600330ade3e7b1c6239800cc2b78f9c653d156003308fa107188e0b5800cc2b79da3e8a53b600000cc2cd8f9c6601400ade3e719153480b6002b7a523e6011502d800cc2708f9c66002d600330ade5971980149800ade3e600741980b600330bcab78f9c63fd800ade3e8a53b4540b6
  | 6, 5, 14 => 0x330c4e6b8f9c6601800cc321ade33719806cc2b78f9c6600ef2f5c00cc2b79da3e71979600330ade3e7198037db30b5eb78f9c66001a700330bf2b78fa10601800cc2b7a626b8f980600330ade3e6012e199800d3f14addc6601156002b78f9c65e51502d800cc2b78f9802ac746002b78f9c6600c602d800cc2b78fa1053cdb6003308f9cc60115099b30ade3e719803fcb07
  | 6, 5, 15 => 0x3309da3e7188e0b5800cc2b78fa2771915600330ade99841c6601800cc2b7a023e7194f600330ade798f9c6239800cc2e38f9c660022600330ade107188e149800cc2b7a123e718ff600330bfae38f9c6601800cc2b78f9c66005c60023e719152382d02d800cc2b78f9c6600ce600330ade468f980455800cc2f5ade3e7194f600330ade7071980149b42cc2b7a363e719157
  | 6, 6, 0 => 0x330bceb78f9c6455800cc2b77198039c3b600330b8eb78f9c65c5800cc2b78fa1960115600330ade3e7188e069800cc2b78f9ca719806cc2b78f9c6601152a5c00cc2b78f9c66003960034cade3e6f115239800cc2b78f9c6600ef6002fcade3e6011502d800cc2b78f9c64d8cf600330ade3e7198e2ad800cc2b78fa2d71980600330c52b78f9c653db30ade6a8f9c66008e7
  | 6, 6, 1 => 0x330ade3e71980431800cc2e3ade3e600746002b7a65c66011502d800cc2b7a2a3e718ff600352c46b771980455800cc2d7ade3e600746002b7719152385202d800cc2b7ab23e7188e6d4730ade3e71980455c00cc2b78fa0771980600330bf2b79da3e601800ade3e719801100b60034ccc2b78f9c653d800d3eb78f980454746cc2b78f9c660115299c00cc2b78f9c6600fe6
  | 6, 6, 2 => 0x330ade3e8414f1d1800cc2b78f9c633c8e600330ade3e600d61d1800cc23e600b01d02d600330ade999d9c6601800cc308ade3e71980600330ade3e86980455800ade3e845c66000b600330bcab78fa10719800d1eb78f9c633c0b600330ade767188e149800cc2b78f9c560115600356ad23e71980455800cc2b78f9c6601676cc2b78fa0771980175c00d1eb78f9c65d9086
  | 6, 6, 3 => 0x330adeaaa65c6601800cc312b62b7719806cc2b78fa10719802c1c00cc2b79423e71980600330ade6e8f9c6601800cc2b7a923e719806cc2b78f9c66014f2c1c00cc2b78f9fe60115600330ade3e799c653d800cc2b78f9c660067600330ade3e7192f239800cc2b78f98933c746d5b30bfe3e6013b455f56cc2b78f9c64eccf700330ade3e89d3b455800cc2b78f9e5601766
  | 6, 6, 4 => 0x330addc660126149800cc2b78f9c66009f60034fb8eb78f9c6601800cc1c6600521102d600330ade3e835c6601800cc2b78f9dc600a2600330c4e3e601151d1800cc2ff8f9b7600ff6cc3148c1c6601152c1f30ade3e719804547f700330c86b78f9801d1800bcab78f9c64540b6d2b30b8eb78f9c6601c00cc2b7a123e718eb600330bd6b78f9c65a9800cc2b78f9c6600126
  | 6, 6, 5 => 0x330ade3e8a210601800cc2d2ade3e71980600330c4ab7719802c1800cc2b78f9801d066600330ade3e71980031800cc2b7a123e841c6600330ade3e8a53b455800cc325ade3e60115600330bcab79da3e719800d4ab78d9c64548e60033090dc6601150a5800cc2b78f9c660119600330add802c074149800cc2b78f9c6600e1600330ade3e71940455800ade3e719362380b6
  | 6, 6, 6 => 0x330ade3e8a13b455800cc2b78fa276fd15600330ade3e7198031d800cc2b78f9c65e515600330ade3e71980319800cc2b78fa077194c6cc2b78f9c66015a2c1f30ade768f9c6600b0700330ade3e71980355800cc2b7a463e7195a6002b78f9c66011102d800cc314a123071915600330ade3e719803a5800cc2b78f9c6454d2600330ade3e7198b601800cc2b7a523e601156
  | 6, 6, 7 => 0x330ade3e75515221b30ade3e719805a8b0700330ade3e71980075800cc23e719800b4216002b79de3e7198002d800cc30cade3e71980600356abe3e7198033d800cc23e719152382d600330ade849da3e719800cc313b8e3e719806003308f9c66bccf0b5800cc2b7a2a3e841c6600330b8eb7a623e601800cc2f58f96445474600330ade3e601150d5800ade848f9c64540b6
  | 6, 6, 8 => 0x330addc66bccf149800cc2ce8f9c6600f3600330ade3e8a5bf455800cc2b78f9c6600f86002b7a2a3e7191502d800cc23e719803902d600330ade3e60141455800cc2fcade3e60115600330ade9b8fa07601800cc2ce8f9c66002d6cc307ade3e841c6601c00cc2b794a3e7188e6cc2b78f9c6600ff1f9c00cc2628f9c66002d60023e719803fc2d02d800d5afb8f9c6601156
  | 6, 6, 9 => 0x2b78f9c64eccf02d800cc2f5b8e3e71964600330ade9971980455800c3ab78f9c66000b600330ade3e600db171800cc23e7199e6002d60033fcc2b78f9c653d800cc2ff8fa106dd8060034cade3e6f1803fd800cc2b77191523852600330ade8a9da3e719800cc313a623e60115600352ade6a8f9c6601800cc2b78f9c660044600330b6eb78f9c6601800cc2b78f9c66bd4f6
  | 6, 6, 10 => 0x34cade978f980455800cc2b79763e71980600330ade548f9c6601800cc2cd8f9c6600cf600330ade3e735c6601800cc2b77198039052600330ade3e71932239800cc2ceaddc660052600330ade3e845c6601800cc2b78f9c63e88e600330ade6271980149800addc6600ff1480b600347ade3e719762c1800cc2b78f98032c74600347cc2b78f9c633d800cc2b7a0a3e719806
  | 6, 6, 11 => 0x330ade3e719af569b39cc2b78f9c6600ff700330addc667980149800cc2b79ce3e71980600330b8e3e7d9c6601800cc2b78f9e5600cb600330b32b78f9c6601800cc2b78fa07600db6002b78f9c66091501d800cc2b78f9c760115600330ade3e719802f5800bfe3e6dd804540b600330ade3e7198052d800cc2b79d9c6600446003308f9c669d800b5800cc2b78fa137188e6
  | 6, 6, 12 => 0xd4b30ade6a8f9c6601c00cc2b78f9c66014a6d4b30ade3e799c6601c00cc2b78f9c666d80600330ade597198039db30ade3e799c660062700330bfa3e89dc6455800cc2b7a65804ed15600330ade3e71936239b30ade3e7198042cb3700330ade3e53d151d1800cc23e719800b42b6cc2d7ade3e71980239c00cc2f2ade3e71915600330bfe768f9b7601800cc2b78f9c66001c6
  | 6, 6, 13 => 0xcc2b78f9c6600e4301c00cc2e6ade3e71980600330ade9b8f979455800cc2b78f9c66bd6a600330ade3e71980175b30ade3e8418036cb070023e841c66002d02db30adeaf8fa0371980700330ade538f9c6601800d4ab78d9c6600ff6003308f9c62382d089800cc2b78fa10719626003308f9c6659800b5b30ade3e71980454b0700330addc669d80149800cc2b78fa367194f6
  | 6, 6, 14 => 0x330ade3e7197653db30ade6a8f9c66003b700330ade3e89d151d1800cc2b78f9c633c04600330ade707198039d800ade3e7191e2380b600356abdc660115149800cc2b78f9c66012c6d4330ade3e71980455c00cc2b78f9801d05c6cc2b78f9da71980455f52cc2b78f9bf601157cc2c1ade3e71980455c00cc2b78f9c660111600330ade6f8f9c6601800ade3e7b1c66000b6
  | 6, 6, 15 => 0xd0b30bfeb78f980455c00cfeb78f9c6600b6600330ade768f9c6589800cc2f5ade3e6fd15600330ade3e7993b455800cc2b79de3e719806002b7841c66005202d800cc2c7ade3e71980600330ade3e7d9c653d800cc2e3ade3e7194f60033dade3e719803fd800cc2b77199660052600330ade3e600ef1d1800d32b78fa106f180600330ade848f9c6455800cc23e771c66002d6
  | 6, 7, 0 => 0x330ade8a8f9c6455800cc2b78f9c663ca0600330adddc71980149800d1f30ade3e6fccf600330ade3e71991601800cc2b78f9c6600f96003308f9c6600ff0b5800cc2b78f9c660157600330ade3e74915239800cc2b78f9d471915600330ade3e855c66018009da3e719800b40b600330ade3e725c6601800cc2e1ade3e719806002b78f9c6600d002d800cc2b78fa07600746
  | 6, 7, 1 => 0x330ade3e7193b33d800d1f30ade3e718fa600000cc2b78f9c6531400cc30eade3e71980600330b8eb78fa27719b30ade3e71980454b8700330b7e3e719803c9800cc3148c1c6600cf600330ade76718e7239800adeac8f9c66000b60034cade768f9bc601b39cc2b78fa1071980700330adea38f9c6601800cc2b78f9c660043600330ade3e33c8e1d1800ade3e719800680b6
  | 6, 7, 2 => 0xcc2b78f9c6601152f1f30ade9b6c980454b0700352ade36841c6601b30ade6a8f9c6600b07cc2b78f9e6719802c1c00ade3e7198045456600330ade3e71985171800ade3e7198033c0b60033aade3e7198032d800cc2b7a55c660115600330ade3e841b9601800cc2b7719803fc526cc2b78f9fa719802c1f30c1eb78f9c6601157002b78f9c6600b62ad800ade76719801480b6
  | 6, 7, 3 => 0x330adea98f9c6601800cc31fade3e71980600330c32fe8f9c6601b30ade3e7198033c8c7cc2b78f9bf601152c1f39cc2b79da3e71980700330ade3e71931239800cc2ed8f9c660115600330b22b78f9c6239800cc30abf2b78f980600330bfe3e6dd80455800cc2b78f9c64c08e600330af1c660115139800cc2b78f9c6601216cc2b78f9c6600b0089c00cc31dc4ab7719806
  | 6, 7, 4 => 0x337ade3e71915231800cc2b78fa27718e2600352ade768d9c6601800cc2b7a2e7671980600330ade3e811c6239800cc2b78f97945474600330ade3e600c61d1800cc2b7a35c654ccf600330ade3e71980035800cc2b77198045433600330bb2b78f9c653d800cc2c2ade3e71915600330ade3e601151cd800cc2b78f9803a47460034cade3e80dc6601800cc2b78f980454276
  | 6, 7, 5 => 0x34fade948f980455800d0ab78f9bc60115600330ade3e71980459800cc2b78f9d671980600330bfa9971980455800cc23e4548e1d02d600330ade3e719bf33d800cc2b78f9c660137600330ade3e7b1c6601800cc23e841c66002d6cc2b79da3e719801c9c00cc23e7198053c2d600330b4e3e719803fd800cc1c6600cf1482d6cc2b78f9c6600cf015c00cc2b78f980454346
  | 6, 7, 6 => 0xd1730ade768f9c6601c00cc2b77198053c5260023e719804542d02d800cc2b78f9804544c600330ade3e71962455800cc2b78f9c660061600330b8eb7a523e601b30b7eb78f9c6600b07003308c1c660115039800cc2b7a3a3e719806cc314ade3e80dc6601c00cc2b78f9c6600e8600330bfeb78f9c65c5b30ade6b8f9c6600b0700330b8eb78fa294ed800cc2b78f9c64788e6
  | 6, 7, 7 => 0x330ade3e71908239800cc2b7a6580454746002b794a3e7198002d800cc2b78f9c65b0cf6003308f9c66015a0b5800cc2768f9c66002d600330be2b78f9c65a9800cc2b74548e1d052600330b8eb78f9c65e5800d4b30ade5971980600330ade3e7197f455800d4b138f9c660115600330ade3e71980341800cc2b78f9801d044600330ade798f9c6601800cc2b7841c6600526
  | 6, 7, 8 => 0xcc2b78f9c66001a600330addc660115041800cc312addc64548e600347cc2b78f8cf1d1800d32b78f9bc601156002b78f9c62c08e02d800cc2ff8f9fa6dd806
  | 7, 0, 0 => 0xcc2b78f9c6600cf600330ade3e719803fce6700330adeaf8f9c64548e700330ade3e6dd8045474700000cc2b79d9c660052600330ade768f9c660164700330ade3e71980454777cc2b78f9c6601153ccb0800330ade768f9c64548e700000addc6601151480b600000cc2b7ab23e71980600330ade3e719b4601157002b78f9c6601644540b700352cc2e3ade3e719807cc2b78f9c6601152c02d80033fcc2b78f9c6600b07
  | 7, 0, 1 => 0x330ade3e8d9c6600b0700000d4ab78d9c660115600330ade3e7198f600b070034ccc2b78f9bc60115700330ade3e7198045484700330b8eb78f9c66013b700330ade3e601152c0747d1f30ade3e719804548e800330ade3e8a5c64548e700330ade3e719802c0ab700330ade988f9c660115700330bfe3e719804542d700330ade3e7198054ccf7003308f9c6601150b40b700339cc2b78f9c6601157cc2b78f9c66011533cb08
  | 7, 0, 2 => 0x330b0eb78f9c64548e700330ade3e719804546f700345cc2b78f9c660115700330b8eb78f9c6600b0700330ade3e719b2600ff700330ade3e6012e45474700330ade3e719ad60115700330ade3e719805d8b0700330addc66011514844700330ade9b8f98045474700330ade3e8c1c660115700330bfeb77198045452700330b8eb78f9c66dd80700330addc6601151480b700330ade3e7198045472700330ade3e8a5c6600e47
  | 7, 0, 3 => 0x330ade3e719be60115700330ade3e7198059115700000cc2b78f9c62c08e600330b8eb7a6e3e71980700330ade3e719af454cf7cc2b794a3e71980454b0800330ade3e6011536c74700330ade3e719bc600cf700000cc2b794a3e719806002b78f9c66011502c08700352cc2b78d9c6601157003308f9c6601534542d700330ade3e841c6600ff700330ade3e719ba60115700000cc23e719804542d600356adeaf8f9c6601157
  | 7, 0, 4 => 0x330ade3e7198048d15700330ade3e71980454d8700330bd6b78f9c64548e700330ade768f9c6600ff700330ade3e7198045432700000cc2b78f9c6600fa600330ade3e71980454e4700330addc6601534545270033dcc2b78f9c660115700330b3ab78f9c660115700330ade628f9c6601157002b78f9c6601153fc0b7003308f9c6601150b4247002b78fe3e719804540b700000cc2b77198045452600330ade3e8d1c6601157
  | 7, 0, 5 => 0x3308f9c66f1804542d700000cc23e719800b422600330ade3e841c66014f700330ade3e719a760115700330ade3e7198058d1570034ccc2b78f9c64548e700000cc2b78f9c660136600330ade3e8a5c6600ff700330ade3e841c66c980700330adeb18f9c660115700330b8eb78f9c6600db700330c52b78f9c64548e700330ade3e601151d06a700330adeaf8f9c6600ff700347cc2b78fa2971915700330ade3e7199e601157
  | 7, 0, 6 => 0x330ade768fa10719807cc2b78f9c66011539cb0800330addc66f18045452700330ade3e71980454fd7002b78fa10719804540b700330ade3e719803cccf700330ade3e7199660115700330ade3e8bdc660115700330c523e8c1c660115700000ade3e719804780b600330ade768f9c66c9807cc2b78f9c6601152c08e800330ade3e7198033c2d700330ade3e8ba10719807002b78f9c66c9804540b700330ade3e7198033c527
  | 7, 0, 7 => 0x330ade3e71980454e67002b79da3e719804540b700356cc2b78f9c6600b07cc2b78f9c6601152c0a4800000cc2b79d9c6600e7600330c52b78c1c660115700357cc2b78f9c66011570000000330ade3e7194f500330ade3e71980454a7700000cc2b78f98033c74600330adeaf8fa1071980700330ade3e71980454087d4b47cc2b78f9c660115800330ade3e719804547b700330ade3e771c660115700330b8eb78f9c6600747
  | 7, 0, 8 => 0x330bd6b78f9c6600ff700330ade3e719801d066700330ade3e8a5c64ed15700330adeaf9da3e71980700330ade3e71990601157003308f9c6601151482d700330ade768f9c66015a7002b7abe3e719804540b700330ade3e719804780b700347cc2f5ade3e7191570034bcc2b78f9c660115700330ade8d8f9c654d15700330ade3e71980454ff700330ade3e8a61071980700330ade3f8f9c660115700330bd63e71980591157
  | 7, 0, 9 => 0xcc2b78fa04719806003308f9c66011533c2d70033fcc2b78f9c64548e700330ade3e719af4548e700330c52b78f9c6600ff700330ade768fa2971980700330ade3e8c180454747003308f9c6601153cc2d700330ade438f9c6601157cc2c8ade3e71980454b0800330ade3e719c360115700330ade3e601151d072700000cc2c8ade3e71980600330ade948f9c660115700330ade678f9c6601157002b78fa29719804540b7
  | 7, 0, 10 => 0xcc2b78f9c66011e60034fade3e8c1c660115700330ade5b8f9c660115700332cc2b78f9c660115700000cc23e601151d02d6d1f30ade3e71980454b0800330ade3e879c660115700330addc6601153cc52700330ade3e719b260115700330ade3e601151d06f700330adeb38f9c660115700330c46b78f9c660115700330addc6601151482d70034ccc2b78f9c6600ff700330ca2b78f9c6601157d5b4ccc2b78f9c6601158
  | 7, 0, 11 => 0xcc2b78f9c660108600330ade3e8d9c64548e7d4b30ade3e719804ed15800000cc2b7601151d052600330ade3e6016445474700330ade3e8b9c660115700330ade3e7199860115700330ade3e71980454ca700330ade3e841c660115700330b8eb78fa3071980700330ade8d8f9c6600b0700330ade3e7198053d15700330addc66011533c52700330ade4c8f9c660115700330bf2b78f9c660115700330ade3e755c6601157
  | 7, 0, 12 => 0x330b8eb78f9c64548e7002f5ade3e719804540b700330adeaf8f9c660115700330ade3e719c160115700330bd6b78f9c64ed15700000cfeb78f9c6600ff600330ade3e719764548e700000cc2e38f9c6600f3600330c52b78fa1071980700330ade3e7198056915700330ade768f9c660115700330ade3e89dc660115700000cc2e38f9c66002d600000cc312addc660115600000ade3e719802c00b600330bd6b78fa10719807
  | 7, 0, 13 => 0x330c52b79da3e71980700330ade3e7198033c8e700330b7eb78f9c6600ff700330ade3e8a5c660115700314ade3e719804540b700330ade3e719805a915700330ade488f9c6601157d4b30ade3e71980454b0800000cc2b78f9c6600b6600000cc2e3addc660052600330bd6b79da3e71980700330b8eb78f9c660164700330ade3e811c66f180700330ade7c8f9c660115700330ade3e71980454a070034ccc2b78fa10719807
  | 7, 0, 14 => 0xcc2b78f9c66013b454b0800000d1eb78f9c65d915600330ade898f9c66011570033fcc2b78f9c6600ff700330ade3e719af600ff700330ade3e8a1c660115700330ade9b8f9b26011570034ccc2b79da3e7198070033acc2b78f9c6600cf700330ade3e7198039ccf700330ade3e719803fcda700000cc2b78f9c66003b600330bfeb78f9c6600b070034cade3e719804540b700330ade3e719802c00b700330ade3e71999601157
  | 7, 0, 15 => 0x33bcc2b78f9c6601157003308f9c6601152382d700330addc6601151484a700330ade3e601153fc74700330ade3e71980454bf700330ade3e719805e515700359cc2b78f9c660115700330b0eb78f9c6601157cc2b78f9c66dd80454b08003308f9c6601150b42c700000cc2d8ade3e71980600330ade3e7198054915700330ade769aa3e71980700330ade919da3e71980700353cc2b79da3e71980700330ade3e8a5804ed157
  | 7, 1, 0 => 0x330ade3e719805d8ff7cc2b7a6e3e71980454b0800330addc66011523852700330ade3e841c66bd80700330bd6b78f9c660115700342cc2b78f9c6601157003308f9c66011539c2d700347cc2b78f9c65d915700330bfe3e719b760115700330ade3e7198054cb0700330ade3e84180454db700330ade3e8cdc660115700330ade3e8d9c6600ff700330ade3e719804547d700337cc2b78f9c64548e700000cc2b78f9c6600b06
  | 7, 1, 1 => 0x330ade3e7198045400700330ade768f9c66bd8070033fade3e719804540b70034ccc2b78f9c660115700330ade3e6c980454747002b78f9c66bd804540b700330addc66011539c52700330ade3e8d5c660115700330ade3e719805f515700330c52b78f9c660115700330b8eb78f9c6600ff700347cc2b78f9c6600cf700330ade3e7198360115700330ade3e71980454a2700357cc2e3ade3e7198070033fcc2b78fa10719807
  | 7, 1, 2 => 0x330bfab78f9c660115700330ade3e8da1071980700330ade6a8f9c660115700330ade3e799c660115700330ade918f9c660115700330ade3e7e9c660115700330ade3e7198045451700330ade3e719804542f700330ade3e84180454747cc2b78f9c66011536cb0800330ade3e719804d88e700353cc2b78f9c66011570033fcc2b79da3e71980700000cc2b78f9c63fc8e600330bcab78f9c660115700356cc2b78f9c64548e7
  | 7, 1, 3 => 0x352cc2b78f9c6600cf700347cc23e719804542d7002b78fa36719804540b700000cc2b79663e71980600330ade768f98045474700330ade3e841c660176700330ade848f9c66011570034ecc2b78f9c660115700000cc2b78fa03719806cff30ade3e7198045405800330b8eb78f9c66c980700330ade3e71980454c8700330ade3e719804542270034cade3e719bc60115700330ade3e719bc600b0700000cc2b78f9c66010e6
  | 7, 1, 4 => 0x330ade6b8f9c660115700330ade3e719b960115700330ade3e7198045401700000cc2b79c23e71980600330ade3e8a58045474700330ade8a8f9c6601157cc2b78f9c6601152c074800330ade488f980454747002b78f9c6601764540b700330ade3e719764ed15700330ade948fa3060115700330ade768fa3671980700330ade3e841f671980700330adeaf8f98045474700000cc2b78f9c66010b600330b8eb78fa10719807
  | 7, 1, 5 => 0x330ade3e719af60115700000ade3e719152380b600330b8eb7abe3e71980700330ade3e71980454da70034ccc2b7a6e3e60115700330ade3e719802c052700330ade3e719803fccb700330ade3e719804eccf700330b8eb79da3e719807002b78f9c66011502c07700330b7eb78f9c660115700000cc2b78fa107188e600330ade8d8f9c64548e7002e3ade3e719804540b700330ade768f9c660176700347cc2b771980454527
  | 7, 1, 6 => 0x330ade3e719804a115700330ade3e7198033cb0700356cc2b78f9c6600ff700330ade3e719152388c700352cc23e719804542d700330c86b79da3e71980700330ade3e719805c915700330ade3e7198045426700330ade3e719803ccb0700330b8eb78fa2971980700330b8eb78f9c66016a700000cc2b79da3e7188e600330addc6601151484e70033fcc2b78f9c660115700330ade3e719802c02d700330ade3e719b7600cf7
  | 7, 1, 7 => 0x330ade3e719805ed1570035acc2b78f9c660115700330ade3e8d9c660115700330bfeb78f9c64548e7003308f9c66013b4542d700330ade3e7198f60115700330ba6b78f9c660115700330ade3e719152380b700330ade9b8f9c6600cf700330ade3e86dc660115700352cc2b77198045452700000cc2b78f9802c074600330ade3e71980454ab700330adeaca6e3e719807ce730ade3e71980454b0800330c4eb78f9c6601157
  | 7, 1, 8 => 0x330b8eb78f9c660115700330b5eb78f9c660115700336cc2b78f9c660115700330b52b78f9c660115700347cc2b7a363e71915700330addc66013b45452700330c52b78f98045474700330ade3e719805d9157003308f9c66dd804542d700330ade3e81dc6600ff700330ade3e7198045447700330ade3e719803fcf2700000cc2b771980148446cc2b78fa3071980454b0800330bd6b78f9c659115700330bd6b78f980454747
  | 7, 1, 9 => 0x330ade3e719b560115700000cc2b78f9c66bccf600330bd6e3ade3e71980700330ade528f9c6600b0700330af2b77198045452700330addc66dd8045452700330ade8d8f9c6600ff700356cc2b78fa1071980700330ade3e841c653d157003308f9c6601152c02d70034ccc2b78f98045474700330ade3e7198045407700330b8eb78fa3371980700330ade3e7198036ccf700330ade3e7d9c660115700330ade848fa30719157
  | 7, 1, 10 => 0xcc2b78f9c6600e4600330ade598f9c6600cf700000cc2ceade3e71980600330b42b78f9c660115700000cc2b798a3e71980600000ade3e719803fc0b600330c52e3ade3e71980700330addc6601152c052700356ade3e719804540b7cc2b78f9c660164454b0800330ade3e719534548e700330ade3e841c66005c700330a6e3e719804542d700330c86b78f9c660115700330ade3e719152388a700000cc2b78f9c64548e6
  | 7, 1, 11 => 0x330ade8d8fa1071980700000cc2b78f9c669d80600330ade3e719804549a700330addd071980454527003308f9c66011536c2d700330ade3e719804549e700330c8714ade3e71980700330ade3e7199e601537003308f9cc719804542d700330ade3e7198033c74700330ade9b7198045452700330be2b78f9c660115700000cc2b78f9c66798060034ccc2e3ade3e71980700356cc2b79da3e71980700330ade3e71980454667
  | 7, 1, 12 => 0x330ade3e6bd8045474700330ade3e71980454cb700000ade3e841c66000b6002b7a363e719804540b700330ade3e719bc4548e700000cc2b78f9c665980600330ade8d8f9c64ed15700330ade3e719802c08e700330addc66011536c527002b78f9c6609804540b700330ade6b8fa3671980700000d5aaf8f9c660115600347cc2b78f9c660108700330bfeb78f9c6600ff700330ade3e719803fc0b700337cc2b78f9c6601157
  | 7, 1, 13 => 0xcc2b78f9c6600ff600356cc2b78f9c660115700356cc2af8f9c660115700000ade768f9c66000b600330ade3e719802c0a47cc2b78f9c6601152c0a78003308f9c6601151d02d700330b8eb78f9c66e580700330addc661180454527cc2b78f9dc71980454b0800000cc2b78f9dc7198060033fcc2b78f98045474700346cc2b78f9c660115700334cc2b78f9c660115700330ade8d9da3e71980700330ade3e7198039cb07
  | 7, 1, 14 => 0x330b22b78f9c6600b070033ecc2b78f9c660115700330ade3e8d98045474700330ade3e719804545c700348cc2b78f9c660115700330bfeb78fa107198070033fcc2e3ade3e71980700330ade3e8c1c6600cf700330ade3e7198054515700330ade3e841c66000b700330addc6601151d052700330b8eb78f9c66bd80700330ade3e719a160115700330ade3e7198054cff700330ade3e719804e1157cc2b78f9c6601153fcb08
  | 7, 1, 15 => 0x330bfeb79da3e71980700336cc2b78f98045474700330ade3e719153cc8e700330ade768f9c66000b700330ade3e81dc660115700330ade3e71980454c9700330ade3e6017645474700330ade3e71980454f2700000cc23e7198033c2d600330ade3e719152382d7002ffade3e719804540b700330ade3e7198045491700330ade3e71980454ef700330ade998f9c660115700330ade3e7191523852700330ade3e861c6601157
  | 7, 2, 0 => 0x330b3ab78f9c6600cf7cc2b78fa1071980454b0800000cc2b78fa1071980600330ade8d8f9c660115700330ade3e71980454d9700000cc2b78f9c66014f600000cc2b77198033c52600330ade3e71980590cf700330b8eb78fa3671980700330ade3e7198260115700330ade3e7191533c8e700347cc2b78f9c6600b07cc2b78f9c66c980454b0800330bf2b7abe3e60115700330b8eb78f98045474700330ade3e71980454297
  | 7, 2, 1 => 0x330b02b78f9c660115700330ade978f9c660115700330bcab7abe3e71915700330c4e3e8d9c660115700000ade3e719804540b600330ade3e601151d066700330ade988fa3660115700330b8ed7ade3e719807cc2b78fa297198045458800330ade3e719a960115700330b8eb78f9c660176700000cc3148c1c6601156003308fa30719804542d700330ade3e719bc600ff700330ade3e841c660153700000cc2b78f915238746
  | 7, 2, 2 => 0x356cc3148f9c660115700000cc2b78f9c6600a06002b78f9c66011502c06700000cc2e3ade3e7188e6cc2b7abe3e71980454b0800330ade3e719804548c700330ade768f9c660153700330ade3e71980454c6700330ade3071980454527002b8ade3e719804540b7cc2b79da3e71980454b0800000cc2b78f9c66015a600330c42b78f9c660115700330ade3e7198045479700000cc2b79da3e719806002b78f9c6601534540b7
  | 7, 2, 3 => 0x330be2e3ade3e71980700330ade3e719803fc52700330bfeb78f9c660115700330ade3e7198045454700330ade3e719804540b700000cc1c6601151482d600330ade3e7198045405700330c3ab78fa10719807003308f9c6601644542d700330ade868f9c6601157cc2b78fa2971980454b0800000cc2b78f9c66016a600000cc2b7a35c654d15600352cc2b78f9c6600b0700330c86e3ade3e719807cc2b78f9c6601152c0a08
  | 7, 2, 4 => 0x330ade3e719b7600b0700330ade3e719803fccf700330ade3e719b6601157d4b4ccc2b78f9c6601158002b78f9c66f1804540b700330ade3e7b1c66c980700330ade3e719803fcf3700330ade3e719804ecb0700347cc2b78f9c6454cf700330addc6601644545270034ccc2b78f9c65e515700330ade3e719803fc2d7003308f9c6601234542d700330ade3e719b160115700330ade3e7198045444700330ade3e841c66f1807
  | 7, 2, 5 => 0x330ade3e7198045511700330ade3e7198045457700330bbab78f9c660115700330ade3e7198054d15700000cc2b78fa10600db600352cc2b78f9c66010e700330ade3e719804548a700000cc2b78f9c6601156cc314ade3e719804ed15800330bfeb78f9b760115700330ade3e719805d8cb700000cc2b78f9803fc74600356cc2b78f98045474700330ade3e719364548e700330ade768f9c66f180700330bfeb78f9804ed157
  | 7, 2, 6 => 0x347ade3e719805d915700330ade3e841c6600f3700330adeac8fa10719807cc2b78f9c6601152c0a2800330ade3e7191539c8e700356cc2e3ade3e71980700330ade3e719b2600cf700330ade3e7198045424700330ade3e841c66002d700330ade9b8f9c6600b07cc2f5ade3e71980454b0800330ade3e7198045406700330adeae8f9c660115700330ade3e841c660052700330adeb48f9c660115700330ae2b78f9c6601157
  | 7, 2, 7 => 0x330ade768f9c66002d700330ade3e719ae600ff7002b78f9c6601153cc0b7002b78f9c6601150b40b7d3330ade3e71980454b0800330ade768f9c660052700330ade3e8e9c660115700330ade3e7198033cca700330ade3e841c6600cf7003308f9c6601153fc2d700330bfeb7a6e3e60115700330ade3e8e5c6601157002b78f9c6601151480b700330ade968f9c660115700330ade3e719804e9157cc314ade3e71980454b08
  | 7, 2, 8 => 0xcc2b7a6db260115600000cc2b79aa3e71980600000cc2b78f9e671980600352cc2b7a6dc66011570033090e3e719804542d7002b78f9c66011533c0b700330c8eb78f9c660115700330addc6601153fc52700000cc2b78f9fa71980600330ade768f9c6600f3700330adeac9da3e71980700330ade3e7193b454cf700000cc2b78fa1060074600330ade8d8f98045474700330c3ab78f9c660115700330ade3e7198036cb07
  | 7, 2, 9 => 0x330ade3e7198045436700330beeb78f9c660115700330ade818f9c6601157003308f9c66c9804542d700000cc2b79da3e60074600330ade3e7198057115700330b02b78f98045474700330ade7697a3e71980700330adeaf8f9c6600cf700000ade3e601151d00b600000cc2b78f9bf60115600352ade3e8d9c660115700330ade8b8f9c660115700330ade768f9c6600cf700330ade3e719bc60115700000cc2b78f9c6600226
  | 7, 2, 10 => 0x330ade3e601151d00b700330ade3e719803fc8e700000cc2dfade3e71980600000b8eb78f9c66000b600000cc2b79ae3e71980600330addc66c98045452700330ade3e719805e115700330ade3e719802c074700347cc2b78f9c64548e700330ade3e7b1c660115700330ade3e6f1804ed157003308fa10719804542d700330ade3e851c660115700330ade3e8a5c6600cf700330b8eb7a363e71980700332cc23e719804542d7
  | 7, 2, 11 => 0x3308fa29719804542d7d3330ade3e7198045474800330ade3e71980454f3700330adeac8f9c660115700000cc2fe8f9c6601156cff30ade3e71980454b0800330ade3e719804541a700330ade3e719804542d700330abe3e719804542d7cc2b78f9c66bd80454b0800330ade3e719803fce7700330ade3e7198960115700330ade3e71980454527003309da3e719804542d700330ade107198045452700330bfeb78f980454747
  | 7, 2, 12 => 0x330ade3e841c66008e700330ade3e6015345474700330ade297198045452700330bd6b78f9c6600cf700330ade3e71980454f0700000cc2b78f98045474600330ade5e8f9c6601157cc2b78f9c6601152c0ab800000cc2b78f9c6600ab600352cc2b78f9c64548e700339cc2b78f9c6600b0700330adeaf7198045452700330bfee3ade3e71980700330ade3e71980454cf700330b8eb78f9c66000b700330ade7671980454527
  | 7, 2, 13 => 0x330ade3e719800b422700347cc2b78f9c6600ff700000cc2e3ade3e71980600330ade3e841e771980700000cc2d7ade3e719806cc2b78f9c660176454b08002b78f9c6601152380b700000d3eb78f9c66011560034ccc2b78f9c6600cf700330ade3e7193b4548e70034acc2b78f9c660115700330ade3e841c6600e7700330ade3e8c1c6600b0700330c52b78f9c6600cf7cc2b78fa3671980454b08cc2b78f9c663d80454b08
  | 7, 2, 14 => 0x330ade528f9c660115700330ade8a8fa3671915700330ade768f9c6600e7700356d4ab78f9c660115700330ade3e799c6600cf700330ade3e719b0601157cc2b78f9c6601152388c8002b78f9c66011539c0b700000cc2b78fa107194f600330bfa3e719bc60115700330b8eb78f9c660153700330ade3e7fdc660115700000cc23e719802c02d600330ade3e719b74548e7cc2e3ade3e71980454b0800330ade768f9c66008e7
  | 7, 2, 15 => 0x330c523e719804542d700000cc2b78f9c6600666003308f9c660d804542d700330ade3e71980454e570034fcc2b78f9c660115700330ade3e6f18045474700330ade3e885c660115700000cc2b7719802c052600330ade3e71980590b0700000cc3138f9c660115600330bd63e719804542d700000cc321ade3e71980600000cc2b7a623e60115600330ade3e719152c08e700330ade3e719ae60115700330ade3e7198033cc87
  | 7, 3, 0 => 0x330c52b77198045452700330ade3e719803fcb6700330bd6b78f9c6600fa700352cc2b78f9c6600ff700000cc2f58f9c6591156d5b52cc2b78f9c660115800330ade3e719966013b700330c3ae3ade3e7198070034ccc23e719804542d700330bd6b77198045452700330bc6b78f9c660115700330ade3e719804540e700330ade9b8f9c64548e700330ade3e7198045403700330ade3e71980454fa700330ade8d8f9c6600ef7
  | 7, 3, 1 => 0x330ade3e719804548e700330ade3e719af600cf700347ade3e719804540b700330ade3e7191523888700330ade3e719152388b700330ade3e7191536c8e7003308f9c6601150b42270034ccc2b77198045452700330bd2b78f9c660115700330ade3e719804542c700330b8eb78f9c66f1807002b78f9c66011502c0970034dcc2b78fa1071980700330ade3e719804d915700330ade3e719804544a700347cc2b78fa10719807
  | 7, 3, 2 => 0x330ade3e771c6600b0700330ade3e719b7600ff70033acc2b78f9c660115700330ade3e601151d02d700330ade3e71980454e7700330c4ab78f9c660115700000cc2b78f9c6600cb600330ade3e6258045474700330ade3e601151d052700330ade3e719804ecff700347cc2b79da3e719807d5b30ade3e719804ed15800330addc660115148517002b78f9c66011e4540b700354cc2b78f9c66011570033fcc2b78f9c6600cf7
  | 7, 3, 3 => 0x356cc2b78f9c660111700330ade3e8d9c6600cf700330b8eb78f9c660052700330ade3e7191523874700330ade3e719803fcb07d5b30ade3e71980454b08002b78f9c66011502c0a700330ade7671980454e7700330ade3e71980454a4700000cc2b78f9c653d15600352cc2b78fa1071980700330ade3e6011533c74700330ade3e719802c0a7700330ade3e79dc660115700330ade3e8e1c660115700330ade3e601153cc747
  | 7, 3, 4 => 0x356cc2ff8f9c660115700352cc2b79da3e71980700000cc2b78fa2771915600330b22b78f9c660115700330ade3e719805d8cf700330ade9b8f9c6600ff70033fcc23e719804542d700330b8eb78f9c6600f37003308f9c66bd804542d700000cc2b78f9c66005c600352ade3e719804540b700330bd6b7a363e71915700330ade3e7198045496700330b8eb78f9c66001a700330b8eb78f9c66002d700330c4ab7abdc6601157
  | 7, 3, 5 => 0x347cc2b78f9c6601157002b78f9c66013b4540b700330ade3e719b2600b070033fcc2b77198045452700000cc2e3ade3e60074600330ade768f9c66003b700330ade3e841c66dd80700330ade3e811c660115700330addc66bd8045452700000cc2b78fa0771980600330ade3e7198045409700000cc2b78f9c6600ef600330b8eb78f9c6600cf700330ade3e841c66013b7003308f9c6601150b426700330ade3e719ac601157
  | 7, 3, 6 => 0x330ade3e7198045508700000cc2b78fa294ed15600330ade768f9c66dd80700330ade3e7191523884700330ade3e719804546c7002b78f9c66dd804540b700330addc660128454527003308fa36719804542d700330ade3e841c6600b07cc2b7a363e71980454b0800330ade3e7198045416700330ade3e7198047915700330ade768f9c66013b70034dcc2b78f9c660115700330ade3e719803fcdb700000cc2b78f9c633c8e6
  | 7, 3, 7 => 0xcc2b78f9c6600c6600330ade628fa3071980700330b8e3e71980454f3700330ade3e89dc66f115700330ade3e719804540a700330ade768f9c6600b0700330b8e3e719804542d700330ade3e8c1c64548e700330ade367198045452700000cc2b7a523e60115600330ade9b8fa10719807002b78f9c6601152c00b700330ade3e719804544e700330b62b7abe3e71980700000cc2b78f9801d0666003308f9c6601764542d7
  | 7, 3, 8 => 0x330ade3e719a360115700352cc2b78f9c660115700000cc23e719152382d600330ade708f9c6600ff700330ade3e8edc660115700330ade3e719803fc747002b7a6e3e719804540b700330ade3e719802c0a0700330addc66017645452700330ade3e71980454bb700330ade3e7198045404700330adeb28f9c660115700330adeaf8f9c6600b070033fade3e71980454ff700330addc66011514847700000cc2b78f9c65e5156
  | 7, 3, 9 => 0xcc2b77191523852600330ade3e719644548e700330ade3e6011523874700000cc2b78f9c6600446002b78f9c8719804540b700330ade3e719804543b7cc2ffade3e71980454b0800330ade3e7198033ccb700347cc2b78f9bf601157cc2b78f9c6601152c00b800000cc2fcade3e60115600330ade3e841c6600db700330ade3e8a5c6600b0700330ade9b9da3e71980700330ade3e71980454b6700330b8eb771980454527
  | 7, 3, 10 => 0xcc2f2ade3e71915600330ade3e899c660115700330af2b78f9c660115700330b62b78f9c660115700330ade3e719b760115700356cc2b78f9c6600cf700330ade3e719bb60115700330ade3e88dc660115700330ade3e6011539c74700330ade768f9c6600db700330ade3e8420371980700330ade3e719804ed15700000d1f30ade3e718cf600330ade3e71980454587002b78f9c66011536c0b700000cc2b7a65c6601156
  | 7, 3, 11 => 0x330ade3e7198033cc9700330ade3e8c1c6600ff7002b78f9c6601151d00b700330ade3e719bf601157cc2b78f9c660153454b0800000cc2b78f9c660111600330c3affade3e71980700330b8eb78f9c6600e7700330ade9b719b260115700330ade3e71980454b0700330ade8d7198054d15700330ade3e719a760164700330ade3e719804e515700330ade3e841c660074700330b8eb78f9c66008e700000cc2b78f9c64d88e6
  | 7, 3, 12 => 0x330ade3e7e9c66dd80700330ade8d8f9c6600cf700330ade3e719805b115700000cc23e719803fc2d600334cc2b77198045452700356cc23e719804542d700330ade3e741c660115700330ade3e719804b915700330c52b78f9c6600b0700330ade99719bc60115700330beab78f9c660115700330ade3e719802c0a2700330ade9b8f9c660115700330ade768f9c660074700330bd6b78f9c6600b0700000cc2b7a123e719156
  | 7, 3, 13 => 0x34ccc2ffade3e601157cc2ffade3e7198045474800330ade768f9c66d180700000cc2b78f9c64eccf600330ade3e71980454db700355cc2b78f9c660115700000cc30eade3e71980600330ade3e719153fc8e700330ade9b8f9804ed15700330ade3e721c660115700330ade3e731c660115700330ade3e71980454fb700347cc2b78f98045474700330ade3e71980454c2700000cc2b7a2a3e7191560034ccc2b78f9c6600b07
  | 7, 3, 14 => 0x347cc2e3ade3e71980700330ade3e7198460115700330ade3e7198033cc6700330ade3e8c21071980700352cc314addc660115700000cc2ff8f9b7601156cc2b78f9c66f180454b0800330ade3e719804550e7d4b30ade3e7198045452800000ade3e7198033c0b600330ade3e7198045488700000cc2b7719803fc52600330ade3e71980590ff700330ade3e719804548b700330ade3e601151d06c700356cc2b771980454527
  | 7, 3, 15 => 0x352cc2b78f98045474700330ade768fa3071980700330ade928f9c660115700330ade3e719b24548e700000cc2b78f9ec71980600000cc23e841c66002d600330a363e719804542d700330ade3e7cdc6601157002b78fa30719804540b700330ade3e719804550b700330ade3e719804546a700358cc2b78f9c660115700330ade598f9c660115700330ade3e7198014844700330ade3e80dc6601157003308f9c6601150b4297
  | 7, 4, 0 => 0x330ade3e719af600b0700000d32b78f9bc601156cc2b78f9c6601152c052800000cc2768f9c66002d600000cc2b7841c660052600330ade8d7198045452700330ade3e841c6601647000008f9c6601150b40b600330ade3e841c64548e700330ade3e7198045413700330ade4c8f9c64548e700330ade3e755c64548e700330ade708f9c660115700330bfeb78f9c6600cf700330ade3e7198045474700330ade3e7198033c0b7
  | 7, 4, 1 => 0xcc2b78f9c66001a60034ccc2b78f9c66010b700330ade3e6013b454747cc2b78f9c66bd804547d8
  | 8, 0, 0 => 0xcc2b78f9c66bd80455f4ccc2b78f9c6601157cc314ade3e71980455f30bd6b78f9c660115700330ade3e719802c1b30ade3e8a5c6601157cc2b7abe3e71980455f30ade768f9c6601157cc2b78fa1071980455f30ade3e719b2601157cc2b78f9c6601153fdc00cc2b771980454526cc2b78f9c660164455c00cc23e719804542d6cc2b78fa3071980455c00cc2b78f9c6600cf6
  | 8, 0, 1 => 0xcc2b78f9c66f180455f30ade3e7198054d15700330ade3e71980455b30bfeb78f9c6601157cc2b78f9c66011502dc00cc2b79da3e719806002b78f9c66011502d800cc2b78fa10719806cc2b7a363e71980455c00cc2b78f9c6600ff6d5b30ade3e71980455c00cc2b78f9c64548e6cc2e3ade3e71980455f30ade3e719805d9157cc2b78fa3671980455f3fcc2b78f9c6601157
  | 8, 0, 2 => 0xcc2b78f9c6601151d1f30ade3e71980454db7cc2b7a6e3e71980455f30ade3e71980454b07cc2b78f9c66dd80455f30ade3e719804ed157d4b30ade3e71980455f47cc2b78f9c6601157cc2b78f9c66011539df30ade3e719804548e700330b8eb78f9c6601800cc2b78f980454746cc2b78f9c66011533df30ade3e71980454f37cc2b78f9c6601150b5f30ade3e71980454527
  | 9, 0, 0 => 0xcc2b78f9c6601156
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
  | 0, 0 => 0x7e007e1f9001c719c719c500038e638e63a001f81ff81e0600007fe07fe01001ffffffffff001fffe0001ff0000001ffffff
  | 0, 1 => 0xffe0001ffffffffe00000001ff0f000000001c5f0e000000003a001ffffffffff001fffe0000000000001fffe00001f801f801fe
  | 0, 2 => 0xfff81ff81e060fe0001f81e06ffe07fe07fe01ffe0001ffffffffe000007fe010f00000071801f0e000000e600ffffffe0001ff
  | 0, 3 => 0xffe0001ffffffffe0001f8fe3ef0ffffffffffff0e38e638e63af0e0001fffffff0e000038e63af0e0000000000f00000000e038
  | 0, 4 => 0x1f801f801fe0000001f801fef0007e007e1f9f00000007e1f90f1c719c719c50f00001c719c50f0000000000000000000701c1
  | 0, 5 => 0xfffffffffffffffffffe000000ffe0001ffffffffe00000000000f00001ffffc50000001fffe000000001fffe000f00001ff19ff
  | 0, 6 => 0xfff81ff81e060fff81e000006ffe07fe07fe01ffe07fe07fe01ffffffe0001ffffe07fe0000010f00718000001f0e00e6000000
  | 0, 7 => 0xf0e38e638e63af0ffffffffffff0e38e638e63af0ffffe0001fff0e38e600003af0e0000000000f0000e00000380fff81ff81e06
  | 0, 8 => 0xf0007e00001f90f1c719c719c50f1c719c719c50f1c7180001c50f0000000000000007000001c1ffffffe0001ffffff8fe00003e
  | 0, 9 => 0x1fffe000000001fffe0000000f1ff180001ff001f801f801fe001f801f801fe001f8000001fef0007e007e1f9f0007e007e1f9
  | 0, 10 => 0xfffffffffffffffe0000000000001fffffffe00fffffffffffffffe0001fffe00ffffffe0001ffffe00000000000f1fffe0001c5
  | 0, 11 => 0xf0ffffffffffff0e38e638e63af0e07fe07fe01f0e00e600e600f0e0000000000f0000e000e0000fff81ff81e060fe001e001e00
  | 0, 12 => 0xf1c719c719c50f007180718010f000000000000000700070001ffe07fe07fe01ffe00fe00fe00f0e38e600e63af0e00e638e63a
  | 0, 13 => 0x7fe0000000f0071807fe010000001fffe00000000007fe00f0007e007e1f9f0007e007e0010f1c7180719c50f00719c719c5
  | 0, 14 => 0xfffffffffffffffff801f801feffffffffffe07ffe07fe07fe01ffe07e007e001ffe00000000000f007fe071801001fffe000000
  | 0, 15 => 0xe38e638e63a00ff81ff81e0600e380638060200e0000000000ffffffe07ffff001f80007fffeffe07ffffffff00007fff801fe
  | 1, 0 => 0xf1c719c718050f1c719c019c50f1c019c719c50f1c019c01804f0e38e638e6020fe381e381e02f0e38e638063af0e380638e63a
  | 1, 1 => 0xfffffffffe070fff81ff81e060fff801f800060fe0000000000001f81e0000000000001f81e000f1f819f81806001f801f80006
  | 1, 2 => 0xffff8fff81e06ffff81ffffffff01f81e07e1f9ffff81ff8fe3effff81ff8fe06ffff81ff81e3e0ffffffffffff0fe07e007e1f9
  | 1, 3 => 0xf000000000000ffffffffffe07f01ffe1ffe007ffffffffffe07ffff8fff8fe06ffffffff81ffff0007e1f81ff9ffff8fff81e3e
  | 1, 4 => 0x38e6000000000380038e63af0000e038e638000000038e600f0038e038e03a000380038003af0007e007e1f9f0000e000e038
  | 1, 5 => 0xf0e38e6000000f0e000038e600f0e380038003af0e00e000e038f0e000000000000038e638e60000038e638003af0038e600e038
  | 1, 6 => 0xffe38e638e7fff0ffffffffffff0fc719c719c5f0ff8fff8fe3ef0e3ffe3ffe3bf0ffffe38e7fff0e38e7fffffff0e38e638e63a
  | 1, 7 => 0xffffffe38e7ff0f1c71838e7c5ffff8fe38e63effe3ffe38e63bffe38e7ffffff0f038e7c719c5ffe38e7f8fe3effe38e63ffe3b
  | 1, 8 => 0xfffffffffffffffff8fff8fe3effff81ff81e06ffe0000000000ff1c0f9c0f83cffe3ffe3ffe3b0f03f183f183bffe38fe38fe3a
  | 1, 9 => 0x7000701c10000700000000000000007000000000000001c000000000000000000700000000000000007000000000000001c0
  | 1, 10 => 0xe3f063f07c30f007180719c10f1c7180701c50f00701c719c5001ffffffffff00007e007e1f900007000701f9001c719c719c5
  | 1, 11 => 0x701c701c1f0fc0e7c0e7c40f1c719c001c50f1c001c719c5001c001c001c40000000000000001c0000000000000001c00000
  | 1, 12 => 0x1c7180000000000000000000000000000001c701c701c5001c001c001c400007000701c10000000000000001c7000701c1
  | 1, 13 => 0x701c719c10000001c7180000007000701c1000000000000000007000701c1f0e38e7c7183a0f00719c718010f00001c719c5
  | 1, 14 => 0xf0fc71838e63a0f1c7180718010f1c7180001c5001c7180000000000000000000001c701c719c5001c001c719c4
  | 1, 15 => 0xf00000000000001c719c719c1001c719c71800001c719c701c5001c719c001c4001c7180701c1001c71800000000007000701c1
  | 2, 0 => 0xf007000000000f000000700000f000000001c00f038e638e63a0f1c019c018040f007180718010f1c7180001c50f00001c719c5
  | 2, 1 => 0xf00701c719c10f00001c718000f000000000000f1c701c701c50f1c001c001c40f1c0000000000f00001c000000f007000701c1
  | 2, 2 => 0xf1ffffc719ff0f1c719ffffff0f1c719c719c50f1c719c718000f1c719c001c40f1c7180701c10f1c7180000000f1c001c719c4
  | 2, 3 => 0xfe00000000000f1ffffffffff0f1ffffc719c50f1c719ffffc50f1ff19ff19ff0f1c7f9c7f9fd0f1ff1fff1fc70f1c7ffc7ffc5
  | 2, 4 => 0xf1ffffc719c50f1ff19c719ff0ffff1fc719c70fe0000000000fffc719ffffff0f1c719ffffc50f1c719ff19ff0ffc719ff1fc7
  | 2, 5 => 0xf1ff19ff19c7fffc7ffc7ffc50f1c7ffc719c50f1c719c7ffc50ffc71fc71fc50fe001e001e000fe0000000000fffffffc719ff
  | 2, 6 => 0xffffffffffff0ffff1fff1fc70ffc719c719c50fff81ff81e060fe38063806020fe00000000000f1ff1fc719c50f1c719ff1fc5
  | 2, 7 => 0x7000001f90000001f801fef00000007e1f900000000701f900000000001f8000000000000000000000000000000000000000
  | 2, 8 => 0x70000000000007000701c10000000070000ffe00fe00fff8f0000e000e1f80fe001e001ff8001f8000001fef0007e00001f9
  | 2, 9 => 0x7000701f900007000001f800000000701f800000000001f800007000701c1000000000000000007000701c100007000701c1
  | 2, 10 => 0x7000701c1f0000e007e0380fff81e07e006000000007e0000000000000000000000000000000007e007e1f9
  | 2, 11 => 0x1f8000070007e1c100007000701f9000000007e1f800007e007e1f9000070007e1c1000000007e00000007000701c1
  | 2, 12 => 0xf0007e000e0380fe07e1f81e0600007e00000000000000000000000070007e1f9000000007e1f800007000701f9
  | 2, 13 => 0x7000701f900000000001f800007e00701c100007e00001f800007e007e1f900007e00701c100007e000000000007000701c1
  | 2, 14 => 0xf01f81ff81e06f00000000000000007e007e1f900007e007e1c100007e007e00000007e007e00000007e00701f900007e00001f8
  | 2, 15 => 0xf0007e007e000f0007e00001f8f0007e0000000f00000007e1f8f00000007e000f0007000701f9f0000000001f8f0007000701c1
  | 3, 0 => 0xf0007e007fff9f0e07fe07fff9f0e07e607e7f9ffffffe07e1ffffe07e1fffffff01fffffffffff0007fe07fff9f0007e007e1f9
  | 3, 1 => 0xf0e3fe63fe7fbf0e07e007e1f9f0e38e638e63af0e3fe638e63af0e38e63fe63af0e38e638e7faffe07fe07fff9f0007fe07e1f9
  | 3, 2 => 0xf0007e007e1f90f1c719c719fd0f000000001f80f1c719c719c50f000000000000f1c719c719c50f1c719c719c5001c001c001fc
  | 3, 3 => 0xf0007e007e1f90f1c719c7f9c50f0000007e0000f1c719c719c50f000000000000f1c719c719c50000001c7f800f01c7e1c7e1fd
  | 3, 4 => 0xf1c7f9c719c50f007e00000000f1c719c719c50f00000000000001c7f80000000f1c719c7f9fdf0007e1c7f9f9f0007e007e1f9
  | 3, 5 => 0xff1c7f9c7f9fdff007e007e1f9ff1c719c719c5ff000000000000f1c7f9c7f9c50f1c7f9c719fdf01c7f807e1f9f0007e007e1f9
  | 3, 6 => 0x1f80000000000000000000000000001f801f8001c001f801c4ffe07fff800010000001f8000000000000000000000000000000
  | 3, 7 => 0x1f8001c001c001c400007fe07fe010000000000000001f801f80000001f8000001f8001f801c001c4ffff80007fe01
  | 3, 8 => 0x1f81ff81ffe001f801f801fe001f801f80000001f8000001f8001f8000000000000001f801f80000001f80000001c001c001fc
  | 3, 9 => 0xffffffe0001ff0f1ff19f801fff0ff8e7f801feffff801ffffffffe0001ffffff0f1f801ff19fff0ff801f8e7fe001ffffffffff
  | 3, 10 => 0xf0e38e7f8e63af01f8e1f8e1fe0fff81ff81ffe0fff81ff81e060fe0000000000001f81ff801fe001f801f81ffeffffffff801ff
  | 3, 11 => 0x701ff01c1ffff8fff8fffef0ffffffffffff0ff8e7f8e7fef0ff801f801fef0e38e638e63af0e0000000000f0ff8e638e63a
  | 3, 12 => 0x1ff1800001ff01ff01ff001f801f801fe00007000701f900000000001f800007000701c10000000000000001ff000701c1
  | 3, 13 => 0x701ff19f900007000701f900007000701f90f1c719ff19c50f00001f800000f1c719c719c50f000000000000f1c719c719c5
  | 3, 14 => 0xf00000000000001ff18000000001ff01ff19ff001f801f801fe001f801ff19fe001f801f801fe001f801f801fe0f1c719ff19fd
  | 3, 15 => 0x1ff19f801fe001f801f801fe0f1ff19c719fd001ff180701f900007000701f90f1ff19c719c50f1f8000000000f1c719c719c5
  | 4, 0 => 0xf1f801f801fe0f1c719c719fd0f007000701f90f1c719c719c50f000000000000f1ff19ff19c5001ff19ff01ff001f801f801fe
  | 4, 1 => 0xf1ff19f801fe0f1ff19c719c50f1ff180000000f1f801ff19fe0f1c719ff19c50f00001ff18000f000000000000f1ff01ff01ff
  | 4, 2 => 0xf0007e007e1f9f0007e007e1f9001c701ffe1c50000001ffe0000ffff1fff1fff0fe00000000000f1ffffffffff0f1ff19ff19ff
  | 4, 3 => 0x1ffe1c701c5001ffe0000000001ff01ffe1ff001f801f801fe001f801ffe1fe001f801f801fe001f801f801fef0007e1ffe1f9
  | 4, 4 => 0xf0007e007e1f9f000000000000001ffe1ff01ff001f801f801fe001ffe1f801fe001f801f801fef01ffe007e1f9f0007e007e1f9
  | 4, 5 => 0xff1fff9fff9ff0f1fff9ff19ff0f1fff9c719c50f1ff19fff9ff0f1c719fff9c5f01ffe1ffe1fff01f801f801fe
  | 4, 6 => 0x1fffe0001ff00000000000000000001f80000000000007e0000000001c71800ffe00000001ff001ffffffffff0000000000000
  | 4, 7 => 0x1ffffffffff0000001fffe000000001f80000000000007e00000000000000000000001f80000000000007e0000000001c71800
  | 4, 8 => 0xffe07fe07fe01ffe07fe07fe010f00719fffe01f0e00e7fffe00ffe0001ffffffffe0001ffffff0f00001ffffc5f0e0001fffe3a
  | 4, 9 => 0xf0e0000000000f0e38e638e63af0000e1fffe380fff81ffffe060fff81ff81e060fe00000000000fff81ff81e06ffe07fffffe01
  | 4, 10 => 0x7000701c1000000000000000007000701c1ffff8fffffe3ef0ffffffffffff0e38e7fffe3af0e0001fffe00f0e38e638e63a
  | 4, 11 => 0xf00000000000001c718000000001c701ffffc50000001fffe00001c001ffffc40000001fffe000000701ffffc10000001fffe00
  | 4, 12 => 0x1c719fffe000000001fffe000f1c719ff19c50f1c719c7f9c5001c71807e1c10f1c719c719c50f000000000000f1c719c719c5
  | 4, 13 => 0xf1c719ff19c50f1c001f801c40f1c719c7f9c50f0070007e1c10f1c719c719c50f00000000000001c719ffffc10000001fffe00
  | 4, 14 => 0xf1ffffffffff0f1c719ffffc50f1c719fffe000f1c719c719c50f1c7180000000f1c001ffffc40f00701ffffc10f00001fffe00
  | 4, 15 => 0x1fffe0000007000701f900007000701f90000001fffff80000001fffe000000001fffe000ffff1fffffc70fe0000000000
  | 5, 0 => 0x1fffe0000007e1fffe000000001fffe00f0007e007e1f9f0007e007e1f900007e1c719c100007e00000000000701fffff9
  | 5, 1 => 0xf1c7f9c719c50f1c719fffffdf0007e1fffff9f0007e007e1f9f000001fffe00f0007e007e1f9f00000000000000007e1ffffc1
  | 5, 2 => 0x1f801fffe000000001fffe00001f801f801fe001f801f801fe001f800000000ff1c7f9fffffd0f1c7f9ffffc5
  | 5, 3 => 0x1fffe00001f801f801fe0000000000000f0ff8e7fffffe001f801fffffe001f801f801fe0000001fffe00001f801f801fe
  | 5, 4 => 0xf1f801f801fe0f1c719c719c50f000000000000f1ff19ffffc50f1ff19ff19ff0f000000000000f1ff19c719c5001ff01ffffff
  | 5, 5 => 0xf01ffe1fffffff0007e007e1f90f1ff19ffffff0f1f801fffffe0f1c719ffffc50f00001fffe000f1ff19ff19ff
  | 5, 6 => 0x1fffe000000001f80000000000007e00000000000000000000001f80000000000007e0000000001c7180000000000001ffffff
  | 5, 7 => 0xffe07fe07fe010f1fffe071801f0ffffe00e600ffffffe0001ffffffffe0001ff0f1fffe0001c5f0ffffe00003a001ffffffffff
  | 5, 8 => 0xf0ffffe000000f0e38e638e63af0e0000000000f01fffe00e0380fffffff81e060fff81ff81e060fe0000000000ffffffe07fe01
  | 5, 9 => 0x1fffe000000001fffe0701c1001fffe00000000007000701c10000000000000ffffffff8fe3ef0ffffffffffff0ffffe38e63a
  | 5, 10 => 0xf00000000000001ffffc719c1001fffe000000001ffffc71800001fffe000000001ffffc701c5001fffe000000001ffffc001c4
  | 5, 11 => 0xf1fffe0000000f1c719c719c50f00001c718000f1ff19c719c50f1f801c001c40f1c7f9c719c50f007e00701c10f1c719c719c5
  | 5, 12 => 0x1fffe0000000ffffffff1fc70fe00000000000f1ffffffffff0f1ffffc719c50f1ffffc718000f1ffffc001c40f1fffe0701c1
  | 5, 13 => 0x1fffe000000001fffe07e000001fffe000000001fffe0701f9001fffe00000000007000701f9001fffe0001f8001fffe000000
  | 5, 14 => 0xf1ffffc7f9c50f1ffffc719fdf01fffe07e1f9f01fffe000000f0007e007e1f9f0007e007e1f9f000000000000001fffe07e1c1
  | 5, 15 => 0x1fffff801fe001fffe000000001f801f801fe001f801f801fe0000000000000001fffff80000001fffe000000ff1ffffc7f9fd
  | 6, 0 => 0xf000000000000f1ffffff19c50f00001f80000001ffffff01ff001fffe000000001f801f801fe0000000000000f0ffffff8e7fe
  | 6, 1 => 0xf0007e007e1f90f1ffffff19ff0f1fffff801fe0f1ffffc719c50f1fffe0000000f1ff19ff19ff0f1f801f801fe0f1c719c719c5
  | 6, 2 => 0x1fffe000000000000000f0ffffffffe3a001fffffffe00001fffe0000000000001fffe000000000000000f01ffffffe1ff
  | 6, 3 => 0xf1ffffc719c50f1fffe0000000f1c719ffffc50f00001fffe000f1c719c719c50f00000000000001ffffffffc1001fffe000000
  | 6, 4 => 0x1fffe0000000000001fffe00001f801f801fe0000000000000f01fffffffff9f0007e007e1f90f1ffffffffc50f1fffffffe00
  | 6, 5 => 0xf1ffffffffff0f00000000000001ffffffffff001fffe0000000000001fffe00001f801f801fe0000000000000001fffffffffe
  | 6, 6 => 0xffff81ff81e06ffe07fe07fe01ffe00e600e600ffffffe0001ffffe38e600003affe0001ffffffffe000038e63affe0000000000
  | 6, 7 => 0xfffc719c719c5fffc718000000ffe0001c71800ffe0000000000fffc001c001c4ffe07000701c1ffe38e638e63affe000038e600
  | 6, 8 => 0xffe07e007e1f9ffe07e0000000ffe000007e000ffe0000000000ffe07000701f9ffe00000001f8ffe0000000000ffe0000000000
  | 6, 9 => 0xffe0000000000fffffe1ffe1fffffff19ff19ffffff801f801feffff800000000ffe0001f80000ffe0000000000fffc7f9c7f9fd
  | 6, 10 => 0xfffffffc719c5ffffffe000000ffff801fffffeffe07e1fffff9fffc719ffffc5ffe0001fffe00ffe0001f80000ffe000007e000
  | 6, 11 => 0xffffffffffe00ffffffff801feffffffe07e1f9
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4b604b60d8000c308c308c00001862186218000900a900a00000024a024a0000049204920d800049200000900000000492048
  | 0, 1 => 0x332000049216f332000000012713000000001052020000000022000db6adb6ad8000db6a924a90000924adb6a48000d920d920d8
  | 0, 2 => 0x66900bb01e060660001201406554024a06de0155400004db44955400000494011500000041001404000000840033249200001b7
  | 0, 3 => 0x666000169b46e666000128b42e606db6afbeefa606186238e63a606000069a46a606000028a42a6060000208422600000008a028
  | 0, 4 => 0x222d921f921fe222000169216e7104b604fe1f971000004da169170c309c719c5170000145114517000010411051100000450141
  | 0, 5 => 0x776db6bffffff776db6bb6dfb777600016db56f776000124952757400016db54d444924bfffe4844400016db44837200016d316f
  | 0, 6 => 0xabb01e900a060ab2014000006ddc049404940199806de024a019984db4000091998049400000119004100000018080084000000
  | 0, 7 => 0xe0e28a428a43aa0afbeedb6afaa0a38e618623aa0a69a40000b2a0a28a4000032a0a2084000022a0008a00000300ef2015201406
  | 0, 8 => 0xb104da00001b11f145114511c51b1c718c309c51b145100001851b104100001051104500000181aab69b40000b6aab28b4000036
  | 0, 9 => 0x889fffe924a908896db40000903b36d300001b722369216921fe223f920d921fe22369200001b6f104da04da1f9b104fe04b61f9
  | 0, 10 => 0xfff6db56db5fffff2495249527ccd6db56db4d8bbbfffedb6bffbbbb6dedb6b6fbbb6db40001b7bbb24940001279b96db4000195
  | 0, 11 => 0xc0cdbeedbeed8c0c18e618e618c0c02ce02ce00c0c00c600c600c0c0084008400c0000c000c0000cc901e901e000cc001e001e00
  | 0, 12 => 0x1d0c718c718c11d006180618011d004100410011100600060001ccc02de02de00ccc00de00de00e0e28e600c632e0e00c628e62a
  | 0, 13 => 0x88806de024a005d4065a06de01444924adffe48444024a06de00d104fe04fe0d9d1006c006c0011f147180619851f00619471945
  | 0, 14 => 0xddcdffedffed9ddcddb4ddb4d9ddc96de96de01ddc06de06de01ddc06d406d401ddc04940494019d806de065a01888dffe924a90
  | 0, 15 => 0xe386638661a00eb00eb00e0200e300630060200e2004200402fff6ffe06dfb76676b6a06dfb6ffe06df6fff6faaa06df6b6b6e
  | 1, 0 => 0x1f186198618051f1c5198019851f18019c519450e18019801804c0e30c630c6020ce301e301e02a0e38a630063260e300638a62a
  | 1, 1 => 0xefb25fb25e060efb01fb01e060efb015b014060ef2015201406089b01e900a00044900bb01e000e3b019b01806023b001b00006
  | 1, 2 => 0x8efb09fb01e067ffb01ffdbf6f799b01eddab696efb01fb8be2e4efb01fb09e062efb01fb01e260effb7ffb7ede0ef6b756b74de
  | 1, 3 => 0xe000080008020dffb6dfb6de07d33b6c1b6c007cefb2dfb2de06cefb0dfb0de06bfffdbfb01fb7b54ddabb01fb1aefb8bfb01e36
  | 1, 4 => 0x80838e6104210606386238e63ae0418e238e638404104238e608e0238e038e03a202382038203ae004be04be0f8e0008e008e038
  | 1, 5 => 0xe0e38e630c632e0e30c638e62ae0e38a438a43ae0e28e428e43ae0e2084208422c0c38e638e618a0a38e638623ae0838e618e238
  | 1, 6 => 0xf3e38e638e73fe0efbeefbeefae0ee38ce38ce2e0eb8eeb8ee3ae0e3aee3aee3ae0e79e638e6bae0e38e679e67ae0e38e638e63a
  | 1, 7 => 0xfbf7df638e7bf5b5555238e78deaf38f638e63ef9e3cf638e63bf7e38e77df77f97838e7555355e6e38e738f63ef5e38e63cf63b
  | 1, 8 => 0xeeffbfffbfefeeefb8ffb8fe3eeefb09fb09e26eef2095209426ee188f988f83cfde3efe3efe3b3d23e383e383bece38fe38fe3a
  | 1, 9 => 0x11047004701c11104700060181110060047014111045004501c111004000401010004700020080000020047004000041004101c0
  | 1, 10 => 0x11e77067707c31d047184719c11b147104701c517047014711c5110df6adf6bd91104f604f61d91104f204f21d9110c708c709c1
  | 1, 11 => 0x110c701c701c1c2dc1c7c1c7c41b1c511c101c5171c101c511c5021c101c101c40210001000104001c1008000800008001c10040
  | 1, 12 => 0x408209c7184004000010410000008208820800131c701c701c5131c501c501c513147014701c51310401040105111c700c701c1
  | 1, 13 => 0x150c709c719c11508609c7194115047014711c11500401041101110c708c709c1a4aaaadc718721d08619c718411708209c71945
  | 1, 14 => 0x1910410040101687c718aaacaa1d1c7188618811b1c718820985081c7188208800810410000000171c709c719c5061c309c719c4
  | 1, 15 => 0x1f104110411051d1c719c719c10c1c719c718c01b1c719c709c50a1c719c309c4191c718c709c1191c71886098119147104701c1
  | 2, 0 => 0x1f147110611851f106114711451f145114511c51f11c731c731d1f184198419051f106190619051f145110411851f10411451145
  | 2, 1 => 0x1f1c719c719c51f18619c719451f186198619051f1c711c711c51f1c511c511c51f1c5118411851f18411c511451f147114711c5
  | 2, 2 => 0x1f1cf39c719d51f1c719cf39cd1f1c719c719c51f1c719c719c51f1c719c719c51f1c719c719c51f1c7198619851f1c719c719c5
  | 2, 3 => 0x1f704112415071f1df7bdf7bdd1f1df7bd75bd51f1d75bdf7bcd1f1df39df39dd1f1cf79cf79dd1f1d71bd71bc51f1c75bc75bc5
  | 2, 4 => 0x9f9efbdc719d53f3ef39c719f71fbe71dc719c71fb24150411077f7c719efbdef5f5c719efbdcd3f3c719ef39ef1f7c719e71dc7
  | 2, 5 => 0x1f3f719f719c7dfdc7dfc7dfc59f9c7dfc75bc55f5c75bc7dfc51fdc71fc71fc51fd041f041f051fd0415041505bfbefbdc719f7
  | 2, 6 => 0x1ffff7fff7fdf1fff71ff71fc71ffe71de71dc71ffb41fb41f071ff34173417071ff24152415071f9f71fd71bc51f5d71bf71fc5
  | 2, 7 => 0x3104d204921f922249216921fe71049204da1f931049204d21f920049204921f8200000000012000049200000900000000492048
  | 2, 8 => 0x4f2002009011047004f21c900002004f2048ecc49fe49fff8e0049e049e1f82cc493e493ff822369204921feb104da04921f9
  | 2, 9 => 0x3104f204f21f93104f204f21f93104f204f21f93104d204d21f931047004701e131004000401211104f204f21d91104f204701d1
  | 2, 10 => 0x510040004810111047404741c1e000ae04fe0784ab22544fe04e40002404fe048400000004800000002400240003104f604f61f9
  | 2, 11 => 0x7104d204da1f95104f604fe1d93104f604f61f96004b604fe1f85104f604fe1d951047404fe1c951006404fe14951047004781c1
  | 2, 12 => 0x9100480040101e004fe00ae0b88664fe12254968004fe002409080004800000007104f604fe1f97104f604fe1f97104f204fa1f9
  | 2, 13 => 0xb104fa04f21f9b104da04d21f99104fe04f61d9a004fe04b61f89104fe04f61d99104fe04741d19104fe006419191047804701c1
  | 2, 14 => 0xf10948a948b21f100480048121f104fe04fe1f9d104fe04fe1d9d104fe04fe1d9c004fe04fe0d8b104fe04f61f9b104fe04f61f9
  | 2, 15 => 0xf104fe04fe1f9f104fe04fe1f9f104fe006c1b1f104fe04fe1f9f1006c04fe169f104fa04fa1f9f104da04da1f9f1047804781e1
  | 3, 0 => 0xf544fea4ffff9f1c4fee4feff9f1c4fe64fe7f9fbb6ff44fe1fff764fe16ff5fff10dfeadfebf9f104fea4febf9f104fe04fe1f9
  | 3, 1 => 0xf1e7fe67fe7fbf1e6fe46fe5fbf1e3ce63ce73be0e7fe63ae6bae0e3ae67fe67ae0e79e679e7fafdc4ffe4ffff9f984ffe4febf9
  | 3, 2 => 0xf314fe14fe1fd3f1cf39cf39fd3f14d314d31fd3f1c719c719e53f104110411251f1cf39c719d51f1c719cf39cd221c921c921fc
  | 3, 3 => 0xf10cfe8cfe9f95f1c759cff9cd5f106514ff14d5f1c719c799c55f104110491051f1c759c759c54408249cff848f31cfe1cfe1fd
  | 3, 4 => 0x9f1cff9c759d59f14ff10651959f1c799c719c59f10491041105881cff88248907f1cf79cff9fdf50cfe9cff9f9f504fe14ff1f9
  | 3, 5 => 0xff1cff9cff9fdff14ff14ff1fdff1c799c799e5ff10491049125df1cff9cff9ddbf1cff9cf79fdf91cff8cfe9f9f914ff04fe1f9
  | 3, 6 => 0x1f9209000900012000000000200d921f921f8021d101f921cc9989495f920490009001f9204800000012000000009000900000
  | 3, 7 => 0x22369216921fe223e101e101e6223224b224b262232001200126001f921f920d8201f920d921f8021f921d101d4555f920949491
  | 3, 8 => 0x223f92bf92bfe223f921f921fe223f921f921fe223f921f921fe223f921b001b6223f921f921fe223b001f9216e223e921e921fe
  | 3, 9 => 0xbbb6db52001b73b3fd31f921ffa2bf9a5f921fe777f921fdb5ff77720016db56f373f921fd31ff627f921f9a5fe223fb6bfb6bfe
  | 3, 10 => 0xe0eb8e7f9e67ae23f9e1f9e1fe2eff93ff93ffe2efb01fb01f262ef20152015262abf93ff92bfe267f92bf93ffebbbfdb5f921ff
  | 3, 11 => 0x110d701ff21c9eeff9fff9fffee2ffbeffbeffee2ff9e7f9e7fee2ff9a5f9a5fee2f38e738e73ee2f2085208526e0ff9e6b8e6ba
  | 3, 12 => 0x409209ff3848333ff21ff21ff333fd21fd21ff3336f216f21ff3336d216d21ff33367016701e73332401240127111ff20d701d1
  | 3, 13 => 0x350df29ff39f93504f216f31f9310df28df29f91f1d719ff39cd1f19411fd314d1f1c719e719c51f104112411051f1d719d719c5
  | 3, 14 => 0x1f12411041105081ff38920890373ff29ff39ff373fd21fd31ff263fb29ff39fe263f921fd31fe223fb29fb29fe3f1df39ff39fd
  | 3, 15 => 0x2a3ff39fb29fe2a3fd31f921fe3f1ff39df39fd391ff38df29f93916f304f21f91f1ff39d719d51f1fd319411951f1e719c719c5
  | 4, 0 => 0x3f3fd31fd31ff3f3ef39ef39ff3f36f316f31ff3f3e719e719e73f324112411271f1ff39ff39dd3b3ff39ff29ff3b3fd31fd21ff
  | 4, 1 => 0x3f3ff39ff39ff3f3ff39f719f73f3ff39b619b73f3ff39ff39ff3f3f719ff39ef3f3b619ff396f3f3b619b619273f3ff31ff31ff
  | 4, 2 => 0xf104fe16fe1f9f10dfe0dfe1f9531d741ffe1cd4009241ffe0483ffff3fff3fff3ff24152415273f3ff7bff7bff3f3ff39ff39ff
  | 4, 3 => 0x931ffe1d741d5801ffe0924090733ff61ffe1ff733fd21fda1ff623fb61ffe1fe623f921fda1fe223fb61fb61fef10dfe1ffe1f9
  | 4, 4 => 0xf336fe16fe1fff332481248127b33ffe1ff61ffb33fda1fd21ffa23ffe1fb61fea23fda1f921fef11ffe0dfe1f9f116fe04fe1f9
  | 4, 5 => 0xff3fff9fff9ffbf3fff9ff79ff9f1fff9d759d57f3ff79fff9ff5f1d759fff9cdf33ffe1ffe1fff33fda1fda1ff
  | 4, 6 => 0x44449212494904440001249400000924bfb6a48400924adfea48040924bd75a40332924a924b27000db6adb6ad8000924a924a00
  | 4, 7 => 0x444db6bfffed8444924bfffe48444924bfffe48444924bfffe48444924bb6de004449001fdb44844402416ff4484448209e79c40
  | 4, 8 => 0xddc06df26de01ddc96de96de015d4965bfffe49c4c92cffffe48776924bffff6f77600016db56f574924bffff4d646924bfffe6a
  | 4, 9 => 0xe4e2085249422e0ebaeebaee3ae449aebfffe784efb25ffffe4e4efb01fb49e064ef20152494060efb25fb25e06ddc96dffffe49
  | 4, 10 => 0x55447016795c15540401249501110d74ad74bc1eefbafffffe7ee4efbeffffefae4ebaeffffe7ae4eb2cffffe6ae4e38e73cf63a
  | 4, 11 => 0x1f10411041105081d75a924a80575d74bffffcd575964bffff4d465d34bffffcc465924bffff4c554d74bffffc9554964bffff49
  | 4, 12 => 0x4c5d75bfffec84c5965bfffe481f1d75bff7bcd5f1d75bdffbcd591d75adfebc91f1d75bd75bc51f1965b965b051f1c719c719c5
  | 4, 13 => 0x5f5d719ffbdcd5f5d511fdb5cd5f5c759effdcd5f547516ff5cd5f5c719e79dc55f504112495055d5d75bffffc95d5965bffff49
  | 4, 14 => 0x5f5df7bffffdd5f5d75bffffcd5f5d75bffffcd5f5d75bf7dfc55f5d75bb6df855f5d75bffffcd5f5d75bffffcd5f5965bffff4d
  | 4, 15 => 0x754964bffff697544f216fb5f9310df6adf6bf9644db6bfffff8644924bffff68444db6bfffed85fff75fffffcf5ff2415249507
  | 5, 0 => 0xd5496cbffff49c44dfebfffed8c4496cbfffe48f10dfeadfebf9f104fe04fe1f9950dfebd75bd1800dfea924a90754df6bfffff9
  | 5, 1 => 0x9f1dffbd75bd57f5df7bfffffdf54dfebfffff9f54dfebfffff9f5496cbffff69f544fe16ff5f9f540481249521d54dfebffffd9
  | 5, 2 => 0x6672001249526445fb6bfffed8445b24bfffe48223fb6bfb6bfe223f921f921fe001fb6a924a90ff5dffbfffffddf5dffbffffdd
  | 5, 3 => 0x777b64bffff6f777fd21fdb5ff7772401249527e6ffbeffffffe667fb6bfffffe667fb6bfffffe667b24bffff6e667f921fdb5fe
  | 5, 4 => 0x7f7fd31fdb5ff7f7e719e79de77f724112495275f5ff7bffffdd3f3ff7bff7bff3f3b65bb65b271f1ff7bd75bd5777ff6bffffff
  | 5, 5 => 0x8892494000000f77ffebfffffff776fe16ff5ff7f7ff7bffffff7f7ff7bffffff7f7f75bffffef7f7b65bffff6f7f7ff39ffbdff
  | 5, 6 => 0x889fffe924a90889fffe924a90889fffe924a90889b6de924a00889fdb49000908896ff4024090889e79c8208808892494492048
  | 5, 7 => 0xddd26de06de019d9fffe965a91c8dfffe92ce90bbbfffe924bb7bbb6db40001b79b9fffe924b95a8bfffe924ab2889fffedb6ad8
  | 5, 8 => 0xe8ffffeb2ceb2e8f3cf638e63ae8f2494208422e89fffe9aeab88efffffb25e968efb49fb01e068ef2495201406dddfffe96de91
  | 5, 9 => 0x8a9ffff924b94999fffed74bd1999fffe964b9199967944701c19992494040101eefffffbafebee8ffffefbeefae8ffffebaeeba
  | 5, 10 => 0x9f924950411059d9ffffd75bd19d9ffff965b918c9ffffd75ad08c9ffff965a909b9ffffd74bd59b9ffff964b958a9ffffd34bd4
  | 5, 11 => 0x9f9ffff965b959f9f7dfd75bc59f9b6dfd75b459f9ffbdd719d59f9fdb5d511d59f9effdc759d59f96ff54751d59f9e79dc719c5
  | 5, 12 => 0x889fffedb6ad89fffffff75fd79ff24952415079f9ffffdf7bdd9f9ffffd75bd59f9ffffd75bd59f9ffffd75bd59f9ffffd75bd5
  | 5, 13 => 0xd99fffe96cb91c89fffedfead8c89fffe96ca90b99fffedf6bf9b99fffe964bb1b996fb44f21f9a89fffedb6bf8a89fffe924bb0
  | 5, 14 => 0xdf9ffffdffbddbf9ffffdf7bfdf99fffedfebf9f99fffe96cbb1f99fffedfebf9f996ff44fe1f9f992494048121d99fffedfebd9
  | 5, 15 => 0xaabfffffb6bfeaabffffb24bb6aabfffffb6bfeaabfdb5f921feaab2495200126889fffffb6ad8889ffffb24a90ff9ffffdffbfd
  | 6, 0 => 0xbfb24952411279f9ffffff7bdd9f9b495fd314dbbbffffff6bffbbbffffb64bb7bbbfdb5fd21ffbbb2495240127eaffffffbeffe
  | 6, 1 => 0xfbb6ff56fe1ffbfbffffff7bffbfbffffff7bffbfbfffff75bf7bfbffffb65bb7bfbffbdff39ffbfbfdb5fd31ffbfbe79de719e7
  | 6, 2 => 0xdddb6dfffff49ddd2495249501ecffffffffefaccdfffffffed8ccdffffb6de90ccdb6dffffe48ccd2495249400fbbffffffebff
  | 6, 3 => 0xdfdfffff7dfd5dfdffffb6df95dfdf7dfffffcddfdb6dfffff4ddfde79de79dc5dfd2495249505dddffffffffd9dddffffb6df91
  | 6, 4 => 0xeefffffb6dfb6eefb6dfffff6eeeffdb5fdb5feeef2495249526fddfffffffff9fdd6ff56ff5f9dfdffffffffdddfdffffffffdd
  | 6, 5 => 0xffffffffffffffff2495249527ffffffffffffffffffffb6dfb7fffb6dfffff6fffffdb5fdb5fffff2495249527eeffffffffffe
  | 6, 6 => 0xfffb49fb49f27fff26df26df27fff24d724d727fff6db52495b7fff2cb5249537fff24956db56ffff24952cb52ffff2495249527
  | 6, 7 => 0xfffe79de79de7fffe79da69da7fffa69de79d67fffa69da69d27fffe595e595e7fff67956795e7fff3cf73cf73ffff34d73cf72f
  | 6, 8 => 0xfff6ff56ff5fffff6ff526d5b7fff26d56ff56ffff26d526d527fff6fb56fb5fffff6db56db5fffff6db52495b7fff24956db56f
  | 6, 9 => 0xfffb6dfb6df27ffffff5fff5fffffffbdffbdffffffdb5fdb5ffffffdb5b495b7fffb495fdb56ffffb495b49527fffeffdeffdff
  | 6, 10 => 0xffffffff7dff7fffffffb6dfb7ffffffffffffffffffffffffffffff7dfffffeffffb6dfffff6ffffb6dfffff6ffffb6dfffff6f
  | 6, 11 => 0xfffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 859 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_840 : ∀ i, 840 ≤ i → i < 859 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 19 840 = true)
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
private theorem wjoin_816_859 : ∀ i, 816 ≤ i → i < 859 → wireDOK i = true := range_split wcheck_816 wcheck_840
private theorem wjoin_0_96 : ∀ i, 0 ≤ i → i < 96 → wireDOK i = true := range_split wjoin_0_48 wjoin_48_96
private theorem wjoin_96_192 : ∀ i, 96 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_96_144 wjoin_144_192
private theorem wjoin_192_288 : ∀ i, 192 ≤ i → i < 288 → wireDOK i = true := range_split wjoin_192_240 wjoin_240_288
private theorem wjoin_288_384 : ∀ i, 288 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_288_336 wjoin_336_384
private theorem wjoin_384_480 : ∀ i, 384 ≤ i → i < 480 → wireDOK i = true := range_split wjoin_384_432 wjoin_432_480
private theorem wjoin_480_576 : ∀ i, 480 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_480_528 wjoin_528_576
private theorem wjoin_576_672 : ∀ i, 576 ≤ i → i < 672 → wireDOK i = true := range_split wjoin_576_624 wjoin_624_672
private theorem wjoin_672_768 : ∀ i, 672 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_672_720 wjoin_720_768
private theorem wjoin_768_859 : ∀ i, 768 ≤ i → i < 859 → wireDOK i = true := range_split wjoin_768_816 wjoin_816_859
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_576 : ∀ i, 384 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_576
private theorem wjoin_576_768 : ∀ i, 576 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_576_672 wjoin_672_768
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_384_768 : ∀ i, 384 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_768
private theorem wjoin_0_768 : ∀ i, 0 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_768
private theorem wjoin_0_859 : ∀ i, 0 ≤ i → i < 859 → wireDOK i = true := range_split wjoin_0_768 wjoin_768_859
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 859 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_859 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 859 then wireAt i else 0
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
private theorem z4_c0 : span (Z 4) 22 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 22 → Z 4 i = true := span_ok z4_c0
private theorem z4 : ∀ i, 0 ≤ i → i < 22 → Z 4 i = true := z4_b0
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
private theorem z5_c13 : span (Z 5) 2 416 = true := by decide +kernel
private theorem z5_b13 : ∀ i, 416 ≤ i → i < 418 → Z 5 i = true := span_ok z5_c13
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 5 i = true := range_split z5_b4 z5_b5
private theorem z5_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 5 i = true := range_split z5_b6 z5_b7
private theorem z5_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 5 i = true := range_split z5_b8 z5_b9
private theorem z5_m0_5 : ∀ i, 320 ≤ i → i < 384 → Z 5 i = true := range_split z5_b10 z5_b11
private theorem z5_m0_6 : ∀ i, 384 ≤ i → i < 418 → Z 5 i = true := range_split z5_b12 z5_b13
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 5 i = true := range_split z5_m0_2 z5_m0_3
private theorem z5_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 5 i = true := range_split z5_m0_4 z5_m0_5
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5_m2_1 : ∀ i, 256 ≤ i → i < 418 → Z 5 i = true := range_split z5_m1_2 z5_m0_6
private theorem z5_m3_0 : ∀ i, 0 ≤ i → i < 418 → Z 5 i = true := range_split z5_m2_0 z5_m2_1
private theorem z5 : ∀ i, 0 ≤ i → i < 418 → Z 5 i = true := z5_m3_0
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
private theorem z6_c60 : span (Z 6) 7 1920 = true := by decide +kernel
private theorem z6_b60 : ∀ i, 1920 ≤ i → i < 1927 → Z 6 i = true := span_ok z6_c60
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
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 6 i = true := range_split z6_m1_8 z6_m1_9
private theorem z6_m2_5 : ∀ i, 1280 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m1_10 z6_m1_11
private theorem z6_m2_6 : ∀ i, 1536 ≤ i → i < 1792 → Z 6 i = true := range_split z6_m1_12 z6_m1_13
private theorem z6_m2_7 : ∀ i, 1792 ≤ i → i < 1927 → Z 6 i = true := range_split z6_m1_14 z6_b60
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m3_2 : ∀ i, 1024 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m2_4 z6_m2_5
private theorem z6_m3_3 : ∀ i, 1536 ≤ i → i < 1927 → Z 6 i = true := range_split z6_m2_6 z6_m2_7
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m4_1 : ∀ i, 1024 ≤ i → i < 1927 → Z 6 i = true := range_split z6_m3_2 z6_m3_3
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 1927 → Z 6 i = true := range_split z6_m4_0 z6_m4_1
private theorem z6 : ∀ i, 0 ≤ i → i < 1927 → Z 6 i = true := z6_m5_0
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
private theorem z7_c32 : span (Z 7) 20 1024 = true := by decide +kernel
private theorem z7_b32 : ∀ i, 1024 ≤ i → i < 1044 → Z 7 i = true := span_ok z7_c32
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
private theorem z7_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 7 i = true := range_split z7_m0_0 z7_m0_1
private theorem z7_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 7 i = true := range_split z7_m0_2 z7_m0_3
private theorem z7_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 7 i = true := range_split z7_m0_4 z7_m0_5
private theorem z7_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 7 i = true := range_split z7_m0_6 z7_m0_7
private theorem z7_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 7 i = true := range_split z7_m0_8 z7_m0_9
private theorem z7_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 7 i = true := range_split z7_m0_10 z7_m0_11
private theorem z7_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 7 i = true := range_split z7_m0_12 z7_m0_13
private theorem z7_m1_7 : ∀ i, 896 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m0_14 z7_m0_15
private theorem z7_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 7 i = true := range_split z7_m1_0 z7_m1_1
private theorem z7_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 7 i = true := range_split z7_m1_2 z7_m1_3
private theorem z7_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 7 i = true := range_split z7_m1_4 z7_m1_5
private theorem z7_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m1_6 z7_m1_7
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m2_2 z7_m2_3
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7_m5_0 : ∀ i, 0 ≤ i → i < 1044 → Z 7 i = true := range_split z7_m4_0 z7_b32
private theorem z7 : ∀ i, 0 ≤ i → i < 1044 → Z 7 i = true := z7_m5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c0 : span (Z 8) 32 0 = true := by decide +kernel
private theorem z8_b0 : ∀ i, 0 ≤ i → i < 32 → Z 8 i = true := span_ok z8_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c1 : span (Z 8) 16 32 = true := by decide +kernel
private theorem z8_b1 : ∀ i, 32 ≤ i → i < 48 → Z 8 i = true := span_ok z8_c1
private theorem z8_m0_0 : ∀ i, 0 ≤ i → i < 48 → Z 8 i = true := range_split z8_b0 z8_b1
private theorem z8 : ∀ i, 0 ≤ i → i < 48 → Z 8 i = true := z8_m0_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446744043640635392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744043640635392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446744043640635392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [5, 12]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [11, 15]⟩, ⟨.and, [6, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366366264861305433618981660393472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340282366366264861305433618981660393472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366366264861305433618981660393472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366366264861305433618981660393472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_114093__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340282366366264861305433618981660393472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (14 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y true) ≠ renamed (Fin.snoc y' true) :=
    ⟨fun i => (14 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_114093__k11.GateElim.gate_elim 6 renamed true u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18446744043640635392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18446744043640635392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_114093__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_114093__k11

theorem PEqualNP.Outside.V_meta_114093__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366366264861305433618981660393472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366366264861305433618981660393472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_114093__k11.Seven.upper, PEqualNP.Outside.V_meta_114093__k11.Seven.lower⟩
