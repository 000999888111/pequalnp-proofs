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

namespace PEqualNP.Outside.V_meta_110022__k11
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
def goal_63 : Nat := 0xfffff8c0fa000000fffff8c0fa000000fffff8c0fa000000fffff8c0fa000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(6, 38), (7, 39), (9, 25), (11, 27), (11, 43), (12, 28), (12, 44), (13, 29), (13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (16, 48), (17, 25), (17, 49), (18, 50), (19, 27), (19, 51), (20, 28), (20, 52), (21, 29), (21, 53), (22, 30), (22, 54), (23, 31), (23, 55), (24, 25), (24, 28), (24, 56), (26, 27), (26, 30), (26, 58), (32, 48), (33, 49), (34, 38), (34, 50), (35, 39), (35, 43), (35, 51), (36, 38), (36, 44), (36, 52), (37, 39), (37, 45), (37, 53), (40, 44), (40, 56), (41, 43), (41, 45), (41, 57), (42, 43), (42, 46), (42, 58)]
def r1sG : List Nat := [6, 7, 9, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 24, 26, 26, 26, 32, 33, 34, 34, 35, 35, 35, 36, 36, 36, 37, 37, 37, 40, 40, 41, 41, 41, 42, 42, 42]
def r2sG : List Nat := [38, 39, 25, 27, 43, 28, 44, 29, 45, 30, 46, 31, 47, 48, 25, 49, 50, 27, 51, 28, 52, 29, 53, 30, 54, 31, 55, 25, 28, 56, 27, 30, 58, 48, 49, 38, 50, 39, 43, 51, 38, 44, 52, 39, 45, 53, 44, 56, 43, 45, 57, 43, 46, 58]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [16651975929900, 38642511522598, 28767944256304, 28764103454745, 46278711974950, 40780967979824, 16605051366428, 16651976579372, 25353782307609, 28746470660400, 16643387300907, 25353815601180, 40858613917228, 25469595425067, 40863009547814, 45230688967723, 46244350930987, 45145024506923, 28763649485616, 16669206130732, 45179014293040, 40793852685104, 16673450569771]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 3
  | 4 => 13
  | 5 => 263
  | 6 => 1527
  | 7 => 968
  | 8 => 47
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x72e857af15f5b07f017edb06
  | 4, 0 => 0xf1c33cd6ef1a3e08c99de7dab43fadeeb0ceb8e7ae7ee029a0c8d37c6d9dc07d632cb97f336e073810ab194d09a63578099ce677
  | 5, 0 => 0x3e400e993a14ab293957eea638c3bc4f38362414380d8c09380ca947371b9e023710211535da731235d860ed3327120132e1eaa231b9002331726865304968912ea84aca2cd72e7d2c373f2d2a94a0df29632d0e291d4eae27d740212519f65324dc393f23274b6922e1ac47229e5e97210111c11fcacef91f7507e51f44884e1f139f521b9971b31b4cdb501abf751e189cbd2418638b8917d464ad17d0877414593a6013071dd610ac0b41104c2d4b0e45ba490e03b6f70d63644f0d0e9e8a0c11d5cb0ba7d48b0b6b192507be4be10779a136054eca9a0524cb0404524f4503e7b1c8030086590250cdd8024c7e510208b0e300f16c0800311a7e002e1a6a
  | 5, 1 => 0x7dde8ab87bcffc4d7ab2edb079feac8079f10ac37958961a792bedc57919f33f78bbb2337751ac1b7659f05b75df7b9a75bc4b03753ef4077477ff10732826c671bda6fc706284686f6e0dfe6e72abe36d77a54f6c0f71c16b4074a36b1dea5d6aa5edda69f5b50c67bfe85c6715631d66f10ee866ed54c865ada0c2651440c664c70ced64be07b6636940e2628fe5c4628606af62531cc8607a22f15fd9e9c25ece42d45eb419c95e56b7345de2224d5dbd06165ae885875aad5e135a264c1657bccbeb569fe1f953ea9fdc528151c7515079bc4f93d7634f29cdb14dd363904d53c5a14c69dfa949c51f3948ea7d8246e542c046cac04e42e77b073e7d6c75
  | 5, 2 => 0xc384c4c0c3158424c2b41934c1d4d811c11ae41bbff53bfebd451dd2bcade53dbb76ddf1bb1cee75bae08d45b8ad35a9b7f6d93fb7d063b9b7425994b2ac17a5b26c5613b21610e1b0b68054af500badaf4d8d93ad27ea52acf34604acb4530bac0c6652ab732be0aad510aaaab4a7e2a95c4826a94bc335a93448f7a905a175a8c6c99da84ab352a48b6fb9a362632ea28da8bea2225fa0a15a59d5a08841fe9ec341f99da1a9639c9bca5a9b7e3c4a990776459884b23a96886c7694f67c06947009749267c0679260c30b8fad1f348d278fcb8d1aa4e28bf471ab8a88da658a2382a189ffea1c88ca130186a5d56285e3529b859a1ad383ac1cfc808733c8
  | 5, 3 => 0xf5c12d1bf53c2347f3bfed5cf2f2f485f2f2dc26f17b722af1761959f1294082f0767b45f0737b31efc7a8c6ef09f74aeee9a7adee848075ec6f6203ec59d91eec1e00faea09f295e727e803e7135095e6a220ffe42e1373e2812333e1c0d2f1e16fe761e1528627ddffe39fdda78734dbfb5f39dad83f51da0f83d0d958fca6d9362a0ad8d8cc58d8b609b4d78afa0bd769ce4bd752a718d70623b0d6ceb016d5573ec0d52d8621d33f63f9d319a3e7d213862ed20766e8d133e190d0d574bfd0bd6664d0395319cfca5da9cd9dab0bcd1ee2a0cbdbcbf1cbaa6bf9cb655313cb139bd1cac1344eca077ba4c9567a8fc76b6c82c686c529c5f110c5c50eb80f
  | 5, 4 => 0xfec49683fe27306bfcf22200fcbe428afcb0b240fc147857f8ef0f50
  | 6, 0 => 0xaa819660a5bd7e10a450ed209f35a8909f03df409dde17509db0d92098ce866096438660951204c094735c20917890a08d010fd08cea77508c24c0a08b91fc5088fc13e087e210f087600ac0811448c0809d43707c40758076544d307178bee06fc084b06fbdb8d06dcd7ee06c73e9906b19df906aa428206a0f18c065d3d590623cba80606688705d132ca05a0c981058270f10578b830053de0eb0536a7c1052083e705200c0b04e74cd204acf974045a31c503f7a40b03542181032c26c10282d72b0276de4e02767de7025e508401d1a7a201cfc98501c033ac01b0da2c01abc2130180b827015e878b015ba88900d2cec20083fc0b00405c1f002e1a6a
  | 6, 1 => 0x15c7d8c515ad4233156585c315231f5a14d9ca7014b67c2e14800fa2147ca21714390a69133c75d6132182851318f45712d6963412ba71a6128c73671285f042127fcc1a125b452f1257206612529928123d7664116d304411647fb0112cf0ca10b44504108d6dfb10583fa810306e6210130d2d0fe1a8740f6b90480f4cb4460f3e842d0f1d4f220f0ea32e0edf44480eb3078d0eabf9e60e8ba1f30e62efad0e38b01a0dff27980de031200dd920b80dbc86a40d92f77c0d8c2bd40d8980780d87e2560d6c005c0d28bfdc0ce0e7820cb26ec30c9536490c680d050c5b24f60c36effe0bed97cd0b61740f0b41d7910b3e9b630b38ebe60adffa400ad0faae
  | 6, 2 => 0x20f4f61620ee334f20c051c8209e212c2012dee11ffca32d1fcf5f211fcdac661f92d0461f87832b1f6f58b21f40b1f31f1d5d6b1f01a0ae1f0113411eac8e6b1e99e3811e8cb2bd1e46412c1df4908f1defd7a31ddcb4371d9d3f6a1d5b138f1d53c7651d42818f1d1b904d1cec6c121c4fd5821bf18f371bb202a31b2ebe321b2e92191b24770d1afc76ca1af864b31ac893ed1ab036231aa6ae2c1a7543dd19ffae0b19dd435619c50dc119c2bfe61995accb19801457195fc4ba195d11de195bbb35193ed7f918f7901a18d2284318a5700018587b7d17a4fc3a17a28fcb179426ee17634af217616bc0174baffd169a44a51696c4901642b0ca1602441e
  | 6, 3 => 0x2ddc7acf2da6a7942d9753702d80fbe62d15b2c82cd8b91f2cd4fb9f2c6fcbe02c07d9562bdc6d1a2ba593ef2b7393d32b6789152b2d316e2afed15f2ae931522add4adb29e98c4a29d6dfe129c9c7df2986c81e29427218293ab390291d7b16287874442875243728725e802860e3f2282c4c2527966615276eed572761067a274262f9271c0af9270e321a26fe5a3b26eca7fb2686b2d4267882c1265163c9264d853d262f3b9c262c23dc260614fc25e20bc325e1e94f25b2c99f254d6443254a09ad24f23b822468e730241895dc23a38522239790b3238a583723844d1823235b03224712a022094a8b21d9f9f721c625b821971085215bed4a20f75b5a
  | 6, 4 => 0x3943636d38d81a4f3882791f38773089381b16713804c23c37bdf5e537866f113784bb97376d0a453758db663751054e372947ae36b3d5e136a75b373687f2d83655c81135bd609135a464b8358cfa843575707e3571c985355a6d1035561907354ed709353ea5f834ecdbd4346bedbe3468c8f334477e94343d7f8c33d6d307337deace3334e2be332e5508331d4d4f3307ce9332e1eaa2321213ce31edca9031d106d031c589e3316f0b9b315a4b08315202b630cf848730cbe07c30acd89e308dc9bb308c36d730843acc307af101305a5ddd3058c0653020e8262fd05fd62fbb95322f25560b2ec5bb312eacc54d2e672da42e63948d2e5ce8c32e30d425
  | 6, 5 => 0x46cac04e46c276fb469a7725466e751a46061df845aafb88459d13fb4509764244b490f244a77b0d44920245447a880743f18ef843c6392d43bb798643a44fc642d9a89642d9345042a671fb41d0b38c41ccbdbf419aab8e4180291c411f39114114ea4140e4399240af2504401fd58040174a3b3fa6ae2d3f6dc2573f4d2ac13ecf576d3eb96c723e804b943e5889e93e3740d13e2197f13e19c86e3e1787fc3e13f52c3dc1e23a3da828ff3d0964093c9b23ae3c998df33c7e6e003c55f1333c309ec03b6cdba33b22284e3af58f633ae911df3ae7d0a73ae393553ace85f93aa2436439f7657e39efcfc439ee10d439d5d0ac39cac65c3958205139506fb6
  | 6, 6 => 0x4f00383b4eaf5a494ea54b154ea3d3374ea008aa4e7817e84e3aeacd4e24dc4f4dd467a74dce04254dc7106a4daffe394d9404604d54c2514d5425494d4ed8184d4e38404d093abf4d0522bd4d0335ce4ce8d37e4ce105324cc978274ca0c4364c90df3d4c0777b84be2b5c54b86fea84b43fc064b367c5a4b1234654afa47af4aef72714ae52d904ad9fac64abd3d8e4ab798c44a9d18b04a56babe4a4957e74a4940314a16763e49c2f1f649aa6efd4990c31e4979c31949363034490a157348e048ae48dc2ce348cbcb90481a67fe48092e6f47a9f97047a138654771761f476781d1476695b3475fb5234737352d472f1f1d471f487746fe25c946f4629b
  | 6, 7 => 0x5890fe33587dceb9581235c8577fa7ce5770157456cf1f1956b8adc2569fe1f956934c7f565d012155fa041655d8b48355d024dc55b48776555a0b965558a2965545d1d3550abdec54dbb4e454da633554d31b0054b5fefb54a15171546fa0ed54564bf95448f617543736905415a57f53da739953d9e84553d94a1b53c39e6353639fec535b9afd534dcc215346aa80534612a75307999252f41fe152e5fe1d52e32a1152d83cd952cbbef152a7fbef5295d8ff52916cdf5290449e521dd8e351fdb54b51d9883e51c8501851b9f8ff519647f4518c985251554ac751042cd050a658f4503e8603502fe96450282051501631724fbb12c84f6cd6a04f17c047
  | 6, 8 => 0x63cc1f8063a95cdc6343286f62fb132762d7517862ac4624629186a0624a6bf46219e1db6205dfe961d8781c61cb900d61cacbeb61c2ff546191bb0f6176eefd615ffae8614757af61313ef8612fbfda61104d2d60e511ce60e2802c60d32b00604a91e86023d33360008e555ff46bb55ff120485fe2bf8a5fce5da45fc9a70c5fb4ab965f98a71c5f23304a5ea06e705e32b7215e1ea9b05dc0b3195d9d2f0e5d81afa35d454e925d06d9565d017bdb5c6f92b05c52ff2c5b419de15b2f8bbf5b0b15e75af182335abdb0d15a9fccc95a82c9205a57b7e95a45ab1a5a3ab9d05a3a7f6f59d783b5599f16e65983aba259620e605951222e5948ee2a592bda1e
  | 6, 9 => 0x6d9840bb6d77a54f6d72f58c6cbc1b146cb426196ca224a66c6352d66c0cf96f6c08eb346beb8a526b6be00d6b50fa1b6b4548f06affb76b6af046ca6ae7cab56ac32f9a6a937e0a6a7784b66a5b304c6a5b179069f51ea869cf5e96696691be695fe4d2693655e0692d3cc6690ea34068f336c768d926e168d60ea468c940dd681424566806c50167b73220679aee0e678ebb6b673af5f1671e27a767025b0466f9818866801858667771696659dae16632b3ca65acf129659bc3546581a1616564cbee655b56a865489c246538234365330a4e652973c36518378f64cf164964ab1dda648dba39645365ba64506ced642fc3ac6403955063d9222c63d49d4f
  | 6, 10 => 0x78eaae9c78c23ed97893f3867893c61a788e7a78788e6d4978768da07810c32377c9e2ae77c33c617730f7cf771adf5076e3448f76dffcb676d552d276bfe6e576921639767f7a39760d33a87601fb9d75f1962675df7b9a75db4fb3756cde6375464425752b526675033b5d74fd45bd74c1541f74b59e4e749da2637362fa8572e4e7ad72dd5fa272b5b26072605ced7259383c722597be720714e97206a3bd715b5fcd71571922711f384270e8ab1970caec667094e4687094df4c707dbe0470778bd6705b80cb704b95256fde726c6fbb97076f8e87076f8047b06f6bc4636f0136706ea7c7856e75901b6e67fb316e3f9ba66ddd8f946db828076db1567c
  | 6, 11 => 0x85266f5f84bd147584b37f9a84a4658f846abfbb845e12608459391a83cd53da83c2ec51837f7bcf833ea177833ccb0882e564858281eafe82435bd381ebdfc581e036f781831c858115ff0681029ce380bfad44808bda1d8082700e804f83a1803eebfd803226f5802683fb7f8d50a47f7f38c87ee97d907ec0d3d37e7129a27e685c9b7e60bce97e5c28fa7e2239197e203a277e1ecdbb7dfe098b7dc90b447d710dc67d379b837d36d36a7d0712017c8092017c6ec5527c6b04577c696c817c61a3407c5cc3df7c0c76ca7c0231e97b54894c7b3c9c967ae098ff7abafbee7a3223ef7a2ddffc7a09f47079fd4a7279dcfad579baccb2792a832879134aa0
  | 6, 12 => 0x8db6df418db529bc8d827fa68d6eafc78d5331338d50bbf48d1d29358d162bd98cae379e8c66b7398c22ca0a8bf436388be4bf308bdc89f78bcca44d8bbcd1228bb440378baf03bd8b67f2148b4211188af03ffe8ae92c2b8ae2f8058ad473e48a90f3578a407c5a8a27988389e2b31789dbd34189b7e9ab899ab1318923d8e68921a23c88e5226188a54dd5888d19cd8847cad288312cd9882bd4088809bff887a82b51878245b787613c02875f26c0875c9fc48759805b8719c6058718ab3586ee53f286dbe0a986a9da79867d6375864adbad863c4b93861b183485d58be585bfb1f985b2a79685a6dfa2859f625c859c4fc9859a1ad38587a68e85770422
  | 6, 13 => 0x969b27b3969ade58967d50c8966cfd3f957a51329569885d952d84f8951c0ae794b6fe41949861fc94649efa945f04c8945ed843944c28d9944591dc9426f27a93bcdf1393a3241d938889679387f3139356fb89933a1b08932a29bb930eec589306338592fd625092f8097f92e3794a92d7056692c0287b924d9c75924cc433923b4d43920b31a29205d12a91fca3f391d02bb991a67efe919d30bc918b802a9159e37291563981913376dd9067e28e90583bbe8fd048e28fc3eaba8f7401858f48c3a58f42f14c8f3ff0668f3df72d8f3d5ef88f2572428f124cd18ee7445a8ee3c1de8edc13518ebfe1518ea7fd8e8e28d1bf8e03bf888de968fb8dd4abe9
  | 6, 14 => 0x9f4c8d889f49e33b9f1280a39eccec0a9ec531a99eb5cfe19e7a808a9e687bc49e2917319e17cbfc9de3f5c09dc023059d717e7a9d6fc8f59d43118c9d07c8ca9d0005a59ce920829cd7c86e9cd3274e9cca4caf9cc730ca9cad37d39c79a0d59c64f7779c5c48589c3e1d799c3a17bc9be033f39b9f5e699b718e509b5960639b4bbc149b3daacc9b3834b99ae784289aca925a9aafbc649a6ec14d9a4884fb9a3e401a9a11fa269978aac7996f2f4d9955506a9941429c993d5a9198f8281698f70a1f98da40c398b0213498465a7d9838bfd69801f1b297c45f3197a726b79770bcdc9758a7fa974fb823972b49bc9716d45f970528f396ca88a996ad69eb
  | 6, 15 => 0xa9f65c2ca9f38682a9d900c1a9b615bea9a56cb1a93f0c6fa8b72938a88a08e4a84515efa80bf0bca7af5e17a7a8aed2a791a954a7876473a76714d6a761c5f0a7402b2ea71550b8a7023bcca6f54e85a6f23cd6a6d91a4fa6cf7934a6c927fea6c1cf20a688a08aa6402e78a58a7978a5894032a5860be7a52d92a2a4b971a6a42185e1a413ad02a3f3b899a3c45939a37c326ba356deb1a34e9104a316c996a2f7c798a2eb1af9a2c7907aa2875fbea25d8f3aa258083ca252df2ba2225fa0a210f606a1f1ba06a1550e8fa137312ea109bfc6a0fc95f1a0ebf3a6a0c89a53a0c0e1c5a05598a7a04686a9a00d67c39fd10f1d9f90bdbe9f7bdf799f5d440c
  | 6, 16 => 0xb755253db748e333b74203acb72f1013b70bdae4b709cdf7b6de68ceb6c265a7b6b3ec66b5dd9537b5a724e5b58bc654b587f407b587933db5058be7b4de47eeb4a9ac4fb4568036b4124c57b3629e77b3487eb5b2f9fbd7b2e55436b2cad819b2ac420db22aedb1b20295ffb1acf4cfb18b9d34b184f7d2b1072594b0c28d96b0acfa08b092d712b088d264b07b80feb04949e8b043c4f8b015b9b8b01037e0af194638aebf4213ae761a3eae2ec3cbae1a46bfade3b66aadd15b64ad618073ad5e3b4dacf202e9accb79afacb904a5ac905595ac2ad0f3ab6263abab0ef50fab0ef098aacf6b57aabbbd70aa9cce58aa189828aa02f661a9f8df53a9f84852
  | 6, 17 => 0xc094a830c07d2ccfc05afb86c018e7bdc003e921bfcef5f8bf17dff2befa3302be85a404be70358cbe521a44be4b7f02be3a2d8ebe33f1f2be251f1ebe1a6529bde87088bdd1f6bdbdb9e3e1bd83bb92bd60afe5bd50df20bd1e8435bcbad3a3bcade53dbca2df68bc51f8d3bc4af4cebc44f9dbbc0d4457bbca9038bbaeac0dbba9b4e3bb1e73e5bb1d02e4baeb1178bae1668cbae11e44baca3eaabaaaa4ccba98ebccba61643aba5e10acba3f65f1ba1c4224b9f80dc2b9e99bd0b9be2bf9b9ae9075b99766f6b96ed931b942d370b8d98466b8c2e8eab8ad7f39b8509e1fb80a1764b7fb9545b7efeb6fb7ed4b8fb7d870d8b7cc6bbeb785ea2fb7634e0b
  | 6, 18 => 0xcdcf0cb5cdc5c0efcd6f5d7ccd03c5cbcce1b1b3ccd6a789ccc8eefccc5fb16fcc5a1f5acbd0e412cb8e10fbcb72cf32cb6d6a53cb521ba7cb4065b5cac03323ca9bbd7dca8a515eca7fc677ca6bfb37ca30b0e2ca0f04f8c9dcccb0c929786ac9189a62c8fd91fbc8f46d55c8ce6585c861adecc85313d9c800546dc7d44b6ec7af3e81c765667dc71c2625c6ff2340c6b25e84c6afe9e5c69b0de9c69134bfc6812420c65fd4c7c619f812c606effbc5dadfefc5cbebe2c5938cacc58c0bb3c5769d1cc56ca22bc4f8b4ddc4bce472c48f42f4c4573584c444b9b7c42541b4c396df4cc36477bcc3522b85c2d4eaadc20ef12ac183ea12c14a5b8ec0fb0f87
  | 6, 19 => 0xd8b54c6dd8af0c8ed89d726bd8997d34d85cf002d84718c9d801cf71d7ecf578d7d136f2d7a547b1d7884408d7766248d775e161d75d32d1d70c055fd6e942bbd6c76f17d6ac2b53d68801e5d643a811d5c70b38d5620d4dd546ed57d5218509d4fd6b31d48eede0d46c1991d3fa2926d3eb92d8d3dd6a0ad3ca4879d3b30d2cd38e3526d38e1a40d38a77c7d36b7282d33f63f9d3011eefd26e1e55d2534c70d24421bfd1d895e8d17dc8abd1729d00d15bca1bd1348cf6d123383dd0f25353d0e0f8b2d0747275d069b8bfd04f4769d046bf35d00ca78ecfccad55cf85801dcf7e45bacec98ebace9abd74ce5ac5afce0cb97dcdfd96b0cdf4ccc7cdd158b1
  | 6, 20 => 0xe438bf1ee4098050e3922b46e3451700e3433d8ae31f9a58e3120e08e24d63abe21c3aa4e210d099e2044deee1e09a37e1cac5ece1c8b963e1933521e14a12a0e12d3c39e11ef245e1091038e1077c27e0c609b9e07e4a0ce0015e6edf76e6a7df4bc824df0a453fdeddf304de9978adde9709b7de73270addc2c0d0ddb835e9dd9afd6fdd2e1100dce83a72dce4b188dcac43bddca9a128dc8c2deedc763bbfdc3732f4dc331ca6dc123930dc078996dbbfc9c3db8b834bdb6c606cdb58270ddb0cbae0db0ba4e8db0a85eadb02f3ccda872a8bda80909dda5e0d86da495288da45ffc3da02cdbed9fc28ebd9c9a431d90d3b3ad8f6c28dd8da3da0d8d3399b
  | 6, 21 => 0xecf0a546ece3ed54ece17093ecd78c36ecb182c4eca0f46bec696376ec30daf8ec2b8227ec1fc9b0ebedbbdfebe02e10ebdea950eba47f2aeb955f74eb735b7feb6d7619eb49ab8eeb2de8bbeb15121beaead4afeaa05a8bea9b73f1ea94fe4aea7d1194ea751f2bea18acbfea0a409de9ffccc4e9f56816e9d7ef69e9c195fce9bf6018e99f107be939e943e908ee1ce8ee5800e8b4f83ae83d2b9ce832a85be788c630e724024ae6fa9990e6ea679ae6c6a498e6a3e1f4e689cb6ce65ca490e65b3ebbe6499212e632b7aee5eba3a3e5e696c4e5c296c6e598f35be572c578e55cd9d3e546899ce5233537e5006501e4bf5b63e4953cd9e486fa67e47faa4a
  | 6, 22 => 0xf706f136f6cbef38f6b8ca74f6846db8f6561caff633852ff6122ec1f5c40a6ef5994102f583fd83f58341b2f503743ff50128d5f500f331f4ba99def48d1ed8f486daccf427506cf3d68d79f3c398d9f3b8beaef3521ca4f347af54f2ef1263f2ecd598f26d34e9f208b645f1ab967cf19d343af17b722af118a607f0fdf4d9f0db1644f0d3738cf0354225f026f925f01e1440efeea7d8efe763c3efd04255efbc91e9efbb2d48efaeab31ef990b2bef924ed6ef4c0852ef370ff6ef102adceee49c29ee70bfd5ee4848b5ee2db70dee1892baee114960ee086729edfae1cdedef1a14edd55083edd0674eedc18e4eed9a5f50ed6e989ded559ca8ed1ce0b4
  | 6, 23 => 0xffe1985effcd5bcdffbed04cffacf1c7ff6cf4caff694a6aff63f199ff62afe9ff5c2858fee8feb7fec49683fe9d1a96fe1b79eefe08e54afdd331f3fdcb1dccfdb58106fd87d655fd54fe89fd09dd3bfd0636a6fcf7cf8afcd77fedfcb17198fc7258b5fc6e0405fc606629fc194883fc147857fbeef878fbac66aefba6d4d6fb88ff90fb82ba9cfb7b3aa1fb7326b3fb633f7efb5558dcfac1ce00fab15b8bfa407ab6f9ba6bfdf979ff51f971e3dbf945cee0f8dc9939f8ce71c0f821d21ff813c818f7f7cad5f7a78acef794ffadf786a4aaf72fdda0f719df12
  | 7, 0 => 0x10a735d6108d6dfb107e9cd91073d4a3106456270f1d4f220ee46b7e0edf44480eaedc2b0e6bec110e239eb20df434990d8bff020cfc97570cb26ec30c9536490c6db15d0c5108db0c1f0e000bbdcae60b8506bb0b657f9e0b399cc60b2913090ac395b80ab417a50a4423ee0a376628092efea20916179c090f95ba089f33cb0889bb03086460ee07fa652907ca88f7072cc772071954df06fc084b06edc883068b8800065beee505fd5b980580a2f7053de0eb051651540514648204d5ab2904b5c5ac04971f27048961b6041f65f1040f9ee5027df79d024753ff0143c5010142391700fce9f100d2cec200bf5a2e00ab104000a9b6ee007626be00276699
  | 7, 1 => 0x2012dee11fe5ed231fd30aa21fcdac661face0891e99e3811e46412c1e3fc1051e3e72911e268b4a1dcb9ee81dc4750a1d96888e1d919b581d42818f1cbeb3591c4fd5821c4d369a1bf18f371babc2941b75ba961b27ec1c1afc76ca1abf489a1ab8ea191a8c5d501a3cac2519ffae0b19a03eb41995accb19421b8b18fbccf418d228431872376217b3255717a1d4e016be2ba416a993be16997c461660a9ab1606daaf157dfcbb151aebab14d5f4d614ba5037148099ea14791392145efc6a145da40e1426c87513bcccb013b45aae137a88fd1318f67212718a3412518a1a123d766411f189ee11cf33d111bc967a1162bb26110e5d161109cf3b10ba07d3
  | 7, 2 => 0x2df856482dd41b8d2da2f9af2d9753702d15b2c82cec9af42c7a8afd2b60b1d12b5fcebb2b5a38e42b3059cf2ae931522addca162ada44522ac462452aac4f872a9081922a70021029a703d029999734293ab39028f9ea3a28d748e828b66c2d28a752cd2844556e280f9e2127f476ae27bd9fd72783a867271c0af926e9630d26c4925a269d98d6265163c925f1c52f2527789824fc49b024de89592484a3232458c7552452cdc424342e362427675d241d4e53241544ca23625cbf233e2fb222e70b582284770822641004224712a021bd913e216e0155216351582151742e20c46e7420bdcc17209774912061d50f20426ff6203d2ca4203c839220349f49
  | 7, 3 => 0x3e3740d13e325e973e1787fc3e0563833df6bcbe3d96b8da3d4cb3413d37f9163c87552c3bca0a203bb48dc83b51c5b73b4b41b53b2b78583ae7d0a73aca590b3a90ed8d3a46a2a23a2c9a1339084ce838ed936338d81a4f3882791f3800e7bd37f376e33751054e3728610b3726a6e3369da7503686c9cc35ee7aef35a0434c35847f2a354283933499b06f33cfe40333c0338b33ab47e93380075e337bd49d336458583312030732dbd398328c7aad3237c45432227313320176c331fb38f831b123d5317830773155c7bc30f9371a30da0ebd30cbe07c30ad9865307af1013058c06530426352302f7f702ff722cb2f7ab1342e672da42e5ce8c32e33539c
  | 7, 4 => 0x4fed32064f161cee4e81372a4e3aeacd4e0334ef4e0075444dbd02604d94237d4cf333df4ce293504c7f67984c6f61cd4c2c42b44c06b8254a3abaf449f6935349f314bd49d7509b49aa6efd49a63be6499bdcec4964c3174926913c490ff18948f3301948509f2348476cbe4844a42a47cd49bb47b89e9c4769b008470a126f46e268c946aad186468a39f045dd3277455ae285453eb0fa45315ed0453133a94509764244f5657844a77b0d443626984421c37643839dd5437ad2c44318d0d442d74538425f623e422a5d5741d1bbf641b38e974180291c416bc30e4114ea4140cf7f42405b27603fcbe0843faa0f863f904bf93f594dd23f3fdaf63f08f0b4
  | 7, 5 => 0x603a407f600317915fe2bf8a5fa7d13f5ee98ae25ea5d7675e3d3ec55e32b7215e23e5ff5e0f9ee25e099f4d5e07eeb55df407db5d81afa35d1606c25cf912485c9d32895c909a9e5c64ad2c5c5f41475c5e339a5c49674a5bfab1675bb4500b5b419de15acdc93c5ac0007d5aa1e07d5a9fccc95a57b7e95a2630c359faba2858f343c758c48c985868a844584e7c465795b1c456e5014556b6aa0b56a42bcf566162e956447cf155e5e1475597d1b05547b9d854ebfe0954d9b58154d31b005474257c53d9c15753c9293d51f3fa1b51a0668951940cc751554ac75153fc53513ad29950ce331750c8629350b4682e507949fc505828d05040efe95004196a
  | 7, 6 => 0x73c9d6b47333f1ae72b5b2607220167d720dae277202970771c04099717442d67147ddb070caec667094e468709395f4704d82d86fde726c6f5bd5f76f2c12466f1dcb1d6e86f1a16e69b79a6e67fb316d7bfd536d2c97716d1adc806d15c5bb6cbc1b146bfca8066bd916aa6b528ff76b51130e6a7a24be6a10869769f51ea8698ccbd569312ed5672bcafc668268046680b25b6645b3a565fdd91265ea6b2765cf800f65b5203965b1cc9d65440bea651431fe64de2bae648dba396424cfef6403955063e804d862ec02f962c48a1a626c9aee624424396222d9da61e3275261d8781c61ae9954613ba4616104fc9760f571d2608d6d446059882c6058469f
  | 7, 7 => 0x83b40fc983673d7382c5682982af3023828aeb158285997581e3a36a81e036f781c9af7b8191497781752d298115ff06804f83a1804e352d800c08e37f1d799d7ed86a567ec4ae837e584d187df19bd27d9c6bf17d7db69f7d76abdf7d483bb77ce1ccf97cd795267c70acdb7c6ec5527c4e6ee57c45ad7e7c30160c7c12c6ab7bbdec157ba446cd7b3afd9f7b301d977aee79cd7ae1cc027a3f5b7a7a3e34e079a3ccf5793b92217925775678ed8fab78e5caf778d5a2f57893c61a7826769478247a4177c869c377bc7acf77a4d5ec7733446677161f99765bb5537634d98b76257b4575a50a60758f9198754f335c753e177d751d4ba075033b5d74808b22
  | 7, 8 => 0x96d76d9f96a2744c960124e295fd8101957a513295267c5e94f982ed94f7acee94f0857b94c9b8e99497c384945f04c893dd017f93d864889387f3139306df0193002bab922d4f2d9224dfdb91a67efe9167163a91201bea904ea41b900c538b8f8d1c798f2ae6e28ee8e5178e2d73338dc45a808d69d10f8d5e72bd8ca5c5cb8ca504ad8c2ce74c8c2983ba8c0f4c408bbcd1228b5ee6068b5e8acf8af4ea4189b7e9ab899b077d89917c1f898ed1d7896d46be88a54dd5884a1a7e88312cd9871cce6686e89b8e868fea9e8654e00085a4aeb3859a1ad3856bdd258533794e851cbea0850f19b08505f60184b43a9184a986b684941f588438049883cd53da
  | 7, 9 => 0xa7e72ad3a77d2f0ea6efb4ada6abb062a5bbe715a547fd17a52eefeda4ce7f55a49b422ba45ad57fa33d1ad6a33b3f73a309b862a2c412e4a291472fa264a4c8a2421a9da228bd1ea1e0e7dda1537116a13c7f5ea08bd44aa05598a79fb13b5a9fa82ea49f58456f9f47bbb29e7a808a9e0905099e0448249dcdfd5f9dcdace59dc9e95c9d6fc8f59d5987ce9d2d330c9cd7c86e9cd679fa9cc9eb919cb62c479c172ec79be0d8e19bd87a229afd85b69ab8b7ce9a8677eb9a8478e99a14481b99eeea2499a208f7997ef51b9955506a9949cbf9993ea81599330d2b992c389698c0fff498995e8e98758bd3983672d6978f8c23977fb57d9716e5d69711b126
  | 7, 10 => 0xbc434c84bc2d8309bc1b571dbbe6bb7ebbd0007fbb8024b6bb1d02e4baf3eb10ba963ebeba4012e6b9fe2550b9cdc7a0b9586fefb8bf053ab7f033fdb7760c77b7634e0bb74b3e38b74203acb6d677fbb6c4d658b665dce9b5eea7e8b511a1d5b43a8cbdb4368c92b3f83c3eb32ec8b4b193d19cb1928328b17e4e9cb151fdb6b13c39dcb0d55eebb07b80feb01eb719b01037e0afa94676af5c2a1baf2e2725aec04cbbae9f33ceae9abaf8ae7dab5fade3b66aadbee75dad78ba00ad4d1a65acfc9db3acfa5fb3abd1ce00abadfb45ab083cc7aaca9169aab824efaaa2ac27aa427bafa9f8df53a98c50e3a9578f43a9399454a9219e7ba9050f13a835d4b7
  | 7, 11 => 0xcaf3b50fcaae8294ca9bbd7dca821623ca472c2aca3c7572ca33a57dc927175ac9202378c87e89e0c85a12cdc8261d77c82357bdc74e1866c74069bcc730abb0c71353fdc6a6a991c60e06e4c5dfd410c5c1d921c5622e4dc54f379bc54ce7a6c54bd80dc5475b0fc4edefccc4cc410ec4421c25c40e18f6c3f5a761c3c4d2fec3b2fe71c39557abc34a5386c32c5e84c3210f03c2605d6dc216fef1c200fca8c18aba8dc1792907c167c752c11f18b5c0cd5560c0913df2c09048bdc0804dacc0579f48c021465fc003e921bf8b44f0be855e35be713df6bdc03678bdb3e450bd8d1813bd27e8bbbd1e4c92bd158983bca54e74bca33401bc97c672bc4af4ce
  | 7, 12 => 0xdbacb6aadbab524fdb8b834bdb399693db0cbae0dab80af6da86b7b4da1fed82d9c9a431d9a4faf1d9a2ad71d94ee17bd93dbef1d9042f2cd8e0665fd8d80e0bd8d3399bd8d24cefd8b486f5d8af0c8ed89a3367d878299ed70322bed62ae13dd6046ff9d5fe3bfcd5ca0780d5c7ae39d5bfeeb8d541c232d5067746d4a036c4d3c8b82fd37a265ed3460116d2d8c274d29d4c98d2869fc0d1fce127d1f178f1d1729d00d14559c6d08c09add04f4769cffc5625cfcea77fcfab6502cf14380ccec24d60ce5e7691ce22c4f4ce1679b9ce0cb97dcdffe65ccdf4ccc7cdf37e53cd974070ccd6c929cc576b08cc42b533cc35c40ccba5222acb54035dcafd6bbd
  | 7, 13 => 0xeced04d8ec8750edec60ff4aec30daf8ec2f8c84ebfb57f7ebedbbdfeb734685eae4bbcbeaddbe6fea18acbfe9e711a8e9bd5441e920290ee909a3aee8f85e2ae8e3d4aae8937318e86fb3aee766eb92e71c54f6e6c6a498e6a3e1f4e64adac5e5e68811e5c8a6d5e5bf0f32e56514f8e4bbaa12e4716d0fe3b8f07de36a6108e3451700e334c597e27d7739e26f020fe26bf825e1933521e18661b7e16a1d4de15485dbe1470e65e12d3c39e1077c27e0cf511de0015e6edeee27ecde5fb41fde5f78ecde00f521ddfaecbadde2ecacddba8595ddb835e9ddb3e078dd53a166dd293507dcccb1b4dcc7593ddcad4c27dcaa4c93dc657821dc2d1153dc07c560
  | 7, 14 => 0xfdb58106fd54fe89fd53b015fd2be6b5fcf7cf8afcd77fedfc3620f5fbdf5e92fbb216adfb75c936fb643083fb579f69fa9f5b04fa42ca62fa0265aef9bc3353f9ba6bfdf979ff51f978b0ddf9771726f91bc0fbf8e49492f8d00aecf85d6e15f7f7cad5f7d55f41f78bea83f76d0a1af7403d5df6dedd7af6d64198f6a2d07af672b767f62e76c6f566c459f5013eedf50128d5f48b452bf2efe03bf2bf0bd8f2b3260af2aa8548f2a2b254f2764df7f226975ef2184e9af1ca359af101ad9ef0e60ae7f0cdc61bf050fcfcf002dfd9efea776eefaeab31efa6e514ef860791ef0811efeecf8610ee4d150fee2bd2d8ee0a67aded80b709ed66da21ed559ca8
  | 7, 15 => 0xfffb26d5ffbd0a64ff9b4bc7ff7b92f2ff694a6aff63f199fea9ff6bfe6ceccf
  | 8, 0 => 0xff694a6afa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597e12d3c39ddba8595d3c8b82fc730abb0c4cc410eb01037e0adbee75dabd1ce00aab824efa93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804f83a1804e352d75a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e741c4fd582108d6dfb106456270cb26ec3089f33cb
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000cccccccc00000000aaaaaaaa00000000555555550000000033333333000000000f0f0f0f0000000000ff00ff000000000000ffff
  | 0, 1 => 0x33330000000000000f0f0f0f0f0f00000f0f00000f0f000000ff00ff00ff000000ff000000ff00000000ffffffff00000000ffff000000000000ff00ff00
  | 0, 2 => 0xaaaaaaaaaaaa0000aaaa0000aaaa0000555555555555000055550000555500003333ffffffff0000333333333333000033330000ffff0000333300003333
  | 0, 3 => 0xffff000000000000ff00ff00ff000000ff000000ff000000f0f0f0f0f0f00000f0f00000f0f00000cccccccccccc0000cccc0000cccc0000cccc00000000
  | 0, 4 => 0x333333003333330033003300330033000f000f000f000f0000ffffffffffff0000ffffffff00000000ffff00ffffff0000ffff0000ffff0000ffff0000ff00
  | 0, 5 => 0xff000000ff000000fa00fa00fa00fa00f000f000f000f000cccccc00cccccc00cc00cc00cc00cc00aa00aa00aa00aa00550055005500550055005500000000
  | 0, 6 => 0xffffff00ffffff00ffff0000ffff0000ff00ffffffffff00ff00ffff00ff0000ff00ff00ffffff00ff00ff00ff00ff00ff00ff00ff000000ff00ff00000000
  | 0, 7 => 0x50537370505373705050f0f05050f0f050505055555555505050505050505050500050005000500033303330333033303033333030333330303030303030303
  | 0, 8 => 0xa0aaaaa0a0aaaaa0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a0a000a000a000a0005ff05ff05ff05ff0555055505550555050f050f050f050f0505555505055555
  | 0, 9 => 0xf0f0f0f000000000f0f00000f0f00000f0c0f0c0f0c0f0c0f000f000f000f000ccc0ccc0ccc0ccc0c0ccccc0c0ccccc0c0c0c0c0c0c0c0c0aaa0aaa0aaa0aaa
  | 0, 10 => 0xf0ff0f00f0ff0f00f0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0f0fff0fff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0f0f0f000f00
  | 0, 11 => 0x11111111555555551111111133333333111111111111111111111111000000000fff0fff0fff0fff0ff00ff00ff00ff00f3f0f3f0f3f0f3f0f0fffff0f0fffff
  | 0, 12 => 0x323232323232323230303030303030302a2a2a2a2a2a2a2a22222222222222221515151515151515115511551155115511331133113311331111333311113333
  | 0, 13 => 0x33333333330033003333333330303030333333332222222233333333000000003333303033333030333300003333000033303330333033303300330033003300
  | 0, 14 => 0x33333333ffffffff33333333cccccccc3333333377777777333333333f3f3f3f3333333333ff33ff333333333333ffff33333333333333333333333333330000
  | 0, 15 => 0x373737373737373733ff33ff33ff33ff33cc33cc33cc33cc3377337733773377333f333f333f333f3333ffff3333ffff3333cccc3333cccc3333777733337777
  | 1, 0 => 0x554455445544554455005500550055005050f0f05050f0f050505050505050504444cccc4444cccc44444444444444443f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c
  | 1, 1 => 0x55555555555500005555555555005500555555550000000055555500555555005555505055555050555544445555444455550000555500005550555055505550
  | 1, 2 => 0x555555ff555555ff55555555ffffffff55555555aaaaaaaa5555555577777777555555555f5f5f5f5555555555ff55ff555555555555ffff5555555555555555
  | 1, 3 => 0x5a5a5a5a5a5a5a5a55ff55ff55ff55ff55aa55aa55aa55aa5577557755775577555f555f555f555f5555ffff5555ffff5555aaaa5555aaaa5555777755557777
  | 1, 4 => 0x88888888888888888888888800000000888800008888000088008800880088008080808080808080777777777777777766666666666666665f5f5f5f5f5f5f5f
  | 1, 5 => 0xa0a0a0a000000000a0a00000a0a00000a000a000a000a00099999999999999998a8a8a8a8a8a8a8a88cc88cc88cc88cc8888cccc8888cccc88888888aaaaaaaa
  | 1, 6 => 0xaa00aa00aa00aa00aa00aa00aa000000aa00aa0000000000aa008800aa008800aa000000aa000000a8a8a8a8a8a8a8a8a5a5a5a5a5a5a5a5a0a0a0a0a0a0a0a0
  | 1, 7 => 0xaa88aa00aa88aa00aa888888aa888888aa80aa80aa80aa80aa55aa55aa55aa55aa22aa22aa22aa22aa0aaa0aaa0aaa0aaa00aaaaaa00aaaaaa00aa00aaaaaaaa
  | 1, 8 => 0xaaaa0000aaaa0000aaaa000000000000aaa8aaa8aaa8aaa8aaa0aaa0aaa0aaa0aaa0aaa0aa00aa00aaa0aa00aaa0aa00aa88aa88aa88aa88aa88aa88aa00aa00
  | 1, 9 => 0xaaaaaa00aa00aa00aaaaa8a8aaaaa8a8aaaaa0a0aaaaa0a0aaaa8888aaaa8888aaaa8888aaaa0000aaaa8800aaaa8800aaaa5555aaaa5555aaaa0a0aaaaa0a0a
  | 1, 10 => 0xaaaaaaaa88888888aaaaaaaa55555555aaaaaaaa0a0a0a0aaaaaaaaa00000000aaaaaaa0aaaaaaa0aaaaaa88aaaaaa88aaaaaa00aaaaaa00aaaaaa00aaaa0000
  | 1, 11 => 0xaaaaaaaaaaaaa0a0aaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaaaa0aaa0aaaaaaaaaa88aa88aaaaaaaaaa00aa00aaaaaaaaaa000000aaaaaaaaa0a0a0a0
  | 1, 12 => 0xaaaabbbbaaaabbbbaaaaaaffaaaaaaffaaaaaaaaffffffffaaaaaaaafafafafaaaaaaaaaaaffaaffaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00
  | 1, 13 => 0xaaffaaaaaaffaaaaaaff88ccaaff88ccaafaaafaaafaaafaaaeeaaeeaaeeaaeeaabbaabbaabbaabbaaafaaafaaafaaafaaaaffffaaaaffffaaaafafaaaaafafa
  | 1, 14 => 0xbbbbbbbbbbbbbbbbbbbbbbbbaaaaaaaabbbb3333bbbb3333babababababababaafafafafafafafafafaf0f0fafaf0f0faaffaaffaaffaaffaaffaaffaaaaaaaa
  | 1, 15 => 0xc8c0c8c0c8c0c8c0c800c800c800c800c3c3c3c3c3c3c3c3c0c0ccccc0c0ccccc0c0c0c0c0c0c0c0c0c0c0c000000000c0c00000c0c00000c000c000c000c000
  | 2, 0 => 0xcc00cc00cc00cc00cc00cc0000000000cc000000cc000000c8c8c8c8fafafafac8c8c8c8c8c8c8c8c8c8c8c8c0c0c0c0c8c8c8c888888888c8c8c8c800000000
  | 2, 1 => 0xccc8ccc8ccc8ccc8ccc0ccc0ccc0ccc0ccc0ccc0cc00cc00ccc0ccc0c0c0c0c0ccc0ccc000000000cc88cc88cc88cc88cc33cc33cc33cc33cc00cccccc00cccc
  | 2, 2 => 0xccccccc0ccccccc0cccccc00cccccc00ccccc8c8ccccc8c8ccccc0c0ccccc0c0cccc8888cccc8888cccc3333cccc3333cccc0000cccc0000cccc000000000000
  | 2, 3 => 0xcccccccc88008800cccccccc80808080cccccccc44444444cccccccc33333333cccccccc0c0c0c0ccccccccc00cc00cccccccccc0000cccccccccccc00000000
  | 2, 4 => 0xcccccccccc000000ccccccccc8c8c8c8ccccccccc800c800ccccccccc0c0c0c0ccccccccc0c00000ccccccccc000c000cccccccc88888888cccccccc88880000
  | 2, 5 => 0xcccccccccccccccccccccccccccccc00ccccccccccccc0c0cccccccccccc8888cccccccccccc0000ccccccccccc0ccc0cccccccccc88cc88cccccccccc00cc00
  | 2, 6 => 0xccccccccffffccccccccccccffccffccccccccccfcfcfcfccccccccceeeeeeeeccccccccddddddddcccccccccfcfcfcfccccccccccffccffccccccccccccffff
  | 2, 7 => 0xcfcfcfcfcfcfcfcfcfcfcccccfcfcccccdcdcdcdcdcdcdcdccffccffccffccffccffccccccffcccccccfcccfcccfcccfccccffffccccffffccccccccffffffff
  | 2, 8 => 0xeac0eac0eac0eac0eaaaeaaaeaaaeaaaea00ea00ea00ea00e0e0e0e0e0e0e0e0ddddddddddddddddddddccccddddccccddccddccddccddccd5d5d5d5d5d5d5d5
  | 2, 9 => 0xee00ee00ee00ee00ececececececececececccccececcccceccceccceccceccceaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaaeaeac8c8eaeac8c8eaeaaaaaeaeaaaaa
  | 2, 10 => 0xeeeeccccaaaa0000eeeecccc00000000eeeeaaaaeeeeaaaaeeeeaaaaaaaaaaaaeeee0000eeee0000eecceecceecceecceecccccceecccccceeaaeeaaeeaaeeaa
  | 2, 11 => 0xf000f00000000000f0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeee00000000eeeecccceeeecccceeeecccccccccccc
  | 2, 12 => 0xf0f0000000000000f0e0f0e0f0e0f0e0f0c0f0c0f0c0f0c0f0c0f0c0f000f000f0a0f0a0f0a0f0a0f00ff00ff00ff00ff000f0f0f000f0f0f000f000f000f000
  | 2, 13 => 0xf0f0f0f00f0f0f0ff0f0f0f000000000f0f0f0c0f0f0f0c0f0f0f000f0f0f000f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f00f0ff0f00f0ff0f00000f0f00000
  | 2, 14 => 0xf0f0f0f0f0f00000f0f0f0f0f0c0f0c0f0f0f0f0f0a0f0a0f0f0f0f0f000f000f0f0f0f0f0000000f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f050505050
  | 2, 15 => 0xf0f0f0f0fffffffff0f0f0f0fafafafaf0f0f0f0f0fff0fff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f0f0f0f0c0c0f0f0f0f0f0f0a0a0
  | 3, 0 => 0xf3f3f3f3f3f3f3f3f3f3f3f333333333f3f33333f3f33333f333f333f333f333f0fff0fff0fff0fff0fff0f0f0fff0f0f0f3f0f3f0f3f0f3f0f0fffff0f0ffff
  | 3, 1 => 0xf8f0f8f0f8f0f8f0f5fff5fff5fff5fff5f5f5f5f5f5f5f5f5f5f5f555555555f5f55555f5f55555f5f0f5f0f5f0f5f0f555f555f555f555f500f500f500f500
  | 3, 2 => 0xfa00fa00fa000000fa00fa00aa00aa00fa00fa0000000000fa00f800fa00f800fa00aa00fa00aa00fa000000fa000000f8f8f8f8f8f8f8f8f8f8f0f0f8f8f0f0
  | 3, 3 => 0xfac8fac8fac8fac8fac8c8c8fac8c8c8faaafaaafaaafaaafaaafaaaaaaaaaaafaaaaaaafaaaaaaafa00fa00fa00fa00fa00fa00fa00f000fa00fa00fa00aa00
  | 3, 4 => 0xfaf8faf8faf8faf8faf0faf0faf0faf0faf0faf0aa00aa00faf0f8f0faf0f8f0faf0f0f0faf0f0f0faf0c8c0faf0c8c0faf0aa00faf0aa00faeafaeafaeafaea
  | 3, 5 => 0xfafaf0f0f0f0f0f0fafaeaeafafaeaeafafac8c8fafac8c8fafac8c8fafa0000fafac8c8aaaa8888fafaaaaafafaaaaafafaaaaaaaaaaaaafafa0000fafa0000
  | 3, 6 => 0xfafafafa00000000fafafaf0fafafaf0fafafaaafafafaaafafafa00fafafa00fafafa00fa00fa00fafaf8f8fafaf8f8fafaf8f0fafaf8f0fafaf0f0fafaf0f0
  | 3, 7 => 0xfafafafafafaaaaafafafafafafa0000fafafafafaf0faf0fafafafafaaafaaafafafafafa00fa00fafafafaf0f0f0f0fafafafaeaeaeaeafafafafaaaaaaaaa
  | 3, 8 => 0xfcccfcccf000f000fcccfcccccccccccfcccfccc00000000fcccccccfcccccccfc00fc00fc00fc00fafffafffafffafffafafafafafafafafafafafafafaf0f0
  | 3, 9 => 0xfcfcf0f0f0f0f0f0fcfcccccfcfcccccfcfcccccf0f00000fcfcccccccccccccfcfccccc00000000fcfc0000fcfc0000fcf0fcf0fcf0fcf0fcccfcccfcccfccc
  | 3, 10 => 0xfeccccccfeccccccfe00fe00fe00fe00fcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcccccccccfcfcfcfc00000000fcfcfcccfcfcfcccfcfcf0f0fcfcf0f0
  | 3, 11 => 0xff00aa00ff00aa00ff00aa00aa00aa00ff0000ffff0000ffff000000ff000000ff00000000000000fefefefefefefefefefeccccfefeccccfeccfeccfeccfecc
  | 3, 12 => 0xff00ff00aa00aa00ff00ff0000ff00ffff00ff0000000000ff00fc00ff00fc00ff00fa00ff00fa00ff00fa00fa00fa00ff00f000ff00f000ff00cc00ff00cc00
  | 3, 13 => 0xff00ff00ff00ff00ff00ff00ff00f000ff00ff00ff00cc00ff00ff00ff00aa00ff00ff00ff000000ff00ff00fa00fa00ff00ff00f000f000ff00ff00cc00cc00
  | 3, 14 => 0xff555555ff555555ff33ff33ff33ff33ff333333ff333333ff0fff0fff0fff0fff05ff05ff05ff05ff00ffffff00ffffff00ff00ffffffffff00ff00ff00ffff
  | 3, 15 => 0xffaaff00ffaaff00ffaaff00ff00ff00ffaaaaaaffaaaaaaffaaaaaaaaaaaaaaffaa0000ffaa0000ffa0ffa0ffa0ffa0ff88ff88ff88ff88ff55ff55ff55ff55
  | 4, 0 => 0xffcccccc00000000ffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ffaaffaaffaaffaaffaaffaaff00ff00ffaaffaaaaaaaaaaffaaffaa00000000
  | 4, 1 => 0xffccffccccccccccffccffcc00000000ffccff00ffccff00ffccff00ff00ff00ffccfcccffccfcccffccccccffccccccffccccccff000000ffcccccccccccccc
  | 4, 2 => 0xfff0f0f0ff000000fff0f0f0f0f0f0f0fff0ccc0fff0ccc0fff00000fff00000ffeeffeeffeeffeeffeeccccffeeccccffccffccffccffccffccffccff00ff00
  | 4, 3 => 0xfffafffafffafffafff0fff0fff0fff0fff0fff0ff00ff00fff0fff0f0f0f0f0fff0fff000000000fff0ff00fff0ff00fff0ff00ff00ff00fff0f0f0fff0f0f0
  | 4, 4 => 0xffff0000fa000000ffff0000f0f00000ffff0000cccc0000ffff0000aaaa0000ffff00000000ffffffff000000000000fffcfffcfffcfffcfffcccccfffccccc
  | 4, 5 => 0xffff0000ffffffffffff0000ffff00ffffff0000ffff0000ffff0000fff00000ffff0000ffcc0000ffff0000ffaa0000ffff0000ff000000ffff0000fafa0000
  | 4, 6 => 0xffff3333ffff3333ffff3333ffff0000ffff333333333333ffff333300000000ffff0f0fffff0f0fffff0f0f0f0f0f0fffff00ffffff00ffffff00ff00ff00ff
  | 4, 7 => 0xffffaaaa00000000ffffaa00ffffaa00ffffaa00aa00aa00ffffa0a0ffffa0a0ffff8888ffff8888ffff5555ffff5555ffff555555555555ffff3333ffffffff
  | 4, 8 => 0xffffc8c8ffffc8c8ffffc0c0ffffc0c0ffffc0c0ffff0000ffffc0c000000000ffffaaaaffffaaaaffffaaaaffff0000ffffaaaafafaaaaaffffaaaaaaaaaaaa
  | 4, 9 => 0xffffccccfcfcccccffffccccf0f0c0c0ffffcccceeeeccccffffccccccccccccffffccccaaaa8888ffffcccc00000000ffffccc0ffffccc0ffffcc00ffffcc00
  | 4, 10 => 0xffffccccffffffffffffccccffffccccffffccccffffcc00ffffccccffffc0c0ffffccccffff8888ffffccccffff0000ffffccccffccccccffffccccff00cc00
  | 4, 11 => 0xfffff0f0fafaf0f0fffff0f0f0f0f0f0fffff0f000000000fffff000fffff000fffff000ffff0000fffff000f000f000fffff00000000000ffffeeeeffffeeee
  | 4, 12 => 0xfffffafafffffafafffffafafafafafafffffafaaaaaaaaafffffafa00000000fffffa00fffffa00fffffa00fa00fa00fffff0f0fffff0f0fffff0f0ffff0000
  | 4, 13 => 0xffffff00ffffff00ffffff00ffff0000ffffff00ff00ff00ffffff0000000000fffffcfcfffffcfcfffffcfc00000000fffffcccfffffcccfffffccc00000000
  | 4, 14 => 0xffffffff00ff00ffffffffff0000ffffffffffff00000000fffffff0fffffff0fffffff000000000ffffffccffffffccffffffcc00000000ffffffaaffffffaa
  | 4, 15 => 0xffffffffaaaa0000ffffffffaa00aa00ffffffffaa000000ffffffffa0a0a0a0ffffffff88888888ffffffff55555555ffffffff33333333ffffffff0f0f0f0f
  | 5, 0 => 0xfffffffff000f000fffffffff0000000ffffffffeeeeeeeeffffffffccccccccffffffffcccc0000ffffffffcc00cc00ffffffffc0c0c0c0ffffffffaaaaaaaa
  | 5, 1 => 0xffffffffff00ff00ffffffffff000000fffffffffcfcfcfcfffffffffafafafafffffffffa00fa00fffffffffa000000fffffffff0f0f0f0fffffffff0f00000
  | 5, 2 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffaaaaffffffffffff0000fffffffffff0fff0ffffffffffccffccffffffffffaaffaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x25d9499a39824a668e5d7bdac3
  | 4, 0, 0 => 0x9d6617bdac49d62d71da649d6607bdad49d62d6896049d62d70d4749762d6691849d6609599a4976527bdc149d6619499a49d62d6516b49824a7bdc149d62d650fb492a2d6696e4
  | 5, 0, 0 => 0x2758b5c86697b5002758b59a5952f5002758b5995ed2f5002758b5c75ecb750024a8b5eb5ece15002758b5a55812f5002758b5ef4bcb150024a8b5ef7056e5002759862d668715002758b5ef4bc9f5002758b5c96692f5002758b5ef6897b50022d7997b4bce150022d6697b4e00a5002758b5ef5ed045002758b5a65812f5
  | 5, 0, 1 => 0x2758b5ef5ecac5002758b5e16992f5002756692f148215002759862d4bc435002758b5ef6b4525002758b59a5ec6c500275915ef750e15002758b59a5b8715002758b59a5ed595002758a19a5ed2f5002758b59a5ed3850027597a527bce15002758b5ef6c8fb5002758b59a460525002758b5b35ed2f5002758b59a5ec775
  | 5, 0, 2 => 0x2758b56e4bc435a4e5d959ef5ece16002758ce2d6692f5002848b59a5ed185002758b59a5ec195002227bd774bcdd5002758b57b3847d5002758b59a5ed005002758b5985ed2f5002618b59a4bc0a5002758b5a36692f5002758b59a5ec675002757bd7b4bcc95002758b5ef5eca15002508b5e55ece15002758b5624bce15
  | 5, 0, 3 => 0x2757bd7b4bc9950027595a2d7bda45002758b5975ed2f50024a8b5ed5ece15002758b5c33ecb75002758b5ef6c96b5002758b5ef594cc5002758b59a5ed2150022d6696e4bc0a59d63d8b57b5812f6002756697b40c215002758b59a5ed0e5002759862d6692f5002758b5ea5ed0359d62d699604bc7169d62d6697b4bc5d6
  | 5, 0, 4 => 0x2755ed2f384365002758b59a5ec7150027594a2d6697b5002758b5ef6797b5002757757b4bce150027592a2d6697b5002757bd7b3847950027595a2d699605002758b5ce6697b5002759599a5ec215002759762d6692f5002758b52f3845a50022d6697b1c40a5002758b59a5b92f5002758b564460b75002758b57b1c4435
  | 5, 0, 5 => 0x2758b5945ed2f5002758b560438c45002758b5d96697b500275985a86692f5002758b615580e15002757bd694bce15002938899a5ed2f50022d7bd7b384765002758b5b06692f5002758b56541cc15001ef5ed2f38423500275986527bdc150022d5ed2f10c0a5002758b59f5ed0750028b8b5955ed2f5002758b59a5ed265
  | 5, 0, 6 => 0x2758b5ef5b4cc5002647bda85ed2f5002758b5d85ecfe500260929ef5ece15002758b57b4bc435002758b5a6581185002718b5ef5eccc5002758b5985dd2f5002756697b460215002759862d66903500275985ef734e15002758b59a5ec1059d65a8b57b4bcb760026a8b5ef5ace15002758b59a5ed2559764a8b5ef5ece16
  | 5, 0, 7 => 0x2758b59a5b9035002758b560438b75002758b5c36992f59d62d7bd7b4bcbc69d660949ef5ece1600275699604bc215002758b59a5ecff5002758b5ad5ec325002758b5ef5ecee5002756692f0841b50022d7bd7b4bc9550022d6697b4bc0a5002758b5e45ace15002757bdad5ec21500229795744bce15002758b59a1c4525
  | 5, 0, 8 => 0x27595a2d6696e50022d6692f1480a5002758b59a5c92f50027591def6a17b5002227ad7b4ace15002297957b460e15002758b5d06692f5002297957b4a0e15002758b5ef721a65002758b52f1484350022d6697f4bc0a5002758b5c86996050027598d925ed2f5002758b59a5ed2f5002227ad774bce1500275986568b59a5
  | 5, 0, 9 => 0x2758b59a4bc565002758b5ef3f4e15002758b57b40c435002758b59a4bc0d5002756697b084195002758b59a4bc525002758b5ef63d525002758b59a5ed155002759862d669185002758b5e0594e150024a8b5ef5dce1500275982567bdc15002758b5ad6697b5002758b59a5fd2f5002758b56051d2f5002758b5e25ed2f5
  | 5, 0, 10 => 0x27595a2d6517b5002759599a5ed1150022d5ed2f3843450022d7bd7b470e15002758b59a4bc4f5002758a1ef5ed0350022d6697b40c0a5002758b5ef5ec3f5002759859a4bc215002237bd7b4bce15002758b59a5ed3d5002758b56541cb75002759862d7bdad5002227ad7b460e150025d8b5ef705185002758b57b424e15
  | 5, 0, 11 => 0x2568b59a5ec0a50022d7bd7b4bcd65002758b5ef6994c5002758b5603fcb750027589d9a5ed2f5002756696e4bc215002758b5ef6b56e5002758b59a5ed0350028a8b59a5ed2f50027595a2d5ec435002758b59a63d2f5002758b59a5ec7f5002758b59a5c52f5002939b65e4bce15002758b5ef6ad7b5002758b59a5b9185
  | 5, 0, 12 => 0x2758b59a40cb05002227bdbe5ed2f5002756697b1c4215002758b59a5ed245002758de2d6697b5002758b59a5dd2f5002758b6186692f50025d949ef5ece150026c7717b460e15002758b5d5668fb5002758b59a5112f5002758b5604bc415002758b5ef6c52f5002758b5d76697b5002758b5ef5ed495002758b5ef384805
  | 5, 0, 13 => 0x2758b59a40c525002758b59a5d12f5002759322d6697b500275949ef73ce15002757bd2f384575002758b5e05b4e15002758b5644bcb75002688b5ef5ece15002758b59a5ed2b50024e8b5ef5b8e150027595a2d6697b59d62d6697b4bc2960027597a2d6692f5002287bdb75ed2f5002758b5a6580715002718b5e05ece15
  | 5, 0, 14 => 0x9d661959eb5ece16002758a59a5ed2f5002757bd7b448e15002759859a5a12f5002755ed2f10c2150024a8b5ef5e4e15002758b5ef6b17b50022d6697b4600a50027597a2d7892f5002758b57b4bcbc5002758b60a6697b5002648b59a5ed2f50027598a2d5ed2f5002758b5d65ed035002758b5ef755475002758b57b460435
  | 5, 0, 15 => 0x2758b57b3b8325002758b5a64bc5b5002758b5a6580ff50022d7bd2f384555002758b57b4bc9d5002758b59a5ed185002898b59a5b92f5002759822d6692f50022d7bd7b4100a50022d699604bc0a50027595a2d6685250019a5ed2f0840a5002758b59a5ed285002758b59a5ed0f5002758b5ef6912f50022d7bdad5ec0a5
  | 5, 1, 0 => 0x2756697b4bc215002758b59a4bc1b50027591e2d6697b50022d7bd6f4bce1500275985ef6a1035002758b5ef6b57b5002758b5ef6c1035
  | 6, 0, 0 => 0x22d7bd7b4bccc0298009d62d7bdd55ace16002758b59a5ed2f445800a265d8b5ef4bce16002808b5ef5ecd41c58009d6115ed07384216002758b57b5812f3118009d62d7bd7b4bcc36002758b5ef5ecfb3318009d62d6697b3847160027590def5ecc71c58009d5ef5ed182dc2160022d5ed2f384320298009d5ef5ed08384216002758b5ef705182c1800002758b5a65812f5
  | 6, 0, 1 => 0x2758b5ef5ed2f10d8009d62d7cdc15ed2f6002758b5ef7397b2418009d62d7bd7b4bc9869d6448b5ef5ed2f385c009d66d7717b4bce16002758b5ef5ed2f3118009d62d5ed182dc326002758b5ef5ed030f18009d62d7057b4bc43600275959ef5ec900858009d62d8799d5812f6002758b6117817b3858009d62d7bd7b4bcf469d62d7bd7b4bcf1241c009d64c8b5ef384526
  | 6, 0, 2 => 0x2758b5ef7197b3858009d63c8b5ef7052f6002758b60a7bce11498009d64a8b5ef5ec906002758b5ef5ece11b58009d62d7bdc15ec776002758b5ef5ed2f3b18009d62d7bd7b3840f60028f8b5e55ed2f3858009762d7bd7b460e160022d7bd7b384771b18009d62d7bdc87057b6002758b5ef5992f385800a022d7bdb75ed2f6002758b5ef4bcdd1498009d62d7bdc15952f6
  | 6, 0, 3 => 0x2759bddc5ed2f2dd8009d62d87960460e160022d7bdc85ece1029a758b5ef754fb3847170027595a2d7bd7b1158009d62d7bcb71c45260022d7bd654bce10298009d6437bdb04bcc76002758b5ef7052f1158009d62d7bdaa5ed186002939b6225ed2f3858008b57b5812f2dc0a6002758b5ef5ed2f3bd8009d5ef5ed2f3842060027595a2d5ec900c98009d62d7bdc1460526
  | 6, 0, 4 => 0x22d7059a5ed2f0298009d62d7bd704bce16002758b5ef6d97b4bd8009d62d7bd7b5512f6002757bd7b4bce10858008b5ef5ed2f2dc0a60027594a2d7bd7b2418009d62d7bd7b5049060022d7bd18384520298009d6408b5ef5ec716002758b5ef7057b4e18008b5ef5ece11dc0a6002758b60c5ed183858009d62d7bd904bce160027591e2d7bd7b3858009d5ef5ed2f278216
  | 6, 0, 5 => 0x2759be295ed2f3858009d62d7bd7b240716002758b5ef7057b5658008b5ef5ed383840a6002758b611595073858009d62d5ed2f2783260022d7bd9a5ed2f0298009d62d859ef4bce16002759bd7b4bce10dd8009d62d7bd7b4bc636002758b57b4bcb716d8009d62d5ed2f3c42a6002758a1ef7057b4bd8009d62d7bdcb5ece16002758b5ef6352f0f18009d5ef7052f2c0216
  | 6, 0, 6 => 0x2755ed2f2dc320858009d62d7bd7b4bce76002758b5ef5ed313858009d63a7bd7b4bc896002758b5ef5ed2f3318009d62d8457b41cb76002758b5c14bcb00c9a758b5ef5ed2f384947002758b5ef5ed484bd8009d62d5ed2f3843260022d80d7b4bcb70298009d62d879604bcc460022d7bd7b4bc860298009d62d7bd7b3fcb76002758b5ef6996e4bd8009d62d7bd7b4bceb6
  | 6, 0, 7 => 0x293902227bd7b4bd8009d62d7ad7b384716002758b5ef5ed3e3858009d62d7b17b4bce16002758b5ef6817b4bd8009d6337bd2f3844e6002758a5ef4bce11498009d62d7bd7b4bc476002758b5ff5ed2f2dd8009d5ef5ecfc384216002758b5ef73d183858009d62d7bdc15ec6c6002758b59a5ed2f3518009d62d7bd7b5291860022d7bd7b564e10298009d62d7bdc15b8716
  | 6, 0, 8 => 0x2758b5ef5ed5b29d8009d62d7cd7b4bce1600293889ef5ed2f2418009d62d5ed604bcb760027a8b5ef5ed2f2358009d62d5ed2f38443600275879604bce10858009d62d7bdc75ece169d62d7bd7b4bce10a1c009d62d7bd7b4bc4160022d7bdb85ed2f0298009d62d7bdb04bc906002757bdaa5ed2f0858008b5ef5ece11b00a6002758b5ef6752f1498009d5ef7052f148216
  | 6, 0, 9 => 0x22d5ed2f3c4320298009d64e8b5ef5ece16002758b5ef5ece11dd8009d62d78dc15ed2f6002758b59a5ed604bd8009d62d7bd7b3687169d62d85def5ed2f385c009d62d6a97b4bc326002758b5ef7217b3858009d62d7052f148326002758b5ef5ed183c58009d62d7e97b4bcb76002758b5ef5952f3858007bd2f384520840a6002758b5ef4a0e11498009d62d7bd7b4bcce6
  | 6, 0, 10 => 0x2758b5ef5ed383858009d62d7699a5ed2f6002758b5ef6697b4bd8009d6568b5ef5ecc16002758b5604bcfb2dd8009862d7bdc14bc0a6002758b5ef5ece11d58008b52f384520c80a6002758b5ef7057b19d8009d62d7059a5ed2f6a4e75986567bd7b385c009d62d6697b4bd036002758b5ef5ed2f2dd8009d62d7bd183845260027595a2d7bd7b0f18009d66d8b5c15ed2f6
  | 6, 0, 11 => 0x2758a1ef5ed2f3858009d62d7bd7b544e160022d6697b4bce102980090def5ed2f31c0a6002758b6035ed2f2dd8009d62d7b97b4bce16002758b5ef7057b4018009d62d7bd7b4bc866002758b5ef5ec90041800a4e227ad7b4bce160024a8b5ef7957b3858009d62d7bda65ec716002758b5ef720fb3858009d6457bd7b4bce160027595a2d7bd7b3498009b62d5ed2f3840a6
  | 6, 0, 12 => 0x2848b5ef7057b4618009d62d879c8580e16002758b5ef6597b4bd8009d62d7bdc15ec1969d66195a2d7bd60385c009d62d7d17b4bcb76002758b6226697b4bd800a3e2d7952f384526002757bd7b460900858009d62d7bd7b564e16002758b6036697b4bd8009d6728b5e05ece16002758b5ef4bcc41498009d6677bda85ed2f6002758b5ef5e52f3858009d6427bd7b4bcc76
  | 6, 0, 13 => 0x2758b61e5812f2dd8009d62d7bdb85ed2f6002757bd7b4bcf10858009d62d5ed18240326002758ce2d7bdc14bd8009d62d7bd7b4bc8860027595a2d7bc521158009d62d7bd7b3846c60022d7bd7b4bce50158009d62d7bda15ed2f6002758b5ef5ed2f3718009d62d7bd8e5ed2f6002758b5d56697b4bd8009d6368b5ef5ece16002758b59a5ed2f3f98009d62d7bd7b4bcf06
  | 6, 0, 14 => 0x2758b5ef5ecf61c58008b5ef5fd2f384076002758b5ef5ed4b29d8009d62d7bd7b460c06002758b5ef5dd2b3858009d62d7bd2f384596002757bd2f384520858008b5ef4bcb71480a6002758b5ef4bce12158009d62d7bd7b3dc6469d62d7bd654bce1099c009d6297957b4bce16002758b5ef5ed181158008b5ef5ece10640a60027595a2d7bd773858009d62d7bdde5ed2f6
  | 6, 0, 15 => 0x2758b5ef7057b4398009d65e95a2d7bce16002759862d7bdc14bd8009d57b38432084196002758b52f384520c9a758b5ef5ed2f384937002758b61d5812f3858009d66f7717b4bc9060027b8b5ef5ed183858009d62d7bd754bce16002758b5ef240711498009d62d7bd7b5accc60022d7bd38384520298009022d7bd7b4bc0a69d62d7bdc15ed2f175c009d62d5ed2f3c4326
  | 6, 1, 0 => 0x2757bdc15ed030858009d62d7bd7b384676002758b5ef6f17b4bd8009d62d6697b4bce16002758b5ef5dd2f3758009d6437bd7b4bcc76002758b57b4bc9e2198009d62d7bd7b404e16002758f9ef5ed2f31d8009d62d7bdc25ed2f6002758b5ef4bccc149a7595a2d7bd7b384297002759b62d5ed2f3858009d62d5ed2f3843360022d7bd7b4bc900298009d62d78d7b4bce16
  | 6, 1, 1 => 0x27595a2d6697b4bd8009d62d8457b41c906002758b5ef5ece11c98009d65e9322d7bce16002758b5ef5ed00385800002759862d6692f5002758b5f65ece11a18009d62d7bd3e384526002758b5ef7057b4858008b5ef7056e4bc0a6002758b5eb7057b4bd8008b5ef5ed0e3840a6002758b5c16692f2c18009d62d7bda34bce16002808b5ef5ed2f3518009d62d7ad7b4bcb66
  | 6, 1, 2 => 0x2758b5ef5ece104d800a3e2d5ed2f38435600275946297bd7b3858009d66f8b59a5ed2f6002757bd7b4bc45085a7597a2d7bd2f384907002758b5604bcb71498009d62d5ed1a3843260022d7bd7b484e10298009d6328b5ef4bce160022d7ad7b4bce10298009d6568b5ef5d0e16002758b5c15ed030c98009d57b4bc900c8216002758b5e15ed2f2dd8009d62d699604bcb76
  | 6, 1, 3 => 0x2757bd7b2dc210658009d62d7bd2f2dc526002848b5ef5ed18385800a4e4a8b5ef5ece16002758b5834bce10b58009d62d7bd7b40cc760027595a2d7bd7b3758009d661899ef4bce16002758b5ef38477149800a26758b59a5ed2f6002759b62d5ed2f33d8009d62d7bd7b3841960022f7bd7b4bce10258008b5ef5ed343840a6002758b5ef5ed583858009d62d7bdc8384526
  | 6, 1, 4 => 0x2758b5ef5ed183058009d62d759c15ed2f6002758b5ef4e0e1149a758ea2d7bd7b460e17002758b5fc7bd7b4bd8009d6408b5ef5ed2f6002758b6055ed073858009d62d7bd9a4bc526002758b5ef7017b4bd8009d62d7bd7b474e160022d7bd7b4bcda0298009d62d7bd7b4603c6002758b5ef5ed2b3758009d62d7059a4bc526002758f62d7bd7b4bd8009d62d5ed2f114326
  | 6, 1, 5 => 0x2758b5ef564e11498009d6567bd7b444cc60022d7bda65ed2f0298009d62d7bd7b3844a69d62d7bd7b4bce1175c009d62d7bd7b3841260022d7bd7b4d8e10298009d62d7bd7b4bc906002758b5ef5ed2f2fd8009d62d7bdb03847169d6568b5ef5ece1281c009d6565ed11384326002758b6034bcb71498009d62d7bd7b574a269d6618b5eb5ed2f385c009d62d7bd2f218526
  | 6, 1, 6 => 0x2758b5ef3846c149a758b5ef5ed183845f700275986567bd683858009d62d7bd7b344716002758b5ef6997b3fd8008b5ef7057b1c40a6002758b5ef7056e4bd8008b5ef5ed18384036002758b5ef5ed0e3858009d62d7bd7b52c71600275949ef5ed113858009d62d7d12f2dc526002758f9ef5ed2f2cd8009d62d7bd8c5ed2f600293889ef5ece11c5800889ef5ed2f384006
  | 6, 1, 7 => 0x9d62d6696e4bd4009d62c7bd7b4bce16002758b5ef5ece11b98009d62d7bd7b4d0e16002759262d7bd7b3858009d62d7bd77460e160027595a297bd7b3858009d62d7bd7b484e16002758b5ef460521158009d62d7ad7b4bce1600275889eb5ed2f3858009d65d8b5ef7052f6002758b5ef5cd2f3858009d5ef5ed03384216002758b5ef6357b1c58009d62d7bdb84bc526
  | 6, 1, 8 => 0x2758b57b4bcf12dd8009d5ef5ed3938419600275959ef5ed112dd8009d62d7bdc33ece16002758b5ef739c15ed800a02758b59a5ed2f6002758b57b40ce10c98009d62d4bcf1148326002898b5ef5b9243858009d64f8b5ef5ece160027595a2d7bd9d5ed8009d5ef5ed2f0f021600275959ef5ece10658009d6567bdc15ec216002758b59a5ed5d4bd8009d6527bd7b440e16
  | 6, 1, 9 => 0x2759b62d4bce11498008b5ef4bc901480a69d62d7bd654bce11c5c009d62d6997b5812f6002759862d7bdaa4bd800959ef5ece10840a60027595a2d7bd7b2d18009d62d7bdc55ece160027592a2d7bdc15eda758b57b5812f2dc717002758b5ef5ed1f2dd8009d62d7bd7b4bcda69d660889ef5ed2f385c009d5ef5ed2f304216002758b5ef5ed2f26d8009d62d879604bc906
  | 6, 1, 10 => 0x2758b5ef5ed2f341800a26568b5ef5b8e16002758b5ef5f52f3858009d62d6692f3845269d62d7bd7b460e10a5c009d6437bd2f31c526002718b5ef5ed2f3858009d6388b5ef5ece16002758b5ef5ed303858009d62d87960438e160027597a2d7bd183858008b5ef7397b3840a69d62d7bdc85ece11c5c009d6297bd744bce16002758b57b4bc3c0c98009d6568b5c15ec326
  | 6, 1, 11 => 0x9d62d7bd865ed2f385c009d62d7959a5ed2f6002758b5d65ed2f3858009d62d7bd7b4bcbd60027594a2d7bdc15ed80095a2d5ece10c80a6002758b5ef6997b4bd8009d62d7bd7b49ce16002758b5ef5ed363858009d64b8b5ef5ece160024a8b5ef5ece10298009d62d8417b418e16002758b5ef5ed2f1218009d62d5ed2f304326002808b5ef4bcd41498009d62d7bd7b29c5d6
  | 6, 1, 12 => 0x2757bd2f148450858009d5ef754fb3842160027595a067bd7b3858009d62d6697b4bd186002758b5ef63d2f2dd8009d62d7bd7b4bc656002758b5ef7057b1c58009d62b7bd7b4bce16002758b5ef6257b4bd8009d62d669925ed2f6002758b5ef5ed3238580095a2d7bd7b3300a6002758b5ef5d1283858009d62d7bd7b4bcea6002758b5ef5ed2f36d8009d62d7bdb04bcd46
  | 6, 1, 13 => 0x2758b5ef5ed032dd8009d62d7bda55ed2f6002758b5a86697b4bd8009d62d7bd6d4bce160027595a2d7bd7b2618009d6438b59a5ed2f6002757bd774bce10858009d66f7717b3847160027595a2d7bd7b311800a1a2d7bd7b4bce16002758b5ef591183858009d62d7bd74460e16002758b5ef5ece10b18009d62d7bd9f5ed2f6002758b5ef5ed4c38580094a2d7bd7b3840a6
  | 6, 1, 14 => 0x2758b5ef6b97b4bd800a122d7bd18384526002758b5ef7057b4998009d62d7bd7b548a460022d7bd7b384710298009d5ef5ed243842160028f95a2d7957b3858009fe2d7bd7b4bcd46002758b5c16697b40d8008b5ef5ed5d29c0a6002758ddef5ece1085800a122d7bd7b384776002759ae2d7bd6b3858009d5ef5ed11384106002758b5ef384520658009d62d7cd7b4bc3c6
  | 6, 1, 15 => 0x2758b57b490e10c98009d62d7bdcd5ece16002758de2d5ece10c9a758b5ef5ed2f384627002759022d7bd2f1498009d62d5dd2f384326002758b5ef6157b385800002758b59a5ec715002758b5ef5ece11d18009d62d7bd654bcc16002758b5ef5ed183758009d62d4bc52114326002758b5ef5ece109d8009d62d754fb384326002758b5ef6697b40da759864a8b5ef5ece17
  | 6, 2, 0 => 0x2757bd7b240210658009d62d7bd7b460cb6002755ece11c4320858009d62d7bd2f240526002758b5ef5ed2f3b58009d6567bd7b3842169d62d7bd7b4bcb7185c00a3e2d795744bce16002568b5ef5ecb70298009d62d7bd7b4bcf66002758b5ef755653858009d62d7bdc16c12f69d65c8b5ef5ed18385c009d62d7bd7b4bc8760027d8b5ef5ed2f3858009d65e7bd2f384216
  | 6, 2, 1 => 0x2758b6115ece11f98009d62d82def5ece16002759bddc5ed2f3458009d62d7bdaa5b92f60027595a2d5ece10c98009d62d7bdd97057b6002758b5ef66d7b4bd8009d62d7bd0e3845260027592a2d7bd7b3858009d6617bdc16a12f60027597a2d4bce10c98008b5ef6c12f3840a6002757bd7b4ace10858009d62d7bdad5ed2f6002758b5ef7397b385800a4e227bdc15ed2f6
  | 6, 2, 2 => 0x2898b5ef4bce11598009d6297bd7b4a0e160027590def5ed2f2698009d62d7ad2f3845260022d7bd7b4bcd1029a758b5f77bd7b4bce1700275985ef5a118385800a32758b5ef5ed036002758b57b4ace10c98008b5ef5ed4b4bc0a60027595a2d7bd7b39d8009d62d7bdd5384816002757bd744bce10858009d6568b5ef5eccc600275931ef5ece10858009d62d7bd7b4bc406
  | 6, 2, 3 => 0x2758b5744bce10c98009d64c8b57b384326002757bd7b4bcdd0858008b5ef6357b4bc0a6002758b5ef4fce11258009d62d7bd7b278716002758b5ef5dd2f2dd8009d62d7bda64bcb060024a8b5ef5ed6e3858009d62d5ece12a83260027594a2d7bd7b3858009d62d7bd7b504e16002758b5ef7057b0418009d652889ef5ece16002758b5ef484e11498009d62d7bdd53ecb76
  | 6, 2, 4 => 0x2758b5ef704b01c58009d5ef7057b4602160022d7bd7b384100298009d62d6092f384326002758b5d86697b4bd8009d62d7bdce6a97b600275829ef5ece10858008b5ef5ed2f350046002759862d7bdc140d8009d62d7bd7b384716002758b5ef5ed242dda758b5ef5ed2f3847c79762d7bde55ed2f385c009d62d7bd7b574a76002758a5ef5ed183858009d6378b5ef5ecb76
  | 6, 2, 5 => 0x2758b5ef5ed263858009d62d7bdb55ed2f6002939d62d6697b4bd8009d62d7bd7b4b4e16002758b59a5ed033858009d6568b5ef594e16002758b57b4bcdd0c98009d6568b5ef5ecce6002758b5ef6297b4bd8009d5ef5ecb71c42160027595a2d5ed602dd8009d66c7717b4bce16002758b5ef4bcda1498009d62d7bd7b3846f6002758b5ef6757b4618009d5ef5a12f3840d6
  | 6, 2, 6 => 0x2758b5ef6992f1498009d6567bd7b4449060022d7bd7b4bce40298009d62d7bd764bce16002758b57b2dc710c98009d6568b5ef5ecb769d62d7bd7b4bcb70a5c009d62d7bdb25ed2f6002758b5ef5ed2f23d8009d62d7057b460326002758b5ef5ed3b3858009d62d7bd7b4bc8a6002758b60a5ece10c98007bd7b460e10840a6002758b5fe5ed2f3858009d65e8b5ef4bcb76
  | 6, 2, 7 => 0x9d6528b5ef5ed6e385c00002758b57b4bc4350027595a2d7bd7b2198009d62d7bdb04bce160022d5ed183843202980095e2d7bd7b3840a6002758e62d7bd7b4bd8009d62d7bd7b4acb76002758b57b4bce10c58009d6568b5ef6697b60028f8a5e55ed2f3858009d62d7bd7b4bc3d6002898b5ef5b9183858009d62d6697b4bc3c6002758b6077bd7b3858009d6568b5c16697b6
  | 6, 2, 8 => 0x2828b5ef5ed183858009d62d7bd7b5089060028f8b5e55ed283858009d62d7bd7b52d2f6002758b5ef5ecbb1c58009d62d7bd744bcb76002758b61e580e11c58009d64c8b5ef5ecb760027595a2d7bd793858009d66f771c15ed2f6002758b5ef6a97b1c5800a4e227bd7b4bce16002878b5ef5b92f3858009d62d7bdc11c45260027595a2d80d7b2dd8009d5ef5ed2f3a0216
  | 6, 2, 9 => 0x2757bd9d5ed2f085800a3e2d7957b460e16002758b5ef6357b4bd8009d62d8459a5ed2f69d62d7bd7b438e11c5c009bddc5ed2f3840a6002757bdc14bc2106d8009d6615a12f3843260022d7bce11c4520298009d62d7bdd95ece16002758b5ef5ed183118009d62d7bd7b4bcc56002758b5ef5ed2f3458008b5ef7057b4bc0a6002808fe2d7bd7b4bd8009d6617bda84bce16
  | 6, 2, 10 => 0x2758b5ef5ece12a58009d5c15ed2f0c8216002758b5ef5ece10e58009d5ef5ed28384216002758b5ed5ed2f3858000022d6697b4bc0a5002758b5ef5ed2f3298009d62d845c15ed076002758b5ef5852f3858009d62d7bd7b40c906002758b5ef5ece10418009d6295ed2f3843260027595a2d7bdb85ed8009d62d829ef5ecb76002757bd7b4bcb90858009d62d7bd7b574cc6
  | 6, 2, 11 => 0x22d8457b41ce10298009d62d7bd7b551186002758b5ef7056e40d8009d5ef5ed183842160027595a2d5ecf10c9800a25ef5b92f3842160022d7bd7b460b70298009d62d7bdbb5ed2f6002758b5ef738e11498009d62d7bd7b4bcd960022d7bd6e4bce10098009d62d7bd7b4bcc86002758a9ef5ed2f3858009d6567bce11482169d65a8b5ef5ed2f385c009d62d6757b4bc326
  | 6, 2, 12 => 0x2758b57b3c4aa0c98009d6578b5ef5ece16002759b6568b57b38580095a2d7bd7b2400a6002759862d7bd2f0f18009d66195a2d7bdc16002759b65e8b52f3858009d6568b4e1148326002758b5ef5ed2f3918009d5ef5ed2f31c1460027592a2d7bce11498005ed2f384320840a6002758b57b4a0e10c98008b5e55ed2f3840160022d7bd7b4e0a80298009d62d7bd845ece16
  | 6, 2, 13 => 0x2757bd7b4bcc40858009d6528b5ef384526002758b5ef5ed193858009d62d7bd7b4bcbe60027595a2d6697b3858009d62d7bd7b460cc60027595a437bd7b31d8009d6617bd684bcb76002759862d6697b4bda939762d7bd7b4bce1700275959ef5ece11e98009d62d6697b4bc0a6002758b6097bd7b3858009d62d5ed183843260027595a2d7bccc149800a262d5b92f384326
  | 6, 2, 14 => 0x2759bddc5ed2f3858009d66d9322d5ece16002758b5ef384711498009d5ef5ed2f3a4166002758a5ef5ed2f2dd8009d62d7bd5d29c526002758b5f57bd7b3858009d62d7bdc15ed2f6002758b5ef5ed2f1118009d62d7bdc86757b60028f7957b4bce10858009d62d7bd7b4bcb669d62d7bda65ed2f1c5c009d62d7bd7b3c4716002758ddef5ece1041800a02568b5ef5ecd46
  | 6, 2, 15 => 0x2758b5ef5ece120d800a4def5ed2f384246002758b57b581182dd8008b5ef7052f2c00a6002758b57b4bcec0c9800a2e758b59a5ed2f6002758b5ef5dd2f2418008b5ef5ed2f3840a6002758b5ef6f1744bd8008b5ef7057f4bc0a6002758b5ef754fb2418009d62d7bda64bcad6002788b5ef4bce113d8009d62d7bd7b384186002758b57b4bcc40c98008b5ef5ed2f2780a6
  | 6, 3, 0 => 0x2778b57b4bce10c18009d62d6697b4bd076002758b5ef741c14bd8009d6568b5ef2dc526002758b5ef5ed5229da808b5ef5ed2f350907002758b5ef5ed242418009d62d5ed2f3bc326001ef5ed2f2dc21029800a322d7bdb75ed2f6002758b5ef6a57b4bd8009d62d7bd7b4a0b76002758de2d7bd7b241800002758b59a5ed2f5002758b5ef7317b3858009d62d7bd65460e16
  | 6, 3, 1 => 0x2758b5ef5ed2f38d8009d62d7bd7b4e0a86002758b6115ed073858009d6569022d7bd7b6002757bd7b240710858009d62d7bd7b460b76002898b5ef5b92f2dd8007bd7b4e0e10840a6002759622d7bd7b3318009d62d7bd7b4bc8e60027597a408b5ef4bd8009d62d7bd2f384516002758b5ef3ece10e18009d62d7bd7b420e16002758b5ef5ecff3858009d62d7bd7b558e16
  | 6, 3, 2 => 0x2758b5ef5810e3858009d62d7bd7b460866002757bd7b4bccc0858009d62d879c15812f600293889ef4bce11498009d62d7ad774bce1600275915ef5ed183858009d62d7a57b4bcb760027597a2d7bd2f2418009d6348b5ef5ece16002758b5ef6697b4618009d62d8117b4bce16002758b5ef6d17b4bd8009d57b4bce10c82160022d5ed2f2dc320298009d62d7059a5ed186
  | 6, 3, 3 => 0x22d7bd7e4bce10298008b5ef6a97b4bc0a600275959ef5ed533858009d62d7bd7b384116002758b5ef4bcd11498009d62d7bd7b1c44560022d7bdc14bc520298009d62d7bdc15c92f60026c8b5ef5ed183858009d62d7bd4b4bc526002758b57b240710c98009d62d80d7b460b760022d5ed3838432029a7595a2d7bd7b3845d70027595a257bd7b3858009d6568b5ef5ec906
  | 6, 3, 4 => 0x27590e2d7bdb04bd8009d62d5ed2f3303269d62d7bd7b4bce1171c009d62d7bd8d4bc526002758b5ef5b92f0f18009d6568b5ef7056e60022d7bd7b4dce10298009d65b7bd7b4bce160027598e2d6697b4bd8009d6678b59a5ed2f60022d879604bce1029a758b5ef5ed2f3846b7002758b57b5812f2798009d64c9022d7bd7b69d62d7717b5812f2ddc009d62d7bd7b4ac906
  | 6, 3, 5 => 0x2758b5ef7052f2818009d62d7bd7b4bc3b6002758b5ef750fa3858009d57b5812f2dc216002758b57b4bce10798009d62d7bd7b4bc9e6002758b5ef5ed5929d8009d62d7bce1148106002758b59a5ed6e4bd8009d62d7bd744bc906002759322d7bd7b2418009d62d7bd814bce169d6408b5ef5ed2f241c009d62d7bdbd5ed2f60028f8b5e55ed2f2dd8009d62d8417b4bcb76
  | 6, 3, 6 => 0x2758b5ef705ad5ed8009d62d7bd2f320526002758b61e4bce116d8009d62d7bd7b4bce16002758b5c35ed2f2dd8009d62d7bdc15fd2f6002757bdc85ece10858009d5ef5ed2f384226002758b5ef7052f3358009d62d7bdb85ed186002898b5ef6e16e4bd8009d62d7d12f3844c6002759b6295ed2f3858009d5ef5952f384216002758b5ea7057b4bd8009d6568b5eb5ece16
  | 6, 3, 7 => 0x2758b5654bce10c9800a124a8b5ef5ece16002758b60a7bd7b2418009d5c16697b4bc216002757bd7b4bcb70858009d62d80d7b4bc9e6002758b5ef6717b4bd8009d5ef460e1148216002758b59d5ed2f2dd8009d62d821ef5ece16002758b5eb5ed2b3858009d62d7bdc14bcb0600275985ef4bce11618009d62d7bd8b5ed2f69d6608b5ef5812f385c009d5ef5ece11dc216
  | 6, 3, 8 => 0x2758b518384520c98009d62d7bda65812f6002758b59a6557b4bd8009aa2d7bd7b4bce16002758b5ef4bce10398009d62d5ece11dc326002757bd7b4e0e10858008b5ef5ed382dc0a6002757bd9a5ed2f0858009d66e7717b4bce160027595a2d7bd7b3698009d62e7bd7b4bce16002758b61170d7b3858009d62d7217b384326002758b57b460f10c98009d62d6759a5ed2f6
  | 6, 3, 9 => 0x2758b59a5ed2f0c98009d62d7bdc15ed156002758b5eb5ed2f3758009d62d7bda05952f6002758b5ef5ed0b3858009d62d881ef5ece160027195a2d7bd7b3858009d66d8b57b460e160022d7bd7b460900298009d62d7bd7b3f0e16002759862d7bdc14618009d62d7bd7b534e16002758b57b4bcb70c98009d643891ef5ed2f60027580d7b4bcb70858009d5ef5ed2f218216
  | 6, 3, 10 => 0x2758b5ef5ed023858009d62d7bd744bcda6002758b5ef7052f1498009d62d5ed2f218326002758b59a5ed2f0858009d62d7bd2f148446002808b5ef5ed183518009d62d7bd7b4bccf6002758b5ef5ed2f3798009d62d6697b460e16002758ddef5ece11a98009d6437bd7b460c760027595a2d7bda65ed8009d62d5ed38384326002757bd7b564e10858009d62d849ef5ece16
  | 6, 3, 11 => 0x2758b57b564e10c98009d62d7217b580b76002758b5ef5ec710f18009d62d7bd7b4dce16002758b6117bd7b3318009d62d7bd7b4bcbb6002758b61e5812f3858009d66f7712f3845260022d7bd7b4bcf10298009d62d7bdc14bc0d6002758b59a5ed2f31d8009d62d87d9a5ed2f6002758b5ef5f92f3858009d62d7bdaa5ed2f6002757bdc15ec210658009d62d7bd7b4bcc26
  | 6, 3, 12 => 0x2758b5f05ed2f385a2d889ef5ed6e460e17002758b5ef5ecc11c58009d62d7bd7b4bc926002758b5ef5ece11818009d62d7bd7b564cc60027595a2d7bd6d3858009d62d7bd7b4bcd56001ef5ece1084190298008b5ef4bce11480a6002757bdb85ed2f0858009d62d7bdc8594e16002758b59a5ed2f29d8009d6617bd684bc906002757bd7b3846c0858009d62d8317b4bce16
  | 6, 3, 13 => 0x2758b5b85ed2f0c98009d57b4bcf10c8216002758b5ef755a64bd8009d62d7bd7b2dc776002758b5ef7052f1598009d62d5ece11b0326002758b5ef5ed404bd8009d62d6697b4bc436002758b5ef705634bd8009d6568b5ef6b97b6002758b5ef7217b2dd8009d6297bd7b4bc906002758b5ef5952f2dd8009d62d7bd784bce16002758b57b4bcf00c9800002758b59a4bc525
  | 6, 3, 14 => 0x2758b5ef73d2f3858009d62d7917b4bce16002759862d7bd9d4bd8009d62d7bdad5ece16002758b5ef5ed4b40d8009d62d7bd7b5292f6002758b5ef5ed223858009d6408b5ef5ed18600275985ef7052f0858009d62d7bdb95ed2f6002754bce1148320858009d62d7bdc15ed3d6002818b5ef5ed183858009d62d7a97b4bce16002758b61141ce11498009d62d7bd182dc526
  | 6, 3, 15 => 0x2807bd7b4bcd4085800a262d7bd6e4bc906002758b5ef1c4521158009d62d7bd7b544b76002756697b4bce10858009d62d7bd7b4bc916002758b5ef4bce114d8009d6668b5ef5ed2f60027595a2d7bc901498009d62d7bd7b55ce16002758b6105ed073858008b5ef7057b40c0a6002759b57b4bce10858007bd7b4bc900840a6002758b5ef5ed282418009d62d7bd7b4e0b76
  | 6, 4, 0 => 0x27590d7b4bcc70c98009d62d7e17b4bc86600275959ef7057b4458009d62d7bd7b4bc8c60022d7bd7b4bc450298009d62d7097b4bc3260022d5ed2f240320298009d62d7bd7b564b76002758b5a65812f3858009d62d7bd77384716002758b57b41ce10998009d6618b5c14bc3269d62d7bd7b460e1175c009d62d7bdc14bc4f6002758b5ef5ed182418009d6568b5ef6b57b6
  | 6, 4, 1 => 0x2758b57b4bcb70b58009d62d855ef5ece16002758b5eb5ed183858009d5ef5ece1084196002567bd7b444e10298009d62d7bd7b4a8e169d661959ef7717b385c009d62d7bd2f384526002758b5ef5ecb71b18009d62d7bdbf5ed2f6002758b5ef5ed153858009d62d7bd2f278526002758a5ef5ed2f3698009d62d7bd7b4bcf16002808b57b4bcd40c98009d62d7bdc15b9186
  | 6, 4, 2 => 0x293889ef5dd2f3858009d62d5ece10c819600275901ef5ed2f0858009d62d7bdc15ec7f600275981ef5a12f3858009d62d7bd7b4a0da6002767bd7b4bce107d8009d62d7bd7b438c46002758b5ef705714bd8009d62d7bd935ed2f6002757bd2f2dc52085800a11ef5ed183842160028f8b5e55ed2f2418009d6418b5ef5ed2f60027597a2d7bce11c58008b5ef5ed2f2e00a6
  | 6, 4, 3 => 0x2758b5ef5ed2f2ada7594a2d7bd7b384907002757bd7b4bc900858009d66d8b57b4bcb760027595a2d7bdb25ed8009d62d7bd2f384546002758b59a5ed2f1c5a758b6225ed604bcb770027595a2d7bd7b2298009d62d4bcb7148326002738b5ef5ed2f3858009d62d7bd7b460da6002848b57b460e10c9a759822d7bd7b460e17002758b5ef7554b3ed800a3a227bd7b4bce16
  | 6, 4, 4 => 0x9d62d7bd7b4bce11e1c009d62d7bda34bcb760022d7bd7b4e0900298009d62d6697b4bcb76002758b5ef5ece10698009d62d7bd7b4f4e16002758b5ef7697b40d8009d62d7bd7b468e16002758b5ef5ed0c3858009d62d7bd704bc9069d62d889ef7217b385c009d6408b57b4bc326002758c22d5ed2f3858009d62d7bd743847169d62d889ef5952f385c009d62d7bdc15ed036
  | 6, 4, 5 => 0x275986527bd7b3858009d62d7bd7b374716002758b57b4bc900c98009d62d7bd9d5b92f60029397a227bd2f3858008b5ef5ed033840a6002758b57b4bcb72198009d5ef7056e4bc216002758b5ef595073858009d6568b5ef6c0e160029592a2d7bd7b3858009d5ef5ed0e384216002758b5ef6997b4618009d62d7bdaa4bc5269d62d8457b41ce11c5c009d62d7bd885ed2f6
  | 6, 4, 6 => 0x2758b5ef5ed2f3018009d5eb5ed2f384216002758b5c15ed2f0b98009d6568b5ef5ed4b60027594a2d7bd7b32d8009d62d7bd2f3545260028f8b5e55ed2f3698009d6617bdce5a0e16000009d62d6697b40d4009d62d7bd7b4bcd36002758b5ef5ed1b3858009d62d7bd7b4bc456002759ca2d7bd7b331800a4e56889ef5ece16002758b5ef5ed454bd8009d62d7bda75ed2f6
  | 6, 4, 7 => 0x22d7bd7b4bcc10298009d62d7bd7b4bcb860027595a2d7bd8d5ed8009d62d7bd7b2dc19600275959ef5ed113858009d62d7bdc16352f60027590def5ed5931d8009d62d7bdd15ece16002758b5c15b92f0c98009d6568b5ef5ecd160022d7bd7b4bc3c0298008b5f15ed2f384086002568b5ef7057b0298009d5ef5ed2138421600293889ef5ed2b3858009d62d5ed0e384326
  | 6, 4, 8 => 0x2758b5ef755c13ed8009d62d8457b41cc1600293889ef5ed2f3758009d62d7bdc15112f6002758b5ef7217b2418009d62d7bd7b4bce06002758b5604bce10958009d62d7bd654bc9060027595a2d7b57b3858009d62d7bdb85ed0169d62d7bddc6997b4bdc009d5ef5ed2f368216002758b57b484e10c9800a4e4c889ef5ece16002848b5ef5ed182dd8009d62d7bd7b47ce16
  | 6, 4, 9 => 0x2758b5ef5ed2f37d8009d5ef6997b4bc216002758b5ef7117b385a758b5ef5ed2f2dc5d70028c9d62d6697b4bd8009d62d5ed2f368326002758b5ef5ece11fd8009d62d7bdc15dd2f6002758b5ef460901498009d62d861ef7052f6002759862d5812f2dd8009d6617bd68384716002849d62d6697b4bd8009d62d7bd7b508e16002758b5ef5ed2f05d8009d62d7bd7b240776
  | 6, 4, 10 => 0x2758b5ef5ed033858009d6618b5c16692f6002757bdc15ec710858009d62d7bd2f3c4526002758b5ef5ece11a58008b5ef5dd2f3840a6002758b5ef5ed0e2dd8009d62d7bd7b4e09060022d7bd2f148450298009d6297bd7b3847160022d7bdd53ece10298009d62d7bd8f4bce16002758b57b4f0e10ad8009d62d7bdc15ed2469d62d7bdc85ece10e9c009d6378b5ef7057b6
  | 6, 4, 11 => 0x9d62d7bdc15ed2f0a5c009d62d7bd7b4cce16002758b5eb5ed2f2dd8009d5ef38452084196002758b5ef4bce11358009d62d7bd7b5649060027597a2d7bdc14bd8009d62d7bd2f3cc456002758b5ef4bce11418008b5ef5ed243840a6002759862d7bd9a4bd8009d62d7bdc140cb06002757bd804bce106d8008de2d7bd7b3840a6002758b5a65ed2f0c98009d62d7bd9d5ec716
  | 6, 4, 12 => 0x2758b5ef5ec901b1a758b5ef5ed2f3848b7002898b5ef5b8e11c58009d62d7bd7b4bcc160025e8b5ef4bce10298009d62d7bdc15ed2b60028f9d62d6697b4bd8009d66f959dc5ece16002758b5ef5ece112da2d88a0e7bd7b4bce17002759362d7bd7b3858009d62d7057b1c4326002758b5ef5ed2f0f18007bd7b384710840a60027595a2d7bdc15ed8009d62d7bd7b484b76
  | 6, 4, 13 => 0x2758b5ef705744bd8009d62d7bd65384a760022d7bd7b4ace10298009d64c8b5ef7057b6000009d6568b59a5ed4009d62d7bd7a4bce169d6608b5ef5ed2f2ddc00a3e6c8b57b4bce16002758b5ef5ed2f25d8008b57b384710c80a69d62d7bd7b4bce1185c0095a2d7bd7b3840a6002758b5ef5ed2f3498009d6518b5ef5ece16002758b57b4bcb70a58009d62d5ed2f3842e6
  | 6, 4, 14 => 0x2838b5ef5ed183858009d64a7bd7b384216002758b60a7bd7b2f98009d62d7bd7b310716002759b6408b57b4bd8009d62d7bdaf4bce16002758b59a5ed2f3ed8009d62d7bd7b4bc466002758b5ef5ecf41c58009d62d7bd7b4b0e16002757bdce5ece1085a7595a2d7bd7b384a27002758b5ef705031498009d62d7bd2f2ac526002757bd2f240520858009d6658b5ef5ed2f6
  | 6, 4, 15 => 0x2758b60a7bdc15ed8009d62d7bdd53ece16002758b5ef6c1183858009d6567bdca5ece16002648b5ef7057b4bd8009d62d7397b3843260028f8b5e55ece11c58009d5f25ed2f3841d6002758b59a5ed684bd8009d62d4bc90148326002758b57b4bced0c98009d62d7bdbe5ed2f6002758b5ef6352f2118009d6565ece10c82160022d7bd744bce10298009322d7bd7b3840a6
  | 6, 5, 0 => 0x2758de2d7bd7b3858009d6558b5ef5ece16002758b59a5ed2f2418009d6527bd7b3842160027592a2d5ece10c98009d62d7bd7b4e8e160022d7bd7b4bcdd029800a4e227bd7b460e16002759be0a7717b3858009d62d5b9604bcb76002758b5ef5ed2f2e98009d62d7bd774bce1600275959ef5eccc0858009d66d8b57b4bc906002758b5ef46ce11498009d62d7bd2f148456
  | 6, 5, 1 => 0x22d7bd7b2dc710298009d5ef5ed5d29c2160027595a2d5eccc0c98009d62d7bd7b56ca66002758b5ef5ed183458009d62d7bd7b3847b600275959ef444e11498008b5ef7057b4600a60027592a2d7bd7b3318008b60a7bd7b3840a6002758b5ef6c12f29d8009d62d7bdd43ece16002758b5ef5ed4b4618009d62d7bd7b490e16002888b5ef5b92f3858009d62d7bd7b530b76
  | 6, 5, 2 => 0x27595a2d7bd7b3858009d62d7bd7b575036002758b57b574a70c9a758b5ef5ed2f384297002758edef5ed2f31d8009d62d7bd7b3847060027597a2d7bd2f3858009d62d7bd9a5b92f60027595a2d7bd7b2798009d62d7bd873846660027594a2d5ece10c98009d62d8799a5ed2f6002758b5ef6357b4618009d62d7059a5b92f6002759862d6692f3858009d5ef5ece11c4216
  | 6, 5, 3 => 0x2758b59a5ed2f2c18009d62d7bdce5ecb760022d7bd7b4e1183858009d62d7bd7b4ace16002758b5ef5eccc1c58009d6567bd7b2dc216002848b5ef5ed18241800a022d7bd7b484d46002758b5ef4bcb00f18009f62d7bd7b4bcb760027595a2d7bdc12c18009d62d7bd7b240196002809d62d7bd7b40d8009d6617bdc15a12f6002758b57b384710c98009d62d7bd7b3843a6
  | 6, 5, 4 => 0x2758b5ef5ecf53858009d64a8b5ef5ecb76002758b57b4ece10c98009aa568b5ef5ece16002757bdb04bce10858009d6437bda85ed2f60022d7bd7b4e0e10198009d62d7bd7b4bc9c60028e8b5e55ed2f385800985ef5a12f3840a69d6598b5ef5ed2f385c009d62d7bd7b384aa6002758a5ef7057b4bd8009d62d7bd7b51d2f6002758b5ef5ed1d2418009d62d815604bce16
  | 6, 5, 5 => 0x1ef7057b4bc210298009d62d7bdc15ed286002758b5ef7057b43d8009d5ef5ed4b4bc216002758b5ef5ed293858009d62d6dd9a5ed2f6002297bd7b4bce10298009d62d7bd824bce16002758b5f95ed2f2dd8009d62d7bd033845260027595a2d5ecb70c98009d62d7bd644bce16002758b5ef5d12f3858009d64c8b5ef5ece16002758b5ef5ed2f0558009d62d7bd7b480e16
  | 6, 5, 6 => 0x2938897b4bce10c98008b5ef5ed183846c6002758b5a66697b4bd8009d6568b5ef6a97b60027595a377bd7b3858009d6528b5ef5ecb76002758b5ef594e11c58009d62d7bd2f1483c60027595a2d7bdc1149a758b5ef5ed0e3847b7002758b5ef5ed2f3758009d6568b5ef5ecde60022d7bd9d5ed2f0298009d5ef5ed2f344216002758b57b580b71c58009d62d6c12f384326
  | 6, 5, 7 => 0x27e8b5ef5ed2f3518009d62d5ed4b4bc3269d65d8b5ef5812f385c009d62d7bd2f304526002758b59a5ed2f1498009d62d7bd7b3d86c60027e8b5ef5ed2f2d58009d62d7bdc15ed186002898b5ef7056e4bd8009d6568b61e580e16002758b60a7bd7b3858009d5ef6357b4bc216002759822d7bdc14bd8009d62d7bd7b438906002648b5ef5ed2f3858009d62d8097b4bcb76
  | 6, 5, 8 => 0x2758b5ef4bce10f98009d5ef5852f384216002758b5c16697b1c58009d5ef5ece10841060022d7bd7b4bca80298009d62d7bd7b504866002808b5ef5ed2f25980095a2d7bce11480a6002758b5ef644fb3858009d65f8b5ef4bce16002758b57b4bcd10c98009d66f7717b460e160022d7057b4bc320298009d62d7bda85ed036002758b5ef5ecb71c58008b5ef5ed283840a6
  | 6, 5, 9 => 0x2758b57b58d2f2dd8009d62d7bd7b218716002758b5ef5ed0d3858008b5ef5ed353840a60027594e2d7bd7b3858009d62d7bd7b50c8269d65d95a2d7bd7b385c009d62d7bd7b384736002757bd7b384a90858009d62d6357b4bc3260022d7bd7b460e10298009d62d7bd7b484906002758b5ef5ed464bd8009d62d7bd9a5ec716002758b5eb5ed2f2418009d62d7bd7b4bccb6
  | 6, 5, 10 => 0x2758b5ef5ed2f3a18009d62d7bd7b478e16002758b5ef5ece7041800a3e2d795c15ed2f6002758b5ef5eccc0418009d62d7bd7b45ce16002758b5ef5ed3d0f18009d62d8657b4bce16002758b5ef7056a4bd8009d62d7bd7b48ce16002758b57b384320418009d62d6696e4bce16002758b5ef5ed2f399800002758b59a5ed185002758b6035ecb71c58009d6548b5ef5ece16
  | 6, 5, 11 => 0x9d6528b5ef5ed60385c009d62d7bd7c4bce16002758b5ef4bcf23858009d62d7bd2f2e8526002758b5ef4bce10718009d6508b5ef5ece16002758b5ef7052f2bd8009d62d8117b460e16002755ed18384320858009d62d7bdb04bcb760022d7bd7b4bcc40298009d66697a2d7bd2f600275985ef5a12f3858009d62d7bdbf5dd2f60027595a2d7917b3858009d6315ed2f3842f6
  | 6, 5, 12 => 0x2758b5dc6697b4bd8009d5ef38471148216002758b5ef6757b4bd8009d5ef7057b4bc216002759a62d7bd7b3858009d660959ef5ece16002758b5ef7052f06d8009e62d7bd7b3846c6002758b5ef6e17b1c58009d62d7bd24384526002758a5ef5ed2f3858009d6478b5ef7057b6002758de2d7bce11498009d5ef5ed1938421600293889ef5ed2f2dd8009d6358b5ef5ece16
  | 6, 5, 13 => 0x2758b5ef5ed2f2d18009d62d7bd7b43ce169d62d5ed2f41ce11a1c009d62d7bd7b4bc426002757717b4bce102d800002758b5ef6b57b5002758b57b3c4710c98009d5ef5ece10841860022d7bdc15ed380298009d6568b5ef5ecf16002759862d7bda64bd8009d62d7bdb0564e16002758b5ef5ed2f2e5a758b5ef5ed2f3c4297002758b6105ed182dd8009d62d7bd7b4bce26
  | 6, 5, 14 => 0x22d7bd7b240710298009d62d7bd7b3c4aa600275985ef6a9684bd800002756697b4bc215002759862d7bdc11c58009d62d38471148326002758b5ef5ed2e3858009d62d7bd7b4bca86002758b5ef5ecb70418009d6568b5ef384526002758b5ef5ed182798009d62d7057b4bc3269d62d7bd7b4bce1179c009d62d7bdc97052f6001ef5ed2f384210298009d62d7bd7b4a0e16
  | 6, 5, 15 => 0x9d62d7bd7b4d4e16002758b5ef4ace11498009d62d5ed2f3840c6002758b5ef724fb3858009d66d8b57b384716002758b5ef5ed18385800a262d7bd6e4bce16
  | 7, 0, 0 => 0x2758b5ef5ed2f2408d7002758b61c7bd7b4bce1700275985ef5ed2f384217002757bd7b4bce10840a70027a9d62d7bd7b4bce17002758b6227bd7b384717002758b5ef5a12f384527002758b5ef5ed2f3845679d62d7bd7b4bce131c908002758b6037bd7b384717000008b57b4bce10c80a6002758b5ef5ed634bce17002758b5ef5ed1841ce170022d7bd7b4bd113840a79d6618b5ef7717b4bce18002809d62d7bd7b4bc907
  | 7, 0, 1 => 0x275889ef7717b4bce17002759862d5ed2f384327002758b57b4bce10c80a7002758b5ef5ed2f3844f7002758b5ef7957b4bc907002809d62d7bd7b484e1700000a3e2d7957b4bce16002758b5ef5ed434bc907002899d62d7bd6e4bce17002758b6117bd654bce17002758b5ef5ed2f384647002758b5ef4bce1240527000009d62d7bd7b4bcc46002758b5ef5ed2f2dca47002758b5ef5ed183e8e17002758b5ef7557b384717
  | 7, 0, 2 => 0x2938b6227bd7b4bce17002758de2d7bd7b384717002758b5ef5ed2f3844e7002829d62d7bd7b4bce170027590e2d7bd7b4bc9070027595a4a8b5ef5ece17002758b6107bd7b460e17002758b5ef5ed6e460e170027595a2d7bd7b384cc7002758b5ef4bcf3384527002758b5ef5ed5b4bce17002758b5ef5ed2f460907002758b57b4bce10c82a7002758b6117bd7b4bcb77002758b61e7bd2f384527002758b5ef7717b4bce17
  | 7, 0, 3 => 0x22d7c5ef5ed2f3840a7000009d62d5ed2f384326002758b5ef7817b4bce17002758b5ef5ed714bce17002758b5ef5ed2f444e17000009d62d7bd7b240716002758b5ef5ed5d384a77000008b5ef5ed383840a6002758b5ef4bce12c05270022d7bd7b4bce10280770028f9d62d7957b4bce17002757bd7b4bd07384217002758b5ef7057b4bcd47002758b5ef5ed6b4bce17000009d5ef5ed2f384216000008b5ef5ed2f2dc0a6
  | 7, 0, 4 => 0x2758b5ef4bce1148497002759862d7bd7b4bcb77002758b5ef5ed2f2dc0a7002758b5ef5ed504bce17002758b5ef5ed2f3a4e17002758b5ef5ed2f384ad70027595a2d7bd7b384717002758b5ef5ed2f384257000009d62d7bd7b4bccc6002758b5ef5ed2f384b27002758b57b4bd073843270027e9d62d7bd7b4bce17002758ee2d7bd7b4bce17002758b5fd7bd7b4bce170022d7bd7b4bce13500a7002757bd7b4bce1084197
  | 7, 0, 5 => 0x9d62d5ed604bcb76002757bd7b5b92f384217002758b5ef5ed18384c77002758b5ef7057b4bd037002758b5ef5ed554bce17002758b5ef5ed2f440e17002758b5ef5ed18384217002899d62d7bd7b384717002758b5ef5ed383840a7002758b5ef7057b5812f7002758b5ef5ed183843270027595a2d7bd7b384b77002758b6247bd7b4bce17002759be2d7bd7b3847179d62d7bd7b4bcfb3847189d62d7bddc5ed6e4bce18
  | 7, 0, 6 => 0x9d62d7bd7b4bcb76002758b57b5b92f384327000009d62d7bd18384526002758b5ef5ed2f384d170022d7bdc15ed2f3840a7002758b5ef5ed2f31ca77000009d62d7bd7b384776002758b5ef5ed4b4bce17002758b5ef76d7b4bce17002759bdef7717b4bce179d62d7bd7b4bce1240718000009d62d7bdc85ece16002758b5ef5ed18384a77000009d62d7bd654bce16002758b5ef769c15ed2f70022d7bd7b5812f3840a7
  | 7, 0, 7 => 0x9d62d80d7b4bcb76002759be2d7717b4bce17002949d62d7bd7b4bce17000009d62d7bd7b4bc866002758b5ef5ed2f384897000009d62d7bd7b4e0e16000009d62d7bd9a5ed2f6002758b6227bdc15ed2f79d62d88a117bd7b4bce18002758b5ef5ed2f3840779d62d879ef5ed2f384718002758b5ef5ed2f3845b7002758b5ef6357b4bce17002758b5ef5ed2f41cb77000009d62d7059a5ed2f6002758b6037bdc15ed2f7
  | 7, 0, 8 => 0x27595a2d7bd7b384107002758b5ef5ed444bce17002757bd7b4bce10c8217000009d62d7bd7b564e160022d889ef5ed2f3840a7002849d6568b5ef5ece17002889d62d7bd7b4bce17002758b6117bd7b41ce17002758b5ef5ed2f384d47002759be2d7bd7b4bcd17002758b5ef755c15ed2f7002758b5f17bd7b4bce1700275959ef5ed2f444e17002758b5ef5ed2f384b570022d80def5ed2f3840a7002939d62d7bd7b4bc907
  | 7, 0, 9 => 0x2939d62d7ad7b4bce17002809d62d7bd7b384717000009d62d7bd7b3846c6002758b5ef5ed5d384717002758b5ef7712f384527002757bd7b4bce131c217002758b5f27bd7b4bce179d63a8b5ef5ed2f384908002758b5ef5ed774bce17002758b5ef4bce11484f79d62d7bd7b4bce11c4668002758b6187bd7b4bce17002758b5ff7bd7b4bce170022d7bdd55ed2f3840a7002758b5ef5ed2f148457002758b5ef7557b3ece17
  | 7, 0, 10 => 0x27597a2d7bd7b4bce17002758b5ef61d7b4bce17002758b5fa7bd7b4bce17002769d62d7bd7b4bce17000009d5ef4bce1148216002758b5ef7297b4bce17002758b57b4bce131c327002758b5ef5ed604bce17002758b5ef4bce11484e7002758b6267bd7b4bce17002758b5ef5ed6e4bcb77002759b22d7bd7b4bce17002758b57b4bce10c8217002759d22d7bd7b4bce17000009d62d7bdb85ed2f6002757bd7b4bce129c217
  | 7, 0, 11 => 0x27594a2d7bd7b460e17002758b5ef5812f3ece17002758b5ef7957b384717000009d6618b5ef7052f6000009d62d4bce1148326002758b5ef4bd11384527002758b5ef7697b4bce17002758b5ef5ed4e4bce170028f9d6568b5ef5ece17002758b5ef5ed2f384a57002758b5ef7057b4bce17000009d62d5ed2f3c4326002758b6117bd7b4bc907002758b5ef5ed2f40ce17002758b57b4bce129c327002758b5f67bd7b4bce17
  | 7, 0, 12 => 0x2568b5ef5ed2f3840a7002758b6227bd7b4bce17002758b5ef5ed744bce170028f9d62d7bd744bce170027595a2d7bd7b3ece1700000a022d7bd7b4bcd46002758b5ef5ed18384717000009d62d6697b4bce16000009d6437bd7b4bcc76002759be2d7bdc15ed2f7002758b5ef5ed2f428e17002758b6037bd7b4bce17002758b5ef74d7b4bce17000009d66d8b57b4bce16000008b5ef5ed2f2400a60027595a2d7bdc15ed2f7
  | 7, 0, 13 => 0x2758b5ef5ed2f2400a7002758b5ef5ed4f4bce17002758b5ef5ed2f31cb77002758b5ef7557b4bce170026f8b5ef5ed2f3840a7002758b5ef5ed2f44ce17002758b5ef5ed2f2dc217002758b5f47bd7b4bce170027595a2d7bd7b5a0e17002758b5ef5ed18384b77002758b5ef6e17b5b92f7002758b6057bd7b4bce17002758b5ef5ed2f384827002899d62d7bdc15ed2f7002758b5ef5ed2f2dc3270027590e2d7bd7b384717
  | 7, 0, 14 => 0x2758b5ef5ed59384c77002758b6117bd7b384a770027595a2d879ef5ece17002758b5e57717b4bce17002758b5ef7552f3ece17000009d62d7bd2f2dc52600000a122d7bd7b460e16002758b60e7bd7b4bce17002809d62d7bd7b4bcd47000009d62d7bd7b384196002758b5ef7517b4bce17002758b61e7bd604bce170027595a2d7bd7b384907002758b5ef5ed2f2dca77002759862d7bd7b4bc907002898b5ef5ed2f3840a7
  | 7, 0, 15 => 0x2758b5ef5ed2f3845d7002799d62d7bd7b384717000009d62d7bd7b4bc9060027c9d62d7bd7b4bce17002757bd7b4bce11c4217002758b57b4bce10c82d7002758b5ef4bce13505279d62d889ef5ed6e4bce18002758b5ef5ed2f3849e7002758b5ef5ed2f490e17002969d62d7bd7b4bce179d66f9862d7bd7b4bce18002758de2d7bd7b4bce17002757bd7b4bce10841f7000009d6408b5ef5ed2f6002758b5ef5ed2f418e17
  | 7, 1, 0 => 0x2758b5ef5ed2f384847002809d62d7bdc15ed2f70028f9d6297bd7b4bce17002758b57b4bce11c4327002758b5ef7057b5752f7000009d62d7bdc15b92f60027595a2d7bd7b4bce17000009d62d7bd7b438e16002819d62d7bd7b4bce17002757bd7b4bce12dc2170027595a2d7bd7b384b07002849d62d7bd7b460e1700275985ef5ed684bce17002758b5ef5ed2f41c907002758b5ef7052f384b07002758b5ef77d7b4bce17
  | 7, 1, 1 => 0x2759322d7bd7b4bce17002939d62d7bd7b384717002758b5ef5ed2f384007002808b5ef5ed2f3840a7002899d62d7bd7b4bce17002758b5ef5812f3845270022d7bd7b5752f3840a7002959d6568b5ef5ece17000009d62d7bd7b484e16002758b5ef5ed2f2dcb37000009d62d7ad7b4bce16002758b57b4bce12dc327002758b5ef7857b4bce17002758b5ef5ed2f4ace17002759be2d7bd7b4bce17002758b5ef5ed394bce17
  | 7, 1, 2 => 0x2898b5ef5ed6e4bce17002758b5ef5ed6e4bc907000009d62d7bd7b4bcda6002759822d7bd7b4bce170028f9d62d7bd7b460e17002758b5ef795c15ed2f7002758b6007bd7b4bce17002758b5ef6457b4bce17002758b6137bd7b4bce17002758b5ef6a97b4bce17002758b5ef5ed2f3843070027595a2d7bd7b384527002758b5ef5ed2f384247002758b5ef7052f384527002909d62d7bd7b4bce170028f9d62d7bd7b4a0e17
  | 7, 1, 3 => 0x22d7bd7b4bd183840a7002758b5ef5ed183ece17002758b5ef5ece1084197000009d62d7bda65ed2f6002758b5ef705a85ed2f7002758b6227bd2f3845270027590e2d7bdc15ed2f7002758b5ef5ed2f2dc717002849d5ef5ed2f3842170022d7bde55ed2f3840a7002758b6037bd2f384527002758b5ef7057b4bd187002758b60a7bd7b4bce170028d9d62d7bd7b4bce17002758b5ef5ed2f384a37002758b5ef5ed2f384167
  | 7, 1, 4 => 0x9d6618b5ef7957b4bce18002758b5ef5ed2f384af7002758b5ef5ed2f2403270022d7bd7b4bce1028067002758b5ef5ed68460e170027590a2d7bd7b4bce17000009d62d7bdc15ec716002758b6117bd7b384717002438b5ef5ed2f3840a7002849d62d5ed2f384327002758b6017bd7b4bce17002758b5ef5ed6a4bce17002758b5ef5ed2f384017002758b5ef7552f384527002758b60f7bd7b4bce17002758b5f47bd2f384527
  | 7, 1, 5 => 0x2759ba2d7bd7b4bce17002758b5ef5ed2f3c4e17002758b61e7bd7b460e17002758b5ef5ed2f29c907002758b5ef5ece11c46c70028f9d5ef5ed2f384217002758b5ef5ed2f458e17002758b5ef5ed2f3841b7002758b5ef5ed2f31c9070027595a2d7bddc5ece17002758b57b4bce10c82f7002809d62d7bd7b4bce17002758b5ef5ed2f240217002758b5ef5ed5d4bce17002758b5ef5ed18384907000008b5ef5ece11c40a6
  | 7, 1, 6 => 0x2758b5ef7957b4bce17002849d62d7bd7b4bcb77002759862d7bd7b384717002757bd7b4bcfb384217002758b5ef5ed434bce170027591a2d7bd7b4bce17002758b5ef5ece11c40a79d62d7bd875ed2f384718000009d62d7bdce5ece16002758b5ef7257b4bce170028f9d62d5ed2f3843270027595a2d7bd7b5ace17000009d62d7bd2f240526000009d6567bd7b384216002758b5ef5ed2f3848d79d62d7bd7b5812f384718
  | 7, 1, 7 => 0x2758b57b4bcfb384327002759be2d7bd2f384527000009d6568b5ef5eccc6002758b5ef5ed2f460e17002757bd7b5a12f384217002758b5ef5ed2f3842b7002758b61e7bd7b4bcc47000009d6568b57b3843260027595a2d7bde05ece179d62d7bddc5ed2f3849080027595a2d7bd7b444e17002758b5ef5ed18384b070027595a2d7bd2f384527000009d64a8b5ef5ece16002758b5ef5ed2f4a0e17002979d62d7bd7b4bce17
  | 7, 1, 8 => 0x9d62d7bd7b574a76002758b5f87bd7b4bc907002758c62d5ed2f384327002758b57b5a12f384327002939d62d7bdc15ed2f7002758b5ef7057b40ce17002757bd7b4bce1240217002899d62d7bd2f384527000009d6528b5ef5ece16002758b5ef5ed2f384067002758b5ef6a17b4bce17002758b60a7bddc5ece170027590e2d7bd7b4bce17002758fe2d7bd7b4bce17002789d62d7bd7b4bce17002758fa2d7bd7b4bce17
  | 7, 1, 9 => 0x2758b61e5ed2f384327002759622d7bd7b4bce17002758b5ef5ed2f3844570028f9d62d7bd7b4bcb77002758b5ef5ed18384527002758f22d7bd7b4bce17002758b57b4bce1240327002938b5ef5ed2f3840a7002758b5ef5ed07384717002758b5ef7057b4bc3c700275879ef5ed2f384217002759c22d7bd7b4bce179d62d7bdd55ed2f384718002758b5ef5ece11c4687000009d62d7bd7b384716002758b5ef5ed654bce17
  | 7, 1, 10 => 0x22d7bd7b4e12f3840a7002758b5ef5ed684bcb770027595a2d7bd7b384d4700000a4e227bd7b4bce16a4e759862d7bd7b4bce18002799d62d7bd7b4bce179d62d7bd7b4bd073847e8002758b6117bdc15ed2f7000009d62d7bdb04bce16002758b5ef5ed2f3ecb77002758b5ef5ed2f3847e7002758b5835ed2f384327002757bd7b4bce12c0217002758b5ef5ed2f384817002757bd805ed2f384217000009d6568b5ef5ecb76
  | 7, 1, 11 => 0x2757bd7b4bce1148217002758b57b4f12f384327000009d62d7bd8d5ed2f6002809d62d7bd2f384527002839d62d7bd7b4bce17002779d62d7bd7b4bce17002758b5ef5ed2f2dc907002758b5ef5752f384527002758b5ef5ed2f384a67000009d62d7bd7b4bcd16000008b5ef7057b4bc0a60022d845ef5ed2f3840a7002758b5ef5ed6e384717000009d62d7bd7b52d2f6002758b5ef5ed2f240717002758b57b4bce12c0327
  | 7, 1, 12 => 0x2809d6438b5ef5ed2f7002758b5ef5ed2f414e17002758b5ef7057b4bc0a7002758b57b4bce1148327002758b5ef5ed524bce17002758b5ef5ed2f3e0e170027595a2d7bd7b580e179d62d7bd7b4bce1350908002758b5ef5ed5b460e17002939d62d7bd7b4bce17002939d6227bd7b4bce17002758b61e7bd7b4bcb77002758b5ef5ed2f2408679d62d7bd7b4bce1240898000009d62d7bd7b384106002758b5ef7717b460e17
  | 7, 1, 13 => 0x2758b5ef5ece11c4217002618b5ef5ed2f3840a7002758b5ef5ed2f384777002758b5ef5ed2f384c17002758b5ef5ed2f2dcb07002758b61d7bd7b4bce17002758b5ef5ece11c4327002758b5ef7217b4bce17002758ea2d7bd7b4bc9070027f9d62d7bd7b4bce17002758b5ef7952f384527002758b5ef5ed2f3843c7002859d62d7bd7b4bce170027595a2d7bdc15ece17000009d5ef5ed18384216002759862d7bdc15ed2f7
  | 7, 1, 14 => 0x2758b5ef5ed384bce17002758b5ef5ece129c717002849d62d7bd7b4bc9070027597a2d889ef4bce170027595a2d80def5ece170027590e2d7bd2f3845279d62d80def5ed2f384298002758b5ef5ed2f3841d7002789d62d7bd2f384527002758b5ef5ece131c717002758b5ef6e97b4bce17000009d62d5ed18384326002758b5ef5ed2f384a47002758b5ef5ed18444e17002758b5ef4bd18384527002758b5ef5ed2f384c67
  | 7, 1, 15 => 0x2758b5ef4bce1148457002758b5ef5ed2f2dc5279d62d7bdd55ed2f3843889d65c8b5ef5ed604bce18002758b5ef5ed18440e17002758b5ef5ed594bce17002758b5ef6997b4bcb77000009d66f7717b4bce16002757bddc5ed2f384217002758b5ef7057b4bd0770027595a2d7bdd55ece17000009d62d7bce11c4526000009d62d7bdc15ed2f6002758b6117bd7b4bce17002758b5ef5ed2f384ae70027595a2d889ef5ece17
  | 7, 2, 0 => 0x22d7bd7b4bce10280579d62d889ef5ed2f384908002758b5ef5ed2f3846c7002758b5ef5ed2f384a27002758b5dc5ed2f38432700000002758b59a5ed2f50022f8b5ef5ed2f3840a7002759ae2d7bd7b4bce17002758b5ef5ed2f3845870022d7bd7b4bd073840a7002758b5ef6c12f384c77002758ce2d7bd7b4bce17002758b61b7bd7b4bce17002759322d889ef5ece17002758b5ef5ed073ece17000008b5ef5ed2f3840a6
  | 7, 2, 1 => 0x2757bd7b4bce9384217002758b5ef5ed5f4bce17002758b5ef5ed2f3842a7002758b5ef7057b5b92f7000009d6568b5ef5ec906002759862d7bd7b4bce17002758b5ef5ed2f384357002758b5ef5ed2f3840a7000009d57b4bce10c8216002758b5ef5ed2f3840470027599e2d7bdc15ed2f7002757bd7b4bd11384217002758b60d7bd7b4bce17000009d62d8457b41ce160028f9d62d7bd7b4bc907000009d62d7bd7b460b76
  | 7, 2, 2 => 0x2899d6568b5ef5ece17002939d62d7bd2f384527002758b5ef5ecf7384717000009d62d7bd7b4bc9e6002758b5ef7717b4bcb77002759be568b5ef5ece17002758b5ef5ed684bc907002758b5ef5ed674bce170022d7bd7b5b92f3840a79d62d845ef5ed2f384268002758b5ef6757b5812f7002758b5ef5ed2f350c77002758b5ef5ed2f3ec907002758b57b4bd11384327002899d62d7bd7b490e17002758b5ef5ed18384d47
  | 7, 2, 3 => 0x2758b5ef5ed2f384057002758b6217bd7b4bce17002758b5ef7057b4bc327002758b6297bd7b4bce17000009d5ef5ed2f2dc216002758be2d7bd7b4bce17002758b5ef5ed2f384dd7002758b5ef5ed2f384377002759222d7bd7b4bce17002758b5ef5ed2f41ce17002758b5ef5ed60460e17000009d62d7bdc14bcb060028f9d62d7bd7b4bcda7002758b5ef5ed2f384687000009d62d7bd7b4bce16002759862d7bd684bce17
  | 7, 2, 4 => 0x2757bd7b4bce1350217002758b5ef7a17b4bce170022d7bd7b4bce10c80a7000009d62d5ed2f2dc326002758b61a7bd7b4bce179d62d861ef7717b4bce18002758b5ef5ed2f3e8e17002758b5ef5ed2f444b77002848b5ef5ed2f460e17002758b5ef7057b4bcc77002758b61f7bdc15ed2f7002758b5ef5ece12dc717002758b5ef5ed2f384197002758b5ef7057b4bc217002758b61e7bd7b4bc907002758b5ef7057b460e17
  | 7, 2, 5 => 0x2758b57b4bce1350327000009d62d7bdaa5ed2f6002758b6227bd7b460e17002758b5ef5ecfb384a77000009d62d7bdc14bc526002758b6117bd2f3845270027599e2d7bd7b4bce17002758b5ef5ed2f2c09070022d7bd7b4bce131c0a7002758b5ef5ed2f2dcad7002758b6037bd7b460e170022d7bd7b4bce10840a7002758b5ef7a57b4bce17002758b5ef7057b4bca770027e9d62d7bd7b4bcb77002758b61e7bd7b438e17
  | 7, 2, 6 => 0x2759762d7bd7b4bce17002758b6067bd7b4bce17002757bd7b5812f384217002758b5ef5ed2f438e17002758ce2d7bd2f3845279d62d7bd7b4bce129ca28000008b5ef4bce11480a6002758b5ef7557b460e170028f8b5ef7957b4bce17002758b6107bd7b4bce17002758b5ef5ed6e4bce17000009d62d879604bce16002757c9ef5ed2f3842170022d7bd7b4bce129c0a7002759ca2d7bd7b4bce179d62d7bddc5ed604bce18
  | 7, 2, 7 => 0x2759862d7bd2f384527002758b5ef4bce11480a7002758b5ef5b9684bce17002758b5ef5ed18418e17002758b57b5812f384327002758b5ef5ed2f484e17002758b5ef5ed2f240527002849d62d7bd7b384717002758b5ef6757b4bce17002757bdc15ed2f384217002809d6568b5ef5ece17002758b5ef70d7b4bce17002758b5ef7517b460e17002769d5ef5ed2f3842170027595a2d7bd7b574e17002758b5ef5ed2f384267
  | 7, 2, 8 => 0x2758b6035ed2f384327002757bdd55ed2f384217002758b5ef5ed2f384c77002758b61f7bd7b4bce17a02758b5ef5ed2f384908002758b5ef5ed2f384147002758b5ef5ed2f38421700275889ef5ed2f3842170027595a2d7bde55ece17000009d62d7bd7b460906002758b5ef5ed2f350b77002758b5ef5ed3f4bce17002758b5ef5ed2f3843270027580def5ed2f384217002758b5ef5ed2f2dcb57002758b5c15ed2f384327
  | 7, 2, 9 => 0x2899d62d7bd7b460e17002758b5d55ed2f384327000009d5ef5ece1084196002758b5ef5ed2f384c47000009d62d7bd2f384526002758b5fb7bd7b4bce17002759be2d7bd7b460e17002758b5ef7217b580e170028f9d62d7bd7b3847170027a9d62d7bd7b4bc9070027595a438b5ef5ece17002758b6225ed2f384327000009d62d7bd7b4bcf16002758b5ef5ed2f384a77002758b5ef7397b5a0e170027595a2d7bd7b460e17
  | 7, 2, 10 => 0x9d62d7bdc15ed036002758b5ef6c17b4bce17000009d5ef5ed2f24021600275962568b5ef5ece17002758b5ef5ed683847179d6438b5ef5ed2f384908002758b5ef7059a5ed2f70022d7bd7b4bce11c40a7002758b5ef5ecfb384717002879d62d7bd7b4bce17002758b5ef7057b4bcb77002758b5ef7717b4bc907002758b5ef7057b4bc7179d62d845ef5ed2f384718002758b5ef5ed604bcb77002758b5ef4bd07384527
  | 7, 2, 11 => 0x2757bd7b4e52f384217002758b5ef5ed2f384b370028e9d62d7bd7b4bce17002939d62d7bd774bce17002758b5ef5b92f384527002758b5ef7397b4bce17000009d62d5ed2f240326002758b5ef5ed2f44490700275959ef5ed2f384217002758b6227bd7b4bcb77002758b5ef5ece1240717002758b5ef5ed5c4bce17002758b5f87bd7b4bce17002758b6037bd7b4bcb77002758b5ef5ed5e4bce170022d7bd7b4bce12dc0a7
  | 7, 2, 12 => 0x2758b6117bdd55ece170027595a2d7bd7b4bccc7000009d6567bd7b444e16002758b5ef5ed4b4bcfb7002899d5ef5ed2f3842170027595a2d5ed2f3843270027592a2d7bd7b4bce17002758b5ef5ed2f3840b7002758b61e7bd7b384717002758b5ef5ed2f384027002758b5ef5ed2f384cc7002758b6117bd7b4bcc17002759bdef5ed2f3842179d6618b5ef5ed2f384718002758b5ef7557b4bcb77000009d62d7bd7b4bc456
  | 7, 2, 13 => 0x2758b57b5812f384b77002758b5ef5ed2f3c4327002939d6568b5ef5ece17002758b5ef5ece12c0717002757bd7b4bce1084167002899d62d5ed2f3843270027594a2d7bd7b4bce17002758b5ef5ed2f3841f70022d7bd7b4bce1028087002809d62d7bd7b460e170028c9d62d7bdc15ed2f7002758b5ef5ed2f3dce17002758b5ef5ed5d460e17002758b5ef5ed2f3842d7002849d62d7bdc15ed2f7002759be2d5ed2f384327
  | 7, 2, 14 => 0x2759b62d7bd7b4bce179d62d889ef5ed604bce189d62d7bd7b4bd07384718002758b5ef4fd2f384527002758b5ef4bce1148327002939d62d7bd7b4ace17002758b5ef5ed2f2dc9e7002758b57b4bce10c83070022d7bd7b4bce53840a7002919d62d7bd7b4bce17002809d62d7bd7b4bca77002758b5ef5ed2f384717002758b5ef5ed5d4bca77002848b5ef5ed2f3840a7002758b5ef5ece11c4667002758b5ef5ece11c46a7
  | 7, 2, 15 => 0x2758b6035ed2f384b77002758b5ef5ed2f384867000009d62d7bd7b40ce160028f9d62d7bdc15ed2f7002758b5ef4bce129c527002758b5ef5ed2f2408970027595a2d7bd7b4bcb77002758b5ef6697b4bce17002758b5ef79d7b4bce17002758b5ef7957b460e17002758b5ef4bce131c527002758b5ef6357b4bc907002758b5c16697b4bce170027b9d62d7bd7b4bce17002758b5ef4bce1148217002758b5ef5ed2f384b77
  | 7, 3, 0 => 0x2809d5ef5ed2f3842170027590e2d7bd7b4bcc77002899d62d7bd7b4bcb77002757bd7b5752f384217000009d62d7bd7b4bc3c60028f8b5ef5ed2f3840a7000009d6568b5ef7057b60027595a2d845ef5ece17002758b5ef5ed2f3847a70027590e2d7bd7b460e17002759b62d8897b4bce17002759be2d7bd7b4bcb77002939d62d7bd7b4bcdd7002758b5ef5ece11c4527002758b5ef5ed2f3509070022d7bd7b4bce1028097
  | 7, 3, 1 => 0x2849d62d7bd7b4bce170022d7bd7b4bcfb3840a7002758b5ef5ed604bc907002759ae568b5ef5ece17002809d62d5ed2f384327002758b5ef7057b5a12f7002758b5ef6e17b4bce17002758b57b5752f3843270000095a2d7bd7b3840a6002758b5ef5ed2f3840879d62d7bd7b5b92f384718000009d62d7bd7b4bcc16002758b5ef7057b4bcfb7002757bd7b4bce10841b7002758b5ef5ed5a4bce17002758ea2d7bd7b4bce17
  | 7, 3, 2 => 0x9d62d7bd2f148456002757bd7b4bd18384217002758b5ef5ed2f384d77000009d62d7bdd53ece160027595a2d7bd7b3840a7002759862d7bdc14bce17002758b5ef5ece11c4647002758b5ef5ed2f3844c70022d7bd7b5a12f3840a7002759862d7bd604bce17002758b57b4bcf1384327002757bde55ed2f384217002758b5ef7057b4bc907002758b5ef5ed2f384107002758b5ef5ed2f394e170028c9d62d7bd7b4bce17
  | 7, 3, 3 => 0x2808b5ef5ed2f384d47002758b57b4bce10c82b7000009d62d7bd7b490e160027590def5ed2f384c77000009d6378b5ef5ece16002758b5ef5ed2f384097002758b6037bd7b4bc9070027590def5ed2f384217000009d62d7bd774bce16002758b5ef7717b384717002758b5e55ed2f384327002758b61e7bdc15ed2f70022d7bd7b4bce12400a700275986568b5ef5ece17002758b5ef5ed2f3842f7002759022d889ef5ed2f7
  | 7, 3, 4 => 0x2758b5ef7557b4bc907002758b5ef5ed2f3849670027590e2d5ed2f384327002758b5ef5ed534bce170028f9d62d7bd7b4bce17000009d5ef5ece11c4216002758b5ef5ed5d4bcb77002758b5ef7ad7b4bce17002758b5ef5ed18384a670022d879ef5ed2f3840a7002758b5ef5ed2f240827002758b57b4bd18384327002758b5ef5ed2f3849a7002758b5ef5ed2f384037002758b6257bd7b4bce17002758b6227bd7b4bc907
  | 7, 3, 5 => 0x9d62d7bd7b4ace16002758b5ef5ed2f3ece17002758b5ef5ed2f3843870027595a2d7bd7b41ce170022d7bd7b4bce12c00a7000009d62d5ece11c4326002939d62d7bd7b460e17002758b5ef5ed11384717002758b5ef4bce11c45270022d7bd7f5ed2f3840a7000009d6568b5ef5ece16002758b5ef5ed2f3842979d6618b5ef5ed2f384908000009d65e8b5ef4bce16002758b5ef7057b4bcb07002809d62d7bd7b4bcb77
  | 7, 3, 6 => 0x2758b6115ed2f41ce17002758b5ef5ed2f3e4e17002758b5ef5ed2f460b77002758b5ef7057b4bc527002758b5ef5ed18384777000009d62d7bd744bce16000009d64c8b5ef5ece16002758b5ef7497b4bce17002758c62d7bd7b4bce17002759022d7bd7b4bce17002758b5ef5ed684bce17002758b5ef7957b4bcb77002758b5ef5ed6c4bce17002758b5ef7417b4bce17002758b5ef4bce12dc527002758b5ef705b75ed2f7
  | 7, 3, 7 => 0x27595a2d7bd7b5b8e17002758b61e7bd7b4bce17002758b5ef7056e4bce17000009d62d7bdc15ed186002758b6117bd7b460e170027595a2d7bd7b4bc907000009d62d829ef5ece16002759ca568b5ef5ece170022d7bd7b4bce11480a7002758b5ef5ed724bce17000009d62d7bd7b4bcdd6002758b5ef5b9604bce170027590e2d7bd7b4bcb77002758fa2d7bd7b4bcb77002758b61e5ed604bce17002758b5ef5ed2f384907
  | 7, 3, 8 => 0x2758b5ef6017b4bce17002758b5ef5ed2f384cd7002849d62d7bd2f384527002758b5ef5ed2f384a07002899d62d7bd7b4bc907000008b5ef5ed183840a6002758b5ef6a97b5a12f7002758b5ef5ed2f450e17002779d62d5ed2f384327002939d5ef5ed2f384217002758b5ef60d7b4bce17002758b5ef5ed2f3cce17002759be2d7bd7b4bc907002759722d7bd7b4bce17002758b5ef5ed2f240847000009d62d7bd7b2dc716
  | 7, 3, 9 => 0x2757bd7b4bce10841d7002758b5ef5ed3c4bce17002758b5ef771c15ed2f70028f9d66f8b57b4bce17000009d6617bd684bce16002758b5ef5ed2f384da7002758b5ef5ed2f384667002758b5ef5ed2f3846a7002758b5ef4bce11484c7002939d62d5ed2f384327002899d6618b5ef4bce179d6618b5ef5ed2f384528002758b5ef5ed2f384b07002929d62d7bd7b4bce17002758b5ef5ece1350717002758b5ef5fd7b4bce17
  | 7, 3, 10 => 0x9d62d7bd9d5ed2f6000009d5ef7057b4bc21600275845ef5ed2f3842170027595a2d7bd7b384c77002758b5ef6997b4bce170022d7bddc5ed2f3840a7002758b5ef5ed2f384d870027595a2d7bd7b384217000009d6297bd7b4bce16002758b5ef5ed2f384497002959d62d7bd7b4bce17002758b5f97bd7b4bce17002759862d7bd7b460e170027595a2d7bd7b384327002758b5ef5ed183840a7002758b5ef6dd7b4bce17
  | 7, 3, 11 => 0x9d6568b5ef384526000009d62d7057b4bc326002758b6115ed2f384327002758b5ef7057b4bd117000007bd7b4bce10840a6000009d62d7bd7b4a0e16002758b5ef7057b384717002758b5ef5ed2f3840d7002758b5f67bd7b384717002758b5ef61d7b3847170027595a2d7bd7b384a77002758b6027bd7b4bce17002758b5ef5ed2f3845270028f9d62d7bd2f384527002758b6147bd7b4bce17002758b5ef5ed60384717
  | 7, 3, 12 => 0x2758b5ef5ed524bcb77002758b5ef4bcfb3845279d62d7bd7b5752f3845d8002758b5ef5ed5d4bc907000009d62d7bd7b460e1600000a262d7bd6e4bce169d62d7bd7b4bce1240328002939d62d7bd7b4bcb77
  | 8, 0, 0 => 0x9d62d7bd7b5752f385e899d62d7bd7b4bce179d66f8b5ef5ed2f385e7595a2d7bd7b4bce17002758b5ef5ed2f241a758b5ef7557b4bce179d62d889ef5ed2f385e758b6037bd7b4bce179d62d7bdc15ed2f385e758b5ef5ed604bce179d62d7bd7b4bce1351c009d62d7bd7b4bcb76002758b57b4bce10c9a758b5ef5ed2f444e17002757bd7b4bce1085a758b5ef7717b4bce17
  | 8, 0, 1 => 0x9d62d7bd7b4bce1085e758b5ef5ed2f3843279d62d7bd7b5b92f385e758b5ef5ed2f41ce17002758b5ef5ed2f385a759862d7bd7b4bce179d62d7bd7b4bce1029c008b5ef5ed2f3840a6002758b5ef7057b4bda758b6117bd7b4bce17a4e758b5ef5ed2f385c009d62d7bd7b3847169d6438b5ef5ed2f385e758b5ef5ed2f460e179d62d7bde55ed2f385e809d62d7bd7b4bce17
  | 8, 0, 2 => 0x9d62d7bd7b460e169d62d7bd7b4bce1149e758b5ef5ed2f384b079d62d879ef5ed2f385e758b5ef5ed2f3849079d62d7bd7b5a12f385e758b5ef5ed2f3ece170027595a2d7bd7b385a8f9d62d7bd7b4bce17a12758b5ef5ed2f385e758b5ef5ed2f384b779d62d7bd7b4bce11c5c009d62d7bd2f3845269d62d7bd7b4bce129de758b5ef5ed2f384c77
  | 9, 0, 0 => 0x9d62d7bd7b4bce16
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
  | 0, 0 => 0x1fe07f8c00001c7871e1b000000199b667800001f9992661000000e1e3879000001f807e01c0000001fff800c0000000001fff
  | 0, 1 => 0x1ffc1800000003fc0fff807e01cff03f80000007003ffe07ffe00300fff80000000c00001ffffffff000007ffff800000001f8001ffc
  | 0, 2 => 0x1ce390199b6678738e40000199ee31c6fe66499878c71a000006611ffc1ffffffffc7ff063878e1e41ffc1800007ffc7ff06000001e4
  | 0, 3 => 0xfffff800000003fc001f8001ffcff000000007ff003f0007f81fe300fc0000007f8f800f9c7871e1be003e00000786f800f800000000
  | 0, 4 => 0x1ffc1801e3879003f060078e0000003f8001f8003fffffffffffffffffffffff8003ffffe07fffffffffff800007fffffffe00001ffc
  | 0, 5 => 0x1fff800003fe407fec00300fc001fe0000f800f807871e1b0003e01e1c000c038e40666c002001c68066480040071a00000000
  | 0, 6 => 0xfffff81ffffffffc00007fffffc00fffffffffffc03ffff8001ffc00fff81ffffffc03ffe07ffe00300fff81fff800003ffe00000000
  | 0, 7 => 0xfffc7fe0048793fc0fff801201ce3006fe66499878c01bf8012000e30007e00000007ff063878e0041ffc18e00387907c0063800e004
  | 0, 8 => 0x1ce390001b6678700e40666d99e1c0390001b0070700000000001ce3ffffffff800f8c71bf9992001e303ffe01f80038c71bf8012661
  | 0, 9 => 0xff03f80000000000001f807e000ff03e7e01c0073fc001f800001ce003e71e1c006f800f9c0071e1be003e7001c0060738e40666c01e
  | 0, 10 => 0xfc07e01fff8ffc0ffffffffffff03f81fe07f8ffc0ffffffe01fff03ffe01ffffffc0fff807e01cff03ffe01f8003fc0fff800001c
  | 0, 11 => 0x31c0fe66499840c7023878e1e4031c08e06081800c70200000000ffffffffff807ffff01fff8001fffffffe1ff8073ffffff807ffff
  | 0, 12 => 0x1cfc1001e3079003f00007801e01ce390019b0670738040060c184e31c6fe06481800c71a3999206103fc18e1e381807ff06381821e4
  | 0, 13 => 0x1ffc18e00007907ff06007801e01ffc18018306107ff060000000000fc00e1e38780000003878e0001ffc00e1e007907c000380001e4
  | 0, 14 => 0x1ffc1ffffffffc7ff07c7871e1b1ffc1fe7e79f947ff07f87fe1fc1ffc18ffff879c7ff063878ffff1ffc18e1e387907ff063878e000
  | 0, 15 => 0xfffc7fe1e787907fffe3fffe1e71f03e0fe1c079c7ff1e39f9e1e51ffff8e1ff8793ffffe3878ffffe003e0e1e3f86ffff1e3878e7e5
  | 1, 0 => 0xe30067e60419878c001f800066000fc0006607f8c0070001980661e003e70604786f80019c1810601ffffffe1ff87f383ff9c07f01f8
  | 1, 1 => 0xe31c6fe66480038c71bf8000660e31c68000000038c001f9992660001c07e664998780019f9992601000007e66480038c701f9980661
  | 1, 2 => 0xe3ffffe664998f8c71bffffffffe31c68199b667b8c71bf9f9e7e5e31c6fe67f99f78c71bffffe663e31c6fe664ffff8c71bf9992661
  | 1, 3 => 0x1c1f90067b19f78ffffffffe663e3e397f99b198b8ff1ff9f9e661e31fffe67f9987ffffff9993fff1ce397e664e67bfff1ff99927e5
  | 1, 4 => 0x38018186068000e0000000000000001818000000000000018180000001800600bfff1ff9f9e7e5fce07707871e17fc7fff99fe67d
  | 1, 5 => 0xe000000000000000006600000000000000066000c7e23e1e387a1c0390181b6078000f80787181be003e01818786c000e00666d99e
  | 1, 6 => 0x1c00000000667070000000000001c000000000000000000000181800000000000000038e00666199ae3e06ff984e6080380006601982
  | 1, 7 => 0x1c000018186670000e00606181a1c0000180066787071a0199399d1ce01001836670700e40006d99c1ce39000006678700000666d99e
  | 1, 8 => 0x199b000000000000000001ce38019986678738000660199e1ce00000006670700000660199c1c038018186678700e00000199c
  | 1, 9 => 0x1c000000006670038e00666d99a00e000199b6608000e00666d81a000380199b0000000000666d818e31c68199b1984700e40666c01c
  | 1, 10 => 0x1ce39018186068738e5f99926611ce390001b0070738e4000000001ce000199b6678700e00666d99e1c0000199b6670700000666c000
  | 1, 11 => 0x1ce390199b6608738e40666d81a1ce390199b0000738e40660199e1ce39018186678738e40000199c1ce39000000000738e406601982
  | 1, 12 => 0x1fff98199b67f873ffe0666d99f1ce397fffffffc738e407fedfff1ce3901fffe67c738e40666dfff1ce390199b6678738e40666d99c
  | 1, 13 => 0x1ce3901fffe678000f807fff81b1cff901ffb667c738fc07e7d99f1cff9819fbe678738fe0667f99efffff8199b7ffc73fe40666dfff
  | 1, 14 => 0x1fff98f9fbe7f87ffe60666d99e1ffc18f9fb879073fe4067ed9feffe3fff99fe67bfc0fffe67e01c1cfff81fffe67c73ffe0666d99e
  | 1, 15 => 0x1e00786c0000000001e181f0018fe03f81f800f807801e1b0000001e00780c00000000000000000001e0000000000000001e00
  | 2, 0 => 0xe0000700007863800000000000000000700000000000e007fedfff0003801e18786c000e007801e0300038018186068000e000000000
  | 2, 1 => 0xe003871e18786f80001c7801e1be00007000078638000007801e03e0000000000003800e1c6061e1ae0fc1f01e3f863800f9c0001e1b
  | 2, 2 => 0xe000071e1c786f80001c7871e180003871e1c786c00001c7871e030003871e1c60687ff07c78701e40000071e1c00000000000000000
  | 2, 3 => 0xe003e000006063800f806001802e003e706041807800f83878e1e4e003e7001c0063800f807870003e003e00000786f800f800000000
  | 2, 4 => 0xe003e700000003800f807861e1be003e000007863800f807801e03e003e01e000003800f800001e00e003e01818606b800f806060000
  | 2, 5 => 0xe003e71e1c786f800f9c7871e18e003e71e1c780f800f9c787181ae003e71e1c0003800f9c7801e1be003e71818786b800f9c0001e18
  | 2, 6 => 0xe003e7fffff86f800f9ff871fffe003e71ffc7fef800f9c7e7df9fe003e7fe7cf9ef800f9ff87fe1fe003e71ffff86f800f9c7871fff
  | 2, 7 => 0xff03fffe1ff87f800f9ff87fe1be303effe1cf86f83fffc7fffe1be003e71ffff86f800ffc787fe1bffffff1e1c7fff800f9ffffffff
  | 2, 8 => 0x1c00001e007e7c738e40666df9e1c000000007e700380007e01f83e31feffe7cf9ef800f9ff9f3e1be303e7fe1c79ef8c71bff993e63
  | 2, 9 => 0xfc000700007e73838f9c7e71f9be003e71f9c786f800f9c7871f9b1ce3901f9b7e7c738e40666d99e0003801f9b786c738e407e6d99e
  | 2, 10 => 0xe003e0199b0003800f8000000001ce3971f9f6678738e40666d99e0000071f9f0003f00f9c7871f9fe003e71e1c786ff38e5c666df9e
  | 2, 11 => 0xfce3f71f9f7e7ff38fdc7871e1bfce3f0199b667bf38fc00000000e003e71f9f786f800f9c7871e1b
  | 2, 12 => 0x380007e01fe30000001e007f8c0000000001fe000e00019807f88000fe0007ffe000fc0000007f8c0000000001fe0
  | 2, 13 => 0xfc07e01f807003f00000000000000001fe07f8c0000007f81fe00000001fe0780c0380007f81982ff03f81fe000700000007f80000
  | 2, 14 => 0xfc001fe0000003f0007801fe300fc0019807f8803f0000001fe000fc000000000003f0007801e0300fc001980660803f0001980661
  | 2, 15 => 0xfc07fffffffc03f0007fedfff00fc001fffff8c03f0007f81fff00fc001fe07f8c03f0007f81fe000fc001fe0780c03f0007f81982
  | 3, 0 => 0x1ffc18ffe3ff9c7ff063878e1e41ffc18ffe387907ff063878ffe400fff81fffff8c03f0007ffffe300fc181fe3ff8fffffe07f81fff
  | 3, 1 => 0xfc001fe07fef8ffffffffffe3e3fc6fffe4ff8f8ff1bf9992661e31c6fffe499878ff01fff81fe3e31c6fe664ff878c001f8001fe0
  | 3, 2 => 0x1c000000000000700000000199c1c0000000000000000000001ff81c000000006670000000000000000ff801ff87fec03f0007fe1fe3
  | 3, 3 => 0x1c03801e187ffc000e007861e1b1ce390199b7ff8738e40666d99e1ce390199b66787000000001ffc1c000000007f80700000000199c
  | 3, 4 => 0x1cff801ff87ffc73f0007f81fff1cfc000000667003f0007f81ffb00fc001fe07f8c0000007f81e1b1c00001fe06670738e407e6dfff
  | 3, 5 => 0xfc001fe07f8c738e407fedf9f0003801ffb786c000e007fec000000380199b6068738e407fed99e1ce390199b66780000007fec000
  | 3, 6 => 0x1cff900000000073f0007fedfff1ce3901ffb7ff87000007fedffc1c000000007ff003fe007fedffb00fc001ffb7fec03f0007fedfe3
  | 3, 7 => 0x1cff901ffb667873fe407fec0001cff901fe07ffc73fe40666dffe1cff9000007ff073fe407f81fe31cff901f9b7e7c73fe40666d99e
  | 3, 8 => 0xe003e000007f83800f9c7871e1be003e000000003800f9c7871e1be0000700007fe073ffe07ffffff1cff901ffb7ffc73fe407fedfe3
  | 3, 9 => 0xfc001fe07f8f800f9c7ff1e1be003e01fe00003800f9c7871e1be003e00000000000001c7ff0000e0fc071fe07fef800f9c7871ffb
  | 3, 10 => 0xe003e71e1c786ff0001c0001ffce0ffe71ffc7fef83ff807f81fe3e0ffe71e1c786f83ff800000000e003e71ffc7fec03f01c7ff1fe3
  | 3, 11 => 0x1c0007e0006670700000000199c00ffffe000000c00001f800000000000000000003f3ffdc7ffdfffe003e71fff786ff00f9c7871fff
  | 3, 12 => 0xff000000006673fc00007ffe003ff00000000000380001f8001ff81c0007e0007ff07000000001ffc000007e0007f8380001f8001e18
  | 3, 13 => 0xff0007e0007ff3fc001f8001fe0ff0007e0007863fc001f800199cff0007e0000003fc00000001ffcff000000007f83fc001c0001e18
  | 3, 14 => 0xe31c6fe6649987fff07f878fffc1ffc1fe1e38793fc0fff807fffcff006fe004fff3ffffff8001fffff0007fffffffffc001f8001fff
  | 3, 15 => 0xff0007f99b7ff3fc001f8001ffc1ce397f99b6678738e40666d99e000007f99b0003ff801fe601ffeff0387f8187ffbfc71bf9993ffd
  | 4, 0 => 0xe003e00000000000001ff870000ff0007fe007ffffc001f8001ffcffe397f99b7ffbff8e5f8001ffcffe390199b667bff8e400000000
  | 4, 1 => 0xff03e71e1c786ffc0f800000000ff0007fe1c7ff3fc001f8001ffce003e7fe1c7fef800f9ff871e1be003e7e0000003800f9c7871e1b
  | 4, 2 => 0xfc07e000000003f0007f81fe3e00007ffe0786c00001fff80000ffe3f7ff9f7fff800f9ffe7de1bff03e7fe1c7ffffc0f9f8001ffc
  | 4, 3 => 0xffff97fffb7ffffff01fff81ffffffc07e0007ff3fff0007f81fe3fffc0000000003fc001fff81ffcff0007e0007ff003f01fff81fe3
  | 4, 4 => 0x7f800000000071e1c0000000000666c00000000000007ffc0000000000000ffffe7fffc7fff800f9ffff1e1b
  | 4, 5 => 0x7fffffffc00001ffffe003000007ffff800000001fff80000000007fe1c000000001fe66c000000007e00000000000007fec000
  | 4, 6 => 0x1ffc1fffff87907ff07ffffe0001ffc18e1e387907ff0600000000ff03ffffff8073fc0fff807e01c00ffffffff800c03ffe07ffe003
  | 4, 7 => 0x1ce3900000000070001fffff99c1c00000000667003801fffff982000387ffffe06b8c71bffffe661e31c6fe66499847ff07ffffffff
  | 4, 8 => 0x387fffff86c00001fffffe03000007ffff800000000000000001ce397ffffe678738e5ffffe0001ce3901ffb6678738e40666d99e
  | 4, 9 => 0xe003e71ffc786f800f807f81e03e003e71f9f786f800f9c7871e1be003e0199b606b800f800000000e00007fffff86f80001fffffe18
  | 4, 10 => 0xe003e7ffffffff800f9fffffe1be003e7fffff863800f9fffffe03e003e7ffffe06b800f9ffffe000e003e7fe1c786f800f9f8001e18
  | 4, 11 => 0xfc001ffb7f8c03f0007f81fe300fc000000000000001ffffffe0000007ffff80000000000001fe000000000000003f38fdffffff9f
  | 4, 12 => 0x1cff97fffffffc73fe407fedfff1cff90199b667873fe4000000001c0007fffffff07000000001ffc00fc07ffffff8c03f01ffffe000
  | 4, 13 => 0xff0007fffffff3fc001ffffe000ff0007e0007ff3fc00000000000e0ffe7ffffffef83ff800000000e003e7ffffffef800f800000000
  | 4, 14 => 0xfffff81fff800fffffe00001ffffffff800000003fff01fffffffffffc0000000003fc0f9ffffffffff03e000000003ff8e5fffffffe
  | 4, 15 => 0xfffff8199b0003ffffe0000199cfffff800000003ffffe06601982fffff81818606bffffff9992661fffff8e1e38793ffffff807e01c
  | 5, 0 => 0xfffff800007f83ffffe00000000ffffff1f9f7e7ffffffc7871e1bffffff1e1c0003fffffc0001e18fffff81e00780fffffe0666d99e
  | 5, 1 => 0xffffffe0007ff3ffffff8000000ffffff1ffc7fefffffe07fedffffffff800007ff3ffffe00000000fffff81fe07f8fffffe07f80000
  | 5, 2 => 0xfffffffffffff3fffffffffffe3fffffffffff86fffffffffff99effffffffff8003ffffffff81ffffffffffe1c7fffffffffe66dffe
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x24aa02a8000000c2820a0800000128892230000009088022000000060a10290000004802400c000000000000000000000000000
  | 0, 1 => 0x9480000000500900404802401c2401000000004000928000000030024a00000000c00000daaa4aac0000036aa92ab000000daaa4aac
  | 0, 2 => 0x2c618128896678b186000001112410c224220198504308000004410948036aa92fb025200182841e4094800000005002520000000140
  | 0, 3 => 0x6d6da00000554db5240daaa5ffc6d49000000554125b2892a81fe3496ca00000550d90968c2821e1b6425a00000504d9096800001413
  | 0, 4 => 0x9d81801428500024060050a00000025800168001b5b68daaa5fff6d6da36aa97ffdb5b68000015536d6da00000554db5b6800001553
  | 0, 5 => 0x92581556800002dac0554800300b4a01540000d909f8050514130026e01414000c028a404448002001468044480040051a01112001
  | 0, 6 => 0x6dfff81556d54db76d60555b55000b6fb7fffaabc02dbedfffeaaf00b6f81556800c02dbe0555a00300b6f81556800c02dbe0555a003
  | 0, 7 => 0x8b484c80048502980532001201082004ec22488820801320012000820004800000004a4062850e0041b4818a0038510480062800e004
  | 0, 8 => 0x3c6391201b4478d00c44a26c89c340311201b0070d00404802401c82b6fc9556800e0851b2111200182025c801680030c31b20012441
  | 0, 9 => 0xb6035c80168042480976807e00cb60345a01d0072d80416802401ca427e5141c006f909f94007141ba40345001c0060d28e44c46c01e
  | 0, 10 => 0xdb6efda01fd53ed80d7faafeabcb6035ecab6aac2d80d76807e01cb6035da01f8072d80d76807e01cb6035da01f8072d80d76807e01c
  | 0, 11 => 0x3180ac26089800c602383860e4031808c06081800c60220102040b6b7fdb55f807edad696d52401fb6935da15f8073fdbff6807f55f
  | 0, 12 => 0x19d81061e3079027600107801e03cc311219b0670630040860c18483184cc06481800c71a31192061039818c16281802d60230182160
  | 0, 13 => 0x1bd818e1e387906f6063078a1e01bd818a1c387106f6062050a1401bd818e1e387904a4063878e0a41bd800e1e107906d200382841e4
  | 0, 14 => 0x1bd81bebebafb06f606e2d2ab481bd81ae3e38f906f606787ae1ec1bd818e1e387906f6063878e1e41bd818e1e387906f6063878e1e4
  | 0, 15 => 0x9bd85ce1e787906ffbe3d7de1e71b6ee0f4b5079c6f71e3979e1e51bda58e1f78791fff6e3878f5f776b5b8e1e3d2dd6f70e3878e5e5
  | 1, 0 => 0xc30c66c62419870c201b0880660497ca246605d8d0470891980661e425e60604584f0011981810601bfdb5de1ff87f2b76d1507f01f8
  | 1, 1 => 0xc31c6ec66499870c71bb1992661c31c6c844491070c613b1992660c31c6ec66499870851bb199262182104ec66488830c709b1980661
  | 1, 2 => 0xc33ceec664998f0c71bfbbb6eedc31c6daccdb3370c71bb9b966e5c31c6fe66d99b70c71bb1992661c31c6ec66499870c71bb1992661
  | 1, 3 => 0x751f33667b19f70efbfb5dda663c3aa96d332198b0e71fb1d9a661c31e7ec6769987bdf7bb1993773ae71cec664cccb2d71bb1992761
  | 1, 4 => 0x24238118186068908e0040410120002011818202090040420218180020801800600b6f71fb9f9e7e5d8c47627871e17dc7dff99fe67d
  | 1, 5 => 0x8e080110044080200006600880084000088066009cee2761e387a342391381b6078909f84707181b6427a11818706c908e04e26589e
  | 1, 6 => 0x3c410128896670f10404a22599c3c410000004440d00404a22589c10000128892230b38e04666199a8ae0cc9984e6082382006601982
  | 1, 7 => 0x3c430138996670d08e04e26589e3c618138896678f155a4b33799d3cc111298b6670f10c44a26d99c3c618128896678f10404a22599c
  | 1, 8 => 0x108211399b223042084044480003ce38139996678f38604e62599e3ce18139896678f30404e62599c3c638138996678f18e04e26599e
  | 1, 9 => 0x3cc311399b6670f38e44e66d99e18e291399b6638d28e44e66d89e34a391399b6278d20c44e66d89c518e31399b3334d20c44e66c89c
  | 1, 10 => 0x3ce391191a6468f38e494cc93323ce391311b4478f38e4044491123ce391399b6678f38e44e66d99e3cc311399b6670f30c44e66d99c
  | 1, 11 => 0x3ce391399b6678f38e44e66d99e3ce391399b6678f38e44e66d99e3ce391399b6678f38e44e66d99e3ce391399b6678f38e406649992
  | 1, 12 => 0x3deb91399b6778f39ec4e66d99f3ce3937bbb6ef8f38e4deeedbbe3ce391399b6678f38e44e66d99e3ce391399b6678f38e44e66d99e
  | 1, 13 => 0x3cf3d93ddfe678d2dfe4f77f89f3cf7b13ddb667cf39fc4f67d99f3cf39939dbe678f38f64e67f99e7defb1399b777df7bec4e66dddf
  | 1, 14 => 0x3ffb99f9fbe7f8ffee66e76f9de1bda19f9fba7b0f7ee45e7ed9febee3ddb99fe67ada0d76e67e89c3cf7f93ddfe67cf3dfe4f77f99f
  | 1, 15 => 0x6425a31e08786d90040c2821e185224babe03f81d9096887801e134024a21e00780d00928050014030000021e0028010000082801e00
  | 2, 0 => 0xe401070a08786390041000014108000070a082821909e8dfae5ebf6427a31e18786d909e887841e136427a11c18706d909e805041413
  | 2, 1 => 0xe427a71e18786f90969c7821e1be425a71e08786f9096987801e13e425a41400504f908e1c6861e1ae4911f0b4af86390969c2821e1b
  | 2, 2 => 0xe427e71e1c786f900d1c7871e18e427e71e1c786f009b9c7871e0ba423c71e1c686a25291c7870b488002471e1c28220009105050000
  | 2, 3 => 0xe427e51c1c706f909f907051c13e427e61614584f909f91d2d54b7e427e5141c506f909f905051413e427e41414504f909f905051413
  | 2, 4 => 0xe427e71e1c786f909f9c7871e1be427e71e1c786f909f987851e13e427e61e14784f909f987851e13e427e51c1c706f909f947071c1b
  | 2, 5 => 0xe427e71e1c786f909f9c7871e1be427e71e1c786f909f9c7871e1be427e71e1c786f909f9c7871e1be427e71e1c786f909f9c7871e1b
  | 2, 6 => 0xe427e77ebd7aff909f9dfaf5ebfe427e75ebc7aef909f9cfa75e9fe427e75e3c78ef909f9cf875e1fe427e71e1c786f909f9c7871e1b
  | 2, 7 => 0xf627ffbe1ff87fd89ffef87fe1fe627ef9e1cf86f92dffc7d7be1be4b7ff1f5ef86f909ffc787be1bed6fe71e1c7d6f909f9dfaf5ebf
  | 2, 8 => 0x7c65a33e897e7df38e4cee6df9e7c41032a897e712392887e01f83e73fefde7cf9ef98dfbf79f3e3be72fe7de3c79ef0cf3bb7993e63
  | 2, 9 => 0xfc41072a897e73b39f9c7e71f9be4a7e71f9c7a6fb19f9c7a71f9b7ce7b33f9b7e7df39ec4f66dd9f74a7b33f9b7a7cf38e4cfe6db9e
  | 2, 10 => 0xf4a7f53d9f727fd29fd05459413bce3d73f9f6e7af38f54f67d99e9082573f9f2a33f19f9cfa75f9ff427e73e9d7a7ff38e5cee6df9e
  | 2, 11 => 0x494800000055000000092a80aa0fce7f73f9f7e7ff39fdc7c79f1bfce7f53d9f767ff39fd05459513f4a7f73f9f7a7fd29fdc7c79e1b
  | 2, 12 => 0x90001540000127b2897e81fe3496ca25ea07f8d25b2897a81fe349e8825ba07f892529692adbfe0496ca24aa07f8d2520092a81fe0
  | 2, 13 => 0x49fca13549553d27f280550154349fca25fe07f8d2760097f81fe040b4a25fe07a8c23c2097f81ba22491025fe02ac00240097f80aa0
  | 2, 14 => 0x49fca25fe07f8d27f2897f81fe349fca25fe07f8d27f2897f81fe349fca25fe07f8d27f2887d01f4349fca01dc0770d27f2895d81763
  | 2, 15 => 0x49fca37fe97fbd27f28dffa5fef49fca25fe07f8d27f2897f81fe349fca25fe07f8d27f2897f81fe349fca25fe07f8d27f2897f81fe3
  | 3, 0 => 0x5bfcbaffe3ff9d6ff2e3d78f5e71bd81affe3af916f606baf8ffe449fefa5ff6ff8d27fbe97fdbfe349fcba5fe2ff8db7f6897f81ff3
  | 3, 1 => 0x6dfda35fe87fef2ffbfb7fdbfe3cbfceedfe4ff8f2ff3bb5d93763c39c6edfe4bb872ff29b7f81fe3cb5c6ecee4ff872d201b2a81fe0
  | 3, 2 => 0x7d49036aa97ff1f52404a225ddc7d490000005541f5240daaa5ffc3c41036aa96ef040000daaa4aac6dffa35ff87fed27fa8d7fe1feb
  | 3, 3 => 0x7d6fa37eb97ffdd09e8dfae5ebf7deb937bbb7ff9f7ae44e66ddde3ce3937bbb6ef9f5240daaa5ffc7d49036aa97ff1f5240daaa5ffc
  | 3, 4 => 0x7dffa37ff97ffdf7f68dffa5fff7dfda13dc9777df7f68dffa5fff59fca37fe97fbdd2d68dffa5ebf3cd1037fe96ef1f7becdfeedfff
  | 3, 5 => 0x59feb25ff27f8df3decdffedfbf74b7b37ffb7afdd2decdffedebf74b7b13ddb727cf3ce4dffedbbe3cf3913ddb667842484dffecaac
  | 3, 6 => 0x7dffb01552554df7fecdffedfff7dfb937ffb7ff9f76c4dffedffc7ddb137ffb7ff1f7fecdffedfff7dffb37ffb7ffd67facdffedfef
  | 3, 7 => 0x7dffb37ffb7ffdf7fecdffedfff7dffb37ffb7ffdf7fecdffedfff7dffb37ffb7ffdf7fec97fc9ff37dffb33fdb7f7df7fec4f76dddf
  | 3, 8 => 0xed6fe65eb47fcfb5bf9c7871f5bed6fe41414554f909f9d7af1ebbed49074aa87fe1f7ffedfffffff7dffb37ffb7ffdf7fecdffedfff
  | 3, 9 => 0xc9fee65ff47f8f92df9d7ff1ebbe4b7e65ff47acf92df9c7d71e1be4b7e41554504e02491d7ff0aa8edfda75fe87fefb5bf9d7af1ffb
  | 3, 10 => 0xf427e77ebd7afff5241daaa5ffcedffe75ffc7fefb7ff997fd1ff3edffe71f5c7d6fb7ff905551553edffe75ffc7fef27fb9d7ff1feb
  | 3, 11 => 0xbe4107eaa96ef2f90416a22599c9224a7eaa92abe48001faaa4aac92000480000003f7ffddfffdffff4b7f77fff7afff5bf9dfaf5fff
  | 3, 12 => 0xff4905a8897773fd24120001550ff490480005543fd241faaa5ffcff4907eaa97ff3fd241faaa5ffcdb4807eaa97fb3d8041faaa5ebc
  | 3, 13 => 0xff4907eaa97ff3fd241faaa5ffcff4907eaa97ff3fd241faaa5ffcff4907eaa97ff3fd241faaa5ffcff4906caa07fc3fd241e2821f58
  | 3, 14 => 0xd31c6feeedbbb7ff647fafafffc9bd81febebafb3fd2d7faaffffcff494feaadfff3fdb69faaa5fffff4907eaa97ff3fd241faaa5ffc
  | 3, 15 => 0xffcb17fbbb7ff3ff2c5feeedffcbee397fbbb6efafb8e56e66d99e928217fbbb2ab3ffa61feea5ffeff6b87fab97ffbfd75bfbbb7ffd
  | 4, 0 => 0xf627e49414504e48091ffaf4aacff6da7fea97ffffdb69ffaa5fffffeb97fbbb7ffbffae5feeedffeffeb95b99b777bffae524449552
  | 4, 1 => 0xff6fe79e1c7d6ffdbf925051553ff4b47febd7ff3fd2d1ffaf5ffcff6fe7febd7fffd89f9ffaf5ebff627e7febd7affd89f9e7871e1b
  | 4, 2 => 0xdbfca7ffe97fbf6ff29b7f81fe3f6b5a7ffe97afe4a401fffa4aacffeff7ffbf7fffda9fdffefdebfff6fe7febd7ffffdbf9ffaf5fff
  | 4, 3 => 0xffffb7fffb7ffffff69fffa5ffffffda7ffe97ffffff69b7f81ff3fffda49540554fff641fffa5ffcffd907ffe97ff36ff29fffa5fef
  | 4, 4 => 0x92925fffffaab24a497b7fdaaa092925f9f5ea8224a4976f77e88c92925c955680024a4972555a000ffffe7fffd7fffdadf9ffff5ebf
  | 4, 5 => 0x92925fffffaab24a497ffffeaac92925fffffaab24a497ffffeaac92925fffffaab24a497ffffeaac92925fffffaab24a497ffffeaac
  | 4, 6 => 0x9bda5fffffafb26f697ffffebec9bda5cf5f787926f6972555a140b6935fffffaaf2da4d76d57e01c92b6ffffffaabe4adbf2555a003
  | 4, 7 => 0xbef3dc9556c44afb4d7fffffbbcbed35dbddfe6726bcb7fffffbaeb6b3dfffffeafb4e79fffffeeedd39e7ed77699866f697ffffebec
  | 4, 8 => 0xf6b7fffffffaff4adbffffffeafd2b6fffffffabf4adbf2555b403bef3dfffffeefafbcf7fffffbbebef3dfffffeefafbcf76f77f99e
  | 4, 9 => 0xf6b7ffdffefaefdadffb7fdbeb3f6b7ffbfdffa7fdadffe7d7be1bf6b7fdbddff27fdadff2555b413f6b7fffffffaffda4d7fffffebc
  | 4, 10 => 0xf6b7fffffffaffdadfffffffebff6b7fffffffaffdadfffffffebff6b7fffffffaffdadfffffffebff6b7fffffffaffdadfffffffebf
  | 4, 11 => 0xdbfeffffffffbf6ffbfb7fdbfe3dbfefc9556d50f6f697ffffffecdbda5fffffffb36f697b7fdbfe0dbda5c9556d503fbdffffffffbf
  | 4, 12 => 0xffffffffffffffffffffffffffffffffdbddff77ffffff2555b553ffdb5ffffffff3ff6d7fffffffcdbfeffffffffbf6ffbfffffffef
  | 4, 13 => 0xffdb5ffffffff3ff6d7fffffffcffdb5ffffffff3ff6d72555b550fffffffffffffffffff2555b553fffffffffffffffffff2555b553
  | 4, 14 => 0xfffffc9556d54ffffff2555b553fffffc9556d54fffffffffffffffffffc9556d54fffffffffffffffffffc9556d54fffef7fffffffe
  | 4, 15 => 0xfffffdbddff77ffffff6f77fddffffffdbddff77ffffff2775bdd3fffffd9d5ef56ffffffb5ddb773fffffcf5f7d7dffffff6d57f55f
  | 5, 0 => 0xfffffedff6ffcffffffb7fdbff3ffffffbfdfff7ffffffe7d7bf5bffffff9f5efd6ffffffe7d7bf5bfffffe9f56fd4ffffff6f77fddf
  | 5, 1 => 0xfffffffffffffffffffffffffffffffffdffeffeffffffffffffffffffffffffffffffffffffffffffffffedff6ffcffffffb7fdbff3
  | 5, 2 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 664 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_648 : ∀ i, 648 ≤ i → i < 664 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 16 648 = true)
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
private theorem wjoin_624_664 : ∀ i, 624 ≤ i → i < 664 → wireDOK i = true := range_split wcheck_624 wcheck_648
private theorem wjoin_0_96 : ∀ i, 0 ≤ i → i < 96 → wireDOK i = true := range_split wjoin_0_48 wjoin_48_96
private theorem wjoin_96_192 : ∀ i, 96 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_96_144 wjoin_144_192
private theorem wjoin_192_288 : ∀ i, 192 ≤ i → i < 288 → wireDOK i = true := range_split wjoin_192_240 wjoin_240_288
private theorem wjoin_288_384 : ∀ i, 288 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_288_336 wjoin_336_384
private theorem wjoin_384_480 : ∀ i, 384 ≤ i → i < 480 → wireDOK i = true := range_split wjoin_384_432 wjoin_432_480
private theorem wjoin_480_576 : ∀ i, 480 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_480_528 wjoin_528_576
private theorem wjoin_576_664 : ∀ i, 576 ≤ i → i < 664 → wireDOK i = true := range_split wjoin_576_624 wjoin_624_664
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_576 : ∀ i, 384 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_576
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_384_664 : ∀ i, 384 ≤ i → i < 664 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_664
private theorem wjoin_0_664 : ∀ i, 0 ≤ i → i < 664 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_664
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 664 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_664 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 664 then wireAt i else 0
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
private theorem z3_c0 : span (Z 3) 3 0 = true := by decide +kernel
private theorem z3_b0 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok z3_c0
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := z3_b0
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
private theorem z5_c7 : span (Z 5) 32 224 = true := by decide +kernel
private theorem z5_b7 : ∀ i, 224 ≤ i → i < 256 → Z 5 i = true := span_ok z5_c7
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c8 : span (Z 5) 7 256 = true := by decide +kernel
private theorem z5_b8 : ∀ i, 256 ≤ i → i < 263 → Z 5 i = true := span_ok z5_c8
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 5 i = true := range_split z5_b4 z5_b5
private theorem z5_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 5 i = true := range_split z5_b6 z5_b7
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 5 i = true := range_split z5_m0_2 z5_m0_3
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5_m3_0 : ∀ i, 0 ≤ i → i < 263 → Z 5 i = true := range_split z5_m2_0 z5_b8
private theorem z5 : ∀ i, 0 ≤ i → i < 263 → Z 5 i = true := z5_m3_0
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
private theorem z6_c47 : span (Z 6) 23 1504 = true := by decide +kernel
private theorem z6_b47 : ∀ i, 1504 ≤ i → i < 1527 → Z 6 i = true := span_ok z6_c47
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
private theorem z6_m0_23 : ∀ i, 1472 ≤ i → i < 1527 → Z 6 i = true := range_split z6_b46 z6_b47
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
private theorem z6_m1_11 : ∀ i, 1408 ≤ i → i < 1527 → Z 6 i = true := range_split z6_m0_22 z6_m0_23
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 6 i = true := range_split z6_m1_8 z6_m1_9
private theorem z6_m2_5 : ∀ i, 1280 ≤ i → i < 1527 → Z 6 i = true := range_split z6_m1_10 z6_m1_11
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m3_2 : ∀ i, 1024 ≤ i → i < 1527 → Z 6 i = true := range_split z6_m2_4 z6_m2_5
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 1527 → Z 6 i = true := range_split z6_m4_0 z6_m3_2
private theorem z6 : ∀ i, 0 ≤ i → i < 1527 → Z 6 i = true := z6_m5_0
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
private theorem z7_c30 : span (Z 7) 8 960 = true := by decide +kernel
private theorem z7_b30 : ∀ i, 960 ≤ i → i < 968 → Z 7 i = true := span_ok z7_c30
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
private theorem z7_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 7 i = true := range_split z7_m0_0 z7_m0_1
private theorem z7_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 7 i = true := range_split z7_m0_2 z7_m0_3
private theorem z7_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 7 i = true := range_split z7_m0_4 z7_m0_5
private theorem z7_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 7 i = true := range_split z7_m0_6 z7_m0_7
private theorem z7_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 7 i = true := range_split z7_m0_8 z7_m0_9
private theorem z7_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 7 i = true := range_split z7_m0_10 z7_m0_11
private theorem z7_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 7 i = true := range_split z7_m0_12 z7_m0_13
private theorem z7_m1_7 : ∀ i, 896 ≤ i → i < 968 → Z 7 i = true := range_split z7_m0_14 z7_b30
private theorem z7_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 7 i = true := range_split z7_m1_0 z7_m1_1
private theorem z7_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 7 i = true := range_split z7_m1_2 z7_m1_3
private theorem z7_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 7 i = true := range_split z7_m1_4 z7_m1_5
private theorem z7_m2_3 : ∀ i, 768 ≤ i → i < 968 → Z 7 i = true := range_split z7_m1_6 z7_m1_7
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 968 → Z 7 i = true := range_split z7_m2_2 z7_m2_3
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 968 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7 : ∀ i, 0 ≤ i → i < 968 → Z 7 i = true := z7_m4_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446736106444554240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446736106444554240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446736106444554240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [4, 12]⟩, ⟨.or, [5, 13]⟩, ⟨.and, [10, 11]⟩, ⟨.and, [6, 14]⟩, ⟨.or, [15, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920913000481731081679696560128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![6, 0, 1, 2, 3, 4, 5]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340282366920913000481731081679696560128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920913000481731081679696560128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920913000481731081679696560128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_110022__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340282366920913000481731081679696560128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (40 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y false) ≠ renamed (Fin.snoc y' false) :=
    ⟨fun i => (25 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_110022__k11.GateElim.gate_elim 6 renamed false u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y false)) = (fun x : Fin 6 → Bool => (18446736106444554240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z false) = (fun x : Fin 6 → Bool => (18446736106444554240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_110022__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_110022__k11

theorem PEqualNP.Outside.V_meta_110022__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920913000481731081679696560128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920913000481731081679696560128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_110022__k11.Seven.upper, PEqualNP.Outside.V_meta_110022__k11.Seven.lower⟩
