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

namespace PEqualNP.Outside.V_meta_110982__k11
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
def goal_63 : Nat := 0xffffffa0eca0c000ffffffa0eca0c000ffffffa0eca0c000ffffffa0eca0c000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(5, 21), (5, 37), (6, 14), (7, 15), (7, 23), (7, 39), (8, 40), (9, 41), (10, 14), (10, 26), (10, 42), (11, 15), (11, 27), (11, 43), (12, 14), (12, 44), (13, 15), (13, 29), (13, 45), (16, 48), (17, 21), (17, 49), (18, 26), (18, 50), (19, 23), (19, 27), (19, 51), (20, 21), (20, 52), (22, 23), (22, 30), (22, 54), (24, 26), (24, 56), (25, 27), (25, 29), (25, 57), (28, 29), (28, 30), (28, 60), (32, 40), (32, 48), (33, 37), (33, 41), (33, 49), (34, 42), (34, 50), (35, 39), (35, 43), (35, 51), (36, 37), (36, 44), (36, 52), (38, 39), (38, 46), (38, 54)]
def r1sG : List Nat := [5, 5, 6, 7, 7, 7, 8, 9, 10, 10, 10, 11, 11, 11, 12, 12, 13, 13, 13, 16, 17, 17, 18, 18, 19, 19, 19, 20, 20, 22, 22, 22, 24, 24, 25, 25, 25, 28, 28, 28, 32, 32, 33, 33, 33, 34, 34, 35, 35, 35, 36, 36, 36, 38, 38, 38]
def r2sG : List Nat := [21, 37, 14, 15, 23, 39, 40, 41, 14, 26, 42, 15, 27, 43, 14, 44, 15, 29, 45, 48, 21, 49, 26, 50, 23, 27, 51, 21, 52, 23, 30, 54, 26, 56, 27, 29, 57, 29, 30, 60, 40, 48, 37, 41, 49, 42, 50, 39, 43, 51, 37, 44, 52, 39, 46, 54]
def mpG : Nat := 0xffffffffffffff
def pool6G : List Nat := [41837747580965, 12245272244264, 12150883293710, 12215106473498, 20920971955733, 30937020248104, 41876118313520, 12189707019534, 20938604032026, 38603386590512, 41811979015461, 41945289076750, 12215308129550, 14375896229141, 27651117819176, 38530523860520, 41901920430128, 7847092424229, 14375442714133, 27569984907304, 12245070581262, 14444395833381, 41876151670064, 30949904813608, 24219959046165, 38577615279408, 38590468332080]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 4
  | 4 => 31
  | 5 => 255
  | 6 => 1256
  | 7 => 882
  | 8 => 46
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xcb587506b051f74fa58577c21637e401
  | 4, 0 => 0xf70b1182e6ceeff6e4fc0d98e2a065b0dda0b6c2dc0493cbd5416e5fba1a43b0b7e788efa7478ac6a66b686b9f6b5d129065311e8b86fc0583de1df17c0af70565f215285e26894859912ac958f66d714f9966a64570bb2b448b299338579f9d35b8fc2c331121d9236d09da21e263dd0e9f7b09085cb346048ee66d
  | 5, 0 => 0x454ea1a4453a946d44ba8aad4410385641b1c7ce3e400e993dfb49323d88291b3c1171bd3b8c51793a38b8403a3293143787aafd36924133366a1c463452e7af331121d932330bef3214d60c303859d02f9ee17c2f8b30bc2ef8ad942edca34e2e8b560029ba79b027d740212685a5dd253cd2b4210111c11fcacef91f44884e1f139f521df7c2741c06a2b71b132f6e19e1d7791876fef217b1f43c17a4c53715fe85ea1524dea013fb1bf912dc4c0c12a24ab6126d49a11162fb96113f079b0e3702290c935a4f0c3e7b6f0beb89510b77f17b0b5492b10a27384007f75503062a347b0550fc1b0524cb0403821f0d030086590230918b0208b0e301bcf9b5
  | 5, 1 => 0x7d9dd11a7b9763e77702746076aeb53b7659f05b7602ed36757ba69d744ccf0374401c7672d5e8d271a0a765710ad2db70fd6eb36fd86a166e62f5496dd43b2c6d3b5a106d02aa2d6bcc0ffd6bbcce896ad80d29697d833e67cfdeff67cf357f66f416026642ea9363ca8f03636f41b362531cc861bca99c613bd21e603d4ddc5fd9e9c25e56b7345ce68f965c37d7445b1e9d745992d94657bccbeb56b0f382557735a4547529e653d05420531c58a35251726151dfbb15519f39d9515079bc507a65604fb3ee284f29cdb14deb42774b5936a54b5835314b46f0b24a4dc81a49b6bde248ea7d82481b0d594817395d47b47c6147424a364667a8a0457fb490
  | 5, 2 => 0xc35f9fc0c344a643c3158424c2c016d4c223296cc1c6d95ec1558b91c10b43a0c06cc5e6bf594815be72e73fbd3fa096bbd0d5e4bbb8f634ba3e5ee1b8bf426bb7cee329b4779b73b38a070ab317bac3b316f51bb0b68054b0574962af940d7eaf500badad85015dac986677ab732be0aa0c5834a994602da905a175a84ab352a570d010a56357a7a525d7c0a4cd46c4a2f39c25a18e6d7ea0b75bc9a0a58d46a0180aec9f147fdc9e1a87e49a540404989037b09512a78b94b76f2493f2cec1934fa8ae90fcbc9090dc6fec8fdce3c68f014fdb8ea606398ddc66898b90f41c892b4e26887e94e4861cf861858266dc821eac4c821d2be87f505bb07da833f1
  | 5, 3 => 0xfffee174ffb5c823fcbe428afc26614ffc1cd642fb40cfb7fb001853faecf675f8762bb5f7481575f6527430f63fdf6bf5387999f535545bf3e2b482f3b43023f2f2f485f2f2dc26f1d1df1ff1490b94efd930ebeec151fded30c724e9c4af33e8f6182ce8bb8c7ce89b1f80e727e803e7206019e6d5b200e524bc9ae4fc0d98e4684210e1528627dfd107bbdfcceb10df8d77d8df00ffd5d90aa8fed7cca4e2d769ce4bd5a43f95d4c0c6c7d4beadfdd2fa2742d2c99cdcd13b98d1d116d805d0c99907cf28f4a4ced52b15cd9fa596ccab01b9cc5538e0cbf7d74ccbbd4832cad7b69ac96bf8d5c81cf651c73764b9c50eb80fc4716c62c45106bc
  | 6, 0 => 0xdd920b80dd155840dc9ed240d8980780d4d0ee80d17f10f0cee109c0ce0e7820cb26ec30c8aade10c4cfba40bed97cd0bb6299e0b9a8fd50b0f92d60aaa7d3a09e33d1b09d6c381096516c4094735c2093cf1d708d353560890e91d088fc13e0871fc6c084de90c084b23b00846951a0813f2c107e8fdfb07cec3ba06fc084b06b19df906aa83e806a9bf1d06a973f706a0f18c05f8968a053de0eb050bcd9904d144fe04bb5339041ed5b40411e61803e762c7033acba0032c26c102620266025e508401d1a7a201cfc9850170127f015e878b015e2b91013e574500f5e29e00efaf2800d6807800d2cec20083fc0b0081e9510076a12300151d2800094a57
  | 6, 1 => 0x195fc4ba195d11de195ba19d1939724f18fe4e7e18f7901a18ed339c18b2194e18a57000184b8856181643e717b577ad17b1f43c17a4fc3a178d603e1768039c1766b2a616f2b71316c82cb9168272041627d0d115ce9c8115c7d8c515a0f56f1501900414fbe9f214b67c2e1450c3d0144353ac141e39451388ab8e1310ed281300680312f56ad91257206612529928123c6ee011e323be117c6c9f11647fb01120eaba10db8f9d10ce1ec310b0d6d4108d6dfb107ccc2b1065cf83105afeac10583fa810306e620f83e01a0f7983f50f6b3a320f3e842d0f1d4f220f1a6ba10eea920e0e696beb0e62efad0e5f270a0e3db8130e38b01a0de3c6b80ddef9b4
  | 6, 2 => 0x265f084e265693b4264d853d264576d0262c23dc25ef2e3425d1defa25cb7c4425939c47252447f2250324b124d092db24a9bfc1242401bd23df3e7a23c3623923993bc923844d1823832d18234d3af12332c8b52304843e22fc112422ed074d22e375f822e1492d22cbf1f5227d76022253b8b02251ff682225c94e220256a921c625b8218f8b69215bed4a211d7cd921128b9c20f75b5a209e212c2079e93120232cb22012dee12001fb171ffca32d1f5043851f1208151ef4fbe41eac8e6b1e19c6431df8574c1d9b67cf1d9998ed1d93bedd1d7e276b1d6937b61d65378b1d5b138f1c8993731bb6cc0f1aea0eee19f0ceac19e1d77919c2bfe619801457
  | 6, 3 => 0x340ea7af3399ddb333905d713335b1f23334e2be333277b333292e07331d4d4f32e856273255c253323a3099321213ce31fe1c78315a4b0830d9089d30cbe07c309c702a3058c065304b8f562fe4bf692f7dafa62f7745ae2f5ab2ba2e6976b92e672da42e61a2d32e5ce8c32df3d72a2df173052d7c113b2d40990a2d15b2c82cf8702f2cab5dc82c7466fb2c6fcbe02c65aed72bdc6d1a2ba593ef2b8f08662b2d316e2ae09e972abb28ac2a5da1ce29e98c4a29a8e2e929765569293ab3902916dcf228be973528b8edb728b099422884bef928752437285ba7252822d4a227b4092e2747ff772747c8d426c3059626b7adad26b68635269a6d5e2686b2d4
  | 6, 4 => 0x3ef819793ea7992d3e3495853e2197f13e1787fc3dcee1bd3d796d1d3d75b7c83d268b813d0964093ca8d1573c9b23ae3c998df33c631bf23c174c333c03a8f23b5429933b1828e53ae911df3ae7d0a73ae393553aa20b103a8941343a7849183a3fdc9e39d94ba639d715a53963822238fd527838f9ae0b38d17c2b38c5fb863882791f385fc285381b167138167ae637f30883378b21f737866f113738c8fc372947ae370d76eb36c989cd36a75b3736a04e4a36810ca436688bfc363250b43629ec0a35e5d4e335bd609135a90238359e051435676a72356243c9355c5a49353ea5f834ff4d9c34d3cd2334cd8b4b34ab7039348f7f2d348b321434477e94
  | 6, 5 => 0x4e9b2bc44e6a39784def34be4dea550b4da210a14da018084d5c601a4d5425494d4ed8184d2cfd6a4cf673834ce105324c6370904c4ec5324c41a5474c0777b84bd1eb6c4b9a13a24b46f0b24aef72714ae52d904a3fb90b49d4a19249adbe0e49363034491b744b490a157348dc2ce348d5c2c74866a60f4768e364474b72004745c13047424a364712f20746eacb6646d93eaa46c276fb46073f5145ecefed455665ca452209ab44a080a443d044444367e3c9434afcaa43054ed942bb22d841f6af7241eccbc241ac7d9641676f024158d7a8411f39114114ea4140ff4cb9407f84da405800653fd57fbe3f8917d63f7dbf8b3f6dc2573f598c363f4d2ac1
  | 6, 6 => 0x5c7be4695c2041e55bf0cc9c5b0b3b045abdb0d15a9fccc95a4a35135a229c95598f40cb593620db592e0344592bda1e5918e547591381dd58efcdf258c3bd3f58b4b28a58980891584542ad581440cf577bc00857701574575a7dd1575614875733760b56af62025694a492562a9d1c562272e5560ed8fa55f3d46d55ebc6ef55b487765539abf8550abdec54facecc54d31b00548d40e6547529e6546fa0ed544c680f5448f6175415a57f541366c4540c696853d9e84552e5fe1d528a4b3b52384ea751d9883e515e6cf95149c4d6511fcf94511376e150aa3b7a509e8566502222805018a23e4fdd36e14fbb12c84fae1cf24f9097724f8ccc7f4ea3ff43
  | 6, 7 => 0x671e27a76710b3c066571e4765e24de765d63a9a65acf12965ab0aa865a6801c6581a161657d22846564cbee654e7b19650e098b64f44b3164e4416864cf164964a4742f649790ec648dba39647b2ffa644cb1436403955063cf922163ce05fd63b5c28c63a95cdc63767e4c6361f6766343286f62eade4c62d7517862c92c5362c73a66627534ba62697a54624a6bf462411760621b66bf61e2753e61aa4e78617bf9d661737be1615ffae8615a6a8f614a5c6f61313ef861040a3a60f263af60dfba3a60bfcbf3607ed804603d4ddc5ff46bb55fd341775fce5da45fb4ab965f3d122e5efa38285ee1a3815df0df425d9d2f0e5d70589f5d6d5b815d06d956
  | 6, 8 => 0x76ed538b76e3448f76aeb53b762b4250761785987601fb9d75f19626759d65f3750ac3d874fb71a5749bc67a7461430f73c1b73e73aa2f2d738a315a737d9e1e733edaf1727e8ec5722597be7206a3bd7202062f71e7556d71930be7715b5fcd70e8ab197094df4c70778bd6704b95256fd9253a6fa29ee66f8047b06ebaee2e6eab5bb86e9c42ba6e67fb316e24da886dc5ca206db80caf6d6ced206d07e3fc6cd739f56c81ad396c73f9c46c6c52136c6352d66c2e63206b9577d26adfeef66a937e0a6a77798b69ee052769cc9b3f69cb7c4969ba27f2695fe4d2692d3cc6692ce4c469014ccf68fc363068d60ea468d38480685a3039680cedd8679aee0e
  | 6, 9 => 0x833ea17783013f3182f9f87c82e5648582d473168284e8cd8266e30f82435bd3822a77ed81f8d22381f7e2f181e036f7818f83b581831c85817c8ffe81759f60814809938115ff0681049d6f81029ce380cad57e808bda1d8071f8738057d6ee802683fb801533007f8f54a47f8ce1837e7cbed17e758d677e685c9b7e41425e7ddbc63f7dc42c327da7be8b7da707077d36d36a7cb86a8e7c948efd7c696c817c6735be7c26f14c7aecbf2a7ae098ff7a9eb5eb7a9a8e2f7a808d847a2ddffc7a205e4e79fd4a7279dcfad579cbbf4879baccb278f892e578ed8fab78eaae9c788e6d4977f8ad5177f07b1177ce951877a01c55779a970a7753e4837730f7cf
  | 6, 10 => 0x8ee7445a8ebfe1518eb0aeb68e8bcbc58e24b6c48e03bf888d7d9de38d5612568d1134728c6cdaab8c59e5b98c22ca0a8c1fe6898bf354c18bcca44d8bb322018b87b5ce8b7454218b1bebc08b0dc3298b0d9f6e8af03ffe8a90f35789f38b8489b7e9ab8950959a88f8e66888a54dd588a00abd8847cad2883bcfd187bb583487b68acd87830f5287613c02875c9fc48759805b87553643874a71048735fe3086f3200386ee53f286dc3e698674c4f7863550b886188c4c861533ad85e9caac85c92b7c85a6dfa2859f545f85972e5d8587a68e855bc94d84f91ec584c50b8584bd147584a4658f8478f1b383fda87983edf39383cd53da83aec6b88398f88d
  | 6, 11 => 0x9a61b0119a6137be9a0a3a4a9970388c996f2f4d9941429c993d5a9198bb67c198af3619988e4ebc9838bfd6982452f797f66f0a97de5bd7979dde0e974441f3969ade58965db8e596327551962ced2c960467d69601fc7395efeff19590d0009569885d9551033e952d84f894f5fefd94e8850394b5ef02949861fc945f04c8945ed843940a0bbf9408ef4b93bf2c8b93b5a377939ead09938e4bc9938889679387f31392e3794a923b4d4391e5172691d02bb991c45f669183b67291760406913376dd90fcbc9090dff35d90958dd79054a36990539ba6901276278fe94c8d8fc15fa18fbfbac18f867e048f58018a8f4ff6308f4780bc8f0d70978ef934e8
  | 6, 12 => 0xa7876473a780d10ba76714d6a76625afa74832bda7402b2ea6f02346a6ba2feda67597d1a6411feca6402e78a6251607a5f068aaa5e78c65a5734163a53c8a08a52d92a2a512dde6a4f8b519a4e338c1a4cd46c4a4cca1a6a44d7a5fa3c03731a35701e3a3563704a30fd076a2845312a264a4c8a2494682a1f9219fa1d60dc3a1a0e4a1a107b81fa0b75bc9a07a0ca7a074ef02a0727b27a067309aa0570c04a05598a79fa9cfbd9f90bdbe9f5d440c9f5933989f0b016f9eceee459e7a808a9e687bc49e01a8469dfb0e8b9ccb56669c64f7779c45082f9c3e1d799c2f7d309bc4a4d89b6f75cd9b1f412b9aefcbe29a9a17399a9475c89a91fdfd9a8472b5
  | 6, 13 => 0xb47eb3d7b46aa33fb4124c57b321bfb6b2f301d6b2e55436b2cad819b2a3dd4cb28dfdd2b27834beb23e9c82b1acf4cfb190acfcb18b9d34b1072594b0b59da7b09f589bb0954e0ab075012cb04949e8b043c4f8b01037e0aff18c23af855c3aaf167653ae898d7eae761a3eadd15b64adb5adc4ada1eb12ad5e3b4dad506e6fad30bc3bacf202e9acc45963ac9ed1a0ac772468ac65d5f9ac37cd3bac0ec2d1ac05f031abffa768abcfc589ab857787ab7f4411ab6263abab32ee62aabbbd70aab0c0dbaa8cefefaa4d5ccaaa35f153a9fe2a3ba9f65c2ca9f38682a9e238aca93f0c6fa8fb1b0aa8bef6f2a8860ce2a870f621a7ff474ca7af5e17a791a954
  | 6, 14 => 0xc2278493c183ea12c13dd85fc1161de2c10baab8c0abdeb9c08bceb7c07bd4b1c0703ce0c0507792c0365962c003e921c0039cb5bfd2d6c8bfd040cabf818b26bf7b9903bf585df2bf2582a5bf176b9dbeb38962bea96116be4c855bbe4b7f02be1a6529bd9f0e1dbd84ffc2bd3fa096bcff705abca2df68bc82cd3abc75785abc526b07bc3b625abb1e73e5bb1d02e4bb06c0c3baee5013baed8d9bbae1668cbab9d668ba7213bfba3f65f1ba07fc03b9cb3344b90136b6b8d98466b8b723fbb7f7922bb7ed4b8fb7e78da5b7d870d8b7b29f24b77da585b74203acb668fd0ab630370ab62a24beb5a724e5b587f407b57af67cb52de09cb4b3b0bbb4909cdf
  | 6, 15 => 0xd123383dd0fec72ed069b8bfd046bf35d03fda5ccff0f89bcf6a6ca5cf6027c4cf3c2a5fce64c7f7ce18f1c9cdfd96b0cd5f3f79cd537ae8cd4d26edccb36bd2cc679555cc5fb16fcc48dce3cb6d6a53cb2ab6e6caf4afa6ca66177eca3df291ca30b0e2ca1aeb06c9e53fd7c9883325c983ad6ec968eb78c8fa9c71c8f46d55c8d6c0e0c861adecc83ab4abc80788dec80121c9c7af3e81c7343decc719b06ec709aed7c6b6768ac6b338f6c60afcf8c606effbc5938cacc5935825c58dec40c5781243c4fc671cc4f8b4ddc4573584c44b3c18c444b9b7c4300942c413ad8fc407c33fc386462ec344a643c2f26ad5c2c5fd69c292ca6ac26fd132c2669059
  | 6, 16 => 0xdd2e1100dcfa0dd1dcf881addcd8bc5fdca9a128dc8c2deedbeb0fa8dbe85d2edb9a336ddb8c67d2db15c103dae18d5dda80909dda5e0d86da499a3bd99fdf10d99b76ead8fdbd27d8f6c28dd8af0c8ed88e60f8d884918bd833f3e3d801cf71d7f553e4d7ecf578d7a547b1d775e161d775d268d75a51cbd6f41cafd6e9ac51d6e942bbd694bbb3d643a811d6028c9dd5c70b38d5becfc7d5620d4dd503671cd4c0c6c7d49a26f2d48fcf46d4813af0d4601466d3ca4879d3bfc934d3a8cfb7d3988779d3011eefd2e49aafd2b9bc7bd2a4f09bd2a19f05d276c3c5d2534c70d23b28b8d1fba9c4d1d895e8d1cf1f7dd17dc8abd1773c20d15bff66d13d81ac
  | 6, 17 => 0xea18acbfe994e0d7e9947c5de95c7a09e8ee5800e8b1101ce8490031e757abd0e6fe4692e6f02eeee6e6fc24e6dc491ce6bd83fde6b34bcce6a3e1f4e689cb6ce6742d63e64b72b9e632b7aee62548ace5e3efabe5d8ff68e5bbea95e5aaba0ee59f57d4e598f35be546899ce5401f32e50e0be0e4d2f1c6e4d0671ae4c5bc9de44e3babe4162ea8e411dd2ce3f3170be3120e08e28233c5e224fbc1e21c3aa4e1fe0030e1d2be43e1933521e16d968be1091038e0f820e5e0e62142e0d50d09e0d380e5e0580566e047c9dbe044ca92e03b2f70e0015e6edfee708fdfa980e6df662fe0df1ac6fddf0a453fde32a814de29729cde1ec6e1ddb835e9dd3e035d
  | 6, 18 => 0xf6db1cd6f6d32e34f6782336f6618055f6561caff627c6e0f58341b2f55a79e4f5516cfcf51dec1cf50128d5f4d2b85ef48d90fff48d1ed8f4289207f3521ca4f2ef1263f2ee77e8f2993c92f269d97af1b57346f15b797df14485cff13b4365f12f2f11f118a607f0c74a18f0c0b67ef0afaa15f08fac42f0642e4df04d1ea8f0354225f027d362f0026914efeea7d8efd04255ef924ed6ef090fd2eef273bfeec1b166ee3da0b9ee086729ede604ffede2e58aed66af91ed21503fed1ce0b4ecb4ad0aec793d68ec469e9cec40473cebf5631aebc46f2ceba47f2aeb6d7619eb60b92eeb605b08eaf69719eae9ee4bead0603cea9f4a69ea87845bea58f01a
  | 6, 19 => 0xffcdf4f6ffc422c2ffbed04cffacf1c7ff8fb989ff6cf4caff63f199ff62afe9ff560014fec9d00ffe94fe9dfe858f6efe1b79eefe08e54afdb66030fd98c6d5fd8065b2fd337163fcf7cf8afcd77fedfc7258b5fc194883fbdff09cfbb00253fba30bcafb37048dfb2c1695fac1ce00fa407ab6fa1c2448fa16c0def9b6b9a3f92c6c34f8e35ce1f8ce71c0f88ed988f8762bb5f80d2725f719df12f6f43cdc
  | 7, 0 => 0x1073d4a310645627105b00a60ff961120f1d4f220ee46b7e0eaedc2b0e6bec110e239eb20df434990cfc97570cee109c0cdc55ab0cb26ec30c6db15d0c5108db0c1f0e000bbdcae60b9a8fd50b8506bb0b3298160ab417a50a4423ee0a37662809d6c38109559fcd092efea2090f95ba08b8aa7408a9cc26089f33cb086460ee07fa652907ca88f707978f740758a4b0072cc77206fc084b06edc883068b880005fd5b980580a2f7053de0eb050d062a04d5ab2904b5c5ac04971f27048961b6041f65f1040f9ee5027df79d024753ff01f8b0d30170127f0143c5010142391700fce9f100f5e29e00d2cec200c6acbb00bf5a2e00ab104000a9b6ee00276699
  | 7, 1 => 0x228477082264100421bd913e216e0155216351582151742e20c46e742061d50f20426ff6203d2ca4203c839220349f492012dee11fe5ed231fd30aa21face0891e268b4a1e19c6431dc4750a1d96888e1d51ade61c4d369a1babc2941b75ba961abf489a1ab8ea191a8c5d501a3cac251a0381c218fbccf418cba8c418723762184b885618195e9a17035d2d16be2ba416a993be16a849611660a9ab14ba503714b33fef148099ea14791392145da40e13d2224a13b45aae137a88fd13659f5c1318f67212f56ad912718a3412518a1a11f189ee11cf33d111bc967a117a6ebe1162bb26110e5d161109cf3b10ba07d310a735d61095f667108d6dfb107e9cd9
  | 7, 2 => 0x33c9d70033c0338b33ab47e93399ddb3337bd49d328c7aad3237c45431fb38f831b123d5317830773155c7bc30cbe07c30ad98653058c065302f7f702ff722cb2f7ab1342e672da42e5ce8c32da2f9af2d15b2c82cec9af42c7a8afd2c6225072c08f66c2bf829422b60b1d12b5a38e42b3059cf2addca162ada44522ac462452aac4f872a9081922a70021029a703d0299997342962d87d293ab3902939234628f9ea3a28d748e828b66c2d28a752cd2844556e27f476ae27bd9fd72783a8672747ff7726e9630d269d98d625f1c52f255d20cc2527789824fc49b024de895924d092db2458c7552452cdc42427675d241d4e53241544ca237d110b233e2fb2
  | 7, 3 => 0x45ecefed45dd3277455ae285453eb0fa45315ed0452209ab443626984421c37643839dd5437ad2c4434afcaa4318d0d442d7453841d1bbf641a8a422416bc30e4136a7ba4114ea4140f7b01940cf7f42405b2760404afab33faa0f863f904bf93f594dd23f3fdaf63f1cb4233f08f0b43eb2b85e3e3740d13e325e973e1787fc3e0563833df6bcbe3dc3e2e03d96b8da3d4cb3413cc5ed543c9f70d03c87552c3bca0a203bb48dc83b4b41b53b2b78583ae7d0a73aca590b3963822238ed93633882791f3800e7bd37f376e3378b21f73728610b3726a6e335f3c47c35ee7aef35a0434c359a0ff735847f2a3542839334ee3c50348b3214340c034a33cfe403
  | 7, 4 => 0x5795b1c456e5014556b6aa0b56a42bcf566162e955e5e14755a748a75597d1b05547b9d854ebfe0954d31b0053d9c15753cb1d3b53c9293d530589cf529f66c251f3fa1b51940cc75153fc53513ad299511376e150ce331750c8629350b4682e507949fc505828d05040efe9500fc61b5004196a4fed32064ec2265e4e0075444def34be4cf333df4ce293504cd50d014c7f67984c6370904c2c42b44c06b8254bd1eb6c4bbb63f04a3cd3554a3abaf449f6935349f314bd49d7509b49a63be64926913c490ff18948f330194887870648509f2348476cbe47cd49bb47b89e9c4769b0084745c13047262b3a470a126f46e268c946aad186468a39f0467a5793
  | 7, 5 => 0x6a108697698ccbd569312ed568d384806833eab1672bcafc6710b3c06645b3a565fdd91265ea6b2765cf800f65b1cc9d65440bea64f44b3164de2bae648dba396424cfef6403955063e804d863cf922163ce05fd62ec02f962c48a1a6222d9da61e3275261ae9954617cb57a613ba46160f571d2608d6d446059882c6058469f60507374603a407f600317915fd341775fa7d13f5f8f9c1d5ee98ae25ea5d7675e75f30c5e3d3ec55e099f4d5df407db5d1606c25cf912485cf762715c9d32895c64ad2c5c5f41475c5e339a5c49674a5bfab1675acdc93c5ac0007d5a9fccc95a2630c3598f40cb598009fc596a63ac58f343c758e8093e58c48c98584e7c46
  | 7, 6 => 0x7ec4ae837ebdc4967e584d187df19bd27d7db69f7d483bb77ce1ccf97cd795267c70acdb7c4e6ee57c30160c7c26f14c7c12c6ab7bbdec157ba446cd7b3afd9f7b301d977aee79cd7ae1cc027a3f5b7a7a3e34e079a4473e79a3ccf5793b92217925775678ed8fab78e5caf7788a0f2b78247a4177c869c377a4d5ec7733446677161f9976e6d0367634d98b75a50a60758f9198753e177d74cbf73073c9d6b4738a315a7333f1ae7220167d720dae277202970771c04099717442d67147ddb0709395f4704d82d86f5bd5f76f2c12466f1dcb1d6efccbdb6e67fb316d2c97716c6028536bd916aa6b61244d6b528ff76b51130e6af728886a7a24be6a154a56
  | 7, 7 => 0x945f04c893d864889387f3139329d65f9306df01922d4f2d9224dfdb91e51726917853b2904ea41b90127627900c538b8f8d1c798f4780bc8f2ae6e28e2d73338dc45a808dc125a48d8a8fee8d69d10f8ca504ad8c2ce74c8c2983ba8bd40c478b5ee6068b5e8acf8af4ea418aba633689fb9d2b89b7e9ab899b077d898ed1d7896d46be893bd29b88a54dd5884a1a7e879233e58786864c871e73af871cce6686c24e33868fea9e8654e00085a4aeb3856bdd258533794e851cbea0850f19b084b43a9184a986b684941f58843804988402cd1183cd53da83b40fc9831d3b798285997581e036f781c9af7b8115ff06804e352d800c08e37f49f9f97ed86a56
  | 7, 8 => 0xa77d2f0ea732e9f7a66b02e7a5e78c65a5bbe715a5499956a547fd17a52eefeda4ce7f55a49b422ba45ad57fa3c0adf6a33b3f73a2c412e4a264a4c8a2421a9da228bd1ea1e0e7dda1537116a13c7f5ea0b75bc9a05598a7a0451f0a9fa82ea49f6e672d9f58456f9f47bbb29e7a808a9e0905099e0448249dcdfd5f9dc9e95c9d60278a9cd679fa9cc9eb919cb62c479c172ec79ba29a059afd85b69ab8b7ce9a190d909a14481b99eeea2499a208f7997ef51b997cdd4f99595eda9949cbf999330d2b98c0fff4983672d697f66f0a978f8c239716e5d696f293b496d76d9f96a2744c95fd810195efeff195267c5e94f982ed94f7acee94f0857b94c9b8e9
  | 7, 9 => 0xbc434c84bc2f4f9abc2d8309bc1b571dbbd0007fbb8024b6bb1d02e4baf3eb10baed8d9bba963ebeba07fc03b9fe2550b9cdc7a0b9586fefb917a88ab8bf053ab8b6c53cb7f033fdb7760c77b74b3e38b74203acb6c4d658b665dce9b630370ab511a1d5b4b799afb43a8cbdb4368c92b32ec8b4b190acfcb1679528b151fdb6b0d55eebb01eb719b01037e0afa94676af969bdaaec04cbbae9f33ceae898d7eae7dab5fae5d2921adbee75dadb5adc4acfc9db3acfa5fb3acc109e7ac724a76ac107241abd1ce00abadfb45aba19132ab7f4411ab083cc7aaca9169aab824efaaa2ac27aa62649ba9a272cca9578f43a9399454a9219e7ba835d4b7a7e72ad3
  | 7, 10 => 0xcc898f34cc576b08cc35c40ccc3398d0cba5222acb54035dcb157577cafd6bbdcaf3b50fcadffcb6caae8294ca472c2aca3c7572c9b9ab2ec927175ac9202378c8fa9c71c85a12cdc8261d77c74e1866c74069bcc730abb0c71353fdc6d6c48fc60e06e4c5dfd410c5c1d921c5c14d79c54ce7a6c54bd80dc5475b0fc532d206c4cc410ec44b3c18c4421c25c4222444c40e18f6c3f5a761c3c4d2fec33703dec32c5e84c3210f03c2605d6dc216fef1c200fca8c1c7ad75c18aba8dc11f18b5c0913df2c0804dacc0703ce0c003e921be855e35be713df6bdc03678bdbcc3dcbdb3e450bd8d1813bd27e8bbbd1e4c92bca54e74bca33401bc67b668bc5d01e8
  | 7, 11 => 0xdde2ecacddba8595ddb835e9dd64d1eddd53a166dcccb1b4dcc7593ddcad4c27dcaa4c93dc743a4adc657821dc2d1153dc07c560dbcd980cdbacb6aadbab524fdb399693dafbf2fedab80af6daa1994bda86b7b4da7de24fda1fed82d9a4faf1d9a2ad71d93dbef1d8e0665fd8d80e0bd8d24cefd8b486f5d8af0c8ed7f553e4d78e28cad70322bed62ae13dd6046ff9d5ca0780d5c7ae39d5bfeeb8d541c232d5067746d4d32304d4a036c4d4823c91d3c8b82fd37a265ed3460116d29d4c98d27b6f78d228d5a5d1fce127d1f178f1d14559c6d0fa61cccff0f89bcfcea77fcfab6502cf3c2a5fcf14380ccec24d60ce5e7691ce1679b9cdffe65ccd974070
  | 7, 12 => 0xf2184e9af1ca359af1c331a0f1b57346f101ad9ef0e60ae7f0cdc61bf08fac42f066946ef050fcfcf002dfd9f0026914efea776eef860791ef0811efeecf8610ee4d150fee2bd2d8ee0a67aded80b709ed66da21ecb4ad0aec8750edebfb57f7eae4bbcbeaddbe6fea18acbfe909a3aee8f85e2ae8e3d4aae8a17212e8937318e8490031e78db220e6cbbc2ce6a3e1f4e65e2186e64adac5e5e68811e5c8a6d5e5bf0f32e535fe94e4bbaa12e47e11c5e4716d0fe3b8f07de3b4f0e8e334c597e27d7739e26f020fe26bf825e1933521e16a1d4de15485dbe1470e65e1077c27e0f820e5e0015e6edf1e7feedf1ac6fddeee27ecde5f78ecde00f521ddfaecba
  | 7, 13 => 0xffd2a1d6ffc22430ffbd0a64ff7b92f2ff63f199fea9ff6bfdf88911fda0718afd53b015fcf7cf8afcd77fedfc3620f5fbdf5e92fbd1083dfbb216adfb75c936fb579f69fa9f5b04fa42ca62fa0265aef9bc3353f978b0ddf91bc0fbf918b0a2f8e49492f8dd09adf8d00aecf7d55f41f78bea83f76d0a1af74446bef738a0e1f6a2d07af69b10b1f6782336f672b767f62e76c6f5ef3d0af529912bf5013eedf50128d5f4b826c9f48d90fff48b452bf2efe03bf2bf0bd8f2b3260af2aa8548f2a2b254f226975e
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410eb01037e0adbee75dabd1ce00aab824efa93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804e352d75a50a60738a315a648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe094745c130455ae285437ad2c4416bc30e3e1787fc348b321433cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa00000000555555550000000033ff33ff00000000333333330000000033003300000000000f0f0f0f0000000000ff00ff000000000000ffff
  | 0, 1 => 0xff0000ffff000000ff000000ff00000000ffffffff00000000ffff000000000000ff00ff0000000000f0f0f0f000000000cccccccc00000000cc00cc00
  | 0, 2 => 0xaaaa0000aaaa000055555555555500005555000055550000333333333333000033330000333300000f0f0f0f0f0f00000f0f00000f0f000000ff00ff00ff
  | 0, 3 => 0xffff000000000000ff00ff00ff000000ff000000ff000000f0f0f0f0f0f00000f0f00000f0f00000cccccccccccc0000cccc0000cccc0000aaaaaaaaaaaa
  | 0, 4 => 0x5500550055005500330033333333330033003300330033000f000f0f0f0f0f000f000f000f000f0000ffffffffffff0000ffffffff00000000ffff0000ffff
  | 0, 5 => 0xf000f000f000f000cc00cccccccccc00cc00cc00cc00cc00aa00aaaaaaaaaa00aa00aa22aa22aa00aa00aa00aa00aa00550055555555550055005511551155
  | 0, 6 => 0xff00ffff00ff0000ff00ff33ff33ff00ff00ff00ff00ff00ff00ff00cc00cc00ff00ff0000000000ff0000ffff000000ff000000ff000000f000f0f0f0f0f0
  | 0, 7 => 0xa0a0a0a0a0a0a0a050555550505555505050505050505050303030333333333030303030303030300ffffff00ffffff00ffff0000ffff0000ff00ffffffffff
  | 0, 8 => 0xf0f0f0f0f0f0f0f0f0f0f0f000000000f0f00000f0f00000f0a0f0a0f0a0f0a0f000f000f000f000e0e0e0e0e0e0e0e0c0c0c0ccccccccc0c0c0c0c0c0c0c0c
  | 0, 9 => 0xfff0fff0fff0fff0ff00ff00ff00ff00f5f0f5f1f5f1f5f0f5f0f5f0f5f0f5f0f0fffff0f0fffff0f0ff0f00f0ff0f00f0f0f0fffffffff0f0f0f0ff0f0f0f0
  | 0, 10 => 0x22aa22aa22aa22aa22222222222222221f5f1f5f1f5f1f5f1f1f1f1f1f1f1f1f1155115511551155113311331133113311111111333333331111111111111111
  | 0, 11 => 0x33333333000000003333330033333300333330303333303033330000333300003330333033303330332233223322332233003300330033003030303030303030
  | 0, 12 => 0x33333f3f33333f3f333333ff333333ff33333333ffffffff33333333cccccccc33333333777777773333333333ff33ff33333333333333333333333333003300
  | 0, 13 => 0x3f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c33ff33ff33ff33ff33cc33cc33cc33cc3377337733773377333f333f333f333f3333ffff3333ffff3333cccc3333cccc
  | 0, 14 => 0x55555050555550505555000055550000555055505550555055005500550055005454545454545454505050505050505044444444cccccccc4444444444444444
  | 0, 15 => 0x5555555577777777555555555f5f5f5f555555555555ffff55555555555555555555555555550000555555555050505055555555444444445555555500000000
  | 1, 0 => 0x55aa55aa55aa55aa5577557755775577555f555f555f555f5555ffff5555ffff5555aaaa5555aaaa55555f5f55555f5f55555555ffffffff55555555aaaaaaaa
  | 1, 1 => 0x88008800880088008080808080808080777777777777777766666666666666665f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a575757575757575755ff55ff55ff55ff
  | 1, 2 => 0xa0a0a0a000000000a0a00000a0a00000a000a000a000a000999999999999999988888888cccccccc888888888888888888888888000000008888000088880000
  | 1, 3 => 0xa0a0f0f0a0a0f0f0a0a0f0a0a0a0f0a0a0a0aaaaa0a0aaaaa0a0a0a0f0f0f0f0a0a0a0a0aaaaaaaaa0a0a0a0a0a0f0f0a0a0a0a0a0a0a0a0a0a0a0a0a0a00000
  | 1, 4 => 0xaa000000aa000000a8a8a8a8a8a8a8a8a8a8a8a8a0a0a0a0a8a8a0a0a8a8a0a0a8a0a8a0a8a0a8a0a5a5a5a5a5a5a5a5a2a2a2a2a2a2a2a2a0aaa0aaa0aaa0aa
  | 1, 5 => 0xaaa0aaa0a8a0a8a0aaa0aaa0a0a0a0a0aaa0a0a0aaa0a0a0aa88aa88aa88aa88aa55aa55aa55aa55aa00aa00aa00aa00aa00aa0088008800aa00aa0000000000
  | 1, 6 => 0xaaaaa0a0a0a0a0a0aaaa8888aaaa8888aaaa5555aaaa5555aaaa00aaaaaa00aaaaaa0000aaaa0000aaaa000000000000aaa8aaa8aaa8aaa8aaa0aaa0aaa0aaa0
  | 1, 7 => 0xaaaaaaaa88888888aaaaaaaa55555555aaaaaaaa00000000aaaaaaa0aaaaaaa0aaaaaa00aaaaaa00aaaaa8a8aaaaa8a8aaaaa0a0aaaaa0a0aaaaa0a0aaaa0000
  | 1, 8 => 0xaaaaaaaaaaaaa0a0aaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaaaa0aaa0aaaaaaaaaa00aa00aaaaaaaaa8a8a8a8aaaaaaaaa0a0a0a0aaaaaaaaa0a00000
  | 1, 9 => 0xaaaaffffaaaaffffaaaaffaaaaaaffaaaaaaafafaaaaafafaaaaaaaaffffffffaaaaaaaaafafafafaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00
  | 1, 10 => 0xafafafafafafafafafafafafaaaaaaaaafafaaaaafafaaaaafaaafaaafaaafaaaeaeaeaeaeaeaeaeababababababababaaffaaffaaffaaffaaafaaafaaafaaaf
  | 1, 11 => 0xc3c3c3c3c3c3c3c3c0c0c0c0ccccccccc0c0c0c0c0c0c0c0c0c0c0c000000000c0c00000c0c00000c000c000c000c000bbbbbbbbbbbbbbbbbbbbbbbb33333333
  | 1, 12 => 0xcc00ff00cc00cc00cc00cccccc00cccccc00cc00cccccccccc00cc00cc00cc00cc00cc0000000000cc00c000cc00c000cc000000cc000000c8c8c8c8c8c8c8c8
  | 1, 13 => 0xcc88cc88cc88cc88cc88cc88cc00cc00cc88cc00cc88cc00cc80cc80cc80cc80cc44cc44cc44cc44cc33cc33cc33cc33cc0ccc0ccc0ccc0ccc00ff00cc00ff00
  | 1, 14 => 0xcccc0000cccccccccccc0000cccc0000cccc000000000000ccc8ccc8ccc8ccc8ccc0ccc0ccc0ccc0ccc0ccc0cc00cc00ccc0cc00ccc0cc00ccc0c0c0ccc0c0c0
  | 1, 15 => 0xcccccc88cccccc88cccccc00cccccc00cccccc00cc00cc00ccccc8c8ccccc8c8ccccc0c0ccccc0c0ccccc000ccccc000cccc8888cccc8888cccc3333cccc3333
  | 2, 0 => 0xccccccccccc0ccc0cccccccccc88cc88cccccccccc00cc00ccccccccc0c0c0c0cccccccc88888888cccccccc33333333cccccccc00000000ccccccc0ccccccc0
  | 2, 1 => 0xcccccfcfcccccfcfccccccffccccccffccccccccffffffffccccccccccffccffcccccccccccccccccccccccccccccc00ccccccccccccc0c0cccccccccccc0000
  | 2, 2 => 0xccffccffccccccccccffccccccffccccccfcccfcccfcccfccceecceecceecceeccddccddccddccddcccfcccfcccfcccfccccffffccccffffccccffffcccccccc
  | 2, 3 => 0xe0e0e0e0e0e0e0e0e0a0e0a0e0a0e0a0ddddddddddddddddddddddddccccccccdd55dd55dd55dd55cfcfcfcfcfcfcfcfcfcfcfcfccccccccccffccffccffccff
  | 2, 4 => 0xee00ee00ee00ee00ee00ee00cc00cc00ececececececececececececccccccccececccccececcccceca0eca0eca0eca0eaeaeaeaeaeaeaeaeaaaeaaaeaaaeaaa
  | 2, 5 => 0xeeeeaaaaaaaaaaaaeeee0000eeee0000eecceecceecceecceecceecccccccccceeaaeeaaeeaaeeaaeeaaeeaacc00cc00eeaaeeaaaaaaaaaaeeaaaaaaeeaaaaaa
  | 2, 6 => 0xf0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeee00000000eeeecccceeeecccceeeecccccccccccceeeeaaaaeeeeaaaa
  | 2, 7 => 0xf0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f0a0f0a0e0a0e0a0f0a0f0a0a0a0a0a0f00ff00ff00ff00ff000f000f000f000f000f000c000c000f000f00000000000
  | 2, 8 => 0xf0f0e0e0f0f0e0e0f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f0a0a0a0a0a0a0f0f00f0ff0f00f0ff0f00000f0f00000f0f0000000000000f0e0f0e0f0e0f0e0
  | 2, 9 => 0xf0f0f0f0e0e0e0e0f0f0f0f0c0c0c0c0f0f0f0f0c000c000f0f0f0f0a0a0a0a0f0f0f0f00f0f0f0ff0f0f0f000000000f0f0f0a0f0f0f0a0f0f0f000f0f0f000
  | 2, 10 => 0xf0f0fffff0f0fffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f0f0f0f0c0c0f0f0f0f0f0f00000f0f0f0f0f0a0f0a0f0f0f0f0f000f000
  | 2, 11 => 0xf5f5f5f5f0f0f0f0f5f5f5f555555555f5f5f0f0f5f5f0f0f3f3f3f3f3f3f3f3f3f3f3f333333333f1f1f1f1f1f1f1f1f0fff0fff0fff0fff0f5f0f5f0f5f0f5
  | 2, 12 => 0xfaf0faf0faf0faf0faf0faf0f0f0f0f0faaafaaafaaafaaafaaafaaaeaaaeaaafaaafaaaaaaaaaaafa00fa00fa00fa00f8f8f8f8f8f8f8f8f5f5f5f5f5f5f5f5
  | 2, 13 => 0xfafafafaf0f0f0f0fafafafaaaaaaaaafafafafa00000000fafaf0f0fafaf0f0fafaf0f0f0f0f0f0fafaaaaafafaaaaafafaaaaaaaaaaaaafafa0000fafa0000
  | 2, 14 => 0xfcf0fcf0f0f0f0f0fcf0fcf0cc00cc00fcf0f0f0fcf0f0f0fcccfcccfcccfcccfcccfcccccccccccfc00fc00fc00fc00fc00fc00cc00cc00fafafafafafafafa
  | 2, 15 => 0xfcfcfcfcccccccccfcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0fcfcccccfcfcccccfcfcccccccccccccfcfc0000fcfc0000fcf0fcf0fcf0fcf0
  | 3, 0 => 0xff0000ffff0000ffff000000ff000000ff000000cc000000ff00000000000000fefefefefefefefefefefefeccccccccfcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0
  | 3, 1 => 0xff00ff00aa00aa00ff00ff0033003300ff00ff0000ff00ffff00ff0000000000ff00f000ff00f000ff00cc00ff00cc00ff00cc00cc00cc00ff00aa00ff00aa00
  | 3, 2 => 0xff00ff00ff00f000ff00ff00ff00cc00ff00ff00ff000000ff00ff00fc00fc00ff00ff00f000f000ff00ff00ee00ee00ff00ff00cc00cc00ff00ff00cc00c000
  | 3, 3 => 0xff33ff00ff33ff00ff0fff0fff0fff0fff0fff0f0f0f0f0fff00ffffff00ffffff00ffff0000ffffff00ff00ffffffffff00ff00ff33ff33ff00ff00ff00ff00
  | 3, 4 => 0xffa0ffa0a0a0a0a0ffa0ff00ffa0ff00ff88ff88ff88ff88ff55ff55ff55ff55ff55ff55dd55dd55ff55ff5555555555ff33ff33ff33ff33ff33ff3333333333
  | 3, 5 => 0xffaaaaaaffaaaaaaffaaaaaaeeaaaaaaffaaaaaaaaaaaaaaffaa0000ffaa0000ffa0ffa0ffa0ffa0ffa0ffa0ff00ff00ffa0ffa0eca0eca0ffa0ffa0e0a0e0a0
  | 3, 6 => 0xffaaffaaffaaffaaffaaffaaff00ff00ffaaffaaeeaaeeaaffaaffaacc88cc88ffaaffaaaaaaaaaaffaaffaa00000000ffaaff00ffaaff00ffaaff00ff00ff00
  | 3, 7 => 0xffccffccccccccccffccffcc00000000ffccff00ffccff00ffccff00ff00ff00ffccccccffccccccffccccccccccccccffcc0000ffcc0000ffc0ffc0ffc0ffc0
  | 3, 8 => 0xfff0f0f0fff0f0f0fff0f0f0fcf0f0f0fff0f0f0f0f0f0f0fff00000fff00000ffeeffeeffeeffeeffeeffeeccccccccffccffccffccffccffccffccff00ff00
  | 3, 9 => 0xfff0fff0fff0fff0fff0fff0ff00ff00fff0fff0fcf0fcf0fff0fff0f0f0f0f0fff0fff0ccc0ccc0fff0fff000000000fff0ff00fff0ff00fff0ff00ff00ff00
  | 3, 10 => 0xffff0000cccc0000ffff0000cc000000ffff0000aaaa0000ffff00000000ffffffff000000000000fffcfffcfffcfffcfffcfffcccccccccfffafffafffafffa
  | 3, 11 => 0xffff0000ffffffffffff0000ffff0000ffff0000fff00000ffff0000ffaa0000ffff0000ff000000ffff0000fcfc0000ffff0000f0f00000ffff0000eeee0000
  | 3, 12 => 0xffff5555ffff5555ffff555555555555ffff3333ffff3333ffff333333333333ffff0f0fffff0f0fffff0f0f0f0f0f0fffff00ffffff00ffffff00ff00ff00ff
  | 3, 13 => 0xffffaaaaaaaaaaaaffffaaaa00000000ffffaa00ffffaa00ffffaa00ffff0000ffffa0a0ffffa0a0ffffa0a0ffff0000ffffa0a0a0a0a0a0ffff8888ffff8888
  | 3, 14 => 0xffffcccc00000000ffffcc00ffffcc00ffffcc00ffff0000ffffcc00cc00cc00ffffc0c0ffffc0c0ffffc000ffffc000ffffaaaaffffaaaaffffaaaaffff0000
  | 3, 15 => 0xfffff000ffffc000fffff000ffff0000ffffeeeeffffeeeeffffeeeeccccccccffffe0a0ffffe0a0ffffccccffffccccffffccccffff0000ffffcccccccccccc
  | 4, 0 => 0xfffff0f0fffff0f0fffff0f0ffff0000fffff0f0fcf0f0f0fffff0f0f0f0f0f0fffff0f0ccccc0c0fffff0f0cc00c000fffff0f000000000fffff000fffff000
  | 4, 1 => 0xffffff00ffff0000ffffff00ff00ff00ffffff00cccccc00ffffff00cc00cc00ffffff0000000000fffffcfcfffffcfcfffffcfcccccccccfffffafafffffafa
  | 4, 2 => 0xfffffff000000000ffffffccffffffccffffffccccccccccffffffaaffffffaaffffffaaaaaaaaaaffffffaa00000000ffffff00ffffff00ffffff00ffffcc00
  | 4, 3 => 0xffffffff33333333ffffffff33003300ffffffff0f0f0f0fffffffff00ff00ffffffffff0000ffffffffffff00000000fffffff0fffffff0fffffff0f0f0f0f0
  | 4, 4 => 0xffffffffaa00aa00ffffffffa0a0a0a0ffffffffa0a00000ffffffff88888888ffffffff55555555ffffffff55005500ffffffff44444444ffffffff33ff33ff
  | 4, 5 => 0xffffffffcc88cc88ffffffffcc00cc00ffffffffcc00c000ffffffffcc000000ffffffffc0c0c0c0ffffffffc000c000ffffffffaaaaaaaaffffffffaaaa0000
  | 4, 6 => 0xffffffffccffccffffffffffccccccccffffffffcccccc00ffffffffccccc0c0ffffffffccccc000ffffffffcccc0000ffffffffccc0ccc0ffffffffccc0c0c0
  | 4, 7 => 0xffffffffff00ff00ffffffffff000000fffffffffcfcfcfcfffffffffafafafafffffffff0f0f0f0fffffffff0f00000fffffffff000f000ffffffffeeeeeeee
  | 4, 8 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffaaaaffffffffffff0000fffffffffff0fff0ffffffffffccffccffffffffffaaffaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x869ff6a4e2a779a938b9de6a0e2e83d1e3
  | 4, 0, 0 => 0x8b9de64c994869f2661224869914f42048ba0f730c9490e0c554c948ba0f3244748ba0f6cd5548b9de731b34869de640994869de6a0e448ba0f554c948e5de6449948b210554c948b5de6609948ba0f5552b48a9de661224
  | 4, 0, 1 => 0x869ff6449948ba0f554994869de6453d4869de6444d48ba0f5547c48a9de644994779914f40d48b9553240f48b9de6311e4869de6a539486a0f478e448b9de69d55483d55324054869de4f4364869de6451e4
  | 5, 0, 0 => 0x23e8da11554c950023b77991528c950021a779933909950021a80d98508c950021a80dde660995002437a5985550b500191554c90800d5001de6611e3900d50022e7d598554c958ce1a77998554c960021a7799842ca250022e779553243850021a7799842c8a50021a81d91508c95001de6355542cc950021a81dde644995
  | 5, 0, 1 => 0x21a779985549450021a6d5915542050021a831de554c950021a7799153cc950021a64555324205002267a9985550b50021a77998478e450021a779983f09950021a77998488da50021a779ab478e458d21a779985549960022e77993554c958d21a77998554b960021a77991554b050021a779550d82b588e1a77991554c96
  | 5, 0, 2 => 0x8ba0f554c948ea2e77998554c96001de631553240550021a7c99842c9950021a779a7554e450021a779915553d50021a845de478e450021a779a96455550021a7799154cc95869de660fb2646160021a779553246c50021a7799839055500236869de6453d50021a6615542cb550021a779985548c50021a7793b42cc95
  | 5, 0, 3 => 0x23f8da0f554c950021a779914f50b5001de645552640d50021a7cd983d8995869de661553a8c960021a6615542c8350022977991554bd50021a7c591554b350021a84185554c95001de645551f00d50022e86a0f554c9590e2e77998554996001de554c90d80d590e1a779915549960021a644c911c2050022e83d55390c95
  | 5, 0, 4 => 0x21a77991554d75869de6615542ca260021a661553246850022e63155324205002438da0e554c950021a779b55543650021a779915547c50021a554e43240f5869de645553248860021a7790b3244e50021a7798c478e450021a7bdde6455550021a779984786150021a779553243650023b779985d8c950021a554e7324205
  | 5, 0, 5 => 0x1de66155324645001985550b32421586a0277998554c960022c7d998554c950021a77991554c150021a779913749950021a5550b32439500236869de6611e50022e77995554c950021a779915549950021a76998538c950021a77991554b950021a779915548b50021a779983e89958ba2b77998554c960021a61d5542cc95
  | 5, 0, 6 => 0x24382d55390c950021a7799135c4750021a779c1478e450021a75d9854cc950021a779915542b50021a7799847cef58d20177998554c960021a779911f0475001de6611e42c0d50022c77991554c950021a778c911c3650021a779a36455550021a6614342cc950021a76191554c950021a779915389958d21a77998554c96
  | 5, 0, 7 => 0x8ba2a77998554c960024374d91554c950021a83d553909950021a779984790b5001de6615542c8050021a779915552b50021a778fb2643558d21a779983249960021a77991554a650022a77991554c950021a660fb2642058ba2c77998554c960021a779912644750022a779983909950021a6610b2782050021a83d553907c5
  | 5, 0, 8 => 0x22e83d5542cc95001de645553240d50021a6611e3902050021a779914f4c950021a779915915550022e869de6611e50021a7fd91554c950021a83d55414c950021a7799742c9950022e7798c554995869de645553243d60021a7799842c5550022a779985e0c950021a77998488dd50022e7798c5547c50021a779986453d5
  | 5, 0, 9 => 0x22d77998554c950021a779cd4e4c950021a779915547250021a779b564555589a1a779983ec9960021a779915c09950021a77991554c95002437d198554c950022e82dde554c950021a779914e8995002257ad985550b50021a83d553246d50021a83d554ace45001de6d5915540d50021a7791e3903550021a779b56453d5
  | 5, 0, 10 => 0x236869de6613d50021a76991554c950020f554e43240d50021a77998478ef50021a779b3645555001de5550b3243750021a77991554285869de64555324256001de66155408c95001de644c911c0d58b61a77998554c96001d46615542cc950022e7798c5552b50021a77991554c650021a779553a8c950021a7799837cc95
  | 5, 0, 11 => 0x21a779914f8c950021a83d55390c95001de6615542cbe50021a779ae6455550023e77991554c950023f83dbf554c950021a779b56444750021a779c6644c950021a554c90d82050023b8b9de66099500243839f8554c950021a77991324475869fb77998478e460023b869de6449950023977991554c950021a77998264675
  | 5, 0, 12 => 0x22e83dde554c950021a779984249950021a77990554c950022a7799842c9950021a645552642058ba1a779915549960021a7795539cc950021a779983c09950022e83d98554c950022e779cc660c9500234869de6609950021a83d91554c950021a779cc644c950021a779983246e50021a645551f020500243811ef6610b5
  | 5, 0, 13 => 0x869de6453d40022e779985dcc950021a7795542cab50021a77991554c250021a83ce43244750021a7799842c9a58ba1a7c998554c960021a77991554af50021a779984f50b50021a6610b3244a50021a83db3554e450022e7798c554c950021a779cc6cce450021a779914e49958ba1a815de660c960021a7c998390995
  | 5, 0, 14 => 0x21a7791e42c355001de6610b3244850021a7795542c8750021a779551f03650022e7798c3244750021a6611e42c2050021a779984786d50021a811de644c950021a83dcc390c958ba1a779985d4c96001de660fb2640d50021a779b5554a950021a661553e0c950022e779b36315550021a779983889950021a7799147cc95
  | 5, 0, 15 => 0x8da1a77997554c96002438ba11554c95001de6614b42cc950022e83d8c554c958d21a77990554c960022e779cc630c950021a779552643658c21a77998554c960021a779983ec9950021a77991554c550021a779983ec8b5002398d9de6609950021a7799842c9e58ba1a7799855522690e2e77991554c96
  | 6, 0, 0 => 0x23b805de6610b3258008a5de661552f46160021a70555390c9081800869de661553240960021a7c598554b31858008da1a7799854cc968b21a77998554e4325c00869de6455542cc968ba1a77998554c91f1c00869de660e435c476001de5550b3243503580086998554e63242060021a7799842cc927180086a1077991554c9600236869de6dd552a9800869de6615542cc06
  | 6, 0, 1 => 0x21a779985010b325800869de6615542cd360022a77998554e4325800869de661553244160021a7799842cc511d80086a087799842c9960021a779985550b2c1800869de6d5915550b60021a779983909911d8009161a77991554c960021a77998555351f1800869de661553246b60021a7799864d0b26580077955460c90d40d60021a7e1de660c911d800869de6fdb3661556
  | 6, 0, 2 => 0x21a7ad985550b259800869de661554ace4690e36869de66155265c0090e0e74d5542cc96002368699832447081800869de66155324056001de6615526461035800869de66173554c960021a661553ecc908180086a1577998554c960021a7799855510325800869de66155360c960021a77998554e4299800869de6610b3504760021a77991554c911d8008fdde6315542cc96
  | 6, 0, 3 => 0x21a7795542cd10a9a2a869de66155390c970021a779985950b265800869985c10b2642060021a77998555352658008da1a778c911c3560021f869de66155325800869de661554bd0b60021a6615542cc9081800869de6fd983244760021a779553ecc90d5800869ef7799855461600237869de554c90d5800869de661553246d60021a6613a42c99081a1a779985550b3243e7
  | 6, 0, 4 => 0x1de6dd5542caa035800869de73d3a42cb060021a7798c554e41f18008da1a77999554c960024374d98554e432580086a1176d5542cc960021a779985547c18580086998555183242060021a7793a42c990d58008da1a839de554c960021a779c56610b3258008d9de661551f00d6001de660c911c0d02580086a115550b3243a60021a7799853d0b32580077998554f73240d6
  | 6, 0, 5 => 0x21a779983f8c911d800869de555183243560021a779985550c325800869e76615542c7668da1a77991554c9185c00869de6615542cce60021a779985550b285800869de5c10b2643560021a6615542c720818008d9de6f998554c96002368a5de661552f5800869de660e93244760021a7795542cc90d5800869de73d9342cc960021a7799857d0b1f18008da1a7c598554b36
  | 6, 0, 6 => 0x21a7795542ca00d5800869de661552e46160021a7b1985550b325800869de731bf660c960021a779985548b185800869de64586554c96002437bdd36615542da3b869de6610b2644770021a779a066155325800869de5550b1c83560021a78d9842cc9115800869de6615535c61600225779985550b32580086a1177955414c960021a7d998554f6325a32869de66155390c97
  | 6, 0, 7 => 0x21a77998414c911d800869de6615542cba60023f779b36315542d800899de6615542cbd6001de66955390c903580090dd36615542c7c60022e869de64555325800869de6315539099600223779985550b1e1800869de661552646160021a77999554c9011800869de6615542c9d600000869de6611e391400869cf4e90b32420600236779985549903580086a0f6fd98554c96
  | 6, 0, 8 => 0x236869de661551f1800869de660c911c0960021a779985550b335800869de661553dcc960021a77991554f6325800869de6450b3244760021a77998374991858008e61a7799842c996001de42cc911c35035a36869de6615532488791a36869de66155325c008da1a7bdde661556869de66155390c90f5c000021a645553242050021a779ab5550b2a98006610b324470800d6
  | 6, 0, 9 => 0x21a7799842cb011d800869de6611e42cc960021a7799854d0b32580086a11779554ace460022f869de66155325800869f06615542cb36001f16615542cb3035800869de6616c42c9960021a7799851d0b325800869de6dd5542caa60021a7a9985550b325800869de65d5542cc960021a66d985550b325800869b36615542c2060021a77998554c1185800839de5550b3240d6
  | 6, 0, 10 => 0x21a779984f90b2cd8008fdde6310b3244760021a83d5542ce43258008da1a77998554d760021a7799842cd311da2e86a117795542cc970021a7799855528391800869de6cd5542c3560021a84586554e432580086a11779553246d60021a779985552b249800869de6616642cc960021a7799855515325800869de6610b3243060024374d985550b265800869de6dd8f5550b6
  | 6, 0, 11 => 0x21a779984ace411d800869de6610b264026001de6615542ccc01da1a81d985090b3246170021a779985550b3118008da1a77998554b9686a077799842c99185e32869de6615542c9970021a779985550b1dd8008da1a779985548b60021a779985550b32d80077998554e43240d60022e86998554c9081a36869de6618b554c97001de6615532459035800869de66155324266
  | 6, 0, 12 => 0x1de661553240d021800869de661553905760021a7799a554e4325a1a779985550b35c3d70022e869de554c90d5800869de661553645668ba1a77998554f6325c00869de660c91b44760023b8699842c990818008da1a779985549960021a779a76615542d80086a047799842cb760021a779985550b1e9800869de661551f00460021a7799855529391800869de6615542c756
  | 6, 0, 13 => 0x21a779cd64555325a1a779985550b2643d70021a779b1554e432580086a116195542c7c600236869de660dd265800869de6615142cc960021a779981f06111d8008ee1a7790b264356001ef779985550b035800869de6615542cd560021a554e432435081800869de661553243c6001de6615642cc902980077998645553240d60021f869de660c911d8008699842cc911c206
  | 6, 0, 14 => 0x21a779985550b2d1800869f16615542cb360021a82dde554e4325800869de661552640460021a77918324470d5800869de6655542cc960021a6613e42cc9081800869de661553245d60021a839de5550b3258008fe0f6315542cc96001de6615542c7c035800869de64555324bd600236869de661553058008fdde7318c42cc960021a7798c55505325800869de42cc911c356
  | 6, 0, 15 => 0x236869de6614e265800869de66155324596001de6615542cd7035800869de4f90b3243560021a779c1554e41f1800869cc6610b3242060021a779aa5550b32580086a047e1de660c960021a779984e8e4265800869de6616242c996869de6455542cc9185c00869de685553245960021a779ab554e432580077998554f33240d60021a7799835c6111d8008a5de6615542cbd6
  | 6, 1, 0 => 0x21a5550b3a0c9081800869de645554e8c960023f7795542cc90e1800869eb6615542cb360021a845865550b265800779985550b22c0d60021a779985c0e42658008fa1a8455542cc960021a789de6610b3258008b9de6315542cc960021a779982646111d800869de661553b4c960021a77998554c900d8008da1a76198554c960021a77998554e43258008695542c7c0d4206
  | 6, 1, 1 => 0x2367799855501325800869de64570554c960021a7795942cc90bd800869de661552986160021a83d5542cc90d5800779985550b2640d60021a81dd96610b325800869de661553b0c96001df6615542cc9031800869de7310b3243560021a6610b3249f081800869de661554c4c960021a7799842cc913180087a1a77998554c968da1a77991554c91f1c00779985550b2e40d6
  | 6, 1, 2 => 0x21a839de554fd3258008edde6617f528c960021a779ad6615542d800869ef779985550b60021a779b8554e43258008da1a779981f04760023677998554c9025800869de661554949260021a7798c5552b391800869de661554ac6160021a77998554fb1f1800869de66191554c960021a6610b2642006d800869de661553907260021a77998554c90218008da1a77994554c96
  | 6, 1, 3 => 0x21a779984f90b2a9800869de74d91554c96001de6615542cc1035800869de661553241460021a779985550b1f18008f21a7799842c9960021a779b5661915558008695542c990d42060021a779b764555325800869fa554f6324356001de6610b37499035800869de6dd0b2a84760021a7799855536235800869de705553909960021177955390c9035800869de631553246d6
  | 6, 1, 4 => 0x21a6615542cc903d8009161a75d98554c960021a77998554fb2e5800849de6615542cc96001de660e43244703580077998555013240460021a77998554f3325800869de64581554c960021a77998555181f1800869de6f955390c9600236869de660d711da1a779985550b3147c70021a779cf4e8e432580090dd3661553246160021a7799842c9910d80074d985550b324006
  | 6, 1, 5 => 0x21a779985550b2658000021a7795532436500236869de66155299800869de6cd98554e460021a779985550b209800869dd6615542cc960023687dde66155325800869de6615542cb960021a779985552c325800869de6615542c8b60021a779985610b3258008da1a77998264476869de66155390c9095c00869de6615542cd760021a77998554fb265800869de6dd3e42caa6
  | 6, 1, 6 => 0x21a845de554e43258008b9de6615538cc9600000869de645551f140086a0e7790b324476001de6610b1f047035800869de6610b3748b6001de661554d4c9035800869de661554609960021a779985550b21580086998554ef3242060021a779cf4e90b1f1800869985551132419600236869de661554ad800869985fd553242060021a7799842cd511d800869de6611f42c926
  | 6, 1, 7 => 0x21a7e9de6455532580090e3674d98554c960021a779985550b305800869de6614842c9960021a77998554e414d800869de6617d42c9960021a77991554c90d98008a5de6610b2f44760021a7799855492141800869de6615548c9960021a779553bcc90d5800869f16610b2cc4760021a7799842cdd265800899de6615542c9760021a7797f554c90d5800869de73d3a3ccc96
  | 6, 1, 8 => 0x21a779cf4e90b26580086998604dd3242060021a779985550b295800869de6615d42c7c60021a6611f42cc9081800869de660e43244760021a845de64555325800869de554e43243360021a779983245911d8007799842cd711c0d60021a779984e90b2c1800869de6615542cd060021a779b564555325800869de661553246760023b869de660e426580087dde66155324046
  | 6, 1, 9 => 0x21a77981374c90d58007798c554e43240d60023677998404c911d800869de47d0b324356001de6615532461035800869d86615542cc9600000869de645552654008a1de6615542cbd60021a779985690b32580077998555362480d60023677998554c91958007799842c9911c0d60021a779985390b26580086998554f63241360021a84586554c91858008ee1a77991554c96
  | 6, 1, 10 => 0x21a7799842cfb265800869de6fd55390c960021a661553907c081a3486a0777998554c970021a779985650b265800869ef7799842c4760021a7799842cd7265800779985550b2980d60021a779984f8e432580086a007799842c9960021a845955550b3258008ee2e77998554c96869de6615542c99095c008ba1a779985547c600236869de65955325800869de66191324476
  | 6, 1, 11 => 0x21a779b7554ef2a9800869de554e41f03560021a83d98554e4325800869de73198390c960021a554c918435081800869de6610b1f04760021a77998554ff3258008da1a645553242060021a77998555353258008f61a77991554c9600229779b26615542d80086a046610b324206001de661554ad0b0358008b1de6615542cc968da1a77998554c90f5c00869de6515542cc96
  | 6, 1, 12 => 0x88a1a779985550b325c00869de6613e42c7c68ba1a77998554e4265c008d21a77998554c960021a77998604c91bd800869de6610b35c4760021a7e198554c9081800869de705553246d60022e869de66155265800869de661554707c6001de6615542c9b035800869de705554ace460021a779983ccc911d800869de6fd91554c968ae1a77998554f6325c0086a047790b324356
  | 6, 1, 13 => 0x229869de64555325800869de6610b2e44760021a7f1de66155325800869de6616742c9960021a779985551e391800869de645554d8c960023686a1161955325800869de6610b22c4768ca1a77998554dd325c0086998554e42642060023b7799842cc9125800869de67d553246160021a83dde554e4325800869f16615542c8460021a7799842c99101800869de6610b324426
  | 6, 1, 14 => 0x21a7799857099185800869de7319842c7c60021a77998554c91858008da1a77992554c960021a779985550b2e1800869de661554d89260023677998554c9035800869de6610b2644760021a7d1de66155325800869f8779553243560023f779bf6315532580086a13779985550b60021a6615542cc5081800869de6613a2646160021a77998468c9101800869de661553c0c96
  | 6, 1, 15 => 0x21a7795542cc50d5800869de6615542ca668da1a77998554c9235e26869eb779985550b70021a7799857d0b325800869de661553246060021a779ab5550b2558008a9de6615542cc960021a6614242cc904580086a0f6615542c7c60021a779985c099185800869de554e42643560021a7799842c99045800869de63155390c960024382d985550b325800779985550b2f4066
  | 6, 2, 0 => 0x21a7e998554f61f1800869de6610b3044760021a779984f90b265800869de6458c554c960021a77991555393258008da1a554c90d42060021a779985550b1ed800869de66155458c960021a6fd98554c9081800869de660f63749960021a7799855472185800869de6c15542cc960021a779985552b42d80086a11778e43244760021a7c998554e4325800869de66155424c96
  | 6, 2, 1 => 0x21a83d985550b265800869de6615542c9b60024374d985550b325800869f177991554c960021a779cc6610b26580086a076610b2642060022e7799863155325800869de6fd553243560021a77991555013258008ee1a7799842cb060023f86a0f5550b32580077998554c90340460021a799de6615542d800869de6610b374a660021a779985550b2258006615532420034096
  | 6, 2, 2 => 0x21a779553246d16580090e1a8395542cc96002116195542cc903580086a075090b3243560021a779985d4e43258008da1a779984e89960021a81dde42c990d5800779983246111c0d60021a779985550b2c58008a5ee779985550b60022e77998555013258008fdde63155414c968fa1a779985550b265c0086998554fe3242060021a779cf4e8c91858007795532435034096
  | 6, 2, 3 => 0x21a779b366155185800869dc6615542cc9600000869de6611e42d400869de6614642c9960021a779984d4c911d80086998555053242060021a779965550b325800869de66155390a360021a825de66155325800869de6615542cd660021a779985dce43258008da1a779985c09960021a7e998554f6265800869de6615545cc9600236869de66155325800869de554fe324356
  | 6, 2, 4 => 0x21a6455542cc90818005550b324350800d60021a77955414c90d5800869de6617f5547c6001de6315542cc9005800869de6611f390c96869de6615542cc90f5c00779c1554e43240d60023b6614a42cc90818008da1a779985547260021a779984790b391800869de6618e554c9600236869de6d5985558007799842c990340a60021a779b363155391800779985290b324026
  | 6, 2, 5 => 0x869de6615542cc918dc00869de6615543cc96869de6610b37499185c00869de66155388c960021a7e998554c91a5a36869de661552647c70021a77998555242658008edde5290b32435600236869de66155319800869de661553240460021a7d998554e132580086a0e811de42cc960021a779985551b39180086998554c90800960021a77998554ef1f1800869985550b2cc156
  | 6, 2, 6 => 0x21a77998390da265800869de660c91844760021a811de660e4325800869985550b33c1760022e869de661554ad800869de661362484760021a77991615553258008d9de660c911c0d60023f6315542cc9081800869de6610b3244460023b869de6609918580077998554fb3240d600236869de73d3a325800869de554c90d40960021a6615542cb0081800869de66155488e46
  | 6, 2, 7 => 0x21a77998604dd1f1800869985552b3902060021a779985fd55265800875de6610b32446600243869de64555325800869de6611f42c7c68da1a77998554c9095c00869de5550b2c0356001de6613a42c99035800869de661554a10b60021a779985550b1f980086a116195542cc960021a779985551432580086a0e7e1de554c960021a7798c390c911d8008699855510324206
  | 6, 2, 8 => 0x869f16615542cb31f1c00869de661695550b60021a77955390c9075800869de661554a50b60021a779985e955325800869de6612b42c4760021a77998554c917980086998554c91b4206002436615542cc9089800779985c10b2640d60021a779925550b325800869de661253749960021a779984850b265800779985550b3240d60021a77998554ef265800869de6610b298476
  | 6, 2, 9 => 0x90e2e77998554e4325c008da1a779553243660021a811ef7799842d800869de660dd3243b60021a77998554e6325800869de6610b2640a600236869da66155325800869de6613e3246160021a7799842c9913d800871de5550b3243360021a779554ace40d580090e2e77998554c96001de66155460c903580087e1a6615532420600238869de645553258008da1a779b3661556
  | 6, 2, 10 => 0x236869de645551f1800869de7318c390c960021a77998554e4315800869de731983246160021a6615542cce08180090dd36610b3244760021a811de6610b1f180087e1a779553243560021a5550b32435081800869de6617d374c960021a7799855513325800869de70555390c960021a779553246d0d5800869985547c184206001de6615542c72035800869de6615542c576
  | 6, 2, 11 => 0x21a7f9985550b325800779cf4e90b3240d600237869de661553258008ee36869de6609960021a779b75552742d800869f87bdde6615560021a779c164555325800869de71d9842c996002398d9de66155325800869de661813749960021a83d8c554e4325800869de5547c1843560021a555183243508180086a0f661553246160021a7e9d766155325800869de6611f42c996
  | 6, 2, 12 => 0x21a7e1de661551f1800001de645553240d50021a6615542c9d081800869de66155480e460021a7799f5550b325a1a779985550b32486700236869de660c911d80090e1a84555390c960021a779984e90b22da2e869de66155384c970021a7799855519325800869de6ad3a42c9960021a779985553c42d800869de661553ecc968ba1a77998554da325c00869de661554d8bf6
  | 6, 2, 13 => 0x21a81d9842cc912d800869de661555110b60021a7799842ce026580086a047799842c9960021a77955390c90e1800869de6615c42c9960021a779985e0da325800869de73d0b3244f60021a779985550b325800869de6790b3244360021a779985c10b22d800869de6613a42c9960021a7795542cc9079800869de6f555390c960021a7799842cd611d8008699855499184206
  | 6, 2, 14 => 0x2367ddde66155325800869f566155390c9600236869de6613e325800779b36615542c0d60021a81d98508e4325800869de66155438c960021a779985551832580086a07779983909960021a779b75550b221800869de554991843560021a7799858d5542d8008fa3677998554c960021a77998554eb1f18008da1a779915549960021a779ba66155325800869de6617042c996
  | 6, 2, 15 => 0x21a7e1de66155265800869de6615542ca0600236869de73198325800869de6615542c2c60021a7799855523325800869f1755985550b60021a6dd5542caa081a1a779985550b35c7c70021a779983244701180086a0777991554c960021a7799842cc9049800869de645553240d60021a779985550b1c9800869de6612b478e460021a779b56615542d8008da1a661551f0206
  | 6, 3, 0 => 0x21a8458642cc911da1a805de661553ecc9700198554e432420035800869de661553245160021a779985550b319800779985547c0340960021a79598554c9171800869de554e43245960022e77998554c9035800869de661553c4c9600236869de5547c0d58008da1a83d98554c960021a779a65550b265800869de661553246660021a779bf661551f1800869de6615042c996
  | 6, 3, 1 => 0x21a779c9554e4325800869de661553f87c600000869de64555325400869de6615542ca460021a77998554fd3258008da1a661552642060023b77998528e4325800869de6618042c996001de6610b32447035800869de6610b3245460021a81d985090b1f1800869de6f15542cc960021a77955454c90d5a2686a077799842c9970023b7799842c99035800869de73d3a42cc96
  | 6, 3, 2 => 0x21a779c1390c911da23869de66155390c970021a7799842d0426580091a1a7799842c99600000869de6d59155561a779985551832425700236869de554990d5800869de6fd985549960021a779983ecc9265a2e86a0777998554c970021a77993554e4325800869de661553242e6869de6615542cc9095c0086a0377998554c960021a77991554e432580077955390c90d40d6
  | 6, 3, 3 => 0x1985550b1f020035800869de5550b3243660021a77998555051f180086a076614242cb960021a769985550b325800869de6617c42cc960021a7799d6610b325800869de6615d42cc96001de6613e42cc9035800869de66155390b060021a42cc911c3508180086a1677955390c96002367799155501325800869de6cd985550b6001de661552640d025800869de661554acef6
  | 6, 3, 4 => 0x8da1a77998554c91d1e36869de66155324797001de7319842cc9035800869de661553f89960022b869de6610b2658008a5985550b2f42060023b779985290b1f1800869de6610b22c7260021a779985550b1f5800869de6611f3246160021a81d985090b2658008d9de661554ccc960021a779984d91f2498008fdde63155390c960021a779c0554e432580086a0e5550b324206
  | 6, 3, 5 => 0x23b869de6610b2e5800869de6915542c7460021a6615532459081800869de6615542c5360021a779915554a3258008ee1a7799842c8b60021a77998604dd299800869de661193244760021a7799842c991c9800869de661551f00960021a779983ecc911d800869de6455542c7c60022e869de661553258007795542c7c0d40d60020f6615542cc9035800869de554e4324256
  | 6, 3, 6 => 0x21a77955324590d5800869de661554149960021a779985250b3258007e998554f63240d60021a7799855507325800869de6610b3244760021a779985550b349a21869de6615542cc978da1a79dde66155325c008ee1a7799842c9960021a77998554fc3258008a5de5550b2f43560021a66155390c9081800869de5550b2d03560021a7c55542cb30d5800869de6618b42c996
  | 6, 3, 7 => 0x21a7799842c7211d800869de66155470c960021a7bd985550b0818008edde6614a42c99600238869de661552fd80086d985550b3241f60021a77998554f32c18008da1a77998554c260021a66191554c9081800869de661183244760021a779985850b2658008d998555013242060021a77955390c90d58008fdde6315542c7c60021a811de660c91858006615542c990800d6
  | 6, 3, 8 => 0x236869de6611f325800869ef7795542c3560021a77991554c9081800869e07795542cc960021a779985550b2b980087e1a779985547c60021a6615542c7c081800869de645553243560021a779984f90b325800869de661551f06d600217779985550b3258008d9de555013243560021a7799862555325800869de661552640960021a779915550b2658007795542c990d40d6
  | 6, 3, 9 => 0x21a77998554c9169a34869de661553ecc970021a77998554c5185800869de5550b1f0356869eb77998554e4265c00869de645553249260021a83d985550b32580090e0474d9842cc960023f7798c5550b265800869de6615542c7360021a661553ccc9081800869de7319842cc960023b779985290b305800869de64555324b360021a77998554c9069800869985550b324326
  | 6, 3, 10 => 0x8ba1a779985550b265c00869de661552646d600236779985f955325800869985550b2e42060021a779cb66155325800869de66155498c960021a6615542c8b0818007799a5550b3240b60021a779553ccc90d5800869de6610b3249f60021a779554607c0d58000021a779913244750021a7795542ce8325800869de6615542cbc60021a779985550b2b5800869985550b35c206
  | 6, 3, 11 => 0x21a7795542c8b0d580090df874d98554c960021a779985551e42d800869de6dd55390aa60021a779985550b0a580087e1a77998554996869de661553ecc9185e34869de6615542cc970021a6615542c99081800869de5550b35c356001de661553bcc9035800869fa661553d8c960023686a0477998325800869de6610b2641b60021a77998554c91c5800779985fd553240d6
  | 6, 3, 12 => 0x21a7cdde6610b26580086a11554e43242060024374d985550b315800869de6615542cc860021a7795542c990d5800869de4e90b3242360021a779d166155325800869de661554a8c968ba1a845de554e4325e23779985550b3247870000086a0f554e4325400869de5550b2e43560022e86a1177955325800869de6611e390c960021a779b36610b11da3a869de66155390c97
  | 6, 3, 13 => 0x21a7799855524325800869de555183242d6001de6611f42cc90358008ba1a7799832447600225779985550b265800869de6615542cc76869de66155460c9185c00869985550b3042060021a7c9985550b3258008d61a77998554c960021a77955460990d5800869de554e43240e60021a81d98508c9185800869de6615542c1860021a81dde660991858008699842cdd264206
  | 6, 3, 14 => 0x21a779cc6cd9842d800869de6610b35c3f600236869de554c90d18008699855d0b3241b60021a779b466155325800869de5550b30435690e1a77998554e4265c0086998390c911c2060021a77998554c916d8008da1a77998554c56001de66155324930358008761a7799842c9960021a779b76611f42d800869de42cdd2643568da1a77998554c91f1c0077998604dd3240d6
  | 6, 3, 15 => 0x21a7795542caa09d800869de6617542cc960023b77998528c9185800811de6610b3240d60021a77998494dd325800869de661553bcc960021a839de554e432580077998554e41f00d60021a779985fd55325800869e9779985550b60021a778e4324470d580066155324610800d600229869de6613e42d800869de6613f42c9960021a83db36615542d800869de6613e4d90b6
  | 6, 4, 0 => 0x21a779985dd0b325800869de6615442cc9600231869de6615532580086998555353242068ee3686a0777998325c00869de6615542cc2600241869de645553258008fe0b7795542cc968ba1a779d666155325c00869de64555324616001de554c9184350358008a5de66155390bd6869de6615542cc9149c00869de63d55390c960021a7c598554e42cd8008d9de645553240d6
  | 6, 4, 1 => 0x1f877998554c9035800869de555353243560021a77998554b01858008b9de63155390c960021a839ef7795542d800869de689985550b60021a779985ad0b3258008da1a81d98508c96000008b9de63155325400869de6615542ca360023686a0777998265800869de5650b2643560021a77991554c92a98008699842c7c11c2060021a7a9985550b265800869de6610b2646f6
  | 6, 4, 2 => 0x21a779985551b42d8008699842cd711c2060021a839de5550b1f1800869de66181374c96001de6615539099035800869de66182554c960021a861de6610b3258008fdde631553246160021a7799847d0b3258008699c5550b3241d60021a7790b1f0470d5800869de6616042c7260021a83d9842cc911d80086a0d77998554c960021a7799855525239800869de6615542c986
  | 6, 4, 3 => 0x21a661554d8920818008d998554c90800d60021a6610b26447081800869de42cd711c3560021a77998554c91a9800869fa660f63244760021a7bdde661553918008ba1a7798c554c960021a779ab4e90b325800869de70998554c96001de66155378c9035800869f3661553d8c960021a7799855512325800779985550b3140d60021a779985550b2dd800869de66155324936
  | 6, 4, 4 => 0x21a7790b264470d5800869de66181538c96001de6fd98554c9035800869de6610b3689960021a6615542ca608180086a047799842cc960021a77998554c90d98008821a77998554c960023b8d9de6614a325800869de661553907c60021a77998570c9161800869de7319842cae60021a779985547c1658008698c554e43242060021a6615532461081800869de661554890b6
  | 6, 4, 5 => 0x21a77998554e435d800869de5550b2983568da23869de66155325c00869de661915547c60023677998555011f1800869de661552846160021a839de5550b265800869de6610b2643d60021a661554ad0b081a2b869de66155390c970021a77955324610d580086a0f7319842cc960021a779554d8920d58008da1a77991554c960021a779985552b1b58008d9de554c90d40d6
  | 6, 4, 6 => 0x21a77998555363bd800869de66176554c960021a77955458c90d5800869de661553908b60021a77991554c92fd800869de5552b42c3560021a779ab554e4265800869de65555390c960021a779985bd0b265800779985550d324096002076614242cc90358008da1a77998554b0600236869de6d59155580081dde6610b2640d60021a84586554fe3258008edde7299842cc96
  | 6, 4, 7 => 0x21a779985550b315800869de645553240468ba1a779985554d325c00869de75d91554c960021a7799855506325800869de661553e8c960021a77998554e4265800869de661552645960023f8d9de63155325800869de66155390b960021a779aa5550b265800869de6995542cc96001de661553f8c9035a438b9de6615542cc970021a7e1de66155325800869de6615542c166
  | 6, 4, 8 => 0x23686998554c9081800869de660ef3244760021a7795542cc90d18008d9de66155404996001de66155394c9035800869de6617f3244760021a77998554f31f180090dd35550b3243560021a779985550b351a1a77998555183247c70021a77998554ec2658008fe1a77991554c960021a77998554de325800869de64555324a96869de6615e5550b325c00869de661553acc96
  | 6, 4, 9 => 0x21a77998554f2325a4386a115550b390c970021a779bf66155325800869de661554747060021a77998554c9189800869de661554810b6869e5779985550b265c00869de66155390c160021a7799856d55325800869e177955390c9600229779985550b2058008da1a7799853cc960021a78dde6610b265800869de660e43749960021a779986455526580077998555053240d6
  | 6, 4, 10 => 0x21a779c85550b325800869de64555508c960021a779984f8ef32580086a077799842c8b6001de661553240d025800869de661554ac8f60021a77998554ee325800779915550b3240d68da1a77998554c91fdc00869de6dd552a8616001de6610b3249c03580086a07661423ecc960021a7795545cc90d58008da1a779553243560021a77991554dd32580086a07779983ec996
  | 6, 4, 11 => 0x21a779984ad1e42d8008a5de661554d4bd60021a77998554fe32580086a11779553907c60021a7799842cc9071800869de645553247c6001de6615542cb0035800869f56615542cc960021a6615532420011a3b869de6615542cd770021a81d985090b325800869de661553cc9960021a81dde6610b265800869e15550b3243160021a77998554e9325800869de66155400c96
  | 6, 4, 12 => 0x21a779983907c11d80086a077799842cc168ba1a77998554dd325c00869de6615542cca60021a660c918447081800779985552b3900d60022c77998554e4325800869de73d91554c960021a7795532435011800869de6610b3242460021f77998554c917d8008f61a77998538c9600000869de660fb265400869de64555538c960021a791de66155325800869de66171554c96
  | 6, 4, 13 => 0x21a77991554c926580086955390c90801d60021a77955450c90d5800869de55518390c960021a778c9184470d5800869de66155428c968ba1a7799855542325e36869de66160554c9700236869de644c911d80087dde661553240d6001985550b32420035800869de66155414c960021a77998554f4325800869865550b3240e6001de661553246d035800869de66155394c96
  | 6, 4, 14 => 0x21a779985546d15d800869de69555390c960021a7795542cc9041800869de66178374c960021a845de554e426580086a0e779553246160023b779985290b325800779985547c1840d6
  | 7, 0, 0 => 0x21a6615542cc90800d700223869de6615542cc970021a779d3661553246170021a779985090b3244770021a7c5de66155390c9700000869de661553240960021a779985550b324497869de6615542cc92cc7c80021a779b76615532461700000869de6455542cc96000007795542cc90d40d600236869de66155324bd70021a779985553e42cc970021a7799855501390c97001de6615542cf63240d700229869de6615542c7c7
  | 7, 0, 1 => 0x21a7795542cc90d40d70021a779985550b3244670021a779985550b2649770021a779986055542ca670021a779986315542c7c7000008fdde6315542cc960021a779985551d42c7c70023b869de6614a42cc970021a779985550b3245670021a7799842cc91f047700000869de6615542cb068da1a779985550b3246180021a77998605553246170021a779985550b1f07870021a779cc6615542cc970021a81d985550b324207
  | 7, 0, 2 => 0x21a779985550b3244570022e869de6615542cc9700000869de661553246d60021a7c5de6615542c7c700236869de66170554c970021a7799842cd73244770021a779985553442cc970021a779985550b4047c700000869de661554ace4600229869de6615542c9970021a7795542cc90d42a70021a779cf6610b32447700236869de661554e8c970021a779985553642c9970021a779986195542cc970021a81dde5550b324357
  | 7, 0, 3 => 0x21a779985554c42cc970021a779985550b3d8c970021a779986315542c99700236869de6dd98554c9700000869de661551f06160021a77998555363249270021a7799842cc9264477001de6615542cc90340a70023f869de6315542cc970021a6615542ce43242070021a779985554642cc970000087e1a77998554c960021a77998554e43246d700000869985550b32420600243779d36615542cc970021a795de66155324617
  | 7, 0, 4 => 0x21a779985550b32495700000869de555183243560021a7e9de661553246170021a779985550b3242370021a779985550b324a670021a7795542ce432435700227869de6615542cc9700236869de74d98554c970021a7a1de6615542cc970021a779af6615542cc97001de6615542cc92f40d70021a6615542cc9080197001de669985550b3240d7869de661705550b3243d800000869de5550b3243560021a779986295542cc97
  | 7, 0, 5 => 0x869de661552646160021a77998554e4368c97869de661555090b3246180021a779985553042cc970021a779985550b3d4c9700243869de66155390c970023b869de661553246170021a779d56615542cc970021a7c5de6615542c9970021a845de66155324617869de6615542cdd3246180021a7799842cc911c40700236869de66181554c970021a779985552b42cc970021a779985550b33cc970021a779985550b404997
  | 7, 0, 6 => 0x21a779985550b3240a7000008da1a779985547c60021a779985550b3244f70021a779985815542cc970021a77998554e43248f70021a779555290b3243570021a779985550b324bb7001de661705550b3240d70021a779985552142cc970021a779986115542cc970021a845986195542cc97869de6615542cc91f06180021a7adde6615542c997001de661554e90b3240d70021a77998554e4384c970021a661555290b324207
  | 7, 0, 7 => 0x21a779985551f42cc970021a6615542cc90d4207001de74d985550b3240d700236869fa77998554c970023a869de6615542cc970021a779c166155390c970021a779985550b324bd70021a7799a6615542cc970021a7e9985550b3d8c970021a779985550b324a87001de6dd985550b3240d700243869de6615542c7c700000869de6dd5542caa60021a845de6195542cc9700244869de6615542cc970021a779985550b324767
  | 7, 0, 8 => 0x8da1a779985549960021a6615542cc924820700229869de661553246170021a77998555363246170023b8da1a77998554c970021a779986190b3244770021a6615542cc92cc2070021a7799c6615542cc970000077998554e43240d60021a779985555242cc970021a7799842cc911c4670021a779c76615542cc970021a779b16615542cc97001de661815550b3240d70023686a1177998554c970021a7799860555374c97
  | 7, 0, 9 => 0x21a779a16615542cc970021a811de6615542cc970021a779985715542cc970021a779ab6615542cc970021b869de6615542cc9700243869de6615542c997000008699842cc911c2068da1a779985550b3247c80021a779985e55542cc970021a7795542cc92cc3570021a779985553a42cc970021a7799842cc911c4570021a779d96615542cc970021a82dde6615542cc970021a7795542cc90d42070021a865de6615542cc97
  | 7, 0, 10 => 0x21a779985fd5542cc970000086a0e7795542cc9600000779985550b1f00d60021a779986315532461700000869de42cc911c3560021a7799842cf63244770021a7799860d5542cc970021a81dde66155390c970023d8da1a77998554c970021a77998554e43240d70021a779985552542cc970021a779985550b3249070021a779985c15542cc970021a779c16615542c7c70021a779985550b380c970021a7795542cc9248357
  | 7, 0, 11 => 0x21a779985550b26496700211779985550b3240d70021a779985550b3e4c9700000869de661553245960021a7799e6615542cc970021a779b86615542cc970021a779985550b3247070021a7c5de66155324617001fa779985550b3240d70021a779d36615542cc970021a779985555042cc97000008a5de6615542cbd60021a779985550132461700000869f16615542cb360021a779985550b3bcc970021a779b76615542cc97
  | 7, 0, 12 => 0x8d9de66155404c960021a779be6615542cc9700229869de6615542cbd700000779985550b2640d60021a779986015542cc970021a779cf6613a42cc970021a7d9de66155390c970021a81dde6615542c7c70023b779985550b3240d7002368a61a77998554c970021a779985550b1f00d70021a779985552742cc9700236869de661554d8c9700000869de66155390c960021a779c16615542c9970021a779986055542cc97
  | 7, 0, 13 => 0x226869de6615542cc970021a6615542cc91842070021a81dde6615542cb970021a7795542cc90d42f70021a7799842cc92f44770021a779984e90b32499700236869de6618c554c970021a779985550b3248870021a779985550b410c9700246869de6615542cc970021a795de6615542cc970021a6615542cc90801f700000869ef779985550b60021a779985550b38cc9700000869de66191554c960021a779986050b374c97
  | 7, 0, 14 => 0x236869de6455542cc9700000869de661553ccc9600236869f177998554c970022b869de6615542cc970021a6615542cc92a82070021a779985554a390c9700236869de66155404c970021a81d985554242cc970021a779985550b3907c70021a779985c10b3249970021a81dde6615542c9970021a779986215542cc970021a779985550b2640d70021a779985550b3245070021f869de6615532461700000869de6615542c7c6
  | 7, 0, 15 => 0x869de6615542cb9600229779985550b3240d70023b869de6615542cc970021a779984e90b324477001de661554d90b3240d700000869de6615542c8b60021a7795542cc92a83570021a7799862d5542cc970021a779985550b420c970021a845de6615542cc9700000869de6615542cd760021a779985551142cc970021a779985550b3247270021a7795542cc9184357869de6615542cf63246180021a7e9de6615542cc97
  | 7, 1, 0 => 0x21a779b26615542cc970021a779985855542cc970021a779c36615542cc970021a779985550b3909970021a779985a95542cc970021a779985550b3243370021a779985550b3242270021a779985c10b32447700240869de6615542cc9700000869de6615542c99600229869de6dd985550b70023f869de66155414c970021a7e1de6615542cc9700243869de661553246170021a779985550b3240070021a779b7661554d90b7
  | 7, 1, 1 => 0x869de6615542cc1600236869985550b324207001de6618c5550b3240d70021a77998554e4324b370021a779b76610b32447700000869de6610b3749960021a779bb6615542cc970023d869de6615542cc970000086a1177955390c960021a77998554e43242070021a77998554e43243570021a779985550b3248e70021a779985550b3241770023b779985554a42cc970021a779985554a42c7c70021a819de6615542cc97
  | 7, 1, 2 => 0x1de6615542cc90340970021a7c1de6615542cc970021a779c166155324617001f1779985550b3240d700000869de660e432447600236869de5550b3243570021a779b36615542cc970021a779985554542cc970021a779985550b3240170021a779986050b3244770021a779bf6615542cc97869de6615542cc91f04780021a7799e6610b324477001de6615542d013240d70021a77998554e43249270021a779d36610b324477
  | 7, 1, 3 => 0x21a77998554c91845f70023f869985550b3242070021a779985550b3f8c970021a779985550b3241b70021a779985550b2cc7c70021a7795542cc90d4317002438da1a77998554c9700229869de6615542cc970021a779985550b1f02070021a779985553642cc970000077998554c91840d60021a779985550b3249770023b869de73d9842cc970021a779985550b1f03570021a779985554a42c9970021a779b76613e42cc97
  | 7, 1, 4 => 0x21a81dde661553246170021a6615542cdd3242070021a779985551d42cc970021a7cdde6615542cc970021a77998554c91840d70021a779985e15542cc970023f869de5550b32435700000869de6610b1f04760021a779985550b32478700000869de661554d4c9688e1a779985550b3247c80023b869de6610b3249970021a83dde6615542cc97002388da1a77998554c970021a779985550b344c970021a779985550b2487c7
  | 7, 1, 5 => 0x236869de70598554c970021a7795542cdd3243570021a845de6610b32447700000869de6610b35c4760021a779985550b404c970021a779985550b2cc9970021a661555090b3242070021a779985550b3242d70021a779985550b2642070021a779cf6615542cb070021a7e9de661553d8c970021a7e9de6610b3244770021a779985550b414c9700247869de6615542cc970021a779985550b2643570021a779986315542cc97
  | 7, 1, 6 => 0x21a779985553f42cc9700000869de661554d89260021a779a46615542c7c7000008d9de661553240d600000869de6610b2644760021a785de5550b3243570021a779555090b3243570021a6615542cc91f02070023b869de6610b3244770021a779985550b3240970021a779985550b2649270021a779985a15542cc970021a7c5de6615542cc970021a7b9de6615542cc970021d869de6615542cc970021a7b5de6615542cc97
  | 7, 1, 7 => 0x21a661575550b3242070021a779cf5550b3243570021a7f5de6615542cc9700000869de661554ad0b60021a77998554e4324aa70021a779985550b3243f700000869de6615542ca660021a7adde6615542cc970021a7795542cc91f035700243779985550b3240d70021a77998554e43246170021a73d985550b3242070021a851de6615542cc9700000869de63155390c960021a77998554c918459700000869de66155324616
  | 7, 1, 8 => 0x1de705985550b3240d70021a779985554a3246170021a779985550b1f06170021a7795542cc9264357001de661554350b3240d70021a779b36618c5550b70000090dd36615542cc960021f869de6615542cc970021a779b7661553bcc970021a779985550b3246d70023686a0777998554c970021a779595550b3243570021a6615542cc926420700236869de661553240d70021a779985550b3246f70021a779985552b42ce47
  | 7, 1, 9 => 0x21a779985550b368c9790e1a779985550b390c98869de6615542cc92f47c800243869de6615542cc9700243869d36615542cc970021a779985550b1f074700236869de66155390c970021a6615542cc911c207000008da1a77998554c960021a779554610b32435700229869de6610b32447700232869de6615542cc970021c869de6615542cc970021a779985550b2a87c70021a779984d90b3244770021a779985550b324917
  | 7, 1, 10 => 0x21a779985550b324ac70021a779985550b2a89970021a779ce6615542cc970021a77998554c91843570021a779985d15542cc9700236869de66191554c970021a79dde6615542c7c700228869de6615542cc970021a779986310b3244770021a779985550b3243d700238869de6615542cc970021a779985550b26461700229869f1779985550b70021a779985550b384c970021a7795542cc911c3570021a779985552d42cc97
  | 7, 1, 11 => 0x21a77998554c92486170023f869de66155390c9700236869de6615542c7c70021a811de74d9842cc970021a7c5de6610b3244770021a779985550b3241d70021d869de6610b3244770021a77998554c92cc6170021a779985bd5542cc970021a779985550b3248f70021a7799842d0132447700000869de661553240460021a779985550b324b270021a77998554c918420700207779985550b3240d70021a779985550b324657
  | 7, 1, 12 => 0x21a78dde6615542cc970021a779ca6615542cc970021a7e1de74d98554c970021a77998554e4374c970021a83d986315542cc9700000779985550b3240d60021a7799842cc911c3f70021a779cc6618c42cc970021a779985553242cc970000086a116195542cc960021a661865550b32420700000869de660c91844760021a779c16615542cc970021a779985550b32496700236869de66155528c970021a779985550d42cc97
  | 7, 1, 13 => 0x21a779bd6615542cc9700236869de6615532435700000869de70555390c960023f869de6615542c7c70024386a116615542cc9700236869de6615542c9970021a81dde661553ecc97001de6615542cc90340770021a7799855542390c970021a779985550b3245f70021a779985550b3248d70021a779865550b324357001df779985550b3240d70021a829de6615542cc970021a779985550b3244b7001de6615542ce43240d7
  | 7, 1, 14 => 0x21a779985550b3747c700236869de661553249270021a779cf66155390c970021a7795542cf63243570021a6615542ccf3242070021a779985553842cc970021a779985550b3242a700236869de66155324b370021a81dde6615542cc970021a779985550b3243870021a779985550b3240d700236869de661553242070021a77998554e43247c7000008695542cc90d42060021a779985550b3240670021a6615542cf6324207
  | 7, 1, 15 => 0x869de6617042c9960021a779985550b32459700000869de6615542cc960021a77998554e43249970021a81dde6614242cc9700243869de6610b3244770021a77998554d932461700000869de6613a42c9960023f869de6615542c9970021a779985554242c7c7000008da1a779983244760021a779985554142cc97001de661555290b3240d700000869de661553ecc96869de705985550b3242580021a779985550b2f4b37
  | 7, 2, 0 => 0x21a779985550b370c9700236779985550b404c970021a77998554c92a861700000869de6615542c7260021a779985550b3241970021a779cf6615542c7c70021a779985550b3749970021a779985550b3240770021a779d26615542cc970021a779db6615542cc9700000869de66155460c960021a77dde6615542cc970021a779985550b324c570021a779985550b3243a70021a7d9de6615542cc970021a779985550b390c97
  | 7, 2, 1 => 0x21a779b76615542cb370021a779c16610b3244770021a821de6615542cc970021a779985550b2647c7001de6615542cc92cc0d70021a77998554e4324477001de6615542cc90800d70021a7799864d5542cc9786a07805de6615542cc980021a779cf661553ccc970021a6615542cc92f42070021a779986455542cc97001de6615542cc90d40d70021a779985554242c9970021a779984d91f42cc970021a779c96615542cc97
  | 7, 2, 2 => 0x21a779b96615542cc970021a661554e90b3242070021a779985550b3ccc970021a78dde6610b324477000000021a77991554c95000007799842cc911c0d60021a779cf6615542c9970023f779986315542cc970021a81dde6610b3249970021a779c06615542cc970021a779985554a42cc9700000869de73d3a42cc960021a671985550b324207001de6615542cc92480d70021a859de6615542cc970021a7795542cc92f4357
  | 7, 2, 3 => 0x21a7799842cc911c0d700236869de66155324aa70021a845de661553f8c9700000869de6cd985550b60021a779554e90b324357002418da1a77998554c970021a779985550b40cc970021a779985550b1f047700236869de661553246170021a779985955542cc970021a661705550b3242070021a779985550b2648b70021a779985c95542cc970021b869985550b3242070021a779985550b3242570021a805de6615542cc97
  | 7, 2, 4 => 0x21a845de5550b390c970021a779985550b324b370021a779d06615542cc970021a7799855518324357000008ba1a77998554c968a61a779985550b3247c80021a779985550b3241570021a779985550b3242070021a74d985550b3242070021a779985550b35c4770021a7799861955390c970021a779985551a42cc970021a779985550b3243570021a6dd985550b3242070021a779705550b3243570021a81dde6610b324477
  | 7, 2, 5 => 0x21a779815550b3243570021a779985550b324b0700000869de6610b3244760021a779ac6615542cc97869de6615542cc91f07880023f869de6615532461700223869de6615542c7c7000008ee1a7799842c9960021a779d35550b3243570021a779985550b2644770021a779985550b3249270000086998554e43242060021a779b75550b3243570021a661815550b3242070022e869de66155390c978ee1a779985550b324478
  | 7, 2, 6 => 0x236869de66155324bf70021a779985553742cc97001de6615542cc92a80d70021a779985b15542cc9700000869985550b1f02060021a7799855542324617869f1779985550b3247c800000869de6613e42cc96001de6615542cc91840d70021a779985552b390c970021a77998554dd32461700239869de6615542cc970021a779986195542c7c700000869de554e43243560021a77998554f6390c970021a7799842ce4324477
  | 7, 2, 7 => 0x21a661554450b32420700236869de75d98554c970021a779985550b324a770023e869de6615542cc970021a779985290b3244770021a779985ed5542cc9700000869de5550b1f03560021a779985550b3d87c70000086a0f6615542cc960021a7e9985550b32420700000869de7319842cc960021a77998554c91f06170021a779985553542cc970021a779a46615542cc970021a779bf6618c554c970021a779b76615542caa7
  | 7, 2, 8 => 0x21a779985550b3242f70021a845de5550b32435700000869985550b26420600000869fa661553d8c960023b869985550b3242070021a7e9de5550b3243570021a7ddde6615542cc970023f8da1a77998554c970021a779985550b3240e70021a779cf661553246170021a779985550b3240270021a779985550b324b670021a845985550b32420786a07779985550b32461800236869de661553240470021a779986195542c997
  | 7, 2, 9 => 0x21a779985550b32461700000869de5550b2643560021a779985553642c9270021a779985550b3d899700236779985550b3240d70021a77998554c91845870021a77998554c91845c700236869de66155374c970021a77998554c92646170021a6615542cc90801770023b869de5550b3243570021a7e5de6615542cc970021a779985550b3241f70021a77998554e4324bd7001de6615542cc90340b70021a779985550b364c97
  | 7, 2, 10 => 0x236869de661553247c70021a7799842cc92cc4770021a779985815542c7c700224869de6615542cc970021a7799842cc911c2070021a779985550b324aa70021a839de6615542cc970021a779985550b264957869de6615542ce43246180021a779984690b3244770021a7799842cc911c35700236869de66155508c970021a7795542cc90d4337001de6615542ccc3240d700241869de6615542cc970021a7798c5550b390c97
  | 7, 2, 11 => 0x236869de73d98554c970021a839de74d5542cc9700243869de6615542cc570021a779985c155390c970021a77998554c91844770021a779985550b2f47c790e1a779985550b3247c8001de6615542cc90340c70021a779b75550b324aa700236869de66155538c970021a779985550b3247470021a7799842cc92484770021a779985550b1f07670021a779985553a390c970021a779985895542cc970021a7799863d5542cc97
  | 7, 2, 12 => 0x21a779d366155390c9700236869de661553249970021a779985b95542cc970021a779554d90b3243570021a779985550b3240b70021a779b766155390c9700000869de661553bcc960021a6615542cc90801b70021a779985553342cc9700000869de6617f554c960021a79dde6615542cc9700229869985550b3242070021a7c5de6615542cb370021a661554d90b3242070023f779985550b3240d70021a779985550b324697
  | 7, 2, 13 => 0x2458da1a77998554c970021a77998554c91845670021a779985550b324437001de661555090b3240d70021a7795542cd13243570021a6618c5550b3242070021a779985c15542c7c70021a779985550b3241370021a779985550b330c970021a7799860555390c970023c869de6615542cc970021a779985550b2f499700236869de6615542cc97001de6615542cdd3240d70021a779985553a42c7c700229869de5550b324357
  | 7, 2, 14 => 0x21a7c5985550b324b370021a779985fd55528c970021a779985550b3240c700236869de661553244770021a779b76615542c7c7869de6615542cc91843580021a7c5985550b3242070021a77998619553246170021a7798c5550b324357001de6615542cc91f00d70021a779985550b3243170021a7bdde74d985550b70021a6615542d013242070021a779985550b324bf700000869de66181374c9600000869de6611f42cc96
  | 7, 2, 15 => 0x21a779985552e42cc970023f869de6615542cc970000086998554c91842060021a779ab6615542c9970021a779986555542cc97001de73d985550b3240d70021a779985550b1f07070021a7795542d013243570021a779985550b3248470021a779985553a42c9970021a779985550b3240470021a779d76615542cc970021a779d36615542c7c70021a77998554e438cc9700229779985550b324bd70021a7795542cc90d42d7
  | 7, 3, 0 => 0x21a779985550b3243b70021a7e9de66155390c97001de6615542cc92640d700000869de554c91843560021a77998554f63246170021a7799842cc9184477001de661565550b3240d70021a779985550b324277000008da1a77991554c960000086a047799842cc960021a779985552542c99700000869de661553907c60021a779985c15542c9970021a779986055542c7c70021a779985550b3248170021a7c5de5550b324357
  | 7, 3, 1 => 0x869de661553909960021a779986055542c9970021a7799855535324bd700000869f877998554c960023b869de66155390c970021a779985f95542cc970021a785de6615542cc970021a7bdde6615542cc970021a779985554242cc970021a779d36615542c9970021a779985554842cc970021a845de66155390c970021a779985f55542cc970021a7799842cc92a84770021a779b76615542c9970021a779985550b374c97
  | 7, 3, 2 => 0x21a779985655542cc970021a779985550b35cc970021a845de6615542c7c70021a801de6615542cc970021a779985550b1f0727000008da1a661553242060021a779cf6615542cc970021a7e9de6615542c7c7001de6615542cc911c0d70021a779985554e42cc9700000869de6615542cc560021a779cf5553a42cc970021a779985550b3247c70021a779c15550b390c9700236869de66186554c970021a779985550b36cc97
  | 7, 3, 3 => 0x242869de6615542cc970021a77998554c92f461700226869de6615542c9970000077998554c90340960021a779985595542cc970021a7799855d5542cc970021a779985550b324b97000008da1a7795532435600236869de661553d8c9700236869de6610b3244770021a779985550b3248b700000869de6fd98554c960023b869de6615542c7c70021a779985550b3ecc970021c869de5550b32435700243869985550b324207
  | 7, 3, 4 => 0x869de661553f8c960021a6615542cc90801d70021a779985551842cc970021a7799855536390c970021a7e9de6615542c9970023f86a117795542cc970000086a076614242cc96869de661555290b3247c80000086a077799842c9960021a779985550b324c370021a779985550b3245870021a779985550b3245c70021a7799842cc911c43700243869de5550b3243570023b86a077799842cc970021a779985550b324997
  | 7, 3, 5 => 0x23f869de6610b3244770021a779c46615542cc970021a779985553a3246170021a705985550b3242070021a7799859d5542cc970023b869de6615542c997001de661865550b3240d70021a77998554c90340970021a779985550b324c170021a779985550b32440700245869de6615542cc970021a779a56615542cc970021a7799842cdd3249970021a845de6615542c9970021a779985b55542cc9700229869de66155390c97
  | 7, 3, 6 => 0x21a7799842cdd3244770021a779985553642c7c7000008edde6614a42cc96869de6615542cc91f03580021a779985550b2648e70021a7799863155390c970021a779c15550b324357000006615542cc90800d600000869de66155414c960021a779985c1553246170021a779985550b3241170021a779985e155390c970021a779a1661553246170021a77998571553246170021a779b66615542cc970021a779985550b324477
  | 7, 3, 7 => 0x21a77998554f6374c970023b869de6615542cc17
  | 8, 0, 0 => 0x21a779985550b265a3b869de6615542cc9786a11779985550b325e1a7e9de6615542cc970021a779985550b1f1800869de66155390c96869de661815550b325e1a779d36615542cc97869de6dd985550b325e1a779985c15542cc97869de661554e90b325e1a779985550b324bd70021a7795542cc90d5a1a779985550b3d8c970021a6615542cc9081a1a779986195542cc97
  | 8, 0, 1 => 0x869de6615542cc90d5e1a779985554a42cc97869de6615542ce4325c00869de6615542cc9686a07779985550b325e1a779985550b3240d7001de6615542cc9035a1a779c16615542cc9790e1a779985550b325c008da1a77998554c960021a77998554c9185a1a7c5de6615542cc97869de6615542d01325e1a779986315542cc978a61a779985550b325e1a779985553642cc97
  | 8, 0, 2 => 0x869de6615542cc911de1a779985550b324997869de73d985550b325e1a779985550b3247c7869de661555090b325e1a779985550b374c978fe1a779985550b325e36869de6615542cc97869de6615542cc92a9e1a779985550b3246170021a7799842cc911da1a779985550b324927869de6615542cc92cde1a779985550b324207
  | 9, 0, 0 => 0x869de6615542cc96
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
  | 0, 0 => 0x1c073738bb0000e3f8c8c7440000ffffffc0ff0000ff183fc0c30000ff0007c0c000001f07f83fc0000000fff8003f0000000007ffff
  | 0, 1 => 0xffff000007ffffffff000000003f0000ffffffffff0000fffff800000000ff0007ffc00000e0f807c03f000000e7c03f3c00000000003f00
  | 0, 2 => 0x39c00000738bbfc63e3f8c8c744fc63000000c7441c1fff183fc0c31c1f000007c0c303ff1f07f83fc003ff0000003fc0ffff00fff8003f
  | 0, 3 => 0xffff00000000000000ff0007ffc00000000007ffc0fc00e0f807c03ffc00000007c03fe3e000e7c03f3ce3e00000003f3c039c1c073738bb
  | 0, 4 => 0xfc6300f8c800041c1fff183fc0c31c1f001838000303ff1f07f83fc003ff0007f80000fffffffffffffffffffffff80000ffff000007ffff
  | 0, 5 => 0xfc0000f800003fe3e000e7c03f3ce3e000e7c0003c039c1c073738bb039c1c073700bb039c000730003bfc63e3f8c8c744fc63e3f8c8c044
  | 0, 6 => 0xffffff0007ffc0ffffffffffc0ffffff00fff8003fffff00e7c0003cffff00000000000000fffff80000000000fff80000fc00e0f807c03f
  | 0, 7 => 0x39c1c07303880fc630300c8c74400630300c80740001fff183fc0c3001f1f003800c0ffff00ffffffff000000ffffffc0ffffffffffffff
  | 0, 8 => 0x3ff1f07f83fc003ff000000000000001f07f80000039c1f07303fc000001f00003fc003fc1c07f03f8003e000e7c03f3c03e00007c03f00
  | 0, 9 => 0xffff1ffff83ffffc001ff8003ffffffffffff8ffc4ffff1ffff83fc4ffff1f07fffffffc001f07ffc03f03ffffffffffff03ffe0f807c03f
  | 0, 10 => 0x39c1c073700bb001c1c00370083fffffffff8ffc41fffff1ff8ffc0fc63e3f8c8c0441c1fe31838c0431c03ff183fc0c31c03e31808c040
  | 0, 11 => 0x1c1f00000000000000ff183fc0c01c00ff183fc0030000ff183800001c00ff1807c0c3001cff0037c0c30000ff0007c0c01c00e01807c003
  | 0, 12 => 0x1fffff183fffc3ffffff183fc0ff1c1fffffffffff1c1f00e7c03f3c1c1ffff8ffc7c71c1fffffffc0ff1c1fff183fc0c31c1fff0007c0c0
  | 0, 13 => 0x1fffff1fffffc31fe0e01fc7ff03ffffffffffc0ffe3e0ffe7c7c0fcfc7ffff8ffc0c71fffff1fffc0c3ffffff183fffffe3e0ff18383f3c
  | 0, 14 => 0xfc00e3f8c8c0040000e3f8c80000fc00e3f800c7440000e30000c740fc60e0f8c0c704fc00e0f800c004e06000e7c03f3ce06000e0c00704
  | 0, 15 => 0xfc63fff8ffc7c7fc63fffff8ffc4fc63e3f8cffffffc63e3f8c8c744fc63e3f8c80000fc63e0f800c004fc6300e0c00704fc630000000000
  | 1, 0 => 0x39ce30730c77bfc7fe3f8f8c747ffffe3fff8c744ffffe3f8cfffff039ce3f8cf38bbffffe3f8c8ffc4fc63fffffffffffc631c073738bb
  | 1, 1 => 0x380000000000000038fc7ffff8ffc7c7e07c1ce0f70787fffffffff8ffc4ff9cfcff30f884fc7ffff8f8c7c4ffffe3fff8c77f
  | 1, 2 => 0x700001f83e31f08f878038000e7c03f3c038000070038380380000000000000000007000000
  | 1, 3 => 0xfc00000007c03f0000000007c03b039c00000738bb0000e0f807c03f00001c073738bb0000000007c03f0000000007003b00000000000000
  | 1, 4 => 0x1c000000000380000707383b0380000007003b0000000707003b0000000007383b00630300cf077b001c1c003700bb039c000737003b
  | 1, 5 => 0x7383b0000000007003b00001c0007003b03801c070738b8fc631cf8cf388400001c000738800000000000380000000000000000
  | 1, 6 => 0x7003b03801c07303838fc631c0730c744039c1c0730003b00001c073000000000000000000003801c070738bb00001c000738bb
  | 1, 7 => 0x39c0007003838039ce3f8c8c744039c000000000000001c073738bb00001c0737388003801c0737383b00001c0737003b00001c07300000
  | 1, 8 => 0x39c1c0737003b039c1c07303838039c1c07300000039c1c000738bb039c1c00073880039c000707383b039c000007003b039c0000000000
  | 1, 9 => 0xffff1c0737ffff039c1c0737fffb03ff1c07373ffb039cffffffffff039c1f07ff3ffb039c1c0737ffff039c1c073738bb039c1c07373880
  | 1, 10 => 0x3ff1f07ff3ffb03ff1c073738bb039c1f07ff38bb039c1f07373ffb03fc1c07f73fbb039f1f073f38fbffff1cffff38bf03ff1c07ff38bb
  | 1, 11 => 0xe01f1fe03800fce00000e7c03f3ce00000e000003ce0000000000000000000e0000000000000000000001f9fff1f3ff8fb1f9fff183fc0c3
  | 1, 12 => 0x3f00e3e00000003f3c000000e7c03f3c00000000003f00000000000000000000000000000000000000000000e38000e700383c
  | 1, 13 => 0x3800007003f3803800000003f0000000007003f0000000000003f38e06000e0c03f041c1f0018383f0303e00007c03f000000000007ffc0
  | 1, 14 => 0xe7c03f3c000000e7c0000000000000000000e38000e7003f3ce00000e0003f3ce0000000003f00000000e0003f00e00000e000003c
  | 1, 15 => 0x38000e7c03f38000000e7c03f0000000000003f00e38000e7c0383ce00000e7c0003c000000e7c00000038000e7c038381c1f00e7c7c0c3
  | 2, 0 => 0xe3e000e0003f3ce3e00007003f38e3e00000003f00e3e000e000003ce3e00007003838e3e0ff183fc0c3e3e00000000000e00000e7c03f3c
  | 2, 1 => 0xe3ff00e7c03ffcffff00e7c03f3fe3e0ffffffffffe3e000fff83f3fe3e000e7c03f3ce3e000e7c03f00e3e000e7c0003ce3e000e7c00000
  | 2, 2 => 0xffff00e7c03f3ce3e000fff83f3cffe000ffc03f3fe3fc00e7f03f3fffe300ffc83f3ce3ff00e7f83f3cffff00e7c7ffffffff00e7c03f3c
  | 2, 3 => 0xe00000e007003f0000000007003bffe3e3ffc8ff7cffe300e7c03f3cfc63e3f8c8ff44e3ff1fe7f83ffce3ff00e7c03f3cffff00fff83f3f
  | 2, 4 => 0x1c00073f8000000000003f00e3e000e7c73f3fe3e000e7c03f3ce3e000e7c03f3c00000000073f3be39c1ce73738bf039c1c073738bb
  | 2, 5 => 0x39c1c073738bb00001ce7f00000e3e01ce7c73fbce3e000e7c03f3c039c1c07373fbb039c0000003f00039c1c073738bb039c1c073738bb
  | 2, 6 => 0xe000000000e3fc1ce7f73fbfe3fc00e7c03f3ce3fc1c073738bbe3fc0000000000e3e01ce7f03f3ce3e000e7c03f3c039c1ce7f738bb
  | 2, 7 => 0xe000e0e007c03c0000e00007c03b0000000007003b0000000007003b03ffe007ffc0000000e00007c0000000000000000000000000000000
  | 2, 8 => 0xe000e0f807003fe000e0f800003c0000e0f807003b0000000007003b03ffe0f8003fc00000e0f800000000000000000000e000e0e007c03f
  | 2, 9 => 0xfc0000e007003ffc0000e000003cfc000000000000fc00000007003bfc001f07f83fc0fc0000000000000000e0f807c03b0000e0f807c000
  | 2, 10 => 0xffffe0f807fffffc00fffffffffffc00e0f807c03ffc00e0f807c000fc00e0f800003cfc00e0f8000000fc00e00007c03bfc00e00007c000
  | 2, 11 => 0xfc63e0f807c03ffc63e3f8c8c744fc00e3f8cfc03ffc1ffff83fc0fffc1fff183fc0c3fc03e3f80fc07fffffe0ffffc03ffc63e0f8cfc03f
  | 2, 12 => 0xfc00fcf807f8bffc00e0f807c03f039cfc0737f8bb039c1c073738bb039c1c073738bb0000fc0007f880ff80e0ff07f83ffc63e3f8cfc77f
  | 2, 13 => 0xff9ce0f807c03fff9c1c073738bbff9c0000000000fc00fcff37c03ffc00e0f807c03f039cfcff3738bb039c1c073738bb0000fcff300000
  | 2, 14 => 0xfc00e0f807c03ffc000000003f00fc00e0f807c03fe3e0e0e7c7ff3ce3e000e7c03f3c0000e00007ff0000000000003f00ff9cfcff37f8bf
  | 2, 15 => 0xffe000e7c03f3cffe00000000000fc00e0ffc7c03ffc00e0f807c03fe3e0e0ffc03f3ce3e000e7c03f3c0000e0ffc00000fc00e0f807ff3f
  | 3, 0 => 0xffffff0000003f0000ff000000000000000000000000000000000000fffcfcfff7ffbffffc00e7c03f3cffe0e0ffc7ff3fffe0e0f807c03f
  | 3, 1 => 0x1c000738800000ff0007c0c0000000fff8003f000000000000000000ff0007c0000000ff00003f0000000000003f000000ff00073880
  | 3, 2 => 0xff0007c0000000ff00003f000000ff000000000000e00007ff000000e00007c00000001c00073f8000000000003f0000000000000000
  | 3, 3 => 0xff183fffc003ffff07ffffc003ff1f07f83fc0ffffff0007ffffffff000007ffff0000ffffffffff0000ff183fffc30000ff0007ffc0
  | 3, 4 => 0x7003b0000ff0007ffc00380ff0707fff8fc63fff8cfffc4fc63e3f8c8ff44fc63e3f8c8c7441c1fff183fffc31c1fff183fc0c3
  | 3, 5 => 0x39cff073738bb039c1c073738bb039c1c073738bb0000ff073000000000ff0007fffb0000ff0007ffc000000000073f3b0000000007003b
  | 3, 6 => 0x39cff0737fffb039cff0007ffc0039c1c07373fbb039c0007003f38039c1c073738bb039c00000000000000ff0737ffc00000ff0007ffc0
  | 3, 7 => 0xe3e000e7c03f3ce3e000000000000000ffe7c7ffc00000ff0007ffc0e3e0ffe7c03f3ce3e000e7c03f3c0000ffe7c00000e000ffe007fffc
  | 3, 8 => 0xfc00fff807c03ffc00e0f807c03ffc00e0f807c03f0000fff8000000e3fcffe7f7ffffe3fc00e7c03f3ce3e0ffe7c7fffce3e0ff0007ffc0
  | 3, 9 => 0xfc00fff807fffffc00ff0007ffc0fc00e0f807ff3ffc00e0f807c03ffc0000e0003f3cfc0000000000000000fff807ffc00000ff0007ffc0
  | 3, 10 => 0xe7c000000000000000000000001c073000000000000007ffff00000000000000ffe0ffffc7ffffffe000e7c03f3cff9cffff37ffff
  | 3, 11 => 0xffffffffff0000fffff800000000fff80000000000ff073000000000ff000000000000e0ffc000000000e0f800000000001ce7f00000
  | 3, 12 => 0xfc63fffff8c744fc63e3f8c8c7441c1fffffffc0c31c1fff183fc0c303fffffff83fc003ff1f07f83fc0fffffffff8003fffff00fff8003f
  | 3, 13 => 0x39c1c073738bb039c00000000000000ffffff38800000fffff800000000ffffff003b0000fffff800000000000007003b0380fffff83838
  | 3, 14 => 0xe3e000000000000000fffff83f000000fffff8000000000000003f00e000fffff8003c0000fffff80000039cffffff38bb039cfffff80000
  | 3, 15 => 0xfffff800000000fffff80000e3fcffffff3fbfe3fc00e7c03f3c0000ffffff003be3e0fffff83f3ce3e0fffff80000e3e000e7c03f3c
  | 4, 0 => 0xfc00ffffffc03ffc00fffff80000fc00e0f807c03ffc00e0f807c03ffc0000e7c0003cfc000000000000fc0000000000000000ffffffc000
  | 4, 1 => 0xfffff800000000ff0007ffc0000000e7c03f0000000000003f0000000000000000ffe0ffffffff3fffe000e7c03f3cff9cfffffff8bf
  | 4, 2 => 0xfc000000000000e3e0fffffffffce3e000e7c03f3c039cfffffffffb039c1c073738bb039c00000000000000ffffffffc00000fffff83f00
  | 4, 3 => 0xffffff183fc0c3ffffff0007c0c0ffff1f07f83fc0ffff00fff8003fffff000007ffffffff0000000000fc00fffffffffffc00e0f807c03f
  | 4, 4 => 0xffff1c00073880ffff000007003bffff0000000000ffff0007003838ffffe3f8c8c744ffffe30000c740ffff00e0c00704ffffffffffc0ff
  | 4, 5 => 0xffff0007003f38ffff0000003f00ffff0000000000ffff0000000000ffff00e000003cffff0000000000ffff1c073738bbffff1c07300000
  | 4, 6 => 0xffff00fff83f3fffff00e7c03f3cffff00e7c03f00ffff00e7c0003cffff00e7c00000ffff00e7c00000ffff00e0003f3cffff00e000003c
  | 4, 7 => 0xffffff0007ffc0ffffff00000000ffffe0ffc7ff3ffffffcff37f8bfffffe0f807c03fffffe0f8000000ffffe00007c000ffff1ce7f73fbf
  | 4, 8 => 0xffffffffffffc0ffffffffffc03ffffffffff83f3cffffffffff38bbfffffffff80000fffffff807ffffffffffe7c7fffcffffff0737fffb
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2c2b1318190000414040430400002829120011000028081200010000280002000000000502401200000000291000110000000001490c
  | 0, 1 => 0x2484000001492e2484000000002200006d6b535b1d00006d6b52121100006d42435b0c0000686913491d00004563415b1c00004542415b0c
  | 0, 2 => 0x258c00000528aa4821414040c7444821000000c5440c0d28081680c30c0d00000480c2012905024036c0012900000024c024840029100033
  | 0, 3 => 0x6dad000004a4e249296d4247ffcc4929000005edcc6c84686917c93f6c84000005c92e61a04563417f3c61a00000016d2c258c2c2b1738bb
  | 0, 4 => 0x90420090880000141628183a00031416001838000302520506e8120002520004a800006dad6d6b57ffff6dad6d6b56b6f36dad000005edee
  | 0, 5 => 0xb48400b9100033a2c045e7c15b3ca2c000a580003026942c2f33183b2694282d3200332694002d300033904241d0c8430490420090880000
  | 0, 6 => 0xb6d66dd6eb5b2eb6d628bdba0033b6d600bdb80033b6d600b5a80032b6d60094a8002292526dfffa1211925200bdb80011b48468f913493f
  | 0, 7 => 0x318140620308048630300c8c74400630300c80640001b3a083a00c1001b12002800c0ffff00bdbdedffdb7b00bdbdedddb6d66dfffb5b3f
  | 0, 8 => 0x37b1706e836c0037b1204a824c002521706e81200033917066036c0012917024036c003781506e0368003604567c17f1c03600506c03600
  | 0, 9 => 0xb7ff17bff836f3b5ad17bb5036f3937b1796e836c0937b1796e836c06fff1706edffee6ed61706eddb2e037b7f6ffb7fdd037b7a6dbb6ddd
  | 0, 10 => 0x269c382d3600b3041c38083600839b7b9796e8b6c01b7b9716e8b6c0984382908880401c1782183880431803aa181a804118038210088040
  | 0, 11 => 0x1c1f92102c80c2181bba183e80c11c16ba183e80031012ba183a00011c0dba181680c30c1dba083680c30809ba000680c01c04a818168003
  | 0, 12 => 0x1d3fba183ea4c33c9fba183e80e31c1fff7b7fdbdf1c1fd7736ddbde1c1ffb587ec3c71c1fba393e80d31c1fba183e80c31c1fba102e80c2
  | 0, 13 => 0x1f7fbf1efeb6c31f64ad1ed6b603bedfbabdbe80f3aac9baa58680f09c5fba98be80c31e5fba1cbe80c37dbfba183fedef71b2ba183b6d2d
  | 0, 14 => 0xd842c3d0c8c3049042c3d0c80200d821c3d040c7444821c34040c744d860c1d0c0c704d800c0d000c104c06045e3c15f1cc06041c0c04704
  | 0, 15 => 0xd863ebd8dac745d863c7d2c8d744d863c3d0c9cf4cd863c3d0c8c744d863c3d0c88640d863c2d088c544d863c3d0c8c744d8638290888440
  | 1, 0 => 0x6eb5c36d70c777dc77c3d8f8c747da73c3d4e8c744fdefc3d0cdefeeb5cec3d0cd2aaad96bc3d0c8e7c4d863effbdbdf5dd863aebb9b9c59
  | 1, 1 => 0x100040201380820800021010838dc7ffbd8fec7c7c47c79c8f64787db7bd7d6e8f7c4db18d4d620f184d87bd3d0e8c7c4fef7c3fdf8c777
  | 1, 2 => 0x2484000004002200002829120011000028000708083b83863709b87823804567417b3c238004270138382380000400202002000427001010
  | 1, 3 => 0x6c84282917c93f6c84282917c93f258c28291728bb2484686917493f24842c2b17183b2484282917493f2484282917083b24842829160033
  | 1, 4 => 0x3c0202100027842c2f17383b2784282d17283b26842c2f17183b25842c2b17383b24e72b29df0e7b249c38293708bb2694282d37083b
  | 1, 5 => 0x258c3c2b1738bb258c38291728bb24843c2b17183b23883c270738b8914a3c928f388801083c020738880108140205388801081000042080
  | 1, 6 => 0x2694382d37083b23903c2f3338394a313c2f32d55526943c2f32103302103c2f32101102101004200000278c3c2f1738bb258c3c2b1738bb
  | 1, 7 => 0x279c14272538ba279c51446463a6279c10042420a2279c3c2f3738bb03183c2f37389927943c2f37383b26943c2f37183b26943c2f361033
  | 1, 8 => 0x279c3c2f3738bb279c3c2f3738bb279c3c2f3630b3279c3c2f3738bb279c3c062738aa279c3c2f3738bb279c382d3728bb279c382d3620b3
  | 1, 9 => 0x6fbd3c2f37fdff6fbd3c2f37fdff27bd3c2f373cfb279c7d6f777bbf279c3d2f773abb279c3c2f3779bf279c3c2f3738bb279c3c2f3738bb
  | 1, 10 => 0x27ff3f2fff3efb27ff3e2fbf3cfb27de3f2fff3abb27bd3f2f773efb27fc3d2ff73ebb279f3e2f3f38fbb7de3cbfbf38bb27de3c2fbf38bb
  | 1, 11 => 0xe09b52e12949fce08045e3415b3ce08040e101493ce0800080000020800040e10000104000404001490c3f9fbe3f3fb8fb3f9fba1c3ea0e3
  | 1, 12 => 0x4929454245ffcc61a04542417f2c41204563417f1c41204542417f0c4120000000240040004542415b0c00004542401200e38044e701793c
  | 1, 13 => 0x63a04567417f3c63a04546417f2c43204567417f1c61a04563417f3cc16045c2c17f0c5536455a797f0f43604546c17f0c4929454245ffcc
  | 1, 14 => 0x824045e7c15b1c824045e7c0121082400084800000e3a045e7417f3ce1a045e3417f3ce1a045c2417f2cc12045e3417f1ce08045e3415b3c
  | 1, 15 => 0xe3e045e7c17f3cc36045e7c17f1cc36045c6c17f0ce3c045e7c17b3ce2c045e7c15b3cc24045e7c15b1ca3c045e7c13a388e4d45e7c492d2
  | 2, 0 => 0xe3e045e7c17f3ce3e045e7c17f3ce3e045c6c17f2ce3e040e5816d3ce3e004a7813c38e3e0288c922421e3e00084802420e3e045e7c17f3c
  | 2, 1 => 0xe3e945e7c17ffce7e445e7c17f3ee3e06defd37f3de3e045efd17f3de3e045e7c17f3ce3e045e7c17f3ce3e045e7c17f3ce3e045e7c03630
  | 2, 2 => 0xf7f645f7e97f3ef3f245fff97f3df7e445ffd17f3fe7f445eff17f3ff3e245f7c97f3ce3f245e7e97f3cefed45e7c5fffeefed45e7c5fffe
  | 2, 3 => 0xe48468e917493f6484686917493ffbe3c7f7c9ff7cfbe3c7f7c9ff7cd963c7d2c9ff4ce3fb57e7e97ffce3fb57e7e97ffcf7f645fff97f3f
  | 2, 4 => 0x41287d42477f8c41285542457f8ce7e46defd77f3fe7e445e7c57f3ee3e06defd37f3d65a46d6b577f3fe79c7cef3779bf679c7c6f3779bf
  | 2, 5 => 0xa7dc3cafb738bb82507deff21211e3e87de7c77fbce3e855e7c57fbc67bc7d6f777fbf67bc5546657fae67bc3c2f373cbb279c7d6f773abb
  | 2, 6 => 0xe840020000e7fc7deff77fbfe7fc55e7e57fbee7fc3cafb73cbbe7fc1084a424a2e3f07deff37f3de3f055e7e17f3ca7dc7deff73abb
  | 2, 7 => 0xe880e8e107c93c6c84e86917c93f6c84e86917c93f6c84a82917883b4a52e844afc90c4800e84007c90c4800c04005c90c48008000048000
  | 2, 8 => 0xf484e8f917493ff080e8f913493db484e8f917083bb484a8b917083b9129e8f91224d19000e8f912001190008090000000ec84e8e917c93f
  | 2, 9 => 0xfc84e8f917c93ffc84c0f105c93efc84c0d005c92efc84a8b917883bfc848592449222fc848090048022fc84e8f917c93fd800e8f917c91d
  | 2, 10 => 0xfdade8f917edfffc84edfb57db3ffc84e8f917c93ffc84e8f917c93ffc84e8f917c93ffc84e8f9168033fc84e8f917c93ffc84e8d007c92e
  | 2, 11 => 0xfce7eaf99fcd7ffce7c3d0ccc766fcc6ebf9dfcb3ffc9ffaf93fc9fffc9fba983e80e3fc87eaf91fc97ffed6e8fdbfc93ffcc6e8f99fc93f
  | 2, 12 => 0xfd8cfcfb17f9bffd8cf8f917e9bf6f9cfc6f37f9bf6f9cfc6f37f9bf6f9cbc2f37b8bb4908fc4207f98cff84ecff17f93ffce7ebf9dfcf7f
  | 2, 13 => 0xff9cf8fd37e9bfff9cbcbf37b8bbff9c909424a0a2fe94fcff37d93ffe94f8fd37c93fb79cfcff3738bbb79cbcbf3738bb9210fcff321011
  | 2, 14 => 0xfda4e8f917ed3ffda4c5d245ff2efc84edfb57db3febe0ede7c7ff3cebe0c5e7c5ff3c4920ed4247ff0c4920c54245ff0cff9cfcff37f9bf
  | 2, 15 => 0xffe4c5f7c5ff3effe4809484a422fec4edffd7db3ffec4e8fd97c93ff3e0edffd37f3df3e0c5f7c17f3c9240edffd21211fda4edfb57ff3f
  | 3, 0 => 0x2484ff424212220000ff424212000000d74240120000009200000000fffcfdfff7ffbffffcd5f7e5ffbeffe4edffd7ff3fffe4e8fd97ed3f
  | 3, 1 => 0x4929be0207bcc84929ba0006a4c04929922914a4d14929920004a4c04800ff4247db0c4120ff42437f0c4120d742417f0c0108ff42473a88
  | 3, 2 => 0x4929ff4247ffcc4929ff4247ffcc4929ff4246b6c04929ff4247ffcc4929fa4007edcc4929ff4247ffcc4929d74245ffcc4929d74245ffcc
  | 3, 3 => 0x593bff5a7fffcd4b7bff46efffcc4b7b9706ecb6c06dadff4247ffee6dad920005edee4929ff6b57ffdd4929ff4a57ffcd4929ff4247ffcc
  | 3, 4 => 0x6dadba2917acfb4929ff6b57ffdd6ba9ff6747fffcd96bffd2cfffccd96bd7d2cdffccd96bd3d0cce7c45d3fff5a7fffcf5d3fba183ea4c3
  | 3, 5 => 0x279cff6f773abb279cff6f773abb279cbe2f3738bb0210ff6f7212116dadff6b57ffff6dadff4247ffee6dadff6b57ffff6dadfa6917edff
  | 3, 6 => 0x6fbdff6f77ffff6fbdff4667ffee6fbdff6f77ffff6fbdd76765fffe6fbdbe2f37bcfb6fbd920424a4e24b39ff6f77ffdd4b39ff4667ffcc
  | 3, 7 => 0xebe9d7e7c5fffcebe9928484a4e0cb69ffe7c7ffdccb69ffc6c7ffcce3e0ffe7c37f3ce3e0d7e7c17f3c8240ffe7c21210e9a9ffe347fffc
  | 3, 8 => 0xfc84fffb57db3ffc84fffb57db3ffc84faf917c93f9000fffb521211effdffeff7ffffeffdd7e7e5fffeebe9ffe7c7fffcebe9ffc6c7ffec
  | 3, 9 => 0xfdadfffb57fffffdadffd247ffeefdadfffb57fffffdadfaf917edfffdadd7f345fffefdad929004a4e2d929fffb57ffddd929ffd247ffcc
  | 3, 10 => 0x9252d7f7e812109252d7d6e812009252bebfba101192529294a9490c92529294a80000ffedffffd7ffffffedd7f7c5fffeffbdffff77ffff
  | 3, 11 => 0x9252fffffb5b1d9252fffffa12119252fffffa12119252fffffa12119252ffd6ea12009252fffffa12119252fafdba00119252fffffa1211
  | 3, 12 => 0xda73fffffad755da73d3d4e8c7449e5ffffffe92d39e5fba9cbe80c3937bfffffa36d1937b9796e836c0b6d6fffffa1233b6d692bdb80033
  | 3, 13 => 0xb7debebfbf38bbb7de9294ac20a2935affffff3a99935afffffe3291b6d6ffffff1a3bb6d6fffffe1233b6d6babdbf083bb3d2fffffb3a39
  | 3, 14 => 0xf3f29294a82420d372fffffb7f1dd372fffffa3611d372d7d6e97f0cf2d2fffffb5b3dd252fffffb5b1db7deffffff3abbb7defffffe32b3
  | 3, 15 => 0xda52ffffffdb1dda52fffffe9211f7feffffff7fbff7fed7f7ed7fbef6d6ffffff5b3ff3f2fffffb7f3df3f2fffffa3631f3f2d7f7e97f3c
  | 4, 0 => 0xfed6ffffffdb3ffed6fffffe9233fed6ffffffdb3ffed6fafdbfc93ffed6d7f7eddb3efed6d7d6eddb2efed69294ac8022da52ffffffdb1d
  | 4, 1 => 0xdb7bfffffeb6d1db7bffd6efffccdb7bd7f7edffdcdb7bd7d6edffccdb7b9294aca4c0fff6ffffffff3ffff6d7f7edff3effdefffffffbbf
  | 4, 2 => 0xffff9294aca4e2fbfbfffffffffdfbfbd7f7edfffcffffffffffffffffffbebfbfbcfbffff9294aca4e2db7bffffffffdddb7bffffffffdd
  | 4, 3 => 0xffffba9cbea4e3ffffba94aea4e2ffff9796ecb6e2ffff92bdbca4f3ffff9294adedeeffff9294aca4e2fffffffffffffffffffafdbfedff
  | 4, 4 => 0xffffbe96afbceaffffbabdbfacfbffffbabdbea4f3ffff96b7adbcfaffffd3d4ece7e6ffffd3d4ece7e6ffffd3d4ece7e6ffffbabdbea4f3
  | 4, 5 => 0xffffd7f7edfffeffffd7d6edffeeffffd7d6edffeeffffd7d6ecb6e2ffffd2f5adedfeffffd2d4adedeeffffbebfbfbcfbffffbebfbeb4f3
  | 4, 6 => 0xffffd7fffdffffffffd7f7edfffeffffd7f7edfffeffffd7f7edfffeffffd7f7edfffeffffd7f7ecb6f2ffffd7f7edfffeffffd7f7edfffe
  | 4, 7 => 0xffffffd6efffeeffffffd6eeb6e2fffffffffffffffffffeffbffdfffffffafdbfedfffffffafdbea4f3fffffad4afedeeffffffffffffff
  | 4, 8 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffbefbfffffffffeb6f3fffffffffffffffffffff7effffeffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 56 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 56 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 584 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_576 : ∀ i, 576 ≤ i → i < 584 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 8 576 = true)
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
private theorem wjoin_384_584 : ∀ i, 384 ≤ i → i < 584 → wireDOK i = true := range_split wjoin_384_576 wcheck_576
private theorem wjoin_0_584 : ∀ i, 0 ≤ i → i < 584 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_584
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 584 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_584 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 584 then wireAt i else 0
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
private theorem z3_c0 : span (Z 3) 4 0 = true := by decide +kernel
private theorem z3_b0 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok z3_c0
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := z3_b0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c0 : span (Z 4) 31 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 31 → Z 4 i = true := span_ok z4_c0
private theorem z4 : ∀ i, 0 ≤ i → i < 31 → Z 4 i = true := z4_b0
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
private theorem z5_c7 : span (Z 5) 31 224 = true := by decide +kernel
private theorem z5_b7 : ∀ i, 224 ≤ i → i < 255 → Z 5 i = true := span_ok z5_c7
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 5 i = true := range_split z5_b4 z5_b5
private theorem z5_m0_3 : ∀ i, 192 ≤ i → i < 255 → Z 5 i = true := range_split z5_b6 z5_b7
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 255 → Z 5 i = true := range_split z5_m0_2 z5_m0_3
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 255 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5 : ∀ i, 0 ≤ i → i < 255 → Z 5 i = true := z5_m2_0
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
private theorem z6_c39 : span (Z 6) 8 1248 = true := by decide +kernel
private theorem z6_b39 : ∀ i, 1248 ≤ i → i < 1256 → Z 6 i = true := span_ok z6_c39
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
private theorem z6_m0_19 : ∀ i, 1216 ≤ i → i < 1256 → Z 6 i = true := range_split z6_b38 z6_b39
private theorem z6_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 6 i = true := range_split z6_m0_0 z6_m0_1
private theorem z6_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 6 i = true := range_split z6_m0_2 z6_m0_3
private theorem z6_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 6 i = true := range_split z6_m0_4 z6_m0_5
private theorem z6_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 6 i = true := range_split z6_m0_6 z6_m0_7
private theorem z6_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 6 i = true := range_split z6_m0_8 z6_m0_9
private theorem z6_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 6 i = true := range_split z6_m0_10 z6_m0_11
private theorem z6_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 6 i = true := range_split z6_m0_12 z6_m0_13
private theorem z6_m1_7 : ∀ i, 896 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m0_14 z6_m0_15
private theorem z6_m1_8 : ∀ i, 1024 ≤ i → i < 1152 → Z 6 i = true := range_split z6_m0_16 z6_m0_17
private theorem z6_m1_9 : ∀ i, 1152 ≤ i → i < 1256 → Z 6 i = true := range_split z6_m0_18 z6_m0_19
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m2_4 : ∀ i, 1024 ≤ i → i < 1256 → Z 6 i = true := range_split z6_m1_8 z6_m1_9
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 1256 → Z 6 i = true := range_split z6_m4_0 z6_m2_4
private theorem z6 : ∀ i, 0 ≤ i → i < 1256 → Z 6 i = true := z6_m5_0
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
private theorem z7_c27 : span (Z 7) 18 864 = true := by decide +kernel
private theorem z7_b27 : ∀ i, 864 ≤ i → i < 882 → Z 7 i = true := span_ok z7_c27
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
private theorem z7_m0_13 : ∀ i, 832 ≤ i → i < 882 → Z 7 i = true := range_split z7_b26 z7_b27
private theorem z7_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 7 i = true := range_split z7_m0_0 z7_m0_1
private theorem z7_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 7 i = true := range_split z7_m0_2 z7_m0_3
private theorem z7_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 7 i = true := range_split z7_m0_4 z7_m0_5
private theorem z7_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 7 i = true := range_split z7_m0_6 z7_m0_7
private theorem z7_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 7 i = true := range_split z7_m0_8 z7_m0_9
private theorem z7_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 7 i = true := range_split z7_m0_10 z7_m0_11
private theorem z7_m1_6 : ∀ i, 768 ≤ i → i < 882 → Z 7 i = true := range_split z7_m0_12 z7_m0_13
private theorem z7_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 7 i = true := range_split z7_m1_0 z7_m1_1
private theorem z7_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 7 i = true := range_split z7_m1_2 z7_m1_3
private theorem z7_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 7 i = true := range_split z7_m1_4 z7_m1_5
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 882 → Z 7 i = true := range_split z7_m2_2 z7_m1_6
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 882 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7 : ∀ i, 0 ≤ i → i < 882 → Z 7 i = true := z7_m4_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446743665362649088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743665362649088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446743665362649088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [5, 12]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [11, 15]⟩, ⟨.and, [6, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282359388267659237338686310431326208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340282359388267659237338686310431326208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282359388267659237338686310431326208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282359388267659237338686310431326208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_110982__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340282359388267659237338686310431326208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (14 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y true) ≠ renamed (Fin.snoc y' true) :=
    ⟨fun i => (14 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_110982__k11.GateElim.gate_elim 6 renamed true u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18446743665362649088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18446743665362649088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_110982__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_110982__k11

theorem PEqualNP.Outside.V_meta_110982__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282359388267659237338686310431326208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282359388267659237338686310431326208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_110982__k11.Seven.upper, PEqualNP.Outside.V_meta_110982__k11.Seven.lower⟩
