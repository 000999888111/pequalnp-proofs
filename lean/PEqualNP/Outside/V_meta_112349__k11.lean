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

namespace PEqualNP.Outside.V_meta_112349__k11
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
def goal_63 : Nat := 0xfffefffcfec00000fffefffcfec00000fffefffcfec00000fffefffcfec00000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(2, 34), (3, 35), (4, 36), (5, 37), (6, 22), (6, 38), (7, 23), (7, 39), (8, 40), (9, 25), (9, 41), (10, 26), (10, 42), (11, 27), (11, 43), (12, 28), (12, 44), (13, 29), (13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (17, 25), (17, 49), (18, 22), (18, 26), (18, 50), (19, 23), (19, 27), (19, 51), (20, 22), (20, 28), (20, 52), (21, 23), (21, 29), (21, 53), (24, 25), (24, 26), (24, 28), (24, 56), (32, 34), (32, 36), (32, 40), (33, 35), (33, 37), (33, 41), (33, 49), (48, 49), (48, 50), (48, 52), (48, 56)]
def r1sG : List Nat := [2, 3, 4, 5, 6, 6, 7, 7, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 17, 17, 18, 18, 18, 19, 19, 19, 20, 20, 20, 21, 21, 21, 24, 24, 24, 24, 32, 32, 32, 33, 33, 33, 33, 48, 48, 48, 48]
def r2sG : List Nat := [34, 35, 36, 37, 22, 38, 23, 39, 40, 25, 41, 26, 42, 27, 43, 28, 44, 29, 45, 30, 46, 31, 47, 25, 49, 22, 26, 50, 23, 27, 51, 22, 28, 52, 23, 29, 53, 25, 26, 28, 56, 34, 36, 40, 35, 37, 41, 49, 49, 50, 52, 56]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [23193631338777, 52858517198370, 36365742119985, 20994154305050, 16699237214242, 16699187012648, 36374331335217, 21032708871729, 20981722915350, 16699153261096, 23193379416092, 23296306980913, 16699389715484, 16699153066020, 26594757980456, 16574532688162, 23296307632433, 36348628644136, 26453260444698, 23193380268057, 36374483310882, 23231731606065, 20994356028438, 16634813618722, 16634812834340, 23231732128049, 20981723177494, 52841336412450, 21032709135409, 26594791269416]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 6
  | 5 => 162
  | 6 => 1305
  | 7 => 912
  | 8 => 46
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xbfc90bf5a1bacc906b79108d1fa310101929e8a613b2f337
  | 5, 0 => 0x68123bf463c7ed8d63b8dbbf627e59e962531cc85fd9e9c25e65692d5e56b7345d13cf895a6a6e375a4c7abe591d7d7057d4e30957bccbeb570e26fd55fd3b7955b4cff954a04ffe515079bc4f36c4044f29cdb14d433f184cef16c948ea7d824770f2ed461be84c444b23ca42c7a34d41905bae3e400e993e082e813ce03a823b376d603a53575139ea303439df853b341f394832cc06572bc77b2427d740212630aa9f2370322b21404ed2210111c11fcacef91f44884e1f139f521e5a4a631d57406e1a9d6fcc177723e216f4097815b2eab514d31e580d9ca1350b60cf1908ee3e18088516fb05b6691d0524cb04041a3b0403306d1c030086590208b0e3
  | 5, 1 => 0xc833a627c794a4c0c67a20d1c6598a81c50eb80fc4da5c1ac3158424c1f66f41c1c6d95ebfa7dc3dbb0cfcacb6bc6e22b58dfb95b28a3cbbb0b68054b08e3b31af500badaea9cfedab732be0ab71cb59a9defbb3a93c6ebda905a175a84ab352a6514ce3a646f730a5ddd013a56e2a74a54cefdca384b8649deededa9c81411d9a5cbb568fff8d0a8fc3c2688f5a9b4b8bcc6c4d8adb9b868a50015588a670168811674b87c2354883e584718009232f7f9ffc127dcbbcee7dbe9db37d6c5d077d44b6b47c8b52f67c26f7ff7c222bd978c2105e77abfcaf779d7ba17659f05b756e00a4736e7f7971833fc37158a22d70101ca86ef4be816bb11aa4699ca77c
  | 5, 2 => 0xfe24cc37fdef35f6fd2cc727fcc3a00afcbe428af8ea16b1f63127f8f5f63b52f45f9bcbf3b2454bf2f2f485f2f2dc26f0e1cb92ee5d0794edd4d780ed62291eeb0f3dd3e8194f49e8015051e727e803e635bdbae26670f5e1528627dbcd71e7db5340d8db3e1170d965cc71d769ce4bd2cf4da6cbed7709c974a001c9157941c90d7183c89c5136
  | 6, 0 => 0xdbe9d660d8c2bd40d8980780d28bfdc0ce0e7820cc14a2e0cb26ec30c8aade10c80e6530c6a680a0be385490bc5393f0b845d9d0b1253e10a450ed20a13a10a09b87a770964386609371a260935e1c208e70825088fc13e0883171b082aa6b307ea3a07076544d307495913073d06f2073a1e5806fc084b06e7df0d06c73e9906ac1f1606aa83e806aa428206a973f706a0f18c06859ddc05a0c981055c00da04acf974046db57b045dd3cc041a3b040407dda403fd08ee03f7a40b03bc4e1f031c72af0300d05102cf3d8b0282d72b0270f0a70262026601d1a7a201cfc98501bb348101915bcb015e878b015474d600f0f7d200d2cec200a0b0a5008406df
  | 6, 1 => 0x17a4fc3a177c84401768039c17616bc01756038a16f4bd9116f2b71316c82cb9169a44a5168abb4f1682720416764e001642b0ca160e20191602441e15f978b815ed888315e7266115ad423315231f5a1501900414ea855a14d9ca7014b67c2e147ca2171456a98c14390a6914126105137b0452130ad00412fdfd7f12e25bb912a2e18d125b452f12529928123d766411e323be11dad43111d6df9d11bb5fe51188176a117c6c9f11647fb01162bd6b10db8f9d10d8d95310b44504108d6dfb107ccc2b105be58b10583fa8103ea618103572de102c0afa0f78671a0f6bb7840f3882430f1d4f220f0d54ba0e62efad0e38b01a0e2170140dff27980dd920b8
  | 6, 2 => 0x25939c47254a09ad24f23b82241148c523c3623923844d182349fb55234777452335a38b233463e32332c8b522ed074d227d76022251ff68220ed72c22094a8b220256a921d755c921971085215bed4a20f75b5a20ee334f209e212c208757682079e9312012dee12001fb171ffca32d1fe8adaf1fde25e81fc858981f87832b1f5043851f1208151f01a0ae1e9c31e41de9dcf51d9b67cf1d7f3d131d793c9f1d5b138f1d57406e1d2f53de1d28f5721c6863f71c67ad571bf5a2961bbc24681b2d6fbe1ae79fb71adaa2c01ab036231a7543dd19ffae0b19f39cb519dd435619801457195d11de195ba19d19098a7918ff53d018f7901a18a5700018206c8b
  | 6, 3 => 0x31c976653174cb8a316f0b9b3144511730cf848730cbe07c30a42121309c702a30843acc3082e2d3306914e6305a5ddd3058c0653036379a2fd38c0e2fbb95322f8549e32f085c782ec5bb312e82d8542e63948d2e61a2d32e5ce8c32df5eb342dc0a4072db4485a2d7c113b2d77f2592d6cede02d15b2c82c6fcbe02c224c902c1706cb2bc607db2bb2bc452ba593ef2b9218bf2b8e800e2b0586a02aa7d91c2a5da1ce29faa0ef29e98c4a29b13d062986c81e293ab390291e187f28f2acd728a600a228752437286fe8c12856925a2806c1a427b71987277100c2271c0af92710a2c326d843e726c1dae026b4c9c9264d853d262c23dc262903e825a9f5f8
  | 6, 4 => 0x3f6dc2573f4d2ac13f349da03eeb2bb73eb96c723e65f05e3e1787fc3ddade863d192f863d0964093ce31c9c3ca52f1e3c9b23ae3c998df33b1828e53b1789a53ae911df3aa243643aa0831b3a947d8d3a3ec4f93a0d2d5f39efcfc439d94ba639d5d0ac399f79f539506fb63882791f381b167137f30883372947ae370d76eb36cbd06936a75b373692e3203687f2d8367ff6ad3670b1173649c639363250b4361bb3a535bd609135adb6fc35a902383575707e354db9ba34ecdbd43460a2d134477e9433bb8756339ae0f8337d025e3360491b3334e2be333277b3332e550833292e073302167e32b33207323f48cf321213ce31f9685531d4a15631ce9b0d
  | 6, 5 => 0x4e51bb324e11a42f4d9404604d5425494d4ed8184d4e38404ce105324cbc03ff4c90df3d4c41a5474bd252364b6a24814b61e6314b213aa84b1234654ae52d9049aa6efd497971f7490a157348dc2ce348aa915d4866a60f4857d61e47abf32c4737352d4732a8f046d93eaa46c276fb4684d0d546687ce3466710ac463015484618114d45ecefed45d1d18145aa01d44572d42b455665ca452dd6fb450858f344a77b0d446fe93d43d99d0543ce69ec43c9b7c643bb798643a44fc64398e79042e0304d42cb120c41f6af7241d0b38c419aab8e417e354b4158260c411f391140e4399240af250440998d9240462a803ff1b3ea3fbde8583fa6ae2d3fa14d47
  | 6, 6 => 0x5b2f8bbf5b2aafd55b1c856a5abdb0d15a9fccc95a82c9205a0242a6599f16e65948ee2a592e034459261f81591c32c05918e547591381dd58df139658a952bb56d28a0656cf1f195694a4925667706d5654d78556301aa355d8b48355b487765545d1d3550abdec54dee57254d31b0054aa3e2f546fa0ed5448f6175415a57f53d9e845531b27ed52f41fe152e5fe1d52d83cd9529fba64529f7bf55290449e525724835242357651fdb54b51d9883e518c985251554ac751042cd050f19bae50deb19850cf3ef750ae1bbf50a658f45081c92b506f8ede4fa8ae874fa780704f9eaa684f8a5b4b4f71bb2a4f6cd6a04f05ade74efc39e04edcbe0d4ea95e28
  | 6, 7 => 0x6806c501679aee0e671e27a766c6b0286632b3ca65c3b9976581a161657d22846564cbee65116b2264ec3b3a64e4416864cf1649649790ec648dba39645c31c96458c1d9644cb143642c7e8c6403955063767e4c6354f8426343286f630b7bff62fb132762d7517862d0424562c9ab5c627534ba626a2d946269df1161d93b0d61909dc0615ffae861313ef8612fbfda61104d2d60e511ce60cd62da604a91e86023d3335ff46bb55fc9a70c5fc5857d5fbd69ea5fb4ab965f634dc05f5e014b5f23304a5ec9a9675e524dcb5df0df425dc0b3195d912e805d6b6dd35d69a1635c8091a95c6f92b05c6c73625c52ff2c5c22b63d5ba1659f5b8cab0a5b602159
  | 6, 8 => 0x741523d573ce6cb273ae345872e4e7ad72b6550f72b5b260722b2f18722597be7206a3bd71df159671de0b71718c0bb1715b5fcd713f41d670caec667094e4687071a95d6ffa79d46fde726c6fbb97076f9c06236f8047b06eeef0fd6ea7c7856e75901b6e67fb316e3bd3816e2099916e0726606de9794b6ddd8f946db1567c6d07e3fc6cccf6586ccbf1b16c6528a86c0d15956c08eb346bdd55766ba3feaf6b8e682c6b564fc86b50fa1b6b2ad8b66aed17256ae61b7a6aa59c146a937e0a6a7784b66a60d4496a5b304c69e439ed699eb8cf697a9e47696691be695fe4d2692ce4c4690ea34068d60ea468d384806899b2cf6846f5ca683a1e876814ae6b
  | 6, 9 => 0x813201a18115ff0681029ce380eddcb980c575a2808bda1d804f83a1803226f5802683fb7fd69ac67f99808e7f9264fd7f137b2e7f051f1e7e5fea447df672ba7da7aad77d36d36a7d2293997ca64ce07c7659797c6e8e9e7c696c817c6543ea7beb928d7b299c897b10ef017a7ef0867a3223ef7a2ddffc7a1b738279fd4a7279cbbf4879baccb279134aa078ef740f78eaae9c788e6d497875334a7810c3237801950377c33c6177b4fdfc77a4ca37776215b87730f7cf771adf507719779f76ed538b76bfe6e5767f7a397636d3ad75f1962675e0d78675db4fb375c9bd8f75c11290758349f8756cde63750a9f4874d42de974cc0a5b74b3d2c874650d0a
  | 6, 10 => 0x8d4421008d1d29358d162bd98cc53a928c66b7398c22ca0a8bf354c18b67f2148b4a0a118b4211188b0dc3298b0d9f6e8af03ffe8ae92c2b8a25b51b8a04510e89e2b31789dbd34189b7e9ab89867d52896fe2f2896921c88921a23c88a54dd588659a43884b63138847cad287d5f9cb87cc16fc87bb583487b7621e878245b78768b2ca87609559875f26c0875c9fc486fb8ece86ee53f286a7e4e285b2a79685a6dfa285972e5d8594e3ba8587a68e857c14ea855bc94d8521f79c84eb2ff984d4a58184bd147584a4658f846abfbb845dc2508459391a8441b93e83cd53da839bcb6a833ea177831ffd5a82e564858283249281f8d22381e036f78199b4cf
  | 6, 11 => 0x98594b8497af4afb979dde0e979933ce9758a7fa973574c89728d2d09716d45f970ee745970528f396cdb80d96a3b84f96731662962ced2c9569885d95317b1b952f0602952d84f894c57ce0949861fc94649efa945f04c8945ed8439455d8aa944c28d993fa387993a3241d938889679387f31393566aa3932a29bb92fa257792f8097f92e3794a92b72fbd9294944c923b4d4391f00042919d30bc919859b69193c3f3917a4d84916aa19a91544f2890e8430a901f39419009ef858fd048e28fc3c2688f5a9b4b8f42f14c8f3df72d8ee7445a8ebfe1518ebfbe578e92e91f8e57380e8e24b6c48dd4abe98db529bc8d7d9de38d6c58bf8d5331338d50bbf4
  | 6, 12 => 0xa5eb7ddea5e78c65a54cc840a52d92a2a4de4ed2a42185e1a4105ff6a38efe62a37fa95fa34e9104a321104da2f7c798a2845312a258083ca210f606a1c2be33a188d53da137312ea116c3ada0d051c2a0c89a53a0ba02bda05598a7a04686a9a03b1e73a01af7619fa1757f9f90bdbe9f5d440c9f3da6159f28829d9f1ada149f1280a39ed1fe9e9eb5cfe19e7a808a9e687bc49e3889469e21f99c9dc023059d8c520f9d6fc8f59d098c519cee21cd9cd7c86e9cc6615d9c79a0d59c64f7779c3e1d799be5e6819b8b010e9b542e659b3834b99b242e309a91fdfd9a7eb7879a6f9d909a60ba509a5088a299e054549970388c993d5a919868164898636bbf
  | 6, 13 => 0xb17d5d6cb13bb3ffb063891cb04949e8b043c4f8b01037e0b0079166afdeaf70afc950deafbdf924afbd5ed0afa92378af35fc04aecef14daebf4213ae8c9dd7ae5f5ab6ae0a716dadd15b64adb1b80dada1eb12ad5e3b4dacf202e9accb79afacb904a5ac9ed1a0ac905595ac80b5c9ac2c922eac0bcd8fabe003ababa6a522aba085baab6263abab32ee62aaf3f215aacf6b57aac1c22eaabbbd70aa4d5ccaaa1b5989aa0b27dba9f65c2ca9f38682a9d900c1a93f0c6fa927c778a8e2e7aba8b72938a8aa8a6da7b51e29a7876473a76625afa7402b2ea720c412a719dc19a6f02346a6d91a4fa6cf8c91a6a02efaa68fadf3a688a08aa6402e78a60e9a5b
  | 6, 14 => 0xbf818b26bf2582a5bf176b9dbeaea7cfbe521a44be4b7f02be251f1ebe220c35be0a1de6bdd1f6bdbdb26f93bda9f4a8bd9f315ebd9f050dbd50df20bd1e8435bcb6816ebca2df68bc4af4cebc42098bbc03baedbb5cf69abb1e73e5bb1d02e4bb13f43abaed8d9bbace3b01ba07fc03b9f80dc2b8b723fbb8ad7f39b8749894b8391510b81345dbb7a7018eb755253db74203acb7055a36b6efaea4b6d8cd6fb6d032a5b6689921b65ace33b649d858b587f407b518aa42b5058be7b4ffa72ab4fdb552b4e24d87b4a9ac4fb490f1deb489f784b3985e08b3487eb5b33b6ccfb2e55436b2d771ebb2cc4551b2c9f5a5b2ac420db2107fccb1acf4cfb18b9d34
  | 6, 15 => 0xcbdf713acbcc4751cb6d6a53cac03323caaf2155ca7fc677ca0f04f8c9d7e03fc9723bc0c965b441c9189a62c90bced1c8f9af64c8f46d55c8d6c0e0c8ce6585c861adecc838169cc828ca87c7f3b449c7ea240ec7b194f6c7af3e81c73bc26cc71c2625c7130ef6c6c0ce4ac6bd50f6c6b1f2e9c6afe9e5c6936ca8c69134bfc65fd4c7c64c85a6c60715a0c606effbc5f2776ac592b5b5c5769d1cc50fd29fc4f8b4ddc4cb08e9c4bce472c48f42f4c46b0561c4573584c444b9b7c4300942c3cf5e81c396b020c2f26ad5c2d4eaadc26fd132c23c1fbfc223ba82c20dd3dbc184527ac14dc631c13421fac10baab8c003e921bfe4b16abfcef5f8bf89d1c3
  | 6, 16 => 0xd7a547b1d7a4c347d7884408d7766248d775e161d775d268d6e4235ad6c76f17d6ae20bad6871de9d63f1363d62dfe99d62b9a69d5becfc7d5b44207d5620d4dd539e455d531dc97d5218509d4fd6b31d48eede0d4832084d447011ad3dd6a0ad3ca4879d3b90fd4d3988779d38a77c7d36a240ed3011eefd2e31300d29e8be5d28779c3d27df595d27b0670d24421bfd2098f46d1f6bef8d1d895e8d170c263d15bca1bd123383dd0fec72ed08f38f5d08b30cbd069b8bfd00ca78ecfd61482cf7e45bacf3c2a5fcefd3637cea0ddaece9bae59ce5ac5afce0cb97dce05a239cdfd96b0cdb97833cd4d26edccc8eefccc9b7c2ecc6d8373cc679555cc5fb16f
  | 6, 17 => 0xe430296ee3cd2715e3451700e3433d8ae3120e08e2ddd790e2d9da18e28233c5e27abc37e25fbd7fe235a5a9e21c3aa4e1fe0030e1c8b963e1c42e7fe1933521e16d968be14a12a0e1446d3ee11ef245e1091038e0f0fd7ae0c609b9e07e4a0ce077b685e0580566e047c9dbdfcf2644dfb2d70adf31e557df0a453fdf076dcfdebb4b64de0dba0fddb835e9dd9688c5dd702f30dd2e1100dcde9eaedcc9f9a2dc8c2deedc7cf433dc6cf637dc68c8a8dc181b07dbd0fff0db6c606cda5e0d86da52e58cd9fc28ebd9f7de8ad9e9be6fd9e8e44cd9d9202ad9c9a431d99b76ead960ce75d8d3399bd8af0c8ed88dc970d8220052d801cf71d7ecf578d7b1e63c
  | 6, 18 => 0xf0026914f002493defeea7d8efeca372efbb2d48ef992220ef924ed6ef493bb6ef370ff6ef365935ef324156ef102f1cef102adceec1b166ee8adc09ee7f03c5ee086729edf6860bedd0674eedb739eced9a5f50ecf0a546ece3ed54ec993de7ec2b8227ebe02e10ebc46f2ceb735b7feb6d7619ea94fe4aea74cc9cea18acbfea04092de9ffccc4e9f56816e9f4eed3e9eff5dce9dd9ea4e9bf6018e928c93ae924f584e908ee1ce8e2d05ee8194f49e7f71d40e754bd06e74fbb2ce7337c71e731a210e6ae5d5de6742d63e5e9e77ee5d8ff68e5d8f9e1e5c296c6e5bf5f27e59f2db7e598f35be58a3785e55cd9d3e546899ce50916fee507d126e4c5bc9d
  | 6, 19 => 0xfb57f77cfb3d5542fac4307ffac1ce00fab7042cfab00132fa722f54fa5c7d51fa4eb9e9fa4e3850fa407ab6f9c84bc8f9ba6bfdf979ff51f95062c4f930aa24f8fce5c7f8e36873f8e35ce1f8ce71c0f8b8da71f86510bbf85d38cdf821d21ff81669e9f7759eb3f720ee6af6f17fddf6e61aa1f6cbef38f69be126f6846db8f627e0edf60e5294f55b3fc5f55a79e4f5170febf50128d5f500f331f48d1ed8f486daccf4429f86f43dba5df43b6ab1f42d0814f3fab505f3c68ae2f3c398d9f3a17601f373afa4f32330cff2ef1263f2ecd598f219efbff20eb813f1e236d8f1d18543f19d343af17faa4ef16f0b5cf1365899f118a607f04cd8f9f037184e
  | 6, 20 => 0xffd6b05fffcd5bcdffa9ec47ff995fd2ff63f199ff62afe9ff03b87efee8feb7febdea76fe9f2fb7fe95696cfe4c734cfe2cbfc3fe1b79eefe08e54afdff2131fd54fe89fd2716bcfd0636a6fcf7cf8afcafc8d1fc9d3e49fc606629fc194883fbee2455
  | 7, 0 => 0x11228fcc110e5d161109cf3b10ba07d310a735d6108d6dfb107e9cd91073d4a310645627103ea6180f1d4f220ee46b7e0ec8db060eaedc2b0e6bec110e239eb20df434990d8bff020d8ab08e0cfc97570cb26ec30cb0c0710c6db15d0c6a680a0c5108db0c1f0e000bbdcae60b8506bb0ab417a50a4423ee0a376628092efea2090f95ba08a9cc26089f33cb086460ee07fa652907ca88f7072cc77206fc084b06edc88306ac1f16068b880005fd5b980580a2f704d5ab2904b5c5ac04971f27048961b6041f65f1040f9ee5030a85b5027df79d024753ff0232bda80143c5010142391700fce9f100f0f7d200d2cec200bf5a2e00a9b6ee0028900600276699
  | 7, 1 => 0x2335a38b228477082264100421e1a5bf21bd913e216351582151742e20c46e7420bdcc17209774912061d50f20426ff6203d2ca4203c839220349f49201eedab2012dee11fe5ed231fd30aa21face0891f2268931e3fc1051e3e72911e268b4a1dfb4ab11dc4750a1d96888e1d793c9f1cbeb3591ca116c71c4d369a1babc2941b75ba961b27ec1c1abf489a1ab8ea191a8c5d5019ffae0b19421b8b18fbccf418723762182129ae17a1d4e016f4bd9116be2ba416a993be16a299131660a9ab157dfcbb14ba5037148099ea145da40e13d2224a13b45aae137a88fd1318f67212718a3412518a1a123d766411f189ee11cf33d111bc967a11806bee1162bb26
  | 7, 2 => 0x3222731331fb38f831d4a15631c9766531b123d5317830773155c7bc30cbe07c30ad98653058c06530426352304114de302f7f702ff722cb2f7ab1342e5ce8c32e33539c2e3205282da2f9af2d15b2c82cec9af42c7a8afd2c224c902b832bec2b60b1d12b5a38e42b3059cf2addca162ada44522ac462452aac4f872a9081922a70021029a703d029999734299687c8293ab39028f9ea3a28d748e828b66c2d28a752cd2844556e27f476ae27bd9fd72783a867271c0af92710a2c326e9630d26e78aef26c4925a269d98d625f1c52f2527789824fc49b024de895924b442f72458c7552452cdc42427675d241d4e53241544ca241148c523625cbf233e2fb2
  | 7, 3 => 0x443626984421c37643839dd5437ad2c44318d0d442fdbfc542d74538425f623e42401eb941f7bc0441d1bbf641b38e97416bc30e4131bcee40cf7f4240a16cae405b27603faa0f863f904bf93f594dd23f3fdaf63f39a0f53f08f0b43e3740d13e325e973e1787fc3e0563833df6bcbe3dc3e2e03d96b8da3d4cb3413c87552c3bca0a203bb48dc83b77dcfe3b4b41b53b2b78583aca590b39a0948539084ce83907abd038ed93633882791f3800e7bd37f376e33747a33c3728610b3726a6e33692e32035ee7aef35a0434c35847f2a354283933499b06f33cfe40333c0338b33ab47e9337bd49d332af0ac3302167e32dbd398328c7aad3237c454323545cd
  | 7, 4 => 0x54d31b0054ba759953d9c15753cb1d3b53c9293d532813f151f3fa1b51940cc751554ac75153fc53513ad29950ce331750c8629350b4682e509dca56507949fc506dc042505828d05040efe9500fc61b5004196a4fed32064e0334ef4e0075444dbd02604cf333df4ce293504c7f67984c6f61cd4c2c42b44c06b8254bc5b85b4b238a544a9d762e4a5318cb4a3abaf44a13515249f6935349f314bd49d7509b49aa6efd49a63be64964c3174926913c490ff18948f3301948509f2348476cbe47fb653f47cd49bb47b89e9c4769b00847262b3a46e268c946aad186468a39f0467a579345ecefed45dd3277455ae285453eb0fa45315ed0450858f344a77b0d
  | 7, 5 => 0x65cf800f65b5203965b1cc9d65440bea64de2bae648dba396424cfef6403955063e804d862ec02f962c48a1a626c9aee626b4c7a6222d9da61e3275261ae9954613ba46160f571d2608d6d446059882c6058469f60507374603a407f600317915fa7d13f5f8f9c1d5f7664e15f634dc05ee98ae25ea5d7675e0f9ee25e099f4d5df407db5d1606c25cf912485cb94f8c5c9d32895c64ad2c5c5f41475c5e339a5c49674a5bfab1675bde174d5b1c856a5acdc93c5ac0007d5a9fccc95a96e8a95a2630c359fe078c59f055ac58f343c758c48c98584e7c4657eef7d65795b1c456e5014556b6aa0b56a42bcf566162e955e5e1475597d1b05547b9d854ebfe09
  | 7, 6 => 0x7b10ef017ae1cc027a3f5b7a7a3e34e07a1b738279a3ccf5793b92217925775678ed8fab78e5caf7782676947825282077c869c377bc7acf77a4d5ec7778a69a7733446677161f997634d98b762b06077608388a75a50a60758f9198753e177d74cc0a5b73c9d6b47333f1ae7320675172b5b2607220167d720dae277202970771c04099717442d67147ddb070caec667094e468709395f4704d82d86fde726c6f5bd5f76f2c12466f1dcb1d6efccbdb6e67fb316d2c97716d15c5bb6c1b06786bdd55766bd916aa6b528ff76b51130e6a7a24be6a154a566a108697698ccbd569312ed568d384806899b2cf68085fc3672bcafc6645b3a565fdd91265ea6b27
  | 7, 7 => 0x8c2983ba8c283f288c0f4c408b5ee6068b5e8acf8af4ea418a943f7989b7e9ab899b077d89917c1f898ed1d7896d46be88a54dd5884a1a7e879233e5871cce66868fea9e8654e00085a4aeb38583242f857b96df856bdd2585678de28533794e851cbea0850f19b084b43a9184a986b68402cd1183cd53da83b40fc9831d3b7982c568298285997581e036f781c9af7b8199b4cf819149778115ff0680a0c4e6804f83a1804e352d800c08e37fc9e4ab7fb4639d7ed86a567ec4ae837e584d187e0276857df672ba7dcd5ae67d7db69f7d483bb77ce1ccf97cd795267c70acdb7c4e6ee57c45ad7e7c30160c7c12c6ab7bbdec157ba446cd7b3afd9f7b301d97
  | 7, 8 => 0x9dcdfd5f9dc9e95c9d6fc8f59d60278a9cec116c9cd7c86e9cd679fa9cc9eb919cb62c479c172ec79b13b0519afd85b69ab8b7ce9a8677eb9a5088a299eeea2499e0545499a208f7997ef51b9949cbf999330d2b98c33da398c0fff498995e8e9898101a98758bd3983672d6978f8c23977fb57d9716e5d696d76d9f96d169f596a2744c961f70ec960124e295fd810195267c5e94f982ed94f7acee94f0857b94c9b8e9945f04c893dd017f93d864889387f31393566aa39306df01922d4f2d9224dfdb91865312904ea41b900c538b8f8d75078f8d1c798f68ffbf8eeeff388ee8e5178ebfbe578e2d73338dc45a808d69d10f8ca504ad8c60d3658c2ce74c
  | 7, 9 => 0xb17d5d6cb151fdb6b0e3d783b0d55eebb01eb719b01037e0afa94676af2e2725aed4c7cdaec04cbbae9f33ceae8c9dd7ae7dab5fadbee75dacfc9db3acfa5fb3abd1ce00abadfb45aba085baab4cedb1ab083cc7aaca9169aab824efaaa2ac27aa5c6920aa0b27dba9da63c1a98c50e3a9578f43a9399454a9219e7ba835d4b7a7e72ad3a77d2f0ea7489944a6efb4ada5e78c65a5bbe715a547fd17a52eefeda4ce7f55a49b422ba45ad57fa33b3f73a2c412e4a264a4c8a2421a9da228bd1ea1e21acea1e0e7dda1781f09a1537116a13c7f5ea138e8c2a05598a79fa82ea49f58456f9f47bbb29f1e908b9ee135369e7a808a9e0dbd169e0905099e044824
  | 7, 10 => 0xc32c5e84c3210f03c300d66fc2605d6dc25502c8c216fef1c200fca8c18aba8dc167c752c13b59b7c11f18b5c0913df2c09048bdc0804dacc0579f48c021465fc003e921bfbcc91cbf8b44f0be855e35be713df6bdc03678bdb3e450bd8d1813bd27e8bbbd1e4c92bca54e74bc4af4cebc434c84bc2d8309bc1b571dbbe6bb7ebbd0007fbb8024b6bb1d02e4baf3eb10baed8d9bba963ebeba72233dba07fc03b9fe2550b9cdc7a0b9586fefb917a88ab8bf053ab8b91c13b7f033fdb7760c77b7604e59b74b3e38b74203acb6c4d658b65ace33b5eea7e8b5caf07ab511a1d5b43a8cbdb4368c92b3f83c3eb32ec8b4b2c3e744b20d9da0b193d19cb1928328
  | 7, 11 => 0xd62ae13dd6046ff9d5ca0780d5c7ae39d5bfeeb8d5bea044d541c232d5067746d4a036c4d3c8b82fd37a265ed3460116d2cbfd42d29d4c98d2869fc0d1fce127d1f6bef8d1f178f1d14559c6cffc5625cfcea77fcfab6502cf764727cf3c2a5fcf14380ccec24d60ce5e7691ce1679b9ce0cb97dcdffe65ccd974070cd10d5fecc35c40ccba5222acb54035dcafd6bbdcaf3b50fcaae8294ca821623ca80c7afca472c2aca3c7572ca063748c927175ac9202378c8f26b4cc85a12cdc8261d77c74e1866c74069bcc730abb0c71353fdc6936ca8c5dfd410c5c1d921c5622e4dc54ce7a6c54bd80dc5475b0fc4cc410ec4421c25c40e18f6c3f5a761c3c4d2fe
  | 7, 12 => 0xe8e3d4aae8b9b88ae8937318e766eb92e6a496e0e64adac5e62e99cae5e68811e5c8a6d5e5bf0f32e4bbaa12e4716d0fe3b8f07de36a6108e3451700e334c597e30e0f1fe27d7739e26bf825e235a5a9e2355674e1c42e7fe1933521e173b94ee16a1d4de15485dbe1470e65e1077c27deee27ecde5f78ecde00f521ddfaecbadde2ecacddba8595ddb835e9ddb3e078dd53a166dcccb1b4dcc7593ddcad4c27dcaa4c93dc657821dc2d1153dc07c560dbacb6aadbab524fdb4f75d6db399693dafbf2fedab80af6da86b7b4da1fed82d9c9a431d9a4faf1d9a2ad71d94ee17bd93dbef1d8e0665fd8d3399bd8d24cefd8b486f5d8af0c8ed7a4c347d70322be
  | 7, 13 => 0xf9bc3353f9ba6bfdf9b7fa5ff979ff51f978b0ddf91bc0fbf8e49492f8d00aecf8c7eac5f85def00f7d55f41f78bea83f76d0a1af6a2d07af672b767f62e76c6f566c459f50128d5f4eab771f48b452bf4662174f43dba5df42f49e8f2efe03bf2bf0bd8f2b3260af2aa8548f226975ef2184e9af1ca359af1365899f101ad9ef0e60ae7f0cdc61bf050fcfcf03126f1f002dfd9f0026914efee9e34efea776eefe92f21efa6e514ef860791ef0811efeecf8610ee4d150fee2bd2d8ee0a67adedf56e48edb739eced80b709ed750da2ed66da21ec993de7ec8750edebfb57f7eae4bbcbeaddbe6fea4becf7ea18acbfe98d26d8e97bcb6ae909a3aee8f85e2a
  | 7, 14 => 0xffbd0a64ff7b92f2ff63f199fd54fe89fd53b015fd2be6b5fcf7cf8afc4243fafc3620f5fbdf5e92fbb216adfb75c936fb579f69fa9f5b04fa42ca62fa0265ae
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410eb01037e0adbee75dabd1ce00aab824efaa0b27dba93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804f83a1804e352d75a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb00f0f7d2
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000cccccccc00000000aaaaaaaa00000000555555550000000033333333000000000f0f0f0f0000000000ff00ff000000000000ffff
  | 0, 1 => 0x33330000333300000f0f0000ffff00000f0f00000f0f000000ff0000ffff000000ff000000ff00000000ffffffff00000000ffff000000000000ff00ff00
  | 0, 2 => 0xffff000000000000ff000000ff000000f0f00000f0f00000cccc0000cccc0000aaaa0000aaaa00005555555555550000555500005555000033330000ffff
  | 0, 3 => 0x33003300ff00ff0033003300330033000f000f0f0f0f0f000f000f00ff00ff000f000f000f000f0000ffffffffffff0000ffffffff00000000ffff0000ffff
  | 0, 4 => 0xcc00cccccccccc00cc00cc00cc00cc00aa00aaaaaaaaaa00aa00aa00aa00aa00550055555555550055005500550055003f003f003f003f0033003333333333
  | 0, 5 => 0xff00ff00ffffff00ff00ff00ff00ff00ff00ff00ff000000ff00ff0000000000ff0000ffff000000ff000000ff000000f000f0f0f0f0f000f000f000f000f0
  | 0, 6 => 0x30303030303030302020202020202020101ffff0101ffff010101010101010100ffffff00ffffff00ffff0000ffff0000ff00ffffffffff00ff00ffff00ff00
  | 0, 7 => 0x5050f0f05050f0f0505050555555555050505050505050505050000050500000333033303330333030f030f030f030f0303030333333333030303030f0f0f0f
  | 0, 8 => 0xa0aaaaa0a0aaaaa0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a0a0a00000a0a00000555055505550555050f050f050f050f0505ffff0505ffff0505555505055555
  | 0, 9 => 0xf0f00000f0f00000f000f00ff00ff000f000f000f000f000e0e0e0e0e0e0e0e0ccc0ccc0ccc0ccc0c0c0c0ccccccccc0c0c0c0c0c0c0c0c0aaa0aaa0aaa0aaa
  | 0, 10 => 0xf0ff0f00f0ff0f00f0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0f0f000000000f0f0000ffff0000
  | 0, 11 => 0x111155551111555511113333111133331111111155555555111111111111111111110000111100000fff0fff0fff0fff0ff00ff00ff00ff00f0fffff0f0fffff
  | 0, 12 => 0x2222aaaa2222aaaa22222222aaaaaaaa222222222222222222220000222200001515151515151515115511551155115511331133113311331111ffff1111ffff
  | 0, 13 => 0x33003300ff00ff003300330033003300323232323232323230f030f030f030f030303030f0f0f0f030303030303030302a2a2a2a2a2a2a2a22aa22aa22aa22aa
  | 0, 14 => 0x33333333ffffffff33333333cccccccc333333333333ffff33333333333333333333333333330000333333330000000033330000ffff00003333000033330000
  | 0, 15 => 0x44444444444444443f3f3f3f3f3f3f3f3f003f003f003f003c3c3c3c3c3c3c3c33ff33ff33ff33ff33cc33cc33cc33cc3333ffff3333ffff3333cccc3333cccc
  | 1, 0 => 0x5555550055555500555550505555505055554444555544445555000055550000550055005500550050f050f050f050f0505050505050505044cc44cc44cc44cc
  | 1, 1 => 0x55555555ffffffff55555555aaaaaaaa5555555555ff55ff555555555555ffff5555555555555555555555555555000055555555550055005555555500000000
  | 1, 2 => 0x575757575757575755ff55ff55ff55ff55aa55aa55aa55aa5555ffff5555ffff5555aaaa5555aaaa555577775555777755555f5f55555f5f555555ff555555ff
  | 1, 3 => 0x8888888800000000888800008888000088008800880088008080808080808080777777777777777766666666666666665f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a
  | 1, 4 => 0xa2a2a2a2a2a2a2a2a0a0a0a0a0a0a0a0a0a0a0a000000000a0a00000a0a00000a000a000a000a00099999999999999998a8a8a8a8a8a8a8a8888888888888888
  | 1, 5 => 0xaa55aa55aa55aa55aa22aa22aa22aa22aa0aaa0aaa0aaa0aaa00aa00aa00aa00aa00aa0000000000aa000000aa000000a8a8a8a8a8a8a8a8a5a5a5a5a5a5a5a5
  | 1, 6 => 0xaaaa00aaaaaa00aaaaaa0000ffff0000aaaa0000aaaaaaaaaaaa0000aaaa0000aaaa0000aa000000aaaa000000000000aaa0aaa0aaa0aaa0aa88aa88aa88aa88
  | 1, 7 => 0xaaaaa000aaaaa000aaaa8888aaaa8888aaaa8888aaaa0000aaaa8800aaaa8800aaaa8080aaaa8080aaaa5555aaaa5555aaaa2222aaaa2222aaaa0a0aaaaa0a0a
  | 1, 8 => 0xaaaaaaa0aaaaaaa0aaaaaa88aaaaaa88aaaaaa00aaaaaa00aaaaaa00aaaa0000aaaaaa00aa00aa00aaaaa8a8aaaaa8a8aaaaa0a0aaaaa0a0aaaaa0a0aaaa0000
  | 1, 9 => 0xaaaaaaaaaa00aa00aaaaaaaaaa000000aaaaaaaaa0a0a0a0aaaaaaaa88888888aaaaaaaa55555555aaaaaaaa22222222aaaaaaaa0a0a0a0aaaaaaaaa00000000
  | 1, 10 => 0xaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0aaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaaaa0aaa0aaaaaaaaaa88aa88
  | 1, 11 => 0xaaaaeeeeaaaaeeeeaaaabbbbaaaabbbbaaaaafafaaaaafafaaaaaaffaaaaaaffaaaaaaaaffffffffaaaaaaaafafafafaaaaaaaaaeeeeeeeeaaaaaaaaaaffaaff
  | 1, 12 => 0xaeaeaeaeaeaeaeaeaaffaaffaaffaaffaafaaafaaafaaafaaaeeaaeeaaeeaaeeaaaaffffaaaaffffaaaaffffaaaaaaaaaaaaffaaaaaaffaaaaaafafaaaaafafa
  | 1, 13 => 0xc0c0c0c000000000c0c00000c0c00000c000c000c000c000bbbbbbbbbbbbbbbbbb33bb33bb33bb33babababababababaafafafafafafafafaf0faf0faf0faf0f
  | 1, 14 => 0xcc33cc33cc33cc33cc00cc00cc00cc00cc00cc0000000000cc000000cc000000c8c8c8c8c8c8c8c8c3c3c3c3c3c3c3c3c0ffc0ffc0ffc0ffc0c0c0c0c0c0c0c0
  | 1, 15 => 0xcccc8888cccc8888cccc3333cccc3333cccc0c0ccccc0c0ccccc00cccccc00cccccc0000cccc0000cccc000000000000ccc0ccc0ccc0ccc0cc88cc88cc88cc88
  | 2, 0 => 0xccccccccccc0ccc0cccccccccc00cc00ccccccccc0c0c0c0cccccccc88888888cccccccc33333333cccccccc00000000cccccc00cccccc00ccccc0c0ccccc0c0
  | 2, 1 => 0xccccfcfcccccfcfcccccccccffffffffccccccccccccffffcccccccccccccccccccccccccccccc00ccccccccccccc0c0cccccccccccc8888cccccccccccc0000
  | 2, 2 => 0xcececececececececececccccececccccdcdcdcdcdcdcdcdccffccffccffccffccffccff00ff00ffccccffffccccffffccccffff0000ffffccccffccccccffcc
  | 2, 3 => 0xddddccccddddccccdddd5555dddd5555dddd0000dddd0000dd55dd55dd55dd55d5d5d5d5d5d5d5d5cfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcf0fcf0fcf0fcf0f
  | 2, 4 => 0xeaeac0c0eaeac0c0eaeaaaaaeaeaaaaaeaea0000eaea0000eaaaeaaaeaaaeaaae0e0e0e0e0e0e0e0ddddffffddddffffdddddddddddddddddddddddd55555555
  | 2, 5 => 0xeeaaaaaaeeaaaaaaeeaa0000eeaa0000ee00ee00ee00ee00ececececececececececececcccccccceccceccceccceccceaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaa
  | 2, 6 => 0xeeee0000aaaa0000eeeaeeeaeeeaeeeaeecceecceecceecceecceecccccccccceecccccceecccccceeaaeeaaeeaaeeaaeeaaeeaaaaaaaaaaeeaacc00eeaacc00
  | 2, 7 => 0xeeeee0e0eeeee0e0eeeecccceeeecccceeeecccceecccccceeeecccccccccccceeeeccccaaaa0000eeeeaaaaeeeeaaaaeeeeaaaaaaaaaaaaeeee0000eeee0000
  | 2, 8 => 0xeeeeeeeeaaaaaaaaeeeeeeee00000000eeeeeecceeeeeecceeeeeecceecceecceeeeeeaaeeeeeeaaeeeeee00eeeeee00eeeeececeeeeececeeeeeaeaeeeeeaea
  | 2, 9 => 0xeeeeeeeeeeeecccceeeeeeeeeeeeaaaaeeeeeeeeeeee0000eeeeeeeeeecceecceeeeeeeeeeaaeeaaeeeeeeeeee00ee00eeeeeeeeeaeaeaeaeeeeeeeecccccccc
  | 2, 10 => 0xf0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f00ff00ff00ff00ff000f000f000f000f000f00000000000f0000000f0000000eeeeffffeeeeffffeeeeeeeeeeeeeeee
  | 2, 11 => 0xf0f0f000f0f0f000f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f03030f0f03030f0f00f0ff0f00f0ff0f000f0f0f000f0f0f00000f0f00000f0f0000000000000
  | 2, 12 => 0xf0f0f0f0f0f0a0a0f0f0f0f0f0f00000f0f0f0f0f0c0f0c0f0f0f0f0f000f000f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f00f0f0f0ff0f0f0f000000000
  | 2, 13 => 0xf0f0ffff0000fffff0f0fff0f0f0fff0f0f0fcfcf0f0fcfcf0f0f0f0fffffffff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f0f0f0f0c0c0
  | 2, 14 => 0xf3f3f3f333333333f333f333f333f333f2f2f2f2f2f2f2f2f2f2f0f0f2f2f0f0f1f1f1f1f1f1f1f1f0fff0fff0fff0fff0fff0ff00ff00fff0f0fffff0f0ffff
  | 2, 15 => 0xf5f5fffff5f5fffff5f5f5f5f5f5f5f5f5f5f5f555555555f5f5f0f0f5f5f0f0f5f55555f5f55555f5f50000f5f50000f555f555f555f555f3f3f3f3f3f3f3f3
  | 3, 0 => 0xfaaafaaaaaaaaaaafaaaf000faaaf000faaaaaaafaaaaaaafaaa0000faaa0000fa00fa00fa00fa00f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0f8f0f8f0f8f0f8f0
  | 3, 1 => 0xfafaaaaaaaaaaaaafafa0000fafa0000fafa0000aaaa0000faf0faf0faf0faf0faf0faf0f0f0f0f0faf0f0f0faf0f0f0faeafaeafaeafaeafaaafaaafaaafaaa
  | 3, 2 => 0xfafaf8f8fafaf8f8fafaf0f0fafaf0f0fafaf0f0faf0f0f0fafaf0f0f0f0f0f0fafaf0f0aaaa0000fafaeaeafafaeaeafafac8c8fafac8c8fafaaaaafafaaaaa
  | 3, 3 => 0xfafafafaf0f0f0f0fafafafaeaeaeaeafafafafaaaaaaaaafafafafa00000000fafafaf0fafafaf0fafafaf0faf0faf0fafafaaafafafaaafafafa00fafafa00
  | 3, 4 => 0xfafafffffafafffffafafafafafafafafafafafafafaf0f0fafafafafafaaaaafafafafafafa0000fafafafafaf0faf0fafafafafaaafaaafafafafafa00fa00
  | 3, 5 => 0xfcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0fcf0f0f0fcf0f0f0fcccfcccfcccfcccfcccfcccccccccccfcccccccfcccccccfc00fc00fc00fc00
  | 3, 6 => 0xfcfcfcfcfcccfcccfcfcfcfcf0f0f0f0fcfcfcfcccccccccfcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0fcfcccccfcfcccccfcfccccccccccccc
  | 3, 7 => 0xfef0fef0fef0fef0feeefeeefeeefeeefeee0000feee0000feccfeccfeccfeccfeaafeaafeaafeaafdfdfdfdfdfdfdfdfcfcfcfcfcfcfcfcfcfcfcfcfcf0fcf0
  | 3, 8 => 0xfefefafafefefafafefef0f0fefef0f0fefeeeeefefeeeeefefeccccfefeccccfefeaaaafefeaaaafefe0000fefe0000fefafefafefafefafefa0000fefa0000
  | 3, 9 => 0xff00000000000000fefefefefefefefefefefefefe00fe00fefefefefafafafafefefefeeeeeeeeefefefefeaaaaaaaafefefefe00000000fefefcfcfefefcfc
  | 3, 10 => 0xff00ff0000000000ff00f000ff00f000ff00cc00ff00cc00ff00aa00ff00aa00ff003300ff003300ff000f00ff000f00ff0000ffff0000ffff000000ff000000
  | 3, 11 => 0xff00ff00ff00f000ff00ff00ff00cc00ff00ff00ff00aa00ff00ff00ff000000ff00ff00f000f000ff00ff00cc00cc00ff00ff00aa00aa00ff00ff0000ff00ff
  | 3, 12 => 0xff0fff0f0f0f0f0fff00ffffff00ffffff00ffff0000ffffff00fff0ff00fff0ff00ffccff00ffccff00ff00ffffffffff00ff00ff00ffffff00ff00ff00ff00
  | 3, 13 => 0xff88ff88ff00ff00ff80ff80ff80ff80ff55ff55ff55ff55ff55ff5555555555ff555555ff555555ff33ff33ff33ff33ff33ff3333333333ff0fff0fff0fff0f
  | 3, 14 => 0xffaaff00aaaa0000ffaaaaaaffaaaaaaffaaaaaaaaaaaaaaffaa0000ffaa0000ffaa0000aaaa0000ffa0ffa0ffa0ffa0ffa0ffa0ff00ff00ff88ff88ff88ff88
  | 3, 15 => 0xffaaffaaffaaffaaffaaffaaff00ff00ffaaffaafaaafaaaffaaffaaeeaaeeaaffaaffaaaaaaaaaaffaaffaa00000000ffaaff00ffaaff00ffaaff00ff00ff00
  | 4, 0 => 0xffccff00ffccff00ffccff00ff00ff00ffccccccffccccccffccccccccccccccffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ffc0ff00ffc0ff00
  | 4, 1 => 0xffccffccffccffccffccffccffcc0000ffccffccffc0ffc0ffccffccff00ff00ffccffccfcccfcccffccffcceecceeccffccffccccccccccffccffcc00000000
  | 4, 2 => 0xffeeffeeffeeffeeffeeffeeff00ff00ffeeffeeeeeeeeeeffeeffeeaaaaaaaaffeeffccffeeffccffeeffcceeeeccccffeeff00ffeeff00ffee0000ffee0000
  | 4, 3 => 0xfff0fff0faf0faf0fff0fff0f0f0f0f0fff0fff000000000fff0ff00fff0ff00fff0ff00ff00ff00fff0f0f0fff0f0f0fff0f0f0f0f0f0f0fff00000fff00000
  | 4, 4 => 0xfffafffafffafffafffafffafafafafafffafffaaaaaaaaafffa0000fffa0000fff0fff0fff0fff0fff0fff0ffc0ffc0fff0fff0ff00ff00fff0fff0fcf0fcf0
  | 4, 5 => 0xffff0000cccc0000ffff0000aaaa0000ffff00000000ffffffff000000000000fffcfffcfffcfffcfffcfffcff00ff00fffcfffcf0f0f0f0fffcfffccccccccc
  | 4, 6 => 0xffff0f0fffff0f0fffff00ffffff00ffffff0000ffffffffffff0000ffff0000ffff0000fff00000ffff0000ffcc0000ffff0000ff000000ffff0000f0f00000
  | 4, 7 => 0xffffaa00ffff0000ffffa0a0ffffa0a0ffffa0a0ffff0000ffff8888ffff8888ffff8888ffff0000ffff5555ffff5555ffff5555ffff0000ffff3333ffff3333
  | 4, 8 => 0xffffcc00ffff0000ffffc0c0ffffc0c0ffffc0c0ffff0000ffffaaaaffffaaaaffffaaaaffff0000ffffaaaaaaaaaaaaffffaaaa00000000ffffaa00ffffaa00
  | 4, 9 => 0xfffff000fffff000fffff000ffff0000ffffeeeeffffeeeeffffccccffffccccffffccccffff0000ffffccccccccccccffffcccc00000000ffffcc00ffffcc00
  | 4, 10 => 0xffffff0000000000fffffcfcfffffcfcfffffcfcffff0000fffffafafffffafafffff0f0fffff0f0fffff0f0ffff0000fffff0f0f0f0f0f0fffff0f000000000
  | 4, 11 => 0xfffffff0fffffff0fffffff0ffff0000ffffffccffffffccffffffccffff0000ffffffaaffffffaaffffff00ffffff00ffffff00ffff0000ffffff00ff00ff00
  | 4, 12 => 0xffffffffa0a0a0a0ffffffff88888888ffffffff55555555ffffffff33333333ffffffff0f0f0f0fffffffff00ff00ffffffffff0000ffffffffffff00000000
  | 4, 13 => 0xffffffffcc00cc00ffffffffcc000000ffffffffc0c0c0c0ffffffffc0c00000ffffffffaaaaaaaaffffffffaaaa0000ffffffffaa00aa00ffffffffaa000000
  | 4, 14 => 0xfffffffffa00fa00fffffffff0f0f0f0fffffffff0f00000fffffffff000f000fffffffff0000000ffffffffeeeeeeeeffffffffccccccccffffffffcccc0000
  | 4, 15 => 0xffffffffffff0000fffffffffff0fff0ffffffffffccffccffffffffffaaffaaffffffffff00ff00ffffffffff000000fffffffffcfcfcfcfffffffffafafafa
  | 5, 0 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x26083dc06b900098234809c849823483dcd5a94009822383dc2400260809c26e5000982236f5ab4
  | 5, 0, 0 => 0x260781c25a90c5002608d20f6b950500260781bd5a90c598234849e05a90c69ee608d20f5a93e69823483de05a94a6001e07096a4300a5002758d1e06d4d650026088dab35818500260809b93581859823483dfe5a9506002608d1e0430a85002608d20f6b8d650026088dd06390c5002608d1e0430985002347616a430d65
  | 5, 0, 1 => 0x2608d1fe5a9355002608d2236ac8b5002608d2026e48b500260781c243053598234825e05a93e6002608d1e06690c50026088de07090c5002608d16a3587a5002608d1ae3581e50026c8d1e06e4d65002608d2006e4d65002607816a430ba5002608d1e05a89a5002608d155430d65002608d1e05a8a25002758d221430d65
  | 5, 0, 2 => 0x2608d20f6e0d659823488de07210c6002607456a430d6500260781c05a90c5002607816a358785002608d1e05a93d50026e8d20f5a8d65002608d10c35859500276949e06d4d65002607716a4e10c59823485a0f5a95060027a8d21e430d659ee608d2237390c6002607816a430935002608d202358375002608d2236a4d65
  | 5, 0, 3 => 0x2607818e5a9085002607716a420b45002708d1e06d8d6500260781c26e4f05002607815b430d65002347816a35876500260869e06390c5001e05a90c358195002608d2236dcd650027694a21430d650026077166430b45002607816a430355002608d1e05a9445002605a90c358325002608d2233583b50027192de06d8d65
  | 5, 0, 4 => 0x26083dae358185002608d2236ada65002608d20f5a94a5002608d2026e5a650027a8d2095a8d650027b965fb5a90c598234781cd5a90c6002347816a4308e5002608d2236f1a659823484a097816a6002608d20f6b8b45002608d20d5a95050027192e0c5a8d659823488e0f6590c6002608d2026e52959ee608d20f5a94c6
  | 5, 0, 5 => 0x2607096a4302e5002608d1e06550c5002608d2236acd65002608d2026e4d650027b9661e430d65002608d1ff63135500260861e06590c5002608d2236f0d65002608d2226990c5002608d1e05d0745002608d22383dce50023488dab3580a500234809b93580a5002708d20c5a8d65002608d2025a93e5002608d202739b95
  | 5, 0, 6 => 0x2347816a40cd65002608d20f6b88b50022d7816a430d65002608d2236f9ab50026083de07096a59820e7816a430b46002608d16a3dcd65002608d1e03c8d65002688d1f95a90c5002608d2236ad505002608d2026e5505002608d1e05a916500260781c45a8fb59823488e0f6e4b4600260781bd6ad6a50026a8d1f85a90c5
  | 5, 0, 7 => 0x2608d2026590c59ee608d20f5a94b69ea608d20f5a95069ee608d20f5a94a6002608d1e03587c5002608d20f6b0d65002347816a430cb5002608d1e04585350027b966095a8d659ee608d20f7396a6002608d1b9358215002608d1e05d10c5002608d1ab3581b5002608d20f6fcd65002345a90c358305002608d20d6e4d65
  | 5, 0, 8 => 0x26080de05a93e5002607816a3f8d65002608d22382cd65002608d20f3583a5002608d16a430af500260781c65650c5002608d2226e4d6500260781664e10c5002608d20f6b9325002607810c358575002608d1fe6310c500260781c06b90c5002607718e5a90c5002608d22083cd65002608d20f6fd505002738d223430d65
  | 5, 0, 9 => 0x2608d2236acb45002608d2026e4b450023478161430d650026078166420b450027b8d1f75a90c5002608d2236ad8850023483dae3580a5002608d20f705ae5002347810c358555002608d16a430955002608d20f6b9a6500260781c25a8745002608d2236810c500260815e05a9385002608d1e0720f059ee608d20f5a9506
  | 5, 0, 10 => 0x98234879e04f90c60026083dd05a9385
  | 6, 0, 0 => 0x2608d1e06d9504318009ca347816a5190c6002608d1e05a8941d18008d1e05a90c2f80a6002608d2057816a54180098234825fb7816a60026b8d1e05a8c81d18009820f5a8f635818600260979e05a90c35980098234780fd35853600260911e05a8b41d180098234781a75a90c6002608d1e05a90c2d18008d16a430d60b80a6002608d1e05a90c1318008d1e06b90c3580a6
  | 6, 0, 1 => 0x2608d20c5a90c359800982347816a430e760026b8d1e06716a431800982347816a3584a6002608d1e0430d214d80098234825e05a9506002608d1e05a90c2498009823483dae3d8d66002608d22362154431800982347810c3a0d66002718d1e05a947409800002608d20f6b8d65002608d1e05a9381d1a608d1e06310c3588b7002608d1e05a90c3a980098234781a65a9356
  | 6, 0, 2 => 0x2608d1e05a93743180098234781a6430456002608d1e06d8fb359800982347e56a430aa6002608d1e05a92243180098234781aa5a8d66002608d1ff7816a4d58009823488de06210c60026088de06990c061800982347816a430e46002608d2025a90c2d1800982347816a5010c6002347816a4d4d60298009ee3475d6a430d66002608d16a430f135980098234781ab6996a6
  | 6, 0, 3 => 0x2347810c2d053029800982347817e4303d600260781a6430a6061800982347819b5a90c6002608d1e05a939431a608d20c7816a430b47002607816a430d606180098234825e0358536002607816a4305c06180098234781965a90c6002608d2235510c2d18009823488da64302e60026094de0565504318009823474d6a430d6600234781ab5a8d6029800981e07416a4e10c6
  | 6, 0, 4 => 0x2608d22376d0c359800982345a90c1702e6002347fd6a430ac02980098234781ae430d669ea608d20f5a90c359c00982537818e5a90c698234879e0430d622dc0098234781755a8746002608d1e05a93e279800982347816a22c7469823483de05a93e359c0098234865e0430d66002609696a430d60cd8009823483de07396a6002608d1e05a90c18d800982345a90c398246
  | 6, 0, 5 => 0x2608d1e05a950485800982347816a430de6002608e9e05a90c211800982347816a430be6002608d1e05a90c385a608d1fe7816a5410c79ee719823483d6a359e608d1e05a90c22c457002608d1e06590c3c1800982347816a430a76002608d1a6430a60b9800982347810c358826002718d2087816a3598009824b781a65a90c6002608d1e05a926431800982345a90c3582e6
  | 6, 0, 6 => 0x2607816a430b40018009da34781605410c6002608d1dc5a8d61d1800982347756a430d66002608d1e97816a359800982347816a540266002608d1e06256a431800982377810c3584f6002608d1e05a90c11d80092de05a90c3580a6002608d1f95a90c2b180098234781965650c6001e05a95043018029800982025a90c358186002608d20f7416a54180098234781bc5a8d66
  | 6, 0, 7 => 0x26088d54430d60618009da5278160430d6600260966097816a3598008d1e06756a4300a6002345a9504302e029800982347816a4d4d66002608d1e05a8c11d18009823f7816a430d6600260781905a90c06180098234781cc5a90c6002608d21e825e0359a608d1e05a90c358977002608d1e06210c14d8009fe607816a2d074600260781a6430530618009825c7816a430d66
  | 6, 0, 8 => 0x982588d20f5a90c359c0098234855e05a90c6002608d22378196431800982347816a33c746002608d1905a90c0b980098234781ab5a8d66002608d15a430d60b9800982346990c14c2e6001e0430d614c18029800982347816a430c260027b8d1fb75d6a431800982527816a430b46002608d2236a10c3598009fe2c7816a4308b6002658d1e05a90c2218009823478118430d66
  | 6, 0, 9 => 0x260795e05a90c359800981fb7816a43018600260915e05a90c359a7b9823483da65a90c7002608d2216d56a359800982347816a430dd60027b8d1d75a950431800982347810c2d053600234430d614c2e02980000260781c25a90c5002608d20c5a950431800982347810c14c4c6002608d1e05e96a4318008d1e05a8741940a6002608d1e06310c2d18009fe607816a4f90c6
  | 6, 0, 10 => 0x2608d1ff7656a431a7b982347816a4f90c700260951e06396a4318009823478168430d660026090de05a90c2d1800982347816a4ccd66002447816a430b4029800982345a90c3584e6002608d1e06590c299800982347fd6a430ac6002608f5e05a90c3598009823477d6a430d66002607816a430942118009823483de05a85c69823483de05a938431c009fe2c7716a430d66
  | 6, 0, 11 => 0x2608d1e05a90c2198009c634781a65a9026002608d2236ad543598009824b7816a430d66002608d1e05a8d60818009ee3475d0c358536002608d20c5a8fb3598008d1e05a9384300a6002607816a5410c061800982348310c358536002608d1e0430e714d800982347ed6a4302e6002608d1e062d0c359800982347810c358296002347816a43094029800982347fd835a90c6
  | 6, 0, 12 => 0x2609496a430d60b9800982347816a3b0656002608d223781ab359800982597816a430b46002608d202781b9359800981e06310c358186002608d21e7810c2d1800982347819d5a90c6002608d16a5410c0b98008d20f7816a5400a6002608d1e06b95043180098234781c45a90c6002347816a430db015800982347816a430d16002608d1e072db55a980098234781935a90c6
  | 6, 0, 13 => 0x2608d1e05a90c175800982348016a430d66002608d22369983431800982347808b1d0536002608d18c430d60b9800982347816a5310c6002608d1e070d6a431800981e05a921430186002608d1e05a8d60e58009d2608d223430d66002347816c430d601d800982347816a430b96002608d1e059908359800981e0430d614c186002608d20f5a92d3598009823478196430536
  | 6, 0, 14 => 0x2607818e5a90c0618009ee348756a430d66002608d1e0430be14d800982345a9214302e6002608d16a430d60bd8009ee5975d6a430d66002347816a4308b0298009b2347816a430d669823483de06e56a2d1c009823488d52430d660027b8d21e75d0c359800982347816a54135600260931e05a8fb2d180098234430d614c2e600260969d05a90c22d800982347816a1d0656
  | 6, 0, 15 => 0x2608d1e05a90c251800982347816a540b06002608d1dc6996a43180098234781b9414d66002608d1e06290c3598009ae347816a430c869823488de05a93e431c00982347816a430b76002608d1e06856a43180098234781ab5a9506002608d1e05a9471d18009823478166430d2600260911e05a90c2d1a769823488dd0430d679d6608d2237810c359c00982407816a430b46
  | 6, 1, 0 => 0x2605a90c22c2e06180098234895e05a90c60026094de05990c3598009823478135358536002608d18e5a90c0b98009823483d6a3d88b600260879e0430d6061800982347816a358756002608d1f15a90c359800982347816a4e10c69823483de05a90c305c00982347816a4b90c6002608d1ea5a8d61b9800982347818c4d4d669ee608d20f5a90c359e7f9820f7816a430b47
  | 6, 1, 1 => 0x9ee608d1e06d90c359c00982347816a4f0d66002608d20f7816a54180098234781ab3585360027698234781b5359a608d20f7816a430cf70026d98234781b93598008d1e05a90c3040a6002608d22383db93598009ee345a90c358316002608d1e06f9ab5a98009823e7816a430b46002607816a430450618009fde05a90c2d00a6002347716a430d6029800982347816a4d90c6
  | 6, 1, 2 => 0x2608d1f57816a43180098234781a55a90c6982347e5e05a950431c009824b7816a5410c6002608d1e05a90c19d80098234781bb5a90c6002347816a430cf029800982347816a4c8746002608d1e05a908349800982347816a38c746002608d16a430450b98009c6347816a408d66002608d172430d60a1800982595a90c3582e6002357816a430d6025800982348790c3582e6
  | 6, 1, 3 => 0x27f8b1e05a8d61d18008b1e05a90c35800600260949e06756a4318009823488d83430d6600260931e05a8fb2f980098234781755a90c6002608d1e05a90c22d800982347816a440d66002608d16a430d61bd8009824c5a8fb3582e6002608d1e05a93a1d180098234781b55a8b46002608d1ff430ac14d800982347816a5409b6002768d1e06d560359800982347fd8c430ac6
  | 6, 1, 4 => 0x260931e05a9384318009823478194430b46002607816a430d6031800982347816a31474600234781a65a874029800981e05a90c358506002608d1ef5a90c3598008d1e05a902358036002608d1e05a9291d18009824b7816a3ecd660026092de0430d614d8009ee608d2236990c6002608d1e05a90c0d9800981e05410c14c186002608d1e05f56a4318009823483d6a5412d6
  | 6, 1, 5 => 0x2608d1e06e4f02d1800982347816a430c16002608d1e05a8841d1800982347816a35880698234825e05a8d622dc00982347816a4d0d66002608d1e05a90c2ed8009fe607816a430b46002608d1dc5a90c359800982348096a4308b6002607816d430d60618009823478119430d66002608d21f7810c359800982347817e5a8746002608d1e06750c14d800982345410c14c2e6
  | 6, 1, 6 => 0x2608d1e05a90c33d8009da608d221430d66002608d2235510c22d800981e05a912358146002608d1e01d06514d800981e06d56a3581869ee608d20f5a950431c0098234851e05a90c6002607816a4303d0618009823478166430b46002608d1e05a90c245800982337816a430d66002608d1e05a90c2cd800982347817c5a90c6002768d1e06d10c35980098234781c85a90c6
  | 6, 1, 7 => 0x2608d1e04309414d8009da3488560430d66002608d1e05a90c1218009ae347810c320536002608d1e05a8a0171800982347816a430c4600260911e0430b414da608d1e07416a4f90c7002608d1e05a90d359800982346d56a3582e6002608d1f77816a431800981e05a90c358716002347816a43065029800981e05a8b41d0186002608d16a4303d0b98008d1e04308b14c0a6
  | 6, 1, 8 => 0x9ee608d20c5a90c359c00981e05a93e430186002608d1e05a9082d180098234781795a90c60027f981e06596a431a608d2167816a5410c7002347816a51d0c029800981e05a90c358106002608d2215a90c2d180098234781384305369823483dfe5a90c359c00982347816a430d06002718d1e05a950409800982345a8b41d02e69823483de05a9502d1c009823483dae5a8d66
  | 6, 1, 9 => 0x2607816a3ecd603d8009823483de05405360026078166430d60618009825a7416a358746002738d1e05a90c359800982347816a50d0c6002608d1e07396a1d1800982347816a4a8d66002608d1e06990c2c5800982347816a430606002607810c14c45061800981e06e4f0358186002608d1e05a90c1a580098234781a65a8746002608c9e05a90c3598009823483d6a418d66
  | 6, 1, 10 => 0x2608d1e05a94e431800982345990c3582e600260969dc5a90c359800982347816a4305e60027f981e05a90c2f9800982527816a4308b6002608d10c14c450b9800982346e4f03582e6002608d1e06496a4318009c63478102358536981e07416a430fb2d1c008d1e05a8d61d00a6002608d16a4f90c0b98009aa347816a430c86002347816a540a00298009c6347816a358776
  | 6, 1, 11 => 0x27f8b1e06996a431800982347716a5410c6002608d1e05a90c1958009816a358740b8186002608d1e04308b14d800982347816a430e56002608d1e06d90c2d180098234781b955cd66002688d1e05a90c3598009ae347e9e05a90c6002608d1e05a8fc359800982347818c4308b6002347816a4c90c0298009ba347816a430d66002347816a430e3029800982347816a5401e6
  | 6, 1, 12 => 0x260969d05a90c3158009816a430e30b81869820f80de05a90c2d1c009823483d6a4c8f66002608d1e06156a431a608d20f7816a430c57002608d2097816a2d1800982347816a4ed0c6002608d1e05a90c2fd800981e05a9083581869ee3475d6a430d622dc0098234781915a90c6002347816a4e90c029800982347816a4305b6002608d1e05a950411800982215a90c358186
  | 6, 1, 13 => 0x27f981e0430b414d8009da347810c35856600260911e05a90c251800982347710c358536002347816a430c5029a608d1eb7816a430d67002608d1e05b90c359800982345a9083582e6002347816a4a50c02980098234781b93587e6002608d1e05a90c1018009823488de0698746002608d20c6d90c3598009823483d6a3587b6002608d1e05a947431800982557816a430d66
  | 6, 1, 14 => 0x2608d20f6b90c359800982347816a430c06002608d20f7816a4f9800982347816a540a060027b8d20975d6a359800982347816a4790c6002607816a430d2061800982347816a5090c6002347817e5a90c029800982347811a358496002608d1e06d59d5a980098234781a6430286002608d1e0430c114d8009825378159430b4600260911e05a93843180098234781b8430d66
  | 6, 1, 15 => 0x2608d1e06656a431800982347816a428d66002608d16a430d20b9a7a9da347816a430d67002608d1e0430cf14d800981e06d90c3581860026078159430d6035800982597816a4308b6002608d1e0698a61d18008d1e05a90c2100a6002608d1e06e96a4318009fe577816a430d66002347816a430c801180098234879e04308b6002608d1e05a8d61d1800982347816a1d05c6
  | 6, 2, 0 => 0x2347816a430da0298007816a430b40600a6002608d1e05950c359800982345a90c3581f6002608d1b6430d60b9800982347816a5150c6002608d1e065d6a431800982347816a4308a600260825e05a8d6061800982347816a430856002608d1f85a90c359800982347816a4c90c6002608d1e05a90c38d8008d1e05a90c2d40a6982347e5e05a93e431c00982347816a328746
  | 6, 2, 1 => 0x2608d2095a8d60b98009da3478160430b46002607816a5450c061a608d1e05a9353588b700260965dc5a90c359800982345a90c3582d6002608d1e05a93a4318009823483d6a3d0d660027b982348790c3598008d1e05a9501d00a6002608d1e05a90c0f98009823488dd06990c6002608d1e0430d60e1800982348096a35874600260935e05a9384318009824c7816a3ec8b6
  | 6, 2, 2 => 0x2608d20b7816a359800982347916a430d66002608d1e05a929431800982347816a2b8746002608d1e0731b64318009823488d54358746002608d1e05a8eb3598009825a741a65a90c6002608d1e06416a1d18009fe2c7816a430d66002345a90c2d02e029800982347816a4550c6002608d1e05a90c389800982347817f5a90c6002608d1e06987414d800981e05a90c380186
  | 6, 2, 3 => 0x2608d20c5a90c2d18009824b7816a420d66002769823478196431800981e06216a4301869823483de05a950519c00982347817e5a90c6002608d1e07196a431800969d05a90c3580a60026094d59430d60b98008d1e07396a4300a69ee608d20f6e56a359c00982037816a430b4600234780d61d053029800982347816a358616002608d1e05a90c3158008d1e06996a4300a6
  | 6, 2, 4 => 0x2608d1fb7816a1d1800982346216a4302e6002606996a4302e061800982348096a4a50c6002608d1de5a90c3598009fe607816a430946002608d1e05a90c2f1800982348859d5a90c69ee608d1e05a94c431e608d1ff5a90c2b08b7002608d20f6996a3d98009823b7816a430d66982317816a430fb359c00982347816a43084600260965e05a90c3118009ee3475d6a430b46
  | 6, 2, 5 => 0x2608d1e06d56a22d8008d1d75a90c358016002608d1e05d96a359800982347816a43cd660023483d6a3d8d60298009d9e05810c358186002608d1e0430d61ad80098234781a05a90c6002608d1e05a90c2d5800982347816a430ce6002608d1e0430d6109800982347810c194536002608d215825e05a98008d1e05810c358026002608d1e05a90c2e18009fe607816a4e10c6
  | 6, 2, 6 => 0x2608d1e06b90c2d18009824c7816a3587960026092de06d90c359800982527816a3587469823483de05a93e2d1e7a9823488d6a430d67002768d160430d60b9800982527816a430c06002608d1e051d0c14d800982347816a47d0c6002608d1e05a9501d1800981e069d6a430186002608d1e05a90c369800981e05a90c2d0116002607816a430b40618005a90c3582e0600a6
  | 6, 2, 7 => 0x2608d1e35a90c35980098234780d61d0536002607816a430e304da608d20f7816a5413879ee608d20f7816a541c009823478150280536002608d1e06996a43180098234781ab6216a60027b75d6a430d60618009820c5a90c3581860026092de05a90c2f5800982347818c3587469de608d1e06996a431c008d223781a64300a600260891e06996a431800982345a90c2d02e6
  | 6, 2, 8 => 0x2608d1e05a90c37d8009fde05a90c3581a600234781a6430a6029800982345a90c3902e6002608d1e05a9352d180098234781664308b6002608d2267816a4318008d1e05a90c3580a6002347816a4305c02980098234781b93c08b6002608d1e07056a43180098e347810c358516002608d1e05a9211d1800982347816a4bd0c600260969d05a90c35980098234781ce5a90c6
  | 6, 2, 9 => 0x2608d1e06ad6a2d1800982347818e5a8746002608d1e0430d614980098234780f03583769823484de05a93e431c0098a345a90c3582c6002608d2026996a4318009e2347819c5a90c6002608d1e063d6a431800982347816a4c50c600260781965a90c06180098234781b05a8d66002608d1e05a90c0f18009823478132430536002608d1e0430e314d8009fe2c7816a5410c6
  | 6, 2, 10 => 0x2608d2015a90c35980098234781985a90c6002605a90c3582e061800982347816a52d0c6002608d1965a90c0b9800981e06b90c358186002608d1e05a90c3618009823483d6a3d8d66002608d1e04e90c14d800982347816a5290c6002607816a22c74061800982347815c358746002608d1e05a930431800982347816a430686002608d1715a90c359800982347816a430896
  | 6, 2, 11 => 0x2608d1ae430d60b98008d1e06990c14c0a6002608d1e069963431800982348856a4308b6002608d1e04a50c14d800982345a88b1d02e600260965e05a8d61d1800981e05a90c2f81860027f981e05990c2d18009823488da65510c6002608d21e780d61d1800981e05a90c3841860027f8b1e0430d614d8009823477166430d66002348096a430d60298009fe607816a430c16
  | 6, 2, 12 => 0x9823488dab359400002608d2026e4d65002608d16a430be0b9800982347817e43053600260939e05a90c3598008d2235510c3580a6002608d223781a6431800982347816a4303f6002608d1e05a9332d1800982347fd6a4b50c6002608d1e05a90822d8008d1e06416a4300a6002608d20f7696a359800981e07418e5a90c6002608d1e0430c514d800982347816a1d0456
  | 6, 2, 13 => 0x2768d1e067560431800982347a10c3584d6002608d20a7816a359800981e05a90c3580e6002608d1e06990c265800982345a9500b8266002608d1e05a93e281800982247816a430d66002718d1e06d9023598009824b7816a430b46982347816a430d6049c00982347810c210536002608d1e06310c321800981e05a935358186002608d223781ce43180098234781a25a90c6
  | 6, 2, 14 => 0x2608d20f5a8f935980098234781875a90c60027f981e05a9082d180098234811e05a8d66002608d1dc5a90835980098234781a6430a660026094de0430d6161800982347816a4750c6002608d1e05ed6a431800982345a9353582e6002608d1e0430b814d8009823488d0c3585a6002608d1e05a90c359800982347816a4305c600260781ab5a8d6061a7b9823483d6a540d67
  | 6, 2, 15 => 0x260931e05a93a3ed800982345a90c3587d6002608d1fc7816a43180098234781501d053600260965d05a90c3598009824b8316a430d66002608d1e06d90c22d8009823483da85a8d66002608d1e05a90c329800982346ad6a3582e6002608d1e06e4f9359800981e0430b414c186002608d21e7410c3598008d1fb7816a4300a6002608d1ff5a90c259800981e06396a430fb6
  | 6, 3, 0 => 0x2608e1e05a8d61c1800949e05a90c3580a6002608d1e05a90c11180098234781a66310c6002608d1dc5a90c349a7b9823483d6a418d67002608d2097816a22d80098234430b414c2e6002608d1e05a9494318007816a430b4028096002347816a5410c029800982348096a430d66002608d1e05a90c095800981ff5a90c2b018600260949e06996a4318009825a7416a5410c6
  | 6, 3, 1 => 0x2608d1e05a8740f58008d1e06310c3580a6002608d1e05a90c2b98009823488d54430d6600260969d0430d614d800982347818a430b46002608d1e07390c14d8009823489d835a90c6002608d1e0430d61b180098234781905a90c6002608d1e06116a431800982347815a430d66002608d1e06990c14d8009823483de06b8d66002608d1e05a90c30d800982347816a430d36
  | 6, 3, 2 => 0x27b982348256a359800982347816a4308d60026092d6a430d60b9800982347816a430346002608d1e05a90c325a608d1e075d6a4f90c7002347810c35853029800981e06756a430186002605a9504302e061800982347fde06310c6002608d1e05a87419180098253781594308b6002608d2065a90c359a7b9823483d6a430b47002608d20f5a9503d9a608d1e05a90c33c8b7
  | 6, 3, 3 => 0x2718d1e05a9022d1800982347ede05a90c6002607816a1d0650618009823483cf6358536002608e5e05a90c22d800982346756a4302e6002608d1e05a93c2d1800982347b96a430d66002608d1ff5a9352b1800982347816a46d0c69823483de06396a431c0098234781a65590c6002608d1e05a8d609d8009823478167430d66002608d1e15a90c3598008d1e05a9214300a6
  | 6, 3, 4 => 0x2608d1e0430d6151800982347816a4f874600260965e06996a4318007816a4308b0600a60026094de05650c30580098234781b2430d66002608d2175a92d4318009823488d64430d66002608d1e77810c359800982347816a4a10c6002608d21e781a64318008d1e06396a4300a6002608d1e05a94e421800982347819e5a90c600260430d614c2e061800982347816a4305f6
  | 6, 3, 5 => 0x260949e05a90c3598008d16a4308b0b80a6002597816a430d6029800981e05a90c250186002608d1e0598d61d18009823489a1e7810c6002608d16a3d8d60798008d21e7810c3580a6002607816a430b4025800982347816a5410c60026b7816a430c80618009da34781604308b6002608d1e01d053115800982347816a4308c6002608d16a1d0650b9a7a98234781a65a90c7
  | 6, 3, 6 => 0x2608d1e06590c291a608d22383d6a430b470026b8d16a430c80b9800982347c1e05a9506002608d16a430b70b9800982445a90c2d02e6002608d1ed5a90c20d8009824c781a65a8fb6002608d1e05a90c21d800982347816a430626002347816a43045029a608d2317816a5410c7002607816a4e10c061a7b98234781b8430d67002608d223781904318009c6348316a408d66
  | 6, 3, 7 => 0x2608d1e05a921431800982348316a4308b6002608d2025a950431800931e05a8fb3580a6002608d1e05a907359800982347810c358536002608d16a4e10c0b9800982347810c17053600260841e05a90c3598009aa347816a430b260026083de05a950061a608d223781b9430b47002608d1e06f96a431800982345a90c2502e6002608d1e06916a431800982347818c430d66
  | 6, 3, 8 => 0x2608d223551504318009fe607816a430c560027f8b1e05990c359a7b9823488d6a5410c7002608d1e06990c06d8009823483d6a5402e600260949e05650c359800982348856a358746002617816a430d605d8009823478181430d669ee608d1e05a90c38dc00981e05a8e31d0186002608d1e069962431800982347716a430b46002717816a408d60618009ee3475d6a4308b6
  | 6, 3, 9 => 0x2347816a430d9029800982347810c14c44600271982347816a4f9800982347816a430a16002607816a4308b061800981e05a910358186002608d1e05a8741b58008d1e05410c14c0a6002608d1e05710c359800982348090c358536002608d1e06396a431800981e0739c25a90c6002718d16a408d60b9a7b9c2347816a430d67002608d1e06e5293c1800981e0709a65a90c6
  | 6, 3, 10 => 0x2608d1e05a927431800982347816a430c76002608d1e05a90c115800982347816a540656002608d1e06d5a65a980098234781c25a90c6002608d1e05a8d21d1800982345a90c22c2e6002608d20d5a90c359800982597816a430d66002608d1e06b90c22d80098234879e0430d66002608d1e06410c14d800981e05a90c3582b6002608d1e07396a3cd80098234781b651d0c6
  | 6, 3, 11 => 0x234781b55a8d60298009c634781b45a8d66002607816a430c106180098234781bf430d66002347816a4303d0298008d1e25a90c3580860027f8b1e05a908359a608d20f7816a430c67982347816a430e322dc00981dc5a90c358186002608d1e05a941431a608d2097816a430b4700260781c26e56a43180098234781b6358746002608d1e0430c914d8009ee3475d6a430cf6
  | 6, 3, 12 => 0x9823483de05a950321c00982345a913430d66002608d16a430c10b9800981e05a90c33c186002608d1fb7810c14d8008d1e05a8b41d00a600260949e05a9504318009fe605a90c2d02e6002608d1e05a93522da608d1e05a9504301179da608d2237810c2d1c00982347816a43023600260931e05a8fb359800982347496a430d66002608d1e06997e4318009823483de05a9386
  | 6, 3, 13 => 0x2608d21a781a6431800982107816a5410c6002608d1e0739234318009825378159358746002608d1e05a917431800982345a90c358216002608d1e06e5a63c1800982347818c5410c60027f8b1e05a90c3498009823488de06390c6002608d1e06992343180098234781ab5a88b69823483de05a93e431c00982347816a430d56002608d154430d606d800982348a1e05a8d66
  | 6, 3, 14 => 0x2608d16a450d6099800981e07096a430d6600260949e0430d614d800982347816a430d96002347816a4f90c029800981e05bd6a430d66002608d1e05a90c351a608d1e0739c95a90c7002608d1e06a56a359800982347816a4f8f06002608d1e0739b93c1800982347816a4fd0c6002688d1e05a90c2d1800982345a90c33c2e6002608d1e05410c14d80098234781a65990c6
  | 6, 3, 15 => 0x2608d1f2781a6431a7b98234781ce5a90c70026078170430d605580098234781885a8746002608d1e05b50c359800981e06996a1d01860023478166430d6029800981e05a911430d66002608d1e07156a431800982187816a430b46002347810c14c450298009c64b7816a408d66002608d1e05a94f4318008d1e06e4f03580a6002608d1e05a92b3598009823478180430d66
  | 6, 4, 0 => 0x2608d1e05a8d612d80098234781b55a8d66002608d2216996a4318009824b7816a4308b6002608d1e05a90c191800982346996a1d02e6002608d1e05a90c0f58009823478121430536001e05a8d61d018029a719823483de05a8b4700260965fb7816a431800982518d1e06990c60027198234781b635980098234825d05a8d66002608d21e7ede0431800982347810c3a4456
  | 6, 4, 1 => 0x2608d20c5a947431a7b982347816a5290c7002348856a430d6029800982347816a430906001e05a90c38c18029800982347816a2d0746002345a8d61d02e029800982597816a5410c6002608d1e05a90c319800982345a90c2b0226002608d1e06b10c359a608d1e07396a430377002608d21e781504318009da3478160358746002608d1e06996a42180098234781c75a90c6
  | 6, 4, 2 => 0x2608d2207810c35980098234781bf5410c6002608d1e05a90c119800982347816a3a8746002608d1e05a909359a608d22c83de05a9507002607816a43065061800982347810c284536002607810c22c53061a7b982347816a52d0c7002608d1e06b50c3598008d1e05a9083580a69824a8d20f7816a359c009823478169430d66002608d1e06390c14da7a982347816a5410c7
  | 6, 4, 3 => 0x2608d10c22c530b9800982347816a4f90c6002608d16a430e50b980098234781a35a90c6002608d1e05f90c205800982597810c358536002608d1e06d5593598009c2347816a408d66002608d1e06356a4318009824c7816a540fb6002608d1f85a90c2d1800982347816a430666002608d16a3f0d60b9800982347b1e05a90c6002608d1e8781a64318009823478194430d66
  | 6, 4, 4 => 0x2608d2236ad6a359800982347816a430ad6002607816e430d606180098234809b95a8d66002608d22355d0c359a608d20e7816a430d67002608d1e05990c359800982347816a4710c6002608d1e06d9a6431800982347810c14c456002608d1e06e4f0359800981e05a947430186002608d16a430650b98009ee3475d6a358746002607996a430d6059800982348316a358746
  | 6, 4, 5 => 0x260781c25a95043180098234781b93b8d66002607816a35874061a60962347816a5410c7002608d1e06596a1d1800981e05a95028018600234781b6430d602980098234825e06996a600260931e03ecd614d8009823488de04303d6002608d1d2430d614d800982345a9474302e6002608d1d35a8d61d18009fe2c7816a430b46002758d1e05810c3598008d1e05a90c3480a6
  | 6, 4, 6 => 0x2609661e7810c359800982347816a3583b6002608d1e06b8d61d1800982347816a540f36002608d16a540a00b9800982347a9e05a9506002608f1e05a90c2d1800982347816a358736002608d2297810c35980098234781b958cd6600234825e05a8d6029800982346990c0b82860026b8d1e05a9464318009fe507816a430d66002608d1e05e0d61a980098234809b93c0d66
  | 6, 4, 7 => 0x9823488de06990c22dc0098234781865a90c6002608d1e05a908359800982347816a2f8746002718d1e05a90222d800981e05a90c38cb46002608d22383da6431800982347816a29c746002608d1e045d0c14d8009ee348216a430d66002608d2215a90c359800982347810c2983d6002607816a4c90c06180098253781a65650c6002607816a430e3061800982345a8d61d02e6
  | 6, 4, 8 => 0x2607816a430e20618009c6608d20c5a8d66002608d1e05a9503e1800982347816a4306d6002608d16a4c90c0b9800982348896a430d6600260911e06396a43180098234781b55a9506002608d16a430e30b98008d1e05a90e358066002608d1e06b9324318009ea3475d6a430d660025378159430d6029800982347816a3f4d66002607816a4e90c0618009da34875e0430d66
  | 6, 4, 9 => 0x2608d1fd7816a4318008d1e06216a4300a6002607816a430c5061800982347816a4950c6002608d1e05a9503fd8009823488559430d66001e06996a430180298007816a430d62d80a6002607916a430d6061800981e05a929430186002608d16a4e90c0b98009ee608d20f5a95069ee608d20f5a90c33dc0098252781b55a8d66002608d1e06dd6a359800981e05a9594e10c6
  | 6, 4, 10 => 0x26b8d1e05a90c23d800981e05a90c210186002608d16a430c50b9a608d20f7816a430b47002346996a4302e0298009a6347816a430c86002608d16a4a50c0b980098234781b6430d66002768d1e069960431800981e05f96a430186002608d1e06d4d614d800982347f96a430ac60027f8b16a430d60b9800982347810c14c3d6002608d1e072d6a431800982347816a430d26
  | 6, 4, 11 => 0x2608d2097816a3598009823488dab430d66002608d1e05a9211fd8009824b7816a51d0c6002608d17e5a90c0b980098234809b9430d66002608d1e05a9244318009825a7416a430b46002608d1dc5a90c22d800a02607816a430b46002608d1e06e5503c1800981e05a90c2d0846002608d1e05a90c2f580098234781775a8d66002608d1e0430d60e980098234780b41d0536
  | 6, 4, 12 => 0x2608d1e05a95143180098234831a65a90c600260931e05a9083598009823486d6a430d66002608d1e06995d431800981e05a90f358186002608d1e05a9504158009825278166430d66002608d16a430840b9800982347816a430dc698234845e05a950431c00982347816a4810c6002347816a430b4029800982347fd6a2b0746002608d1e059950431800982348a96a430d66
  | 6, 4, 13 => 0x27f981dc5a90c2d18009823483d6a3d8b46002608d20f7816a4c9800982477816a430d660026092de05a8d61d18009825378159430d66002608d1e069166431800982365a90c3582a6002608d1e05a90c381800982347816a4f8fb69ee608d1e05a950431c00981e05a9501d0186002608d1e04f90c14d80098234781735a90c69ee608d2236e50c359c009ee3475da65a90c6
  | 6, 4, 14 => 0x261981e05a90c2d1800981e05a90c358b66002608d1e0430d6075800992347816a358726002608d2215a9504318009823483de05a93a600260781af5a90c2d1800982347819d5a8746002608d16a540740b9800982345a90c3581c6002605a90c2d02e0618008d20c5a90c3580a6002608d22383d6a541800982347816b430d66002608d1f37816a431800982347810c2b4536
  | 6, 4, 15 => 0x982347ede05a90c22dc00982347816a43041600260781ce5a90c061800982347816a430d76002608d1e05a8b91d18009fe497816a430d660027f981e06396a431800981e35a90c358186002608e5e05a90c359800982528856a430d6600260780d61d053061800982347816a541086002608d1e06216a431800981e06996a430186002608d1e05a935321a608d20f781965a90c7
  | 6, 5, 0 => 0x2608d1ce5a90c0b9a709823483de05a8d67002607810c38c53061800982347816a5350c6002608d0d61d0530b9800982347816a42cd66002607816a430df061800982346996a4302e60026092a347816a54180098234781ae6990c6001e05a90c358180298008d1e06596a4300a6002608d1e07296a431800982347816a430436002607416a430d602d800982347816a4845c6
  | 6, 5, 1 => 0x98234781c16b90c6002608d1e0420d614d80098234781bc6996a60026f9823483d6a3598009da3478160430d66002347816a22c74029a608d20f7816a430be70026094de064159431800982348850c358536
  | 7, 0, 0 => 0x26094de05a90c358187002607816a430d60600a700265982347816a430d67002608d2237816a5410c7002608d22c7816a358747002608d1e05650c358537002608d1e05a90c3d8b47002608d1e05a90c358567982347816a430d62d08b8002608d1ff7816a35874700000982347816a430b46000008d16a430d60b80a6002608d1e05a956430d67002347816a430fb3580a7982347816a430d622c1880026b982347816a4308b7
  | 7, 0, 1 => 0x2608d2237810c358537002608d1e05a950430a67002608d1e07416a430d670026094e345a90c3582e7002608d16a430d60b80a7002608d1e05a90c358517002608d1e075d6a4308b7000009ee3475d6a430d66002608d1e05a9214308b700000982348316a430d66002769823478160430d67002608d1e05a90c358657002608d1e0430d622c537002608d1e06e56a358747002608d1e05a90c22c887002608d21e7816a430d67
  | 7, 0, 2 => 0x2607816a430f6358187002608d1e06996a430c879823483de05a90c358c88002608d1e05a95e430d6700000981e05a90c358186002608d1e05a960430b470027f8d22c7816a430d670000098234781965a90c6002608e2347816a358747002608d1e05a90c3584f70026f982347816a430d6700260912347816a4308b7002608d1e0430e9358537002608d1e05a947430d67002608d1e05a90c4088b7002608d16a430d60b8247
  | 7, 0, 3 => 0x2608d1e05a950430537002608d1f67816a430d67002347816a430d63200a7002607816a430d606014700234789e05a90c3580a700000982345a90c3582e6002608d1e07556a430d67002608d1e05a962430d67002608d1e05a90c3ecd670000098234781ae430d6600000982347816a22c746002608d1e05a950358a07982347b5e05a90c3588b8002608d1e0430d6298537002347816a430d60280770027b9823475d6a430d67
  | 7, 0, 4 => 0x2608d1e06996a5510c7002608d22e7816a430d670026096a347816a358747002608d1e0430d614c4970027198234781b95a8d67002608d1e05a932430d67002608d1e05a90c38cd67002608d1e05a90c358a3700260932347816a358747002608d1e05a90c3581b700000982347816a430be6002608d1e05a90c358a97002608d16a430f63582e700269982347816a430d67002608d1e06b90c3d8d67002608f2347816a430d67
  | 7, 0, 5 => 0x234781a65a90c3580a7002608d1e05a90c2d0a07002608d1e05a929430d67002608d1e073d6a430d6700260969e07416a430d670000098234781ab5a8d66002608d1e0739a65a90c7002347816a5510c3580a7002607816a5810c358187002608d1e05a90c2d0187002608d1e06996a430f3700000982347816a4d4d66002608d1e05a93a430d67002608d1e05a90c3e8d67002608d1e05a90c2d02e700276982347816a358747
  | 7, 0, 6 => 0x982347fd6a430ac60026096a347416a430d6700280982347816a430d67002608d1e05a90c358847002608d1e07416a5410c7002608d22c781a65a90c7982348b20f7816a430d68002608d1e05a90c3580779ee71982347816a430d68002608d1e05a90c3585a7002608d1e05f96a430d6700000982347810c2d0536002608d1ff781a65a90c7982347816a430d62b08b8002608d16a5810c3582e7002608d1e05a90c358c57
  | 7, 0, 7 => 0x981e05a950430186002608d1e05a923430d67002607816a430d60b8187002608d1e0739b95a90c7002348b1e05a90c3580a700275982347816a430d67002608d20f7816a3d8d67002608d1e05a90c358c870026096a347816a430c57002608d1e06e5a65a90c7002608d1e27816a430d6700260931e05a90c3ecd67002608d1e05a90c358ab7002347fde05a90c3580a70027f982347816a4308b7982347816a430d622c838
  | 7, 0, 8 => 0x2608d1e05a950430fb70027f982347716a430d670026b982347816a358747002608d1e05a950358747002608d1e07410c358537002607816a430d62d0187002608d1e67816a430d67002608d1e06596a430b47002608d1e05a966430d67002608d1e0430d614c517002608d21a7816a430d67002608d1f97816a430d6700234781b95a90c3580a7000009824b7816a430d66002608d1e05a90c14c457002608d1e06e56a3c0d67
  | 7, 0, 9 => 0x2608d1e05e16a430d67002608d1f27816a430d6700261982347816a430d67002608d1e05a90c2d0aa700000981e0430d614c186002608d1e06bd6a430d67002608d16a430d62d02e7002608d1e05a954430d67002608d1e0430d614c4f7002608d2307816a430d670026095e347816a430d67002608d16a430d60b81870026097e347816a430d6700000982347819d5a90c600000982345a9504302e6002607816a430d6280187
  | 7, 0, 10 => 0x26093234781a65a90c79824c8d20f7816a430d68002608d1e075d6a3587470000098234430d614c2e6002608d1e0430fb358537002608d1e07396a430d6700000982347816a1d0656002608d1e05a947431027002608d1e05a92c430d67002608d1e05a90c3589e7002608d1e06996a430d67002608d20f7816a4308b7002608d1e05a90c3ccd67002608d16a430d62802e7002608d1ea7816a430d6700260946347816a430d67
  | 7, 0, 11 => 0x27698234781a65a90c700260912347816a3587470027b9823483d6a430d6700000982347816a4309460024c8d1e05a90c3580a7002608d22c7816a430d67002608d1e05a964430d67000009ae347816a430c86002608d1e05a90235874700000982447816a430b460026096a34781a65a90c79825a8d20f7816a430d68002608d1e05a90c3e0d67002608d1ff7816a430d67002608d1e06d56a430d67000008d1e05a90c22c0a6
  | 7, 0, 12 => 0x9823483de05a95060026094e347816a4308b7002768d1e05a90c3580a7002608d1e05a90c22c0a7002608d1e05a92d430d67002608d1e05a90c2d0ac7002608d1e06e56a430d670025a8d1e05a90c3580a7002608d1e05a90c3fcd67002608d1e87816a430d679ee608d1e05a90c3588b800000982347816a4e10c6002608d1e06756a5810c7002608d2027816a430d67002608d1e05a90c3587f7002608d1e05a90c2d0747
  | 7, 0, 13 => 0x2608d1e05a90c414d6700282982347816a430d67002608d1e06e559430d67002608e2347816a430d67002607816a430d6060177002608d1e05a90c3d4d67002608d223781a6430d67002608d1d77416a430d67002608d1e05a95048d0c7002608d1e06e50c3c0d67000009c6347816a408d66002608d2087816a430d670026b982347816a430c87002608d1e05a950430c87002608d1e06d96a430d67002608d22378154430d67
  | 7, 0, 14 => 0x2607816a430d62b018700271982347816a408d670026094de05a959430d67002608d1e05a90c3d88b7002608d1e06990c358a67002608d1e05a9545410c7002608d1e07516a430d67002608d1e05a90c3585c700264982347816a35874700000982347816a4308b600267982347816a430d67002607816a430d61d01870026094e347816a430c17002608d16a430d60b8287002608d1e0430d6320537002608d1e05a90c358967
  | 7, 0, 15 => 0x2608d16a430d62b02e7002608d1e07596a430d67002608d1e05a90c420d670026096a347816a430d67002608d1e05a912430d67002608d1e07396a5410c7002608d1e05a90c3588170026b98234781a65a90c7002608d223781b9430d679823488de05a90c3588b8002608d16a430d61d02e7002608d1e06996a5410c700260932347816a430d6700271982347816a430b470026d982347816a430d67002608d22383d6a430d67
  | 7, 1, 0 => 0x2608d22c7816a5410c7002608d1e05a90c3581a7002608d1e06990c3585370027c982347816a430d670026b982347fde05a90c70026092a347816a430d670027f982347816a358747002608d1e05a90c358007002608d1ff7816a5410c700000982347816a430c160026b8d1e05a90c3580a700276982347816a430d67002608d1e05510c358537002347816a5410c3580a7000009fe607816a430b4600000982347716a430d66
  | 7, 1, 1 => 0x27b982347816a430b47002608d1e05a935358ac7002608d1e06e56a5410c7002608d1e05a90c3589c7002608d1e05a90c2d0947002608d1e05a90c358137002768d1e05a960430d67002608d1e05a9604308b700000982347816a430cf60026094a347816a430d67002608d1e075da65a90c7002608d1fa7816a430d67002608d1e06096a430d67002608d2177816a430d67002608d1e06416a430d67002608d1e05a90c3582c7
  | 7, 1, 2 => 0x2608d1e06e56a3ecd67002608d1e06e50c358537002608d2097816a430d67982347816a430d622c538002608d1e87810c358537002347816a431023580a7002608d1e06998e5a90c7002608d22c7810c3585370026091234781a65a90c700271981e05a90c35818700234781d75a90c3580a7002608d1ff7810c358537002608d1e06996a431027002608d2057816a430d6700279982347816a430d67002608d1e05a9504b50c7
  | 7, 1, 3 => 0x8d1e05a8d61d00a6002608d1e05a9504305c7002608d1e05a90c358a57002769823488de0430d67002608d1e05a90c22c2e7002608d1e05a959430b47002347816a430d60280670026090e347816a430d670000098234781a65a8746002608d20f7816a358747002448d1e05a90c3580a700271982345a90c3582e7002608d1fb7816a430d67002608d1e05a95d430d67002608d1e05a90c3c0b47002608d1e05a90c358017
  | 7, 1, 4 => 0x2608d1e05a90c3588870026096a347816a5410c7002608d2237816a430b4700260966347816a430d67002608d1e05a90c398d67002608d1e05a90c2808b700260932347816a5410c7002608d1e05a8d61d07270027b981e05a90c358187002608d1e05a90c404d67002608d1e05a90c358157002608d1e05a90c2d08b7002608d16a430d60b82a70026b982347816a430d67002608d1e05a90c22c187002608d1e05a950430d67
  | 7, 1, 5 => 0x260932347810c358537002608d1e05a90c418d6700283982347816a430d67002608d20f7416a430d67002608d1e075d6a430d670026094e347816a358747002607816a430f0358187002608d1e05a921430d670026091a347816a430d67002608d1e05a8d61d00a700276982347816a5410c700000982347816a430656002608d1e06b96a430d670027b982345a90c3582e700000982347810c22c5369ee608d1e05a90c3ecd68
  | 7, 1, 6 => 0x2608d1e06396a430d6700260912347816a430d6700260906347816a430d6700263982347816a430d6700260902347816a430d67002719823483de05a8d67002608d16a430f03582e70026096a347810c358537002608d1e05a90c408d67002608d1e05a90c2d0a67002608d2177816a5410c700000982347816a51d0c6002607816a5650c358187002608d1e05a90c35826798234781d05a90c3588b800260932347816a3ecd67
  | 7, 1, 7 => 0x2608d1e05a8f6358747002608d1e06996a4303d70026088de05a90c3581870026096e347816a430d67002608d1e05a8d61d06e700000982347816a358746002608d1e05a957430d6700000982347816a540a06002608d1ed7816a4308b7002608da345a90c3582e7002608d16a5650c3582e70027f98234781a65a90c79fe608d20f7816a430d68002607816a430d622c18700276982347810c358537002608d1e05a90c358067
  | 7, 1, 8 => 0x982347816a4e90c6002608d1e05a90c3587b7002608d1725a90c3582e7002607816a430d6298187002608d1e05a90c3587e7002608d1e05a932430f6700260781705a90c358187002608d2235a90c3582e700260936347816a430d6700000982347816a4c90c600000982347816a430e36002608d1e05a90c2d0537002608d1e05a90c358457002608fa347816a430d67002608d16a430d622c2e70027f8d1e05a90c3580a7
  | 7, 1, 9 => 0x2608d1e05a90c2b08b7002608d1e05410c358537002608d1e05a90c3589f700000982347816a430c56000008d1e06996a4300a60023483de05a90c3580a7002608d1e05a96035874700000982347816a4a50c6002608d1e05a90c22c747002608d16a430d62982e7002347816a4390c3580a7002608d1fb781d75a90c7000009fe2c7816a430d6600264982347816a430d67002608d20f781a65a90c70026b982347816a5410c7
  | 7, 1, 10 => 0x2608d1e05a935430d67002608d1e05a90c3b4d67982347816a430d63208b8002608d1e05a950431027002608d1e07416a430b470027f982347816a430d670027f9822c7816a430d67002608d1e05a90c22c83700000982347816a430846002607816a430d614c187002608d16a4510c3582e7002608d1e075d6a5410c700000982347817e5a90c60026b982347810c35853700270982347816a430d6700262982347816a430d67
  | 7, 1, 11 => 0x982347816a540746002608d2217816a430d67002608d1e05a8d61d02e7002608d1e06ad6a430d6700000981e05a90c2d0186002608ea347816a4308b70026a982347816a430d67002608d1e075d0c358537002608d1e05a90c3583d700272982347816a430d670026094e34781a65a90c7982538d20f7816a430d68002608d1e05a90c3d0d67002608d1e06996a4300a7002608d16a430d614c2e700260912347816a5410c7
  | 7, 1, 12 => 0x9ee608d1e06e56a430d6800000982345a90c2d02e6002608d1e05a90c3ecb4700260912347810c358537002608d1e05a90c35816700263982347810c358537002608d1e05a8d62d0747002608d1e067d6a430d67002608d1e05a90c3589d7002608d1e05a9023ecd67002608d1e043102358537002608d1e05a90c358b27002608d1e05a8d61d0187002538d1e05a90c3580a7002608d1e05a90c358777002608d1e05a90c358b07
  | 7, 1, 13 => 0x98234781b95a90c358378002608d1e05a93e430d67000009825a7416a430d6600260781d05a90c3581870000098234781ce5a90c6002608d1e06996a430f670000098234780d61d053698234781a65a90c3588b80000098234781a65a90c6002608d20f7816a430d67002608d1e05a90c358a47002608d1e05a90c38c18700260936347816a5410c7002608d1e05a90e430d67002608d1e05a8d628074700271982347816a4308b7
  | 7, 1, 14 => 0x2608d1e05a90c358727002608d1e05a90c3589b7002608d1d05a90c3582e70027f9824c7816a430d6798234781d05a90c3ecd68002358d1e05a90c3580a7982347fde05a90c3588b80026095a347816a430d67002608d1e05a90c358587002347816a430f63580a7002608de347816a430d67002608d21d7816a430d6700260965e075d6a430d67000008d1e05a90c3580a6002608d1e0430d614c457002608d21e781d7430d67
  | 7, 1, 15 => 0x2608d1e05a90c3582470027f982347816a5410c7002608d1e06996a5810c70026094e347816a430d67002608d1e05a90c358317002608d1e05a90c3580a79825d8d20f7816a430d68000009816a430d60b8186002608d1e05a90c3580470026095234781a65a90c7002607816a430fb358187002608d2077816a430d67000009823483d6a3d8d660027b982347816a4308b70027f9825a7816a430d67002347816a430d6028057
  | 7, 2, 0 => 0x2608d1e05a8ec358747002608d1f97816a430b47002608d1e05a9594308b7002608d1e05a958430d679ee76982347816a430d68002347816a5810c3580a700272982347816a5410c79823483e037816a430d68002608d1e06216a5510c7000009823488de06990c6002608d1e05a90c320b47002608d1e05a90c3c08b7002608d16a430fb3582e7002607816a430e3358187002608d1e05a90c1d0657002608d1e05a953430d67
  | 7, 2, 1 => 0x2608d22b7816a430d67002608d1e05a954430b47002608d1e06996a4302e7002608d2317816a430d67002608d6347816a430d67002608d1e05a90c358d27002608d1e05a90c35833700260922347816a430d67002608d1e05a90c3d8d670000098234781a6430a660027b982347816a430cf7002608d1e05a90c3586e700000982347816a430d6600000982347816a4305c60026094e3478159430d670027f982347810c358537
  | 7, 2, 2 => 0x982348096a430d66002608d1e07696a430d67002347816a430d60b80a7002608d21c7816a430d67002608d1e05a90c3bcd67002608d1e05a90c2d09e7002718d1e05a90c408d67002608d1e06996a430b479823483de05a90c358b48002608d227781a65a90c7002608d1e05a8d62b0747002608d1e05a90c358147002608d1e06996a430187002608d2237816a4308b7002608d1e05a90c358057002608d20f7816a5410c7
  | 7, 2, 3 => 0x260976347816a430d67002608d16a430d63202e70000098234781905a90c6002608d1ff7816a430b47002608d20f7816a3ecd670000098234781a6430536002608d20f7810c35853700260952347816a430d67002608d1e05a90c2988b7002347816a430d62d00a70027698234781b9430d67002347816a430d60600a7002608d1e076d6a430d67002608d1e06996a430a07000008d1e05a9504300a6002607816a430d6320187
  | 7, 2, 4 => 0x26094e347816a5410c7002607816a5510c358187002608d1e05a9504300a7002608d1e05a90c3e4d67002608de347810c358537002608d1e06e56a430b47000008d1e0430d614c0a60027b8d1e075d6a430d67002608d20c7816a430d67002608d1e05a960430d679ee608d1e05a950430d68002608d22c7816a430b47000009823488d54430d660027b9823488d6a430d6700260799e05a90c358187002347816a430d62800a7
  | 7, 2, 5 => 0x26094e347810c358537002608d1e0430d614c0a79ee608d1e05a90c418d68002608d1e058159430d6700000982347ede05a90c6002608d16a5510c3582e7002608d1e05a90c410d67002608d1e05a90c22c53700271982347816a358747002608d1e06216a430d6700260781a65a90c358187002608d1e06a16a430d6700261981e05a90c358187002608d1e05a90c3581e700260942347816a430d67002608d2037816a430d67
  | 7, 2, 6 => 0x2608d1e05a90c358b47002608d2277816a430d6700000982527816a430d66002608d1e05a950430f679ae608d1e05a90c3588b8002608d1e05a90c358117002608d1e05a90c358187002608b1e05a90c358187982347816a5410c3588b800000982347816a5410c69ee608d1e05a90c408d68002608d1e05a90c320ac7002608d1e05a91a430d67002608d1e05a90c3582e7002607fde05a90c358187002608d1a65a90c3582e7
  | 7, 2, 7 => 0x982347816a4850c6002608d1e0430f63585370026096a347816a430b47002608d1b95a90c3582e7002608d1e05a90c358b1700000982347810c358536002608d1f47816a430d67002608d1e06ad6a550d6700260932347816a430b470027b982347816a35874700265982347816a4308b700000982347818c430d66002608d22c5a90c3582e7002608d1e05a90c358a07002608d1ff5a90c3582e700260781b95a90c358187
  | 7, 2, 8 => 0x260949e05a960430d67002608d1e06596a430d6700000981e05a90c22c186002608d1e05a95935874700000982347818e5a90c6002608d1e0699835a90c7002608d1e05a9605410c7002347816a430d61d00a7002608d1e05a8f035874700274982347816a430d67002608d1e06996a430ac7002608d1e07416a4308b700276982347816a430b4798234781d75a90c3588b8002608d1e06996a4307479823483de05a90c358748
  | 7, 2, 9 => 0x2608d1e05810c358537002608d1e06c56a430d6700000982345a90c22c2e6002608d1e05a90c3ec8b700000982597816a430d6600260931e05a90c3581879da608d1e07416a430d680000098234879e0430d66002608d1e05a8d622c747002608d1e05a948430d67002608d1ed7816a430d67002608d209781d75a8d67002608d1ff7816a430ac7002608d1e06d90c408d67002608d1e05a952430d67002347816a430d62b00a7
  | 7, 2, 10 => 0x9824c7816a3ecd66002608d1e05a9504302e7002608d1e05a929430f0700276981e05a90c35818700260932345a90c3582e700260926347816a430d67002608d1e05a90c3580b7002608d2237816a358747002608d1e05a90c358027002608d1e05a90c358be700260969e05a90c35818700000982347816a430456002607816a4490c358187002608d1e05a90c358aa70027a982347816a430d670027f9823478166430d67
  | 7, 2, 11 => 0x2608d1e05a8d6298747002607816a430d60601370026b982347816a430b4700276982345a90c3582e7002608d1e05a950430b470026092e347816a430d67002608d1e05a90c358177002347816a430d60280870027898234781a65a90c7002608d1e05a950430187002608d1e05a90c3b0d67002608d1e05a90c3582870027198234781a65a90c70026096a345a90c3582e7002608d20f781b95a8d6700260932347816a430be7
  | 7, 2, 12 => 0x266982347816a430d67002608d1e0430d614c187002608d1e05a90c358ac700260962347816a430d67000009823478150430536002608d1e04690c358537002608d1e0430d614c2e70027f982347816a420d67002608d16a430d60b82c7002347816a430db3580a70027d982347816a430d67002608d1e05a90c358747002608d1e05a950430a07002718d1e05a90c3580a7002608d1e05a8d61d06a7002608d1e05a8d61d0707
  | 7, 2, 13 => 0x27f982347816a430d27002608d1e05a8d61d0537002608d1e05a90c3208b7002347816a430d6028097002608d1ff5a90c358ac7002608d1e05a90c3588370027b98234781a65a90c79ee608d20f7816a430d68002608d1e0430d6280537002608d1e05a90c22c847002608d1e075d6a430b47002608d1e060d6a430d67002608d1e07656a430d67002608d2237416a430d67002608d1e0430d62d0537002608d1e05f96a4308b7
  | 7, 2, 14 => 0x982347816a2d0746002608d16a5410c3582e7002608d1e05a90c358087002608d1e06996a430f07002607816a430d6060157002608d1e05a946430d670027f982537816a430d670000098234781b55a8d66002608ea347816a430d670026b981e05a90c35818700260912347816a430b47002607816a5410c35818700000982347816a4303d60027b8d1e05a90c3580a7002608d1e05a90c358797002608d1e05a90c408b47
  | 7, 2, 15 => 0x2608d1e05a90c3584d7002347816a5650c3580a7002608d16a430e63582e700260781d75a90c358187002608d1e06996a4308b79823483de05a90c3588b8002608d1e05a90c3580f7002608d1e05a90c36cd6700278982347816a430d6700271982347816a430d67002347816a430f03580a7002608d1e05a9544308b7002608d20c5a90c408d670026b982345a90c3582e7002608d1e06996a5650c7002608d1e06756a430d67
  | 7, 3, 0 => 0x2608d1e06d56a580d67002608d1e05a90c358097002608d1ff7816a4308b700260911e05a90c358187000009823478166430d66002608d1e07416a358747002608d1d75a90c3582e7002608d223781a65a90c7002347816a430d622c0a7002608d1e05a90c3582a700000982347810c14c456002607816a43102358187002608d1e05a90c358cc70000098234781b93c0d6600000982347816a4f90c6002608d1e05a8d61d0657
  | 7, 3, 1 => 0x2608d1e05a938430d670027b982347816a430d6700000981e05a8d61d0186002608d1e05a950430ac7002608d1e07716a430d670023488de05a90c3580a7002608d1e05a90c22c7f7002608d16a431023582e7002608d1e05a90c358947002608d1e05a90c358037002608d22f7816a430d67002608d22c7816a4308b70026b8d1e05a90c358c87002608d16a430d60b8267002608d1e05a95043074700260911e05a90c358b47
  | 7, 3, 2 => 0x27f982347816a430b47002608d1e05a90c358377002347816a430d62980a700000982348856a430d66002608d1e06310c358ac700000981e05a90c38c18600000982345a8d61d02e6002608d20f7816a540d67002608d1e05a8fb358747002608d1e0430d61d0537002347816c5a90c3580a7002608d1e05a90c358227002608d1e06996a430a67002608d1e06e56a4308b7002608d1e05a90c3588f700260912345a90c3582e7
  | 7, 3, 3 => 0x2608d20f5a90c3d8d67002608d1e05a93a430fb7002608d1e05a90c3b8d67002608d1e06996a4305370026a982347816a430b47002608d1e06d16a430d67002608d1e05a9505190c7002608da347816a430d670026090a347816a430d67002608d1e05a959430d67002608d1e05a95f430d67002608d1e06cd6a430d67002608d1e0430d62b0537002608d1e06999c5a90c700000982347816a420d66002608d1e05a90c3c0d67
  | 7, 3, 4 => 0x2608d2215a960430d67002608d20f7816a430b470026093e347816a430d67002608d1e05a90c2d0a47002608d1e05a90c22c8170000098234781b6430d66002608d2237816a430d6700260932347816a4308b7002347816a430d614c0a7002608d1e05a963430d6700271982347816a5410c700000982347816a430d26002608d2025a90c3c0d67002608d1e05a90c2d0b27002608d2235a954430d67002608d1e05a90c3588b7
  | 7, 3, 5 => 0x2608d1e05c16a430d67002608d1e05a90c358c1700271982347810c3585370026092de05a90c408d67002608d1e05a90c3589970000098234825e05a8d66002608d1e05a93e430b4700276982347816a4308b70027f981e05a90c358b47002608d1e06416a5650c7002608d1e05a90c400d6700262982345a90c3582e70027f981e05a90c358187002608d1e05c96a430d67002608d1e05a90c3a4d670026096a347816a4308b7
  | 7, 3, 6 => 0x2608d1e0741a65a90c7000009825378159430d669ee608d1e05a90c358188002608d1e05a90c358cf7002608d1e05a9504e10c70027b982347816a5410c7002608d22378159430d67002608d1e05a90c3586a7002608d1e05a90c358707002608d1e0430d614c4d70027f982345a90c3582e7002608d1e05a90c358a670027e982347816a430d67002608d1e05a8d6320747000008d1e05a90c2d00a6002608d1e05b16a430d67
  | 7, 3, 7 => 0x2608d1e05a9543587470000098234781885a90c6002608d1e05a950430f0700000981e06996a4301860026083de05a90c358187002608d1e06316a430d6700234781d05a90c3580a7002608d1e05a90c358cd70026094e347816a430b47002608d1e05a90c2d00a7002608d1e05a90c35849700281982347816a430d67002608d1f07816a430d67002608d1e06716a430d67002607816a430d6060167002608d1e05a914430d67
  | 7, 3, 8 => 0x2608d1e0430f0358537002608d1e05a9504308b7000009da3478160430d6600000982346996a4302e6002608d20f5a90c3582e7002608d1e06996a430fb7000007816a430d60600a6002608d1e05a9595410c7002608d1e06996a358747002608d1e05a90c3580d7002608d1ea7816a358747002608d1e05e16a358747002608d1fe7816a430d67002608d1e05a90c3585370027b982347810c358537002608d2187816a430d67
  | 8, 0, 0 => 0x982347816a5410c359e76982347816a430d679825a8d1e05a90c359e60932347816a430d67002608d1e05a90c22da608d1e06e56a430d67982348b1e05a90c359e608d1ff7816a430d6798234781a65a90c359e608d1e05a954430d67982347816a430d6321c00982345a90c3582e6982347816a430fb359c00981e05a90c35818698234781d05a90c359c00982347816a430b46
  | 8, 0, 1 => 0x2608d1e05a950431a608d1e05a90c3582e7982347816a5810c359e608d1e05a90c3d8d67002608d1e05a90c359a6094e347816a430d67982347816a430d6029c008d1e05a90c3580a6002608d1e06996a431a608d20f7816a430d679fe608d1e05a90c359c00982347816a358746982448d1e05a90c359e608d1e05a90c408d6798234781d75a90c359e6b982347816a430d67
  | 8, 0, 2 => 0x982347816a430d614de608d1e05a90c358a679823488de05a90c359e608d1e05a90c3588b7982347816a5650c359e608d1e05a90c3c0d679ee608d1e05a90c359e71982347816a430d67982347816a430d62b1e608d1e05a90c358747002608d1e0430d614da608d1e05a90c358a07982347816a430d62d1e608d1e05a90c358187
  | 9, 0, 0 => 0x982347816a430d66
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
  | 0, 0 => 0x1f807f80fc000007e7878f30001c71e666ca001e38e199935001ff8187870c001e07f807f030001fff8000ff00000007fffff
  | 0, 1 => 0xfe000007870c0fe00007fffff0fe0000007f030fe00007fffff0fe00000000ff001ffffffffff001ffff800000001e0007fff00
  | 0, 2 => 0xfe000000000000000007fff0000000007f80fc00000007878f30f000006666ca00fe38e19993500e00001999350fe00007fffff
  | 0, 3 => 0xffe1fff8000ffffe1f8180000cfffe07f807f03ffe1fff8000ffffe007f8000030ffffffffffff0ffffff8000000fe00007fffff
  | 0, 4 => 0x7e7878f3000007e0000f30f01c71e666ca0f01c718000caf0fe38e199935f0e038e000035ffe1fff80000ffffff8187870c
  | 0, 5 => 0xffe1fffffffffffe1fff8000ffffe1fff800000ffe0000000000f01ffff800000f001fff8000000001f807f80fc0001f800000fc
  | 0, 6 => 0xfffe0018007000f00001800600fffe0007ffffff0fe000000100ffe1ffffffffff001fffffff00ffffffffffffffffe0007fff00
  | 0, 7 => 0xfffe00e007f03f0fe38e199935f0fe00e001901f01e00e000000fffff8180070cfffe07f800703fffff8187870cfffe07f807f03
  | 0, 8 => 0xf00071e666ca0f01c71e666ca0f000718066020000071800000f0fe38e001935fffe07f801903fffe00e7ffffff0fe00e199935
  | 0, 9 => 0xf01e07f800000001e0007fff00001e000007f000f0007f807e03000007e0078f3000007e7878f3000007e0078030f01c718066ca
  | 0, 10 => 0xf01e07fff80fcfffffffffffffffe1f807f80fcfffe07ffffffffffe07f807f03fffe07f800000ffe0000000000f01ffff800000
  | 0, 11 => 0xf0fe380199935fffe38007870cf0fe38e199935f0fe380018104f01e380000000fffffff807fff001ff80007ffcfffe07fffffff
  | 0, 12 => 0xf01c01e666ca0f01c71e666ca0f01c018606080001c01800000f0fe38e019905f0fe38e018135fffff8181810cfffe3807fffff
  | 0, 13 => 0x1e0007fff00001e0000787000f01f8187860c0001f800780fc0001f807f80fc0001f8007800c0f01c7186660a0f01c718606ca
  | 0, 14 => 0xfffffffffffffffe007e7878f3fffff81fffffffffff8187870cfffff81800000ffe0000000000f01ffff800000f01ff81800000
  | 0, 15 => 0xe181831fffffff87ff0f001e00007ff000001ffe07f80ffffffff8787ff001e07e0787f3fffff81fffffff01ff81f878f3
  | 1, 0 => 0xf01e38e199900f01e38e198034f01e38e181831f01e38e000000001e0001999000001f801980fc0000380198034000007e1818f3
  | 1, 1 => 0xf0ffffffffffff0e1c71e666caf0fffff9999fff0fe38e7ffffff0fe38e199935f0fe38e000000f0fe000199900f0e0000000000
  | 1, 2 => 0xfffe38f999f35fffffff9999ff0f1fc719999cafffe38e7fffffff1e38e6666cafffe38e1f9f3dfffe38e19ff37fffe38e1999ff
  | 1, 3 => 0x70000000000000060600000000006000c0fffff8f9f9f3d0f01c0f9e1e39fffe3ff99ff370f003f199e636
  | 1, 4 => 0xf01c01e606c80001c006600c800000000000000001c000000000000000660000f0fe3f061e1c60f00071e066c200000706060c2
  | 1, 5 => 0xf0e038e6666350f01c01e666080f00071e666020000000666600000000000000000000000000000001c706660caf0ffc0e6619c9
  | 1, 6 => 0xf01c718000ca001ffff8000000001c71e666ca0001c71800000000000000000000000000000000001c006666c800000706666c2
  | 1, 7 => 0x1c71e600000001c71e060c20001c718000000001c71e060000001c71e000c000e1c719999350f01c718606080f01c71806602
  | 1, 8 => 0x1c71e666c80001c71e666c20001c71e666000001c7180000000000006666000001c71e660ca0001c71e600c80001c71800000
  | 1, 9 => 0xf000006666000f000000000000f01c006600c80f000706060c20f1e38e1999350f01c018606080f000718066020f00000000000
  | 1, 10 => 0xf01c71ffffff0f01c71e666ca0f01c71e666000f01c71e600c80f01c71e060c20f01c718000000f01c006666c80f000706666c2
  | 1, 11 => 0xf01c71fe7efb0fe1c71e7e7ce0fe1c71e67fcb0fe1c71e666ff0f1ffffffffff0f01ff1ffe6fe0f01c7ffe7efb0f01fffe666ff
  | 1, 12 => 0xf01c7fe67ecbffe1fffe666ff0f01ff1e666fe0f01c7fe666fb0fe1c71ffffff0fe1c71e666ca0f01c71ffffca0f01c71ffe6fe
  | 1, 13 => 0x780000ffffff1e7e7cefffff81e7e70c0f01ff1e7e6ceffffc7fe67fcbfffe07fe67f03
  | 1, 14 => 0xffe1f81f8780c00000007878000000000000000000000000000000000707860f2fffe001f807f0ffe1ffff800ff00000007800f0
  | 1, 15 => 0x7e6060c20fe007e07870c000007e007803000007e0000f3000007e000000000000000000000000007878f000000707878c2
  | 2, 0 => 0x7878f0000000078780000000007800f000000706060c2001ff8187870c0000000000000000007e787800000007e7800f0
  | 2, 1 => 0x7e7ff8ff001ffffffffff000007e7fffff000007e7878f3000007e787800000007e7800f0000007e6060c2000007e000000
  | 2, 2 => 0xf0007ff87ef3000007ff878f3f0fe07e7879f3ffe1ffff878ffffe1fff8000ff0fe007e7fffff0fe00007fffff000007e7ffff3
  | 2, 3 => 0xf01e3fe7878f3f0fe3fe199935f01e3fe000000f0fe38e79f935f0fe38e7999f5fffe07ff87ff3fffe07f807f03fffe07ff87f03
  | 2, 4 => 0x1c71f800f00f01c71e666ca0001c718000000f01c71fe66ca0001c007e00f8fffe3fe7ffffff0fe3fe79f9f7f0fe38e199935
  | 2, 5 => 0xf01c71e666ca0001c7180000000000007e7e000001c7e7e78fb000007e7878f3000007e7e78f30f01c71fe66fa0f01c71e666ca
  | 2, 6 => 0x1c718000000f01c71fe7efa000007e7e7ef3000007e7878f3000007e7878f30f01c71fe7eca0f01c71e666ca0001c71f87800
  | 2, 7 => 0x1c7ffe00f80001c7ff878f3000007e7878f3000007e7878f30001c718000000f01c7fe666ca0f01c71e666ca0001c7f800000
  | 2, 8 => 0xf01c71e666ca0f000000000000001c7ffe7ef3000007e7e7ef30f01c7ffe7eca0001c7ffe7e000001c7ffe78fb0f01c7ffe66fa
  | 2, 9 => 0xf01c7ff878f30f01c7fe666ca0f01c7f8000000f0007e7e7ef30f01c71fe7eca0f000007e7e000f01c71fe66fa0f0007e7878f3
  | 2, 10 => 0x7f80f00001c007f80c8ffe007fff800300000007f8000000000000000000000000000000fe1c7fffffff0f01c7ffe7efb
  | 2, 11 => 0x1f807f80000001f807800f00001f806600c80001f8007800c0fe1f80007f030001f800000fc0001f800000000000000000000
  | 2, 12 => 0x1f806600c80001f8000000000000007f80f000000007f800000000007800f00001c006600c8001e07f807f030000000000000
  | 2, 13 => 0xfe00007fffff0001f807ffffc0001f807ff8ff001ffffffffff0001f807fffff0001f807f80fc0001f807f80000001f807800f0
  | 2, 14 => 0xfffff8187870cfffff81ff870c0f01f81ff86fc0001f81ff80fcf0fff807f81fcffe1fffff80ffffe1fff8000ff0fe1f807fffff
  | 2, 15 => 0xfffff8e7ffffff0fff8e7f99fdf0fe38e199935f01ff8e7f80fcf0fff8e199935f01ff8e000000f0fe38e7f9935fffff81ff87fc
  | 3, 0 => 0xf01c71e666ca0001c71ff80000f01c71e666ca0001c7180000000000007fe6000001ff07fe0fe0001f807f80fc0001f807fe0fc
  | 3, 1 => 0xf01c71e666ca0001ff18000000001c718000000001f807fe6fc0001f807f80fc0001f807f80fc0f01c71ffe6fa0f01c71ffe6ca
  | 3, 2 => 0x1ff1ffe0fe0001ff1ff80fc0001f807f80fc0001f807f80fc0001c718000000f01ff1fe66fa0001ff1f860f20f01ff1e666ca
  | 3, 3 => 0xf01f807f80fc0f01c71fe66fa0f01c71e666ca0f000000000000001ff1ffe6fc0001f807fe6fc0f01ff1ffe6ca0001ff1ffe600
  | 3, 4 => 0xfe1ff1ffffff0f01ff1ffe6fe0f01ff1ff80fc0f01ff1e666ca0f01ff18000000f01f807fe6fc0f01c71ffe6ca0f000007fe600
  | 3, 5 => 0x1ffe0000000001f807ff8fc0001f807f80fc0001f807f80fc000007e7ff8f3000007e7878f3000007e7878f300000007ff800
  | 3, 6 => 0x7e7ff8f30001f807f80fc000007e7878f300000000000000001ffe7f80fc0001f807f80fc0001ffe7878f3000007e7878f3
  | 3, 7 => 0x1f807ffefc0f01c7ffffefb0001c7f800000000007e7ffef30f01c71fffecaf0ffffe7ff9ff0001ffe7ff8ff0001f807ff8fc
  | 3, 8 => 0xf01fffffe6fe0001fffff80fc0f01ffffe7efb0001ffff878f30f01fffe666ca0001fff8000000f01ff1fffefe0001ff1800000
  | 3, 9 => 0xf01ffffffeff0f000007ffe000f01ff1ffe6fe0f01c7ffe7efb0f01c71e666ca0f000000000000001ffffff8ff
  | 3, 10 => 0x1e0007f8000001e000787800001e000666600001e000078700001e000007f000ffe0000000ff001e000000000
  | 3, 11 => 0x1e0007f8000001e000787800001e000666600001e00000000000000007f8000000000078780000000006666000001fff8000ff
  | 3, 12 => 0xfffe07f807f030ffe0007fffff0fe00007fffff001e0007ffffc001e0007ffff3001ffffffffff001e0007fffff001e0007fff00
  | 3, 13 => 0x1e0007fff00001e0007fffc0f0fe38e7fff35f0fe38e199935f0fe38e199935fffff81ffff0cfffff8187870cfffe07fffff03
  | 3, 14 => 0x1c718000000f1fc71e666ca0f01c71e666ca001fc718000000001c71800000001fc007fffc8001e0007fff00001e0707fffc2
  | 3, 15 => 0xf1fc71ffffca0f1e0007fff000f01c71ffe6ca0f01c71fe7eca0f01c71e666ca0f00000000000001fc71ffff00001e0007fff00
  | 4, 0 => 0x1e07e7fff00001e0007fff00001e07e7878f3000007e7878f3001e07e000000001e0007ffff0001e0007fff00001e0007fff00
  | 4, 1 => 0x1e07e7ffff3001e07e000000001e0007ffff0001e0007fff00000007e7ff8f3000007e7e7ef3000007e7878f30000000000000
  | 4, 2 => 0xf1fc7ffffffb0f1e0007fff000f01c7ffe7efb0f01c71e666ca001fc7ffffff30001c7ff878f3001fc7fffff00001fc7f800000
  | 4, 3 => 0x1f807fe6fc0001f807f80fc0000000000000001ff807fff00001e0007fff00001ff807f80fc0001f807f80fc001ff80000000
  | 4, 4 => 0xf1fff1fffffe0f01ff1ffe6fe0f01c71e666ca001fff1800000001ff807ffffc001e0007ffff0001e0007fff000001f807ff8fc
  | 4, 5 => 0xf00007e000000f001c71800000f0000007ffffff000000000000001fffe7fffff001e0007fff000001f807f80fc000007e7878f3
  | 4, 6 => 0xfffffff807f03fffffff8000fff01fffffffffff01ffff800000f01ff80000000f01e07e000000f01e000000000f001f80000000
  | 4, 7 => 0xf01ffff800000f01ffffe600c8f01ffff800000f01ffffe060c2f01ffff800000f0fffff999935f0fffff800000fffffff87870c
  | 4, 8 => 0xf01ffff800000f01fffff800f0f01ffff800000ff1ffffe666caff1ffff800000ff01c71e666caff00000000000f01ffffe66600
  | 4, 9 => 0xf01ffffff8000f01ffff800000ff1fffffe7efbf01fffff878f3f01ffff800000f00007e7878f3f000000000000f01fffff87800
  | 4, 10 => 0xf000000000000f01fffffff8fff01ffff800000ff1ffffffe6fef01ffffff80fcf01ffff800000f001f807f80fcf000000000000
  | 4, 11 => 0xf01fffffffffcf01ffff800000f01fffffffff3f01ffff800000ff1ffffffffcaf01ffffffff00f01ffff800000f01e0007fff00
  | 4, 12 => 0xffe1c006600c8ffe00706060c2fffe38e199935fffff8187870cfffe07f807f03ffe1fff8000ffffe00007fffffffe0000000000
  | 4, 13 => 0xffe0000787800ffe0000000000ffe00007800f0ffe0000000000ffe1c71e666caffe1c71800000ffe0000666600ffe0000000000
  | 4, 14 => 0xffe00007fe600ffe1f807f80fcffe1f80000000ffe00007f8000ffe0000000000ffe1c7ffe7efbffe007e7878f3ffe007e000000
  | 4, 15 => 0xfffffff800000fffff807ffffcfffe07e7ffff3ffffc71ffffcafffe0007fff00fffe000000000ffe1ffe7ff8ffffe1ff1ffe6fe
  | 5, 0 => 0xfffffffffff00fffffffff80fcffffffff878f3fffffffe666ca
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x8d922a805000044b62828500002c30a22240000c186088810000a9008282000006024802a0000004920000500000000000000
  | 0, 1 => 0x6c000005050c05a000000550305a000000550303600000000af03600000000af000edb6aaaa50000edb6aaaa50000e924aaaa00
  | 0, 2 => 0x7e00005555af048000055550002400005500ac01200005050a3070000044448a00ec18619993500e000011112506c000005050c
  | 0, 3 => 0x5a4169300005c5a4120100000c392606d802a0339204db000053392004900000307eedb6ffffff07eedb6ffffff07e00005555af
  | 0, 4 => 0x21244fe2828f321204da0000f31b03c71a222ca1b014510000ca606c38e088835606028a0000357b6124900000f5a4bb0182820c
  | 0, 5 => 0x7b616db0000ff7b616db0000ff7b616db0000ff7b612490000af780ffffaaaa5078016db0000504249f922a80fc42416920000fc
  | 0, 6 => 0x9c920018007001c0200180060087f00005555af80900000001007fe16db5555ff7c816db5555507b6ffffaaaaff7b6fb6daaaaaf
  | 0, 7 => 0xa5b400c005d03a0bc18e089911a0b400c001901a01400c000800ded320180070cbdb20498007039c9a9018287009c96025802f00
  | 0, 8 => 0x1f02061c4668a1d02c71a266421d020618066021802061802200e0f428e001935b9b404d001903a7f400c555dafa0f400c111925
  | 0, 9 => 0xb81606d802a00849e924aaff008496024807f003d2606d807e0321244fe0078f321244fe287853212406c0078031f034718066ca
  | 0, 10 => 0xba5606dd52aacbdbedffaaff53bdb8ddb2ad553bdb606d807f03bdb606d807f03bdb606d807f03bdb0049005503b81edffaaaa50
  | 0, 11 => 0xc0f8300119125c6d830005850cc0dc386098914c0d8300018104c018300008000fff76ff807fffc6d76b6807ffcbff606dd57faf
  | 0, 12 => 0x1f03801c6468a1e03c31a626481e038018606081803801820200e0fc30c019905e0f838a018135dad930101810cc7f830055d5af
  | 0, 13 => 0x849e924afaf00849a9008787005e4bb0187860c4249f920780fc4249f922f805c4249b0007800c1f0386186660a1f03c518606ca
  | 0, 14 => 0xdedffb7afaf5cded56b72d2d5cdedbb0187870cdedbb0187870cdedbb0187870cded120105050cd81ffb7aaaa50d81bb01828200
  | 0, 15 => 0x202408e181831ffffb6d87ff0f849e92487ff00636db6c07f80ffffbfdb8787ffa5badda8787f3dffbb01d7d7afd93bb01d2d2a3
  | 1, 0 => 0xe09c38e199910e05c38e198834e03c38e189831e01c38e088810809c10419990042497921980fc404838219803421244de1818f3
  | 1, 1 => 0xe0fefbebbbb75e0f2e38b33365e0fc79e199975e0fc38e199935e0fc38e199935e0fc38e199935e0fc30c199925e0f0208111125
  | 1, 2 => 0xfcfe38f999f35fbfd7df1999ff9b9d5551999cae7fc38e5dddbfe71c38e4ccc9ae6fc38e1d9d3de5fc38e19dd37e3fc38e1999bf
  | 1, 3 => 0x1000404040820000470202040000002060600000004106000c0feffb8f9f9f3d3e2788f9e1e39fdfe3ef99ff375d4a3e399e636
  | 1, 4 => 0x1e03c11e606c80201c106600c802010004400880001c102200400000800660000c1d877061e1c61d02471e066c201004706060c2
  | 1, 5 => 0x6462aaae666351e03821e666081d02861e666020402820e6660004000004444000002820a222000301c706660caa2b5c1c6619c9
  | 1, 6 => 0x1b03c71a222ca180fdf7aaaa501803c71a222401803c71a222401803861a2220018010410000000603c30e666c80502c70e666c2
  | 1, 7 => 0x1803c71e622401903c71e262c21903c71e262c21803c71e262401803c71e222c018e3c71b333651e03c71a626481d03c71a26642
  | 1, 8 => 0x1e03c71e666c81d03c71e666c21c03c71e666401c03c71e666401c03861e666001b03c71e662ca1a03c71e622c81a03c71e622c8
  | 1, 9 => 0x1f03861e6668a1f03861e6668a1f01c516644ca1f014716464ca1f0d1c74ccc9a1f03841c6468a1f03061c4668a1f0104144448a
  | 1, 10 => 0x1f03c71e666ca1f03c71e666ca1f03c71e666ca1f03c71e666ca1f03c71e666ca1f03c71e666ca1f03c71e666ca1f03c71e666ca
  | 1, 11 => 0x1f23c71f676eb1fc3c71e767ce1fa3c71e677cb1f63c71e666ef1f0fdf7eeeeda1f0bdf3eee6da1f07cf7ee6eda1f03cf3e666da
  | 1, 12 => 0x3f27c7de67ecb7f63efbe666ff5f43ef3e666fe3f23cfbe666fb1fe3c71f777ef1fe3c71f777ef1f83c71f777ca1f43c71f766ee
  | 1, 13 => 0x5000a000004922800500000000780000dfdbf71e7e7cededbb21e7e70c5f4bf71e7e6cebfb7c7de67fcbbdb686de67f03
  | 1, 14 => 0x5a4522578780c00040247878000000000505000000402428280001004f27860f29c92493f807f07b616db7800ff00004927800f0
  | 1, 15 => 0x21044fe6868d226c44fe2d2d5c21244fe28785321244fe2828f320044fe282850200004800000000044b67878f001044747878c2
  | 2, 0 => 0x21244fe7878f3212406c7878a321204da7850f321204787070e3212a948d2d2a321200485050a320044fe78785020044fe7828f0
  | 2, 1 => 0x23644fe7d78ff212edfefafaf321244fe7878f321244fe7878f321244fe7878f321244fe7878f321244fe7878f321244fe7878f3
  | 2, 2 => 0x3d264fff87ef339264fff87af3a1b44fe7879f37b656ff7878ff7b616db5050ff27e44fe7d7dff27e00485555af25a44fe7d7df3
  | 2, 3 => 0xe13c7fe78f8f3e0fc7fe39b975e01c7fe28a850e0fc3ae79f935e0fc79e7999f5bdb64fff87ff3bdb606dd07fa3bdb606df87f03
  | 2, 4 => 0x1803cf3fa22f01f03cf3ee66da1803cf3aa22501f03c71fe66ca0201c927e00f8e7fc7fe7dfdffe1fc7fe79f9f7e1fc3ce59d9b7
  | 2, 5 => 0x1f07c75ee6eca1807c75aa2a400406824fe7e002325cfe7e78fb23254fe7c78fb2124cfe7e78f31f03cf3fe66fa1f03c71f666ea
  | 2, 6 => 0x3803c79a222401f07cf7fe7efa2526cfefe7ef325244fe7c7cf32126cfefa7af31f07c75fe7eca1f03c71f676ca1807c75fa7a40
  | 2, 7 => 0x3a07cfffe2af83927cfffa7af33927cfffa7af339254ff7878f33923c79f272e33f07cffee6eda3f03c79e666ca3807cffaa2a50
  | 2, 8 => 0x3f23c79f676eb3f210495454ab3d27cfffe7ef33d27cfffe7ef33f07cfffe7eda3c07cfffe7e503b27cfffe7afb3f07cfffe6efa
  | 2, 9 => 0x3f27cfffe7efb3f27cfffe7efb3f27cfffe7efb3f27cfffe7efb3f27c7dfe7eeb3f2786dfe7eab3f23cfbfe76fb3f254ff7c7cfb
  | 2, 10 => 0x8d927f80f00209d107f80c839289497f800300089007f8000000000055000000089002a80003fe7cffff7fff3f27cfffe7efb
  | 2, 11 => 0x4009f927f80504009f927a80f04209f926e80d84249f922f805c45a9f922ad5534249f922a80fc4009f922a80504001200000000
  | 2, 12 => 0x4249f927f80fc4249f927f80fc4249f927f80fc4249b007f80ac42416927d00fc4241e107700ec4247224d52aac42412005500ac
  | 2, 13 => 0x47e12005555af46c9f927fd5fc4369f927fd0ff424ffb6ffaafc4249f927f80fc4249f927f80fc4249f927f80fc4249f927f80fc
  | 2, 14 => 0xdedbb01d787acdedbb01ff870c5e4bf93ff86fc5a4bf93ff82fcc2d9f927f81fc7b69fdb7f80ff7b616db5500ff47e9f927fd5ff
  | 2, 15 => 0xe7fdf9e7fddffe2fdf9e7f99fde2fd38e5d99bde25df9e7f88fce0fdf9e3b9975e01df9e2a8850e0fcb8e7f9935dedbf93ff87fc
  | 3, 0 => 0x1f03c71f766ca180bd71ffa2401f0bd71eee6ca180bd71aaa240040a920ffe6004349ff27fe0fe4349fd27fc0fe4249fb27fe0fc
  | 3, 1 => 0x5f03e71e666ca580bff3aaa2505803e71a22240464bfb2ffe6fc4649f927fc4fc424bfb2ffa2fc1f0bdf3ffe6fa1f0bd71ffe6ca
  | 3, 2 => 0x5b4bff3ffe2fe5a4bff3ffa2fc5a4bff3ffa2fc5a49fd37f80fc5a43e71f722ec5f0bff3fee6fa590bff3fae2f25f0bff3eee6da
  | 3, 3 => 0x5f49fd37fc4fe5f43ef3ff66fe5f43e71f766ee5f412415544ae5e4bff3ffe6fc5e4bff3ffe6fc5f0bff3ffe6da5c0bff3ffe650
  | 3, 4 => 0x5febff3fff7ff5f4bff3ffe6fe5f4bff3ffe6fe5f4bff3ffe6fe5f4bff3ffe6fe5f4bff3ffe6fe5f4bf71ffe6ee5f4bb61ffe6ae
  | 3, 5 => 0x600dffe2aa850424dfb67ff8fc4249f927fd0fc424dfb67fa8fc212cdfe7ff8f321244fe7d78f3212cdfe7af8f3000c9247ff800
  | 3, 6 => 0x636dffe7ff8ff6369fda7fd0ff63656fe7d78ff63612485550af624dffe7fa8fc6249fda7f80fc612dffe7af8f361256fe7878f3
  | 3, 7 => 0x464ffb6fffefc3f2fdfffffefb380fdffaaaa50252edfefffef31f0fd75fffecae3fdffe7ff9ff636dffe7ff8ff636dffe7ff8ff
  | 3, 8 => 0x7f4ffffffeefe7a4ffffffaafc7f2fffffefefb792fffffafaf37f0ffffeeeeda780ffffaaaa505f4fff7fffefe580fff7aaaa50
  | 3, 9 => 0x80100000000007f6fffffffeff7f6fb6dfffeaf7f6bffbfff6ff7f67effff7eff7f63e79f776ef7f612495554af7b6fffffffaff
  | 3, 10 => 0x8490000555500801e924ffaa00801e924fafa00841e924eeee00849e924afaf00849e924aaff00837e924aaaaaf801e924aaaa00
  | 3, 11 => 0x849e924ffff00849e924ffff00849e924ffff00849e924ffff0084989007fd50084940247d7d008492820f777008490492555550
  | 3, 12 => 0xbdb606dd57f0387fe924ffffaf87f00005555af86de924ffffac85be924ffffa3849edb6ffff50849e924ffff00849e924ffff00
  | 3, 13 => 0x859e964ffff82849ed34ffffc0e4febaeffff35e4fc38e5ddd35e0febaebbbb35dedfb25ffff0cdedbb01d7d70cbdbe96dffff03
  | 3, 14 => 0x9c93c71f777409f1fd75eeeeca9f13c71e666ca981fd75aaaa409813c71a22240869fd34ffffc8869f924ffff88859ed74ffffc2
  | 3, 15 => 0x9f9fd75ffffca9f9f965ffff8a9f9bd71fff7ca9f97c75ff7fca9f93c71f777ca9f9104155558a9c9fd75ffff409c9f965ffff00
  | 4, 0 => 0xa49edfeffff50a49e96cffff00a13edfefafaf3a1344fe7878f3a01edfeaaaa50849edb6fffff0849e924ffffa0849edb6ffff50
  | 4, 1 => 0xa5bedfefffff3a5bedfefffff3a5bedfefffff3a5be96cffffa3a5bcdfe7ffdf3a5b6cfeff7ff3a5b44fe7d7df3a5b00485555a3
  | 4, 2 => 0xbfbfdfffffffbbfbf96dffffabbfb7cffff7ffbbfb3c79f777ebbdbfdfffffff3bdb7cffff7ff3bc9fdffffff50b81fdffaaaa50
  | 4, 3 => 0xc6dbfb2fff7fcc6d9f927fd5fcc6d12005555acc49ffb6ffff50c49fb24ffff00c25ffb6ffaafcc259f927f80fcc01ffb6aaaa50
  | 4, 4 => 0xdfdfff7fffffedfdbff3fff7fedfd3e71f777eed81fff7aaaa50c6dffb6fffffcc6dffb6fffffcc6dfb24ffffacc6ddfb67ffdfc
  | 4, 5 => 0xf8156ff282850f813e79a22240f811249000000f811249000000e7ffffeffffffe7ffb6cffffafe7f9fda7fd5ffe7f56fe7d7dff
  | 4, 6 => 0xfdbffffaaff53fb7ffffaaaafff81ffffaaaa50f81ffffaaaa50f81ffffaaaa50f81ffffaaaa50f81fb6daaaa00f819fdb2a8050
  | 4, 7 => 0xfc1ffffeeee50fa1ffffeeaad8fa1ffffeeaad8f91ffffeaead2f91ffffeaead2f8fffffbbbb75f8fffffbbbb75fedffffafaf5c
  | 4, 8 => 0xf81fffffafa50f81fffffaaaf0f81fffffaaaf0ff1ffffeeeedaff1ffffeeeedaff13e79e666caff1124944448afc1ffffeeee50
  | 4, 9 => 0xf81ffffffaa50f81ffffffaa50ff3fffffefefbf93fffffafaf3f93fffffafaf3f9356ff7878f3f9312495050a3f81fffffafa50
  | 4, 10 => 0xfc91249555500fb7fffffffafffb7fffffffaffff5ffffffeefefa5ffffffaafcfa5ffffffaafcfa59fdb7f80fcfa512495500ac
  | 4, 11 => 0xfedfffffffffcfedfffffffffcfdbfffffffff3fdbfffffffff3ff9ffffffffdafc9ffffffff50fc9ffffffff50fc9fb6dffff00
  | 4, 12 => 0xfff1e597755effff16797575effffd3cf5dddbffffbb49d7d7affff726dd57faffff16db5555fffff12495555affff12495555af
  | 4, 13 => 0xfff526d7d7daffff526d7d7daffff16db7d55fffff16db7d55fffff3e79f777effff3e79f777effff3a69f777affff3a69f777af
  | 4, 14 => 0xfffbb69fff7affff9fdb7fd5fffff9fdb7fd5fffff9b497fd5affff9b497fd5affff7effff7ffffff56ff7d7dfffff56ff7d7dff
  | 4, 15 => 0xffffffffffffffffffffffffffffffffffffffffffff7dffffefffffb6dffffafffffb6dffffaffffdfff7ffdfffffbffbfff7ff
  | 5, 0 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 644 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_624 : ∀ i, 624 ≤ i → i < 644 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 20 624 = true)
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
private theorem wjoin_576_644 : ∀ i, 576 ≤ i → i < 644 → wireDOK i = true := range_split wjoin_576_624 wcheck_624
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_576 : ∀ i, 384 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_576
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_384_644 : ∀ i, 384 ≤ i → i < 644 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_644
private theorem wjoin_0_644 : ∀ i, 0 ≤ i → i < 644 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_644
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 644 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_644 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 644 then wireAt i else 0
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
private theorem z5_c5 : span (Z 5) 2 160 = true := by decide +kernel
private theorem z5_b5 : ∀ i, 160 ≤ i → i < 162 → Z 5 i = true := span_ok z5_c5
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m0_2 : ∀ i, 128 ≤ i → i < 162 → Z 5 i = true := range_split z5_b4 z5_b5
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 162 → Z 5 i = true := range_split z5_m1_0 z5_m0_2
private theorem z5 : ∀ i, 0 ≤ i → i < 162 → Z 5 i = true := z5_m2_0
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
private theorem z6_c40 : span (Z 6) 25 1280 = true := by decide +kernel
private theorem z6_b40 : ∀ i, 1280 ≤ i → i < 1305 → Z 6 i = true := span_ok z6_c40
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
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 6 i = true := range_split z6_m1_8 z6_m1_9
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m3_2 : ∀ i, 1024 ≤ i → i < 1305 → Z 6 i = true := range_split z6_m2_4 z6_b40
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 1305 → Z 6 i = true := range_split z6_m4_0 z6_m3_2
private theorem z6 : ∀ i, 0 ≤ i → i < 1305 → Z 6 i = true := z6_m5_0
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
private theorem z7_c28 : span (Z 7) 16 896 = true := by decide +kernel
private theorem z7_b28 : ∀ i, 896 ≤ i → i < 912 → Z 7 i = true := span_ok z7_c28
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
private theorem z7_m2_3 : ∀ i, 768 ≤ i → i < 912 → Z 7 i = true := range_split z7_m1_6 z7_b28
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 912 → Z 7 i = true := range_split z7_m2_2 z7_m2_3
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 912 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7 : ∀ i, 0 ≤ i → i < 912 → Z 7 i = true := z7_m4_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446462585826967552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462585826967552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446462585826967552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [1, 11]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [2, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [10, 15]⟩, ⟨.or, [6, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374325943885627392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340282366920938463463374325943885627392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374325943885627392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374325943885627392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_112349__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340282366920938463463374325943885627392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y false) ≠ renamed (Fin.snoc y' false) :=
    ⟨fun i => (22 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_112349__k11.GateElim.gate_elim 6 renamed false u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y false)) = (fun x : Fin 6 → Bool => (18446462585826967552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z false) = (fun x : Fin 6 → Bool => (18446462585826967552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_112349__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_112349__k11

theorem PEqualNP.Outside.V_meta_112349__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374325943885627392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374325943885627392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_112349__k11.Seven.upper, PEqualNP.Outside.V_meta_112349__k11.Seven.lower⟩
