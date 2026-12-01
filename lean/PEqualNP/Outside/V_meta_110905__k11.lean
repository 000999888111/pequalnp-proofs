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

namespace PEqualNP.Outside.V_meta_110905__k11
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
def goal_63 : Nat := 0xfffffcfcffc08000fffffcfcffc08000fffffcfcffc08000fffffcfcffc08000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(2, 34), (3, 35), (4, 36), (5, 37), (6, 22), (6, 38), (7, 15), (7, 23), (7, 39), (8, 24), (9, 25), (10, 26), (10, 42), (11, 15), (11, 27), (11, 43), (12, 28), (12, 44), (13, 15), (13, 29), (13, 45), (14, 15), (14, 30), (14, 46), (16, 24), (16, 48), (17, 25), (17, 49), (18, 22), (18, 26), (18, 50), (19, 23), (19, 27), (19, 51), (20, 22), (20, 28), (20, 52), (21, 23), (21, 29), (21, 53), (32, 34), (32, 36), (32, 48), (33, 35), (33, 37), (33, 49), (40, 42), (40, 44), (40, 56), (41, 43), (41, 45), (41, 57)]
def r1sG : List Nat := [2, 3, 4, 5, 6, 6, 7, 7, 7, 8, 9, 10, 10, 11, 11, 11, 12, 12, 13, 13, 13, 14, 14, 14, 16, 16, 17, 17, 18, 18, 18, 19, 19, 19, 20, 20, 20, 21, 21, 21, 32, 32, 32, 33, 33, 33, 40, 40, 40, 41, 41, 41]
def r2sG : List Nat := [34, 35, 36, 37, 22, 38, 15, 23, 39, 24, 25, 26, 42, 15, 27, 43, 28, 44, 15, 29, 45, 15, 30, 46, 24, 48, 25, 49, 22, 26, 50, 23, 27, 51, 22, 28, 52, 23, 29, 53, 34, 36, 48, 35, 37, 49, 42, 44, 56, 43, 45, 57]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [12176350713368, 7873028826146, 14341586035215, 45161817580592, 7752769738767, 23266158060068, 7787466727958, 21067050918960, 15483475531288, 45170408167472, 45110227051044, 23150059264022, 15483576198166, 15453528793634, 20951038168854, 7787465155094, 21067034272816, 45140461753890, 15569576665636, 15453530366998, 12125012891663, 14375491409432, 14375491999768, 45170289938200, 12270942818082, 21066933478448, 7757031288847, 21067050459684, 12271075337250, 21066934261272, 21067051049520]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 14
  | 5 => 349
  | 6 => 2211
  | 7 => 1112
  | 8 => 49
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfc0c7780f8972a5be641b2b5bbcd1ba8ae9bff9896dfcd577af83fea5ab04d1a5373c8905164031125e8d9291d3badde0b531ea8055c6cb6
  | 5, 0 => 0x3845593537302b79362953a73588d912332ba0f130c5e5ad2d7b6b112a5d7cea29ae17b2291c581228ee795a27f7ea3b27df2c5727d7402126e78c7f26ddaf09260ac0122413eafa23a14945227ed7fb2219c91b21a79351210e3cec210111c120b923011fcacef91f44884e1f139f521ee56f8f1e39f87c1ce7c1d01ce757521a66264819f378791895e670183952b9180438fa1548a24714c85977148473b9139486d411bdc50710d3b1df10bbbb3a106519710f8fc4b50f788ebd0cfbb6140bd832640a4c095609bcd70d098e75e5084999c108429c6507f7835e0731585e0524cb04051d746704c56a3f048e1fd0043d29d6030086590208b0e301550227
  | 5, 1 => 0x5d267c475cf529ef5a87a9f35a6a6e375a2d4001588839d157bccbeb5789e5d955fd3b7955650bf254f81bdb549186f7548d3f01544225fa54387a0753e1bcf952fdff3e529065f9515079bc50fc5f6e50ec5f445076a1574fd971764fb7ea954f29cdb14e97e30e4e7690984e0edee54ce79d254c506a4f4c429d704c419e554b4677904995899a494d3fbb48fb7d4148f4c25448ea7d824892a44247f55f884770f2ed471afe8846365c7f45ac37034522514a44c058ae437f8465436abe20433d5c3f424779f5418c455340a30da83e400e993e3717bb3dc3838a3d2583083c82eefa3c5e0bbe3c0cf6f23b5f0c913b4810523b18453639ed25ca387e2cdb
  | 5, 2 => 0x8f9929d28ebfd9e68ccf69df8c0549df8be33e8e8bba30d88bae16cf87dcc04686ca8df9869a8cae86313241843eaef583f31f1d83232606829996b3819d35ba813b21da80354dc77faa76997f1e82c97cac68067b32ef2279125e5578b8bd7478946e7776935ead7659f05b761543f27564d29174a66fdd747cacf67471565c7445150873a26884735d01837237951970a1adbe70101ca8700d18096ed086dd6d6087c76ce11b806cbf064f6ca3a4ed6c9d9d9d6b0a935f6a42492c69f2b7b869d04f436967906d687a69476757f2b364ebd0a463a0d869634d1f906320c17463076b89627cf5e062531cc85fd9e9c25f15e7a45e5f975d5e56b7345d8c5c5a
  | 5, 3 => 0xc054e300bfed0b20bfb2b443bfaac3d9be76ac0cbe72e73fbe53fb98bd4327cabcc71c1aba376d64b9154098b847e63fb8262294b7d063b9b7cf8d98b68ec864b62a04c1b595a7d9b52dd161b4d69529b32991b0b13d96a6b0b68054b0b13c70b09a43c7b075f029af500badae725cceae15b0ccad4f5a67ab732be0ab4943f9a9db145aa914f2cea905a175a8fd9e37a8d7aae4a8b702b8a84ab352a78ea751a6fef494a6ef484ca6b3929aa62b41eba582a780a579d938a50f7ccca3a06abea2d89362a2764f31a0f442dba0aff884a0767a399ec4d0589cdc36bd9ccb74169b9dddc7988ef14a97d40818979fec6096f8a62893b29a81918d6bff912eb4aa
  | 5, 4 => 0xef9b6796ef900c94ef4fed97ed7e3653ed06bd83ebeb8a70ebc154f4eb6210c9eb1fcdf2eabcf86ae90a0020e8f90e6fe825e3bae7d92759e7bf37cae7bc92d5e7476063e727e803e422356be36cc4dce1c593f3e19d2694e1528627e0e190c5e0d34db3df954e5ede1a7a5cdde1df93dc35b09ddb3483dbdb0440bdda9ce9e3d83aa827d7d1e3bed769ce4bd65bfc4bd51a18d7d26a1647d25af0f1d2573a2cd0996a28d02a5206cea2b391ce779551ce6353eecd39813dcc81bb53cc0c16e3cbef476cca456e7dc9cc96b3c8e62669c87cf934c8174485c7a80030c50eb80fc4e29bcac416ec1ec3158424c30907d1c2d8f28bc22af783c197c199c055b4bd
  | 5, 5 => 0xfff4701dfd754598fcff1268fcbe428afc84a2c0fb7bf42dfab5b065fa7fe7e3fa221f38f98a93b0f959002bf8a2cca5f777320ef76515fef7108738f6446dc4f4dc4d35f45a288bf3dda934f3dcd4a4f2f2f485f2f2dc26f2d5c7c4f1d452c3f18f5e80f10e48def0f7c78ef063a14cf034df3d
  | 6, 0 => 0x76544d3073bbccc0723b13c06fc084b06ac1f1606aa83e806aa428206a973f706a65872069b99770683a34e0659872905cfeca305a0c98105976ff9053de0eb04eeec7d04e2fb7d04c24e3a04bdecab04a4860c045dd3cc045c690e045a31c5041fddb20413870c03f7a40b03cc4e7a03c84656039424b80354218103521989032c26c1032bb4cc031cc44e02f084a502ee6f8502de112f02931e60028e06ff028a98f90282d72b025e5084023a834601f4ed6b01d1a7a201cfc98501b5721a01b0da2c01765b48016e2183015e878b012a192c011524d30110f0d100f342c900e6083400d3b8d000d2cec2009a58ef008169d60044de7a003333de00276699
  | 6, 1 => 0xeabf9e60e9c72eb0e84ae110e7c49d50e7a64700e6c91220e62efad0e54d2d70e38b01a0e2757550e1706c70dfb5bbd0de3c6b80dd920b80dd09ea60d8980780d5989820d5296360d3b0df90ceed2df0ce0e7820cb2a2ff0cb26ec30c9536490c4f09050c4e1af20c3031440c2ff2a20c2638f20bed97cd0bcb2eff0bb5193e0b8506bb0b72b0840b49dce00b11affb0ae7db880ae3bb720ad0faae0ab534e00aaa7d3a0aa819660a642bcd0a5e22ef0a52c01809e33d1b09dde17509d4e86f099efa93095cae8a094735c209447f5109308a8508d010fd0890e91d088fc13e0885999c087edc3e087600ac0864c5f2083d163407f8782d07e8fdfb07b39713
  | 6, 2 => 0x152f7b4815231f5a150af0cd14fbe9f214fa456f14bf904714ba439b14b67c2e1492531c147ca2171478c2a5146edd9c1456a98c1450c3d01440bb0014390a691426d7f914266d3e141710ed13ef796e13c5cf1a137f9474133c75d6133622cf12e4520812be928312ac2609127fcc1a125b452f12529928123d7664118661c7117c6c9f116d304411647fb01159ada0115286621137825d112d956e1120eaba10e9b9e910e27c6710d5488e10b44504108d6dfb10583fa81045747f103aa9c110306e62102a083d10130d2d1000f0690fdb22650fcdd8480fabb6c30fa4b9670f4cb4460f3e842d0f3a2f250f25e6780f1d4f220ecdba470ec97f570ec96f1a
  | 6, 3 => 0x1b2e92191af6a3d61acbbb391ab036231aaa911e1a7543dd1a26bd8419e5543e19c2bfe619be8c6d19801457197916fb195d11de195ba19d194477d51943efde1939724f19348110192481a618f7901a18cdf4fa18a5700018971fe9188460761868019318622c75184b8856184038d518085121180438fa1801d73117f2a71617d8dfc617b91ff317b577ad17b3f31117b01df217a4fc3a178dd166177c84401766b2a61763909017616bc017442904172c9edc17196a9e1705032816f2b71316ef6bb6169a44a51692fa081669472d163e42871631d049162950251627d0d11614266215edf08215c7d8c515b2e877158a0179156585c315547226154334ae
  | 6, 4 => 0x22d90ce822c9969a22a836c322620b692251588f222d90072225c94e2219ec76220256a921f09a2a21c625b821ad4121215bed4a2151211d2117784220ee334f209e212c208757682079e931202f24052012dee12003e0222001fb171ffca32d1fee675a1fcdac661fa9db7a1f87460b1f84781b1f6655fc1f4400ec1f1208151f01a0ae1efe0db01ef4fbe41eef67921eac8e6b1e59de031e3f4d4a1e2b10ba1e19118e1e080dae1de9dcf51ddb27851dc13c901d9b67cf1d8960331d83142f1d63c19f1d5b138f1d5416331d186b471c7200081c6d42381c6c83e91c616cc91c5f5fae1c4fd5821c37c9811c29f4031c1b380d1bff07b81be19c751bc50028
  | 6, 5 => 0x2988b0dc2944d2ec293ab3902938c7a7291d7b1629167dba28de943428c9695b28c57cdb28bcc3b128b0994228ae8e0b28a600a22875243727bc766a27a490b427858d412761067a2747c8d4274262f9272341bf271c0af9270e321a26de03ce26c3059626b7adad2686b2d42678a09d264d853d262f3b9c262c23dc2615895c25cb7c4425cb7b5a25bfb28025939c472583c12225826ef325696f64254d64432512cf27250324b124fc642624ac957624a018cd247d35e92468e730244ca1a42449ded2243361de2418bf8f241148c523fe273c23e17732239a67e3239759de2391042423844d18235f77532346acc2233463e32332c8b522ff1e5d22ed074d
  | 6, 6 => 0x31a5858a315627e83144511731291b7c310c9c8b30fbee6230f79f5330d9089d30cf848730cbe07c30a56afb306914e63058c0653020e8263019c3242fe1f9f12fbb95322f5a073d2f3f17542f3723002f24acca2f08af502f085c782ec5bb312ea1ec212e85e4ec2e7db9ab2e672da42e5ce8c32e4278472e30d4252e1f77a52e1e3c662df5eb342dd3b0c72dc80cf12d8ef9082d432ed12d15b2c82cc042282cab5dc82c6fcbe02c6ac61b2c5227c92c1706cb2be61b3c2bc607db2ba593ef2b90449d2b2d316e2b0586a02ae931522ae09e972add4adb2aceb5e62abb43152aaf9c222a73fbd42a5e4fbe2a5da1ce2a348fdd2a12a1d929e98c4a29ae17b2
  | 6, 7 => 0x3899336d3882791f386a585f381b167138167ae637e1877237afc7eb37a610c0378b21f73787ac1e37866f1137856c1e3758db6637334e0e3732e8913731aaf6372947ae36cbd06936a75b373698c59b367ff6ad3649c639363250b435bd609135a90238359e05143571c98535676a723553c003353ea5f835073c9e34d3cd2334c87da2349cce1f348f592734686829344a042034477e94343d7f8c343038db33f0ee8b33bb875633b1403633a457e1339ae0f833905d71338eee31336a64763334e2be33292e0733266d19331d4d4f331a168c32fb9e7832c68754329c6b2f328f0b85327ceb5932631be5321213ce320176c331fe0d0531f93b9e31edca90
  | 6, 8 => 0x40998d92409506124069bbff403acdaa40174a3b400d9ca33fa6ae2d3f8552203f6dc2573f4d2ac13f349da03ecb41073eb96c723e92487b3e3740d13e3495853e2197f13e1787fc3e13f52c3ddcaf603dbba3253d75b7c83d192f863d0964093ce31c9c3cdc011d3c9b23ae3c998df33c8c24ef3c631bf23c55f1333c144d0b3bbcb9493ba996df3b71a0423b4da7f03b4051343b3b6e603b1828e53ae911df3ae7d0a73ad0183e3ac792173aa80e653a9a58ff3a8ed1a33a7849183a50dde43a3ec4f939efcfc439c998d039846525397c2e233974e3e63963151439582051393de76a39107a183908b1e038f5870538e6477d38dd5a4f38d81a4f38a0cef3
  | 6, 9 => 0x4866a60f481a46ba48055a2148052aaa47e41fba47abf32c4771761f4768e364476781d14745c130472d29ea4700bd5b46d93eaa46c276fb469df156469a7725468818e7467eb3f54677a6324676f1a4466710ac45f7fb9a45ecefed45e570f145ae86af45a6b8fc459636134566d901455891e045492157452dd6fb452209ab450e5f3c44f555ab44f15a0144b4c39744aaf97e44a876ca44a33aa34499b96b4444bb3743f90ea943ce69ec43a44fc6434afcaa4346daab432d97ad432ceb27429088b3427fa2ca424366204213ee9c4209a8fe4206553241d1413241d0b38c417e354b416702884163ba0f415e26f64158260c414f5b9b411f391140bba6ab
  | 6, 10 => 0x4fc83bdc4fbb12c84fb1818e4fa8ae874fa780704fa25b594f6cd6a04f577c8a4f4d8fa84f4d4ca74ef6351e4ea3d3374e73139f4e3c98704e2f67324e2b5af84e217a164e11a42f4def34be4ddd40bb4db3104c4d84dce64d793c804d6d785c4d54c2514d5425494d4ed8184d4d36414d3606c54d0e54054ce105324c82c8724c5f60794c4ec5324c41a5474bf13adc4bc75c214bbe19544b6b3cc54b6a24814b51c4584b28c6b14aef72714ae52d904ae1a1674ade30344addadaa4a9814674a5bf5944a5051be4a3a347d4a070e0149aa6efd497cdb334979c3194974297e49363034490a157348ee625548e048ae48dc2ce348d83da648cbcb9048ac8eca
  | 6, 11 => 0x55b48776557ba261556673e85566494055471a1f5521783a550abdec54da633554d6aa0e54d31b0054b5fefb549e85825485cacc54835b5c547b5207546316035448f617541fe29d5415a57f541366c4540c696853d9e845539b2a71535b9afd531b61cf52f0d9d752e5fe1d52d83cd952c2bfe952bd9d57529b351c5295d8ff5280ec5e5276235b526f7d7f52384ea75205b3f851fe055951dc04d051d9883e51d5077451c85018518bc3c5515e6cf95120b8ad51042cd050f3d63550f19bae50ef708950ec5f4450e9533d50e050ef50bd7cb650a1463d509c294e505e8cc2505d9a43502fe9645018a23e501732fe4ffd24aa4ff052fa4fd792004fd23c92
  | 6, 12 => 0x5dc0b3195d3f7c1f5d26f1e35d06d9565c8091a95c3d67ab5c22b63d5c1c8a2d5c1c1f025bef5c035bbfac375b8cab0a5b6021595b43d9fb5b25dbfe5b0f21b05abdb0d15aae4c025a9fccc95a82c9205a67f1405a1a98785a064da759d783b559d038e159aecd995979cd845951222e5948ee2a59417320592ec8b7592e0344592bda1e591381dd5890fe33587d810b587984ba585cb54c584e7c46583e2996581edb6c58040cce57e4acff57e0689457dc1a7b578abe42577fa7ce57701574576df88e575a7dd15759fe29575614875721211356d28a0656c745bf569dbf2156934c7f5672e7af56301aa3562f84935605320655fa001055d85f3c55d024dc
  | 6, 13 => 0x64e0059964cf1649648dba396486675a646c64876467845964575d09645746f1645365ba64498495642a547b6403955063ce05fd63c9a0c363a95cdc6361f6766354f84262d7517862d0424562c1930362ac462462ab791062935c1e627534ba6269df11626026a8625cb88c624a6bf4621e531d61ca312161aa4e786196a4096176eefd615ffae861466fcf61313ef861104d2d60e511ce60c3e96260984bd1606e855d604e749d5ff46bb55fd341775fce5da45fc9a70c5fbd69ea5fb4ab965f83559f5f6a22935f642c385f634dc05f5e53d75f5e014b5f5c103e5f336b3a5f23304a5f1a21be5ee1a3815eb2b33f5e76d28a5e3d56ae5e047cd25dda99f7
  | 6, 14 => 0x6d163e0c6ceb49a06c6352d66c5fd26a6c4deda66c02236f6bfa6d0d6bec80e66bdd55766baead9e6b9577d26b8af1c06b50fa1b6afd88186aed17256ae6f6f26ab0add56a9ec9ab6a937e0a6a77798b6a5b304c6a5b17906a42492c69e439ed69cf5e96699eb8cf69877c04690ea340690b5c8668fc363068fc125968f336c768d60ea468c940dd68c86fd568b18ed36846f5ca683820446817d7476814245667ade17b679b07cd679aee0e6710b3c06704377b66fddc9a66dbc04c66c8d7906681e4f866801858667a2cdf664c1a9c6632b3ca662d86e865c3b99765ab0aa86592fe756581a1616564cbee6563edc96537953b652de1ac652113216518378f
  | 6, 15 => 0x75a8906d758349f875744b397573f64175612056755be492750ac3d8750a9f4874fb71a574f2347474b59e4e74a66fdd749da263745b56d67403392b73c1b73e73afb86173abece17391a299737be1037365bd01732aadbb72ede9d372b5477472379519722597be7206a3bd71f8f1c771f6a90971e56b9171ddad4f71c04099718a554a715b5fcd7154627170e8ab1970caec667094df4c709334e5707e0a17705fabec7028ecde701b844b6fc9baf06fbb97076fb0b2a66f96436a6f8047b06f7dafcd6f6bc4636f12bd346ed5839e6eba0fb56eae6a806ea524106e9c42ba6e75901b6e67fb316e43db476e1e329b6e11995d6e0726606def9f8d6d3af770
  | 6, 16 => 0x7de4a6ad7dd59c8d7dc90b447d36d36a7d24f7ed7d2293997d20909e7cef36237cd2d2eb7ca64ce07c948efd7c8d618d7c8c76107c7b64437c696c817c088cdf7beb928d7be925ac7bbcc2a87bba11a67ba42f887b8c3a637ae098ff7a6cfad07a2ddffc79fd4a7279da817f79d51ce979cbbf4879baccb27981b3dc794f7199791436eb790fd28279025e3078ed8fab78eaae9c78c8c11178c5ac7878a17520788e6d497875334a785857417801950377d27680779c4eed7785fd28776ca1d177629181775fc3917730f7cf7714f77e76ed538b76d9592676d5a3c47658c02e7652266776023d3275f1962675dda1ad75db4fb375d10a4a75c9bd8f75b70d84
  | 6, 17 => 0x8513690484f48f3384c0651184bd147584a4658f84878b18847c4d188473b7e4846d7b4d846abfbb8427d92284234c9a84134c9c83e6059783d798bb83d3186083cd53da83c2499d8398f88d8369ee1c836405198352e15f83441bde833ea177833ccb08830a29c582f9f87c82f404e082e5648582baf91f82b5cbb582b2b9ec8256b78f82435bd3821b434281f8d22381f7e2f181ebdfc581e036f781d5b392818d8f4081831c85814d38928115ff0681029ce380fb55b980dda11080c29688808bda1d8082700e802683fb7fe38c177fd69ac67f8677f87f432cc57f33bddd7ef659357ee97d907e685c9b7e509ae17e4c1a387e2239197df291077de9c185
  | 6, 18 => 0x8d143ecb8d11ef748cfa75fb8cc53a928c88fafd8c6cdaab8c6aa49d8c22ca0a8bcca44d8b67f2148b2a03508b1eb0628af03ffe8a90f3578a3578b789ec9e8789e2b31789b7e9ab899ab1318955cc278921a23c890589f888d3531a88d2eac988ca71bb88b86f8e88a54dd588659a438847cad2883bcfd1882bd40887fc13f087c70bbc87b7621e87b277288799548b878245b787613c02875c9fc48756ee2687409c61871a62ca86eee22e86ee53f2867d3797867c8da7864adbad8649fc98863c4b93861b183486193d178601ea8a85f987dc85d58be585c92b7c85bfb1f985add12885a6dfa285a0a7a985972e5d859703a08587a68e856a447e853821a1
  | 6, 19 => 0x944c28d994281a86940a0bbf93bf2c8b938889679387f313936766e19343bd6f93248d5593245ae992f8097f92e3794a92c49f5a92c2a4899294944c928de850923b4d43921f6130921916fa91e28ad091d02bb991a67efe919d30bc9193c3f39187ca979183b672917a794191760406913376dd9107d7cb90f4a3c290dff35d90b96f7490aa6d4790a9b0879093fc1290681ab090583bbe90571a8c90409d78901c981a90057e1c8fc3eaba8f9f458d8f7401858f68be378f5b1dec8f59fe3e8f4ff6308f4951688f42f14c8f3ea2128f2031308f017eef8ee7445a8ebfe1518e24c11f8e099e848e03bf888dc264618db529bc8d87724e8d5612568d533133
  | 6, 20 => 0x9ad0eb389acf7e069ac0ecaf9a7eca539a61b0119a6137be9a5f1f119a5e15a89a30c3c59a11fa2699f61fd799ef3a129972bd209970388c996c31919955506a9941429c993d5a91992e5bd2990f3f6698f8281698ca75d698bb67c19890d1ac98594b8498465a7d984507759838bfd69834b250982a4e1d982a006097f66f0a97eb23e597bcbf8d9791d8389769c8fa9764555a973574c89728d2d096bfc6b296a22b22969ade58967d50c89642163b962ced2c9629fe669618f2c795f373c695f2c4f695eac1909597bde8957a51329569885d956870619557d9409551033e9545b3bd952d84f894c54a44949861fc946d8184945f04c8945ed843945abb4d
  | 6, 21 => 0xa1914f45a1550e8fa14033bda138dcc6a137312ea116c3ada0e6f21aa07a0ca7a0570c04a05598a7a04e9b4ba04686a99fd456449fc5028c9fab89fc9f9736709f90bdbe9f5d440c9f59e4c69f1ada149f15bd259f0723329edc08d19ebdaad29eb5cfe19eaceaa39e7a808a9e6b7b5a9e687bc49e2917319e1faa109dcfbc789dc063eb9dbd4bc09d7d039a9d7428089d704a089d6fc8f59d5ddd8e9d1618869d07c8ca9cd3274e9cbc28c69cb62c479ca689659c79d4429c79a0d59c6bd0e49c64f7779c4fe18a9c3e1d799be5e6819bc3e51d9bbafde49b9f49039b9dddc79b7a383c9b78cc169b5d5b049b44c8329b1f2f519b0c8a479afc5c499af2fc57
  | 6, 22 => 0xa9e238aca9d9bbc7a9c5e82fa9b615bea9850113a95fc428a914ab21a90b9588a8cbc291a8bf0d0aa8bef6f2a812846aa7ef5189a7e6d61da7d8973ba791a954a78ea751a7876473a76625afa7413c57a7402b2ea7316a45a71c8568a719dc19a71550b8a6fe2c77a6dedfa7a6d91a4fa68794fea65e6afda65cca5ba659fc6ba6402e78a619ddb3a60e9a5ba5e78c65a5d39200a5bcd138a5894032a57bc4e7a552b688a53f627da52d92a2a50f7ccca4a9de1fa46cdf88a44e6c8ea42185e1a41f11b2a41c0271a413ad02a3df32f3a3a2a797a35f9fd5a34c049aa2d337a6a2b20ddea2822732a2735fdda258083ca252df2ba21ca778a2090fe4a1ba51fa
  | 6, 23 => 0xb1761377b1702764b13bb3ffb1110a61b1072594b0ea5dc2b0c28d96b0be351ab0b59da7b0b4777ab0b05f53b0ae4428b0651da6b04949e8b043c4f8b01037e0aff18c23afbff875afacd222af8f5173af51d5a9af18d220aebf4213ae7e3bb3ae2ec3cbade3b66aadd8b316add15b64ad8d5eedad89fd59ad66d2ccad5e3b4dad4ee39fad41bf5ead1a4d52acf202e9acd92b34acb904a5acaad9c6ac79d0f8ac44923cac3dd80eac37cd3bac371333ac262f76ac05f031abed9312abaa3e3eaba6a522aba085baab78ae7eab759d1dab6ed3deab6263abab31f666aad92bafaabbbd70aab6fb82aa9e0b5faa994619aa6fb7cdaa5c37d4a9f65c2ca9f38682
  | 6, 24 => 0xba69ed33b9f80dc2b9e5d7d3b9cb3344b9a1f12cb99766f6b98710abb9740067b92ed3b3b8dffdc6b8d98466b8b6a6f7b8a86948b8749894b840e948b81be427b7ed4b8fb7d870d8b7cd6d02b7cd23a3b7b29f24b78887c6b784a116b77da3bab755253db74203acb72f1013b6da0b46b6c44d14b68892d0b6149ba4b6067ccdb6043ba0b5fee40cb5f92f41b5dd9537b5a988f9b587f407b5777071b4ff49ecb4f3c0b6b4d3b8d7b4909cdfb47eb3d7b4647d58b4124c57b3c0ef6fb373d692b3451483b33b6ccfb321bfb6b3093df7b2e55436b2d771ebb2ac420db23e9c82b22aedb1b20295ffb1c3af1db1add2c2b1acf4cfb1a676a3b18b9d34b184f7d2
  | 6, 25 => 0xc183ea12c16c928fc16115dcc14dc08dc14a5b8ec10baab8c107291bc0ed9045c0d9fedcc0a4473ec0a3bb4bc094a830c07d2ccfc0703ce0c0507792c02c271dc005d9d9c003e921bffae932bf818b26bf2582a5bf176b9dbee49a65be934fb4be4c855bbe4b8b82be4b7f02be38daecbe1ba272bde87088bdd1b4cbbdc5e5abbda88b5bbd9f050dbd8bd2cabd336f56bd1e8435bd0ea93fbd0b72e4bcfc5e97bcf785dabcdfff23bcdb4307bcbd6c56bca2df68bc82cd3abc811ed7bc75785abc4c2b63bbf2500fbbe22993bbdb6806bbda1b9ebb9f87e5bb9e01f2bb9df1ffbb64dd77bb1d02e4bb03698cbb03507abae1668cbaca3eaabab9d668ba7213bf
  | 6, 26 => 0xc8e972ecc8e55ee7c8d6c0e0c8d3dbd6c8aeb713c8816e5ec861adecc84c47b9c828ca87c7fde1eac7f0881dc7c4aeb0c7b194f6c7af48afc7af3e81c79bd259c750b952c73f404fc7261422c71c2625c719b06ec6ff2340c6c5dee2c6afe9e5c6a3b830c68af379c63b577dc606effbc5ad349ec59c8622c5938cacc56ca22bc54f379bc53a2607c4e4b0cdc4beeed5c49133a3c462f2bcc4573584c44b3c18c444b9b7c429391cc3fc7435c3d86648c3d57869c3c3e28dc396b020c386462ec364b02dc2f26ad5c2e50f28c2e24138c2db43dcc2d4eaadc2cf8e29c2a4a58cc290f99bc26fd132c25bd6cdc25a4108c23d4c8ec2278493c1c59b9bc1b2f97e
  | 6, 27 => 0xd0ecc225d0d63964d0747275d069b8bfd04f4769d046bf35d0383f4cd036affccfc5b973cfb5886bcf3c2a5fcf16ae3cceff9216cefc2c12cea0ddaece7d85b8ce64c7f7ce2d2e4bce0245aecdfd96b0cdf3ae61cdd641abcdbf8c0bcda837f7cd6f5d7ccd42e197cd380d04cd1152c4ccf475fcccefe047ccd6cac3cc9b7c2ecc81bb53cc5fb16fcc3a7a0ecc36a24ccc23ef13cc22c925cc22b246cbd6fda2cbd0e412cbc2271acbb96a99cb6d6a53cb6cee0fcb386321cb2911b2caf4afa6caa561f7ca93750bca8ab1a8ca6bfb37ca629f8bc9ed3531c9dda500c9d7e03fc9d1f47fc9c6a4fec9c0b707c99bd175c99761b1c90bced1c8fc2275c8f46d55
  | 6, 28 => 0xd775e161d732f190d6f7dcf9d6f41cafd6e942bbd68801e5d66fbae1d66030a0d643a811d634439fd62dfe99d6265c0cd61a96fad5ff7197d5c70b38d5becfc7d5b9ce07d597b4eed567e35bd5620d4dd5218509d4fd6b31d49a26f2d48eede0d459d9bfd4556870d3e3d855d3dd6a0ad3ca4879d3c1ae3fd3bfc934d3b30d2cd3988779d36e291dd36e230ad36aaea6d355e9aed3011eefd2fd043dd2faf011d2ed4bbbd2ce36d3d2a19f05d29ce071d28779c3d27b0670d2594467d2534c70d24421bfd201972cd1ffb53ed1d895e8d19883dbd17c0583d16d98b7d15bca1bd154188fd1348cf6d1252fefd123383dd1132a8ad10f4f2dd0fec72ed0ef8261
  | 6, 29 => 0xdfb2d70adfac60a8df9b51d0df5a1cf0df580298df31e557df0a453fdebd7a25deba314fde8dd9a3de59eb53de3adcd2de15b8ecddecb329ddbe194dddb835e9dd9afd6fdd990b7add2e1100dcf881addcde9eaedcd8bc5fdc9c6251dc8c2deedc68c8a8dc404a56dc3bf838dc331ca6dc078996dc02d297dbd5f4c0db8b834bdb7409d2dac11fb9da85435ada696530da59cc34da499a3bda45ffc3d9fc28ebd9c87b51d9984439d994495bd95670aed92de8d4d8fdbd27d8f6c28dd8e398f2d8af0c8ed8a27722d88ea7e8d88dc970d801cf71d7ed2244d7ecf578d7d1e3bed7cf16e2d7b29005d7b1e63cd7b0afd5d7a547b1d7896a74d7884408d7806947
  | 6, 30 => 0xe731a210e728949ce71f39f8e6e6fc24e6a3e1f4e689cb6ce66b32cee5d07049e5c296c6e5a50fd1e59f57d4e598f35be597b23ee58a4e1ae572c578e571b7b9e546899ce53d9b2ce52e107de5261609e507d126e4bafa15e480fe41e460bd64e4162ea8e3e9880ee3e13b34e3be307de387e2ece3875fe0e3433d8ae33301d0e328c856e3120e08e2ee1332e2cd9d63e298795de29091b2e28233c5e25fbd7fe2524ca5e235a5a9e224fbc1e21c3aa4e210d099e1df2c8ee1933521e16589fde1629bf4e12b4448e1091038e1077c27e0fbf505e0f50ecae0d380e5e0c609b9e0c5837de0580566e0506808e04e7595e03b2f70e0063bfce0015e6edfe354ec
  | 6, 31 => 0xef451470ef265ff7eec703b6eec1b166ee9eb132ee9e71f1ee484ac1ee1cb024ee1892baee086729edf5dd84edf3e471edd0674eed73095eed559ca8ed214f0decf0a546ecd78c36ecd097e6ec993de7ec6e3cd0ec696376ec57018aec40473cebf69771ebedbbdfebc46f2cebc154f4ebbdf64feb763bedeb735b7feb6d7619eb60b92eeb2b5246eaac87b0ea87845bea812dcdea5e8678ea08e548e9fd8954e9f56816e9eff5dce9d57298e9cf6fdfe998859de991f3d1e950b0d4e945fffbe92ff9f7e92b4558e9118e20e90050a8e8f85e2ae8e2d05ee894f86ce867989ce843adc7e8423647e7f9e345e788c630e775cbafe754bd06e74409ade73ffaca
  | 6, 32 => 0xf58341b2f582fd0ff55a79e4f55268caf5392904f5170febf50128d5f4e73e58f4d168d3f4ca4fddf4abc912f496cb4af48d6395f48d1ed8f486283cf45db161f40755ddf3eaeba1f3dcd4a4f3b23405f38dfe05f38566fef352e720f3336a6ff32371f6f32330cff307ce19f305966ef2ef1263f2ecd598f2e8eb5bf2e0340cf2d68532f2ba8bbaf25ee062f1f7af5cf1f50eeef1c8d2f0f19d343af185ee43f16f0b5cf1365513f126c3acf118a607f109a748f0fcf230f0e90fb2f0d93679f0d3738cf0c74ca8f085791df07894a5f06c1d22f037184ef02f1c02efeea7d8efeca372efde14fdefbdacfaef9f7a1bef9df425ef6dd6b2ef551625ef4fed97
  | 6, 33 => 0xfb872f22fb7ffb8ffb7bf42dfb7326b3fb6b10b0fb633f7efb607e87fb57f77cfb43fd17fb42761cfb41bb47fb3bb51ffb30db26fb1e27edfb07b27bfb0411dcfad88e56fab00132faaa67a9fa6726e9fa4e3850fa407ab6fa0ed644f9e45b5af964ae18f90e07c7f90b500df8ea9930f8ce71c0f8cc2d59f8c43d05f8c23d90f8baefe1f8b6e0daf8abbd26f891b54bf8867918f848e324f8368496f821d21ff813c818f7fc4e9ff7fb6bf1f7d3b196f777320ef7759eb3f7735c16f7306ae8f73066ddf72fdda0f71b9671f719df12f70d7b72f6f17fddf6a875d4f68d60bbf687f9d1f6846db8f677c62af6561caff609a54af60545d0f5deb57bf5bf0662
  | 6, 34 => 0xffef6679ffe9bb3bffe65423ffbed04cff7c3e98ff75a0e7ff6cf4caff63f199ff62afe9ff2c663afee8feb7fed977edfebdea76fe3526a8fe1b79eefe182bdcfe0abe9afe08e54afdfb2e21fdfabbebfdd331f3fdd2ea63fd77a705fcf7cf8afccb5bb4fcbdba03fcb17198fc9d3e49fc24eccafc194883fc0b8b9efbeef878fbe3193ffbcd3572fb8c5fcc
  | 7, 0 => 0xe9c72eb0e7f7e710e6bec110e239eb20df434990cfc97570cb26ec30c9536490c6db15d0c5108db0c1f0e000bbdcae60b8506bb0ab417a50a4423ee0a37662809559fcd092efea20916179c090f95ba08a9cc26089f33cb086460ee084bb7c3083b491a07fa652907ca88f707978f740758a4b0072cc772071e3dd906fc084b06edc88306ac1f16068b880006726a3205fd5b9805c16e280580a2f7053de0eb0521868c0516515404d5ab2904b5c5ac04971f27048961b6041fd705041f65f1040f9ee503b6595c032f527402de112f027df79d024753ff01ffb6250143c5010142391700fce9f100d2cec200bf5a2e00a9b6ee00472e260028900600276699
  | 7, 1 => 0x1dc4750a1d96888e1d919b581d2c03951ca116c71c6d42381c4fd5821c4d369a1babc2941b75ba961b27ec1c1abf489a1ab8ea191a8c5d501a3cac251a0e430b1a0381c218fbccf4188fb27018723762184b8856184038d516be2ba416a993be1660a9ab163e42871614266214ba503714b33fef148099ea145da40e1426c87513d2224a13bcccb013b45aae137a88fd13659f5c1318f672127bddfb12718a3412518a1a123d766411f189ee11cf33d111ce637311bc967a1162bb26112e3d68110e5d161109cf3b10ba07d310a735d61095f667108d6dfb107e9cd91073d4a310645627105b00a60f1d4f220f13f97e0ee46b7e0ec8db060eaedc2b0e9dd9ce
  | 7, 2 => 0x2a0b016e29a703d0299997342962d87d293ab3902939234628f9ea3a28de943428d748e828b66c2d28a752cd2844556e280f9e2127f476ae27bd9fd727bc766a27a2dd1227935e962783a867272b7689271c0af926e9630d269d98d625f1c52f25b6467b2527789824fc49b024de89592484a3232458c7552452cdc4243361de2427675d241d4e53241544ca241148c523e17732233e2fb2228477082264100421bd913e216e0155216351582151742e20c46e7420bdcc172061d50f20426ff6203d2ca4203c839220349f49201eedab2012dee12003e0221fe5ed231fd30aa21fce3c3a1fcdac661face0891f6655fc1e50d50c1e3f4d4a1e268b4a1dfb4ab1
  | 7, 3 => 0x3800e7bd37f376e3378b21f73728610b3726a6e33702131136a436823686c9cc35ee7aef35a0434c35847f2a3553c003354283933499b06f34225f2a340c034a33cfe40333c9d70033c0338b33ab47e93380075e337bd49d332af0ac331a168c32f0feb832dbd398328c7aad3237c454320176c331fb38f831d4a15631b123d5317830773155c7bc30da0ebd30cbe07c30ad98653058c065302f7f7030062a9b2ff722cb2f7ab1342f3f17542e672da42e5ce8c32dd3b0c72da2f9af2d6758192d15b2c82cec9af42c7a8afd2be958a62b832bec2b60b1d12b5a38e42b3059cf2b2bdc5c2ae931522addca162ada44522ac462452aac4f872a9081922a700210
  | 7, 4 => 0x478290824769b0084745c13047262b3a46e268c946aad186468a39f04650251245ecefed45dd3277455ae285453eb0fa45315ed0452209ab450e5f3c44f56578443626984421c37643839dd5437ad2c443511705434afcaa431ed64b4318d0d442d74538425fb333425f623e41f7bc0441d1bbf6416bc30e40cf7f42405b27603fe5749c3faa0f863f904bf93f594dd23f3fdaf63f1cb4233f08f0b43eb2b85e3e680d6e3e3740d13e325e973e1787fc3e0563833df6bcbe3dc3e2e03d96b8da3d4cb3413ce5522f3c87552c3c7b566a3bca0a203bb48dc83b4b41b53b2f7a493b2b78583ae7d0a73aca590b38ed936338d81a4f38a530ae3899336d3882791f
  | 7, 5 => 0x570f4bc156e5014556b6aa0b56a42bcf566162e9565c8c945637f07a55e5e1475597d1b05547b9d855152d4e54ebfe0954d31b005404d90853d9c15753c9293d530589cf528ae3b35283cb5c51f3fa1b51940cc75153fc53513ad29950ce331750ce27db50c8629350b4682e507949fc505828d05040efe9500fc61b5004196a4fed32064f161cee4eaf84f14e0075444def34be4dbd02604d94237d4d10a3b14cf333df4ce293504c7f67984c2c42b44c06b8254b4314be4afeec724a3abaf449f6935349f314bd49d7509b49aa6efd49a63be64926913c490ff18948f3301948a738e64887870648509f2348476cbe47cd49bb47b89e9c479702754783ed2a
  | 7, 6 => 0x648dba396424cfef6403955063f86b9f63e804d863ce05fd62ec02f962c48a1a62ab79106222d9da61e3275261ae99546196a40961959945617cb57a613ba4616104fc9760f571d2608d6d446059882c6058469f603a407f600317915fd341775fa7d13f5f8f9c1d5f634dc05f4553865ee98ae25ea5d7675e98b8775e75f30c5e3d3ec55e0f9ee25e099f4d5df407db5d583a295d1606c25cf912485cf762715c9d32895c909a9e5c89eaf45c64ad2c5c5f41475c5e339a5c49674a5c3e91185c3d67ab5bfab1675bdd6f095acdc93c5ac0007d5aa9db335a9fccc95a2630c3598009fc592ec8b7592c740558f343c758c48c98589acb7d584e7c465795b1c4
  | 7, 7 => 0x7634d98b75a50a60758f9198754f335c753e177d751d4ba074f2347473cc3af873ca491a73c9d6b4734110bf7333f1ae7306f3a57220167d720dae277202970771c04099717442d67147ddb07134d34870caec66709395f4704d82d870300dc96f5bd5f76f2c12466f1dcb1d6efccbdb6e86f1a16e67fb316e1475e36da6c4016d2c97716c1b06786bfca8066bdd55766bd916aa6b528ff76b51130e6a7a24be6a10869769f57920698ccbd569312ed56838204467e78b16679b07cd672bcafc6710b3c066dbc04c66c32836668268046681e4f86645b3a5662d86e866077b5565fdd91265ea6b2765d4c13e65cf800f65b1cc9d6592fe7565440bea64de2bae
  | 7, 8 => 0x84a986b684941f5883cd53da83b40fc983673d73831a15d582c5682982859975823479d081e3a36a81e036f781c9af7b8115ff0680b8d94280a0c4e6804e352d800c08e37fe38c177fba74437f29db1a7ed86a567ec4ae837e584d187e26d7447e0276857df19bd27d7db69f7d76abdf7d483bb77ce1ccf97cd795267c70acdb7c4e6ee57c30160c7c12c6ab7c088cdf7bbdec157bbcc2a87ba446cd7b3afd9f7b301d977aee79cd7ae1cc027a3f5b7a7a3e34e079a3ccf5793b92217925775678ed8fab78e5caf778b717d9788a0f2b7825282078247a4177f551e777d2768077c869c377a4d5ec7778a69a7733446677161f9976d6d9ae76cdc7387652ad37
  | 7, 9 => 0x95fd8101957a513295267c5e94f982ed94f7acee94f0857b94c9b8e994bb31c0945f04c894281a8693dd017f93d864889387f31393248d559306df01922d4f2d9224dfdb91a67efe917853b29167163a907c9566904ea41b901a8c909014d366900c538b8f8d1c798dc45a808d69d10f8d5e72bd8cd412cf8ca504ad8c2ce74c8c2983ba8bbdd7668b9e55908b5ee6068b5e8acf8af4ea4189b7e9ab899b077d898ed1d7896d46be89404f1a88ca71bb88a54dd5884a1a7e87d0b47b87a82f6b8786864c8756ee26871cce66871a62ca86e89b8e868fea9e8654e00085a4aeb38583242f856bdd2585678de2854f24588533794e851cbea0850f19b084b43a91
  | 7, 10 => 0xa28dee75a264a4c8a2421a9da228bd1ea223f2b0a1e0e7dda1537116a13c7f5ea0ce4e93a0ca0feca05598a7a04e9b4ba0451f0a9fa82ea49f59e4c69f58456f9f4d40e79f47bbb29f15bd259e7a808a9e0dbd169e0905099e0448249dcdfd5f9dc9e95c9d6fc8f59cd679fa9cc9eb919cb62c479c172ec79be0d8e19b13b0519afd85b69afc5c499acb4d9c9ab8b7ce9ab057009a8677eb9a8478e99a7eca5399eeea2499cf20bc99a208f7997ef51b997cdd4f9955506a9949cbf999330d2b992c389698eb3ddb98c0fff49847b04f983672d69831b2f1980c8a4997f66f0a978f8c23977d3d9c97457b5b9716e5d696f293b496dc2e2596d76d9f96a2744c
  | 7, 11 => 0xb1ce9eb1b17e4e9cb151fdb6b0d55eebb0c1e12ab01eb719b01037e0afa94676af969bdaaec04cbbae9f33ceae7dab5fae5d2921adeb8e97ade3b66aadbee75dad8192d2acfc9db3acfa5fb3ac25c72dabf8c158abd1ce00abadfb45aba085baab759d1dab083cc7aaca9169aab824efaab6fb82aaa2ac27aa7b5a2aaa62649baa5c6920a9da63c1a98c50e3a9578f43a9399454a9219e7ba9050f13a835d4b7a7e72ad3a77d2f0ea7489944a65cca5ba659fc6ba611b154a5e78c65a5d39200a5bbe715a547fd17a52eefeda4ce7f55a49b422ba4656b12a45ad57fa3c0adf6a3ad0387a39ebac3a39bc60fa34c9010a33b3f73a326021fa2daddbea2c412e4
  | 7, 12 => 0xc11f18b5c0913df2c0804dacc0703ce0c0689cc3c021465fc003e921bf569422be855e35be713df6be38daecbdc03678bdb3e450bd8d1813bd27e8bbbd1e4c92bd158983bca54e74bc97c672bc770586bc5d01e8bc434c84bc2d8309bc1b571dbbd0007fbb8024b6bb64dd77bb1d02e4baf3eb10ba963ebeba4012e6ba259ff4b9fe2550b9cdc7a0b990d910b9586fefb8bf053ab8b91c13b8b0067bb8660fa5b7f033fdb7cd23a3b7760c77b7604e59b756617ab74b3e38b74203acb6c4d658b676c421b665dce9b645ef01b6149ba4b5777071b5183c56b511a1d5b4f3c0b6b4b100a1b4647d58b43a8cbdb4368c92b3f83c3eb32ec8b4b2d0f0e0b20d9da0
  | 7, 13 => 0xcf764727cf3c2a5fcf14380ccefdef5bcec24d60ce5e7691ce22c4f4ce1679b9cdffe65ccdf37e53cdd641abcd974070cd5739facd44cd80cc576b08cc42b533cbf350a5cbc63ce5cba5222acb54035dcb157577cafd6bbdcaf3b50fcaae8294ca472c2aca3c7572ca33a57dc927175ac9202378c8e972ecc85a12cdc8261d77c74e1866c74069bcc73f404fc730abb0c71353fdc6d6c48fc5dfd410c5c1d921c551dce4c54f379bc54ce7a6c54bd80dc5475b0fc4edefccc4cc410ec44b3c18c4421c25c4222444c40e18f6c3f5a761c3c4d2fec39557abc32c5e84c3210f03c300d66fc2605d6dc216fef1c200fca8c1eac250c1e72d5ec1d46443c18aba8d
  | 7, 14 => 0xdd64d1eddd53a166dce24cf1dcccb1b4dcc7593ddcb6c5f8dcad4c27dcaa4c93dc743a4adc657821dc3bf838dc2d1153dc07c560dbfb497ddbacb6aadbab524fdb8b834bdb7409d2db44c7a0db399693dafbf2fedab80af6da86b7b4da3cd856da1fed82d9a4faf1d9a2ad71d9984439d95670aed93dbef1d8e0665fd8d80e0bd8d24cefd8b486f5d8af0c8ed70322bed62ae13dd6046ff9d5ca0780d5c7ae39d5bfeeb8d5bea044d5917888d541c232d5067746d4a036c4d4823c91d3e3d855d3c8b82fd37a265ed3460116d2cbfd42d2af5e8dd29d4c98d29ce071d24ada9dd1fce127d1f178f1d16d98b7d14559c6d04f4769d04b8feecfcea77fcfab6502
  | 7, 15 => 0xec8750edebfb57f7ebf69771ebedbbdfebcf3f33eba48d01eaf7c09eeae4bbcbeaddbe6fea3a2400e9bd5441e920290ee909a3aee8f85e2ae8e3d4aae8b9b88ae8937318e86fb3aee78db220e758e99fe74409ade6a3e1f4e64adac5e5e68811e5c8a6d5e5bf0f32e56514f8e556502ce535fe94e4fb287ce4bbaa12e4716d0fe3b8f07de3b4f0e8e3638e9fe334c597e2fe9ca0e2dc33e5e27d7739e26bf825e235a5a9e1933521e17d8ef4e16a1d4de15485dbe1470e65e1077c27e0cf511de09dfbcce08f6067e0655558e04f2be7e0015e6edf1e7feedeee27ecdeba314fde5fb41fde5f78ecde00f521ddfaecbadde2ecacddba8595ddb835e9ddb3e078
  | 7, 16 => 0xfa63ce06fa4b085dfa42ca62fa0265aef9bc3353f978b0ddf91bc0fbf918b0a2f8f01c31f8e49492f8d00aecf8cc2d59f8baefe1f7d55f41f78bea83f76d0a1af738a0e1f6e14eaef6a2d07af672b767f65560c0f62e76c6f5aafe1cf529912bf5013eedf50128d5f4e98e04f4b826c9f48b452bf36c26d6f32371f6f2f22f37f2efe03bf2bf0bd8f2b3260af2aa8548f2a2b254f226975ef2184e9af1ca359af1c331a0f101ad9ef0e60ae7f0cdc61bf050fcfcf03126f1f002dfd9efea776eefe7f471efa6e514efa45349ef9df425ef860791ef0811efef06b74aeecf8610ee4d150fee2bd2d8ee0a67adedf56e48ed80b709ed66da21ed559ca8ec993de7
  | 7, 17 => 0xfffb26d5ffe9bb3bffc22430ffbd0a64ff9b4bc7ff7b92f2ff63f199fea9ff6bfe6ceccffdf88911fd66995efd53b015fcf7cf8afcee17a1fc3620f5fbdf5e92fbb216adfb7bf42dfb75c936fb579f69fb30db26fab50422fa9f5b04fa6726e9
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410eb6149ba4b01037e0adbee75dabd1ce00aab824efaab6fb82a93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804e352d75a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe094745c130455ae285450e5f3c437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e741c4fd582108d6dfb106456270cb26ec3089f33cb02de112f
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x33333333000000000f0f0f0f0000000000ffffff0000000000ff55ff0000000000ff00ff000000000000ffff000000000000aaaa0000000000005555
  | 0, 1 => 0x888888880000000077777777000000005f5f5f5f0000000055ff55ff0000000055555555000000005500550000000000505050500000000044444444
  | 0, 2 => 0xffff000000000000ff00ff0000000000ff00aa0000000000f0f0f0f000000000cccccccc00000000aaaaaaaa00000000aa00aa0000000000a0a0a0a0
  | 0, 3 => 0x33330000333300000f0f0f0f0f0f00000f0f0000ffff00000f0f00000f0f000000ff00ff00ff000000ff000000ff00000000ffffffff00000000ffffaaaa
  | 0, 4 => 0x5555555555550000555500ff55ff00005555000055550000550000005500000050500000505000004444000044440000333333333333000033330000ffff
  | 0, 5 => 0xaaaaaaaaaaaa0000aaaa0000aaaa0000aa000000aa000000a0a00000a0a00000888800008888000077770000777700005f5f00005f5f000055ff000055ff
  | 0, 6 => 0xffff0000aaaa0000ffff000000000000ff00ff00ff000000ff000000ff000000f0f0f0f0f0f00000f0f00000f0f00000cccccccccccc0000cccc0000cccc
  | 0, 7 => 0x33003300ff00ff0033003300330033000f0f0f000f0f0f000f000f00ff00ff000f000f000f000f0000ffffffffffff0000ffffffff00000000ffff0000ffff
  | 0, 8 => 0xaa00aa00aa00aa0077007700770077005f005f005f005f005555550055555500550055555555550055005500ff00ff00550055005500550033333300333333
  | 0, 9 => 0xff00aa00ff00aa00ff000000ff000000f0f0f000f0f0f000f000f000f000f000cccccc00cccccc00cc00cc00cc00cc00aaaaaa00aaaaaa00aa00aaaaaaaaaa
  | 0, 10 => 0xff00ffffffffff00ff00ffff00ff0000ff00ff55ff55ff00ff00ff00ff55ff00ff00ff00ff00ff00ff00ff0000000000ff00f000ff00f000ff00cc00ff00cc
  | 0, 11 => 0xffffff00ffffff00ffffff0000000000ffff0000ffff0000ff77ff00ff77ff00ff5fff00ff5fff00ff55ff00ff55ff00ff33ff00ff33ff00ff0fff00ff0fff
  | 0, 12 => 0xa0a0a0a0a0a0a0a05550555055505550505555505055555050505055555555505050505050505050303030333333333030303030f0f0f0f0303030303030303
  | 0, 13 => 0xf0f0000ffff00000f0f00000f0f00000f000f00ff00ff000f000f000f000f000c0c0c0ccccccccc0c0c0c0c0c0c0c0c0a0aaaaa0a0aaaaa0a0a0a0aaaaaaaaa
  | 0, 14 => 0xf0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0f5f5f5f5f0f0f0f0f3f3f3f3f0f0f0f0f0f0f5f5f0f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0f0f0f0f00000000
  | 0, 15 => 0x1111555511115555111111115555555511111111111111110fff0fff0fff0fff0ff00ff00ff00ff00f0fffff0f0fffff0f0ff0f00f0ff0f00f0f5f5f0f0f5f5f
  | 1, 0 => 0x330033003300330030303030f0f0f0f030303030303030302222aaaa2222aaaa22222222aaaaaaaa222222222222222215151515151515151155115511551155
  | 1, 1 => 0x333333333f3f3f3f333333333333777733333333333333333333333330303030333333330000000033330000ffff0000333300003333000033003300ff00ff00
  | 1, 2 => 0x33ff33ff33ff33ff33cc33cc33cc33cc3333ffff3333ffff3333cccc3333cccc333377773333777733333333ffffffff33333333cccccccc3333333377777777
  | 1, 3 => 0x50005000500050004c4c4c4c4c4c4c4c44cc44cc44cc44cc4444444444444444440044004400440040404040404040403f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c
  | 1, 4 => 0x55550000555500005550555055505550554455445544554455005500ff00ff005500550055005500545454545454545450f050f050f050f05050505050505050
  | 1, 5 => 0x55555555555500005555555555005500555555555050505055555555444444445555555500000000555555005555550055555050555550505555444455554444
  | 1, 6 => 0x555555ff555555ff55555555ffffffff55555555aaaaaaaa5555555577777777555555555f5f5f5f5555555555ff55ff555555555555ffff5555555555555555
  | 1, 7 => 0x55ff55ff0000000055aa55aa55aa55aa5577557755775577555f555f555f555f5555ffff5555ffff5555aaaa5555aaaa555577775555777755555f5f55555f5f
  | 1, 8 => 0x5fff5fff5fff5fff5f5f5f5f5f5f5f5f5f005f005f005f005a5a5a5a5a5a5a5a575757575757575755ff55ffffffffff55ff55ff55ff55ff55ff55ff55005500
  | 1, 9 => 0x808080808080808080008000800080007f7f7f7f7f7f7f7f77ff77ff77ff77ff7777777777777777770077007700770070707070707070706666666666666666
  | 1, 10 => 0x88888888880088008888888880808080888888880000000088888800888888008888808088888080888800008888000088808880888088808800880088008800
  | 1, 11 => 0x8a8a8a8a8a8a8a8a88ff88ff88ff88ff88cc88cc88cc88cc88aa88aa88aa88aa8888aaaa8888aaaa88888888aaaaaaaa88888888888888888888888888888800
  | 1, 12 => 0xa0a08080a0a08080a0a00000a0a00000a080a080a080a080a000a000a000a00099999999999999998f8f8f8f8f8f8f8f8ccc8ccc8ccc8ccc8c8c8c8c8c8c8c8c
  | 1, 13 => 0xa0a0aaaaa0a0aaaaa0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0a0a0a000a0a0a0a0a000a000a0a0a0a080808080a0a0a0a000000000a0a0a000a0a0a000
  | 1, 14 => 0xa8a0a8a0a8a0a8a0a888a888a888a888a800a800a800a800a5a5a5a5a5a5a5a5a2a2a2a2a2a2a2a2a0ffa0ffa0ffa0ffa0f0a0f0a0f0a0f0a0aaa0aaa0aaa0aa
  | 1, 15 => 0xaa00a000aa00a000aa008800aa008800aa000000aa000000a8a8a8a8a8a8a8a8a8a8a8a8a0a0a0a0a8a8a8a888888888a8a8a0a0a8a8a0a0a8a88888a8a88888
  | 2, 0 => 0xaa00aaaaaa00aaaaaa00aa00ff00ff00aa00aa00ff00aa00aa00aa00aaaaaaaaaa00aa00aa00aa00aa00aa00a000a000aa00aa0088008800aa00aa0000000000
  | 2, 1 => 0xaa88aa88aa00aa00aa88aa8888888888aa88aa00aa88aa00aa888888aa888888aa80aa80aa80aa80aa55aa55aa55aa55aa22aa22aa22aa22aa0aaa0aaa0aaa0a
  | 2, 2 => 0xaaaa000000000000aaa8aaa8aaa8aaa8aaa0aaa0aaa0aaa0aaa0aaa0aa00aa00aaa0aaa0a0a0a0a0aaa0aa00aaa0aa00aaa0a0a0aaa0a0a0aa88aa88aa88aa88
  | 2, 3 => 0xaaaaa000aaaaa000aaaa8888aaaa8888aaaa888888888888aaaa8800aaaa8800aaaa8080aaaa8080aaaa5555aaaa5555aaaa0000aaaaaaaaaaaa0000aaaa0000
  | 2, 4 => 0xaaaaaaa0aaaaaaa0aaaaaa88aaaaaa88aaaaaa00aaaaaa00aaaaaa00aa00aa00aaaaa8a8aaaaa8a8aaaaa0a0aaaaa0a0aaaaa0a0aa00a000aaaaa0a0a0a0a0a0
  | 2, 5 => 0xaaaaaaaaa0a0a0a0aaaaaaaaa000a000aaaaaaaa88888888aaaaaaaa88008800aaaaaaaa80808080aaaaaaaa55555555aaaaaaaa0000aaaaaaaaaaaa00000000
  | 2, 6 => 0xaaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0aaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaaaa0aaa0aaaaaaaaaa88aa88aaaaaaaaaa00aa00aaaaaaaaa8a8a8a8
  | 2, 7 => 0xaaaaafafaaaaafafaaaaaaffaaaaaaffaaaaaaaaffffffffaaaaaaaaffffaaaaaaaaaaaabbbbbbbbaaaaaaaaafafafafaaaaaaaaaaffaaffaaaaaaaaaaaaaaaa
  | 2, 8 => 0xaaffaaaaaaffaaaaaafaaafaaafaaafaaaeeaaeeaaeeaaeeaabbaabbaabbaabbaaafaaafaaafaaafaaaaffffaaaaffffaaaaffffaaaaaaaaaaaabbbbaaaabbbb
  | 2, 9 => 0xafaaafaaafaaafaaaf0faf0faf0faf0faf00af00af00af00aeaeaeaeaeaeaeaeababababababababaaffaaffaaffaaffaaffaaffaaaaaaaaaaffaaff00ff00ff
  | 2, 10 => 0xbabababababababab3b3b3b3b3b3b3b3b0f0b0f0b0f0b0f0b0b0b0b0b0b0b0b0afffafffafffafffafafafafafafafafafafafafaaaaaaaaafafaaaaafafaaaa
  | 2, 11 => 0xbf00bf00bf00bf00bbffbbffbbffbbffbbbbbbbbbbbbbbbbbbbbbbbbaaaaaaaabbbbaaaabbbbaaaabbaabbaabbaabbaabb33bb33bb33bb33bb00bb00bb00bb00
  | 2, 12 => 0xc0c0ccccc0c0ccccc0c0c0c0c0c0c0c0c0c0c0c080808080c0c0c0c000000000c0c08080c0c08080c0c00000c0c00000c000c000c000c000bfbfbfbfbfbfbfbf
  | 2, 13 => 0xcc00cc0000000000cc008800cc008800cc000000cc000000c8c8c8c8c8c8c8c8c8c8c8c888888888c8c88888c8c88888c3c3c3c3c3c3c3c3c0c0f0f0c0c0f0f0
  | 2, 14 => 0xccc0ccc0ccc0ccc0cc88cc88cc88cc88cc88cc8888888888cc888888cc888888cc33cc33cc33cc33cc00cc00ff00ff00cc00cc00cc00cc00cc00cc0088008800
  | 2, 15 => 0xcccc8888cccc8800cccc888888888888cccc8800cccc8800cccc8080cccc8080cccc4444cccc4444cccc3333cccc3333cccc0000cccc0000cccc000000000000
  | 3, 0 => 0xcccccccc80808080cccccccc44444444cccccccc33333333cccccccc00000000cccccc00cccccc00ccccc0c0ccccc0c0cccc8c8ccccc8c8ccccc8888cccc8888
  | 3, 1 => 0xcccccccccc008800ccccccccc8c8c8c8ccccccccc8c88888ccccccccc0c0c0c0ccccccccc0c08080cccccccc88cc88cccccccccc88888888cccccccc88008800
  | 3, 2 => 0xcccccccccccccc00ccccccccccccc0c0cccccccccccc8888cccccccccccc8800cccccccccccc8080cccccccccccc0000ccccccccccc0ccc0cccccccccc00cc00
  | 3, 3 => 0xcfcfcccccfcfccccccffccffccffccffccffccff00ff00ffccccffffccccffffccccffff0000ffffccccccccffffffffcccccccccfcfcfcfcccccccccccccccc
  | 3, 4 => 0xddffddffddffddffdddddddddddddddddddddddd55555555dddd5555dddd5555dd55dd55dd55dd55d5d5d5d5d5d5d5d5cfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0f
  | 3, 5 => 0xececececa0a0a0a0ececa0a0ececa0a0eaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaaeaeaaaaaeaeaaaaae0e0e0e0e0e0e0e0e0e0e0e0a0a0a0a0e0e0a0a0e0e0a0a0
  | 3, 6 => 0xeeaaeeaaeeaaeeaaeeaaeeaaaaaaaaaaeeaaaaaaeeaaaaaaee00ee00ee00ee00ee00ee00aa00aa00ee00aa00ee00aa00ececececececececececececcccccccc
  | 3, 7 => 0xeeeecccccccccccceeeeaaaaeeeeaaaaeeeeaaaaaaaaaaaaeeee0000eeee0000eecceecceecceecceecceeccaa00aa00eecccccceecccccceeccaa00eeccaa00
  | 3, 8 => 0xf000a000f000a000f0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeeeeeeaaaaeeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeee00000000eeeecccceeeecccc
  | 3, 9 => 0xf0a0f0a0f0a0f0a0f0a0f0a0a0a0a0a0f0a0a0a0f0a0a0a0f00ff00ff00ff00ff000f000ff00ff00f000f000f000f000f000f000a000a000f000f00000000000
  | 3, 10 => 0xf0f0a0a0a0a0a0a0f0f0a000f0f0a000f0f08080f0f08080f0f05050f0f05050f0f00f0ff0f00f0ff0f00000f0f00000f0f0000000000000f0c0f0c0f0c0f0c0
  | 3, 11 => 0xf0f0f0f050505050f0f0f0f00f0f0f0ff0f0f0f000000000f0f0f000f0f0f000f0f0c0c0f0f0c0c0f0f0b0b0f0f0b0b0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a000
  | 3, 12 => 0xf0f0f0f0e0e0e0e0f0f0f0f0e0e0a0a0f0f0f0f0c0c0c0c0f0f0f0f0c0c08080f0f0f0f0a0f0a0f0f0f0f0f0a0a0a0a0f0f0f0f0a000a000f0f0f0f080808080
  | 3, 13 => 0xf0f0f0f0f0f0f000f0f0f0f0f0f0c0c0f0f0f0f0f0f0a0a0f0f0f0f0f0f0a000f0f0f0f0f0f08080f0f0f0f0f0f00000f0f0f0f0f0c0f0c0f0f0f0f0f000f000
  | 3, 14 => 0xf3f3f0f0f3f3f0f0f0fff0fff0fff0fff0fff0ff00ff00fff0f0fffff0f0fffff0f0ffff0000fffff0f0f0f0fffffffff0f0f0f0f3f3f3f3f0f0f0f0f0f0f0f0
  | 3, 15 => 0xf8f88888f8f88888f5fff5fff5fff5fff5f5f5f5f5f5f5f5f5f5f5f555555555f5f55555f5f55555f555f555f555f555f3f3f3f3f3f3f3f3f3f3f3f333333333
  | 4, 0 => 0xfaaafaaaaaaaaaaafaaaaaaafaaaaaaafa00fa00fa00fa00fa00fa00aa00aa00fa00aa00fa00aa00f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0f8f8f8f888888888
  | 4, 1 => 0xfafaaaaafafaaaaafafaaaaaaaaaaaaafafa0000fafa0000faf0faf0faf0faf0faf0faf0aa00aa00faf0f0f0faf0f0f0faf0aa00faf0aa00faaafaaafaaafaaa
  | 4, 2 => 0xfc00fc00fc00fc00fafafafafafafafafafafafafafaaaaafafafafaf0f0f0f0fafafafaaaaaaaaafafafafa00000000fafaf0f0fafaf0f0fafaf0f0f0f0f0f0
  | 4, 3 => 0xfcfca8a8fcfca8a8fcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0fcf0f0f0fcf0f0f0fcccfcccfcccfcccfcccfcccccccccccfcccccccfccccccc
  | 4, 4 => 0xfcfcfcfcccccccccfcfcfcfcc0c0c0c0fcfcfcfca8a8a8a8fcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0fcfcccccfcfcccccfcfccccccccccccc
  | 4, 5 => 0xff000000ff000000ff00000000000000fefefefefefefefefefefefeaaaaaaaafefeaaaafefeaaaafcfcfcfcfcfcfcfcfcfcfcfcfc00fc00fcfcfcfcf0f0f0f0
  | 4, 6 => 0xff00a000ff00a000ff008800ff008800ff008000ff008000ff005500ff005500ff0000ffff0000ffff000000ffffffffff000000ff00ff00ff000000ff00aa00
  | 4, 7 => 0xff00bb00ff00bb00ff00af00ff00af00ff00aa00ff00aa00ff00aa00ff00a000ff00aa00ff008800ff00aa00aa00aa00ff00aa0000000000ff00a800ff00a800
  | 4, 8 => 0xff00fa00ff00aa00ff00f000ff00f000ff00f000ff00a000ff00ee00ff00ee00ff00ee00ff00aa00ff00cc00ff00cc00ff00cc00ff008800ff00c000ff00c000
  | 4, 9 => 0xff00ff00aa00aa00ff00ff00a000a000ff00ff0088008800ff00ff0055005500ff00ff0000ff00ffff00ff0000000000ff00fc00ff00fc00ff00fa00ff00fa00
  | 4, 10 => 0xff00ff00ff00f000ff00ff00ff00cc00ff00ff00ff00aa00ff00ff00ff00a000ff00ff00ff008800ff00ff00ff000000ff00ff00f000f000ff00ff00cc00cc00
  | 4, 11 => 0xff0f0f0fff0f0f0fff00ffffff00ffffff00ffffff00ff00ff00ff55ff00ff55ff00ff33ff00ff33ff00ff0fff00ff0fff00ff00ffffffffff00ff00ff00ff00
  | 4, 12 => 0xff55ff55ff00ff00ff55ff5555555555ff555555ff555555ff33ff33ff33ff33ff33ff33ff00ff00ff333333ff333333ff0fff0fff0fff0fff0fff0fff00ff00
  | 4, 13 => 0xffa0ffa0ff00ff00ffa0ffa0a0a0a0a0ffa0a0a0ffa0a0a0ff88ff88ff88ff88ff88ff88ff00ff00ff88ff8888888888ff888888ff888888ff55ff55ff55ff55
  | 4, 14 => 0xffaaffaa00000000ffaaff00ffaaff00ffaaff00ff00ff00ffaaaaaaffaaaaaaffaaaaaaff00aa00ffaaaaaaaaaaaaaaffaa0000ffaa0000ffa0ffa0ffa0ffa0
  | 4, 15 => 0xffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ffc0ff00ffc0ff00ffaaffaaffaaffaaffaaffaaffaaaaaaffaaffaaff00ff00ffaaffaaaaaaaaaa
  | 5, 0 => 0xffccff00ffccff00ffccff00ff00ff00ffcceeccffcceeccffcceeccff00aa00ffccccccffccccccffccccccccccccccffccaa88ffccaa88ffccaa88ff00aa00
  | 5, 1 => 0xffeeffeeff00ff00ffeeffeeaaaaaaaaffeeaaaaffeeaaaaffccffccffccffccffccffccff00ff00ffccffccccccccccffccffccaa88aa88ffccffcc00000000
  | 5, 2 => 0xfff0faf0fff0faf0fff0faf0ff00aa00fff0f0f0fff0f0f0fff0f0f0f0f0f0f0fff0aaa0fff0aaa0fff0aaa0ff00aa00fff00000fff00000ffeeffeeffeeffee
  | 5, 3 => 0xfffaaaaafffaaaaafff0fff0fff0fff0fff0fff0ff00ff00fff0fff0f0f0f0f0fff0fff0aaa0aaa0fff0fff000000000fff0ff00fff0ff00fff0ff00ff00ff00
  | 5, 4 => 0xffff0000aaaa0000ffff00000000ffffffff000000000000fffcfffcfffcfffcfffcfffcff00ff00fffafffafffafffafffafffaff00ff00fffafffaaaaaaaaa
  | 5, 5 => 0xffff0000ffffaaaaffff0000ffff5555ffff0000ffff0000ffff0000fff00000ffff0000ffcc0000ffff0000ff000000ffff0000f0f00000ffff0000cccc0000
  | 5, 6 => 0xffff4444ffff4444ffff3333ffff3333ffff333333333333ffff0f0fffff0f0fffff0f0f0f0f0f0fffff00ffffff00ffffff00ff00ff00ffffff0000ffffffff
  | 5, 7 => 0xffff8000ffff8000ffff7777ffff7777ffff5f5fffff5f5fffff55ffffff55ffffff5555ffff5555ffff555555555555ffff5500ffff5500ffff5050ffff5050
  | 5, 8 => 0xffffa000ffffa000ffff8888ffff8888ffff8888ffff8800ffff8888ffff0000ffff8888ff008800ffff888888888888ffff8800ffff8800ffff8080ffff8080
  | 5, 9 => 0xffffaa00ff00aa00ffffaa00aa00aa00ffffa8a8ffffa8a8ffffa0a0ffffa0a0ffffa0a0ffffa000ffffa0a0ffff0000ffffa0a0ff00a000ffffa0a0a0a0a0a0
  | 5, 10 => 0xffffaaaaf0f0a0a0ffffaaaaeeeeaaaaffffaaaacccc8888ffffaaaaaaaaaaaaffffaaaa00000000ffffaaa0ffffaaa0ffffaa88ffffaa88ffffaa00ffffaa00
  | 5, 11 => 0xffffaaaaffffaaaaffffaaaaffffaa00ffffaaaaffffa0a0ffffaaaaffff8888ffffaaaaffff0000ffffaaaaffaaaaaaffffaaaaff00aa00ffffaaaafafaaaaa
  | 5, 12 => 0xffffcccc00000000ffffcc00ffffcc00ffffcc00ffff0000ffffc0c0ffffc0c0ffffc0c0ffff0000ffffbbbbffffbbbbffffafafffffafafffffaaffffffaaff
  | 5, 13 => 0xffffccccffffccccffffccccffffcc00ffffccccffff8888ffffccccffff0000ffffccccffccccccffffccccff00cc00ffffccccccccccccffffccccaaaa8888
  | 5, 14 => 0xfffff0f0f0f0f0f0fffff0f0aaaaa0a0fffff0f000000000fffff000fffff000fffff000ffff0000ffffeeeeffffeeeeffffeeeeffffaaaaffffeeeeaaaaaaaa
  | 5, 15 => 0xfffffafaffffaaaafffffafaaaaaaaaafffff0f0fffff0f0fffff0f0fffff000fffff0f0ffffa0a0fffff0f0ffff0000fffff0f0fff0f0f0fffff0f0ff00f000
  | 6, 0 => 0xffffff00aaaaaa00ffffff0000000000fffffcfcfffffcfcfffffcfcffff0000fffffcfcf0f0f0f0fffffcfcccccccccfffffcfc00000000fffffafafffffafa
  | 6, 1 => 0xffffffaaffffffaaffffffaaffffaaaaffffffaaff00ff00ffffffaaaaaaaaaaffffff00ffffff00ffffff00ffffaa00ffffff00ffff0000ffffff00ff00ff00
  | 6, 2 => 0xffffffff0000ffffffffffff0000aaaaffffffff00005555ffffffff00000000fffffff0fffffff0fffffff0ff00ff00ffffffccffffffccffffffccff00ff00
  | 6, 3 => 0xffffffff55555555ffffffff55005500ffffffff50505050ffffffff44444444ffffffff33333333ffffffff0f0f0f0fffffffff00ff55ffffffffff00ff00ff
  | 6, 4 => 0xffffffffa000a000ffffffff88888888ffffffff88008800ffffffff80808080ffffffff80008000ffffffff77777777ffffffff5f5f5f5fffffffff55ff55ff
  | 6, 5 => 0xffffffffaaaa8888ffffffffaaaa0000ffffffffaaa0aaa0ffffffffaa88aa88ffffffffaa00aa00ffffffffaa000000ffffffffa8a8a8a8ffffffffa0a0a0a0
  | 6, 6 => 0xffffffffc0c0c0c0ffffffffc0c00000ffffffffbbbbbbbbffffffffafafafafffffffffaaffaaffffffffffaaaaaaaaffffffffaaaaaa00ffffffffaaaaa0a0
  | 6, 7 => 0xffffffffeeeeeeeeffffffffeeeeaaaaffffffffccccccccffffffffcccc8888ffffffffcccc8800ffffffffcccc0000ffffffffcc00cc00ffffffffcc000000
  | 6, 8 => 0xfffffffffafafafafffffffffafaaaaafffffffff0f0f0f0fffffffff0f0a0a0fffffffff0f0a000fffffffff0f00000fffffffff000f000fffffffff0000000
  | 6, 9 => 0xffffffffff00f000ffffffffff00cc00ffffffffff00aa00ffffffffff00a000ffffffffff008800ffffffffff008000ffffffffff000000fffffffffcfcfcfc
  | 6, 10 => 0xffffffffffff8888ffffffffffff5555ffffffffffff0000fffffffffff0fff0ffffffffffccffccffffffffffaaffaaffffffffffaaaaaaffffffffff00ff00
  | 6, 11 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffaaaaffffffffffffaa00ffffffffffffa0a0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xd26c17c1984d26d0a0df04d26d0a55984d26c77c1984d4304599384ceaea7c1384d42ec795384cdf04961384d42fa631384d0af8661384d56c97c1984c52d0a56834d56c37c1984d2aad7c1984
  | 5, 0, 0 => 0x34dc52ad66072500314ab63d7b598500350c11f0661385c52d08bdf0660536002ad8f5981c819500314ab63d795985d4314ab5e566131600337bea5866138500314ab658660f4500314ab6587c19350032bab5f066016500355a96587c195500314c125859938500314ab658660c45002ad92df066138500314ab1e8661385
  | 5, 0, 1 => 0x349ab5f0660c15002ad961f0654195d4314b0ead7c198600314b1a587c192500314ab63d66072500349b422f7c198500314b65f066038500314ab65879d89500314bea3d7c198500318c52ad78d9850032bab6527c19850034dd26ad7c198500314b422f66072500314bea587b598500314b1e2f7c1985cdf2bab6587c1986
  | 5, 0, 2 => 0x314ab65876998500314bb6587c1795d4314ab5f06617f6c52ad7c19840cae600314ab695a0d03500314aadf0641385c06ad961f066103600314961f06611a5003148d9f066038500314ab6587c0c8500314ab5cc66138500314ab6587c0e35d4314ab5f065cd96003497c19840c38500349ab63d7c198500314be1d2661385
  | 5, 0, 3 => 0xd4314ab5ef660ed600314ab63d89df0500314ab6387c198500350ab624599385d4314b26ad7c1986d4314ab5ef660ec600314ab5f0628535d4314b16ad7c198600314ab6587c195500314ab63f7c19850034bc52ad7c198500314bbe3d7c1795d4314ab5f066188600314ab5f04e0965d4314ab6286610360034cc52ad7c1985
  | 5, 0, 4 => 0x314ab6377c08d500314ab65889938500314ab6958f598500314ab63d8a966500314961f0660ba500349b42ad7c198500355d42f966138500301ab65859938500314ab63d7c195500314ba9f05e5385c52f8ab5f066103600314ab6587c18b500314ab6557c08d5d4342ab5f0660d9600314b42958bd98500314ab6587b5955
  | 5, 0, 5 => 0x314ab69771d985002ad7c19840c055c52d08bdf0660b06c52ad8f5f066041600314ab5e366053500314ab5984e07b5c52ad9622a5a538600314bdead8f598500345bea5889d38500350ab5dd63138500314ab658654725003148f5f023438500355a96557c1985d3714ab5f0660b0600314ab63d7c18c500314bee58749985
  | 5, 0, 6 => 0xc52d0aee587c198600314ab6357c1985003148cdf0661385003147c198168385c52ad8f5f0660b0600314ab6807c1985c52ad7c1984c4ae600314b062f7c198500314961f04e094500314ba6ad8f5f0500344ab658775985d26ad7c19840cc16c52ad961ed660b0600319c52ad7c198500314b42838bdf05d3714ab5f06618f6
  | 5, 0, 7 => 0x2ad7c19841419500314bf63d749985002ad955f066019500345bea9d66138500349ab5f0660d0500314ab658791985003147c1984e05d500314c2a2f7c19850033dbb2588a138500314ab63b7c198500355d42c67c1985c52f8ab5f066121600314ab63d8a1985d4314ab628661316d4314b02ad7c198600314ab6838f5f05
  | 5, 0, 8 => 0xc52d0aca587c1986c52f8ab5f06613160034dc51f066038500345ab63d7759850023d7c1980e019500314b32587a9985d4314ab5f065ced6002e7ab65879538500314ab6587898c5002ad8ddf066019500314961d3661385002ad961f04e0915002ad8c1f0660195d4314bb1f0661036002587c1984e0395d4314ab5983b4a06
  | 5, 0, 9 => 0x349c2e95661385caf14ab65879598600314bea5876598500314ab6377c198500314961ed6603850033dbb28b7c138500355bdee996138500314ab6307c1985d4314ab5f06617d600314ab5f066105500314bb2437c198500314b66ad7c08d500314ab5f066026500314ab6477c198500314ab6557c198500337bb2587c1385
  | 5, 0, 10 => 0x314b42aa7c198500314b41f06605f500349b99f0661385c52ad961f0654b060033cab6587c184500314ab63c7c198500314ab6557b598500314ab6737c198500314ab6367c08d500355b66ad7c1985002ad961f0660b5500349ab5f040c8d50034dab5f0661285003148f5f066038500314ab5ed660535c52d0af2587c1986
  | 5, 0, 11 => 0x314b7aaa7c198500314ab637660725d4314ab5f065cd8600314bb23d7c1985002d9ab5f0660195d4314bb1f066131600349ab6557c198500314ab6537c198500314ab65566072500349c2e837c138500314ab6457c198500314ab6587c0e1500355d42ad7b598500314bea477c1985d4314b1ead7c198600314ab6588a1805
  | 5, 0, 12 => 0x314961f065438500314ab6587c08e5d4314ab5f075998600314ab5f06600450033dab63d7c184500314aa9ef661385c52d08bdf0660c1600314ab6587c18d500314b66ad7c1985002f5ab658631385002ad8d9f066019500314ab65866073500314ab65889dd95d4314b2ead7c198600314ab63e7c1985003148f5981c8385
  | 5, 0, 13 => 0x355d42cc7c198500314bea5863138500314ab5f05cd38500350c52ad7b598500314ab5f02345a500314ab6587b198500314ab6585a538500314ab6367c198500349ab64f7c198500314ab65879589500314ab5f0654535c52ad8f5f06607d60032bc62ad7c198500314ab6587c194500349ab5f0661035d4314ab5f0641806
  | 5, 0, 14 => 0x355d42ad7c195500314ab5f06605c50034db4ead7c198500314ab6857c16e500314ab6587999850034dab64a7c1985002ad7c1984e056500314ab6587c1815002ad7c19806415500314ab6587c18a5002ad961f061538500350cf6ec7c138500314ab63e66072500350c92ad7c1985002a6961f066138500314ab6557c1955
  | 5, 0, 15 => 0x314ab5f0660155caf14ab6588a1986c52ad955f0660b0600355d42eb7c1385d4314ab5f076198600355c22e97c138500314ab6417c198500350d16fa661385002ad8f5f023419500314bb2587c195500314bb2587c180500314ab6958dd98500314b66ad66072500355c22f766138500314ab6967c198500350ab5e5611385
  | 5, 1, 0 => 0x314ab65878d98500355d36ad7c198500314aa9f065d38500314ab6547c198500314ab6587b48d5002ad7c198168195c52ad8ddf0660b0600314ab6584e098500314b422f7c08d500314ab636660725002ad961f06612a500355aa9f0661035d4314b06ad7c1986c5303ab65866103600349ab59840c7250034dc52ad7c08d5
  | 5, 1, 1 => 0x349bd1f066138500314ab5f06605a500314961984e079500355a963d7c198500355d42e97c138500349ab5f066131500314ab6927c198500355a96587b598500314bb258795385d433aab5f0660ed600314ab5f06615f500355d42f766138500314b0ead7c198500314ab65860472500314ab63d7c08d500350ceaef7c1385
  | 5, 1, 2 => 0xd0f14ab6587c198600314961f05e9385002d08bdf066019500314955f0660385c52ad7c19840cc0600337ab65889138500314ab5f06610a5c52ad8f5f066063600323ab6587c19850034dab5f066019500314ab6847c198500314ab6588a963500314ab6437c198500350c52ad7c195500350d0afd661385d4314ab5e5661036
  | 5, 1, 3 => 0x349caead7c198500314ab6587898e50034dc52ad7c1985003148bdf066028500314ab5f066054500314ab6587ad985002ad8f5f0660195003148ddf066038500349ab695661035cef14ab6587c198600314ab63d23472500314b26ad7c1985c5304961f0661036c52c0ab6588a966600314ab658661555002ad961ed660195
  | 5, 1, 4 => 0xcaf14bb2587c198600314ab6587688d500318c52ad7c18a500314ab65889566500314ab5981c85a5d4314ab5ef660d9600314b422f7c1985002ad961984e076500314ab5f0660be5d4314ab5f03649c600314afe587c19850034dab6397c1985c52d9ab5f0660b0600349ab5f0660e4500355aa9f066131500355be1f0661385
  | 5, 1, 5 => 0x314ab6838d9f0500349ab6837c1035c52ad8d9f0660b06002ad961de661385ca31fab6587c198600314ab63d7c198500355ba9f0661385d26ad7c19840cb0600314ab63f7c08d500349ab5f066125500314ab5f06605b500314b3ead7c198500314ab6587b5985
  | 6, 0, 0 => 0x314ab6587c198451b14ab658660ed2c0a070035ad5750ab5f0661800c52df961f04608d600314ab6747c19840d800c52ad961f0661026c52fa961f0661382c1c00d4314ab5f0661326c52ad919f0661382c1c00d4314be6ad661386002ad7c1984e053065800c52ad909f066103600314961f06609c0e1800c52df961f023438600314ab5f072d984e1b32c52ad961f0660b07
  | 6, 0, 1 => 0x314ba6ad961381c9800c52e8ab6587c198600332c52ada0e587c1800c9314ab6587c198600314ab658955f0661800c52ad961f0660d9600314ab69596198445800c52f7b7ead96198600350c52ab7c1984e1800ab6587c19847819600345bd6ad961984e1b14ab6587c1984c4b2700314961f0661800e1800ccaad961f04a08d600314a31f05c5380e1b14ab6587c19840c637
  | 6, 0, 2 => 0x314ab6587c198315800c52ad8f6397c198600314b7eada75f0661800c5300ab63d7c19860031cc52ad961f0661800cf6ad961f070984600314ab5f06609c14d800c52ada32427c138600314b7ead7c08d14d800cf714bb2587c138600314ab6587c19855d800c52ad9615d23472600332c52ad96228661b14b7ead961f0660417c52ad961f06614a2c1c00d4309ab5f0661386
  | 6, 0, 3 => 0x314ab6587c198515800c52ad8f5f0775986caf14ab6588a9f0661c00d42ad929f066138600314ab68b7c1984e1800c52ad961f06614c600332ab658849f0661800c52ad961f04e06b600314afaad961f0661b50c52ad7c1d2660d97002ad961f06615d065800d42ad7c13823419600314ab5f06618014d800c52ad961f0660b96d4314b32ad961f0661c00c52ad961f0661156
  | 6, 0, 4 => 0x314ab5f04e08d059800d5708ab5f066138600355c22a57c1984e1800c52fda465866138600314ba6dfab6587c1800c52ad961f0661476002ad961f03b48d065800c52ad962197c1386002587c1980e02e065800c52ad961981c812600314ab683961381c9800c52ada85f0661386d4314ab5f0661834e1f50c52eaab5f066138700314ab6586614f1c9800cd314ab658660726
  | 6, 0, 5 => 0xc52dfab6587c1982c1c00c52ad961f075598600314961f0660380ddb14b32ad961f0661667c52d0ab6587c1982c1c00c52ad962377c198600314961f0660c10e1800d431fc52ad7c1986c52ad961f066138195c00c530b8bdf0661036d26ad961f0661382c1c00c52ad961f066153600314ab6588099833d800c52cc961f0660e6600314ab65840c8d1c9b50c52ad7c198364b07
  | 6, 0, 6 => 0x349ab683961f04e1800c52588f5f066038600314ab6797c1982c1800c52fd919d266138600314ab6587c1bd661800c9aad961f066019600314961f0661380e1800ab6587c19840c19600328c52587c1980e1800cc314ab6587c198600332c52fd961d2661800c52ad961e561138600350c52ad660b01c9800c52d4ab6587c08d600355c52ad961f0655800cc714ab6587c1986
  | 6, 0, 7 => 0x314ab5f0660c114db50c52ad7c198641387002ad9624f7c198065800c52ad961f06616e600314b7eada0e587c1b14ab62f7c19840c53700314ab694961984e1800c52ad8f5f071d98600314c2df06613817d800c52ad961f06614d6d433dc52ad7c19840df14c16ad961f066103700314ab65879d984e1800c52ad7c19852847600314ab69e72998365800c5258859983b4386
  | 6, 0, 8 => 0x314ab69e72998455800ca314ab5f0660536002ad961f0660a3065b28c52ad961f0661797caf14ab6587c198305f50c52ad7c19865d387002ad9619836472065800c52ad961e5660d9600314ab6587c198511800c530baa9f0661386c9b14ab6587c19832dc00c52dfab6588a198600314ab6587c0b0235800c52ad961f066093600314ab6447c1984e1800c52ad961f0630d66
  | 6, 0, 9 => 0x314ab6587c1983cd800c52ada31f05c503600314ab616660ed14d800d4314ab59854872600314b06ad961f0661b14ab6587c198390c1700314ab63d7c19814d800c52587c19828038600350c52ad7c1c2661b50c52ad7c1984c4537c52ccab6587c1982c1c00c52ad961f06ad98600314ab5f06613814d800ab67b7c19840c19600314b72ad961f0661b14ab5f0661032c0a37
  | 6, 0, 10 => 0x332961f066038065b14ab6587c19840c57700332c7ead961f0661b14ab6587c1984e0a8700314ab63d7c198461800c52ec961f059938600314961f059d380e1800c52d1ab6587c198600345c52fa961984e1800c52ad8f5f066025600314ab63d7c1980e1800c51f06610314c38600314ab6587c198501800c52bb961f0660a7600314ab6587c198479800c52ad9a6587c1986
  | 6, 0, 11 => 0x314ab5f0660f114d800c52ad955f066138600314abaad961f0661800c52ad7c19828053600314ab65e7c19840db2bc52efab6587c198700314ab65a7c1984e1800c52b4961984e06e6c52ad9620f7c198195c00c52ad961f0660696002bbab6587c198065800c52ad961f0660556002ec961f066138065800c52ad961f05488d6c52ad961f0661382bdc00c52ad9d9f0661036
  | 6, 0, 12 => 0x314ab658661891c9800c525883df066038600345ccaad961dd661800c52ad9e5f0660ed600314ab6587c198575b14ab6587c1984e064700314ab6587c19827d800c52ad961f03188d600350c52ad7c138235800d4314b6aad7c198600355b52a5961f0661800c52ad8f5f0660d9600350c52ad7c1c5365800c52ad961f067d38600350c52ad660ed1c9800c52ad8bd9840c726
  | 6, 0, 13 => 0x314ab6587c1e0661800d4314ab5984c472600314ab6587c1983bd800d4314ab6747c198600314ab5f066138145800c529e729984e038600314bf6df961d2661800d16fa961dd66138600314ab5f0660f014d800c52ad7c198374536002ad962137c198065b14aeaad961f066138700314ab6587c19836d800d4314ab5f078998600314ab6587c1895e5800c52ad961f04888d6
  | 6, 0, 14 => 0x328ab6587c1984a1800d5f14ab6587c198600314c2aad961f0661800d56a5961f0660b0600314ab6797c1984c5800c7ead961f0660ab600350c52ad7c1983f1800c52587c19833c386c52ad961f069d9840dc00d432bc52ad7c198600314ab6587c0ed235800c52587c1980e02e600350c52c6ab5f066180000314ab63d66072500332ab5f066053065800cf314ab6587c1986
  | 6, 0, 15 => 0x2ad7c19852853065800c52fa961f0660d9600314ab6467c198365800c52ad961f04c48d6c52ad99df0661382c1c00c52ad83df066053600349ab62f7c19840d800c52ad961f032c9c600314ab6707c19840d800d4314ab5f0660e4600258661381c838065800c5258795984e038600314ab6587c19848d800d42ad9e24a7c1986c52fdab6586616640dc00c52ad961f0660e56
  | 6, 1, 0 => 0x350c52ad7c1be661800ab5984e07214c19600314ab5e56613814d800c52ad8ddf066138600314ab65866072095800c9b14ab6587c198600350ceaad7c1984e1800d4318ab5f066138600314ab5f0660cf14d800c52ad961f066103600314c4aad7c1984e1800c52ad961f0660c9600314ab5f0660530b9b14ab6588f5f06605a700350c52ad7a5984e1b55cdead961f0661387
  | 6, 1, 1 => 0x314b8e587c1984e1800c52587c1d966038600314ab6587c12f235800c52b7ab6587c198600308ab5f066138065b14b7ead8f5f0660b0700314ab65893df0661800d4332ab64a7c1986002ad961f06612d065800c52ad961f0660ea600314ab69d89df04e1800ccb14ab68b7c198600314ab6587dd984e1800c52ad961f06613f600349ab5f0661714e1b50c52ad7c198599037
  | 6, 1, 2 => 0x2df961f066118065800c52ad7c1984e06d600314ab658845983b5800c52ad901f066138600314ab67b7c19840d800d5750ab5f066138600314b2a587c1984e1800c52ad95df066138600355d42a57c1984e1800c52ad961f0660a3600314ab6587c1982b1800c523d7c1984e0386002df961f066038065800c52ad9619836472600314ab6587c1983fd800c5278961f0660386
  | 6, 1, 3 => 0x314ab5f07659814d800c52ad961f06a598600314ab67e7c19840d800c52ad909f0660b0600350c52ad7c198495800c52ad96201660d9600355a96587c1983b5800c52ad962007c198600314ab67b93df0661800d16dfab65877598600314ab658661151c9800ceb14bbe587c138600314ab6587b9984e1800c52ad8f5f06616e600314ab6587c1985a9800c52ad961f06e5386
  | 6, 1, 4 => 0x349ab6587c198365800c52bbab6587c198600355c52f7961984e1800c52ec961f066138600314ab6587c198335800ccb14961f066038600350cbaad7c1984e1800c52ad961f06610e600314ab6587c198569800d42ad929984e0726002dfab5f066053065b50c52ad7c19840cb0700314ab68b661381c9800c52ad9619853072600314ab6587c1984ad800c52ad9e1f0660536
  | 6, 1, 5 => 0xceb14ab6587c1983b5f50ccb14ab5f0661907c52ad961f0661102c1c00c52ad961f0660a9600314ab6587c1b8661800c52ad961f066129600314b1aad8d9f0661800c52ad961f066149600332c52ad961e7661800c52ad961f06613a600314ab6587c198025b14ab65889df04e0b0700314919f0661380e1800c52ad961f06615b600314ab658811f0661800c52ad961f0661596
  | 6, 1, 6 => 0x314b422f7c19840d800c52ad9623a7c198600314ab66e961f0661800c52ada79ca66103600314ab5f0660d900d800c52ad962137c198600314961f06614a0e1b14ab6587c198340b0700314bdead96198481800c52ad961f0660ad600314ab6587c198299800d6b50c52ad7c1986002ad961f06613d049800c52ad962097c198600314ab6587c1984cd800c52ad8bdf0661316
  | 6, 1, 7 => 0x350b7ead929f0661b14ab6587c1be6607f700314961984e0720e1800c52dfab68b7c1986002ad9619840c72065800c52ad961e5661036002ad7c1984e019059800caead9624a7c1986c52ad961f066138111c00d7714aa9f0661386c52ad961f06615218df14ab668961f0660d9700314be9f06613814d800c52ad961f057482600332c52ad7c19814db14ab6588a9664e0607
  | 6, 1, 8 => 0x314ab6427c1983b5800b52ad961f066019600314ab6588adf0661800c52ad7c19852853600314ab6587c198541800c52ad961f05708d600314ab658795983a9800d5714ba6587c138600314ab6586614d1c9b50c52ad7c1984e063700314b5aad961f0661800c52ad961f04e06260031fc52ad961f0235800c5305ab658599386002ad961f26613805180000314ab6587c1955
  | 6, 1, 9 => 0x349961f0661380e1800cdaad961f066138600314ab6587c1984b5800c52e1ab6587c198600350c51f0660d90e1800d4332c52ad7c08d600314ab5984e07214d800c52ad8f5f06608d6c52ad961f0660ed18dc00c530b8bdf0660b0600314ab6587c198005800ccb14ab6557c198600314ab6587c1981f9800c52f48bdf066138600314ab67c7c1984e1800c52ad960b0234726
  | 6, 1, 10 => 0x314b42587c198461800c52ef961f05e4d9600314b7e587c1980e1b14ab6587c198478b9700314ab63d7c19840db14ab695961984e0b0700350ab69a7c1984e1800c52ad9619847872600314b42587c1980e1800c52ad961f06617b600314ab6978f5f0661800c5308ab5f0661386002ad961f0660b0065800c52d2ab6587c198600314ab6487c1984e1b14ab6588a9664e0b07
  | 6, 1, 11 => 0x314ab6587c1c9661800c52dfab6447c198600314ab6588a98c4e1b50c52dfab5f066190700314ab68b7c19843db14ab6587c18c4e0b07003147c1984e03800d800c52ad9615223472600314ab658829984e1800ccaad961f066128600342c52fd961984e1800c52ad961f07088d600314b7e587c198461800c52ad7c198304a3600314ab6587c1e1661800d5750bbdf0661386
  | 6, 1, 12 => 0x314ab68c7c1712c1800c52ad9bdf066138600314ab6587c198091800c52f7ba6ad96138600314b7ead7c19814db2bc52ad961f066184700314ab6586615d1c9800d4314ab53823472600314ab6587c198405800c52d0ab5f0660536c52ad961f0661382b9c00c52ad991f04e0876c52ad961f06610314dc00c52ada568396138600349ab5f06613814d800c52ad9619f4e0726
  | 6, 1, 13 => 0x314961981c8380b9800c52ad9622863138600314b32587c1980e1800c52fa961f066103600314b66ad961f0661800c51f0660b014c38600314ab6467c19840d800c52df9c6587c1986c52ad9624f7c19814dc00c52ada82587c198600314ab6797c138235800c8314ab6587c198600314bf6587a9984e1800ab6587c19854819600314ab6587c198389800c52e9ab6587c11d6
  | 6, 1, 14 => 0x2b0961f06613805db50c52ad9622866138700314ab6587c1bf4e1800c52ad961f07888d600345c52ad962274e1800cdf14ab6588a9386002ad961f066122065800d42ad7c1984e057600314b32587c198461800c530b8bdf0660ed6c52f7ab658661382c1c00ab6587c19831819600350ab5f066138065800c52b3ab6586613860033ec52ad961f0661800c52ad960ed234726
  | 6, 1, 15 => 0x314ab5f066138059800cf6ad961f061138600314b32ad7c19814d800c52ad7d9984e04c600314ab6587c0fc235800caf14ab6587c08d600314b7ead955f0661b14ab69d7c1984e0b07002ad961f0660ed065800c52c6ab6587c08d600314bf6a9961984e1800d4b14ab5f066103600314c22ad7c198491800c52ad9d2587c08d600355d4332ab5f0661800c52ad919f0660ff6
  | 6, 2, 0 => 0x314ab6587c198211800ab6587c1984c419600356c52ad961f0661800c52ad961f0660ca600314ab6587c1983e1800d4b14ab64f7c198600314c0ead961984e1800c52ceab6587c198600314ab6587c0e4235800c52ad961f06609e600350c52ad7c1982b9800c9b14ab6586607260034fc52ad7c1984e1800d4314ab5f06609c600314ab658661031c9800d4314b7ead7c08d6
  | 6, 2, 1 => 0x33dc52ad8f5f0661800c52ad96df0661386d433dc52ad7c1984c5c00c52f1ab6587c198600332c52ec961f0661800c52ad961f0660f2600345ab65889ddd4e1800c52ad9ca587c198600314b52ad961f0661800d6ad3ab6587c198600314ab65893d981c9800d4314ab5f066139600314ab658795984b5800c52ad962347c198600314ab6587c1b1365800d4314ab5f0661806
  | 6, 2, 2 => 0x314ab6587c138085800c52ad961f0660b0600314ab6587c198435800c52ad961f06600e600349ab6587c19840d800c51f0660ed14c38600314ab5f066138221800c52ef7c1794e053600314ab6587c1be235800c52ad961f06602b600314ab67b661031c9800c52ad961f0714cb600355d42ad661381c9800c52ada31f05c4ed600314ab658660a31c9b14ba6ad961f04e0b07
  | 6, 2, 3 => 0x314bb258661381c9800c52ad7c19840c03600332c5258660720e1800c52ad962367c198600314b42587c1983f5800ccaad7c19806416600314ab6587f1f0661800d42b0ab5f066138600355a96587c138235800a96587c1984e002600314bea5884df0661800c52ada562f66103600314bbe587c179479800c52ad962277c0d96c52ad961f0661381f5c00ab6587c1984bc196
  | 6, 2, 4 => 0x355d42dfab5f0661800c52ad7c1984e0596002ad8c5f066138065800c52df8f5f0660386c52ad96228661382c1c00c52ad961f07b598600355caead961f0661800c52ad961f04948d600314961f0661381bdb14ab6587c1982c012700314ab6587c198089b14ab683961f04e0b0700314ab66b7c1984e1800c52ad961f03649c6002ad961f06113801d800c52bbab658660726
  | 6, 2, 5 => 0x350c52ad7c1984e1800c52ccab6377c198600314ab6587c19835d800c52e0ab5f066053600350ca314ab5f0661800ab5f06601905811600314ab62f7c198391b50c52ad961f066189700332c52ad6607214db14ab6587c19840cc2700314ab658681984e1800c52ad9621366072600314ab6587c198549800caf14ab62f7c198600314b7e3d7c198461800d4314ab5f0660c16
  | 6, 2, 6 => 0xc52e7ab6587c19840dc00c52d9ab5f066138600314ab6587c1a8661b50c52e6ab5f066138700345ab658891984e1800d6b14ab6587c08d600314ab6587c198489800d4314ab616660ed600350c52ad8f5f0661800c52bcab6587c198600332c5308ab5f0661800ab5984e07206416600314b1a587c1985e5800cf6ad961e561138600314ab6587c19846d800c52ad961f0660c66
  | 6, 2, 7 => 0x314962277c1380e1800c7ead961f06600b60032cc52ad961f0661800c52ad9622a598d9600314ab6607c1984e1800c52ada3a587c198600314ab5985287214d800c52ad9619854072600345ab6587758c4e1800c52ad961f0660ed600314ab6587fdf0661800d43147c19840c38600314ab6587c1982e1800c52ac961f066138600314bb2df961f0661800c52ad961f04e08c6
  | 6, 2, 8 => 0x314ab6586612d1c9800c52e1ab65866072600314ab6587c1980b1b14ab65893df066055700314ab6587c1984c5800d4314ab5f0660a0600314961f0661100e1800c7ead961f066019600314ab6587c1982f1800c52ada79ca660b0600314ab69596198365800c52ad7c19852903600314961f0671380c1800c52ad909f04e08d600314bbe587c17940d800c6314ab5f0660d96
  | 6, 2, 9 => 0x355c52ad955f0661800ca2ad961f0660e9600314ab6277c13814db14be2ad961f066138700314b7e58660720e1800c52b8ab6587c1986002dfab5f066019059800c52587c1984e08a600314ab6587c19826d800c52ad8f5f066166600314c22ad661381c9800ab658660b01c819600314ab6587c18c365800c52ad961e5660b06d4314ab5f0661664c5c00c52587c198340386
  | 6, 2, 10 => 0x314ab658939f0661800d16ada75dd66138600314ab6587c1984bd800c52ad961f06c998600314ab63d7c1d2661800ab6587c19806418600314ab658661684e1800c52ad9edf066131600314ab5f06611014d800ccaad961984a072600314ab6587c0d91f5800c52ad961f06617e600314ab62f7c198495800c52587c0d923438600314b7e58661181c9800d4332ab5f0660196
  | 6, 2, 11 => 0x332c52ad7c198059800c52ad961f06614360033dccaad961f0611800ab6587c1c266019600314961f066138081800c52dfab5981c853600314ab6587c1984c9800c52f7ab658660d9600359c52ad961f0661800c52f9ab65866138600350c52ad83df0661800c52ad961f06610b600314ab5f0660d014db50c52ad7c1983b4b07c52ad961f0689984e1f14ab62f7c19840cb07
  | 6, 2, 12 => 0xc52ad961f0661381fdc00c52ad8f5f0660b0600314ab5f03648d14d800d4314ab5f0660cf600314b7ead921f0661b50c52ad7c1984c4b0700350c52ad7c1980b9800c52ada75f0661146c52ad961f0660d9105c00c52ad961f0665386002ad9619854872065800c52ad9619838872600314ab658895f0661800d26ad7c1984e1036c52ad961f0661892c1c00d6b55a96587c1986
  | 6, 2, 13 => 0x318c51f0661380e1800d3b14ab5f066138600314ab6367c1984e1800c52ada79ca660ed600314ab6587c1984b1800c52ad8c5f066138600350ab5984e072065800c52588a9664e038600350c52ad795984e1800c52ef9fe587c138600314ab69d7c198365800c52ad961f0660fb600314ab6838bdf040d800c52ab961f066138600314c22dfab5f0661800c52ada31f0641386
  | 6, 2, 14 => 0x2ad961f0714d9065b14ab6587c1984e0b170033dab6587c138249800ab658660ed1c819600314ab658795983b5800c52587c1794e01f600314b7ebb961f0661800c52ad9620b7c198600314bf6ad961d9661800ab6797c1984e019600314c2e2f7c138235800d02ad961f066138600314a5658661380e1800d4314ab5f0660b2600314ab6587c192365800c52ad961f04e04b6
  | 6, 2, 15 => 0x314ab62a5993814d800c52ad961f0660496002587c1980e019049b32c52ad961f06607d7d4314ab5f0660ed319c00c52ad661381c81660033dab658611381c9800c52ad961f06ecd0600314ab67a961f0661800ab6587c13823419600314961f0631380e1800c52587c19832c38600314c2e748bdf0661800c52ada0df05c538600314ab69e8f5f0661800c52ad7c198058116
  | 6, 3, 0 => 0x350c52ad9e1f0661800c52ad96198548ed600350c52ad7c1d9661800ab6587c1983f01960032bab6587c198065800c52ad961f0711986002c6ab6587c198065800c52ada55984e053600314ab6587c13823d800ab674961f066019600314bea587c1982c1b14ab6587c1983b445700314ab6467c1982c1800c52e9ab6587c0d96002ad961f078998065800c52ad961f04e0406
  | 6, 3, 1 => 0x314bde58661380e1800ce2ad961f066138600314ab5f06313814d800ab6587c19839019600314ab5f0660cb14d800c52ad961f02708d6c52ad961f0660d92c1f55c52fd961f06610370035ac52a7961f0661800c52ad962277c103600314961f06603802d800d42dfab5f0660196c52bbab6587c19840dc00c52ad7c198370536c52ad961f066138201c00c52d4ab658660726
  | 6, 3, 2 => 0x3147c138234530e1b14ab6587c198454b0700314ab658660b01c9800c52ad961f0661466c52ad961f0661252ddc00c52ad8f5f0660ed6ccb14ab6587c198281c00c52ad961f06615c600314ab6587c180235b14ab6587f9f0661037002ad961f066138015800c52ad961f0660a560032aab6587c1984e1800ab5f0660530641260031fc52ad961f0661800ccaad9de587c1986
  | 6, 3, 3 => 0x314ab658819f0661800c52ad961f066018600350c52fa7c1984e1800c52f7ab5984e053600314ab6587c19847d800d4332c52ad7c1986002ad961f06f998065b14ab68b7c1984e0b0700347c52ad961e2661800c52ad96228660d9600314ab5f06605302d800c52ad961f071589600314a75f0661380e1800c52ada0e587c0d9600314b7ead7c198059800cf6dfab6587c1846
  | 6, 3, 4 => 0x349ab6587c1982c1800d4314ab5f06614a600314ab6587c1980b5800c52ad961f070998600314bea587c1983b5800c5304961f0661386c52ad961f06613114dc00c52ad919f0660ed600314c2e2f7c198495800c52ad961f06600a6002ad961f0660ee065b2bc52fdab6587c1987c52d0ab6587c198305c00c9714ab6587c198600314ab6587c1ae661800c52ad919f0661226
  | 6, 3, 5 => 0x314ab6588a96640d800d16ad961984e077600314ab65c7c1984e1800c52df961f0660bb6002ad961f066125065b14ab665961f0661387c52dfab6587c1981f5c00c52ad961f0660e0600314961f05748d0e1800c52c6961f0660d2600314ab6588a938265800c52ad9619854872600314ba6587c1380e1800c52ad961f066065600314ab68b8a1984e1800c52ada31f04e0976
  | 6, 3, 6 => 0x314ab6587c1a4661800c52ad961a14e06a600314ab65889e137c1800c52ad961f066174600314ab6587c0c1235800c52ad9e5f066138600314ab63d7c1981c9800c52ad9619848872600314b7e587c1bc661800c52ada565866103600314ab5f0660b000d800c52ad9620c660ed600318c52ad7c19840d800d4314ab5f064538600314ab658660c61c9800d4314ab5984e0726
  | 6, 3, 7 => 0x352c52ad7c1984c5800ab6587c1984a00b600314ab6587c138235800c5300ab65876598600314ab660661381c9800c52daab6587c1986d4314c2ead7c198365c00c52fd961d2660d9600314ab6587c18c40d800c52ad7c15d23453600328c52ad961f0235800c52ad961f0714d9600314ab658660ed1c9b14ab5f066103304a3700314ba6ad7c13814d800c530cab6587c1986
  | 6, 3, 8 => 0x314b1aad961f0661800c52587c10323438600350d26ad7c1984e1800c52ad961f0660b4600314ab658661311c9800c52ad9d2587c19860031496228661380e1800c52ad9c1f0660e4600314ab6587c1e2661800c5258749984e01c600314ab658858ed235b14b7ead961f0660a070035aab6587c198065800c52ad9623d7c08d600314961f066038049800c5283961f04e0386
  | 6, 3, 9 => 0x314ab6757c1984e1800c52f7ab65866103600350c51f0660b00e1800d26ad961f0660ed6002ad961f066119065800c52ad961f0660e46002ad909f066138065800c52ad961f0639386c52ad961f06611e2c1c00d4314b7ead7c198600314ab6587c1964e1800c52ad961f0660fc600314ab658775d9661800d4314b42ad7c19860032bc52ad961f0661b14ab6587c19840cb67
  | 6, 3, 10 => 0x314ab65878998599800caf14ab67b7c198600314bbe587c1792c1800c52ad961984bc72600314ab6587a5984e1800c52ad7c10323453600000c52ad955f0661400c52ad7c1984e03f6c52ad961f066103105c00c52ad8a1984e0536ccb1fab6587c1982c1c00c52ad961f0660a8600314b7ed9ab5f0661800c52ad961f02808d600314ab5f066053049800c52ada0df04e0536
  | 6, 3, 11 => 0xc52ad9a2587c1983b5c00d4314b32ad7c198600314aeaad961f0661800d42ad7c1984e0366002587c19836438065800ccaad961f023419600314af6ad961f0661b14ab6587c1984e043700314ab6587c1be661b14ab6587c198574b0700314ab6587c19830d800c52ad7c1983b403600314ab6587c198191800c52ada75f066103600314ab65866138185800c52ad961f0660d46
  | 6, 3, 12 => 0x314ab69b961f0661800c52e9ab6587c1036c52ad962247c19840dc00c52ad961f05508d600345ab65877598365b14acaad961f066103700314ab68d961f0661800c52ad961f0660ee600314ab65883df0235800d56a5961f0661386d4314bb2587c1984e1f50c52ad8a9f066103700314ab62f7c198305800c52ad961f066141600314ab5f06613100d800c52ad961e2749986
  | 6, 3, 13 => 0x350c52ef7c1794e1800ab6584e08d1c819600314ab65879538235800c52ad961f066116600314ab6587c198495800ccad3ab6587c198600314ab63d8bdf0661800c52ad961f06605a600314ab6587c0cf235800ab5f0660d914c19600314ab6587c08d0b9800c52ad99df0660b0600314ab6587c109235b55d42ad7c19859938700314b32587c1d2661800c52ada79ca4e08d6
  | 6, 3, 14 => 0xc52ad9624f7c1982c1c00c52ad9aa587c198600314961f0661890e1800c52f0ab6587c1986c7f14ab6587c198365c00c52ada79ca660e4600314ab6587c1980a9800c52ad961f066165600000c52ad8ddf0661400c2e2f7c1984e019600314bf5d26613814d800cb714ab6587c198600350c51f0660ed0e1800c522f7c19840c386c9b14ab6587c1982c1f14ab6587c19840cb07
  | 6, 3, 15 => 0xd4314ab5f0661793b5f14ab67b7c19840cb07d5750ab5f0661382c1c00c52ad975f066138600314ab6588a19840d800d4314b7aad7c198600314c0aad961f04e1800c52c4961f066138600314ab6587c198545800d6b14ab6587c198600314ab683961f040d800003148f5f066038500314961f0661070e1800d43147c1984c438600314ab69e961e2661800c52ef961f05e4ed6
  | 6, 4, 0 => 0x314ab63d7c138235800b7ead961f0234196002ad961dd66138019b14ab6587d9f066103700314ab678961f0235800c52ad961f07648d6d4314ab5f066103305c00c52ad961f066188600350ab64a7c198365800c52ada2df0660d9600314ab6567c1984e1800d4314ab5f066137600314ab6587c198471800ccf14ab6587c198600314ab69d84df0661800c7f14ab658660726
  | 6, 4, 1 => 0x314961f066038095800ab6587c19860019600314ab6748f5f0661b14ab6587c1984e0637002ada31f05c538065800c52ada7e587c198600350ccb14ab5981c9800c52ad961f06615e600345961dd661380e1800c52ad961984e086600314ab63d7c1985e5800c52ad961f066119600314ab6427c1984e1800ab6587c198270196002ad7c1984e106065800c52ad7c198624536
  | 6, 4, 2 => 0x314ab658709981c9b14b42ad961f066028700332c52ad961f0235b50c52efab5f066103700350ab5f066138059800c52ad961f0660de600314c22f7ab5984e1b14ab6587c198340c1700314961f0661180958007c1984e0530e019600332c52ad9e5f0661800d5750bf5f066138600314ab65889df02c1800ab64a7c1984e0036c52ec961f0661382c1f14af2ad961f0661037
  | 6, 4, 3 => 0x314ab6587c198111b5dd4314ab5f0660d9700314bf6587499840d800c52ef961f04e0956c52ad961f0661382ddc00c52ec9622866138600314ab658660e01c9800c52ad7c19814c25600314ab6587c19834d800c52fa961f04e08d600314ab6587c1b03b5b2bc52ad961f0660537c52ad962137c1982c1c00c52ad919f04e08d600345ab5dd6613814d800c52587c198364386
  | 6, 4, 4 => 0x314ab658714d91c9800c52ad98a587c138600350929f0661380e1800c52ad7c19836453600314a2df0661380e1800cff14ab6587c189600332c52ad961f0639800c52ad9e5984e0726c52ad961f06799840dc00c52ad961f05288d600314961f0661150e1800c52ad961f0751986c52ad9e2587c19810dc00c52ad961f06610c6d4314ab5f066190365f14ab6587c198390537
  | 6, 4, 5 => 0xc52ad961fd66138281c00c52ad7c19845453600314ab658789981c9800c52ad961f06d598600314ab6587c1982cd800ab6587c19830419600314c2e2f7c1984e1800d4314ab5f0661106c52ad961f0660d9119c00c5308ba6ad7c1386002ad7c19806416049800c52ad9613823472600314961f0661420b9800c5307ab6587c1986ca314ab6587c198035c00d4314ab6277c1386
  | 6, 4, 6 => 0x2ad961f066138065800d6b14ab6587b598600314ab658660fc1c9800ca2ad961f06601960032bc52ad961981c9800c52ad8f5f06605a6c52ad961f06612d2c1c00c52ad9622a598b0600314ab65883198391800c52c6ab65866072600314ab65889df03b5800d4314ab5f0660d060031aab658661381c1800d4314baead7c138600314ab674961981c9800c52ad7c1984e05a6
  | 6, 4, 7 => 0x314ab5f06610317d800d4314ab5f0660eb600314ab658660e41c9800d56587c1984e03a6002ad96216660ed065800d4314ab5ef661386c52ad961f068d984e1c00d5750aa9f0661386002ad9623d7c198065800c52ad7c19851453600314ab695961982c1800d4314b7ead660726d4314ab6297c1984e1c00c6314ab5f0660b06c5308ab5f0661382c1c00c52dfab65c7c1986
  | 6, 4, 8 => 0xccaad961f0661282c1c00c52ad961f0630b0600314ab6aa7c19840d800c5b14ab6587c198600349ab6587c138235800c52ad7c19851c536c52df961f0661182c1c00961f0661030e0196002ad961f06613c065800c52ad9620e7c1986002ad962327c1984e1800c52ad961f06d998600355ccaa5961f0661800c52ad962207c138600350c52ad7c0d9235800c52dfab6797c1986
  | 6, 4, 9 => 0x35ac52ad8f5f0661800c52ad7d5f066138600350ab6527c1984e1800d26ad9d2587c198600314ab6587c1982b9800c52f7b52ad96198600314ab65859938181800c52ad961f06609c600314ab5f066138419800c52dfab6587c08d600314ab68c961f0625800c62ad7c1984e052600314b42ad961f0235b14ab6587c19849453700314ab6587c1bb365800c52ad961f0660d16
  | 6, 4, 10 => 0x314ab67d7c1984e1800c51f06613814c386002ad7c19840c53065800c52ad9621a7c0d9600314ab6587c1984e5800c52ad7c1984e050600314bf6ad9618c4e1800c52ad7c13823403600314ab6587c198601800c52ad8f5f066128600314ab68c7c1714e1800c52ad961be66072600314961f02c08d0e1800ab6587c19828019600345ab6587759840d800d3714ab6587c1986
  | 6, 4, 11 => 0x318c52ad7c1983b5800d4314ab5f063138600350c52ad7c19832d800c52ada75f0660b0600314b42588bdf0661800c52ad9622a598ed600314b32ad961f0235800c52ad7c0b023453600314bbea8961f04e1800c52587c19847838600314ab658891664e1800d4314ab69566138600355a9658661381c9800c52f7ab658660b0600350c52ad8a9664e1800c52ad961f0661956
  | 6, 4, 12 => 0x314ab6587c1ce661800c52ad961f0630ed600314ab5f06611e14d800d43147c13823438600318ab5f06613800d800ccb14ab6427c198600314bce587c1984e1800ab69e729984e019600314979f0661030e1b14ab5f0661382c016700314ba6d4ab6587c1800d42ad7c198064126002ad9620f7c198065800c52ad961ea660ed600314ab695961983b5800c52ad96198494726
  | 6, 4, 13 => 0xd0b14ab6587c198365c00c52ad8f5f072998600350ab6247c1984e1800ab658795984e0196c52ad961f0660ed2edf14b52ad961f0660b0700314961f0660db0e1800d4314ab5f06600b6ccb14ab6587c19818dc00c52ad7c1984e042600350ab64a7c19840d800ab6587c19833c19600314ab68b7c19840d800c52587c198574386002ad961f06602e065800d5750ab5f0660d96
  | 6, 4, 14 => 0x314ab65885998319800c52ad961f066037600314ab65887df0661800c52d0ab62f7c198600314ab5f0661380d5800c52ad961f0660c1600314ab6587c1c0365800cf6ad9622861138600350c52f7ab5984e1800c52ad961985447260035ac52ad961981c9800c52587c0ed23438600314ba6ad961f02c1800c52ad7c19805812600355b7ea5961f0661800c52587c1983bc386
  | 6, 4, 15 => 0x314ab6587edf0661800c52ad9623d7c198600314ab6587c1d7661800c52f7ab658660ed600314ab69e661381f1800c52ad961f066138600314bb2587c198365800c52ad7c19857453600328c52ad961f0661800c52ad8f6167c198600345ab65884ddd661800c52ad985984e06c600314ab6587c1ba661800d56ad7c1984e003600314961f066138075b50c52ad7c1984e0417
  | 6, 5, 0 => 0x314ab6587c18c4bd800d4f14ab5f064138600326c52587c1980e1800c52587c19840c38600314ab67b7c198305800c52ad961f06613c600314ab6587c1980a5800c52ad7c0ed234536003147c19814c380b9800c52ad962077c1986c52ad961f0660ed105c00c52ada0a587c138600344c52ad961f0661800c52ad96216660ed600314bf658661381e9800c52ad909984e0726
  | 6, 5, 1 => 0x314ab67b8f5f0661800ca2ad961f0775986c530b8bdf06613814dc00c525893df0660386d4314ab5f06619040dc00c52eca2df066138600314ab6588a1982c1b14ab6587c0d92c09c7002ad8f5f066138065800cf6e7ab6587c138600314ab683961f02c1b50c52ad7c1dc661387002ad9e2587c198065800c530dab5f0661386002ad961f076598065800c52ada75f0660ed6
  | 6, 5, 2 => 0x314b7ea7961f0661800c527b7c19840c38600355d41f0661380e1800ccb14c2e2f7c198600314961f0660a30e1800d4314ab5f05748d6c52ad961f0661522c1c00c5258660d91c838600314bbe587c1be5e5800c06ad961f066138600332c52ad9608d1c9800c52ad961984e01e6002ad7c19836419059800d4314ba6ad7c138600314ab6587c1983c5800c52ad961f0660a06
  | 6, 5, 3 => 0x34dc52ad8f5f0661b14ab6587c1a64e09c700314ab6858f5f0661b50c52ad7c1984e0b0700314ba6ad961f03b5800c52ad961f0660f0600314b7ead909f0661800c52ad961f0660dd60034dc52ad7c1984e1800c52ad961f059d386d4314ab5f06618440dc00c52dfab63d7c08d600326c52ad7c19814d800c52ad961f066048600314ab6a58f5f0661800c52ad7c19840c536
  | 6, 5, 4 => 0x314ab6587c1984d5b14ab6587c1a566138700314ada587c138225800bea587c1984e019600314ab63d8a9f0661800ab6467c1984e019600314ab63d7c19860180000314b66ad7c1985c52dfab6587c19818df50c52ad8a9f0661317c52ad961f0661222c1c00c52ad93df0660536c52adaa9f07a1984e1c00c52ad9b6587c198600332ab6587c198065800c52ad98df04e08d6
  | 6, 5, 5 => 0x314ab6587c1981d5800c5308ab5f0660d9600350c52ad7c198049800d4314ab6837c138600314aee587c198095800c52ad9620f7c198600314aee587c1980e1800d6314ab6587c198600314ab6587c198449800c52ad7c19828c53600314ab6587758c4e1b14ab6587c1983b4b0700314ab66c7c198341800c52ada26587c198600314ab6587c198491800c52ad660d91c8536
  | 6, 5, 6 => 0x314bf658749982c1800c52ada19f066138600314ab6587c19833db14ab6587c1984c4b0700314ab6587c1980b9b50c52f4ab5f066138700350c52ad7c103235800c52d08bdf066138600314ab6587c198425800c52587c1984a438600314ab69e729984e1b50c52fcab5f066138700314c2e2f661381c9800ab6587c19852819600350c52ad8a1984e1800c52ad961f0661546
  | 6, 5, 7 => 0x327c52ad961f0661800c52ad961f04408d600314ab68f7c1984e1800c52bbab5f066053600314ab6587c1982c9800c52ec7c1984e053600332c51f0660530e1800c52ad961f0660f9600314ab6588a1983b5800ab658661381c819600314ab658795984e1800c525884df066038600332c52ada31f05c5800c52ad9c5f066103600314ab683961f03b5800ab6587c198064116
  | 6, 5, 8 => 0xc52ad961f0661222e1c00c52ad961f06614e6003147c198528530e1800c52ad9619827072600314b7ead9608d1c9b14ab6587c1984bcb0700349c2e2f7c1984e1b14ab6587c1c26607e700314b02ad961f0661800c9aad961f066128600314ab6587c0d0235800c52ad961ed66138600314ab5f06614914db14ab6587c19840cbf7001f0661380e019059b14ab62f7c19840cc17
  | 6, 5, 9 => 0x314661381c8530e1800c52ad9624d7c198600314ab6587c1981fd800c52ad9e2587c198600314ab6587c1d9661800b42ad961f066019600337ab6587c1844e1800c52edab6587c198600314ab658661801c9800c52dfab5f06605a600314ab68c5c5381c980000349ab5f066103500350ab5f0660d9065800c530bb7e2f7c198600314bbe427c1794e1800c52ad84df0660536
  | 6, 5, 10 => 0xc52ad8d9f0661400961f0660b00e019600314bf65874998489b14ab6587c1984e066700314ab658889984e1b50c52ad7c198364cb7cf72bc52ad961f0661c00c52ada79e866138600314ab6497c1984e1800c52587c1984b438600332ab6587c198049800c52ad961f06b198600350c52fd749984e1b14ab6587f5f066103700314ab63d7c1984e1800b7ead961f0660196
  | 6, 5, 11 => 0x314ab658660c6281b14ab6588f5f0660537c52ad962137c198191c00c52ad961f06e503600314ab6587c19861d800c52efab63d7c1986d4314bbead7c1984c5f14b7ebb961f0660b0700355d42ad7c19840db50c530bab5f0660ed700314bf658749983b5800ab5f06613806403600314ab5f0660d9059800c52ad961f06616060033dab6587c184365800c53087c1984e0386
  | 6, 5, 12 => 0x33dab68b7c1844e1800c52fa961f0661386c52ad961f06612d2d1c00c52ad919f066138600314c2ead8f5f0661800ab5f0660b014c19600314b7eada31f05c5800c52ad7c1984b453600314ab5f05c5380f9800ccb14ab6587c198600314ab69596138235800d5714b1a587c198600314ab6588a1983ed800c6314ab5f04e08d600332961f0661280e1800d16ad961dd660b06
  | 6, 5, 13 => 0x345c52ad8f5f0661800ab6587c08d06412600314ab6587c1df661800c52ad9a1f0660a3600314bb2587c19840d800c52ad961f0660aa600354c52ad7a1984e1800c52ad961f032c8d600314b7df0660530e1800c52ada567496198600314ab6588a9663f1800d2714ab5f066103600314ab6587c198001800c52ad961983b4a0600350c52ad7c198625800b32ad961f0660196
  | 6, 5, 14 => 0x314ab6587c19852d800c52ad961f02340b600328c52ad961981c9800d4314ab5f065d38600314ab6587c198045800c52ad961f066028600314ab658855f0661800d41f0661380e019600314ab658660c11c9800c52ad961f06614a600314ab62f7c198341800ccaad7c1984a0536c52ad961f0660d91f5c00c52ad961f066078600314ab5f06613900d800c52df7c198460536
  | 6, 5, 15 => 0x349ab5f0729984e1800d4314ab5f066025600314ab68b7c1982c1800c52ad961f0660a1600314bdead96138235800d4345ab5dd661386002ad961f066104065800c52fa96198599386002587c1983b438065b50c52c6ab6587c198700314ab6588f5981c9800c52ad9adf0660d9600314ab5f0661484e1800bbe587c1794e019600314ab6587c1914e1800c52ad961984e0726
  | 6, 6, 0 => 0x314be2ad7c1984e1800c52ada75f04e08d600345ab658775983b5b14bf6dfab65866166700317961f0661380d9800c52ad9620166138600314ab658859e2661800c52ad96202660ed600314ab65880df0661800c5258661031c8386003147c1984e038059b50ccb14ab5f0660b070033d961f0611380e1800ab5f06610306416600350ab64a7c1982c1800c52d8ab6587c1986
  | 6, 6, 1 => 0x314ab665961f0661800c7b14ab6587c19860035ac52ad961f0655800c52ad661031c853600332c52ada79ca661800cf6ad7c1844e053600314b42ad961f0661800c52f6ab6587c198600349ab6587c1984e1b14ab6587c1c2660b07002ad7c1983b453065800c52ad9619828072600350c52ad7c198365800c52d4961f0660386d4314ab5f0661312c9c00c52adaa9f0661316
  | 6, 6, 2 => 0x314b52ad7c19814d800c52b1ab5f0661386c7f14ab6587c1983b5c00c52ad7c1984e003600314ab6587c19844d800c52ad961984e074600332ab65866072065800ccb14ab65879598600314ab6587c19837d800c52587c1982c038600314c22ad7c19840db50c52adaa9f0660d9700350c52ad7c198455b2bc52ad961f066166700314b7ead961f0661800c52587c1980e02b6
  | 6, 6, 3 => 0x314ab68b7c1983b5800c52ad9620f66072600314ab69e919984e1800d16ad961dd6612f6c52efab6587c16640dc00c52ad9620a66103600332c52ad961ed661b14ab6587c1c5364b07002dfab63d7c198065b14ab6587c1984e081700314ab6587c1380c5800c530db7ead7c198600314ab63d7c1d9661800c52ad9622870998600314ab5f0660f214db14ab6797c1984e0b07
  | 6, 6, 4 => 0xcaf14ab6587c1982c1f14b1aad961f0660b0700314ab658660cf1c9800cbf14ab6587c198600314ab6587c1985f5800ccf18c52ad7c198600314ab658660720b9b14ab674961f0660b0700314b32ad961f0661800c52ad7c1982c0536c52ad961f0789982c1c00c52e2ab6587c08d600355bdea5961984e1800c52ad7c19840ca3600350ab64a7c1983b5800c52ad961f0660a26
  | 6, 6, 5 => 0xc52ad961f0660e42c1c00c52ad962284e08d600332c52ad8f5f0661b14aee587c1984e0a7700350ab64a7c1984c5800c52ad7c1984e04f6d4314b7ead7c1982c1c00c52ad961f023412600314ab6587c1983e9800c52ad8f5f071598600314ab6587c1985d5800d3714b7ead7c198600314ab6587c19849d800c52ad961f0661116c52ad961f0660fc2c1c00c52587c198548386
  | 6, 6, 6 => 0xd4314ab5f06619035dc00c52ef961f05e5386002ad7c1985c938065800ab65889df04e01960033dab658891f04e1800c52587c19848838600351c52ad961f0661800c52ada0e74961f0600314961f0660c60e1800c52ad7c1984e0a46002ad965f066138059800d43147c1984e038600350ab5f066103065800c52ad961f06610f6d5750ab5f07a1984e1c00c52eaab5f0661386
  | 6, 6, 7 => 0x355ba6a5961f04e1800c8b14ab6587c198600314ab5f066103059b14ab6587c1be660b070033dab6587c18440d800c52ad961f066043600314b7eada79ca661b14ab6587c1985747d700314ab6587c1985f1800c52ad9619853872600350c52ad7c0b0235800ab6587c19844019600314ab6587c198411800c52587c1983b438600314ab5f06615214d800cd714ab6587c08d6
  | 6, 6, 8 => 0x314961f0660380b1800c52ad7c19848853600314ab63d661381c9800b7ead961981c819600314b7ead961e5661800c52587c1984c438600332c52fa961f0661800ccb14ab6467c198600314c42ad7c1984e1800c52ad9e25866072600314ab658765981c9b50c52ad7c198640ed7d7750c52ad7c1983b5c00c52ad7c19831853600314ab6367c198365800ab6587c198340196
  | 6, 6, 9 => 0xc52ad961f066103305c00c52ad99df066138600314b7ead961ed661b50c52ad7c19864131700314ab64a8f5f0661800c52ad961f0660e8600314ab6587c1984dd800c52ad7c1983b453600314ab5ca661380ed800ab6587c0d923419600314ab658875983b5b55a96587c1984e0b0700314b7aad961f0661800d4314ab5f06611e600314ab5f0675984e1b1fab6587c1984e0ab7
  | 6, 6, 10 => 0xd4314ab5f0661844c5c00ccb14ab65866072600329c52ad961f0661800c52ad962187c138600314961f06612f0e1b14ab6587c19840c7d700314ab6587c198359800c52ad7c1984c453600314961985a1380e1800c52ada31f05c4d06c52ad961f0661252c1c00c52fd961d24e08d6d4314bf6ad7c19840dc00c52ad961f06612e600314ab6587c1980bd800c52ada31f05c5106
  | 6, 6, 11 => 0x314b7ead8f5f0661800c52ad961f070cd9600314ab6587c1b04e1800c52ad9622a7c180600314ab6587c1983d5800c52d3ab63d7c198600314ab5f067938129800c52d0ab63d7c198600314bea58661381c9800c52ad919984e072600314c2e958bd984e1800d4314ab5f06615d600314961f37c1984e1800c52e0ab6587c198600314ab6587c1984d9800c52ad8f5f0661846
  | 6, 6, 12 => 0xd26ad961f06613814dc00d5750ab5f0660b06c52ad961f0661382b1c00c52ad96198528726d6b14ab6587c1982c1c00c52ad98df0661386002ada565866138065800c52587c19b66138600350c52ad7c0ed235800d43147c1980e02e600314ab62f7c103235800c62ad7c1984e0196cdf14ab6587c19840dc00cf6ec961f061138600314ab5f066103139800ab6588a9664e0196
  | 6, 6, 13 => 0xc52ad8f5f0235400c52ad9619854867600349c2ead7c1984e1800d4314ab5f04c48d600314ab6587c156235800d2732ab6587c198600315c52ad961f0661800c52f1bb2587c1986002ad961f063138065800d4342ab5f0661386002ad961f0660cb065800c52587d1984e032600314ab6587c189235800c52d5ab6587c1986c52d0ab6587c19814dc00c52ad7c1984bc536
  | 6, 6, 14 => 0x314b22ad961f0661800c52fab7e587c198600314b7ead919f0661800961f04e08d0e019600350c9b14ab5f0661800d4314ab5f066103600314ab65f961984e1800c52ad971f066025600314ab6527c19840db14ab6427c1984e0b0700314c3ead8f5f0661800c52ad961f05608d600314ae6ad961f0661800c52ad961f0660f6600345c52ad961e2661800cf714ab6588a1386
  | 6, 6, 15 => 0x350c52ad660d91c9800c52ad8ddf0660ed6c52ad961f0661382a5c00d16ad961dd4e08d600314ab6587c198441800bdead961984e019600314ab683909f04e1800c52ad961f0574d9600350c52ad93df0661800c52ad7c1985c938600314ab65889df04e1b50c52ad7c1ef661387002ad961f06601902d800ccb14ab5f066003600314bb2587c1982c1800c52df961f06602e6
  | 6, 7, 0 => 0x314ab6587c1982dd800c52ad9e5f0660d9600314b42ad961981c9800ab5f04e08d14c196c52ad961f0661382b5c00d26ad961984e072600314ab6587c198341800c52ad961f066126600350c52ad7c19828d800c52ebab6587c138600314bcaad8f5f0661800c52ad7c19840c41600314b1ead961f0661b14ab6587c19840c52700314ab65886d984e1800c52ad961f0234256
  | 6, 7, 1 => 0x314ab658871984e1800ab5f0660b006416600314ab6587c1983adb14ab6587c1983b4a7700314b9a2f7c1984e1800c52ad961ef661386d4314ab6587c198601c00c52ad961f066090600355aaa587c1984e1800cf6ad961f06112d600314ab6587c1984c1800c52dfab65866072600314ab68b7c1c2661800ab69d7c1984e01960031fc52587c1980e1800d4306ab5f0661386
  | 6, 7, 2 => 0x350c52bbab5f0661800d4314bb1f066138600350ccb147c1980e1800c52ad9621066138600314ab6587c1981a1800c52ad961f055c8d600314ab6587c1983dd800c52ad961f065538600314ab65889d664e1800c52ad661381c803600314ab6587c0d9235800c52ad9619837c72600314961982c0720e1800d5750ab5f0660ed600314b2a587c1983b5800c52feab6587c1986
  | 6, 7, 3 => 0x314ab6587f598281800ccb14bbe587c1796c52ad961f0661381f9c00c52ad961f06c4cf6002e9ab6587c138065800c52ada0e587c10c600314bbead961f0601800c52ad961f06600d600314ab6587c115235800c7f14ab5f066053600314ab6587c19820d800d5750ab5f066131600314ab695729984e1800c52ad7c1984e058600314c22d4ab5f0661800c52ad99a587c1986
  | 6, 7, 4 => 0x314ab6588a9664e1800d4314ab6137c198600314961f0660380b5800c52587c1c266038600350ab64a7c138235800c52ccab65866072600314979f0661380d180000314ab5f06605a500314bb2587c1983b5800d4314ab5f066133600314ab68b7c138235800c52ad961f06613b600314ab5982c07214d800ab6587c15d23419600314ab5f06614614d800d26dfab6587c1986
  | 6, 7, 5 => 0x314ab6587c19832d800d4314661381c838600314ab6587c198371800cf714ab6587c189600314b7ead7c19800d800c52ad961f066120600314c2e838bdf04e1800c52ad961f066108600314beead961f0661800c52ada565866138600355c52ad961ed661800c6314ab5f066138600314b36ad961f0661800c5258661521c838600314c22ad7c1982c1800c52ada4e587c1986
  | 6, 7, 6 => 0x2ad961f040c8d065800d5714ab63d7c198600314961f0714d90e1800c5258660ed1c8386002ad9622866138065800c52ad661521c8536002ad7c1983b419059800c52ef961794e072600314ab5f07099814d800c52ad961984e03d6002ad961f066019049800ab683961f04e019600314ab6588a1664e1800c52ad96227795386003149e5f0661380e1800c52ad961f0631386
  | 6, 7, 7 => 0x332ab6587c1c1661800c52c6961f066038600314b7ead7c19813d800d4314ab5f06612d6003149d2587c1980e1800d56f5961f066138600314ab6587e538215800c52587c1e266038600314ab6587c19802d800c52ad961f066170600314ab6587c19831db14ab6587c198600b07c52ada31f05c5382c1c00c52ffab6587c198600355a96587c198365800c52587c138234386
  | 6, 7, 8 => 0x314961f0660e40e1800c52d7ab6587c198600314ab5f0714d914db14ab6587c1984e041700314ab6427c1983f9800c52ad961f0660cc600314ab5983b47214d800c52c6961f066118600350c52df7c1980e1800c52ad9622a79538600351d26ad961f0661800c52ad961f06611d600314961f0660fc0e1800caf14961f066038600314bdead961984e1800d42ad7c1982c0196
  | 6, 7, 9 => 0x314ab5f0660b0059800cf6ad961f0610b06c52ad961f0661032adc00c52ada06587c198600314ab5f07899814d800c52efb7e587c179600314ab6587c0f3235800d42ada21f066138600350ccaad7c1984a1800c52ada75f066138600314c22ad7c1983b5800c52ad961983b46360032aab6587c19840d800d4314b7df066118600314ab5f04e08d14d800c9aad961f0661846
  | 6, 7, 10 => 0x2fd961d266138065800c52ad7c19839053600314ab6587c1985adb14ab6587c1a666103700314961f06f9980e1b14ab6587c19862490700314ab6588a96633d800c52c4961f0660d9600314ab5f0660fc14db50c52ad7c1984e0ae70032bc52ad7c19814db50c52ad7c1984e09c7d4314ab5f06610314dc00c52c6ab5f066053600314ab6587c11e235800c52ad9d1f0660536
  | 6, 7, 11 => 0x314961f0661410e1800c52ad909f0660d96c52ad961f0660d014dc00c52ad9bdf0660ed600314ba6ad961f04e1800c52ad961f066027600332c52ad962277c1800d4314b66ad7c198600314b7e58835f0661800c52c2ab6587c198600314ab658851983b5800ab6587c19a4e013600314ab6587c5984e1800d41f0661380e036600314ab6587c1982f5800c52dfab63d660726
  | 6, 7, 12 => 0x2ad961f066019041800c52ad961f06609a600350ab5f0660ed065800ab62f7c19840c196c52ad961f0661382c1c00c52ad7c1be660536ca314ab6587c1982c1c00c52ad961f0661636c52ad961f0660d918dc00c52ada323d7c1986d4314ab5e8661664e1c00c52ad9b1f0661036002afab6587c198065800c52fa962277c138600314ab6587c15d235b14ab6587c1984bcb37
  | 6, 7, 13 => 0x314ab6587c19853d800cd314ab6587c1986002ad961f066189065b14ab6587f1f0661387d4314ab658795984e1c00d4314ab59840c72600350cf6ad7c1844e1800c52e2ab6587c198600314961f0661250e1800c52ad961f071580600314ab6587c189599b14ab658859983b4b07c52ad9623d7c1982c1f55d42ad7c198641387002ad961f06601903d800c52587c08d0e02e6
  | 6, 7, 14 => 0x32bab6587c1984a1800c52ad96198440726d4314bbaad7c1984e1c00c52ad9622866138600350c52d4ab5f0661800caead961f066100600314ab5f0660ed059800cf6ad961f0610ed600314ab6587c198049800c52ada0e587c138600314ab65889d381c9800002ad8f5f066019500332c52ad961f0655800d42ad7c1984c419600314ab6797c19840d800d56a57c1984e0536
  | 6, 7, 15 => 0x314ab65893df0235800cd714ab6587c198600314ab6587dd38235800c52ad961f87c1386d433dc52ad7c1904e1c00c525d7c1984e038600314b76ad961f0661800d6b14961f0660386002ad961f0660da065800ccaad961f0660b6600314ab658660d01c9800c52efab65879538600314ab5f06612514d800c9b14ab6587c08d600314ab6587c103235800c52ad961f0660236
  | 6, 8, 0 => 0x314ab6587c0a3235800ccb14ab69596198600332c6314ab5f0661800ab5f072d984e019600314ab6583648d1c9800c52ada8df0661386002ad961f066025065800c52ad961f06989c600314bb2587c1c2661800ccb14ab6588a9666d4314ab5f0661381f5f28c52ad961f0660c6700350c52ad7c1982c1800c52ad961f075998600314ab6587c1986198000034dc52ad7c1985
  | 6, 8, 1 => 0x333c52ad7c19814d800ccb14ab6587c18c6c52c0ab6587c198599c00d6b14ab5f0660536c52ad961f0660ed1f5c00c52dfab65889df0600314ab6587c1984f9800c52ada564666138600314ab6587c1a5661800c530b8bdf0660d9600346c52ad961f0661800c52ad9edf040c8d600355d42ad7c138235800c52427c1984e038600350ab5f066138009800c52ad961f0660086
  | 6, 8, 2 => 0x314ab6587c198031b14ab69e729984e0b0700000c52d08bdf0661400c6314ab5f06614a6002ad961f066138179800d42ad9ddf066138600314bf6ad8f5f0661800c52ad9624c7c1986002ad961f0660d9065800c52ef961f0649386d4314bf6ad7c1984c5c00c9aad961f0660d5600314ab6987c1984e1800c52ad9621676598600314ab63d7c198065b14ab65883df0660b07
  | 6, 8, 3 => 0x2ad961f066115065800c52ad961f056c8d600314b96587c1984e1800c52ad961f05648d600314aeead961f0235800c52ec961f04e08d600314bf658749984e1800ccb14961f023438600350c52ad7c198549b14ab6587c19833cb0700314ab6587c184601800c52ad961f05688d6caf14ab6587c198621c00c52b27c1984e04e6c52ad961f0660b00b9f50c52ad7c1984e0a07
  | 6, 8, 4 => 0x332c52f7ab658661800d56a5961f066103600314b7ead961f0655800c52b5ab6587c138600314ab658661381c5800ab68b7c1984e019600350c52ad7c198319800d6b14ab6557c198600314ab6427c198479800c52ad9619842072600350c52ad7c19835d800c52ad961984e033600314c3aad961f0661800c52ffbea587c198600318c52ad661381c9b14ab658795984e0b07
  | 6, 8, 5 => 0x314ab62f7c19840d800c52ad961f0660e7600314ab65889df03e9800c52ad7c19837853600321c52ad961f0661800d4314ab1f0661386ccb14ab6587c198105c00c52ad962137c08d600314ab658631381c9800c52ad9619832c72600314ab68c7c171365b14c2eb2961f066138700000c52ad961ed661400c52ad7c1984e03c600350c52ad7c198489800c52afab6587c1986
  | 6, 8, 6 => 0x337ab658775984e1800d56e7961f066138600314ab64f8bdf0661800c52ad961f066189600314bea9d7c1984e1800c52584e08d1c838600314ab6587c1af661800ab5f04e08d06416600332c52ada75f0661800c51f0660d914c38600314ab6587c19803d800c52ad961f06601060031bab6587c13822d800d4314ab5f0660ed6002ad961981c819049800ccb14ab5f0234536
  | 6, 8, 7 => 0xc52ad961fa7c1984e1c00c52ad961f071d98600000c52ad8f5f0661400c52ad961f0661076c52ad9d2587c198111f14ab6587c1985284170031dc52ad961f0661b14ab678961f0660b07c52ad961f0765982c1c00c52ad961981c80b6d4314ab6aa7c1983b5c00c52dfab6588a966600350c52ad7c1984c5800c52ad961f066156600314ab6587c198275800d26ada5658661386
  | 6, 8, 8 => 0x314ab6587c198339800c52ad961f0660da600332c52e9ab6587c1b50c52f8ab5f0661387002587c1984e038065800c52ad961984e04d600314ab63d7c1985c5800c52ad961f0660fe600314ab6588b1f0661800c52dfab695961986003148bdf066138069800c52ad961f066158600314ab5f05288d14d800c6314b7ead7c1986c52ad8f5f0661382c1c00c52ad9622a765986
  | 6, 8, 9 => 0x314ab5f06613806d800d5714b32587c198600350c52ad7c1984bd800c5308ab5f04e08d600345ab658775984e1800ab6587c0b023419600316c52587c1980e1800c52fd9620f74998600314ab6587c12d235800c52ada75984e072600314bcaad961f0601800c52ad4e08d1c853600314b7ead961f0631b50c52ad7c19059938700314ab6587c1974e1800c52ad961f0735986
  | 6, 8, 10 => 0xccaad9e5f066128600314ab6587c198095800c52ad961f06cd986
  | 7, 0, 0 => 0x31fc52ad961f066138700332c52ada7a587c1987c52ad961f066138364b0800000c52ad961f0660d9600314ab6a5961f04e08d700314ab658749984e072700350c52ad7c1984e003700314ab6587c1984e0777c52ad961f066138460b0800314ab67b961f04e08d700000ab5f06613814c19600314ab6587c1cf661387002ad961f0661794e019700350c52dfab6587c1987c52ad961f0661382c038800332c52ad961f0660b07
  | 7, 0, 1 => 0x314ab6587c1a6660b0700000c52ada2df066138600345c52ad961dd66138700350c52ad7c1c566138700314ab6587c1984e082700314b7ead961f066166700314ab658661382c072700000c52ad961f066115600314ab62f7c1ca66138700314ab6587c19840cd0700314ab6588a9f04e08d700314ab6587c1982c0ab700314ab69c961f066138700314bf6587c1984e038700314ab6587c1985c4d9700314961f0661380e0197
  | 7, 0, 2 => 0x332c52ad961f0660ed700314ab5f06613814c47700314ab68c961f066103700314ab69e961984e072700314ab6587c1c5660ed700314ab6588bdf066138700314bf6ad7c1984e053700314b7ead961f0749987c52fdab6587c1985e538800314ab5f06613814c19700314ab6587c1984e070700314ab6587c1983b4e9700314ab6588a9f0660fc700314ab658929f0660b0700350ccb14ab5f066138700000d42ad929f0661386
  | 7, 0, 3 => 0x350c52ad7c1986413870035dd4314ab5f0661387002ad961f06613806414700350c52ad929f066138700314961f0661714e038700314ab6587c1db66138700000c52587c1984e038600000ab6587c19840c19600355ab6a5961f066138700314adaad961f04e08d700314ab6587c1984e06e700339c52ad961f066138700314b7ead961f0660b0700314ab658661524e072700314ab6587c1c266138700314ab6587c198610b07
  | 7, 0, 4 => 0x314ab674961f0661387002ad961f0661384a019700314961f0661380e0307002ad966587c1984e0197c52ad962167c1984e063800000c52ad7c1984e053600314ab658909f066138700314ab6587c1e266138700314ab6587c1985e538700314ab658929f0660ed700000c52ad961f02c08d600314b7eada7a587c198700314ab6587c1c54e0d97c52ad9a2587c1984e0b0800314ab658661383b472700314ab6587c1dd660d97
  | 7, 0, 5 => 0x33dc52ad9622a7c138700314ab6587c19840c19700314ab6587c1b766138700314ab6587c19850938700314ab6587c198610ed700314ab6587c1984e0e4700350c52dfab5f066138700314bbead961f04e08d700314ab6587c1984e03b700000c52ad961f06611e600314ab6587c1984e0fc700314ab5f0661714e053700332c52ad961f06607270032bc52ad961f066138700314b1aad961f066138700350c52ad7c198611387
  | 7, 0, 6 => 0x314b32ad961f0660ed7002ad961f0729984e019700314ab6587c19836453700314961f0775984e038700000c52ad961f03b48d600000c52587c1980e02e600314ab6587c1be66138700314ab6587c1985e138700345c52ad961f04e08d700000c52ad961f06615d600000d4314ab5f04e08d600314ab6a7961f066138700314b7ead961f0660ed700314c2ead961f04e08d700314ab658661381c86a700314bf6ad961f0661037
  | 7, 0, 7 => 0x314ab6587c1984e07c700314ab6587f5f066138700314ab6587c1985c503700314b7ead961f0660727c52ad961f06613840cb0800000c9b14ab6587c198600000c52ad961f066103600314ab5f0775984e053700314ab6587c1984e1257002ad962167c1984e019700314ab6587c198460d9700314ab6587c1ad66138700314ab6588b9f066138700314c2e588bdf0661387c52ad961f0661382c08d800314ab6587c198364387
  | 7, 0, 8 => 0x314ab6587c1984e1007002ad9ee587c1984e019700355c52ad961f0660b07c52ad961f0661382c0a3800000c52ad9edf066103600000d5750ab5f066138600314c2ead8bdf06613870035ac52ad961f066138700332c52ad9622f7c198700000c52ad961f0660a3600314ab6587c1984e0a7700000c52ad96198364726c52ad9622f7c1984e053800000c52ad9624f7c198600314ab6587c1984e0147d433dc52ad961f0661388
  | 7, 0, 9 => 0x314ab695961f066138700314ab676961f0661387002ad9622a7c1984e019700000c52ec961f066138600000ccb14961f066038600314ab6588a9f059938700314ab6587c1aa66138700314961f06613814c387002ada96587c1984e01970033dc52efab6587c138700342c52ad961f066138700314ab68c961f05c538700314ab6587c1984e128700314c2ead961f066125700314ab659961f066138700314bbe587c1985e5387
  | 7, 0, 10 => 0x332c52ad961f078998700332c52ad961f066179700314c4ead961f066138700355d4314ab5f066138700000c52ad962137c198600314961f06613836438700332c52ad961f04e08d700314ab6587c1c54e08d700314bbead909f066138700314ab6588bd984e072700314961f06613846038700314ab65e961f0661387c52bbab6587c1984e0b0800314ab6587c1ea66138700314ab658661381c870700000c52bbab6587c1986
  | 7, 0, 11 => 0x349ab6588bdf066138700314ab670961f066138700317c52ad961f066138700355c52ad961f0660ed700000c5258661381c8386cf714ab6587c1984e0b0800314ab658879f066138700000ab5f06613806416600314ab5f06613846053700314ab6587c1ca66138700314ab658661381c86e700314ab6a9961f066138700314ab6587c1dd66103700314c1aad961f066138700314ab5f06613814c38700000ccb14ab5f0660536
  | 7, 0, 12 => 0xc52ad661381c853600314ab658661794e072700314ab6588b5f066138700332c52ada9e587c198700314ab6587c1c266184700314ab6587c1b166138700314ab6587c1984e0d2700314ab658859f066138700314b7ead9622f7c198700000c52ad7c19852853600314ab68c961f0660b0700314ab6587c1985b138700314ab5f06613836453700314ab664961f066138700314bdead961f066138700314ab6587e5f0661387
  | 7, 0, 13 => 0x314ab6a5961f066138700314ab6587c1e866138700314bbead961f059938700000ccaad961f066128600314ab6587c1844e08d700000c52df961f066118600314ab6587c1985d938700314ab5f06613806416700314ab67b961f066138700314ab65889df066138700000c52df961f066038600000c5308ab5f066138600000ab6587c1982c019600000c52ad961f06612d600314ab658929f04e08d7d4314ab6587c198599388
  | 7, 0, 14 => 0x314ab6588a9f066138700314ab6587c1983b4e670030bab6587c1984e019700314ab6587c19860138700314ab6587c19840c38700314ab661961f0661387d4314ab6587c1984e0b0800000c52dfab5f066053600314b7ead961f066179700314ab65884df077598700314ab67e961f066138700314ab6587c1984e09c700314ab6587c19840c53700314b7ead961f04e08d700350c52ada31f0661387002efab6587c1984e0197
  | 7, 0, 15 => 0x314ab688961f066138700332c52ad961f066128700000ab6587c1983b419600314ab6588a1f066138700314ab69e961ca6613870035accb14ab6587c198700326c52ad961f0660d9700314ab6587c19840cd9700314bf6ad961f0660b0700345ab6587c1984e019700314ab6587c1982c019700000d42ad7c1984e019600314ab6587c1b466138700314ab6587c19846103700314ab6587c1983648d700314ab68c961f0660ed7
  | 7, 1, 0 => 0x314ab658661384a072700350c52fdab5f066138700314ab6587c1984e0c1700350c52ad7c1984e019700314ab6587c1986313870035cc52ad961f066138700314adaad961f0661387c52ad961f0749984e0b0800314961f0661380e036700000c52d4ab6587c198600314ab6587c1985bd38700314ab6588a99859938700000c52ad9619840c726c52ad961f0661664e0b0800000c52ad7c1984e016600000cf6ad961f0611386
  | 7, 1, 1 => 0x332c52ad961f07299870033dc52ad961f061138700314bf6587c1d266138700314ab6587c1985c4b0700314ab658859984e0ed700314bf6ad961f0660ed700314ab6588f5f066138700314ab6587c1983b4197c52ad961f0729984e053800314ab6587c1984e07d70031bc52ad961f04e08d700000c52ad961f0660b0600328c52ad961f066138700314961f06613823438700314bf6ad961f066122700314ab5f06613814c4c7
  | 7, 1, 2 => 0x314ab5f06613840c53700314ab658919f066138700314ab6587c19864938700314c2ead961f066138700314b7ead961f066128700000c52ad961f06615260033dc52ad961f0660d9700314ab6587c19c66138700314ab6587c1984e0a070035ac52dfab6587c198700332c52ad962167c1987c52ada7a587c1984e0b0800314ab5f06613823453700314bbead961f066138700337c52ad961f066138700314961f06613840c387
  | 7, 1, 3 => 0x314ab6587c1985748d700352c52ad961f066138700000c52ad961f0660ed600332c52ad9ee587c198700314ba6ad961f066138700355c52ad961f04e08d700314ab6587c1984e002700350c52ad7c1985c538700000c52ad961f066122600332ab6587c1984e019700345c52ad961f066138700314ab658729984e0727002ad961f0715984e019700000c52ad961f0660c6600000d4314ab5f066138600314ab6587c19840cfd7
  | 7, 1, 4 => 0x314ab6587c1984e02e700345ab6587c1dd66138700314ab6587c1dd660b0700000c52ad961f066131600314beaad961f066138700314ab677961f066138700314ab658809f066138700314ab690961f066138700332c52ada96587c198700314ab6587c1985c4ed700314ab65883df066138700314ab6587c1984e052700314ab6587c1984e03a700314ab658859984e0727c52ad961f0661383b4b0800350c52adaa9f0661387
  | 7, 1, 5 => 0x2ad961f0661844e019700314ab6587c18459938700314ab6959622f66138700314ab6a5961984e072700000c52ad961f06612f600314b7ead962167c198700314ab6587c19840c8d700350c52ad961f0660d970033dc52587c1984e0387002ad9624a7c1984e019700314ab67b961984e072700314ab683961f066138700348c52ad961f066138700314b7ead961f072998700332c52ad9622a7c198700314ab6587c1984e0cf7
  | 7, 1, 6 => 0x314ab6587c1dd660ed700314ab6587c198598d9700314b7ead9ee587c1987002ad961f06613806413700314b6ead961f066138700314ab68c961f04e08d7002dfab6587c1984e01970033dc52ad7c1984e053700350c52ad7c1dd66138700314ab678961f066138700314ab6587c1d966138700314ab6587c1984e003700314ab6588a9984e072700314ab68a961f0661387c52ad961f0661382c072800314ab661961984e0727
  | 7, 1, 7 => 0x35ad5714ab6587c198700350c52587c1984e038700314ab6587c19860d38700314ab6587c1984e032700314ab6587c198460b0700314b7ead9622a7c198700314b7ead961f066180700314ab5f06613814c4e700332c52ad961f066138700314ab6587c1982c038700314ab6587c1d2660d9700314ab6587c1c566138700000ab6587c13823419600314b7eada96587c198700314ab6587c1984e0e9700314ab6587c1982c0537
  | 7, 1, 8 => 0xd4332c52ad7c198600314ab6587c13823419700314ab69e961f0660d9700314ab658875f066138700350c52ad7c1984e053700332c530bab6587c198700000c52ad961982c072600314ab6587c1984e0ab7c7f14ab6587c1984e0b0800000c7f14ab6587c1986c530bab6587c1984e053800314c26ad961f066138700314ab6587c19852938700332c52efab6587c198700314ab6587c198364b0700314ab6587c1382348b7
  | 7, 1, 9 => 0x314ab69e961f0661157c52ad9622f7c1984e0b0800314bbead961f05e538700314bbead961984e072700350c52ad7c1984e118700314ab6587c1986413870035dc52ad961f066138700314ab6587c1983b453700314ab658929f06613870033dc52ad961f066103700345ccb14ab6587c198700314bf6ad961f04e08d700314961f0661664e038700314ab6587c1a666138700314b92ad961f066138700350c52ad7c1984e0387
  | 7, 1, 10 => 0x314ab6839622f7c138700314b7ead961f066138700314b4ead961f06613870031ac52ad961f066138700314b42ad961f066138700314ab5f0661664e053700314c2ead961984e072700000c52ad9619854872600314ab6587c19861138700314ab6587c198460ed700000c52ad961f070998600350c52ad7c1984e0d9700314961f0749984e038700314ab6587c1984e04a700352ccb14ab6587c198700314ab6587c1983b4387
  | 7, 1, 11 => 0xc52ad961f04e08d600314ab6587c1d066138700000c52ad961f0714d9600314bbedfab6587c198700314ab668961f0660b0700000c52ad961983b472600314acaad7c1984e053700314ab5f0749984e053700000c52ad9e5f066138600314961f0661382c038700345c52ad961984e072700314ab6587c1984e013700000d4314ab5984e072600314b7ead9623d7c198700314ab6587c1983b4d9700314ab658835f0661387
  | 7, 1, 12 => 0xc52ad961f0660fc600000caf14ab6587c198600314ab66c961f0660d9700350c52ad961f066103700000c52c6ab6587c198600314b32ad961f066138700000c52ad9d2587c198600314c2edfab6587c198700314ab5f0661382c053700355ab6587c1984e0197c52ad961f0661794e0b0800314ab6587c1714e08d700314a7a587c1984e038700000c52ad961f078998600314c3ead961f066138700314ab6587c138234877
  | 7, 1, 13 => 0x31bc52ad961f066138700332c52ad961f071598700314ab6587c19859903700000c52ad961f06f998600314ab6587c1984e097700314ab5f67c1984e053700314961f0661383b438700314ab6587c1984e099700314961f47c1984e038700314ab6587c19836472700314ab69e7c1984e053700314bcaad961f066138700000c52ad961f0660e4600345c52dfab6587c198700000d4314b7ead7c198600314ab6587c1984e0677
  | 7, 1, 14 => 0x314ab6587c19840cb0700314ab658715984e072700314ab6587c1984e0d5700314ab62f7c1985c538700000c52ad961f0661256002ada32587c1984e019700314ab6587c1dd4e08d7c52ad961f06613840cc1800314ab6587c1982c08d700314ab5f0661383b4537002ad961f0669984e019700314ab6789624a7c198700314ab6587c1d266103700000d56a5961f06613860033dc52ad961f06612d7c530bab6587c1984e01a8
  | 7, 1, 15 => 0xc52ad961f0661384a0b0800355c52ad961f066138700355c52a5961f066138700314ab69e961f066103700314ab6587c1982c0a37c52ad961f0661382c0a7800000d6b14ab6587c198600332c52ad9624a7c198700314b7ead8f5f066138700314961f0661381c838700314b7ead961f076598700314ab5f0679984e0537c52ad961fd7c1984e0b0800332c52ad961984e07270033ac52ad961f066138700318c52ad961f0661387
  | 7, 2, 0 => 0x314ab6587c1984e06370033fc52ad961f066138700350c52ad7c1984e103700314ab6587c1983b48d7c52fdab68c961f066138800332c52dfab6587c198700314ab6588bdf0660d9700000c52ad909f066138600314ab6587c1985b538700314ab5f0661381c853700314b7ead961f071598700314ab6587c1bb66138700314ab6587c19858538700332c52ad961f066184700353d4314ab5f066138700350c52ad7c1984e08d7
  | 7, 2, 1 => 0x314ab6587c1984e0d0700314ab658661844e072700314ab6587c1984e117700000c52587c19836438600314ab6587c13823438700000ccb14ab6587c08d6002fdab6587c1984e019700314ab6587c1984e092700314ab6587c1984e110700314ab6587c19840ced700314ab69d961f066138700314ab6587c13823453700314ab658869f066138700314aeead961f0660b070032ec52ad961f066138700314ab658929984e0727
  | 7, 2, 2 => 0x314ab6587c1984e0e6700000c52ad7c19836453600314ab6587c1985e4d9700314b7ead9624a7c198700314ab6587c19a66138700314ab6587c1383648d70033dc52ad961f0660b07c52ad961f0729984e0b08d4314ab6588a9f066138800314bdeada965866138700314b7ead961984e0727c52ad9ee587c1984e041800314ab6587c1984e03470031ac52ad961984e072700314ab6587c1384608d700314ab658851f0661387
  | 7, 2, 3 => 0x314ab69a961f066138700314ba6ada96587c138700000ab6587c1984e019600314ab658661381c867700314ab6587c19840c72700314b7ed3ab6587c1987c52ad9622a7c1984e060800314ab6587c1c066138700314b7ead961f066184700314ab658831f066103700000c530b8bdf0661386003149622f7c1984e038700000c52ad9613823472600314b1aad961f0660d97c52ad962167c1984e0b0800314ab68c961f0661387
  | 7, 2, 4 => 0x33dc52ad961f0660ed700000c52ad961f06609c6002ad961f06613806412700000c52dfab6587c08d6c52ada96587c1984e0b0800314ab6587c1984e08b700314ab6587c1984e0cb700314ab62f7c1984e053700355c52ef961f0661387002b0ab6587c1984e0197c52ad9ee587c1984e0b0800350cf714ab5f066138700314c16ad961f066138700314ab6587c1984e07a7002ad961f0661714e019700314ad2ad961f0661387
  | 7, 2, 5 => 0x314ab6587c1984e047700314bcadfab6587c1987d4314bbead961f066138800314bf6ad961f066138700314ab6587c1984e057700314ab6587c1984e019700000c51f06613814c38600314ab6587c1984e00b700314961f0661794e038700314ab687961f0661387c52ad9622a7c1984e0b0800000c52ad961f066180600000c52ada31f05c538600350c52ad961f0660b0700314c3edfab6587c1987c52ad961f0661382c09c8
  | 7, 2, 6 => 0x314ab6587c15d4e08d700000c52ad961f0660c1600350c52ad961f0660ed700314ab6588bdf066103700314bf6ad9619859938700314ab6587c1d2660b0700314ab6587c1984a0d970033fccb14ab6587c198700314ab6587c1d1661387002ad961f0775984e019700314ab6587c198598b0700314ab5f0661794e053700345c52ad961f063138700355ccb14ab6587c198700314961f0661424e038700314ab6587c1c8661387
  | 7, 2, 7 => 0x314ab6aa961f066138700000c52587c19840c38600314ac2ad961f066138700314ab6587c1984e134700314ab6587c1984e05f700314b9aad961f066138700314ab6587c1985c538700350c52ad7c19859938700000c52ad96216660ed600000c52ad9623d7c198600350c52ad961f066131700314ab6587c1984e087700000c52ad961f066138600000ca314ab6587c198600314bf6ad961d266138700355c52ad961984e0727
  | 7, 2, 8 => 0x314ab6587c1985e5037c530bab6587c1984e0b080033dab6587c198611387c52ad961f0661382c0a0800314ab6587c13840c8d700355c52dfab6587c198700314ab6587c1ca660d9700000c52ad961f0660a0600314ab6587c1984e030700332c52ada32587c198700350c52ad7c1d266138700314ab69e961f0660b0700314ab6587c198598ed7c52efab6587c1984e0b0800314ab6587c1984e012700314ab6a4961f0661387
  | 7, 2, 9 => 0x2ad961f0661380e019700000ccaad961f0660196d1714ab6587c1984e0b0800314ab658945f066138700314ab6587c198364d2700314ab658859f0660d970032bc52ad961f066103700350c52ad7c1984e0b0700314961f0661384a038700314bf6ada7a5866138700314ab658941f0661387002ad961f06613814c19700314ab6587c1d2660ed700000c52ad7c19840c53600314ab699961f066138700314ab6587c198591387
  | 7, 2, 10 => 0x314ab67b961f0660d9700314ab6587c1dd66138700000c52ad961f06602e600000c52ada79ca66138600350c52ada79f06613870031497a587c1984e0387002ad961f06613836419700314c46ad961f066138700314ab5f0661384a053700000c52ad9620f7c198600314ab68c961984e072700314c02ad961f066138700314ab6587c1983b4b07002ad961f06613846019700314ab6587c19840ce4700345c52ad9622a661387
  | 7, 2, 11 => 0x332c52fdab6587c198700314ab6587c1984e03e700314bd6ad961f066138700314ab67f961f066138700332c52ad961f066019700314961f0729984e038700314ab6587c1985dd38700314ad2ad961984e072700314ab6a5961f0660d9700332c52ad961f06600b700000ab658661381c819600000c52ad961e566138600314ab69e961f0660ed700350ab658929f066138700000c52ad961f0660cf600314ab68b961f0661387
  | 7, 2, 12 => 0x314ab5f0729984e053700314ab6587c19862538700314ab6587c1982c07270033dc52ad961f04e08d700314ab658821f066138700314ab6587759859938700314962167c1984e038700314ab6587c1983b4c6700350c52ad7c1984e0ed700354d4314ab5f066138700314ab62f7c1984e103700314bf6ad919f066138700314ab65885df066138700314ab6588a9f0660d9700314b7eada32587c198700317c52587c1984e0387
  | 7, 2, 13 => 0xc52ad961f0715984e0b08d4314ab6587c19861138800314ab6587c1984a103700314ab6587c1a166138700314ab6587c1984e0537003149ee587c1984e038700314ab6587c19840d00700314ab6167c1984e053700314bf6ad961984e072700314ab658661381c8197d4314ab6587c19864138800000c52ad8f5f066138600000b7ead961f066019600350c52ad7c1984e131700000c52ad9e2587c198600000c52ad961f0765986
  | 7, 2, 14 => 0x314b7ead961f066019700314ab67b7c1984e0537003149622a7c1984e038700350c52ad7c1984e072700332c52ad961f066171700314ab6587c1984e118700314ab6a2961f066138700000c52fa961f066138600000c52ad919f0661386ccb14ab6587c1984e0b0800314ab6587c1984e025700314ab6587c1984e038700000ccb14ab6587c198600314a96587c1984e0387c52ad961f0661714e053800314ab6587c198548727
  | 7, 2, 15 => 0xc52ad961f0699984e0b0800314ab6587c1ca66103700314ab658661714e072700314ab62a7c1984e053700314bbead961f0660d9700314ab6587c1984e115700000c52ad961984e072600314ab671961f0661387c52ad961f0661382c0ab800350c52ad961f04e08d70031fc52ad961f0660b0700314ab6a57c1984e053700314ab6587c1983b472700314bf6dfab6587c198700000c52ad961f06614a600314ab6587c1984e0d97
  | 7, 3, 0 => 0x332c52ad961f0775987c52dfab6587c1984e0b0800314ab6587c1980e02e700000c52dfab6587c198600000c52d0ab6587c1986c52ad961f0661844e0b08002ad961f06613823419700000d26ad961f066138600345c52ad961f0660d9700000d4314ab5f0660d9600314ab6587c1664e08d700341c52ad961f066138700314ab658859f066103700314ab6588bdf0660b0700314c2ead961f0660d97c52ad9624a7c1984e0b08
  | 7, 3, 1 => 0x314ab6587c1382c08d700314ab6587c1c366138700314ab6587c198364cf700314ab668961f066138700314ab67b961f066103700314ab6588a19861138700355d42ad961f066138700314ab658809f0660d9700314ab6587c1c666138700000c52ad7c1984e0036002ad961f06613840c19700314bea587c1dd66138700314b7ead961f066171700314ab658845f066138700000c52587c1982c038600314ab6587c1d24e08d7
  | 7, 3, 2 => 0x314ab68c961f066110700314c2e587c1984e038700314ab6588a9f066103700332c52ad961f066189700314ab6588bdf0660ed700314961f0671984e038700314ab6587c1984e0fd700349c52ad961f066138700314ab658775984e072700314ab658885f066138700000c52ccab6587c198600000c52ad7c1982c053600314ab6587c1985e4b0700314bbe587c1984e038700314ab6a5961f066103700350c52ad8bdf0661387
  | 7, 3, 3 => 0x314ab6587c19857538700314ab6587c1984e04c700314c2ead7c1984e053700000c52587c1983b438600332c52ad961f066053700314bbead961f06611e700000c52ef961f05e538600314c02dfab6587c198700345c52587c1984e038700314bbead7c1984e053700000d43147c1984e038600314b9ead961f066138700314ab6587c1984e01a700314ab69e961f04e08d700314ab6587c1984e006700314ab6587c1984e11e7
  | 7, 3, 4 => 0x314ab6587c1c5660d9700314ab6587c1985e4ed70033dab6587c1984e019700314ab6587c13823485700314ab6587c13823489700314ab6587c19852853700314ab6587c1383b48d700314961f0661380e02e700332c52ad961f066118700345c52ad7c1984e053700314bb2ad961f066138700314ab6587c1984e036700350c52ad7c1985e538700332c52ad961f066038700314b7ead961f0775987002ad961f066138064167
  | 7, 3, 5 => 0x326c52ad961f066138700314ab658661381c838700000ccb14ab65866072600314ab6587c1984e103700314c22ad961f066138700314ab6587c1983b4e4700314ab658685984e072700314ab658661381c8537d5714ab6587c19859938800314ab6587c19840cc1700314ab5f06613814c527002ad961f06613d4e019700353c52ad961f066138700332c52ad961f0660d9700314ab6587c1984e08d700000c52ad7c1983b4536
  | 7, 3, 6 => 0x314ab658929f0660d9700314b7ead961f066053700314ab6587c13823472700314ab6587c1984a0b07d5714ab6587c1984e0b08002ad961f06613806417700314ab67b7c1984e103700314ab6587c1984e0a3700314ab6586613836472700314ab6587c1982c0a7700314bbead961f066103700314ab658815f066138700314ab65893df066138700000c52dfab63d7c198600314ab6586613846072700314ab6587f5f0660b07
  | 7, 3, 7 => 0x355c52fd961f066138700000c52ad962277c138600314aeead961f066138700314ab6587c198610d9700332c52587c1984e038700314b7ead961f066118700345c52ad961f066103700314961f0715984e038700350ab6587c1984e019700314bbeada32587c138700000d4314ab5f066103600314ab6587c1984e095700314b7ead961f066025700314b7ead961f066038700314c22ada95f066138700314c2ead961f0661037
  | 7, 3, 8 => 0x33dc52ad961f0661387002ad961f0661664e019700314ab6587c1ca660b0700314ab68b7c19861138700314ab6587c1985c4d0700332c52ad7c1984e053700000c52dfab65866072600350c52ad7c1984e128700314ab65884df066138700314ab5f0715984e053700000c52ad961f0660d0600314ab6587c1984e016700000c52ad961f066110600314b7ead961f0660d9700314961f0661380e032700314ab6587c1c1661387
  | 7, 3, 9 => 0x314961f0661844e038700314ab6587c1984e12d700000c52ad9622a59938600314ab6587c13823482700314ab6587c1984e06c7002ad961f0749984e019700314ab5f06614a4e0537003149624a7c1984e038700314ab658859f0660b07c52ada32587c1984e0b08d4314bf6ad961f066138800314ab6587c1984e01f700314ab6587c1984f538700347c52ad961f066138700314ab6587c1984a0ed700000c52ad961f03648d6
  | 7, 3, 10 => 0xc52ad961f063138600000c52ad961f0660cb600314ab6749622f7c198700314b7e587c1984e118700314ab65889df077538700314ab6587c1984e017700314ab67b961f0660b0700350c52ad7c1ca66138700314b7e587c1984e038700314ab6588bdf04e08d700314ab64a7c1984e053700000c52ada565866138600000c6314ab5f0661386002ad961f0661382c019700314ab6587c1984e04e700314b52ada96587c1987
  | 7, 3, 11 => 0x314ab670961f0660ed700314ab658949f0661387c52ad961f06613840c538002ada7a587c1984e019700314ab6587c1982c09c700350c52ad859f066138700314ab5f0661844e053700314ab6587c1984e0bb700314ab6587c1ca660ed700314ab6587c1984e007700000ab6587c19806412600314ab6a8961f066138700314ab6a5961f0660b0700332c52ad961f06608d700332ab6587c1984e128700314ab5f06613814c4a7
  | 7, 3, 12 => 0x314ab6587c198364d570033dc52ad961e5661387c52ad961f0661382c019800332c52ad9624f7c198700000c52f7ab65866138600314ab6587c1b1660ed700314ab658859f0660ed700000c52ad961f06600b600332c52ad961f066103700314ab6588a9f0660b0700314ab6587c1984e0b6700314b7ead7c1984e053700314ab6587c1bc66138700350c52ad961f066138700000c52587c13823438600314ab6587c1c5661037
  | 7, 3, 13 => 0x314ab6586613840c72700314ab67b961f0660ed700314ab6587c19806412700314ab6587c19859938700350c52ada95f066138700350c52ad7c1e866138700314ab6587c1984e0607002ad961f0661383b419700000c52ada75f066138600000c52ad7c13823453600350c52ad9edf066138700314ab6587c1794e08d700314ab65866138234727002ad961f27c1984e019700314ab6587c1984e0417c52fdab6587c1984e0b08
  | 7, 3, 14 => 0x314ab6587c19858938700314ab6587c19861103700314ab6588a9f0660ed700314b7ead961f06608d700000c52ad961f05748d600000c52e9ab6587c138600314ab658891f066138700314acaad961f066138700314b52ad961f066138700314ab6587c1d266138700314ab658929f066103700350c52ad8a9f066138700314ab6a5961f0660ed700355c52ad961f0660d9700314ab6587c1dc66138700314ab65888df0661387
  | 7, 3, 15 => 0x314ab69e961f066138700314bbead961f0660b0700000c52ad961f066012600000c52ada0e587c138600347ccb14ab6587c198700314ab6587c198364d070033dccb14ab6587c1987002ad961f0661381c819700314ab6587c1e5661387c52ad961f0661714e0b0800314b7ead961f066103700314b42ad961f066103700314ab69e7c1ca66138700314ab6587c1984e0b0700314ab68c7c1985c538700314ab6587c1be661797
  | 7, 4, 0 => 0x314ab6797c1984e128700314ab65883df074998700314ab68c961f0660d9700000d4314ab5f0660b0600314ab6587c19860938700318c52ad7c1984e053700314ab6587c198598cf700355c52587c1984e038700314ab6587d9f066138700314ab6587c19854938700314c2ead961f0660b0700314ab69d7c1dd66138700314bd2ad961f066138700314ab6587c1982c0a0700000c52ad961f040c8d600000c52ad96228661386
  | 7, 4, 1 => 0x314ab6587c1984e085700314ab6587c1984e089700314ab658661381c86c700355c52ad7c1984e053700345c52fdab65866138700314ab6587c1984e0ed700354c52ad961f066138700314ab6587c1384a08d700328c52ad961f0660ed700314ab6587c9f066138700314ab6587d1f066138700314ab6587c1984e12270033dc52ad961984e072700314bb2587c19861138700314ab6587c1984e0c6700345c52ad961f0660b07
  | 7, 4, 2 => 0x314c2ead961f0660ed700350d1714ab5f066138700314ab658849f066138700314961f0661380e03470033dc52dfab6587c198700314ab6587c19e66138700314ab6587c198364cb700314bbead961f0660ed700350c530bab5f066138700000c52fd961d266138600350ccb14ab6587c1987c52ad961f0775984e0b0800314ab6587c1984e1317d4314ab6587c1984e053800000ab6587c19836419600350c52efab5f0661387
  | 7, 4, 3 => 0x332c52ad961f066166700314ab6587c19836419700350c52ad961984e072700314ab691961f066138700314ab6587c1ca4e08d700314a32587c1984e038700314ab658831f066138700345c52ad961f0660ed700352d4314ab5f0661387002ad9622f7c1984e019700314ab6587c1984e12f700000d4314ab5f0660ed600000c52ad8bdf066103600314ab6587c1984e06a70035bc52ad961f066138700314ab66c961f0661387
  | 7, 4, 4 => 0x355c52ad961f066103700314ab6587c1983b4cf700314ab6587c1ca660e4700314ab68c7c1984e053700000961f0661380e019600332c52ad961f074998700314ab658859f04e08d700314ab6587c1984e01c700314ab664961f04e08d70000000314ab63d7c198500314ab6587e5f04e08d700314ab679961f066138700000d4314ab5f066131600314bf6ad961f0660d9700314ab6587c1984e072700000c52ad961f0661896
  | 7, 4, 5 => 0x314ab6587c1bb66103700000c52ad961f066025600345c52ad961f06612f700314ab658661664e0727c52ad961f0715984e07d800314ab6587c1c5660b0700000d16ad961dd661386c52ad961f0661382c0538
  | 8, 0, 0 => 0x350c52ad7c1984e1b14c2ead961f0661387c52efab6587c1984e1c00c52ad961f0660b06c52ad9622a7c1984e1f14ab6a5961f0661387c52ad9ee587c1984e1f14ab658859f0661387c52ad961f0729984e1f14ab6587c1984e128700314ab6587c19840d800c52ad7c1984e0536c52ad961f0661794e1c00c52587c1984e0386c52ad9622f7c1984e1c00c52ad961f0660d96
  | 8, 0, 1 => 0xc52ad961f0775984e1f14ab6587c1985c538700314ab6587c1984e1b14bf6ad961f0661387c52ad961f066138065c00ab6587c1984e0196c52ada32587c1984e1f55c52ad961f066138700314ab6587c138235b14b7ead961f0661387c52ad961f0661844e1f14ab658929f0661387ccb14ab6587c1984e1f14ab6587c1c566138700314ab6587c1983b5b45c52ad961f0661387
  | 8, 0, 2 => 0xc52ad961f0661383b5f14ab69e961f0661387c52ad961f0661382c1f14ab6587c1d2661387c52ad961f0661664e1f50c52ad961f0661387cf714ab6587c1984e1f14ab6587c1984e1037c52ad961f066138235c00c52dfab6587c198600314ab658661381c9b14ab6587c1984e0d97c52ad961f066138461f14ab6587c1984e038700332c52ad961f0661b14ab6587c1984e0537
  | 8, 0, 3 => 0x314ab6587c1984e0727
  | 9, 0, 0 => 0xc52ad961f0661386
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
  | 0, 0 => 0xfc0f1f060c00003ff00fe03000ffffffffff000ffffe31bff000ffff0001ff0000000ffffff00000001ce5ca0000000e31a35
  | 0, 1 => 0x38000e1c2000fc7fff1e3d0001fffe3fe37000ffffe31bff0001c73e31a350000000e31a000001c00e300340000070e01831
  | 0, 2 => 0xffff0000000000000fffe0000000001ce400000fc00ff01fc00003f0e0f9f3000e38c1ce5ca00000001ce400000e0001c01c8
  | 0, 3 => 0xfff00001f060cfff03ff00fe03fff0000fffffffff000000fe0303fffff0001ff03f00000001ff000ffffffffff000ffff1ce5ca
  | 0, 4 => 0x1c71c73e31a351c7ffffe31bff1c70000e31a351c00000e31a000000000e300340000000e01831ffffc0f1f060cfff0000ffffff
  | 0, 5 => 0xe38e38c1ce5cae3800001ce5cae0000001ce40000000001c01c8000000000e1c2fff0000ff1e3dfff0000e3fe371ff0000e31bff
  | 0, 6 => 0xfff00001ce5cafff0000000000fc00000fffe00fc00000fffe00000fc00ff01fc0000000ff01fc00003f0e0f9f30000000e0f9f3
  | 0, 7 => 0x3fffff0001ff03ffc0f00000cfff03ff00fe0303fffff0001ff03f03ff000003ffffffffffffffffffff000000fff0000ffffff
  | 0, 8 => 0x38e38c0001ca03ffc7f00003d03f1fff0000371c71c73e31a350071c73e31a35007ffff0001ff0071c73000035ffffc0f1f060c
  | 0, 9 => 0x38ffff0001ca000ffff000000000fc00ff01fc000fc000001fc00003f0e0f9f300003f00001f3e38e38c1ce5ca038e38c1ce5ca
  | 0, 10 => 0x3fffffffffff03f0000fffe0003fffffe31bff03fffffe31bff03fffff0001ff03f0000000000000ffff0001fc000ffff0001f3
  | 0, 11 => 0xffffffffffffffff0000000000fc0fffffffe00fffffffff1ffffffffffe3ffff1ffffffe31bfffffffff1f07fffffffff00ffff
  | 0, 12 => 0xe38038c00e4021c71c73001a351c70073e31a351c71c73e31a351c70073001a01ffffc0f1f060cfff03ff00fe03fff000f000600
  | 0, 13 => 0xffff00000000003ff000000fc00000fffe00fc0000000fe0000003f0e0f9f300003f000f803e38038c1ce5cae38e38c1ce5ca
  | 0, 14 => 0xfffffffffffffffffc00ff01fcfff1fffe3fe37fffffff1ffe0ffff03ffe3fe37fff03ff00fe03fff03f000f803fff0000000000
  | 0, 15 => 0x1c71c03e31a351c71c73e31a351c71c03030204fffffff00fffffc0fc0000fffcfff03ffffffff00003ffff01fcfff03ffe3fe37
  | 1, 0 => 0xfc000001f0600000fc00ff01fc000fc001f000ce38e00c1ce5cae38e38c1ce5cae38e00c1c04081c71c73031a051c71c73030235
  | 1, 1 => 0xfffffff1ffe0fffffc0fff1e3dffffc0f1f060cffffc001f000cfff0000000000000ffff000000000fc0f000000fc00000fffe00
  | 1, 2 => 0xfffffff1f07fffc003f01f07f3ffffc0fffffff000fc0fe0f9f3ffffc0fff1e3dffffffffffffffff03f0e0f9f3ffffc7fff1e3d
  | 1, 3 => 0xe3000000003f0e0f83300003f0e019f30000070e018310000000e018000000000e00030fffffff1ffe0f000fff01ff80f
  | 1, 4 => 0x1c730000001c01c00e31a341c00070e31a311c00000fffe001c00000e31a000001c70e31835000fc00e301fc0001c00e30034
  | 1, 5 => 0x1c71c730000001c70000e31a001c71c00e300341c70070e018311c700000000001c01c73e31a000001c73e300340001c73e01831
  | 1, 6 => 0x1ff1c73e31bff1c7ffffffffff1c7e38c1ce5ca1c7fc7fff1e3d1c71fffe3fe371c7ffffe31bff1c71c73ffffff1c71c73e31a35
  | 1, 7 => 0x1ff00000000001f8e38ce31bca1fffc7fe31a3d1ff1fffe31a37fff1c73ffffffe381c731ce5cafff1c73ff1e3dfff1c73e3fe37
  | 1, 8 => 0xfffffffe3fffffff1fffe3fe37fc00000e3fe00e381f8ce3e436fff1c7fe31e351ffffffffffff1ffffffe31bff1ff0000e31a00
  | 1, 9 => 0x1c00000000000000ffffffffffe3ffffffffff1fffffffc7fff1e3dfc00000ff1e00000fc00ff003ce38e07cfc1c39
  | 1, 10 => 0xe00000000000001c00000000000000000038000e00000003800001c00000380000000000000000e1c0000000000e000
  | 1, 11 => 0xe38038c00e5c203fffff00e1ff00003f000e1f3038e38c00e1cae3803801ce5ca000e38c1ce5ca000038000e1c2000038000e000
  | 1, 12 => 0xe0000001c0000e00000000000000001c01c000000001c00001c71f8303e3c6fff03ff00ffc300003f000f9f300003f000f9c3
  | 1, 13 => 0xe38e0001ce5ca000e38c1ce5ca000e0001c01c8000e0001c000000000001c000000000000001c00000000000000000e0001c0000
  | 1, 14 => 0xe0001ce1c800003801ce1c200000001ce0001c7e0731c1bc9e38e00c1c05c803fffff1c01ff000fc001c01fc038e38c1c01ca
  | 1, 15 => 0x1c0000000000000e0000000000000000000e3801ce1ca000e0001c01c8000038000e1c2000e3801c01c8000e38000e1c2
  | 2, 0 => 0xe3800001ce5cae000000fffe00e0000001ce400e00e38c1ce5cae0000001ce400e0000001c0000e00000000e000e000000000000
  | 2, 1 => 0xe0000001ce400e00038000e1c2e0003801ce400000038000e1c2e0000001ce5c0e071c731ce435e38e00c1ce408e38038c1ce402
  | 2, 2 => 0xe00e3801ce5cae00e0001ce5c8e0000001ce400e00e0001c01c8e00e0001ce400000e0001c01c8e0003801ce5c2
  | 2, 3 => 0xe38c1c0000000e38c00e1c2000038000e1c2000e38c00e000000e38c0001c01c7e38ce31a35000e38c1ce5ca000e38c000000
  | 2, 4 => 0xe00e38c1ce5c8e00e38c1ce5c2e00e38c1ce400e0000001ce400000e38c1ce1ca000e38c1c01c800000001c0000000e0001c01c8
  | 2, 5 => 0xe38e0001c01c8e3800001c0000e38038000e1c2e38000000e000e3800000001c0e381c73e31a35e3800001ce5cae380000000000
  | 2, 6 => 0xe38e38c1ce400e38e38c1c01c8e38e38c00e1c2e38e38c000000e38e0001ce5c8e3803801ce5c2e3800001ce400e38e3801ce1ca
  | 2, 7 => 0xfffe38c1cffcbe3fe38c1ce5ffe38ffffffffffe38ffff1ce5cae38ff8f1fe7cee38e3ff1cffcbe38ffff1ce5ffe38e38c1ce5ca
  | 2, 8 => 0xe38ffff1ce5cae38ff8c1ce5fee38e3fc1ce5fbe3fff8f1ce5cee3fe3ff1ce5cbfffe38cfffffffffe38c1ce5cafffe38c1fe7ce
  | 2, 9 => 0xff8e38c1cffcafff03ff1cfe03fc000001cfe00e38e3fc1cfdcbfffe38f1ce7cae3fffff1ce5ffe3fe38c1ce5cae3fffff0001ff
  | 2, 10 => 0xe38ff8c1fe5ceffffc0f1f07cc000fc001f01fc000fc001f01ccfffffff1cfffffffe3ff1cffcbfffe38c1ce5cae38e3ff1ce5ca
  | 2, 11 => 0xfc000001ffe00fffffff1fe7fffffff8f1fe7cefffe38c1ce5cae38ff8f1ce5caff8e38c1fe7caffffc0f1fe60cfc000001fe600
  | 2, 12 => 0xe0f9f30000000e001f000000000001c0000000000000000000000001c000000000000000000000e00000fffffff1fffcf
  | 2, 13 => 0xe00000000000000000000380e0e1f2000038000e1c2000038000e1c2fff000fe007f00000000ff01fc
  | 2, 14 => 0xe0f9f00000380e0f9c2000038000e1c2000038000e1c203ffc0fe0f80c0000000fffe000000000e0f800000000000e000
  | 2, 15 => 0x3f000e000000038000e1c200003f000e00000003f00001c000003f0e01831fff03f01f060c00003f00000000000000000000
  | 3, 0 => 0x1c00000070e01831000fc0f1f060c000000000000000003f0e0f80000003f0e001f000003f000f9c300003f000e1c2
  | 3, 1 => 0xe0000000380e0e1f2000038000e1c20000000e001f000000000001c000003f000e1f3000038000e1c2000000000e000
  | 3, 2 => 0x3f0e0f80000003f0e001f000003f000e1c200003f000e00000003f00001c000003f00000000000000e0f9f00000000e0f800
  | 3, 3 => 0x3ffe0f9f303fffffe0f9ff03fffff0001fffff03f0fffffffff0000ffffff000ffffffffff00003ffe0fff300003f0e0f9f3
  | 3, 4 => 0x1ffffffe3fbff1c71ff3e3fbf71c71c73e31a351c71ff3e31a351c71c73e3fa351c71c73e31bf5fff03ffe0fff3fff03ff00fe03
  | 3, 5 => 0xe0001c01c8000e3f01c01c8e38e38cfce5fae38e38c1ce5cae38e38c1ce5ca000e000fc01f8000e0001c01c8000e0001c01c8
  | 3, 6 => 0xe38e38cfcfdcae38e38c1ce5cae38e38c1ce5cae000000fcfc00e0000001ce400e0000001ce400000e3f0fcf9fb00003f0e0f9f3
  | 3, 7 => 0x3f0e0f9f3e38e3fc1ce5cae38e38c1ce5ca000e3fc000000e0003f0fcfdf3e0000001ce40000003f0e0f9f3e0003f01ce400
  | 3, 8 => 0x1c00000000000000000e38e3fcfcfdfbe38e3fc1ce5cae3803f0e0f9f3e38e38c1ce5cae380000000000000e3fce0f9f3
  | 3, 9 => 0xe000ff01c8000e0001c01c8000e0001c01c803f03ffff00030000000fffe000000000ff000000000001c00000000000000000
  | 3, 10 => 0xe0001c01c8000fc001c0000000fc000001c0000fc00e30034ffffc0000fe03000fc0000000000000000000000000000ff01f0
  | 3, 11 => 0x1c00e3003400003ff00fe030000000000000000fc00ff0000000fc00e001f0000fc001f01cc000fc001c01c8000fc001c0000
  | 3, 12 => 0xe000fc01f8000e0001c01c80000000e001f000000000001c0000fc001c01fc000e0001c01c800000001c000000000000001c0
  | 3, 13 => 0xfc00ff0000000fc00e001f0000fc001c01c8000fc001c0000000fc000001c0000fc000000000000000ff01f00000000ff0000
  | 3, 14 => 0xfc0fff01fc03fffffff01ff03fffff0001ffffffc00fffffffff0000ffffff000ffffffffff000fc0fff07fc000fc00ff01fc
  | 3, 15 => 0xff8000e1c21ffffffff1bff1c7fc73ff1bfd1c71c73e31a351c7fc73e31a351c71c73ff1a35ffffc0fff07fcffffc0f1f060c
  | 4, 0 => 0xe38e38c1ce5cae38e38c1ce5cae000000ffe400e0000001ce400e0000001ce400000ff80ffe1fe000fc00ff01fc000038000e1c2
  | 4, 1 => 0xe38ff8c1ce5cae38e38c1ce5ca000ff8c000000e00fc00ffe5fce0000001ce400000fc00ff01fce00fc001ce400e38e38cffe5ca
  | 4, 2 => 0xfff800e38ff8cffe5fee38ff8c1ce5cae38fc00ff01fce38e38c1ce5cae380000000000000ff8cff01fc000fc00ff01fc
  | 4, 3 => 0xfff01ce1ca000fff0000000000fc00fff9fc000fc00ff01fc000fc00ff01fc00003f0fff9f300003f0e0f9f300003f0e0f9f3
  | 4, 4 => 0x3f0e0f9f30000000e001f0000e3801ce1ca0000000000000000fff0ff01fc000fc00ff01fc000fff0e0f9f300003f0e0f9f3
  | 4, 5 => 0xe38fffcfffdffe38e38c1ce5cae38fffc1ce5ca000fff0fff9ff0000000fff800000fc00ff01fc
  | 4, 6 => 0x1c0000000000000e00000000000000001c00000e31a0003f00000001ff000ffffffffff0000000fffe0000000001ce400
  | 4, 7 => 0xfc000001fe600fc000001cfe00e0000001ce400e0000001c0000e00000000e000e0000001ce400e00000000000000000001ce000
  | 4, 8 => 0xe0000001ce4000000000ff000000000001c0000e000000fcfc00e0000001ce4000000000e0f800000000000e0000000000e00000
  | 4, 9 => 0xfc000001ce400fc000001c0000fc0000000e000fc00000e31a00fc0ffff0001fffc000000000000000000fff800e000000ffe400
  | 4, 10 => 0xfc00000ff0000fc00000e0f800fc000001ce400fc000001c0000fc0000000e000fc00000000000fc00000ff0000fc00000e0f800
  | 4, 11 => 0xfff03ff00fe03fff0000fffffffff0000fffe00fc70000fffe35fff0000fffe0cfff0000fffe03fc0fffffffffffc00000fffe00
  | 4, 12 => 0xfc70000fffe00fc71c73e31a351c71c73e31a35ffffc0ffffe0cfff0000fffe00ffffc0f1f060cfff03fffffe03fff0000fffe00
  | 4, 13 => 0xfc00000fffe00fc0e0001c01c8000e0001c01c8fc00380ffffc2fc00000fffe00fc0038000e1c2000038000e1c2fc71c73fffe35
  | 4, 14 => 0xff80000000000fc0e38cfffe00fc00000fffe00e38e38c1ce5cae3800001ce400e38e38c1ce5ca000e38c000000fc0e000ffffc8
  | 4, 15 => 0x3f0000000fc00000fffff0fc00000fffe00fc00000fffe00ff8e38cffffcaff8e38c1ce5caff80000fffe00ff8e38c1ce5ca
  | 5, 0 => 0xfc003f0fffe00fc00000fffe00e0003f0fcfdf3e0000001ce40000003f0e0f9f300003f0e0f9f3e0003f01ce5c2e0000001ce400
  | 5, 1 => 0xff80000fffe00ff8e38c1ce5cae38e3fc1ce5cafc003f0fffff3fc00000fffe00fc003f0e0f9f3fc003801ce5c2fc00000000000
  | 5, 2 => 0xe00fc00ffe5fce0000001ce400000fc00ff01fc000fc00ff01fce00fc001ce5c8e0000001ce400000fc00000000ff8e3fcfffffb
  | 5, 3 => 0xe38ff8c1ce5cafc0fc00fffffcfc00000fffe00fc0fc00ff01fcfc0e0001ce5c8fc00000000000fc0fc00fffe00fc00000fffe00
  | 5, 4 => 0xe38c0000000000000ffffff0000000000000fc0fff0fffffffc00000fffe00ff8ff8cfffffeff80000fffe00ff8e38c1ce5ca
  | 5, 5 => 0xffff1ce5ca000ffffe31a35000ffff000000000fc0000000000003f00000000000000000000000fc0000000000003f0000000
  | 5, 6 => 0xffffe01831fffffff1f060cffffc0f1f060cfffffff00fe03fff03ff00fe0303fffff0001ff03fffff0001ff000ffffffffff
  | 5, 7 => 0xffff000000fffffffff1e3dfffffffe3fe371ffffffe31bff1c7ffffe31a351c71c73e31a351c0ffffe31a00000ffffe30034
  | 5, 8 => 0xffff1c0000000ffff00e1c2000ffff00e000000ffff000000000000000e000000038000e1c2000ffff00e000000ffff0001c0
  | 5, 9 => 0xe0000001ce400e0000001ce400000ffff1ce1ca000ffff1c01c8000ffff1c0000000ffff00000000000001c0000000e0001c01c8
  | 5, 10 => 0xe38fc001c01c8e38e3fc1ce5cae3803f000e1c2e38e38c1ce5cae380000000000e00ffff1ce5c8e00ffff1ce5c2e00ffff1ce400
  | 5, 11 => 0xe38ffff1ce5cae38ffff1ce400e38ffff1c01c8e38ffff00e1c2e38ffff000000e38e38c1ce5cae3800001ce400e38ff8c1ce5ca
  | 5, 12 => 0xffffe0f800000ffff000000000ffffe001f0000ffff000000fffffff1fe7cefffffff1cffcbe3fffff1ce5ff
  | 5, 13 => 0xffffe0f9f3000ffffe0f800000ffff00e1c2000ffff00000000003f0e0f9f30000000e0f80000003f0e0f9f3000e38c00e1c2
  | 5, 14 => 0xfc00ff01fc000e38c1c01c80000000000000000ffffff0000000ffff000000e38fffffcfdfbe38ffff1ce5cae38e38c1ce5ca
  | 5, 15 => 0xe38ffff1ce5cae38e38c1ce5ca000ffffff01fc000ffffff0000000ffff1c01c8000ffff000000000fc00ff01fc0000000ff0000
  | 6, 0 => 0xfc0e38c1ce400fc00000000000000fffffff9ff000ffff000000000fc00ff01fc00003f0e0f9f30000000000000e38ffffffe5fe
  | 6, 1 => 0xff8ffffffffcaff8ffff1ce5caff80000fffe00ff8e38c1ce5cafc0fffffffe00fc0ffff1ce400fc0ffff000000fc00000fffe00
  | 6, 2 => 0xfff0000fffffffff00001ce5cafff0000e31a35fff0000000000fc0fffffffffcfc00000fffe00fc0fffffffff3fc00000fffe00
  | 6, 3 => 0xfff1c73e31a35fff0000e31a00fff1c00e30034fff0070e01831ffffc0f1f060cfff03ff00fe03fffffffe31bfffffffff0001ff
  | 6, 4 => 0xfff00001c0000fff038000e1c2fff000000e000fff00000001c0fff0000000000ffffc7fff1e3dfff1fffe3fe37fffffffe31bff
  | 6, 5 => 0xfffe38c00e1c2fffe38c000000fffe0001ce5c8fff03801ce5c2fff00001ce400fff0000000000fffe3801ce1cafffe0001c01c8
  | 6, 6 => 0xfff0000e001f0fff0000000000fffff8f1fe7cefffe3ff1cffcbfffffff1ce5fffffe38c1ce5cafffe38c1ce400fffe38c1c01c8
  | 6, 7 => 0xfffe3fcfcfdfbfffe3fc1ce5cafff03f0e0f9f3fff03f000e1c2fff03f000e000fff03f0000000fff0000e0f800fff0000000000
  | 6, 8 => 0xfffff8cffe5fefffff8c1ce5caffffc00ff01fcffffc001c01c8ffffc001c0000ffffc00000000fff0000ff0000fff0000000000
  | 6, 9 => 0xfff0000ff0000fff0000e0f800fff00001ce400fff00001c0000fff000000e000fff0000000000fff0000000000ffffff0fff9ff
  | 6, 10 => 0xfffffff00e1c2fffffffe31a35fffffff000000ffffc00fffffcfff03f0fffff3fffe38cffffcafffe38c1ce5cafff0000fffe00
  | 6, 11 => 0xffffffffffe00fffffffff01fcfffffffe0f9f3fffffff1ce5cafffffff1ce400fffffff1c01c8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x48050906000000125004e0000024902420d000024900000900002490000090000000024204000000002420400000000000000
  | 0, 1 => 0x21802460c00004c35490e100000d35414e100002cb1410a900000c31410a100000821410a000000c104100100000430400810
  | 0, 2 => 0x6db5494e9000049256d6e4000049256d6e400006c906d20d000025b06468d000061842c64c000041042c644000060802c20c0
  | 0, 3 => 0x492000012000c249012500de03249000024b043249000000900301b24900001bf01b000000012f0006db56d6ed00006db56d6ed0
  | 0, 4 => 0xc30c31c31a350c324908210b50c300008210250c000008210000820000820024041000080102149248051b060c492000036204c
  | 0, 5 => 0x61861843ce5ca618000034a14a600000034a0404100000342148208000024a1424d3000092102d2cb00008290270db000082112f
  | 0, 6 => 0x6db0000b6b16f6db000092912f6c04925fffe406c00000b6b0404926c90ff21fc4920000b6216c24925b0e4f9f32490000a4b163
  | 0, 7 => 0x36b49a00009c036900a00000c26d024a00900302d26da00009302d024a0000036db6db5ffffff6db6db5dbdfbf6db0000b6b16f
  | 0, 8 => 0x38a28800018a037945a00003d02f165a0000370c714528210350071c73410a3500734d20000b500714520000354b6900a12000c
  | 0, 9 => 0x3cb6da00019a024b6da000090492b490b621fc012b4900001bc24926d0a4b1f300926d00001b3638a28834a1ca038e38c2c65ca
  | 0, 10 => 0x3fffff6d6fff03fdb6f6d6f6f03fbefb410bbf03fb6da0001bf03fb6da0001bf03f924a00012f036b6da0001bc02db6da0001b3
  | 0, 11 => 0x6ffb6dab6b1ff6ff924a92912f6e4b6dab6b0d04ffb6da9211bf2ffb6da8291bf0ffb6da8211bf4bfb6da1201bf27fb6da0091bf
  | 0, 12 => 0xa28030c00c4021471473001a351c70063821a251450c73411a111450063001a01924480f090600924012f004e00924000f000600
  | 0, 13 => 0x9246fff494e90924036f004e00b4049256dfe40b40012500de0024927f064f8d3249036000d803e38030c34e54aa28638c2ce4c2
  | 0, 14 => 0xb6d6fff6dfed3b6d6eda6db0d3b6d0f7f41de13b6d4b6f09de03b6d036f00de03b6d036f00de03b6d036a00d803b6d024a009003
  | 0, 15 => 0x1c718038312251861c33430a141861803030204b7fb7ff00dfbfb52b5b500dfbcfff036fb6ff6fdb6036fb66f6cbef036f82de27
  | 1, 0 => 0xd8048051b0600492fc907f20dc492d8001b000ce38c00c3ca54ac30e18c3c64c8c30c00c1804081c71863031a051871c53030235
  | 1, 1 => 0xdb6d92f1b4e0cdb6d80f1b060cdb6d80f1b060cdb6d80a1b000cdb6900a12000c924fdbf494e90924d80f090600d8049257f6e40
  | 1, 2 => 0xdbffedf1b07bfd896ed51b07b3fffd80fbfb76fb6dd80fadb763df7d80f9b162ddb6fdbf7f6edcdb6b5ba7668dcdb6dc3f5b0e1c
  | 1, 3 => 0x800800c300002490770c0d83304926f0c019b30410470c018310400020c018000000410c00030fffdb6f1bde0f6dbdb601bd80f
  | 1, 4 => 0x1041c73410a101c21c31c31a341c10c71c31a311c04925ef7e401c00821c31a000c31c70c31835092bc90c301bc0821c10c30034
  | 1, 5 => 0x1c71c73c31a351c71863c31a251c71c52c310351c71472c218351c710428210251c41c73c31a101861c73c30a341451c73c11a31
  | 1, 6 => 0x1df1c73c31b3f1c77df7ef7ef51c771c6ae74e51c75c77cb1e351c71d77c35e351c73cf3c31ab51c71c73e73a751c71c73c31a35
  | 1, 7 => 0x1ff924a82112f1f8aaa9c31b8a1f79c7bc31a3d1ef1e7bc31a377df1c73f7bb7f71c1c7375ab5a5d71c73d31a3d3cf1c73c39a37
  | 1, 8 => 0xbffbfffc3dfbfbef1f7fc3de37bc00925c3de00aaa1f1cc3c4369e71c7fc31e351ffffffef7fff1ffbefbc31bbf1ff9a6bc31b2f
  | 1, 9 => 0x20802421c00000000242040fffdf7fdbde3fdfffeffdb1fbfdf7dc7fdb1e3ddc04825db1e00492dc10db003cc71c47cd81c39
  | 1, 10 => 0x208030024e142208228024a1c22080200008102200238024e0c000023802461c00002380004080200218024e1c0200010024e040
  | 1, 11 => 0xa28238c24e5c223fb7da24e1ff20927d024e1f3238a38824e1ca618238034e1ca20863842ce5c2208238024e1c2208238024e1c2
  | 1, 12 => 0xe0802c21c0000e08008008040060803c21c040040003c204038e3b8327e3c6b6d23ef24ffc324927f024f9f324923e024f9c3
  | 1, 13 => 0x618e0803ca1ca410e1843c65c8410e0803c21c8410e0803c21c8410c0003c2148410a0803421c84108000100108400e0803c20c0
  | 1, 14 => 0x610e1803ce1c860863803ce1c260041003ce040555e0e33c3bc9c30e08c3c25c843ff6da3c21ff412f4903c21fc438e2883c21ca
  | 1, 15 => 0xc0041043c6440a0041042ce4408004104084400618e3803ce1ca618e2803ca1ca618a38034e1ca410e3803c61c8208e3802ce1c2
  | 2, 0 => 0xe1841043ce54ae0049257dee40e0049257dee40e0061843ce4c0e0041043ce440e0040003ca040e00010034e040e000000108000
  | 2, 1 => 0xe0843043ce542e08238034e1c2e0063843ce4c0a0863842ce5c2e0061843ce5c0e0755563ce475e30c10c3ce448e28430c3ce442
  | 2, 2 => 0x8208208000000e18e3843ce5cae10e1843ce5c8e10c1043ce548e10e0803ca1c8e00e1843ce4c0c10e1843c65c8e0863843ce5c2
  | 2, 3 => 0xc20e38c3c64c0a28e38c2ce5c2a28a38824e1c2a20e38c2ce4c0820e38c2c65c08e3e38c8a54a5820e38c2c64c0820e38c084480
  | 2, 4 => 0xe30e38c3ce5c8e28e38c3ce5c2e20e38c3ce4c0e20c30c3ce440e38e38c3ce5cac30e38c3c65c8c30c30c3c6548c30e2883c21c8
  | 2, 5 => 0xe38e2883ca1cae38c2083ca14ae38a38834e1cae38830834e14ae38a28834a1cae388e39518b1ae38820834a14ae38820810810a
  | 2, 6 => 0xe38e38c3ce5cae38e38c3ce5cae38e38c3ce5cae38e38c18c58ae38e38c3ce5cae38e38c3ce5cae38c30c3ce54ae38e3883ce1ca
  | 2, 7 => 0xe79e38c3cf5cbe3be38c3ce5efe38efbd7defdae38efbd7defdae38eb8d3de7cae38e3ad3cefcae38e79c3ce5dae38e38c3ce5ca
  | 2, 8 => 0xe3cf7de3ce5dae3af79c3ce5fee39e7dc3ce5fbe3ef38e3ce5cee3de3ce3ce5cbefbe38cbef5efefbe38cbef5efebae38c3ee5ce
  | 2, 9 => 0xf78e3ad3cffcaf6d436f3cfe43f4041253cfe40e79e3ec3cfdcbf3ce38f3ce7cae3ff7de3ce5ffe3ff3ce3ce5efe3fb6da1081bf
  | 2, 10 => 0xebafb8c3fe5cedb6f88f3f27cc492fc903f21fc492f8803f21ccf7ff7ff3cfffff7de3ef3cffcbf7de3ce3cf5cbf3ce3ef3cefca
  | 2, 11 => 0xfc049253ffe40fbfffdf3fe7fffbefb8f3fe7cefbef38e3ee5cef3cfb8f3de7cafb8eb8d3fe7cafb6d90f3fe64cf8049053fe640
  | 2, 12 => 0x2492490e4b1f30002490e421f00002080a421e0000000080012000024906421d000024904000900000000e42040ffffbef3fffcf
  | 2, 13 => 0x2400000809000200012064e84000001204048002082790e4e1f22082380a4e1e2208279064e1d2924249fe427f04922490f621fc
  | 2, 14 => 0x24025b0e4f9f024823a0e4f9c22482380a4f1c220823a064e9c2276912ae4f84c2404925edfe402400120e4f8402400100a4f040
  | 2, 15 => 0x20827f064e9d220823c024e1c220027f064e8d000027f06469d004127f0c058b149227f052489c00027f04048900000240000000
  | 3, 0 => 0x24922c0a4b1e32490670c099332494a45899723249024080912324027f0e4f8d000027f0e469f024927f064f9d320827f064e9d2
  | 3, 1 => 0x2490360e4f96324927d0e4f1f324927d0e4f1f324926d0e4b1f324926d0e4b1f324927d0a4f1f324923c0a4f1e32490340a4f163
  | 3, 2 => 0x24927f0e4f9f324927f0e4f9f324927f0e4f9f324927f0e4f9f324927f0e4f9f324927f0c0d9b324927f0e4f9f32490360e4f963
  | 3, 3 => 0xb6d27ffe4fff327fb7fae4f9ff27fb6da8091bf6db27f0f6f9ff6db0240b6b16f2496ff5edfff324927f5e4fff324927f0e4f9f3
  | 3, 4 => 0x3ffbffbe7fbff3cf3ff3e7fbf73cf1e73c39b371c73ff3c35ab53c71d73e7fa751c73cf3e73bf5b6d27ffe4fff3b6d036f80df23
  | 3, 5 => 0x659e2c0bcb1eb410e7f07c69d8e38e79cfce5fae38e38cbce5eae38e79c7ce5da410e490fc21f8410e080bc21e8410e4907c21d8
  | 3, 6 => 0xe78e3acfcfdcae78e38cbcf5cae38e3ac7cedcae404124fcfc40e404104bcf440e0041247cec40659e7f0fcf9fb659a7f0f4f9fb
  | 3, 7 => 0xa69a7f8e4f9f3e38e7fc7ceddae38e3cc3ce5ca820e7fc484c90e4967f4fcfdf3e494344bcf563a4967f4ecfdf3e0067f47cecd0
  | 3, 8 => 0x40048007d20400004800490000e79e7fcfcfdfbe79e7fcfcfdfbe79a7f8f4f9fbe79e3ccbcf5ebe79824890912ba69e7fcecfdf3
  | 3, 9 => 0x490e880ff21c8490e080be21c8410e8807d21c84ad4a4aff20434804925ff6e404804800ff20404804000be20404800000920000
  | 3, 10 => 0x410f0803c21c8400fc907d20d0000fc906d21d0082fc90cb00b4249fc90499093000fc9049009000090000000004806c90ff21f0
  | 3, 11 => 0x4929c10d3013c4929125924f2c492900092012c480fc90ff20d0000fc90ed21f0492fc907f21dc410fc907d21d8410fc907d21d8
  | 3, 12 => 0x492f490fe21fc492f490fe21fc492b490f621fc492b490f621fc492f490be21fc492f080be21ec492d000be216c492b080b621ec
  | 3, 13 => 0x492fc90ff21fc492fc90ff21fc492fc90ff21fc492fc90ff21fc492fc90ff21fc492fc90db01bc492fc90ff21fc492d800ff216c
  | 3, 14 => 0xdb6fc9fff27fc4bffedaff21ff4bfb6da9201bf6dbfc90ffb1ff6db9000b6b16f492fdb5ff6ffc492fc95ff27fc492fc90ff21fc
  | 3, 15 => 0x208ff906de1d25fffefbff3bff5d7fcf3ff3bfd5d79c73d31b3d1c7fcf3cb1ab55c75c73ff3a75db6fc9fff27fcdb6d80f9b072c
  | 4, 0 => 0xeb8e38cbee5cae38eb8c7de5cae804904ffe440e804104bee440e0049047de44069aff90ffe1fe69afe90ffa1fe69ab380b6e1ee
  | 4, 1 => 0xe38ff9c7de5dae38f38c3ce5ca820ff9c494490e92fd94ffe5fce92d104bee56cc92fd94ff65fce00fd947de4d0eb8eb8cffe5ca
  | 4, 2 => 0x6c04920fff840ebaff9cffe5feebaff9cffe5feebafe98ffa1feebaf38cbee5eeeba920892812ecb2ff9cff65fccb2fe98ff21fc
  | 4, 3 => 0x618fff07de9da000fff04948906d2fdb0fff9fc6d2fc90ffb1fc492fdb0ff69fc6c96ff0fff9f36c927f0f6f9f32496ff0edf9f3
  | 4, 4 => 0x6dbb7f0f6f9ff6dbb6d0f6b1ff6dbf3c0bef1ef6db924092912f492fff0ff69fc492fed0ff21fc249fff0edf9f3249b7f0e4f9f3
  | 4, 5 => 0x9004925494e009000000000000efbfffcfffdffefbf3ccbef5efe38fffc7dedda6dbfff0fff9ff6dbdb60fff96f6dbfed0ffb1ff
  | 4, 6 => 0xd0049257d6e40b0049256dee4090049256d6e409c04925cb5e0091b4925494f2f9006db56d6ed090049256d6e4090049256d6e40
  | 4, 7 => 0xf8049257fee40f4049257dfe40f0049257dee40f0049257dee40f0049257dee40f0041043ce440f000000108000f0049257dee40
  | 4, 8 => 0xf804925ffee40d804925ff6e40d804925ff6e40f404925fdfe40f404925fdfe40b404925edfe40b404925edfe409004925ed6e40
  | 4, 9 => 0xfc04104bef440fc04000beb040fc00100b6f040fc00821d39a00fc02490929090fc00000929000fc04925fffe40f804925ffee40
  | 4, 10 => 0xfc04925fffe40fc04925fffe40fc04925fffe40fc04925fffe40fc04925fffe40fc04925dbde00fc04800ffb040fc00120f6f840
  | 4, 11 => 0xb6d4b6f49de03fdb4925ffff6ffdb4925ffff6ffc34925fffe65fd24925fffe4cfc94925fffe43fc06db5fffed0fc04925fffe40
  | 4, 12 => 0xfc75967fffe65fc71c73d39a359c75d77cb5e35ff6d92ffffe4cff6d92ffffe4cdb6d92f5b4e0cfed4b6ffffe43fed4b6ffffe43
  | 4, 13 => 0xfd0c925ffff48fd0e080beb1c8d10e9a57d6fc8fc86ba5ffffc2fc84b25ffff42fc82380b6f1c2b086ba56defc2fc75d77fffe75
  | 4, 14 => 0xff8820892910afe0ebadfffec0fe0cb2dfffe40f38ebad7defcaf38cb2d7def4af38e38c3ce5ca920ebad494e80fd0e9a5ffffc8
  | 4, 15 => 0x9006ff5494e90fc06db5fffff0fc04925ffff60fc06db5fffed0ff8ebadffffcaff8ebadffffcaff8cb2dffff4aff8e38cbef5ca
  | 5, 0 => 0xfc06ff5fffed0fc04b65fffe40f496ff5fdfff3f494b65fdff63b496ff5edfff3b4927f0e4f9f3f086ff57defd2f084b657def42
  | 5, 1 => 0xff9cb6dffff6bff9e3ccbef5ebf38effd7defdafc96ff5fffff3fc94b65ffff63fc927f0f6f9f3fc963c4bef5e3fc90240929123
  | 5, 2 => 0xf92fdb5ffeffcf92d925ffef6cd92fdb5ff6ffcd92fc90ff21fcf10fdb57defd8f10d9257def48900fdb5494e90ff9effdfffffb
  | 5, 3 => 0xf38ffbd7defdafd2fdb5fffffcfd2d925ffff6cfd2fc90ffb1fcfd2f184bef5ecfd2900092912cfc0fdb5fffed0fc0d925fffe40
  | 5, 4 => 0x924f3ce084480924924a242040924924a000000fdbfff5fffffffdbdb65ffff6fffaffbdfffffeffadb2dffff6effaf38cbef5ee
  | 5, 5 => 0x924ffff6d6ed0924ffff494e90924ffff494e90924ffff494e90924ffff494e90924db6f494e00924feda490090924b7fa404890
  | 5, 6 => 0x965ffffc95eb1db6ffff5b4e9cdb6da4f1b060cb6dffff49de93b6d936f00de0393fffff494fbf93fb6da0001bf924ffff6d6ed0
  | 5, 7 => 0x924ffff6d6ed0df7ffffdb5ebdbefffffcbdeb79ffffffcb5fbf9e7ffffcb5eb59e79e7bc31a359e4ffffcb5e909a6ffffcb4eb4
  | 5, 8 => 0xd24ffff7d6ed0b2cffff6defd2b2cffff6defd2b2cffff49cf92b2cdb6f6def42b2cb3ca24e1c2b24ffff6deed0924ffff6d6fd0
  | 5, 9 => 0xf24db6f7dee40f24d34e3ce440f3cffff7defdad34ffff7d6fd8d34ffff7d6fd8d34ffff594f98d34db6f7d6f48d34f2ca3c21c8
  | 5, 10 => 0xf3cfeda7da1daf3cf7fe7ceddaf3cb7fa74e9daf3cf3ce3ce5caf3c924a10810af34ffff7defd8f2cffff7defd2f24ffff7deed0
  | 5, 11 => 0xf3cffff7defdaf3cffff7defdaf3cffff7defdaf3cffff7defdaf3cffff59cf9af3cfbef7defcaf3cdb6f7def4af3cffde7de5da
  | 5, 12 => 0xb6d924a809123b64ffffedfed0b64ffffc9de90924ffffed6ff0924ffffc94fb0fbeffff7fefdef7dffff7dffdbf3fffff7defff
  | 5, 13 => 0xb6dffffedfff3b6dffffedfff3b6dffffedfff3b6dffffc9dfb3b6dffffedfff3b6ddb6fedff63b6db7fae4f9f3b6df3ceacf5e3
  | 5, 14 => 0xdb6fedaff21fcdb6f3cebe65ecdb6924a92012cda4ffffff6ed0da4ffffdb4e90f7dfffffdfffbf7dfffffdfffbf7df3cebcf5eb
  | 5, 15 => 0xfbeffffffeffefbef3cebee5eedb6ffffff6ffcdb6ffffff6ffcdb6ffffff6ffcdb6ffffdb4fbcdb6ffffff6ffcdb6db6fff6f6c
  | 6, 0 => 0xfe4f3cebef4c0fe4924a929000ffffffffffffffffffffdbdfbfffffedaffb1fffffb7faf6f9fffff924a92912ffbeffffffeffe
  | 6, 1 => 0xffcffffffffdaffcffffffffdaffcdb6fffff4affcf3cebef5cafe4fffffffed0fe4fffffffed0fe4ffffdbde90fe4db6ffffe40
  | 6, 2 => 0xfff924ab6b16ffff924ab6b16ffff924a92912ffff924a92912fff6fffffffffcff6db6fffff6cfedfffffffff3feddb6fffff63
  | 6, 3 => 0xfff9e7bd39b3ffff9a6bd39b2ffff9e5ad3913ffff967ad2993ffffda4f9b972ffff936f92df2ffffb6da9291bffffb6da9291bf
  | 6, 4 => 0xfffd24abeb16ffffb3cab6f1effff934ab6f16ffffb2cab6b1effff924ab6b16ffffde7fdb9f3ffff9f7fd3df3ffffbefbd39bbf
  | 6, 5 => 0xffff3cebef5efffff3ce9ad5afffff3cebef5efffff3cebef5effffd34ebef56ffffd34e9ad52fffff3cabef1efffff2cabeb1ef
  | 6, 6 => 0xfffb6daf6b1fffffb6dad291bfffffbcfbff7efffff3efbeffefffff7debef5ffffff3cebef5efffff3cebef5efffff3cebef5ef
  | 6, 7 => 0xffff7fefefdffffff7fefefdfffffb7faf6f9fffffb7faf6f9fffffb7faf6f9fffffb7fad2d9bffff936af6f96ffff936ad2d92f
  | 6, 8 => 0xfffffdefff5fffffffdefff5ffffffedaffb1ffffffedaffb1ffffffedaffb1ffffffedadb91bffffda4affb16ffffda4adb912f
  | 6, 9 => 0xfffdb6fffff6ffffdb6fffff6ffffdb6fffff6ffffdb6fffff6ffffdb6fffff6ffffdb6fffff6ffffdb6fdbdf2fffffffafff9ff
  | 6, 10 => 0xffffffffffffffffffffdbdfbffffffffdbdfbfffffffffffffffffffffffffffffffbefffffefffffbefffffeffffdb6fffff6f
  | 6, 11 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 862 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_840 : ∀ i, 840 ≤ i → i < 862 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 22 840 = true)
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
private theorem wjoin_816_862 : ∀ i, 816 ≤ i → i < 862 → wireDOK i = true := range_split wcheck_816 wcheck_840
private theorem wjoin_0_96 : ∀ i, 0 ≤ i → i < 96 → wireDOK i = true := range_split wjoin_0_48 wjoin_48_96
private theorem wjoin_96_192 : ∀ i, 96 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_96_144 wjoin_144_192
private theorem wjoin_192_288 : ∀ i, 192 ≤ i → i < 288 → wireDOK i = true := range_split wjoin_192_240 wjoin_240_288
private theorem wjoin_288_384 : ∀ i, 288 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_288_336 wjoin_336_384
private theorem wjoin_384_480 : ∀ i, 384 ≤ i → i < 480 → wireDOK i = true := range_split wjoin_384_432 wjoin_432_480
private theorem wjoin_480_576 : ∀ i, 480 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_480_528 wjoin_528_576
private theorem wjoin_576_672 : ∀ i, 576 ≤ i → i < 672 → wireDOK i = true := range_split wjoin_576_624 wjoin_624_672
private theorem wjoin_672_768 : ∀ i, 672 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_672_720 wjoin_720_768
private theorem wjoin_768_862 : ∀ i, 768 ≤ i → i < 862 → wireDOK i = true := range_split wjoin_768_816 wjoin_816_862
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_576 : ∀ i, 384 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_576
private theorem wjoin_576_768 : ∀ i, 576 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_576_672 wjoin_672_768
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_384_768 : ∀ i, 384 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_768
private theorem wjoin_0_768 : ∀ i, 0 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_768
private theorem wjoin_0_862 : ∀ i, 0 ≤ i → i < 862 → wireDOK i = true := range_split wjoin_0_768 wjoin_768_862
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 862 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_862 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 862 then wireAt i else 0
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
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c0 : span (Z 4) 14 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 14 → Z 4 i = true := span_ok z4_c0
private theorem z4 : ∀ i, 0 ≤ i → i < 14 → Z 4 i = true := z4_b0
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
private theorem z5_c10 : span (Z 5) 29 320 = true := by decide +kernel
private theorem z5_b10 : ∀ i, 320 ≤ i → i < 349 → Z 5 i = true := span_ok z5_c10
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 5 i = true := range_split z5_b4 z5_b5
private theorem z5_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 5 i = true := range_split z5_b6 z5_b7
private theorem z5_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 5 i = true := range_split z5_b8 z5_b9
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 5 i = true := range_split z5_m0_2 z5_m0_3
private theorem z5_m1_2 : ∀ i, 256 ≤ i → i < 349 → Z 5 i = true := range_split z5_m0_4 z5_b10
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5_m3_0 : ∀ i, 0 ≤ i → i < 349 → Z 5 i = true := range_split z5_m2_0 z5_m1_2
private theorem z5 : ∀ i, 0 ≤ i → i < 349 → Z 5 i = true := z5_m3_0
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
private theorem z6_c69 : span (Z 6) 3 2208 = true := by decide +kernel
private theorem z6_b69 : ∀ i, 2208 ≤ i → i < 2211 → Z 6 i = true := span_ok z6_c69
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
private theorem z6_m0_34 : ∀ i, 2176 ≤ i → i < 2211 → Z 6 i = true := range_split z6_b68 z6_b69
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
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 6 i = true := range_split z6_m1_8 z6_m1_9
private theorem z6_m2_5 : ∀ i, 1280 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m1_10 z6_m1_11
private theorem z6_m2_6 : ∀ i, 1536 ≤ i → i < 1792 → Z 6 i = true := range_split z6_m1_12 z6_m1_13
private theorem z6_m2_7 : ∀ i, 1792 ≤ i → i < 2048 → Z 6 i = true := range_split z6_m1_14 z6_m1_15
private theorem z6_m2_8 : ∀ i, 2048 ≤ i → i < 2211 → Z 6 i = true := range_split z6_m1_16 z6_m0_34
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m3_2 : ∀ i, 1024 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m2_4 z6_m2_5
private theorem z6_m3_3 : ∀ i, 1536 ≤ i → i < 2048 → Z 6 i = true := range_split z6_m2_6 z6_m2_7
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m4_1 : ∀ i, 1024 ≤ i → i < 2048 → Z 6 i = true := range_split z6_m3_2 z6_m3_3
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 2048 → Z 6 i = true := range_split z6_m4_0 z6_m4_1
private theorem z6_m6_0 : ∀ i, 0 ≤ i → i < 2211 → Z 6 i = true := range_split z6_m5_0 z6_m2_8
private theorem z6 : ∀ i, 0 ≤ i → i < 2211 → Z 6 i = true := z6_m6_0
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
private theorem z7_c34 : span (Z 7) 24 1088 = true := by decide +kernel
private theorem z7_b34 : ∀ i, 1088 ≤ i → i < 1112 → Z 7 i = true := span_ok z7_c34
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
private theorem z7_m1_8 : ∀ i, 1024 ≤ i → i < 1112 → Z 7 i = true := range_split z7_m0_16 z7_b34
private theorem z7_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 7 i = true := range_split z7_m1_0 z7_m1_1
private theorem z7_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 7 i = true := range_split z7_m1_2 z7_m1_3
private theorem z7_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 7 i = true := range_split z7_m1_4 z7_m1_5
private theorem z7_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m1_6 z7_m1_7
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m2_2 z7_m2_3
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7_m5_0 : ∀ i, 0 ≤ i → i < 1112 → Z 7 i = true := range_split z7_m4_0 z7_m1_8
private theorem z7 : ∀ i, 0 ≤ i → i < 1112 → Z 7 i = true := z7_m5_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446740762285604864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446740762285604864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446740762285604864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [5, 11]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [10, 15]⟩, ⟨.and, [6, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282305835948398176024793856788660224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340282305835948398176024793856788660224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282305835948398176024793856788660224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282305835948398176024793856788660224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_110905__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340282305835948398176024793856788660224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (15 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y true) ≠ renamed (Fin.snoc y' true) :=
    ⟨fun i => (15 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_110905__k11.GateElim.gate_elim 6 renamed true u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18446740762285604864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18446740762285604864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_110905__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_110905__k11

theorem PEqualNP.Outside.V_meta_110905__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282305835948398176024793856788660224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282305835948398176024793856788660224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_110905__k11.Seven.upper, PEqualNP.Outside.V_meta_110905__k11.Seven.lower⟩
