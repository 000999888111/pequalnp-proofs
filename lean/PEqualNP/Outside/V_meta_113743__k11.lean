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

namespace PEqualNP.Outside.V_meta_113743__k11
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
def goal_63 : Nat := 0xfffffc00f8008000fffffc00f8008000fffffc00f8008000fffffc00f8008000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(7, 15), (10, 42), (11, 15), (11, 27), (11, 43), (12, 28), (12, 44), (13, 15), (13, 29), (13, 45), (14, 15), (14, 30), (14, 46), (16, 48), (17, 49), (18, 50), (19, 27), (19, 51), (20, 28), (20, 52), (21, 29), (21, 53), (22, 30), (22, 54), (23, 31), (23, 55), (24, 28), (24, 56), (25, 27), (25, 29), (25, 57), (26, 27), (26, 30), (26, 58), (32, 48), (33, 49), (34, 42), (34, 50), (35, 43), (35, 51), (36, 44), (36, 52), (37, 45), (37, 53), (38, 46), (38, 54), (39, 47), (39, 55), (40, 42), (40, 44), (40, 56), (41, 43), (41, 45), (41, 57)]
def r1sG : List Nat := [7, 10, 11, 11, 11, 12, 12, 13, 13, 13, 14, 14, 14, 16, 17, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 25, 26, 26, 26, 32, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 40, 41, 41, 41]
def r2sG : List Nat := [15, 42, 15, 27, 43, 28, 44, 15, 29, 45, 15, 30, 46, 48, 49, 50, 27, 51, 28, 52, 29, 53, 30, 54, 31, 55, 28, 56, 27, 29, 57, 27, 30, 58, 48, 49, 42, 50, 43, 51, 44, 52, 45, 53, 46, 54, 47, 55, 42, 44, 56, 43, 45, 57]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [12155195497231, 45178981981232, 28763615079466, 12194069614363, 14341586561551, 28755195072298, 45140545641516, 42992843627568, 12262552842282, 14401210882844, 15492604497692, 45178998758448, 25400674225947, 25336247950363, 25465048403756, 42937177083692, 12193631247387, 12202238807835, 42928888752655, 27535256325915, 15560885607466, 28643524546332, 45140494004268, 27548611259420, 14470167403306, 42993011661866, 14470183787564]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 2
  | 4 => 24
  | 5 => 420
  | 6 => 1769
  | 7 => 1014
  | 8 => 48
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe19da1fb0a9cefe0
  | 4, 0 => 0xe3b4511bcc934027cabac864bde55ba1bb6887cea96cfe1b9fead5af88eab3ee84f4c850718d131066363cf65bf57a6b58a9c043564b8554500ccf074fe884464ed1256538386b1536e7cdd83042826b2d041b7525508b482087e3321524c993
  | 5, 0 => 0x276419d426a674c62677bbaa263e7da32612193c248ad3e7246407552345b60721ecc5732170df6a210111c1203659cc1fe64ee51fcacef91f519a9d1f44884e1f139f521ef872151ec45fc11ea18cbb1de7a0f81bd890201bc3cc5b1bc0e4e11ba525b11b7c45f219a6b06119721032172e1afc161a395915a8f2291540063714a9681c13531bc41232263a112fc61b0dd742780d9cb54c0d08fb500ccdb0eb0c9de2290ad0f8f30aac0aa70a38724a0a37224d09ec11280975583108780c640803862e07ca0cae07737bc307163e0b065f9a20060d324c06049e9a0524cb040472112b0462a44603987c8b030086590208b0e300da2508008ff81e0035837b
  | 5, 1 => 0x4ce21cf94aee39734aeafe5c4ae288aa495cf89749404c0848ea7d8248cc483f487aac5b4850e882474f32214655a1e14619e0944512a0d444d7edd2449c4ff9434f9ba742028c6f41db7dcd3eed060f3ec0ba003e400e993c753dcd3c698ac33aacdafb391bcde238efc04938362414371364e036b83b2236b3a0cc362ef52e35a90c243507daa5349d485633eb7d6833b65fc93335e16a32d58ddf32a27e26327d1a1b31b09fed31ab374b31998ac031844841313921e1313335423042826b2fdb60912f3266d62e6a78702d7b6b112d01f4252ce3dd8e2cdfeec72cb8073b2a2b40dd293e5533290615962898bd5527d740212795a31727909590276d8d48
  | 5, 2 => 0x792500ff78b6501677367c1b76d7e5d07683194c7659f05b761f38d07508a83274db50de7477ff1073c34ee572c41b0472bc693c7135bbe86fac8aa66f63b0d66f4644206e94b3956c32958e6bd8a3816aeeed036935fa686934b12568ee786d681d545b676e261965dab2d065d6d8556557d71f6533e50264be07b664544cfd64460657637bdfe86301ca03625e37fa62531cc861cd70f260b98f4f5fd9e9c25fd26b175fa8dd615f8ba4e75eb419c95e56b7345df271ba5ddf244e5dbce25c5c9cbc325b87f25359fdd68e58344f89580d0d5057bccbeb55d47fcd557ea7f354b6e63e52681e9f515079bc4fee3e284f29cdb14d6ef0244d62a56a4d5d9587
  | 5, 3 => 0xa37d3692a34ea91aa2a7417fa2967050a22871c2a138440da0cd33ef9fb3a26c9e4832f69e3449ff9e199f6a9daf47f59d97aec79d8e83059ccb74169cba2f889ca0dd9b9b1741239ad7979b9a28a01498e35e8b983ea25697f968f5931fb44192d12c11923c6b1a91cc7fe09142e38f912daf6f910df69a9082282090810940905896ac8ff4dd9f8f44b5098f44ae098e9cd0c58dde3f458ae1198c8a88da658a6e00db8880e3f88809c1d4861bff77848e86c883e3530b83c24f1a834f2f0382f7025281b40016815357618127032880ea7caf80ca1f6580939b467e5ccb4b7e4f52ce7d83f1907bcffc4d7bbe7f667ad1a58f7a3cc0b77a1279977a04ae6c
  | 5, 4 => 0xc6620d39c6324e4dc54085c4c50eb80fc43c277fc3c15b04c35075e9c3158424c2f7179ec23c8c8cc222749dc15e69cfc077ddaebf70278cbf60b9ecbd8dbf72bd5bbf32bcd0e40bba07225eb9f2d3fab9e83717b9d22eeab7d063b9b7173a7db6b0e4e1b62ce7ffb3c7fc84b29bc84fb259bc5eb1d983c0b13fa648b133c54cb0b721b7b0b68054b0a6e20eb075f029aff29e9aafcd43c3af770047af6e41a5af500badadd32039ac26b8e8ac253755ab732be0aab4a7e2aa76166caa5e9eecaa012ffaa9d19a70a905a175a8f8b53da8e76c79a870de54a84ab352a83b6ae8a75df1c4a73c1228a6f645a8a5ceab77a51b2d8ba4fc2296a4d97d37a39ed3bc
  | 5, 5 => 0xebf635f5ebe6e4ecea6817a8ea02feb3e92bf899e870bfd0e83637e9e83068ebe823f396e81622bbe7fa26e9e727e803e6a20b6fe67e61b1e5ca2363e4c7f60ae49ced9ce49505a5e34d7aa5e2b4f8a8e2b01ec0e23f27dee2227c16e1ddb2f8e1528627df3f6861de6daadfdb8c6a8edb720207db235899dabc98f8daa3d906da4d5cc4da384dfcd9d5fee7d9a2371ad9361365d8d1d876d88d9cfbd769ce4bd75bc975d6c3c278d60a3defd5c737e2d50d56d1d4bcc7e1d446cdd1d30198b3d18963bdd0e8e4bfd0327ce7d010d16acefefb7dcdb4fa8ecc7c5a5ccbf7460ccbd1cb55cbc6591ecb97e3beca64a777ca405cb6c8eea8c4c8d1be51c69d4a14
  | 5, 6 => 0xff451e0efeb9047efe9877d6fe2c7e10fe0c006bfdad6a20fd9c2c58fd8d433ffcbe428afbc2e870fbb0d52efba1d5d6fb736516fb54cdb6fa517ed8f95ef559f8fc2334f8ddfb03f82bbc1af779ce7ef64d4a77f421640af339eae8f30819def2f2f485f2f2dc26f2ece5d2f2bb72fdf2526108f23ca904f0663793efc1e424ef418042edf7a612edf2cae7ed675199
  | 6, 0 => 0xae6a29b0ad0faae0aa819660aa33f170a8f191a0a52c01809dde17509db0d920982a50a094735c208d010fd08cea77508a13901088fc13e087edc3e081ce2960813f2c10809d43707f26a7907deff4d077d9260076544d3072cfb3006fc084b06ecf68806b19df906aa428206a973f70683a34e05d132ca05bc58da05a0c9810578b83005460e0d053de0eb04c639c904afbf7804a4860c045dd3cc045c690e0411e61803f7a40b03cc4e7a03c84656033acba0032c26c1032bb4cc02de112f0282d72b0276de4e025e508401e159a201d1a7a201cfc98501b0da2c015e878b014008050135d8f100d2cec200b555fb0083fc0b008169d600668cc1001d606f
  | 6, 1 => 0x1463a08814390a691426d7f9141710ed1406885c1388ab8e1357029e13531bc4132a9c2213252d4a131410071300680312f56ad9127fcc1a125b452f1257206612529928123d766411ce2b6711bb7c1b117702d2116d304411647fb01108cd9a10e4d0ef10b4450410b0d6d410990704108d6dfb10583fa810306e6210130d2d0facc87a0fabb6c30f6b3a320f4cb4460f3fe0cc0f3e842d0f26d3440f25242b0f1d4f220f1a6ba10eb3078d0eabf9e60e84ae110e62efad0e38b01a0dd920b80dd09ea60dc9ed240da72ba50d8980780d024bcf0ce0e7820cc0f8d90cb2a2ff0cb26ec30c9536490c4e1af20c3031440bed97cd0bb5193e0b9a8fd50b38ebe6
  | 6, 2 => 0x1e832e4b1e3f4d4a1e2b10ba1e19118e1dcc46471d9d3f6a1d9b67cf1d5b138f1d0bcbe01ce86d9b1c6d42381c4fd5821c0ceead1b7d73ed1b5afd381b2e92191aee9d5f1ac1a00b1ab036231a904e911a7543dd1a271a4e19e5543e19dd2bb219db805519c2bfe619a6b06119a4b4211995accb19801457195fc4ba195d11de195bbb35195ba19d18f7ff2b18f7901a18a57000187177da1801d73117c2afac17a4fc3a178f363d1763909017616bc0173201d6172e1afc172c9edc171481a41705032816fa81f516f2b71316ef6bb616de8eb4169a44a51692fa08163e4287161a39591604eaf715c7d8c515231f5a14b67c2e14800fa2147ca217146edd9c
  | 6, 3 => 0x2686b2d42673b7a3264d853d262f3b9c262c23dc261b8db226135fc8260455f325b1fba825939c4725865526254d644324d092db247d35e92468e73024640755244ca1a42436caa32415bd7423e1773223df3e7a239759de2391042423844d1823753b55232b69b122f4695d22ed074d22e375f822cbf1f522c9984422a98a4322a8c3ab2253b8b0222d90072219ec76220256a921ecc57321c625b821be2189215bed4a2152e59c2117784220f4f61620e73c8b20e6cb1820cce04720c36cd3209e212c2079e9312012dee11ffca32d1fd19f1a1fcdac661fa9db7a1f9634201f6655fc1f4400ec1f38dca61f1d5d6b1f12e1dd1f1208151eb7d2601eac8e6b
  | 6, 4 => 0x30cbe07c30c4b53a30b0f4333098a7a1306914e63058c0653020e8262fbb95322f7dafa62f5ab2ba2f5a073d2f57192e2ec5bb312ebc4c382e672da42e5ce8c32dd3b0c72d51f37c2d512e302d15b2c82d06d4eb2cd4fb9f2c9efd1a2c85d45a2c6fcbe02c5227c92c462fae2c328b172c1706cb2c07d9562bdc6d1a2ba593ef2b2d316e2ae931522add4adb2abb28ac2a5da1ce2a348fdd2a24734829e98c4a29ba1cf32959874529541ea329427218293ab390293028fc291d7b16291952f828c9695b28752437285a2d2728578bdf2822d4a227bc766a2771742227651b752761067a274262f9271c0af927175de7270e321a26db4e2e26bf26cd269a6d5e
  | 6, 5 => 0x39846525397c2e233974e3e6396315143958205138f5870538d81a4f38b57dd03882791f3874e80b3823fe85381b16713818dd7838167ae637fbe8b637f4f29e37f2754237e1877237866f113758db663738c8fc372947ae3702494d36a75b3736a04e4a3697cfcc3695ed67367ff6ad367d90333649c639363250b4362b5302362b343535bd609135a90238356243c9354ed709353ea5f834cd8b4b34cc47d9348b321434477e9433d6f3c633bb875633a457e13399ddb3336a64763335b1f23334e2be332cdc11331d4d4f32c6875432a9bdff32931cd8328f0b853276173d3255c253321213ce31e35fa331d106d0315a4b0831445117314337ea310d84d5
  | 6, 6 => 0x42e77b4a42bb22d8429720cb428b700241d0b38c41676f024158d7a8414f5b9b411f39114117792c4114ea4140c8bb1c407f84da407725a74069bbff405f316b40174a3b3fb5dd1a3fa6ae2d3f7dbf8b3f6dc2573f4d2ac13f4716b73ef819793eb96c723e92487b3e7307f63e5889e93e3740d13e34a48a3e2197f13e1787fc3e13f52c3ddcaf603dc2c7ec3d973d023d5525143d4ef00e3d0964093cfe6f013c9b23ae3c998df33c88317d3c55f1333bff9b4a3beeccc83bd367153bd2ed453bcaf1633b9222443b810c3b3b5429933b2fc5ef3b1f302a3b1828e53ae911df3ae7d0a73ae393553ac792173a7849183a7091043a588f6b39efcfc439879957
  | 6, 7 => 0x4b86fea84b7224b84b51c4584b3cfb964b367c5a4aef72714ae52d904ae1a1674ac8e6224a9814674a7193ec4a62d8fc4a5bf5944a1b7fc549e1f05249d6c2f049c2f1f649aa6efd498035794979c3194974297e49363034491b744b490a157348e048ae48dc2ce348cbcb904866a60f483c8d44481a67fe481a46ba480c700f48055a2148052aaa47abf32c479725804776d5e34771761f476695b347556129472d29ea46eacb6646d93eaa46c276fb46bce886466710ac463ff8524626851845ecefed45963613452dd6fb451d05fc4509764245067cdf44f15a0144c130ec44bc1bd744a080a4445a1ada4444bb3743ce69ec43a44fc643912d76430b7589
  | 6, 8 => 0x550abdec54da633554d31b0054c48357549e85825448f6175415a57f53d9e845535b9afd5346aa805346a0b3532f173452e5fe1d52d83cd9529b351c5246e07f5205b3f851d9883e51b63498519b5e41511376e151042cd050ef708950e9533d50835a55503accce50222280501631724ffd24aa4fdd36e14fbb12c84fb632954fb1818e4fa8ae874f6cd6a04f577c8a4f4f156e4ee6f56b4ed554144ea54b154ea3d3374e73139f4e4d86d44e0a5d094d95c9a24d7d67254d54c2514d5425494d4ed8184d4d36414d0e54054d0522bd4cf673834ce105324cc978274c7ddf784c78dc1e4c5fcd964c41a5474c0777b84bfb8f864bba3a834b9a13a24b953894
  | 6, 9 => 0x5ca1853f5c9cbc325c8091a95c7be4695c76ac535c387eb15c2041e55c1c1f025bfd34555bef5c035bbfac375b95a2695b8cab0a5b43d9fb5b419de15b2cc3f15b24c7405abdb0d15aaab28c5a9fccc95a82c9205a4a35135a45ab1a5a3ab9d059f2bb2059d783b559bca5185951222e59417320592ec8b7592e0344592bda1e58c3bd3f58b8db0a587984ba585cb54c585b3212584542ad5843f2b058346240581edb6c58040cce57e4acff578abe42577fa7ce57701574575614875751c4b957348c3f5733760b5722f9d85721211356fd481656b8adc2565d01215639e5cb561cc2b455fa001055d47fcd55b48776556673e8556649405539cb93552e6f10
  | 6, 10 => 0x66aac94c66801858664c1a9c66487e406632b3ca660f651065ce415265c3b99765acf1296581a1616564cbee65382343652973c36521132164cf1649648dba39645746f1644984956403955063cc1f8063b5c28c63a95cdc6361f676635ac4c5633ddf8a62d7517862d0424562b6387f62ac4624627534ba624a6bf4621529f46191bb0f617e5c616176eefd615ffae8614757af61313ef861104d2d60dd987d60bfcbf360970308606e855d604e749d5ff46bb55ff120485fce5da45fc9a70c5fb4ab965fa8dd615f6fc0175f634dc05f23304a5f1a21be5f04c94d5ee1a3815eb439845e3d56ae5debf0f55dc0b3195d9d2f0e5d94c0cf5d06d9565cdccc5a
  | 6, 11 => 0x7028ecde6fbb97076fa29ee66f8e87076f8047b06f7dafcd6f6fe8d16f6bc4636f4644206f1a40de6ef81d4b6ef32a796ebf68866eba0fb56e9c42ba6e80cd286e75901b6e67fb316e3f9ba66e2c00a46e0726606ddd1ae26d0b9f226c9066906c7be8976c6352d66c4deda66c2d9e096c02236f6baead9e6b9577d26b748c796b6c363d6b6be00d6b50fa1b6b324e146b2529706aed17256ae6f6f26ab234d76a937e0a6a6d025c6a5b304c6a5b17906a128b5e69e56083699eb8cf692d3cc6690ea34068fc125968dea34068d60ea468c940dd6846f5ca68427f5068142456679aee0e67961ed3676b8205674de8f16710b3c0670c982e66ef2b7866dbc04c
  | 6, 12 => 0x78eaae9c78c0c37e78a17520788e6d497875334a787306bd7848c61c7801950377c9e2ae779c4eed776f8041776ca1d17730f7cf76ed538b76e3448f7692163976603bd67658c02e76522667760d33a87601fb9d75f1962675db4fb375d10a4a75b70d84759d65f3758887487561205675464425750ac3d874fd45bd74fb71a574c3b911749da263749bc67a743890e7742bc94573badd1273abece173aa2f2d7391a299737d9e1e737be103733edaf172bc693c7297a44a7270d7b87270a650725bcc60722597be7206a3bd71f8f1c771e5a80f71d2e56871bb60ef715b5fcd7152866a70e8ab1970caec6670bae3a87094df4c70778bd6705b80cb704b9525
  | 6, 13 => 0x822b4c4881f84dcb81ebdfc581e036f781c7a850818f83b581831c85812703288115ff0681049d6f81029ce380fb55b980bfad44808bda1d802683fb801533007fe38c177fbd70507f9118a47f8677f87f432cc57f4005a57f2a880a7ee97d907e685c9b7e4f52ce7e3933a97e35e4d07e3562647e26c86d7e2239197dc90b447dc4e6cf7d3f37397d36d36a7d2c19b77cd2d2eb7c7748d37c696c817c45b7617c376e207c088cdf7beb928d7be11ee07bbcc2a87b8c3a637b78f9ed7b6b36727b6a94c37b1353157af8165b7af0adf17aecbf2a7ae098ff7a8f0a027a808d847a2ddffc79fd4a7279e5373679dcfad579cbbf4879baccb27906839a78fc3eb9
  | 6, 14 => 0x8a90f3578a71e7b58a6e00db8a5294e689b7e9ab899ab1318955cc278921a23c88f8e66888ebcae788d696c788b6ddf288a54dd588a00abd8884cad2884e998f8847cad2882bd408881e10da87c9e399879dc4f7878245b787613c02875c9fc48759805b8756ee268735fe3086eee22e86ee53f286c652a1867defec864adbad8649fc98863550b885d58be585c92b7c85bfb1f985a6dfa2859f625c85972e5d859703a08587a68e8587269d84f91ec584c50b8584bd147584a4658f84a28e2a847c7340846e9f15846abfbb83cd53da83bd106a83b994ca8398f88d83640519833ea177833ccb088321cf1582ed916982e5648582954d88824b88f582435bd3
  | 6, 15 => 0x944b10959449c4f39426b0f7940352b293a5f155938e4bc9938889679387f3139356fb899343bd6f930eec5892f8097f92e3794a92d7056692c49f5a92c0287b92425b84923b4d439206d98e91ff930791d02bb991c45f6691a67efe919d30bc919597429193c3f39183b67291563981913376dd910df69a908c45e39067e28e90571a8c903bb47e9022fe6390198aef900f5cd28fc3eaba8fa8cc388f68be378f46d1038f42f14c8f2c0d788ef91c858ee7445a8ebfe1518e124cfe8e03bf888df0019d8dc0c7a98db529bc8d9c7ce88d86d1408d5331338cf9d6728c22ca0a8c1fe6898bcca44d8bb440378b9bbe198b67f2148b47ad538af03ffe8ad473e4
  | 6, 16 => 0x9c79d4429c79a0d59c6bd0e49c64f7779c3e1d799c2f7d309bbd4d489b6f75cd9b6a65ea9b5df7729b5d5b049b44c8329b22b04b9afc5c499a9475c89a79e1599a5e15a89a2c86ee9a28a01499f75bf799ede88399b5081e9972bd209970388c996f2f4d9955506a9941429c993d5a91990f3f6698fb09d698f828169890d1ac9851512398465a7d984507759838bfd69769c8fa97584495972b49bc9728d2d0969b27b3969ade5896714162965db8e596599079962ced2c960467d69601fc7395efeff195dd315795a781e59597bde895917882957a51329569885d952d84f894e88503949861fc94627244946231ac945f04c8945ed843944edcc0944c28d9
  | 6, 17 => 0xa6411feca6402e78a625eec9a619ddb3a5e868b3a5e78c65a5e0f3d7a5a348c3a5860be7a55a74b0a52d92a2a43b190ca42185e1a413ad02a4081cc2a3e15030a3df32f3a3ce1eada3bdf1eba30fd076a2effbcfa2e3b6c8a2cac688a2875fbea2822732a2735fdda25d8f3aa258083ca256cb4da252df2ba1d60dc3a1550e8fa137312ea107b81fa0e6f21aa0b5ac7ca07a0ca7a074ef02a067309aa063a2f1a05598a7a04686a9a04044ac9fd921899fd456449fb483449f9736709f90bdbe9f7270f69f5d440c9f5933989eb5cfe19e7a808a9e687bc49e2917319dfb0e8b9dd25b2f9dbd4bc09d7792cf9d6fc8f59d07c8ca9ce920829cd3274e9ca68965
  | 6, 18 => 0xafbff875af93a127af6e41a5af51d5a9af2d102faebf4213aea2eb46ae40e6dbae2ec3cbae1a46bfade3b66aadd15b64adc437daadb5adc4ada5464aad98754aad8d5eedad5e3b4dad41bf5ead1ef860acf202e9acc45963acb904a5acb12fb9ac79d0f8ac37cd3bab92581bab6263abab3a9b2aaad92bafaabbbd70aab6fb82aa380085aa2b4798aa0c4fd3aa02a3b6a9f65c2ca9f38682a9caba47a994c2b6a98b4f42a9435ca8a88e404ea860090fa7ff474ca7e26ca7a7d8973ba7af5e17a791a954a7876473a7762b1ba76714d6a76625afa74832bda7402b2ea71fe79fa71550b8a6fe2c77a6dedfa7a6d91a4fa6d7d4a7a6a7236aa691ab5ca67597d1
  | 6, 19 => 0xb784a116b755253db74203acb7418188b72f1013b709cdf7b6b0e4e1b6502d27b630370ab62a24beb61306a2b5fee40cb5dd9537b5a988f9b5a724e5b587f407b57af67cb55163dcb51eae03b4ff49ecb4de47eeb4b5fce6b47a33c7b45f945eb4124c57b3ebe070b3e78333b340b565b2feb76db2f9fbd7b2e55436b2d771ebb2cad819b2ac420db29e3fddb27834beb2727b01b252d6bab23e9c82b22aedb1b20295ffb1fb0419b1b009b6b1acf4cfb1a8e9c8b19bbb52b1911e6fb190acfcb18b9d34b184f7d2b17b1642b15b8f5db158d1f0b1072594b0c28d96b09f589bb075012cb06b085db04bb348b04949e8b043c4f8b01037e0aff18c23afda4155
  | 6, 20 => 0xc1161de2c10baab8c0fb0f87c0ed9045c0d0eb67c0c38b97c094a830c07d2ccfc06994fdc0365962c02c271dc003e921bfecf632bfe76436bf818b26bf428c4bbf2582a5bf176b9dbecf8548be4b7f02be33f1f2be1a6529be19b542bde87088bd9f050dbd8dbf72bd84ffc2bd708139bd531483bd1e8435bd102daebcfc5e97bcf785dabcdb4307bcbad3a3bcb51456bca2df68bc82cd3abc61c022bc526b07bc11f6fabbdb6806bbac1ad8bb77577ebb6a425cbb1d02e4baecfa5abae1668cbaca3eaaba98ebccba7213bfba3f65f1b9f80dc2b9eea151b9e573e4b9d56744b98710abb95ebe7cb9075127b8d98466b8749894b7ed4b8fb7d870d8b7cc6bbe
  | 6, 21 => 0xcbec7053cbb96a99cb77e232cb6d6a53cb6cee0fcb5c7530cb5301bccabed861ca97bbfdca82e20dca6bfb37ca3df291ca30b0e2ca0c8e37c9dcccb0c9add605c8fd91fbc8f46d55c8e8569ac8e55ee7c8d6c0e0c8bfb56bc8aeb713c89b78fec861adecc81f49fac7d0b35ac7c2dff7c7af3e81c73f404fc7261422c71c2625c6ff2340c6afe9e5c6a7e2d5c68af379c65c189ec606effbc5de68a4c5cbebe2c5938cacc56ca22bc55c0656c4e4b633c4a7f3d7c487868fc4573584c444b9b7c429391cc42541b4c3a2eec4c3a02d64c37ab2adc2f26ad5c2d4eaadc271cc76c26fd132c20ef12ac1d01f48c1c6abd4c1b2f97ec183ea12c16c928fc14a5b8e
  | 6, 22 => 0xd46c1991d4573fa1d3f5221dd3e3d855d3dd6a0ad3ca4879d3bb1c89d3b30d2cd3988779d344a3cbd33551e6d3011eefd2faf011d2ce36d3d2a19f05d2594467d2534c70d24421bfd1f6441cd1d895e8d1cf1f7dd19883dbd17e3002d17dc8abd16d98b7d15bff66d15bca1bd12e9638d123383dd069b8bfd04f4769d046bf35d036affcd0327ce7cff0f89bcfc5b973cfc0d079cf84caf5cf6a6ca5cf6027c4cf44dd83cf3c2a5fceff9216ced6efc8ce6ca9d0ce18f1c9cdfd96b0cdeec567cdd72715cdd158b1cdc5c0efcd88d53dcd6f5d7ccd5f3f79cd391f2ccd34a37ecd1152c4ccefe047cce1b1b3ccd7cdbfcc9b7c2ecc7f8cedcc5fb16fcc5a1f5a
  | 6, 23 => 0xdec2fc49deba314fde8dd9a3de5554a4de29729cde274909de17d9c7ddeb58dfddbe194dddb835e9dd9afd6fdd2e1100dced4038dcde9eaedca9a128dc9f7f24dc8c2deedc68c8a8dc45d4f4dc3bf838dbeb0fa8db9d19bedb9a336ddb94e040db8c6a8edb7409d2db40e3c5da85435ada80909dda696530d9fc28ebd9db5950d9d5f427d9cb636ed9869a50d93df999d8f6c28dd8af0c8ed8997d34d88dc970d84718c9d801cf71d7ecf578d7b0afd5d7a547b1d7896a74d7884408d775e161d732f190d70c055fd6e942bbd6c3c278d643a811d634439fd62dfe99d6169237d5c70b38d5becfc7d562fa61d5620d4dd5218509d4fd6b31d49a26f2d48eede0
  | 6, 24 => 0xe83d2b9ce832a85be80f1eebe7e9e436e7e6f419e788c630e77744a5e74409ade735b330e731a210e720010ae6f02eeee6ea679ae6c6a498e6bd83fde6a3e1f4e689cb6ce67e61b1e66b32cee64b72b9e632b7aee6063958e5c296c6e5aaba0ee5a50fd1e59bb23fe598f35be572c578e546899ce52e107de4f4c95ee4d0671ae4c7f60ae47faa4ae45b3296e4595979e4162ea8e4098050e3f4a660e3e13b34e3918820e3433d8ae3120e08e24d63abe21c3aa4e1933521e16589fde1091038e0f50ecae0c609b9e08f45e7e0580566e04e7595e03b2f70e03a1d16e019a728e0063bfce0015e6edfccdaeedfb2d70adf3a7fd2df2355eadf1ac6fddf0a453f
  | 6, 25 => 0xf16f0b5cf15b797df14c7d6ff14485cff1365513f126c3acf118a607f0d93679f0d3738cf0b411e2f0afaa15f0a6e3aaf086e25bf06c1d22f054d6b3f0354225efeea7d8efde14fdefd04255efbc91e9ef990b2bef7652a0ef551625ef451470ef265ff7eec1b166ee80a626ee70bfd5ee1892baee086729edf5dd84eddcaf22edd0674eed73095eed559ca8ed2d446bed1ce0b4ecf0a546ecd78c36ec993de7ec793d68ec696376ec5fbc33ec550359ebf69771ebf5631aebc4e36eebc46f2cebbdf64feba47f2aeb9b5368eb735b7feb6d7619eaadadfeeaac87b0ea9b73f1ea915761ea645a55ea58f01ae9f56816e9d57298e9cf6fdfe950b0d4e8ee5800
  | 6, 26 => 0xfb42761cfb07b27bfaf1dc35fad479e1faaa67a9fa6726e9fa407ab6fa3207b8f9fd64c9f90e07c7f90b500df8ce71c0f8c7445ff8c43d05f8c23d90f8abbd26f891b54bf8830c60f882e6cff85503baf821d21ff7fc4e9ff7fb6bf1f7f7cad5f7de6ad3f791b0c9f73066ddf72fdda0f719df12f6f43cdcf6846db8f6782336f6561caff631ae11f6186c4ff58341b2f582fd0ff562720cf55a79e4f5565178f55268caf50128d5f4e73e58f496cb4af48d1ed8f4289207f40755ddf3521ca4f3336a6ff327fdeef32371f6f308f2f9f30819def305966ef2ef1263f2ecd598f2e0340cf2d68532f2993c92f23e2a50f1d2a76df1c933f9f19d343af1950e80
  | 6, 27 => 0xffe65423ffc422c2ffbed04cffacf1c7ff6cf4caff63f199ff62afe9ff4095affee8feb7fed977edfed5e288fec83c9efebfab31fe94fe9dfe858f6efe1b79eefe0fd99afe08e54afdf5ad07fdd331f3fdd2ea63fdae938dfdad6a20fd47ac96fd1cb711fcf7cf8afcd77fedfcb17198fc9d3e49fc7258b5fc3002f2fc194883fc0b8b9efc0a3966fbeef878fbdff09cfbb0d52efbb00253fba30bcafb872f22fb7326b3
  | 7, 0 => 0xf1d4f220ee46b7e0eaedc2b0e9dd9ce0e6bec110e239eb20df434990cfc97570cdc55ab0cb26ec30c9536490c6db15d0c5108db0c1f0e000bbdcae60b9a8fd50b8506bb0ad3837a0ab417a50a8f191a0a4423ee0a37662809559fcd092efea20916179c090f95ba089f33cb0889bb03086460ee07fa652907ca88f70758a4b0072cc772071954df06fc084b06edc883068b8800065beee505fd5b980580a2f7053de0eb0516515404d5ab2904b5c5ac04971f27048961b6041fd705041f65f1040f9ee503b6595c032f527402de112f028f89f3027df79d024753ff01f8b0d30143c5010142391700fce9f100d2cec200bf5a2e00ab104000a9b6ee00276699
  | 7, 1 => 0x1fce3c3a1fcdac661face0891f6655fc1e680e251e3f4d4a1e268b4a1dc4750a1d96888e1d919b581d51ade61ca116c71c6d42381c4fd5821c4d369a1babc2941b75ba961b27ec1c1abf489a1ab8ea191a8c5d501a3cac251a0e430b19a03eb41995accb18fbccf418cba8c4188fb2701872376218195e9a16be2ba416a993be16a849611660a9ab163e428714ba5037148099ea14791392145da40e1426c87513d2224a13bcccb013b45aae137a88fd1318f67212f56ad912718a3412518a1a123d766411f189ee11d001a611cf33d111ce637311bc967a1162bb26110e5d161109cf3b10ba07d310a735d6108d6dfb107e9cd91073d4a3106456270f6b9704
  | 7, 2 => 0x2bf829422be958a62b832bec2b60b1d12b5a38e42b3059cf2ae931522addca162ada44522ac462452aac4f872a9081922a70021029a703d029999734293ab39028f9ea3a28d748e828b66c2d28a752cd2859db8b2844556e280f9e2127f476ae27bd9fd727bc766a27a2dd1227935e962783a8672777f9d2271c0af926e9630d269d98d625f1c52f2527789824fc49b024de895924d092db2458c7552452cdc42427675d241d4e53241544ca23e17732233e2fb2228477082264100421bd913e216e015521635158215b60662151742e20cce04720c46e7420c36cd320bdcc172061d50f20426ff6203d2ca4203c839220349f492012dee11fe5ed231fd30aa2
  | 7, 3 => 0x3d4cb3413cc5ed543c87552c3bca0a203bb48dc83b4b41b53b2f7a493b2b78583ae7d0a73aca590b38ed936338d81a4f38a530ae3882791f38200cff3800e7bd37f376e33728610b3726a6e33702131136a436823686c9cc35f3c47c35ee7aef35a0434c35847f2a354283933499b06f348b3214347634cc34225f2a33cfe40333c0338b33ab47e93399ddb33397b4203380075e337bd49d32dbd398328c7aad3237c454320176c331fb38f831b123d5317830773155c7bc310d84d530f9371a30cbe07c30ad9865305e65283058c065302f7f702ff722cb2f7ab1342e672da42e5ce8c32dd41b8d2dd3b0c72da2f9af2d15b2c82cec9af42c7a8afd2c622507
  | 7, 4 => 0x4bba3a834afeec724a3cd3554a3abaf44a1f669f49f6935349f314bd49d7509b49aa6efd49a63be6496505ac4926913c490ff18948f3301948a738e648509f2348476cbe47cd49bb47b89e9c47970275478290824769b00847262b3a470a126f46e268c946bce88646aad186468a39f045ecefed45dd3277455ae285453eb0fa45315ed04509764244f56578443626984421c37643839dd5437ad2c4431ed64b4318d0d442e77b4a42d74538425f623e422a5d5741d1bbf6416bc30e4114ea4140cf7f42405b2760404afab33fe5749c3faa0f863f904bf93f594dd23f3fdaf63f08f0b43e3740d13e325e973e1787fc3e0563833df6bcbe3dc3e2e03d96b8da
  | 7, 5 => 0x5c64ad2c5c5f41475c5e339a5c49674a5c387eb15bfab1675bdd6f095b419de15b2cc3f15b03ac1d5acdc93c5ac0007d5aa9db335a9fccc95a2630c3592ec8b758f343c758c48c98589acb7d584e7c465795b1c45751c4b956e5014556b6aa0b56a42bcf566162e955e5e1475597d1b05547b9d855152d4e54ebfe0954d31b0053d9c15753c9293d533e89c1529f66c2528ae3b351f3fa1b51940cc75153fc53513ad299511376e150ce331750c8629350b4682e50835a55507949fc505828d05040efe95004196a4fed32064ec2265e4e0075444dbd02604d94237d4d7d67254d10a3b14cf333df4ce293504cd50d014c7f67984c2c42b44c06b8254bbb63f0
  | 7, 6 => 0x6e86f1a16e67fb316e1475e36d2c97716c6028536c1b06786bfca8066bd916aa6b63c46a6b528ff76b51130e6a7a24be6a10869769f57920698ccbd569312ed56863cb006833eab1672bcafc6710b3c066ef2b7866dbc04c66c32836668268046645b3a565fdd91265ea6b2765cf800f65b1cc9d65440bea651431fe64de2bae648dba396424cfef6403955063e804d862ec02f962c48a1a6222d9da61e3275261ae9954617cb57a613ba46160f571d2608d6d446059882c6058469f603a407f600317915fa7d13f5f8f9c1d5f634dc05ee98ae25ea5d7675e98b8775e3d3ec55e099f4d5df407db5db84c685d1606c25cf912485c9d32895c909a9e5c89eaf4
  | 7, 7 => 0x7ebdc4967e6f39f97e584d187e26d7447df19bd27d7db69f7d483bb77ce1ccf97cd795267c70acdb7c4e6ee57c30160c7c17866d7c12c6ab7c088cdf7bbdec157bbcc2a87ba446cd7b3afd9f7b301d977aee79cd7ae1cc027a9678c17a3f5b7a7a3e34e079a3ccf5793b92217925775678ed8fab78e5caf778247a4177f551e777c869c377a4d5ec7733446677161f9976d6d9ae769f308075cfafc575a50a60758f9198754f335c753e177d74cbf73073cc3af873c9d6b47333f1ae7306f3a572b011097270d7b87220167d720dae277202970771c04099717442d67147ddb070caec66709395f4704d82d86f5bd5f76f2c12466f1dcb1d6efccbdb6ebf6886
  | 7, 8 => 0x9224dfdb91a67efe9167163a914c0baa904ea41b901a8c909014d366900c538b8ffa387b8f8d75078f8d1c798e1a28ba8dc45a808d8a8fee8d69d10f8cd412cf8ca504ad8c2ce74c8c2983ba8c0b19048b9bbe198b5ee6068b5e8acf8af4ea4189fb9d2b89b7e9ab899b077d898ed1d7896d46be88b6ddf288a54dd5884a1a7e8756ee26871cce6686c24e33868fea9e8654e00085a4aeb3856bdd258533794e851cbea0850f19b084b43a9184a986b684941f588438049883cd53da83b40fc983673d738285997581e3a36a81e036f781c9af7b81752d298115ff0680b8d94280a0c4e6804e352d800c08e37fe38c177fba74437f2a880a7ed86a567ec4ae83
  | 7, 9 => 0xa13c7f5ea0ce4e93a0ca0feca05598a7a03727a69fa82ea49f8b53ff9f58456f9f4d40e79f47bbb29e7a808a9e0905099e0448249dcdfd5f9dc9e95c9d6fc8f59cd679fa9cc9eb919cb62c479c172ec79be0d8e19ba29a059b13b0519afd85b69afc5c499acb4d9c9ab8b7ce9ab057009a8677eb9a8478e99a2c86ee9a28a0149a14481b99eeea2499a208f7997ef51b9955506a9949cbf999330d2b992c389698c0fff49847b04f983672d6980c8a49978f8c23977d3d9c9716e5d696d76d9f96a2744c95fd810195efeff1957a513295267c5e94f982ed94f7acee94f0857b94c9b8e9945f04c893dd017f93d864889387f3139329d65f9306df01922d4f2d
  | 7, 10 => 0xb2d0f0e0b190acfcb17e4e9cb1679528b151fdb6b0d55eebb0c1e12ab01eb719b01037e0afa94676af2d102faec04cbbae9f33ceae7dab5fade3b66aadbee75dadb5adc4ad78ba00acfc9db3acfa5fb3acc109e7ac724a76abf8c158abd1ce00abadfb45aba19132ab94c7c8ab083cc7aad70a0aaaca9169aab824efaab6fb82aaa2ac27aa472735a9a272cca98c50e3a9578f43a9399454a9219e7ba9050f13a835d4b7a7e72ad3a77d2f0ea73c887fa66b02e7a5e78c65a5bbe715a547fd17a52eefeda4ce7f55a49b422ba45ad57fa3e15030a3bdf1eba33b3f73a326021fa2c412e4a28dee75a264a4c8a2421a9da228bd1ea223f2b0a1e0e7dda1537116
  | 7, 11 => 0xc3f5a761c3c4d2fec39557abc32c5e84c3210f03c300d66fc2605d6dc216fef1c200fca8c1e72d5ec1c7ad75c1b5758fc18aba8dc11f18b5c0913df2c0804dacc0689cc3c0446056c021465fc003e921be855e35be713df6bdc03678bdb3e450bd8d1813bd531483bd27e8bbbd1e4c92bd158983bca54e74bc97c672bc770586bc434c84bc2d8309bc1b571dbbd0007fbb8024b6bb1d02e4baf3eb10ba963ebeba4012e6b9fe2550b9cdc7a0b990d910b96f932cb9586fefb8bf053ab8b91c13b8660fa5b7f033fdb7760c77b74b3e38b74203acb6c4d658b676c421b665dce9b630370ab511a1d5b4b799afb4b100a1b43a8cbdb4368c92b3f83c3eb32ec8b4
  | 7, 12 => 0xd4a036c4d3e3d855d3c8b82fd37a265ed3460116d33551e6d2af5e8dd29d4c98d27b6f78d1fce127d1f178f1d16d98b7d14559c6d0fa61ccd0bfbff8d04f4769d04b8feecff0f89bcfcea77fcfab6502cf3c2a5fcf14380ccefdef5bcec24d60ce6ca9d0ce5e7691ce22c4f4ce1679b9cdffe65ccd974070cc576b08cc42b533cc3398d0cbf350a5cba5222acb54035dcafd6bbdcaf3b50fcaed8b23caae8294ca472c2aca3c7572ca33a57dc9b9ab2ec927175ac9202378c85a12cdc8261d77c74e1866c74069bcc73f404fc730abb0c71353fdc5dfd410c5c1d921c54f379bc54ce7a6c54bd80dc5475b0fc4edefccc4dd8ad6c4cc410ec4421c25c40e18f6
  | 7, 13 => 0xe26f020fe26bf825e1933521e16a1d4de15485dbe1470e65e1077c27e0cf511de09dfbcce04f2be7e0015e6edf690edfdf1ac6fddeee27ecdeba314fde5fb41fde5f78ecde274909de00f521ddfaecbadde2ecacddba8595ddb835e9ddb3e078dd53a166dcccb1b4dcc7593ddcad4c27dcaa4c93dc657821dc3bf838dc2d1153dc07c560dbfb497ddbcd980cdbacb6aadbab524fdb7409d2db399693dafbf2fedab80af6da86b7b4da1fed82d9a4faf1d9a2ad71d93dbef1d8e0665fd8d80e0bd8d24cefd8b486f5d8af0c8ed70322bed6cc3d42d69a3c28d62ae13dd6046ff9d5fe3bfcd5ca0780d5c7ae39d5bfeeb8d5944037d541c232d5067746d4d32304
  | 7, 14 => 0xf2bf0bd8f2b3260af2aa8548f2a2b254f226975ef2184e9af1cbaba3f1ca359af101ad9ef0e60ae7f0cdc61bf050fcfcf002dfd9efea776eefa6e514efa45349ef860791ef3a9821ef0811efeecf8610ee4d150fee2bd2d8ee0a67adedc85178ed80b709ed66da21ed559ca8ec993de7ec8750edebfb57f7ebf69771ebcf3f33eba48d01eaf7c09eeae4bbcbeaddbe6fe9e711a8e9bd5441e920290ee909a3aee8f85e2ae8e3d4aae8937318e86fb3aee74409ade700d508e6c6a498e6a3e1f4e67e61b1e65e2186e64adac5e5e68811e5c8a6d5e5bf0f32e56514f8e4fb287ce4bbaa12e47e11c5e4716d0fe3b8f07de3638e9fe34b1fe9e334c597e27d7739
  | 7, 15 => 0xfffb26d5ffbd0a64ff9b4bc7ff7b92f2ff63f199fed5e288fe6ceccffda0718afd53b015fcf7cf8afcee17a1fcd77fedfc3620f5fbdf5e92fbd1083dfbb216adfb75c936fb643083fb579f69fab50422fa9f5b04fa6726e9fa63ce06fa4b085dfa42ca62fa0265aef9bc3353f978b0ddf91bc0fbf8e49492f8d00aecf85e3d53f7f7cad5f7d55f41f78bea83f76d0a1af6a2d07af69b10b1f6782336f672b767f67123f6f62e76c6f5ef3d0af5aafe1cf5577ae5f5565178f5013eedf50128d5f4e98e04f48b452bf3d8ea4af365d986f32371f6f2efe03b
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597de274909ddba8595d3c8b82fc730abb0c4cc410eb01037e0adbee75dabd1ce00aab824efaab6fb82a93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804e352d75a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc348b321433cfe403317830772ff722cb2b3059cf28b66c2d20c46e741c4fd582108d6dfb106456270cb26ec3089f33cb02de112f
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x55ff55ff0000000055555555000000005500550000000000444444440000000033333333000000000f0f0f0f0000000000ff00ff000000000000ffff
  | 0, 1 => 0xffff000000000000ff00ff0000000000f0f0f0f000000000cccccccc00000000aaaaaaaa00000000aa00aa0000000000888888880000000077777777
  | 0, 2 => 0x33330000333300000f0f0f0f0f0f00000f0f00000f0f000000ffffffffff000000ff00ff00ff000000ff000000ff00000000ffffffff00000000ffffff00
  | 0, 3 => 0xf0f00000f0f00000cccccccccccc0000cccc0000cccc0000aaaaaaaaaaaa0000aaaa0000aaaa000055555555555500005555000055550000333333333333
  | 0, 4 => 0xffffffff00000000ffff00ffffff0000ffff0000ffff0000ffff0000ff000000ffff000000000000ff00ff00ff000000ff000000ff000000f0f0f0f0f0f0
  | 0, 5 => 0xcc00cc00cc00cc00aa00aaaaaaaaaa00aa00aa00aa00aa005500555555555500550055005500550033003300330033000f000f000f000f0000ffffffffffff
  | 0, 6 => 0xff00ffffffffff00ff00ffff00ff0000ff00ff55ff55ff00ff00ff00ff00ff00ff00ff0000000000ff000000ff000000fc00fc00fc00fc00f000f000f000f0
  | 0, 7 => 0x50505050505050503ff03ff03ff03ff03033333030333330303030333333333030303030f0f0f0f030303030303030300ffffff00ffffff00ffff0000ffff00
  | 0, 8 => 0xc0ccccc0c0ccccc0c0c0c0ccccccccc0c0c0c0c0c0c0c0c0a0aaaaa0a0aaaaa0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a05055555050555550505050555555555
  | 0, 9 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f000f000f0f0f0f000000000f0f0f000f0f0f000f0f00000f0f00000f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f000f000f000f00
  | 0, 10 => 0xf5f0f5f0f5f0f5f0f3f0f3f0f3f0f3f0f0fffff0f0fffff0f0ff0f00f0ff0f00f0f0fff0f0f0fff0f0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0f0fff0fff
  | 0, 11 => 0x2222222222222222115511551155115511331133113311331111555511115555111111115555555511111111111111110fff0fff0fff0fff0ff00ff00ff00ff0
  | 0, 12 => 0x3333000033330000333033303330333033223322332233223300330077007700330033003300330030303030f0f0f0f0303030303030303022222222aaaaaaaa
  | 0, 13 => 0x3333333377ff77ff33333333777777773333333333ff33ff33333333333333333333333333003300333333332222222233333333000000003333330033333300
  | 0, 14 => 0x33773377777777773377337733773377333f333f333f333f3333ffff3333ffff3333cccc3333cccc333333ff333333ff33333333ffffffff33333333cccccccc
  | 0, 15 => 0x44cc44cc44cc44cc444444444444444444004400440044003f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c33ff33ff77ff77ff33ff33ff33ff33ff33cc33cc33cc33cc
  | 1, 0 => 0x55555050555550505555444455554444555500005555000055505550555055505544554455445544550055005500550054545454545454545050505050505050
  | 1, 1 => 0x55555555777777775555555555ff55ff555555555555555555555555550055005555555550505050555555554444444455555555000000005555550055555500
  | 1, 2 => 0x555f555f555f555f5555ffff5555ffff5555aaaa5555aaaa555577775555777755555f5f55555f5f555555ff555555ff55555555ffffffff55555555aaaaaaaa
  | 1, 3 => 0x770077007700770066666666666666665f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a575757575757575755ff55ff55ff55ff55aa55aa55aa55aa5577557755775577
  | 1, 4 => 0x88888800888888008888808088888080888800008888000088808880888088808800880088008800808080808080808077ff77ff77ff77ff7777777777777777
  | 1, 5 => 0x8888cccc8888cccc8888cccc888888888888aaaa8888aaaa88888c8c88888c8c88888888aaaaaaaa888888888888888888888888880088008888888800000000
  | 1, 6 => 0xa000a000a000a00099999999999999998c8c8c8c8c8c8c8c8c8c8c8c888888888a8a8a8a8a8a8a8a88ff88ff88ff88ff88cc88cc88cc88cc88aa88aa88aa88aa
  | 1, 7 => 0xa8a0a8a0a8a0a8a0a888a888a888a888a800a800a800a800a5a5a5a5a5a5a5a5a0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a000000000a0a00000a0a00000
  | 1, 8 => 0xaa00aa0000000000aa00a000aa00a000aa008800aa008800aa000000aa000000a8a8a8a8a8a8a8a8a8a8a8a888888888a8a8a0a0a8a8a0a0a8a88888a8a88888
  | 1, 9 => 0xaa80aa80aa80aa80aa55aa55aa55aa55aa22aa22aa22aa22aa0aaa0aaa0aaa0aaa00aaaaaa00aaaaaa00aa00aaaaaaaaaa00aa00aa00aa00aa00aa0088008800
  | 1, 10 => 0xaaa0aaa0aa00aa00aaa0aa00aaa0aa00aaa0a0a0aaa0a0a0aa88aa88aa88aa88aa88aa88aa00aa00aa88aa8888888888aa88aa00aa88aa00aa888888aa888888
  | 1, 11 => 0xaaaa8800aaaa8800aaaa8080aaaa8080aaaa5555aaaa5555aaaa0000aaaaaaaaaaaa0000aaaa0000aaaa000000000000aaa8aaa8aaa8aaa8aaa0aaa0aaa0aaa0
  | 1, 12 => 0xaaaaaa88aaaaaa88aaaaaa00aaaaaa00aaaaaa00aa00aa00aaaaa8a8aaaaa8a8aaaaa0a0aaaaa0a0aaaaa000aaaaa000aaaa8888aaaa8888aaaa888888888888
  | 1, 13 => 0xaaaaaaaaaa00aa00aaaaaaaaa8a8a8a8aaaaaaaaa0a0a0a0aaaaaaaa88888888aaaaaaaa88008800aaaaaaaa55555555aaaaaaaa00000000aaaaaaa0aaaaaaa0
  | 1, 14 => 0xaaaaaaaaaaffaaffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0aaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaaaa0aaa0aaaaaaaaaa88aa88
  | 1, 15 => 0xaaafaaafaaafaaafaaaaffffaaaaffffaaaaffffaaaaaaaaaaaabbbbaaaabbbbaaaaafafaaaaafafaaaaaaffaaaaaaffaaaaaaaaffffffffaaaaaaaabbbbbbbb
  | 2, 0 => 0xafafafafaaaaaaaaababababababababaaffaaffaaffaaffaaffaaffaaaaaaaaaaffaaaaaaffaaaaaafaaafaaafaaafaaaeeaaeeaaeeaaeeaabbaabbaabbaabb
  | 2, 1 => 0xbbbbbbbbbbbbbbbbbbbbbbbbaaaaaaaabbbbaaaabbbbaaaabbaabbaabbaabbaabb33bb33bb33bb33bb00bb00bb00bb00babababababababaafafafafafafafaf
  | 2, 2 => 0xc8c88888c8c88888c3c3c3c3c3c3c3c3c0c0c0c0c0c0c0c0c0c0c0c080808080c0c0c0c000000000c0c00000c0c00000c000c000c000c000bbffbbffbbffbbff
  | 2, 3 => 0xcc00cccccc00cccccc00cc00cccccccccc00cc00cc00cc00cc00cc0088008800cc00cc0000000000cc000000cc000000c8c8c8c8c8c8c8c8c8c8c8c888888888
  | 2, 4 => 0xcc88cc88cc88cc88cc88cc88cc00cc00cc88cc8888888888cc88cc00cc88cc00cc80cc80cc80cc80cc44cc44cc44cc44cc33cc33cc33cc33cc0ccc0ccc0ccc0c
  | 2, 5 => 0xcccc000088880000cccc000000000000ccc8ccc8ccc8ccc8ccc8ccc888888888ccc0ccc0ccc0ccc0ccc0ccc0cc00cc00ccc0ccc088808880ccc0cc00ccc0cc00
  | 2, 6 => 0xcccccc00cccccc00cccccc00cc00cc00cccccc0088888800ccccc0c0ccccc0c0cccc8888cccc8888cccc888888888888cccc3333cccc3333cccc0000cccc0000
  | 2, 7 => 0xcccccccc88808880cccccccc88008800cccccccc44444444cccccccc33333333cccccccc00000000ccccccc0ccccccc0cccccc88cccccc88cccccc8888888888
  | 2, 8 => 0xcccccccccc00cc00ccccccccc8c8c8c8ccccccccc8c88888ccccccccc0c0c0c0cccccccc88cc88cccccccccc88888888cccccccc88888800cccccccc88888080
  | 2, 9 => 0xccccccccccffccffcccccccccccccccccccccccccccccc00ccccccccccccc0c0cccccccccccc8888cccccccccccc0000ccccccccccc0ccc0cccccccccc88cc88
  | 2, 10 => 0xccfcccfcccfcccfccceecceecceecceeccddccddccddccddcccfcccfcccfcccfccccffffccccffffccccccffccccccffccccccccffffffffccccccccdddddddd
  | 2, 11 => 0xdcdcdcdcdcdcdcdccfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fccffccffccffccffccffccffccccccccccffccff88ff88ffccffccff88aa88aaccffccccccffcccc
  | 2, 12 => 0xececccccececcccceaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaaeaeaaaaaeaeaaaaae0e0e0e0e0e0e0e0dddddddddddddddddddddddd55555555ddddccccddddcccc
  | 2, 13 => 0xeecceecceecceecceecceeccaa00aa00eeaaeeaaeeaaeeaaeeaaeeaaaaaaaaaaee00ee00ee00ee00ee00ee00aa00aa00ececececececececececececcccccccc
  | 2, 14 => 0xeeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeee00000000eeeecccceeeecccceeeecccccccccccceeeeaaaaeeeeaaaaeeeeaaaaaaaaaaaaeeee0000eeee0000
  | 2, 15 => 0xf00ff00ff00ff00ff000f0f0f000f0f0f000f000f0f0f0f0f000f000f000f000f000f000f0000000f000f00000000000f0000000f0000000eeeeeeeeeeeeeeee
  | 3, 0 => 0xf0c0f0c0f000f000f0c0f000f0c0f000f0a0f0a0f0a0f0a0f0a0f0a0f000f000f0a0f000f0a0f000f080f080f080f080f050f050f050f050f030f030f030f030
  | 3, 1 => 0xf0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f00f0ff0f00f0ff0f00000f0f00000f0f0000000000000f0e0f0e0f0e0f0e0f0c0f0c0f0c0f0c0f0c0f0c0f080f080
  | 3, 2 => 0xf0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f00f0f0f0ff0f0f0f000000000f0f0f0c0f0f0f0c0f0f0f0a0f0f0f0a0f0f0f000f0f0f000f0f0f000f000f000
  | 3, 3 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f0f0f0f0c0c0f0f0f0f0f0f0a0a0f0f0f0f0f0f00000f0f0f0f0f0c0f0c0f0f0f0f0f0a0f0a0f0f0f0f0f000f000
  | 3, 4 => 0xf0fcf0fcf0fcf0fcf0faf0faf0faf0faf0f5f0f5f0f5f0f5f0f3f0f3f0f3f0f3f0f0fffff0f0fffff0f0f0fff0f0f0fff0f0f0f0fffffffff0f0f0f0f0fff0ff
  | 3, 5 => 0xf5f55555f5f55555f555f555f555f555f3f3f3f3f3f3f3f3f3f3f3f333333333f3f33333f3f33333f0fff0fff0fff0fff0fff0fff0f0f0f0f0fff0f0f0fff0f0
  | 3, 6 => 0xf8f8f8f888888888f8f8f0f0f8f8f0f0f8f88888f8f88888f8f08800f8f08800f8888888f8888888f8008800f8008800f5f5f5f5f5f5f5f5f5f5f5f555555555
  | 3, 7 => 0xfaaafaaafaaafaaafaaafaaaaaaaaaaafaaaaaaafaaaaaaafa00fa00fa00fa00fa00fa00aa00aa00fa00aa00fa00aa00f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0
  | 3, 8 => 0xfafaf0f0fafaf0f0fafaf0f0f0f0f0f0fafaaaaafafaaaaafafaaaaaaaaaaaaafafa0000fafa0000faf0faf0faf0faf0faf0faf0aa00aa00faf0aa00faf0aa00
  | 3, 9 => 0xfc00fc00f000f000fc00fc00cc00cc00fc00cc00fc00cc00fafafafafafafafafafafafafafaaaaafafafafaf0f0f0f0fafafafaaaaaaaaafafafafa00000000
  | 3, 10 => 0xfcf0cc00fcf0cc00fcccfcccfcccfcccfcccfcccf000f000fcccfcccccccccccfcccccccfcccccccfc00fc00fc00fc00fc00fc00fc00cc00fc00fc00f800f800
  | 3, 11 => 0xfcfcccccfcfcccccfcfcccccf8f88888fcfcccccccccccccfcfccccca8a88888fcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0fcf0fcf0cc00cc00
  | 3, 12 => 0xfcfcfcfcf0f0f0f0fcfcfcfcccccccccfcfcfcfca8a8a8a8fcfcfcfc88888888fcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcf0f0f8f8f0f0fcfcf0f0f0f0f0f0
  | 3, 13 => 0xff000000ff000000ff00000000000000fefefefefefefefefefefefeaaaaaaaafe00fe00fe00fe00fcfcfcfcfcfcfcfcfcfcfcfcfcfcccccfcfcfcfcf8f8f8f8
  | 3, 14 => 0xff00fc00ff00fc00ff00f000ff00f000ff00f000f000f000ff00cc00ff00cc00ff00cc00cc00cc00ff00aa00ff00aa00ff00aa00aa00aa00ff0000ffff0000ff
  | 3, 15 => 0xff00ff00fa00aa00ff00ff00f000f000ff00ff00cc00cc00ff00ff00aa00aa00ff00ff0088008800ff00ff0055005500ff00ff0000ff00ffff00ff0000000000
  | 4, 0 => 0xff00ff00ffffffffff00ff00ff00ff00ff00ff00ff00f000ff00ff00ff00cc00ff00ff00ff00aa00ff00ff00ff000000ff00ff00fc00fc00ff00ff00fa00fa00
  | 4, 1 => 0xff88ff88ff88ff88ff88ff8888888888ff55ff55ff55ff55ff55ff5555555555ff33ff33ff33ff33ff0fff0fff0fff0fff03ff03ff03ff03ff00ffffff00ffff
  | 4, 2 => 0xffaaffaaaaaaaaaaffaaffaa00000000ffaaff00ffaaff00ffaaff00ff00ff00ffaaaaaaffaaaaaaffaaaaaaaaaaaaaaffaa0000ffaa0000ffa0ffa0ffa0ffa0
  | 4, 3 => 0xffccff00ffccff00ffccff00ff00ff00ffccccccffccccccffccccccccccccccffcc0000ffcc0000ffc0ffc0ffc0ffc0ffaaffaaffaaffaaffaaffaaff00ff00
  | 4, 4 => 0xffeeffeeffeeffeeffeeffeeaaaaaaaaffccffccffccffccffccffccff88ff88ffccffccff00ff00ffccffccccccccccffccffccaa88aa88ffccffcc00000000
  | 4, 5 => 0xfff0fff0f0f0f0f0fff0fff0aaa0aaa0fff0fff000000000fff0ff00fff0ff00fff0ff00ff00ff00fff0f0f0fff0f0f0fff0f0f0f0f0f0f0fff00000fff00000
  | 4, 6 => 0xffff000088880000ffff00000000ffffffff000000000000fffcfffcfffcfffcfffafffafffafffafffafffaaaaaaaaafff0fff0fff0fff0fff0fff0ff00ff00
  | 4, 7 => 0xffff0000ffcc0000ffff0000ffaa0000ffff0000ff000000ffff0000fcfc0000ffff0000fafa0000ffff0000f0f00000ffff0000cccc0000ffff0000aaaa0000
  | 4, 8 => 0xffff0f0fffff0f0fffff0f0f0f0f0f0fffff00ffffff00ffffff00ff00ff00ffffff0000ffffffffffff0000ffff00ffffff0000ffff0000ffff0000fff00000
  | 4, 9 => 0xffffaa00aa00aa00ffffa0a0ffffa0a0ffff8888ffff8888ffff888888888888ffff5555ffff5555ffff555555555555ffff3333ffff3333ffff333333333333
  | 4, 10 => 0xffffcc00cc00cc00ffffc0c0ffffc0c0ffffaaaaffffaaaaffffaaaaffff0000ffffaaaafafaaaaaffffaaaaaaaaaaaaffffaaaa00000000ffffaa00ffffaa00
  | 4, 11 => 0xffffccccffff0000ffffccccfcfcccccffffccccccccccccffffccccaaaa8888ffffcccc88888888ffffcccc00000000ffffcc00ffffcc00ffffcc00ffff0000
  | 4, 12 => 0xfffff0f000000000fffff000fffff000fffff000ffff0000fffff000f000f000ffffeeeeffffeeeeffffeeeeaaaaaaaaffffccccffffccccffffccccffff8888
  | 4, 13 => 0xfffffcfcccccccccfffffcfc00000000fffffafafffffafafffffafaaaaaaaaafffff0f0fffff0f0fffff0f0ffff0000fffff0f0f0f0f0f0fffff0f0aaaaa0a0
  | 4, 14 => 0xffffffaa00000000ffffff00ffffff00ffffff00ffff0000ffffff00ff00ff00ffffff00aaaaaa00ffffff0000000000fffffcfcfffffcfcfffffcfcf0f0f0f0
  | 4, 15 => 0xffffffff000000ffffffffff00000000fffffff0fffffff0fffffff000000000ffffffccffffffccffffffcc00000000ffffffaaffffffaaffffffaaaaaaaaaa
  | 5, 0 => 0xffffffff55ff55ffffffffff55555555ffffffff55005500ffffffff44444444ffffffff33333333ffffffff0f0f0f0fffffffff00ff00ffffffffff0000ffff
  | 5, 1 => 0xffffffffaaa0aaa0ffffffffaa88aa88ffffffffaa00aa00ffffffffa8a8a8a8ffffffffa0a0a0a0ffffffff88888888ffffffff88008800ffffffff77777777
  | 5, 2 => 0xffffffffc0c0c0c0ffffffffbbbbbbbbffffffffaaffaaffffffffffaaaaaaaaffffffffaaaaaa00ffffffffaaaaa0a0ffffffffaaaa8888ffffffffaaaa0000
  | 5, 3 => 0xfffffffff0f0f0f0fffffffff0f00000fffffffff000f000fffffffff0000000ffffffffeeeeeeeeffffffffccccccccffffffffcccc0000ffffffffcc00cc00
  | 5, 4 => 0xfffffffffff0fff0ffffffffffccffccffffffffffaaffaaffffffffff00ff00ffffffffff000000fffffffffcfcfcfcfffffffffafafafafffffffffafaaaaa
  | 5, 5 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffaaaaffffffffffff0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xa264173ce899617c3
  | 4, 0, 0 => 0x27e9617c28d000aa264474f640029d9951d3d90009fa4173ca34002899620667d0009fa416211c4002899057c46d000a2641819e740028a9060675500099202538f6400289906067650009fa415f11c40027e905d04510009fa41470594002415f11c04529c9057c474aa5
  | 4, 0, 1 => 0xa72415f11d28d400a7266474f64a76899057c47567e905b25f11d50027e9057c4a50009f97c4702540027e9057c1e929da2a415f11d5
  | 5, 0, 0 => 0x27e905d2510f650028a9060678d9f50024167d420d01150027e905cf538c95002418199f4f8115a72415f14e474f660029f906066514250027e90606538bc50027e9620667caa50027e9059f4750a50020667d420941150027e906065389c5002417e59f538f650027e9057c475055aa29d99a06538f66002727bd9f474f65
  | 5, 0, 1 => 0x2415f11d28c1150027e8199f508255002416251d3d81150027e905d267d4250027e9059f2a83e5002a4905f867d425002979fa41748f65a72418197c538aa60027e905cd5f0f650027e906066214250027e9057c49cc950027e5f11d234255002949fa415f12b5002417499f2a81150027e9060667d2959fa41819b35f14e6
  | 5, 0, 2 => 0x27e9060667cb650027e9060667c7750027e905d2454aa50027e9a2066314e50027e905fc6654e50027e905da5f0aa50027e9060367d4250027e905d167cf650027e9057c474bd50027e90586474f650027e905d267caa50027e9051d28c5950027e9059f5083450027e9060667d3e50027e95e415f0f650028a9fa41819e75
  | 5, 0, 3 => 0x27e905aa5083450027e9060679cec50027e9060667d5a50027e9060667d4050027e9060673caa50027e966415f0a350027e9057c474a350027e9057c474d450027e90589474f650027e9062e5f14e50027e8199f538dd50027e906066254250027e9057c474be50027e9060667c9e50027e905cf474f650027e9057f538f65
  | 5, 0, 4 => 0x27e8194213c255002415f11d0440b50027e9057c474a050027e9059f50c3450027e906006594e50027e9057c2a87950027e9657c468f650027e9060667cb459fa66905fc5f14e60027e90582474aa50027e905d267ce150027e749153d82550027e9059f3d87850027e8ee0667d4250027e9057c474bf5002729060667d425
  | 5, 0, 5 => 0x27e905d5474f650027e9d24167d4250027e99241474f650027e9057c474a150027e9054213c3450028a9fa417499f50027e905d25f0a350027e906064f84f50027e906066654250027e9057c4740650027e99979474f650027e9051d3d85650027e9057c4751c50027e906067799f50027e9057c4dcc95000009fa415f11c4
  | 5, 0, 6 => 0x27e905d2444f650027e9057c5091c50027e9059f4749f50027e9057c4740b59fa66906065f14260027e8199f538955002727bd9f538e650027e90606754aa50027e905bc474ba5002949fa416251d50027e90590474f650027e905d2454c950027e905bf474b750027e5f0f61e42550027e905d23d87c50027e905d22a84f5
  | 5, 0, 7 => 0x2418199f4941150027e8f57c474f659fa417499f2a86c60027e9051d2a85950027e7f17c5382550027e906062d04f50027e9054e3d85859fa415f179474a360027e9c241818aa50027e9617c474f650027e90585474c950027e9057c324795002415f11d2a8115a767e9057c474a369fa418199f5085a60027e905d267cec5
  | 5, 0, 8 => 0x27e9060667d255002729057c538c950027e905d24548d50027e9057c474d850027e905fb5f14e50027e67d4e3d83850027e9057c474aa50029f9060678caa50027e474f61642550027e9057c4d8f650027e7c19f538f650017c474f60941150027e8199f3d87350027e8e20367d4e50027e9057c4a0f650027e9057c5091d5
  | 5, 0, 9 => 0x27e905d25f0aa50029d9057a474f65002418199f1b81150027e9057c4acaa50027e8198d538f650027e9057c5083450027e906065f13e5002418199f3d87050027e90589474a350027e5f11d3d8255002415f11d3241150027e90589474d450020667d4e3d82750027e8197c5082550029d99606538f650027e905eb67caa5
  | 5, 0, 10 => 0x27e9057c474c95002418199f4701150027e5f12b3d82550023d7e17c538f659fa41819b267d4e6002a899206538f650027e9057c4750f50027e8f9fc67d4e50027e9057c2347950027e905f35f0f650027e905fc5f11c5002727bd91538f650027e96e418199f50027e9057c474e150027e9057c4acd850027e9051d324595
  | 5, 0, 11 => 0x27e906064944f50027e905e72a83450027e8199f2b8255002949f97c474255a767e9057c474aa6002418199f5389050027e9060667c645002a88d60667d4250027e819e72a82550023d7e198538f65002729057c474f650027e9057c4748250027e9060667c6e50027e905fc5f11d50027e906067919f50028a9fa415f11d5
  | 5, 0, 12 => 0x27e905d2454c350027e905fc5f1425002415f11d2341150028a9060667d3b50029f9fa41748aa50027e9057c474ec5a768a906065f14e69fa669057c474a360027e9060667d1c50027e8fa0667d4250027e9057c4acc950027e9059f5643450027e9059f5f11c59fa415f179474aa60027e905c95f11d50027e906062a83b5
  | 5, 0, 13 => 0x27e67d420d0255a767e9057c474c960027e8199f4f82550027e906061b84f50027e9057c3d87550027e94a415f11d5002729060667d3850023d7e19f51cf65002418199f5081150027e9d9ef67d425002358097c538f650027e9051d234595aa27e9997c474f660027e9059f474b25002949057c474e950027e9557c474db5
  | 5, 0, 14 => 0x27e9057c474ef50027e6251d3d82550027e906064704f50027e9060667d4250027e9057c474e350027e905d85f0f650027e905d75f0f650027e9059f4f83450027e7499f2a82550027e906065084859fa41819b55f14e60027e90589474aa59fa415f11d3d85a60027e9057c4748d50027e9060667c6f50027e9057c5391c5
  | 5, 0, 15 => 0x27e9059f5683450027e9057c5b4a350027e9057c440795002418199f4ec0850027e9057c4a8f650027e905fc5f06c50027e9060664542500241749153d81150027e9057c4747d50027e905f5474f65002899060667d1b50028a906064ec4f50027e9057c4ac8d50027e5f11d28c2550027e9060667d4550028a9060667c715
  | 5, 1, 0 => 0x23d7e19f538c95002727bd7c538f650027e9059f484f650027e906066714250027e905ce5f0f650027e8ee066594e50027e90606458f650027e905fc6154e50026e9060667caa50027e906065f1255002418194213c1150029c9057c474f650027e906315f14250027e9057c474eb50027e905904d8f650027e905153d83e5
  | 5, 1, 1 => 0x27e905bd5f11d50024167d4e3d83650027e9060667cac50027e9060667d4350027e9820667d2f59fa669057c474aa60027e9057c474e250027e905d2454f65002418199f4f0f65002415f0f61e41150027e9060067d425002869fa415f11d5002368199f538f650027e90589474c959fa415f11d3d85e60027e906066a9425
  | 5, 1, 2 => 0x27e906065f06e50027e906066154250027e9057c474c35a2a7e9059f5f11d60027e90582474f650028d9fa415f11d5002a89d269538f650027e905d265cf650027e906065084f50027e905f767caa50027e9060667d2c50027e904f61e45950027e9057c5d91d50027e9057c5a94e50027e90606764a35002899fa415f11d5
  | 5, 1, 3 => 0x27e9057c538355002358099f538c950027e905fc5385950027e906063d87b50029c99a06538f650027e9057c474e650027e906067a1145002418199f538ea5002899060667d3b50023d7e19f474f65002727bd9f4dcf65002a88d57c474f65002417f17c5381150027e9060667d3550027e9cdef67d4e50027e9057c3d8795
  | 5, 1, 4 => 0x27e905f45f0aa50027e905ff67d4e50027e905fc5f14e5002a4905f867d2550027e5f11d2a82550027e906067719f50027e905894748d5a767e99a41474f6600241474f61641150028a906065f13b50027e9057c4751050027e9057c46ca350027e9060679ca350027e906065f11c50027e9057c474df5002949fa41749155
  | 5, 1, 5 => 0x27e9057c4747e50028a9060679d3b50027e906065085950027e9059f4943450027e905d263cf650027e905fc6614e50027e9057c5b11d50027e8194e3d85450023d7e19f538ef5002415f11d3d81159fa41819b467d1d60027e8199f494255002418197c508115002949fa415f07950027e9060679ca050027e9620667ca35
  | 5, 1, 6 => 0x27e9057c4749a50027e905d2454bd5002415f12b3d81150027e9058549cc950027e90606764aa50027e90606785425aa29d9057c474f660027e9957c474f650027e9059f538ce50028a96a418199f5002358099f474f650027e9051d3d85950027e9059f4287950027e9057c470f650028d905f85f14e50027e8e2066714e5
  | 5, 1, 7 => 0x241819e72a81150027e8199f1b82550027e905da5f0a350027e8f5fc67d4e50027e9057c48cf650027e5f11d3242550027e905d267ca359fa41819b567d1d60027e905be5f11d50027e9052b3d8595002727bd9f538c950027e8199f4c4f650027e9a6418194250027e9057c474f650027e9057c4aca450027e906065f1425
  | 5, 1, 8 => 0x27e9057c5acaa59fa669060667d4260027e9060679d4250027e9057c4acf65002418194e3d85150027e9059f5389950027e9060667d3f5002949fa41474595002949fa415f11c50027e905d267ca050027e905c55f11d50027e9059f1b83450027e90587474f650027e9060667c7a5002949057c4741150027e90606661425
  | 5, 1, 9 => 0x27e9060667cae5002949fa415f11d50027e9060667d385002989057c46cf650024181995538f65a267e9059f5f11d60027e9060679caa50027e9ae066314250027e9057c28c7950027e9059f4703450028a8199f4ec2550027e9060667d4150027e905893d87950027e906175f11d50027e9062467d1c50027e8199f470255
  | 5, 1, 10 => 0x27e905d067d4250027e9060667d5950027e8f60667d4250028a9059f4ec345
  | 6, 0, 0 => 0x2418199f538e10458009fa41819ea63cf660029f99e418194e3d98009fa065f14e234256002949060667ce91b18009fa2567d1d3d82560027e9060667d4e35d8009fa558199f36c6c60027e9060667d4213d8009fa41819df67cc060024167d4e3d8340458009fa415f11d3d8aa60027e8199f47cf60958009fa0667d4e1f82560027e9060667d76475800a527e9060667d486
  | 6, 0, 1 => 0x27e9d1ef67d4e3d98009fa418199f570aa60027e9060667d4e3618009fa06538f6120256a527e99a418199f539c00a127e9060667d4e60029a9060667d764ed8009fa4167d4e1f83460027e9060667cf61d98009fa418199f5390960027e9060643c6c13d800a527e9060679d4e60024167d5c3d8340458009fa5d906063d84f60027e972418199f5398009fa418199f538aa6
  | 6, 0, 2 => 0x27e9060667d1d30d8009fa418199f3d86a60027e906065f11d325800a367e9060667d1d60027e9060667d253d98009fa418199f5390160029d9fa415f11d3d9800a92417e19f538f660027e9060667caa1158009fa418198a538f6600294906067219f5398009fa418199f3d8466002418199f5390f0458009fa41819df67c8d60027e9057c5388d0d18009fa418199f538946
  | 6, 0, 3 => 0x27e9057c5e51d3d98009fa0667d4e2682560027e9d9ef67d4e3258009fa618197c4c0f660027e905d267d4e3d98009fa41819b9538a260027e906063246c13d800906066254e3d81160027e906066454e2a9800aa2748d59f538f660027e9060667d4e40d8009fa0667d4e3d82460027e9054e3d8480d18009fa41819d467cf660027e906065384f02d8009fa4167d7c3d8796
  | 6, 0, 4 => 0x27e906315f14e2a98009fa41819bf538ba6002949fa418199f4dd8009fa067314e2e82560027e906065f54e3d98009fa418199f5c54e60027e905da5f14e3d9800a2a418199f5381160027e8199f538f60958009060667d4e324116002929fa418199f539800a527e9ae066314e60027e94a418199f1b1800a4e7e9060667d4e60027e9060667cf61e58009fa41819b6538f66
  | 6, 0, 5 => 0x27e905d2539153d980090606538aa13c116002a88d60667d1d3d98009fa418199f5390060027e906067bd9f5098009fa768f59f538f66002949fa3d8199f5398009da727bd9f538f660027e9060667c8d1b18009fa0667d5c3d82560027e906256251d3d98009fa4167d4e26834600241819fc67d4e0458009fa418a606538f660027e9d99f538f60e58009fa4167d4e4142d6
  | 6, 0, 6 => 0x27e92e0667d4e2158009fa418199f538e160027e9060667d1d3998009fa41819d35f0f660027e906067a99f28d8009fa418959f474c960027e905cc538ba0d1800905aa538f60d01160027e9060667d765098009fa418199f5914e60027e90606480f613d8009fa415f14e3d82f60027e9059f538f60d18009061967d4e3241160027e906315f14e3618009060667d4e208116
  | 6, 0, 7 => 0x27e90606538c91218009fa418559f538c96002948199f53825045800a52869060667d4e6002949fa418199f51d8009fa598199f4c0f660027e81991538f60958000027e8199f508255aa27e9059f5f11d3d9c009fa4181986538f660027e906066a94e2a98009fa41819373d84f60027e9059f570f60d18009f99f538c90d02560027e9060667d4e3f18009fa418199f53cf66
  | 6, 0, 8 => 0x27e9060667d424c18009fa41819cf538f660027e9060667ce31b18009fa418194e5084f60027e9060667d1d37d8009fa067159f5382560029fa5241819945398009fa418199f5390f6000009fa418199f4f969da527e906065f14e7002a894a358199f5398009fa4180d9f538f660027e91e06538f612d8009fa3d8194e3d84f60027e9060667d4e1118009fa418199f538356
  | 6, 0, 9 => 0x27e9060667d762a9800a924185df867d4e60027e9060667d50019800aa2358199f5388d6002869060667d4e2258009fa418199f46ca36002949059f538340458009fa415f11d3d86c60027e8c57c538f60958009fa418197c538be60027e9059f538b10d1800906067259f5381160027e90591538f60d18000027e9059f5083450027e9060667d4e2b58009fa418199f659426
  | 6, 0, 10 => 0x27e906065f14e3518009fa417f19f5f14e60027e9060667cef1b18009fa418197c49cf660027e905c567d4e0d18009fa415f11d3d8c960027e9060667ca01f98009fa4185e0667d2560027e906067997c3d98009fa418419f538c96000009fa417499f2a94009fa418199f4751060027e906066254e3d98008194e3d84f0941160027e9060651cf613d8009fa418199f538e46
  | 6, 0, 11 => 0x27e906065f0aa1b18009fa41819fc67d4e6002a4a52417e19f5398009060667d4e3b01160027e9057c538f61e58009fa418199f3d86e60027e9060667d4e3ed8009054e3d84f0d01160027e8199f474aa0958009fa066a94e3d82560028a9fa418199f5398009fa418199f538c960027e906065f14e28d8009fa41819ea67ca060027e906388199f5098009059f539050d0116
  | 6, 0, 12 => 0x2558199f538db0458009fa41819c7538ba60027e9061967d4e3258009fa418159f538f660027e8199f2a8250758009fa418199f5388260027e9060667d4e2298009fa41819f467caa60027e90606538aa13d8009fa418199f538c66002949fa418199f1a98009fa41819d6454f660027e986418199f28d8009fa178199f5382560027e9060667d5c3258009d24167d4e3d8116
  | 6, 0, 13 => 0x27e905a9538f60d18009fa418199f55cf660027e906066e14e2a98009fa41819b767d4e60027e906197f19f5398000027e90589474f650027e90606538d813d800a527e905d267d4e60027e906066754e3d98009059f5f11d3d81160027e9060667d4e45d8009fa3b8199f538f660027e906066094e2a98009fa4167d1d2a8346002729060667d4e3d98009fa416a94e3d8346
  | 6, 0, 14 => 0x27e9060667d4e42d8009fa418199f5091469fa658199f5f14e3d9c00a527e8199f538256002418199f3d8630458009fa418199f538d260027e9060667d4e431800a92417e14e3d84f60027e906062a84f1158009fa416a95c3d83460027e906066454e3258009fa4185d9f5383460027e9d9ef67d1d3d98009fa418199f5b4aa6002949fa418199f1e58009fa4181981538f66
  | 6, 0, 15 => 0x27e9060667d4e211800aa67e9060667d426002418199f538f902d8009fa41819c067d4e60027e9060667d4e3c58009fa4167d1d3d85960027e906065f14e281a8a9fa418de0667d4e70027e906067e19f4958009fa418199f5388760027e906066154e2a98009fa418199f539046002418199f474f60458009fa418199f5390d60027e906066ed9f5398000027e9057c474a35
  | 6, 1, 0 => 0x28d906067e19f5398009fa418199f43c5f60027e9060667d1d1f98009fa065f0f61b02560027e906063d87913d800a527e9059f53834600272906066454e3d98009fa418199f508e960027e906067c59f5398009fa418c57c538c960027e906067259f5398009fa417494e3d84f60027e8199f53905095800906065f14e0440b60029a9fa415f11d3d98009fa418199f5b11d6
  | 6, 1, 1 => 0x2529060667d4e0458009fa4167d4e4143460027e9060667d0e1b18009f99f474f60d02560027e9060667cf60f1800a1a7e9060667c6c6002949fa4167d5c0d1800906066854e3d80d60027e906065f11d2358009fa418197c5380660027e99a065e54e3d98009fa418194e3d85660027e8194e3d84f0958009fa418199f470f66002418194e3244f0458009fa619060667ca06
  | 6, 1, 2 => 0x27e9060667d4e3b18009fa41819d5538f660027e9059f571050d18009fa41538f613c3460027e9060669d4e3d98009fa418c17c538f660027e90606474f61218009fa41819aa538c960027e9d9ef67d4e235800a527e9060367d4e60027e992418194e3d98009fa415f0f61b03460027e9060667d4e16d800a2a418199f4ecf660027e906066654e3d98009fa418188d1b04f6
  | 6, 1, 3 => 0x2949060667d4e3a5800a527e906066254e6002a49fa415f11d3d98009fa4181990538f660027e9060667d761b18009fa558199f538db60027e9059f5389a2098009fa508199f538db60027e9055c3d84f0d18009fa066154e3d82560027e9860667d302a98009fa418199f5f14260027e90606538e113d8009fa41819bf538b760027e9d24167d4e3d98009060667d4e234116
  | 6, 1, 4 => 0x27e9062567d1d235800906067a99f2a81160027e9a65d906063d98009fa418194e43c4f60027e9060667d1d2698009fa418199f5e0a360027e9060667d4e321a7e9664167d7c474f670027e906066f14e2e98009fa4182d9f3d86360027e906065f10f1b18009fa41819cc67d426002418199f4acf60458009fa41819ea510f660027e976418197c3d98009fa4167d7c474f66
  | 6, 1, 5 => 0x27e9057c475153d9800a924167d4e3d83760027e93a0667d4e36d8009fa41819cc474ba6002418199f508f60458009fa4690606538f660027e9060667d243d9800a527e9060667c6e60027e9060667d1d3d98009f99f5388d0d02560027e9060667d2b2918009fa418ca0667d4e6002879fa418199f5398009fa418199f3d86360027e976418199f3818009fa416154e3d8346
  | 6, 1, 6 => 0x2949fa416a94e0d1800a367e9060667c6c60027e9ae3a8194e3d98009fa749059f538e560027e9060667d233d980090e0667d4e3d80f6002415f14e474f60458009fa418199f5ccf660027e90606538f615d8009fa418660667d4260027e906065f14e02d800a7e7e90606798f660027e8199f474c9095800a5e7e906067a8f66002418199f538e30458009fa418194e234486
  | 6, 1, 7 => 0x27e9060667d4e27d8009fa418199f538c06002a59fa417f19f5398009fa7090606538f660027e93e418199f539800a2a7e906065384f60027e90606538c913d8009fa416317c474f660029a9060667d3b3d98009fa41819da67ca36002949fa3b8199f5398009fa416a94e3d83060027e906358199f5098009fa418199f30c6c6002949ca418199f5398009fa418197c3246c6
  | 6, 1, 8 => 0x27e9054e474f61658009fa41819ed67caa60027e9060967d4e3d98009fa749059f4d8f660027e906066451d3d98009fa416a94e4143460029f90606799943d98009fa4184a0667d4e60027e94a418199f5398009fa418699f474f660027e906067f14e13d8009fa418199f5a4aa60027e906067a99f5098009fa4167d1d324346002418199f538ef0458009fa41819ad67caa6
  | 6, 1, 9 => 0x27e9060667d4e3458009fa418199f538086002418197c538aa0458009fa4167d7c4acf660027290606538f613d8009fa418199f4eca360027e9859f4c0f60d1a9d9fa418199f538c970027e90619538c913d8009fa418199f5e0a06002418199f538f60518009fa418194e2084f6002949060667d1d0458009fa415f11d3d88d69fa417499f538f61b1c009fa418299f474f66
  | 6, 1, 10 => 0x27e9420667d4e3118009fa417499f538bd60027e906066c19f5398009fa418c57c474f66002a88d60667cf61b18008d60667d4e3d80060027e9060667d272a98009fa4181985538c960027e9860667d303858009fa41819e667caa60027e906067159f4758009fa418199f3d84769fa418199f538f6169c009fe418199f538f660027e9060667cf60618009fa418199f5388d6
  | 6, 1, 11 => 0x27e906067a99f2a98009fa4186585538c960027e8f6065f14e3d98009fa418194e2a85960027e9060667ce61b18009de418199f538f66002418191d3d84f0458009fa418199f2a87e6002418199f4ecf600d8009fa418197c4dcf660027e9060667d2b3d9800986418199f2a81160027e9060667d5c2358009fa669057c474f66002949fa065384f095800a527e9060667d1c6
  | 6, 1, 12 => 0x27e9060667d4e38d800a527e9d24167d4e60027e9060667d4e3798009fa415f11d3d8ba60027e9060667d423d98009fa418197c5394260027e9060667d4e2a58009fa41819aa474f660027e906066454e2358009fa41819a5538f660027e9060667d6b2a9800a527e9054e13c3460027e906065754e3d98009fa41819c95384f6a527e9ae418199f475c00a527e906066654e6
  | 6, 1, 13 => 0x28e9fa418199f5398009fa41819ea454aa60027e906268199f5398008197c538f60941160027e906065f1473d98009fa415390513c3460027e97a418199f3d98009fa418199f4eca060027e906066d59f5398009fa4185e0667d1d60027e9060667d4e24d8009fa408199f538f660027e9057c5391d3d9800a7e41819e3538f660027e9060679d9f2a9a7e906066b97c538f67
  | 6, 1, 14 => 0x27e9060667d3e3258009fa418199f538ef60027e9060667ca31e58009fa0667d4e350256002869060667d4e0458009fa418199f5389760027e8199f49cf60958009fa418c57c5388d60027e9059f539053258009fa0667d533d81d60027e9860667d303258009fa067999f3d8256002949fa4167d7c4758009fa41819d2454f66002869060667d4e0198009fa619060667d426
  | 6, 1, 15 => 0x241819df67cf60458009057c538f60d01160027e9060667d4e1f58009fa418b17c538f660027e8f6066614e3d98009fa749054e3d84f6002418194e2344f0458009fa418199f510aa6002949fa418199f18d8009fa0667d4e28c2569fa6b8198c538f6235c009fa499060667caa60027e90606538ec13d8009fa769060667d4260027e9060667d1b2a98009fa4167d4e3d8316
  | 6, 2, 0 => 0x27e9060667caa1698009fa418199f5393260027e8199f2a86c0958009fa41819a0538f660027e9059f49cf60d18009fa558194e36c4f60027a9060667d4e3d9800a52418199f5081160027e905f667d1d3d98009fa06538f61642560027e905e667cf60d18009fa418c57c4acf660029f9fa418199f509800a527e9060667d1d6002989060667d1b3d98009fa417f57c538f66
  | 6, 2, 1 => 0x29aa52418199f4ed8009060667d765381160027e9060667d4e3c18009fa6990606538aa6a527e99a418197c539c009fa418199f4750560027e906067a59f3d98009fa417ad9f538f660027e9060667d4e33d8009fa4167d4e28c3460027e906066a94e235800a967e9060667d4260027e9057c474f613d8009fa418197c538aa60027e9059f538d40d1800a52418194e3a44f6
  | 6, 2, 2 => 0x27e9060667d4e3ad8009fa067a9153d8256002758d60667d4e3d9800a92417e17c538f660027e90606474f613d8009fa3f8199f538f669fa418199f538f6171c009fa4167caa1b03460027e986418199f2a98009fa41538f61643460027e906063d86313d8009fa418199851cf660027e906067959f5398009fa418197c538d860027e9060667d4e3fd8009fa417a9d2454f66
  | 6, 2, 3 => 0x29a906064ecf613d8009fa418199f5bca36002418199f3d86c045a9f9fa6690606538f670027e8199f538a00958009060667d782a81160029a9060667cf61c58009fa0667d303d81760027e906067059f5398009fa4181993538f660027e9057c5392b3d98009fa41819d45f0f660027e9d9ef67cf61b1800a72418199f538f660027e9060667d4a2a98009fa41819ea67ce16
  | 6, 2, 4 => 0x2418197c538c90458009fa4181985474f660027e99a066314e3d9800a36418199f5381160027e982418199f5098009fa41819ab67cf660027e906066254e3518009fa418197c3d87960027e906066614e2a98009fa5d9060667caa6000009fa415f11d2a94009fa417a9153d83460020667d4e0941102da949fa418199f5385a7a767e9060667d1d3d9c009fa417497c538f66
  | 6, 2, 5 => 0x27e9060167d4e3d98009fa418199f49cc960027e9059f538a00d18009fa418199f1f86c60027e9060a474f613d8009fa0667d1d234256002949fa418199f4ad8009fa61905d267cf66002a99fa388199f5398009fa41819e667cc960027e8199f538250198009fa4167d4e2c03469fa418199f538f6179c009fa52906065384f6002418199f538c30458009fa065f14e3d8256
  | 6, 2, 6 => 0x29d906065e94e3d98009f99f3d86c0d02560027e906067359f3d98009fa418194e2344f60027e9060667d4e4098009fa418199f4e4f669fa418199f538c9175c00a92417e198538f660027e9059f570b00d18009fa418199f5390e60027e906065f08d1b18009fa418199f5388360024167d4e0d01102d800a1a7e9060667d4e600294906168199f5398009fa698194e3d8256
  | 6, 2, 7 => 0x27e906063d86c1218000027e9060667d2550027e9060667d4e3898009fa418659f49cc960028a9fa41819ea67d800a527e9060667d4260027e9059f4748d0d1800a867e906066594e60027e90606538c91658009fa41819e7538aa60027e9059f538340198009fa417bd7c474f660027e9060667d785098009fa418760667caa60027e9060677d9f3d98009fa415f14e3d8346
  | 6, 2, 8 => 0x27e9062567cf61e58000027e5f11d3d82550027e906067a8aa13d8009fa418199f5d94e60027e9d9ef67d4e3998009fa418199f538056002418199f4ecaa0458009060667d4e2ec116002989fa415f11d3d9800a267e9060667d4e6002949fa415f14e4758009fa41819bd67d4e60027e906064acf613d8009fa415f15c3d83460027e9a641538f60d18009fa418197c538e16
  | 6, 2, 9 => 0x27e90606508f613da9d9fa6b90606538f670027e906067a915325800a7e418194e3d85260027e8f60667d473d98009fa558199f538966002418199f538e60458009fa418197c5390f60027e906066154e2358009fa416994e3d83460027e8199f43c6c0958009fa4d8199f538a560027e906067a8f61f18009fa066614e3d82560027e9760667cf60958009fa418199f538416
  | 6, 2, 10 => 0x27e9ae066314e2a98009fa4167d0f1b03460027e9060667d782a98009fa416614e3d83460027e95e418199f3d98009fa5d9059f3d83460027e9e2418199f5398009fa415f130474f660027e906067e19f5098009fa418195e3d84560027e90606799c967d8009060667d1d28c1160027e9060667c9a1b18009fa418194e38c4f60027e906067094e2e9a7e9060667d4e2a8677
  | 6, 2, 11 => 0x27e9057c5b51d3d98009fa0667cc91b02560027e9060667d4e23d8009fa418199f5093b60027e90606538ef13d8009fa415f11d3d8b760027e9060667d372a98009fa0679d4e3d82560027e9060667cf61ad8009fa066314e3d81560027e90606730ba1b18009fa416a14e3d83460027e9060677dc567d8009fa0667d4e0940b6002418199f538e90198009fa418199f3d86c6
  | 6, 2, 12 => 0x27e9060667d4e2198009fa4167d4e0d00b60027e906067f17c5398009fa418519f538f660027e9a6418194e3258009060667d4e370116002949fa418191d13d8009fa418199f518f660027e9060667d4c3d98009fa559060667d426a767e9057c5391d3d9c009fa3d8199f538aa60027e9060667d4e30d800a2a7e906065f14e60027e906065f14e325800a367e9060667d4e6
  | 6, 2, 13 => 0x272906065f14e3d9800a923d7e19f538f660027e9060667d4e1018009fa41819913d86c69fa415f1795391d3d9c009fa418194e3d83b60027e9060667d4e29d8009fa418657c538c960027e9860667d302358009fa418197c5388260027e906066694e3d98009fa4167cc91b03460028a9fa619060667d8009fa41819da67caa60027e905e7538f60d18009fa418199f560f66
  | 6, 2, 14 => 0x27e906067159f1b1800aa2358199f538f660029d906066514e3d9a9d9fa418197c538aa70027e9060667d4e3f58009fa41819ea67cec60027e98641818aa13d8009fa41819ea444f660027e9059f6251d3d98009fa4a9060667d4e60020667d4e2a8250458009fa418199f51caa6002949060667c6c045a7e9060667d4e43c8d70027e9060667d4e26d8009fa418194e3d84c6
  | 6, 2, 15 => 0x24167d4e2a8340458009fa418199f3346c60027e8199f4dcf60958009fa4181998538c960027e906315f0f61b18009fa418ba0667d4e6002418197c474f60458009fa5d9060667cc96000009fa415f11d3254009fa4183d9f474aa69fa418199b5f14e3d9c009fa4167d7c474a360027e9060667d3b2a9800a7e4181994538aa60027e9060667d4e2ed800a527e8197c538256
  | 6, 3, 0 => 0x2949fa415f14e0d18009d9ef67d4e3d81160027e9ad8c538f60d1800a3e7e9060667d4e69fa418197c5e54e2a9c00a7e7e905d2538f660027e906067257c539800906063d86c13c1160027e9060667d1d3518009fa418199f538d960027e9060667d4e3998009fa415f11d3d859600294946418199f539800a62418199f4ecf660027e9060667d60235800a92417e19f51cf66
  | 6, 3, 1 => 0x27e906066a8f61b18009fa0667d4e32c2560027e906067651d3d98009fa418191d3d85969fa41819ea67caa1b1c009fa415f11d3d8e960027e9060e8199f5398009fa418199f56cf660027e8199f539420958009fa4167d373d83460027e98a418199f5398009fa4167cf61e4636000009fa418199f1b94009fa599060667ca360027e9060667d1d28d800a527e9060677d9f6
  | 6, 3, 2 => 0x27e90606600f61b18009fa418199f5393e6002a4905f867d4e2a98009fa418199f3d83d60027e8199f51cf60958009fa418119f538f660027e9060667d4e37d800a567e9060667d4e6002869fa418194e13d8009fa418199f474bf60027e9057c539050d18009fa41819e7538c960027e906065f94e3d98009fa6f9060667cf660027e8f59f538f60d18009fa418199f539076
  | 6, 3, 3 => 0x2418959f474f6045800a527e906065084f60027e9060667d4e441800a7e066514e3d82560027e90606538f61898009fa418197c538ec60027e98e418199f2a98009fa418199f538dc60027e9060677cf613d8009060667d4e1f81160027e906066454e3998009fa4167d4e5083460024181994538f60098009fa4185e0667c6c60027e8fa0667d4e3d98009fa418199f3d8af6
  | 6, 3, 4 => 0xa7e7e9ae418194e325c009fa417f17c538f660027e956065f14e36d8009fa418199f2a87960027e9660667d1a3d98009fa749a641538f660027e906066d94e2a98009fa418199f49c8d60027e8199f538db06580067d4e3d8340941160027e905d267d4e2a98009fa4167d473d83460027e906067999f235800905f867d4e3d80160027e9d2415f14e3d9800906065f14e234116
  | 6, 3, 5 => 0x27e906065388d1658009060667d1d0440b60027e9860667cf61d18009fa41538f61644860027e9060667d4e2998009fa418199f474a060029f90594538f60d1800aa27e9060667d426aa27e99a065f14e3d9c009fa0667d4e2a82560027e906065d94e13d80090606538f6120116002949fa418199f1b18009fa418199f538b260027e986418199f3b1800a52418197c538e96
  | 6, 3, 6 => 0x27e9059f538aa0d18009fa418199f4740660027e9060667d1d471800a6e7e9060667d426002949fa418199f5198009fa418199f4dcc960027e906065f11d3d98009fa418199f4146c60027e8199f538d80958000027e9060667d1c50027e906065f0f618d8009fa769057c538c96002418199f544aa0458009fa417317c474f660027e9060667d4e3418009fa6b8198c538c96
  | 6, 3, 7 => 0x27e905895391d3d98009fa418199f474a16002418199f5389a0458009fa767bd9f538f669fa619060667caa1b1c009fa418199f558f660027e9d25d9059f3d98000028a9060667d3b50027e906063d86c13d8009fa6990606474f660027e8199f538fe06d8009fa739060667d4e60027e8f60667d4e3258009fa41819782a84f6002a47e19f538f60958009fa418194e3d8496
  | 6, 3, 8 => 0x27e9060667d421b98009fa418d57c474f660027e9059f539010d18009060667d4e3d8116002729060667d373d98009f9d267d4e3d82560027e90606538c313d800a367e906065384f60027e906067a9152358009fa41819c2538b760029a906065f13b3d98009fa418657c474f660028290606538f61358009fa417599f474f660027e9059f570aa0d18009fa4167d4e360346
  | 6, 3, 9 => 0x27e9060667d4e2918009060667d5c3d81160027e9059f539030d1a7e9560667d4e36c8d70020667d4e324250458009fa41819c467d4e60027e9060667d473258009fa418199f5b14e6002a8a52358199f5398009fa41819dd67cf660027e94a418197c5398009fa418199f3d86860027e8199f3d879095800aa20667d4e3d828600241819cc538ba0458009fa415f14e474a36
  | 6, 3, 10 => 0x27e8199f2346c095800a7e4181994538c960027e9057c538f61218009fa4181998474f66a767e906065f14e325c009fa418199f5388c60027e9a652906065398009fa41819153d83a60027e9060667d1f3d98009fa418199f5387e60027e90606614f61b18009fa418960667d426002819059f538f60cd8009fa417a97c474f669fa4167d7c474f6235c009fa418199f5bcaa6
  | 6, 3, 11 => 0x27e9a6418194e235800906066454e3d8116000009060667d420454009fa418199f2a87160027e67d4e3d8340958009059f538c90d01160027e906067599f2a98009fa418199f538f760027e9060667d553d98009fa4181989538aa69fa418197c538f6169c009fa418197c5388d60027e9062567d1d3d98009fa4167cf61e43460027e9d9ef6454e3d9800a2a7e9060667d3b6
  | 6, 3, 12 => 0x27e9060667d512a98009fa415f11d46cf6600241819c567d4e0458009fa41819e7474f660027e906067a97c2a98009fa418194e3984f60027e9060667d1d02d8009fa4167c8d1b03460027e67d5c3d8340958009fa618e60667cf660027e906065f12b3d98009fa418194e3d84860027e8199f538e10958009fa418193b2a84f6002a88d606538f613d8009fa417f99f538c96
  | 6, 3, 13 => 0x27e8199f538ad0958009fa418199f508066002729060667d4e2a98009fa416a94e2a83460027e9060667d42471800a92417e19f538c960027e906065f1423d98009fa0667d4e43c2560027e906025f14e3d98009fa4167d4e384346aa29d9060667d4e3d9c009fa418191d28c4f60027e9960667d4e3d9800906315f14e3d8116002949fa3e8199f5398009fa5d94a418199f6
  | 6, 3, 14 => 0x2949fa417f17c5398009fa41819cc5389d60027e9060667d5f2358009fa6b9060667d4260027e9059f538f60898009fa4187d9f474f660027e9060667d4e2698009fa418199f5d0aa60027e9060667d42045800a6a41819e74ecf660027e906065390713d8009fa41819985388d60027e976418199f2358000027e9057c4748d50027e906065f14e38d8009fa41819a4538f66
  | 6, 3, 15 => 0x27e9c6418199f2a98009fa418197c538ef6002418199f474aa045800906066a94e3d8116a7e7e9ae418191d3d9c009fa41819da444f660027e90631538f61658009fa418199f538f660027e905d267d4e3258009fa4167d4e43c3460027e8199f538f6099800a7e41819c96514e60027e9060a538f61218009fa748f59f538f660027e9060667d6e5398009fa066254e3d8256
  | 6, 4, 0 => 0x27e9060667d5c3d98009fa41819f5538f660027e9060667caa1a5800a2a7e8199f5382560027e906067a19f5098009fa0667d4e3242560027e9061967d4e2698009fa41819be67d4e60027e9060667d222358009fa418720667cf660027e9060667cc91e58009fa619057c474f660027e906067314e2e98009fa6b8194e3d85560028d9fa418199f4f98009fa41819af67d4e6
  | 6, 4, 1 => 0x29f9fa415f11d3d98009ba418199f538f66002949fa418186c13d8009fa418194e3d81660027e819fc67d4e0958009fa417e17c538c960027e90a0667d4e3d98009fa41819e75388d60027e90589538f60d1800a6a5a9060667cf660027e9da415f11d3d98009fa588199f474f66002949fa418197c475800906178199f5381160027e9ae066311d3d98009fa418199f548f66
  | 6, 4, 2 => 0x27e9060667d4e2c58009fa4181991538f66000009fa418199f5094009ca0667d4e3d82560027e6a94e3d8340958009fa418199f4ecec60028a9fa4167d4e0d18009fa418199f5382e60027e9060667d673d98009fa4167d4e3243460027e956388199f5398009fa1967d4e324256002949fa767bd9f5398009fa3d8199f474f660027e8199f538820958009fa06538aa13c256
  | 6, 4, 3 => 0x27e906218199f5398009fa418199f538e560027e9054e2a84f0d18009fa418199f538f360027e9260667cf619d8009fa4167d1d3d86360027e9059f570c90d18009fa418199f4a0f660027e9060667d42475800a2a418199f4ecaa69fa418199f538e3235c009fa417f19f5383460027e986418197c2a9800a52418199f5381160027e9060667cf61c9a7e9060667d423d88d7
  | 6, 4, 4 => 0x2418197c3d86c0458009fa418799f538f660027e9059f55cf60d18009fa418199f538cd60027e906315f14e3d98009fa767bd4e3d84f6002418199f539050458008199f474f6094116002729059f538f60d18009fa749059f538aa60029c906065f14e3d98009fa41819c567d4e60027e9060667d4e3598009fa4181998538ef60027e9059f538820d18009fa4183d9f538a36
  | 6, 4, 5 => 0x27e9060667d4e2398009fa418199f4dc8d6002949f99f53834095a7e99a415f14e474f670027e9060667d4e3058009fa418199f4d8f660029f906066511d3d98009fa4167d7c474aa6002418194e3d84f0458009fa067259f5382560027e905aa5f14e3d9a9d9fa418197c474f67002949fa418959f475a7e906066317c538aa7002418199f538110298009fa6b8198c5388d6
  | 6, 4, 6 => 0x27e906065387e13d800a1a7e906065f14e60027e906066a94e3d98009fa417f99f474f660027e9060667caa18d8009fa418199f5092f6002949fa418194e1218009fa3d8199f5388d60028a9060667d4e3a58009fa418199f28c6c60027e906066254e3258009fa418199c538f669fa418197c5ed4e3d9c009fa4167d4e4103460024167d1d3d8340458009fa418199f3506c6
  | 6, 4, 7 => 0x27e9060667d1d3618009f94e3d84f0d02560027e906066a95c3d98009fa41819fb67d4e60027e9060667d945098009fa4185e0667d4e60027e9060677d7c3d98009fa41819a9538f660027e9060067d4e3d98009fa4181980538f660027e90625474f613d8009fa41818f61b05960027e905c967d4e0d18009f99f539050d02560027e966418199f2a98009fa418199f474aa6
  | 6, 4, 8 => 0x27e9d19f538f60958008199f5388d0941169fa66906065f14e2a9c009fa418199f51c8d60027e9ae066314e38d8009fa3c8199f538f660027e906067814e3d98009fa418197c538e260027e905f767d4e3d98009fa0667d4e3b0256002949060667d4e02d8009fa418199f5954e6002949fa418197c5098009fa418199f2a81d60027e9060679cf62a9800906066154e3d8116
  | 6, 4, 9 => 0x27e67d7c474f6095800a7e7e906067a8aa60027e905a7538f60d18009fa418197c5d94e6002948199f538e9095800a7e41819945388d6a7e7e8f60667d4e3d9c009ca418199f538c960027e905aa538c90d1a989fa4167d7c474f67002949fa415f11d3d98009fa41819bd5f14e6002a4905f867d1d3d98009fa415f178474f660029a9060667d3b2a98009fa4188d9f474f66
  | 6, 4, 10 => 0x9fa418199f538aa169c009fa5567d4e36c346002418199f1b01102d800a527e9060667d5c60027e9060d67d4e2098009fa0667cf618c2560027e9060667d4e2218009fa418920667d4260027e9060667ca01b18009fa41819ea454c360027e905d267d1d3d98009059f5388d0d01160027e9060667cf62d58009fa4167d4e3b03460027e9059f474f60a9800a527e9060667d4e6
  | 6, 4, 11 => 0x27e9060667c6c0198009fa417e17c474f66000009fa41749153d94009fa418199f5380a60027e906065f0f61b18009fa41819cb67d4e60027e906065f1782a98009fa418199f51ca960027e906065389a13d8009fa3d8199f538ef60027e9060667d4e415800a524167d4e3a43460027e905da5f11d3d98009fa0667d1d3d82560027e9060b5f0f61b18009060667d1d324116
  | 6, 4, 12 => 0x2a4905f867d4e2358009fa539060667d4e60028d9fa418197c539800a527e906066454e60027e9060667d420958009fa69906063d86c6002418199f538ca0458009fa4167cf618c3460027e906066494e3d98009fa418199f4acaa60027e9060667d5c4158009860667d303d81160027e9060667d493d98009fa418194e3d84f60027e9060667d4e4198009fa418199f508346
  | 6, 4, 13 => 0x27e9060667d2b3618009fa41819cc6594e60027e9057c4ed1d3d98009fa418195c3d84f60027e9060667d4236d8009fa41819d267caa60027e906066e54e2e98009fa41819ba67d4e60027e8194e3244f0958009fa4181984538f660027e906065f14e30d800a6a0667d3b3d8256a527e9060667d42235e8a9fa418199f5f14e70027e906066094e3d98009fa4167d1d3d8346
  | 6, 4, 14 => 0x27e906067cd9f3d98009fa41819cc538b760027e905d267d4e2358009fa689060667d4e6002a38d60667d4e3d98009fa619060667cc360027e906066894e3d98009fa418199f508aa60027e94a0667d4e0958009fa559057c474f660027e906067f19f4718009fa418199f474e160027e90606759113d98009fa418199f51cef6002808199f538f608d8009fa41819b8538f66
  | 6, 4, 15 => 0x294906065384f0458009fa418199f538b360027e8199f5388d0958009fa418199f4750f60027e9d24167d4e3258009fa418194e3d8506000009fa418194213d4009fa418199f43c6360027e906066154e3d98009fa418199f2347960027e9057c5391d2a9800a167e9060667d4e60027e9054e3244f0d1800a527e906315f14e60027c9060667d4e3d9800a6a4167d3b3d8346
  | 6, 5, 0 => 0x27e9059f538c92098009fa4181989474f660027e9060667d4e2058009fa0667d2b3d82560027e906067154e13d8009fa417a9d267caa60023d819f867d4e3d98009fa4167d7c474c96002949fa418199c5398009fa418197c4ecaa6002a88d6065f14e3d98009fa418199f3d81e60027e9060679d765398009fa529059f5383460027e9124167d4e3d98009fa41819983d86c6
  | 6, 5, 1 => 0x27e9060667d4e3098009fa418199f5392560027e9ae0677d8c3d9800a527e9060067d4e60027e9060667d4e3a18009fa418199f538d560027e9060667cc918d8009fa418199f3d86560027e819ea67caa095800a467e9060667d4e6002749ca4167d4e3d98009060667d4e3d81060027e906065f14e3998009fa4167d4e234346002949fa41819aa539800aa2698d606538f66
  | 6, 5, 2 => 0x29a9060678d9f3d98009fa0667d4e38c2560027e9057c474f61e58009060767d4e3d80e60027e8199f508f60958009fa4167d2b3d83460027e906066a94e4158009fa418199f538d360027e9060679cf61b18000027e9057c3d87950027e9059f5708d0d1800a2a7e9060667d1d60027e9060667d1d325800a92417e19f538ef60027e906065f11d28d8009fa418199f1b00b6
  | 6, 5, 3 => 0x27e9061967d1d3258009fa418199f5382c60027e9060667d3e3d9a7e9060667d4e43c5a70027e9060667d1d209a9d906067e17c538f67002418199f538d40458009fa418199f538ca60027e90606474aa13d8009060667d273d8116002969fa418199f1b18009fa618199f4c0f660027e905ea67caa0d18009f97c5391d3d825600241819e667cf60458009fa41819fc67d1d6
  | 6, 5, 4 => 0x2418199f2a86c0458009fa41819895388d60027e9060667d0c18da9d9fa6690606538f67002418194e3d8590458009fa4167d4e38c3460027e8199f538ef0958009fa417d17c538f660027e906178194e13d8009fa4167d423d8346002729060667d1d3d98009fa416a91d3d8346002418199f538a3045800aa25d8d60667cf66002889fa418199f539800a6a418199f4ecc96
  | 6, 5, 5 => 0x9fa418199f538c9169c009fa4167d4e3bc3460027e8197c538aa0958009fa418959f474a36002949fa418197c1b18009fa6b8198c3d86c60027e90606538f614d8009fa418199f580f660027e9060667d4e0718009fa418959f474d469fa418199f66d1d3d9c00a527e8199f4742569fa418199f6311d28dc009fa417499f3d8aa60027e9060667d4e3d58009fa415f14e3d8296
  | 6, 5, 6 => 0x27e8f60667cf61b1800906067a9153d81160027e9059f474f60c18009fa418199f5dcaa60027e9060667d683d9800a527e9059f4743460027e9060667d4e2f5800aa27e9057c474f660027e9059f570f60bd8009fa41819c967d1d60027e9060679d3b2a98009fa41818f62d44f60027e9060667d4e3d1800a527e906065384f60028c9fa418199f5398009fa41819d367cf66
  | 6, 5, 7 => 0x27e9059f475050d18009060667d4e2801160027e9d2416414e3d98009fa0668d4e3d81f60027e9060667d421b18009ca418199f5388d60027e905aa5388d0d18009fa415f11d468f660027e9060677d9f2a98009fa415f14e2a83460027e906065390513d8009fa06474f613c2560027e9060667cf61998009fa415f11d444f660027e9060667d2b3258009fa618199f2a8256
  | 6, 5, 8 => 0x27e9060667d3729d8009fa418199f508c960027e9060667d503d98009fa619059f2a83460027e9060267d4e325800a527e906066154e60027e906066054e2358009fa417597c474f660027e9060667d0a1b18009fa418199f538be60027e90606538f61298009fa5a9060667caa60029a9fa41819e73d98009fa767bd7c538f660027e90606539081098009fa418194e3d84e6
  | 6, 5, 9 => 0x27e9060667d0f2a98000027e905fc5f14e50027e9060667d273d9800a927e905fc67d4e60027e906067f19f5098009fa415f14e474c960027e9d24167d1d3d98009060667d1d2341160027e9057c474f628d8009fa41819e667cf66002418199f538110198009fa418199f474ec6002418197c538f60458009fa41474f613c3460020667cf61b025045800a2a7e9060667d426
  | 6, 5, 10 => 0x2a49ca4167d4e3d98009fa418199f5389260027e906065f14e1f98009059f3d86c0d0116002949060667d1d3a5a7e9060667d4e3d88b70027e905bc67d1d3d9a7e9060667d4e3d85d70027e9060667d4e28d8009fa558199f474db60027e9060667d4e39d8009fa5f9060667caa60027e9059f538c90ad800a7e41819943d86c60027e9060667d4e3518009a6418194e3d8116
  | 6, 5, 11 => 0x27e819df67cf60958009f97c538f60d02560027e906067597c2a98009fa418199f2a86c60027e90606538b313d8009fa065388d13c2560027e9060667d373998009fa6c9060667d4e60027e906067654e3d98009fa418957c474f660027e90606538f61658009fa418199e538f660027e9060667d4e1b9800a6a418199f4ecec60027e9060667d4e3b9800a1a7e8199f538256
  | 6, 5, 12 => 0x2949fa618199f4c1800906066614e3d81160025d9060667cf6045800002415f11d3d81150027e9060667cd81b1800a1a7e9059f5383460027e9060667d4e1818008d6068099f538f660027e9d2529059f5398009fa418320667d4e6002949fa0667d420958009fa41819c6538f660027e9060667d4e10d8009fa418199f4246c60027e9060667d4e2fd8009fa418199f52cf66
  | 6, 5, 13 => 0x9fa418099f5f14e3d9ea8a76418197c538f670027e996065f14e3d9800a527e9059f5083460027e9d24167d4e2358009fa41819ea454f660027e9860676d9f3d98009fa0667d765382560027e905df67cf60d1800a92417e19f3d86c60027e8219f538f60858009fa418199f538f860027e9054e2344f0d18009060667d0f1b01160027e9059f539020d18009fa41819b1538806
  | 6, 5, 14 => 0x27e986064c0f613d8009fa4167d765383460027e906065f14e2698009060667d4e0440b60027e94a418199f4758009fa4167d7c4748d60027e906105f14e3d98009fa417499f3d86c6000009fa41474f61654009fa418199f538a06002a19fa418199f5098009fa418199f538b060027e9060667d543d9800a6a7e9060667d4260027e9060667d4e3318009fa418191d3244f6
  | 6, 5, 15 => 0x27e9060667d752a98009fa418199f5380660027e9060667d4e4718009fa6b9057c474f660027e9060667c8d18d8009fa418197c538f660027e905d267d4e30d8009fa415f11d3d8116002a88d60667d4e2a98009fa0667cf61b0256002418199f3246c0458009fa0667d782a82560027e9060667d5c2c18009060679d4e3d81160027e9060667cf61d58009fa4182d7c538f66
  | 6, 6, 0 => 0x27e9060667d4e2858009fa4d8199f538db60027e906065f15c3d98009fa41819ea65cf660027e9060667d4e3818009fa0667d4e30c256a7e7e9d24167d4e3d9c009fa065f14e3242560028d9fa0667d4e0958009fa6990606538f660027e906066f97c539800a52418199f5d54e69fa418199f474f6169c009fa415f17a474f660027e9060667d1d2358009fa41819ad3d8616
  | 6, 6, 1 => 0x9fa418197c5094009fa418697c538f66002a49fa418199f5098009fa418199f2a81760027e9059f538c30d18009fa41819df67cc960027e9057c538c90d1800a367e9059f5383460027e906066994e3d98009fa418199f3846c60029a9060667d3b235800a52418199f508e960027e90606538ba0fd8009fa4167cf61b03460028a9060667d4e4ed8009fa4167d782a8346
  | 6, 6, 2 => 0x27e9060667d4e0698000027e9057c474f65002949fa41819e667d8009fa41819d867cf660027e9059f560f60d18009fa41819d767cf660027e9560670d9f5398009fa418099f474f660027e932418199f539800a52418197c538116002418199f544f60318009fa418199f5389860026b8198c538f60458009fa418199f539186002949fa418199f5418009fa767bd9f4dcf66
  | 6, 6, 3 => 0x23d8199f538f60458009fa41819a8538f660027e906067157c5398009fa0667d3b2a82560027e966415f11d3d98009fa4183d9f538c960027e9060667d5f3d98009fa418199f43c6c60027e9057c5ad4e3d98009fa0667d4e3f4256002949fa418199f49d8009fa418199f474e360027e9060661d4e3d98009fa4181998538f66002418199f4dcf60458009fa5d9060667cf66
  | 6, 6, 4 => 0x2949fa418199f52d8009fa418199f4ac8d60027e8199f474a30958009fa418619f538c96002a88d59f538f60d18009fa418199f474ef6002418199f539420458009fa41819893d86c60029a9fa417499f3d9800a527e906065385960027e9060667d223d98009fa0667d4e3982560027e9060667d42455a7e906067314e2e88d7002418199f538110258009fa418199f520f66
  | 6, 6, 5 => 0x27e9059f538e60d1800a2a7e9060667c6c60027e9060667cc91b1a949fa6b906065f14e7002418199f51cf6045800a36418199f538e960027e90606538d413d8009fa41819e7538f660027e9060649cf613d800a36418199f538c760027e9060667d8c5098009fa418199f4747d60027e9060667d4e02d8009060667d1e3d81160027e9059f4ecaa0d18009fa41819e63d84f6
  | 6, 6, 6 => 0x27e9060667d621f9800a527e906067a91560027e9060667cf61b58009fa0667cf62bc2560027e9060667d422358009fa4167d1d28c3460027e9060667d4e4f58009fa41819fc67c6c6002969fa418199f5398009fa41819ac67cf660027e906065f11d2a98009fa065f94e3d8256002418199f538ab045800a52418199f5389160027e90606538a313d8009fa4181983538f66
  | 6, 6, 7 => 0x27e9060667d615398009fa418199f5b4a360027e9057c5391d2358009fa418199f498f660027e9d9ef67d4e2a9800a827e9060667d4e60027e9061967cc91b18009fa418199f5380460027e9060667c821b18009fa418199f4407960027e9059f56cf60d18009e2729060667d4e60027e906178197c5398009fa41818aa1b04f600274905f867d4e3d98009fa418199f4a8f66
  | 6, 6, 8 => 0x27e906067e99f5398009fa418c60667d426002418199f538aa0458009fa418199f474eb6000009fa415f12b3d9400a2a418199f538a860027e9062b67d4e3d98009fa41819cc6394e69fa41819c567d4e235c00a567e9059f5383460027e90606615273d98009fa416517c474f66002729060667cf61b18009fa416a8f61b03460027e9060667d4e3e98009fa418199f2a83a6
  | 6, 6, 9 => 0x27e90606538f60818009fa417497c474f669fa418199f6311d2a9c009060667d4e3601160027e9060667d0d1b18009fa41819e367caa60027e9620667d4e3d9800a527e906065f14e60027e9060667d0b1b18009fa6b8198c538f66002949fa0667c6c0958009fa418199f4306c60027e9159f538f60c98009fa418199f480f660027e9060667d4e01d8009fa418199f4e8f66
  | 6, 6, 10 => 0x27e9059f538b20d18009fa418197c5390569fa418199f474f6179c009fa065f11d3d82560027e906067259f1b18009fa418194e2804f60027e9062567d1d2a98009fa3d8199f538f6600272819ef67d4e3d98009fa416fd7c474f66002949fa6990606539800aa2358199f538c960027e922418199f3d98009fa41819ce67cf660027e90606538cc13d8009fa418199f4dcf66
  | 6, 6, 11 => 0x27e906065384f0198009fa418199f5387f60027e90606538aa121800905d267d4e3d81160027e905fc7bd9f5398009fa418199f5394260027e818f61b04f095800a1a7e9060667d1d60027e905d267d153d98009f99f538aa0d02560027e9060667d4e025800a0e418199f3d86960027e9060667d422e9800906065384f0440b6002949fa4167c6c0d18009fa41819e667cc26
  | 6, 6, 12 => 0x20667d4e3d8250458009fa418199f51cf660027e9060667d4e3158009fa41819ec67d4e60027e9060667d2d3d98009fa415f11d3d83460027e7bd9f538f60498009fa418199f5390a6a367e9060667d7c539c009fa4167d051b0346002418199f3d8790458000027e9060679caa50027e9060667d1e3d98009fa418191d2344f69fa41819ae67d4e3d9c009fa418199f538cb6
  | 6, 6, 13 => 0x27e9060667cec1b1a9d9fa418197c538f670027e9057c474f636d8009fa4167d4e3d83e60027e9059f558f60d18009fa4167d5c474f660027e904f61b04f0d18009ca418199f538e660027e9060667d4d3d9800a527e906066614e60027e9060667d4e2ad800a527e976418199f60027e9057c474f6095800002949fa415f11d5002418197d538f60458009fa41819914dcf66
  | 6, 6, 14 => 0x9fa418199f5a94e60027e9060f67d1d3d98009fa4167d4e3d81360027e90606769153d98009fa749059f3d86c60029f906066514e3d98009060667c8d1b0116002899fa418199f4758009fa6b819c56314e6
  | 7, 0, 0 => 0x2869fa418199f538f67002949fa418c60667d4e79fa418199f538f62a88d8000009fa418199f538aa60027e906065f179538f670027e906358199f3d86c70027e906066314e3d84f70027e956418199f474f670027e9060667d4e3d85279fa418199f538f636c8d80027e906198199f3d86c7000009059f538f60d01160027e9060667d85538f670027e9060667d3b474f67002418199f539303d8117002949fa418199f5388d7
  | 7, 0, 1 => 0x27e906067e19f5388d7002949fa418199f508f6700000a92417e19f538f660027e9060667d625388d70029f9fa4181994538f670027e9062581989538f670027e9060667d4e3d85f70027e90606538f62344f7000009fa418199f538d860027e9060667d4e324a370027e906067a99f3d86c70027e9060667d4e2348970027e9062f8199f538f670027e9ae0667d4e3d82570027e9060667d4e474aa70027e8199f538f6094117
  | 7, 0, 2 => 0x27e956418199f5388d7aa27e9060667d7c538f680027e90606539083d84f7000009fa417499f538f660027e9060667d76538f670027e9060667d4e4ec8d7002949fa418199f538ba70027e9059f538f60d02d70027e906258199f538c970027e906318194e3d84f70027e906067bd9f538f670027e8d6067bd9f538f670027e9ae4167d4e3d83470027e9059f538f60d01170027e9060667d4e3d84d70027e906067a99f538c37
  | 7, 0, 3 => 0x9fa418199f2346c60027e9060667d783d8aa70027e90606538f62e84f70027e9060667d94538aa7002418199f538f60440d7002a49fa417e19f538f670027e8199f5391d3d82570027e9060667d8f538f670027e9060667d1d3d8797000009fa0667d4e3d8256000009060667d4e324116002a8906358199f538f670027e926418199f3d86c70027e9060667d4e3d84b7002989fa418199f538f67000009fa418199f3d8796
  | 7, 0, 4 => 0x9fa418199f538e160027e9060667d4e3d8c370027e906065f14e3d8c970027e9059f5391d3d8347002949fa418199f5384f70028d9fa418199f538f670027e936418199f538f670027e906138199f538f67002418199f538f63a41170027e8199f538f60941d70024181e0667d4e3d8117000009fa4167d4e3d83460027e906067d19f538f670027e9060667d96538f670027e9060667d4e4c0f670027e906065f14e3d86c7
  | 7, 0, 5 => 0x2a89fa418199f474f670029f9fa418199f3d86c7000009fa418199f5390f60027e906388199f538f670027e9da418199f3d86c79fa418199f539153d86c80027e90606538f613c4570027e9ae418199f538c970029a9fa41819ea67cf670027e9060667d4e3241170027e9060667d6d538f670027e9060667d4e3f8f670027e9060667d4e3d8b77000009fa4167d5c3d83460027e986418199f3d86c70027e9060667d4e3d8297
  | 7, 0, 6 => 0x241819cc67d4e3d81170027e9060667d4e36caa70027e9060667d66538f670027e906067b99f538f670027e9da067bd9f538f679fa418199f538f62346c80027e9060667d4e2a82570027e9060667d3b3d8aa7000009fa4181989538f66002418199f5f14e3d81170027e9060667d1d468f670027e9060667d4e2a83470027e8199f6514e3d82570027e9060667d1d444f670027e9060667d72538f670027e9060667d4e4b8f67
  | 7, 0, 7 => 0x2949fa41819ef67d4e7000009fa418199f5388260027e9060667d4e3d8857000009fa418194e2a84f60029a9fa418197c538f67000009fa41819fc67d4e60027e9060667d4e3d80d70027e9060667d4e3d85970027e906066c59f538f670027e9060667d4e474c970027e9060667d1d3d8a379fa418199f538f63248d800000a2a7e9060667d4e6000009fa418199f538c960027e9059f6514e3d83470027e9060667d4e3d8e67
  | 7, 0, 8 => 0x29a9fa619060667cf670029e9fa418199f538f679fa418199f5f17a538f680027e906258199f474f67000009ca418199f538f660027e9060667d4e3d8e97000009fa416a94e3d83460027e9da418199f538e670027e906078199f538f670027e9860667d4e4c0f670027e9060667d4e3d8c77002418660667d4e3d8117002a89fa418199f5388d7000009fa418659f538c960027e9da417bd9f538f67002a99fa418199f538f67
  | 7, 0, 9 => 0x2949fa418199f3d86c70027e9060667d783d86c70027e906067bd4e3d84f70027e8199f538f636c2570027e906088199f538f67000009060667d1d3d81160027e9060667d9b538f670027e90606538f613c4d70027e9062a8199f538f670027e906158199f538f6700241819ea67d4e3d811700000a527e8199f5382560027e906067a99f454f670027e9060667d63538f670027e8199f538f60d0257002418d60667d4e3d8117
  | 7, 0, 10 => 0x27e9060676d9f538f670027e9059f538f636c3470027e9060667d7c538f670027e90606538f613c4b7002a49fa418197c538f670027e9063a8199f538f670027e9060667d94538c970027e9ca418199f538f670027e9059f538f60d025700000a527e9059f538346002949fa418199f6594e7002949fa418199f5393070027e9f6418199f538f67aa29f9fa418199f538f68000009fa41819c967d4e60027e8199f538f62a8257
  | 7, 0, 11 => 0x27e9060667d1d3d8117002949fa418e20667d4e70027e9060667d765393b70027e9060667d69538f670027e9060667d4e3d8a570027e906067319f538f67000009fa4167d4e4143460027e906258199f5388d70027e9060667d4e464f670027e9059f538f62a83470027e9060b8199f538f670027e9a6418199f538f670027e906066b59f538f670027e906108199f538f67002809fa418199f538f67000009fa06538f613c256
  | 7, 0, 12 => 0xa52418199f538e960027e9060667d3b3d86c70027e906066317c538f67000009fa558199f538db60027e9060667d4e49cf670027e906198199f538f670027e906067999f538f67000009fa749059f538f66000009060667d4e2341160027e906065f14e454f67000009fa418199f538ec60027e906067e19f3d86c7000009fa41538f613c3460027e90606539303d84f70027e906067b59f538f670027e9ae418199f474f67
  | 7, 0, 13 => 0x2769060667d4e3d81170027e9060667d4e4ccf67000009fa418199f3d86360027e906065f14e3d88d70027e9060667d4e3242570027e9060a8199f538f670027e906067259f6514e70027e9061a8199f538f670027e9060667d4e3d87e70027e9060667d4e3243470027e956418199f3d86c7002619060667d4e3d81170027e906358199f538f670027e9060667d98538f67000009fa4167d7c474f66002a49fa4181998538f67
  | 7, 0, 14 => 0x2949fa418199f538e970027e9060679d9f538f670027e906318197c538f67002a9a527e9060667d4e70028a9fa418199f538aa70027e9060667d4e324aa70027e966418199f474f670027e9ae418199f5388d70029f9060667d4e3d81170027e9060667d4e2341170027e9060667d6b538f670027e9060667d4e36cc97000009fa418199f474f669fa418199f6517c538f680027e9060667d4e2a86c70027e906067a99f538f67
  | 7, 0, 15 => 0x27e90606538f63a44f70027e906065f14e3d8ba70027e9060667d4e3d89a70027e9060667d4e510f67002ab9fa418199f538f670027e926418199f538f679fa418199f6314e3d88d80027e8199f538f6094237000009fa529060667d4e60027e9060667d4e46cf670027e906067a94e454f67000009fa418194e3244f69fa418199f539153d88d800000a6a418199f4ecf660027e99a418197c538f670027e906208199f538f67
  | 7, 1, 0 => 0x2979fa418199f538f670027e8199f538f63242570027e9060667d94474f67002949fa418199f5f14e70029a9fa418199f4ecf670027e9ae0667d8c538f670027e9060667d4e4748d70027e906067314e3d8ba70027e906067c99f538f670027e9060667d4e3d85a7002839fa418199f3d86c7000009fa418199f5388d60028b9fa418199f538f670027e8199f538f61b02570027e9ae418199f538e370027e9059f538f60d0307
  | 7, 1, 1 => 0x2418199f5e14e3d8117000009fa418199f508f660027e9060667d4e324c470027e9059f538f63243470027e906067d99f538f670027e9060667d4e528f670027e9da418199f538f670029a9fa418199f538aa70027e9060667d53538f67000009fa41819ea67caa60027e9060667d4e3d8807002949fa41819cc67d4e7002a49fa3d8199f538f670027e9059f538f61b03470027e986418199f538f67000009fa418199f4acf66
  | 7, 1, 2 => 0x27e9060667d4e3d83370027e9060667d4e3d82870027e906067314e3d84f79fa418199f538f62e88d80027e9060667d4e43c6c7002a59fa418199f538f67002949fa418660667d4e7002a49fa418199f51cf670027e976418199f538f67000009fa415f14e474f66002a89fa418199f3d86c70027e9060667d4e3d8007000009fa418199f538e36002949060667d4e3d81170029f9fa418199f538f670027e906065f14e3d84f7
  | 7, 1, 3 => 0xa527e9060667d1d6002949fa41819ea67d4e70027e9060667d1d3d83470027e9060667d4e3d8a270027e9da4181991538f670027e9060667d4e3d81b70029f9060667d94538f670027e9060667d945388d7000009fa418199f538ef60027e9aa418199f538f67a767e9060667d7c538f680027e906168199f538f670027e906066e59f538f670027e906278199f538f67002949fa418d60667d4e70027e906067159f538f67
  | 7, 1, 4 => 0x27e906228199f538f670027e9060a8194e3d84f7002418199f5393b3d81170027e9060667d1d3d8aa70027e906358194e3d84f70027e95641819cc67d4e70027e9060667d4e3246c7000009fa418197c538aa6002a49fa418199f538aa70029a9fa0667d4e3d825700241819f867d4e3d81170027e9060667d1d3d8db70027e906198194e3d84f70027e9061d8199f538f67002a29fa418199f538f670027e9060667d1d3d8257
  | 7, 1, 5 => 0x27e9060667d4e3d8b970027e9060667d4e2343470027e906067bd7c538f670027e9061981985538f670027e9060667d4e454aa7002418199f538f60440c70027e952418199f538f670027e906258199f3d86c7002559060667d4e3d8117000009fa418191d3d84f60029a9fa4167d4e3d83470027e906178199f538f670027e9060667d8e538f67000009fa619060667caa60027e9060667d4e3d80170027e906067a94e3d84f7
  | 7, 1, 6 => 0x27e9d6418199f538f670027e9060667d4e414f67002949fa619060667d4e70027e9060667d4e2a88d70027e9060667cf61b0697000009fa065f14e3d8256002a49fa0667d4e3d82570027e9060667d4e4dcf670027e9060667d4e3d81f70027e9060667d4e36c8d70027e9059f538f60d0327002949fa418199f538f670027e9060667d4e2342570027e9060667d8c538aa70027e9060667d78538f67000009060667cf61b0116
  | 7, 1, 7 => 0x27e9ae418199f3d86c70027e8199f539153d82570027e9060667d62538f670027e95a418199f538f6700000a527e9060667d4260027e9060667cf61b01170027e906318199f538aa7000009fa41819df67cf66000009fa415f14e3d83460027e906065f14e4c0f670027e906067699f538f67002a49fa4167d4e3d8347002949fa769060667d4e7000009fa418194e2344f60027e9060667d4e3d889700000a1a7e9060667d4e6
  | 7, 1, 8 => 0x27e9da418194e3d84f70027e9060667d4e4ecf670027e9060667d4e36cba7000009fa418199f5d94e60027e8199f6314e3d82570027e9060667d4e3d82f7002a5a527e9060667d4e70027e906318199f538d870027e986418199f4c0f670027e986418194e3d84f70027e906065f14e3d8b770027e9060667d4e51cf67002ac9fa418199f538f670027e906067e19f538f670029a9fa418199f538c970029fa527e9060667d4e7
  | 7, 1, 9 => 0x9fa418199f3d86c60027e9060667d89538f67000009fa418199f5e0aa60027e9060d8199f5388d70027e9164167d4e3d83470027e9059f6314e3d83470027e8199f538f62342570029f9fa418194e3d84f70027e9060667d4e3d80c70027e9060667d4e2e8aa70027e9060670d9f538f670027e956418199f538f670027e946418199f538f67002829fa418199f538f670027e942418199f538f670027e9059f539153d8347
  | 7, 1, 10 => 0x27e906065f14e3d85970027e9060667d1d3d8c970027e9060667d4e3d8427000009fa418199f538c36000009fa418197c538c9600000a367e9060667d4e60027e9060f8199f538aa7002a49fa418199f538c970027e93a418199f538f670027e9059f538f6234347002a89060667d4e3d81170027e9060667d1d3d86c70027e8c60667d4e3d82570027e9e6418199f538f679fa41819ea67d4e3d86c80027e9060667cf61b0637
  | 7, 1, 11 => 0x27e9060667d8c538c9700000aa2358199f538f660029a9fa418199f538ec7002839fa418199f538f670027e906198199f49cf67002949fa418199f5e14e70027e9060667d4e454c970027e9060667d4e3d87970027e906065f14e3d8e970027e905aa67d4e3d83470027e8199f538f62e82570027e9060667d4e3d87c70027e819a367d4e3d82570027e9060667d4e2a84f70027e9063167d4e3d83470027e98e418199f538f67
  | 7, 1, 12 => 0x9fa619060667d4e3d86c8000009fa418199f474a36002949fa418194e3d84f7002999fa418199f538f67002819fa418199f538f670027e9060667d4e3248d70027e906065e14e3d84f70027e9060667d4e3d8a87000009fa418199f538e66002418960667d4e3d81170027e9060667d943d86c70027e9060667d4e2346c70027e9059f538f62e8347002418199f5454e3d81170027e90617819f867d4e7000009fa418199f4ecaa6
  | 7, 1, 13 => 0x27e9060667d4e468f670027e9059f538f613c3470027e9060667d6f538f670027e9060667d4e444f67002949fa418199f5393b7a7e7e9060667d4e3d86c80027e906067317c538f67002a89fa418199f538f67002a89fa358199f538f670027e906318199f538c970027e9060667d4e2348270029a9fa418199f474f67002949fa41819f867d4e70027e8199f538f613c2570027e9059f5714e3d83479fa41819b167d4e3d88d8
  | 7, 1, 14 => 0xa527e9060667c6c60026b9060667d4e3d81170027e9060667d4e3d87170027e9060667d4e3d8d470027e9060667d4e324ba70027e906308199f538f670027e906198197c538f670027e9060667cf61b03470027e906067599f538f670027e92e418199f5388d7002909fa418199f538f670027e906067e14e3d84f70027e9060667d4e3d83f70029b9fa418199f538f67002949fa559060667d4e70027e906067bd9f538aa7
  | 7, 1, 15 => 0x2a49fa418199f474f670027e906067a97c538f670029a9fa418199f5388d79fa418199f5f14e3d88d80027e9a6418d606538f670027e956418194e3d84f70027e9060667d4e3d8217002829fa418194e3d84f70027e9060667cf636c6c70027e906067299f538f670027e9060667d4e3d8a370027e906065393b3d84f70027e906358197c538f670027e9060667d4e3d8da7000009fa0667d4e2a82560027e9060667cf61b0257
  | 7, 2, 0 => 0x27e9060667d4e3244f70027e9060667d74538f670027e906067099f538c97000009fa767bd9f538f660027e819ef67d4e3d82570027e98641819ea67cf67000009fa41818f61b04f60027e936418199f538aa79fa41819cc67d4e3d88d80027e906258199f538f670027e9060667d4e3d8b87000009fa4167d4e2a83460027e9060667d4e4c0aa7000009fa418197c474f660027e9060667d51538f670027e9060667cf62a86c7
  | 7, 2, 1 => 0x9fa418199f5387e6002418199f538f60440b70027e9060667d8c474f670027e9060667d4e3d86970027e9060667d4e3d8a070027e905ef67d4e3d8347002439060667d4e3d81170027e9c6418199f538f670027e9060667d4e3d8557002418199f5391d3d81170027e91e418199f538f670027e9062d8199f538f670027e976418d60667cf670027e9060667d1d454f67000009060667d4e3d81160027e90606538f613c427
  | 7, 2, 2 => 0x27e8199f538fe3d82570027e9060667d7a538f670027e9060667d4e3d82d70027e986418197c538f67000009fa418194e3d84860027e9ae418199f538f670027e9060667d4e3d83770027e9060667d4e3d81170027e9060667d1d3d88d7000009f99f538f60d02560027e9060667d4e3d80670027e8199f539303d82570027e9061f8199f538f67000009fa418197c5388d6000009fa418959f474f66002a49fa418199f5388d7
  | 7, 2, 3 => 0x27e9060667d0f3d86c7000009fa418199f5389a60027e906067bd9f538c970027e9059f5f14e474f670027e9060667d8c5388d70027e9060667d4e3a4aa70029ba527e9060667d4e70027e9060667d8b538f670029f9fa418197c538f67a929f9fa418199f538f68002418199f6514e3d81170027e9da418197c538f670027e9060667d4e4548d70027e906318199f474f670027e9059f539303d8347002a8a527e9060667d4e7
  | 7, 2, 4 => 0x27e906348199f538f670027e9063d8199f538f67000009fa418199f570f66000009fa0667d4e3242560027e90e418199f538f670027e9060667d4e3d8f270027e9060667d4e3d83970027e966418199f538f670027e9060667d4e474f67000009fa41819cc538ba6002a49fa418199f538ef70027e9060667d4e3d8637000009fa418199f538f660027e9060667d1d3d8ba70027e9ae418198c538f67002a89fa418194e3d84f7
  | 7, 2, 5 => 0x27e906318199f4acf670027e8199f538f63a42570027e906067f59f538f67002418199f538f60d0117000009fa4167d4e3243460027e9062c8199f538f670027e9060667d4e44cf670027e9060667d4e4c0c970029a9060667d4e4ecf679fa418199f538f62348080027e9060667cf63246c70027e9060667d7c538aa70027e9060667d4e3d81d7002949fa418960667d4e70027e906318199f5388d70027e9060667d4e3d80b7
  | 7, 2, 6 => 0x27e906258194e3d84f70027e9b6418199f538f670027e9060667d4e2e88d7002418199f538f636c1170027e9060667d4e324b770027e9060667d1d3d84f70029f9fa41819ea538f67002418199f538f609411700000a52418199f538116a7e7e9060667d4e3d88d80027e906067f99f538f670027e9060667d4e2a8a570027e906067319f538aa70028d9fa418199f538c97000009fa4181991538f66000000027e9060667d425
  | 7, 2, 7 => 0x27e91e418194e3d84f70027e906358199f538aa7002949fa418199f5380670000090606538f613c116002949fa418197c538f67002a4906067e19f538f670027e906065f178538f670027e906238199f538f670027e906198199f538aa70027e9060667d94538f67000009fa418c57c538f660027e8220667d4e3d8257002418199f538f62a81170027e9ee418199f538f670027e9059f538f63a4347000009fa41819c567d4e6
  | 7, 2, 8 => 0x27e9060667d4e2344f70029a9fa418199f3d86c70027e906066fd9f538f670027e819cc67d4e3d8257000009fa418199f474aa6000009fa41819aa538f660027e906067499f538f670027e906067a99f538aa7002809fa0667d4e3d8257002949fa6b9060667d4e70027e9060667d4e3d82a70027e99e418199f538f670027e9061b8199f538f67002949fa418199f5381170027e8199f5f14e3d82570027e9060667d4e4acf67
  | 7, 2, 9 => 0x27e8d60667d4e3d82570027e906065f14e4ecf670027e906067bd9f474f670027e9060667d4e3a4c970027e9060667d5e538f670027e9060667d4e3d83470027e8660667d4e3d82570027e9060667d4e324c770027e905cc67d4e3d83470027e9ae418194e3d84f70027e90606538f613c1170027e906067e17c538f670027e9da418199f4dcf67000009fa4185e0667d4e60027e9059f5f14e3d83470027e9060667d4e508f67
  | 7, 2, 10 => 0x9fa0667d1d3d82560027e9060677d9f630f670027e9061967d4e3d83470027e819ea67d4e3d8257002989fa418199f474f67a7e7e9060667d4e3d84f8002949fa418199f5391d70027e9060667d4e3d8db70027e906338199f538f670027e9060667d5c3d83470027e956418197c538f67a527e9060667d4e3d88d80027e905ea7499f538f670027e9060667d4e3d81970027e9060667d4e3d825700000a527e9060667d4e6
  | 7, 2, 11 => 0x27e9da418199f538aa7000009fa4167d1d3d83460027e9060667d7c538c970027e9060667d30474f670027e906065391d3d84f70027e905ea67d4e3d83470027e986418199f538aa70027e9060667d4e3d8d87000009fa418194e3d84f60027e906118199f538f67000009fa418197c3d86c6002a49fa418199f3d86c7002869fa418199f5388d70027e9063567d4e3d8347000009fa418199f5390560027e9060667d4e3d8aa7
  | 7, 2, 12 => 0x27e906066e59f538aa70027e9060667d79538f67002418199f538f63241170027e9060671d9f538f67000009fa0667d4e2342560027e9060667d8c3d86c7002949fa418199f6514e79fa559060667d4e3d88d8000009fa4181985538f66002418199f538f61b01170027e9060667d6d474f670029f9fa418199f538aa70027e9060667d153d86c70029d9fa418199f538f670027e906067319f538c970027e906067bd9f5388d7
  | 7, 2, 13 => 0x27e8199f54d4e3d82570027e9060667d4e3d8c47002a39fa418199f538f670027e906066514e3d84f70027e9060677d9f538f67000009fa4167d4e2343460027e9060667d4e4c08d70027e9860667d4e3d82570027e906358199f538c970027e9060667cf62346c70027e9060667d77538f670027e9060667d4e2a8a270027e906066a94e3d83470027e9060d8199f538f670027e906198199f538c970027e9060679d4e4ecf67
  | 7, 2, 14 => 0x2949fa418199f538347002a89fa418197c538f670027e986418199f538e17000009fa618199f4c0f660029f9fa0667d4e3d82570027e9864167d4e3d83470027e96a418199f538f670027e9060667d4e3d81270027e906318199f3d86c7000009fa418199f474c960027e9060667d4e3d80270027e9060667d4e3d8e170027e906258199f538d470027e9da0667d4e3d82570027e906067a99f538c97002949fa418199f539427
  | 7, 2, 15 => 0x27e9060667cf61b06170027e9060667cf61b06770027e9060667d4e4143470027e9060667cf62e86c70027e8199f538f60941b7002949fa418199f538db70029f9fa4167d4e3d83470027e97e418199f538f670027e9060667d4e3d8237002949fa418199f5382570027e9060667d1d3d8e970027e906065f14e444f67002418199f538f60440e70027e9060667d4e43cf670027e9060667d4e3d83070027e9da4167d4e3d8347
  | 7, 3, 0 => 0x28a9fa418199f538f670027e90606538f613c25700000a527e906065384f60027e9060667d4e3d8c970027e9d2418199f538f670027e906065794e3d84f70027e90606538f613c3470027e9060667d4e3249a70027e9059f538f60d0337002418199f538f93d8117002a69fa418199f538f67002949fa418199f538aa70027e906067597c538f670027e9060667d4e3d86c70027e9060667d78538aa70029a9060667d4e3d8117
  | 7, 3, 1 => 0x27e906067319f474f670027e906067e19f538aa70027e9060667cf61b04f70027e9060667d4e3a48d7002418199f538f60440f70027e9061967d4e3d8c970027e906258197c538f670027e9060667d4e3d88270027e90606538f62a84f70027e9060667d4e2348570027e986418199f538c970027e9060667d7c474f670027e906066f19f538f670027e906067f19f538f670027e90606538f636c4f70027e906066c59f5388d7
  | 7, 3, 2 => 0x27e956418199f538aa7000009fa418199f49cf660027e8199f538f60941f70027e9060667d75538f67000009fa41819e667cf660027e92e418199f538f670027e9060667d4e4ecaa7002949fa0667d4e3d825700000906065f14e3d81160027e956418199f538db70029f9fa418199f538c970027e8199f5e14e3d8257002a49060667d4e3d81170027e9060667d4e3d87470027e9d2418d59f538f670027e9da418199f538c97
  | 7, 3, 3 => 0x2a19fa418199f538f67000009fa418199f2a86c60029a9fa418199f538f67002418199f539153d81170027e9060667d7c5388d7000009fa418194e3d85960027e9060667d4e474a37002949fa4167d4e3d83470027e906358199f474f670027e906067259f538f670027e9059f5e14e3d8347000009fa418199f538a360027e9060667d4e3d80e70027e906198199f474f67002769ca418199f538f67000009fa418199f538d46
  | 7, 3, 4 => 0x27e8199f5393b3d82570027e9060667d4e3d8ec7000009fa41819ea454f660027e9060667cf61b05f70027e906065f17a538f679fa619060667d7c538f680027e9060667d4e3d8487002418199f6314e3d81170027e9ae418197c538f670027e9059f539053d83470027e819f867d4e3d82570027e906067319f5388d70027e906065f14e3d81170027e9060667d4e3d81770027e9060667d4e3e4f670027e906067a99f474f67
  | 7, 3, 5 => 0x27e906358199f5388d7002949fa418199f5386c70027e9060667d1d46cf67002949060667d4e3d8e970027e9059f538f60d02f7000009fa418199f538a060027e9560667d4e3d8db70027e906067999f650f670027e9060667d4e3d80f70027e906198199f5388d70027e9560667d4e3d82570027e906067bd9f3d86c70027e905f867d4e3d8347002418199f538f62341170027e9060667d4e3d83270027e94a418d60667d4e7
  | 7, 3, 6 => 0x27e906067a99f5388d7000009fa418197c538f660027e9060667d4e3d89170027e9564167d4e3d83470027e9060667d70538f67002a49fa418199f538f67000009fa0667cf61b02560027e9060667d78538c970027e906068099f538f67002418c60667d4e3d81170027e9060667d4e2347e70027e9059f5393b3d83470027e9060667d4e3d89670027e9060667d4e3d8037000009060667d4e0440b60027e906398199f538f67
  | 7, 3, 7 => 0x27e986418199f474f67002418199f538f62e8117000009fa4167cf61b03460027e9060667d303d86c70027e90606538f61b04f700241819a167d4e3d81170027e9060667d4e3d82b79fa6b9060667d4e3d88d80027e9060667d4e2a8a87002949fa41819fc67d4e7000009fa6990606538f660027e906065f14e474f67000009fa418199f4748d60027e906067319f538ba7000009fa418199f538066002949fa418199f538c97
  | 7, 3, 8 => 0x27e9057c474f650029f9fa418199f474f670027e9060678d9f538f670027e916418199f538f670027e94a418199f538f670027e9060667d8c538f670027e906067e19f538c97002a89fa418199f538aa70027e9060667d91538f670027e9da418199f474f670027e906067899f538f670027e90606538f63244f70027e9060667d4e0440b7a7e7e906358199f538f680027e9060667d4e454f670027e9060667d4e3d83a7
  | 7, 3, 9 => 0x27e9060667d4e2a8a370029aa527e9060667d4e7002418199f538f613c1170027e9060667d97538f670027e906066517c538f670027e956418199f538c970027e942418199f538c970027e9063167d7c538f670027e9060667d4e3d88d70027e9062567d4e474f670027e9060667d4e448f670027e9060667d4e4ecc97000009fa418199f43c6c69fa418199f6314e474f68000009fa4181998538f66000009fa5d9060667cf66
  | 7, 3, 10 => 0x27e9060667d4e4d0f670027e906066fd7c538f67002819fa4167d4e3d8347002a89fa0667d4e3d82570027e906066a99f538f670027e9060667d4e420f670027e9da418199f5388d70027e906067a99f3d8aa70027e99a418199f538f670027e9060667d4e234807000009fa418199f3246c6000009fa41819e7538f660027e906318199f538f670027e986418199f5388d7000009fa418199f5380b6002a1a527e9060667d4e7
  | 7, 3, 11 => 0x27e9060667d4e3d86770027e90606538f613c487002a89fa4167d4e3d83470029f9fa6b90606538f670027e9060667d4e3d8ba7002a79fa418199f538f679fa41819f867d7c538f680027e9060667cf63a46c70027e906066859f538f670027e9060668d9f538f670027e9060667d4e3d8e370029a9fa418194e3d84f70027e9060667d4e3d89d70029f9fa418199f5388d70027e906067159f6314e70027e906258199f538aa7
  | 7, 3, 12 => 0x9fa418199f4dcf660027e8199f538f60942170027e906065f14e3d8db70027e9060667d5c538f670027e9060667d78474f670027e9060667d4e2a8a070027e906065f14e3d825700000a527e906065f14e6002a49fa769059f538f67000009fa6b8198c538f66002a4a527e9060667d4e70027e9060667d4e3d8ef70027e906065f14e3d8347002418d6067e19f538f67000009060667d4e2a81160027e9060667d4e3d8617
  | 7, 3, 13 => 0x2949fa418199f5391570027e9060667d4e2a8117002a49fa418194e3d84f70027e906288199f538f670027e9060667d7c3d86c70027e8960667d4e3d82570027e906067099f538f6700241819ef67d4e3d81170027e9060667d4e3d8ed70027e906065f14e3d8aa7000009fa3d8199f538f660027e9060667d4e3d8457002aa9fa418199f538f670027e9060f8199f538f670027e906067219f538f67002949fa418199f474f67
  | 7, 3, 14 => 0x2a89fa418199f538c970027e906067e19f474f670027e9062567d4e3d8347000008199f538f6094116002949fa418199f6314e7000009fa418199f51cf660027e906067319f3d86c70027e9060667d4e3d81570027e906067699f474f670027e9060b8199f3d86c70027e906066b59f3d86c70027e986418199f3d8aa70027e906188199f538f670027e9ae418199f538aa70027e9060667d4e3d84f7000009fa418199f539426
  | 7, 3, 15 => 0x27e9060667d6f538c970027e90606539153d84f79fa418199f5e14e3d85a80027e9060667d785388d700000a7e4181994538f660029d9fa418197c538f67
  | 8, 0, 0 => 0x9fa769060667d4e3d9e7e986418199f538f670027e9060667d4e2358009fa418199f474f669fa41819ea67d4e3d9e7e906358199f538f679fa418660667d4e3d9e7e906067319f538f679fa418199f5f14e3d9e7e9060667d4e3d8e970027e9060667d4e3258009fa4167d4e3d83469fa418199f539303d9c009fa0667d4e3d82569fa41819ef67d4e3d9c009fa418199f538aa6
  | 8, 0, 1 => 0x9fa418199f538f60d1e7e9060667d94538f679fa418199f5391d3d9c009fa418199f538f669fa6b9060667d4e3d9e7e9060667d4e3d8117002418199f538f6045a7e906258199f538f67aa27e9060667d4e3d9c009fa418199f3d86c69fa559060667d4e3d9e7e9060667d4e4ecf679fa41819f867d4e3d9e949fa418199f538f679fa418199f5e14e3d9e9f9fa418199f538f67
  | 8, 0, 2 => 0x9fa418199f538f613de7e9060667d4e3d8ba79fa418c60667d4e3d9e7e9060667d4e3d88d79fa418199f6314e3d9e7e9060667d4e454f670027e906065f14e3d9aa49fa418199f538f67a6a7e9060667d4e3d9e7e9060667d4e3d8c979fa418199f538f61b1c009fa418194e3d84f69fa418199f538f62a9e7e9060667d4e3d8db79fa418199f538f6095c00a527e9060667d4e6
  | 9, 0, 0 => 0x9fa418199f538f66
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
  | 0, 0 => 0xe3ffff18c000038cccbc6200000e300071880000380c09c02000001f0f18f8000003fc03e01e0000000fff80040000000001fff
  | 0, 1 => 0xfffff800000003fc001ffe0000000ff07f840000383c39c1f000001cccd0e74000007000039c0000000c0c007400003fcfcffe2
  | 0, 2 => 0xfc3c3000000f83f00fffc03e01efc03f0000000780ffffffffffff03fff00fff80040fffc0000000100000ffffffffc00003fffffffe
  | 0, 3 => 0x3fc0000007f840f0f383c39c1f03c3c00000707f8ccc87333439de3332000000e74733378cccbc621cccd00000718bf0f0c7c3c63e0
  | 0, 4 => 0xffffffffff8003ffffc03fffffffffff000007fffffffc00001ffefffff000000003f0003fc001ffefc000000007ff80ff0003fc1fe1
  | 0, 5 => 0x3c3c00f0e00040ccc87333439d0333200ccd0004033378cccbc6200ccd00332800000f0c003c60000003f0000f8003fffffffffffff
  | 0, 6 => 0x3fffffffffffc0fffffc001ffe03fffe3ffff18c0fffc03ffe00103fff0000000000000003ffe00003ffc00ffe00040ff0003fc0001
  | 0, 7 => 0x1c00de3002800bffffc7fffe001fc3c31f0018f83f000c7c3c63e0fc003ff00f807bf000c7c006000fffff00ffffffff000003fffffe
  | 0, 8 => 0x3c3ce000e707c000f383c39c1f0003ce000e007b8ccc87003439de00321cccd0e77800c87003401c1cccde3002f188700378cccbc62
  | 0, 9 => 0xfc03fff00f807bf00fffc00001efc03f000000003f0003fc03e01e00000ff00f8003f00f3fc03801efc032ff00d007bf0003fc00001e
  | 0, 10 => 0xfccffff33f807bf0ffffc3fe01efffffff00ffffc0ff03fc03ffe1fffffff00f807ff00fffffffffffc03f00ff07f87f00ffffffe01f
  | 0, 11 => 0xe03021c0c10e00733340ccca0601c3c3030f18180733340c0c3c621c0c1e3332f188703040c0c2060ffffffffff807ffff03fffc001f
  | 0, 12 => 0x1f0f18003f0f007c3c03e0fc3021f0c10f83f0003fc001fe2fc0001f0000f8000f0003fc1fe1003c0000f00f8380c087333439d
  | 0, 13 => 0xfc3c3fffffff8ff0f0ffcfcffe2fc3c31ffff8f87f0f0c7c3c63e0fc3c31f0000f83f0f0c70304380fc3c3000000003f00007c3c63e0
  | 0, 14 => 0xfcfcfff3f3ff8bf3f3c7cfce3e0fc3ff1f0ff8f83ffffc7c3c7fff03c3c1f0f1f07fffffc7c3c63e1fc3c3ffffffffff0f0f83c39c1f
  | 0, 15 => 0x3c3ce0f0e700c0303380c09c0200000e0000700bf0ffffc3fe3fe003fce00fe0ffbfffffffffffe3fffff1ffff8f87ff0f07fc383e1
  | 1, 0 => 0xcc0e3332f180030338cccbc0200000e33328000733038ccc1c621cc0ce33027188700038c001c6200ccce033271880330000cc1c60
  | 1, 1 => 0x1cccdff3f3ff88733378ffffc631cccde3332f188733378c001c621cccd0033071807333780c09c021cccd000000000700038cccbc62
  | 1, 2 => 0x1ccffe333ff18bfffff8cccbfffe3332e33328e77f3f3f8cccbfe2fccffe3332f1f87ffff8cccbc631cccdffffffffc733347333439d
  | 1, 3 => 0xfc000ff0007f8b83c3bf0f0df82fccffff33ff1fb833c870cf5c7cfcccfff333f1887ffff8ffffc631f332e3ccd718c73f3f8cfcfc62
  | 1, 4 => 0xc0c00700c000030300010000000c0c00000c0000300001d000000000000700c00003000001ffffffffffff8ff3f3ffcfcffe2
  | 1, 5 => 0x3c3c00c0c707c0f0f00303001de333200c0c0e740c0f00303001f030301cccd0e740c0c00303001d030300000000700c0c000000000
  | 1, 6 => 0xe007c3c40f0f207d0303ce0c0e007c0c0f00303001de30321cc0d00740fffc03ffe01d03c3c00f0e00740ccc80333401d
  | 1, 7 => 0x330000cc00e740c0c00303039d00000000000e707cc378f30a383033001cccd0e740cc0003300381033000000000000000003300000
  | 1, 8 => 0xe00000000000000000070000380000001c000007000000700000000333000ccc0e740ccc00303001d0330000ccc0e040c0c00333001d
  | 1, 9 => 0xe30001cc000e778333470cca39ce03021c0c10e73800c87003439ce33321c0000e77800007333439de00001c0000e73800000000001c
  | 1, 10 => 0xe33001c0000e73800007330039c033001ccc00e078c0c07303039de30301c0000e738c0c00303001de00001cc0c0e700c0c07303001d
  | 1, 11 => 0x1cccd00700c000733340011cccd1cccd7188000007333439d000001cccd00000000000000000e33301cccc0e778cc007330039d
  | 1, 12 => 0xe30301cccd0e77800007333439ce00001c0000e700ccc07333439d033001cccd0e040000073334380030301cccd00740c0c00303001d
  | 1, 13 => 0xe33321c0000e738ccc80333039de333200cc00e078ccc80303001de33320000000738cccb8cccbc62e33320000000038cc007333439d
  | 1, 14 => 0xe33321cfff8e778ccc87333439de33321cccd0e738ccc873334381e33321cccd00778ccc873334000e33321ccc00e778ccc87303039d
  | 1, 15 => 0xe333f1cccf8e77ffffc73335ffffffff1cccd0e77fcfcc733343fdff33f1cccd0e7f8fffc7333439de3332fffffffff8ccc87f3f63fd
  | 2, 0 => 0xff33f1cccd0e77fcccc7f33639de3fff1cfff8e778fffc7333439de33321cfff8e778ffc873ff439de3f3e1cfcf0e778cfcc733f639d
  | 2, 1 => 0xff3f31fcfd8ff7fcfcc7333439de33321fcfd8e77fccc87f3343fdfc3c31f0f18ff3f00007c0003fce33f21ccfd0ff7fccffff33e39f
  | 2, 2 => 0x303000f0c0077ff00c7fc07c0103c0000f0070040f0000300000103c000000000000000003c0000000000000007003ffffc7fffe3fd
  | 2, 3 => 0x3c3ce0000707c0000383c39c1f00000e00007078000000000001c00000000000000000038000000003c3000f0c70740f0c00303001d
  | 2, 4 => 0x3030e0c0c707c0c0c380001c1e0303000c0c00740000383031c1e03000e0c00707c0303380c09c1e003c3e00f1f078000f380039c1e
  | 2, 5 => 0xc0c0000000000000000003c30e0f0c707c0f0c00303001d03c00e0f00707c0f00380001c1e03c0000c0000740000383c01c1e
  | 2, 6 => 0xe0f0e70780000380001c1e0000000c0c00700f00383c39c0103030e0f0e00740c0c00303001dfc3c3e0f0e0f800000383c38000
  | 2, 7 => 0x3c3c00c0000740f0f00000001c03c3ce030270080f0f07c3c63e003c3c0000000000f00383c39c1f03030e0f0e707c0c0c00303001d
  | 2, 8 => 0x3c3ce000070780f0f003c31c1d03c3c00f0c00740f0f003c01c0103c3c00f0e00740f0f00303001d03c3c00c0c00700f0f003030001
  | 2, 9 => 0x3c3ce0ffff07c0f0f383c39c1f03c3ce0f0e70780f0f383c39c0103c3ce0f0e00740f0f383c3800003c3ce0f00707c0f0f383031c1f
  | 2, 10 => 0x3ffce0ffe707c0fcfb83f3dc1f03cfde0f3ef07c0f0ff83c3fc1ffffffe0f0e7ffc0ffff83c39c1f03c3cffffffffc0f0f38fcfbc7f
  | 2, 11 => 0x3cfce0f3e71ffff0ffffc3fc1fffc3fff00f80780ffff83fffc1f03fffe0f0e707c0fffc03ffe01d03fff00ccd00740f0f383fffc1f
  | 2, 12 => 0x3c3ce0fce707f8fcc873f35f9de3f321cccd0e778ccc873f3439d03f0000fc07e047f3f78fcfbc7f1fcfde3332f1880f0f38fcfbc1f
  | 2, 13 => 0xe3c3cfcf0e7e7f8f0f07000039ce3332fcccd7e7f8ccc87333439de0000fc0007e7b800007000039c03f3ce0fce7e7c0fcf383c39c1f
  | 2, 14 => 0xe3f3ee0f0e707f8fcf87333439de3f3e0000000000f0f3f3f3dc1f03c3ce0f0e707f8cccbf3f3c39de33321cccd0e7400003f3f3c000
  | 2, 15 => 0x3f0000fff800ff0000001fe10000000ff07f840000000001fe0000000000000000000000000000000000000000038fcfbf3f3df9f
  | 3, 0 => 0x3c00000007f800000003c01fe00330000cc07f840cc0000001fe00000000cc07f800c00003001fe100cc0003307f8000f00003c1fe0
  | 3, 1 => 0x3c0000ff070040cc0003fc0381fc03f00ff000780000003fc0000000000000000000fc0003f01fe103c0000f007f840f00003001fe1
  | 3, 2 => 0x3fc000f0070040ff000330038103fc0ff00f80780ff000000000003c0000ff07f840cc0003fc1fe10000000ff07f800000000001fe0
  | 3, 3 => 0x3fc000ff07f840ff0003fc1fe003fc000ff070040ff0003fc038103fc000ff000000ff0003c01fe103fc000cc07f840ff0000001fe0
  | 3, 4 => 0x3ffc00ffe7f840ffc803ff5fe103fcd00ff2ff840ff0c03fc7fe1fffff00ff07ffc0fffc03fc1fe103fc0ffffffffc0ff0003ffffe1
  | 3, 5 => 0x1cccde3ff2f188733378cccbfe2fffc31fff1ff87fff0c7c3c63e0fc3c31fff18f800fffc03ffffe103fff00ff07f840ff0003ffffe1
  | 3, 6 => 0x3ff000c0c00740ff0003ff1fe10303000ffc00740000003fc001c0303000c0c0074000000000001c1ffcde3ff2ff8c7ff378cccbc62
  | 3, 7 => 0xe33321cccd7ff78ccc87333439de33321cccd0e778000070001ffce00001c0000e73800007000039c03ff000ffc7ff40ffc003fc1fe1
  | 3, 8 => 0x3fc01cffd7f840ff0003fc1fe1e33321cffd0e778ccc87333439d000001cffd00038ff0073fc1ffde3fc01c0000e738000073fc039c
  | 3, 9 => 0x7f800000380001c1e00000e0000707b8ffc873ff5ffde3ff21cffd0e778ffc803fc1fe1e3ff21cccd0e778ffc800000000
  | 3, 10 => 0xe0ff070780f0f383c39fff03c3c000007f800f0f383c39c1f03c3ce0f0e707c0000380001ffe00000e000070780000000001ffc
  | 3, 11 => 0x3c3ce0ffe707c0f0f003ff001d03c3ce0f0e707c0f0f00333001d00000e0ffe00000ff0383fc1fff03fc000ff07f840ff0380001c1e
  | 3, 12 => 0x3ffc00ff07f840fff383c39c1f03ffc00ccc0e740fff00303001d03ffc0000000000ff0383ff9fe103fc000ffc7f840ff0003fc1fe1
  | 3, 13 => 0xff00000000000000000000e3ffefcfff7fff8fff87333439de0000fc0007ff80fff383ff9fff03ffce0ffe707c0fff003ff1ffd
  | 3, 14 => 0xff0007ff800003fc001fe000000000007f8000003fc001c1e00000e0000707b80003fc00039ce00001c0000e700fffffc000001
  | 3, 15 => 0xfc0001c0000e73f000000001fe0fc000e0000707bf00007000039cfc000000000073f00038c001c62fc00000fff8007f000000000000
  | 4, 0 => 0xfc000ffffffffff0003fc001ffefc000ff0007f83f0003fc001c1efc000ff0000e73f0003fc000000fc000e00007ffbf000070001ffc
  | 4, 1 => 0xff030ffc0c7ffffc0c00303001dfcccdff332fffbf33378cccbc62fc3c3ff0f1fffbf00fffc03fffefc003ff001fffbffffffc001fff
  | 4, 2 => 0xff3321cccd0e77fccc800000000fc000ffccd7ffbf0003fc001ffee3332ffccd0e778ccc87333439d00000ffccd0003fcc03ff301fff
  | 4, 3 => 0xfc000fff0e7ffbf0003fc001ffe03c3cfff0e707c0f0f383c39c1f00000fff0e0003ff003ffc01fffff332ffccd7ffffcccbfc001ffe
  | 4, 4 => 0xfff3efffcf7fffffcf87333439dffc3cfff0e7fffff0f3ff031fffffc3cff0007ffbff0f383c39c1fffc3c1cc0c0e77ff0f000000000
  | 4, 5 => 0xfffc000ff07f87fff007330039dfffc0000000003f0003fffc1ffefc000ff0007ff80ff03fffc1fe103fc000ff07f8400003fffc0000
  | 4, 6 => 0xc0c00000000000001fff00000000000003ffff3ffff9fffffff2ffffd7ffffffc87333439dfffc0ffff07ffffff03fc001ffe
  | 4, 7 => 0xfff0e000000003ff33400000000ff00000000000383ff8000000001cffd00000000003fc000000000e0f0e00000000073334000
  | 4, 8 => 0xfc03ffffff807bf00fffc03e01e03ffffffff80040fffc03ffe00100000ffffffffc00003ffffe00100000fffff800000003fffc0000
  | 4, 9 => 0xe00001c0000e700cc03ffffe38103030fffff80740c0c00303001d1cccdffffff188733378cccbc62fc3c3fffff8f83f0f0c7c3c63e0
  | 4, 10 => 0xe000070780f003fffffc01e3332fffff8e778cccbffffe000e33321cffd0e778ccc87333439de333200000000380003ffffe39c
  | 4, 11 => 0x3c3cfffff80000f0f383ff9c1f03c3ce0f0e707c0f0f07333401d03c3c00c0c00740f0f00000000000000ffffff07800003ffffe000
  | 4, 12 => 0x3fc000000000000003ffffffe000000fffff80000000000001fe0e3f3effffffe7f8fcf87333439d03c3cffffff07c0f0f3ffffe01d
  | 4, 13 => 0x3ffce0f0e707c0fff000000000e3ff2ffffffff78ffc87333439d03fc0fffffff840ff03ffffe00003fc000ff07f840ff0073334381
  | 4, 14 => 0xff332000000003f0003fffffffefc000fffff8003f0003fc001ffefc0001cccd0e73f00000000000003ffcffffffffc0fff003fc1fe1
  | 4, 15 => 0xfffff000000007ffffc00000000fffc0ffffffffffff0000000000ffc3cfffffffffff0f000000000ff332ffffffffffccc87333439d
  | 5, 0 => 0xfffffe3ffff18ffffff8cccbc62fffffe3000718bfffff80c09c02fffff1f0f18f83ffffffc03e01efffff00fff8007ffffc00001fff
  | 5, 1 => 0xfffff1ccc00e77ffffc7303039dfffff1c0000e73ffffc0333039dfffff00cc00e07ffffc0303001dfffff000000073ffffffcfcffe2
  | 5, 2 => 0xfffff00f007007ffffc7f3f63fdfffff1cfff8e77ffffc7333439dfffff1cccd0e73ffffc73334381fffff1cccd0077ffffc73334000
  | 5, 3 => 0xfffff00ff07f87ffffc03fc0000fffff000007f83ffffc00000000ffffffcfcf7e7ffffff83c39c1ffffffe0f0e0003fffff80001c1e
  | 5, 4 => 0xfffffffff07ffffffffffc39ffffffffffccd7fffffffffc001ffefffffff0000003fffff83ff9ffffffff1cffd7ff7ffffc73ff439d
  | 5, 5 => 0x3ffffffffffffeffffffffffff87ffffffffffc1fffffffffff8e77fffffffffe000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4111020800000104440820000004111020800000100400800000000905004800000090010008000000000000000000000000485
  | 0, 1 => 0x6d55424a000001b5550dad000004955036940000191410c8d000002c444163400000b111058d000002440412340000124540920
  | 0, 2 => 0x48140000000900900509001001a2401400000004800001b5550dad000000000000000000000000000000006d55436b400001b5550dad
  | 0, 3 => 0x49540000005b149505191411c9f2541400000525d84440b111079d61110000001a5431111044418620c4440000041092050024140360
  | 0, 4 => 0x6d5546d5546de9b5550000016d76d554000005b5db5550000016d76d554000004949b5551b5551fff6d554000005b5d2550125541fe5
  | 0, 5 => 0x282800a0a000008888b333458d022220088900000222504cca8200088900222800000a0c002860000002b0000b8001b5551b5551fff
  | 0, 6 => 0x2aab6dfffb6b40aaadb7ffedad02aab41bbba0800aaac02aae00002aab00aab80000aaac02aae00002aa800aaa00000aa0002a80000
  | 0, 7 => 0x1400d82002800a4aaac4aaae000d81431200189024000c6c146120900033600580224000c480060006ffff00aabdb5dbfffc02aaf6d7
  | 0, 8 => 0x2543ca400e527c900f391438c9f2403ca400e006b844c8d003469da00323c44d1676800c8d00340181c44d82002c108500370c44a822
  | 0, 9 => 0xb403fb600f806ad00fed803e01ab403f9200b804ad00fed803e01a9002bb600f8022d00f2d803801ab4036b600d006ad0052d801001a
  | 0, 10 => 0xb48bfb622f806ad0afed82be01afd57fb600fdb7f655aed803f6cdb403fb600f806ad00fffd57edbfb403fdb55bb6ded00fed803e01a
  | 0, 11 => 0xc0302180c10c00623240c8ca060182c3030b18180713140c0c3062180c143130a180603040c0c2060b6abfb6aaf806adaa52daa9001a
  | 0, 12 => 0x902831b0f1848360f006c3c0360d83421b0d10d83605016c540b60d81401b0500d8120f01257c0fe5483c0090f00d8300c08f131478d
  | 0, 13 => 0xd83c35b1f1ad8360f0d6c7c6b60d83c31b0f18d8360f0c6c3c6360d83c31b0f18d8360f0c68386340d83c3120a1890360f0c6c3c6360
  | 0, 14 => 0xd8bcb5b3f3ad8362f2c6cbce360d83eb1b0fb8d83f5f5c6c3c77f7b56971b0f1d6df60f0c6c3c6360d83c37f5f5bfb760f0dd9696ecd
  | 0, 15 => 0x6c2cc0b0a60081303300c0980204404c0100600bf0ffefc3fe37a6c3fcad0fe0deb6afad6efeeb60dabeb1bafb8d836a5a06e968360
  | 1, 0 => 0x18cc9c3332e180532370cccb82210889c3332a080733130ccc18621cc4cc33126188711130c4418620ccccc133261882330104cc1860
  | 1, 1 => 0x1cccdcb372e588733370cccb8621cccdc3332e188733370cccb8621cccdc3332e1887333708c8b8421cccd82222c108733370cccb862
  | 1, 2 => 0x1ccefc333be189f77770cccbef771999c3332bad5737370cccba623ccddc3332e1c8733370cccb8621cccdef776f7bc73336b999b5cf
  | 1, 3 => 0xdc544db1506d8b13c3b60f0db02bccfff733fe1eaa33c9d4cf58789cccfd3333e1887bbbf0eeef8621e666c3999618873b3f0cecf862
  | 1, 4 => 0x2303024c0c12740c0809303048d0202024c0c00208c0409301049d210102440412740c00003000485defefdbbfbed8b73f3f6cfcfb62
  | 1, 5 => 0x2743424c0c527c9d0d09303149f6313024c0c1a749c0d09303049f230302cc4c16748c0c09303049d2303024c0c12748c0c002020010
  | 1, 6 => 0x41100084401e14ec3c49f0f24fd2703ca4c0e127c9c0f29303849fa303234c0d12748eaec93abe49d2383824e0e12748c8c89323449d
  | 1, 7 => 0x633102ccc41e758c4c0b313079d611102c4441e755cc362b30a787433002ccc41e350cc0023300785433000088008000880023300100
  | 1, 8 => 0xe111010000084304400f111078da10103c444167600000f1110108633302cccc1e758ccc09323069d433202cccc1e348c8c0b333059d
  | 1, 9 => 0xe31103cc441e7786664f199a79de13123c4c51e77844c8f113479de11103c4441e7784440f111079de11103c4441e7784440d101069d
  | 1, 10 => 0xe33103ccc41e778cc40f331079dc33003ccc41e378c4c0f313079de31303cc4c1e778c4c0d303069de31303cc4c1e768c0c0f313059d
  | 1, 11 => 0xa32323cccd16760c888f333458d8e6663cccd452a08888f333458d822223cccd04220888842224000e33303cccc1e778cc40f331079d
  | 1, 12 => 0xe33323cccd1e778ccc8f333479de33323cccd1e778ccc8f333479dc33223cccd1e370cc88f333478da32323cccd16768c8c8d323449d
  | 1, 13 => 0xe33323cccd1e778ccc8f333479de333218cc91e578ccc8d323469de333234c8d1a778ccc946664a30e33321088908438ccc8f333479d
  | 1, 14 => 0xe33323cccd1e778ccc8f333479de33323cccd1e778ccc8f333479de33323cccd1e778ccc8f3334318e33323cccd1e778ccc8f333479d
  | 1, 15 => 0xe333b3cccf9e77bddd8f33357dfef7763cccd5f7facdc8f33347dde73363cccd1e7f8ccc8f333479de33327dddd3ef78ccc8f73747bd
  | 2, 0 => 0xf733fbeccf9e7fcccccfb33679de3bbb3ceef9e778eeecf3bbe79de3bbb3ceef9e778eec8f3bb479de3b3a3cecf1e778ceccf33b679d
  | 2, 1 => 0xfb3f33fcfd9ff7ecfccfb3b67ddf33b33fcfd9ef7ecdc8ff3747fdf93d33f4f59ff7e4540fd1507fdeb3f23dcfd1ff7dccfefb33e79f
  | 2, 2 => 0x2383064f0c32764f00d4bc07c8503c0040f0072140f0000380148503c0000a0040000a00103c0080001400405007217eefecffbfe7fd
  | 2, 3 => 0x25414e4504727c9505391411c9f25414e4504727c950529101149f25414800004048000039141080823c3064f0c72748f0c09383149d
  | 2, 4 => 0x27434e4d0c727c9d0d393431c9f27434a4c0c527c9d0d393431c9f27414e4d04727c9707391c19c9f25697e45a5f27c950f391439c9f
  | 2, 5 => 0x2828a4e0e00200a0a20282800027c34e4f0c727c9f0d29383149f27c14e4f04727c9f05393c11c9f27c14a4e04527c9f05393c11c9f
  | 2, 6 => 0x27c3ce4f0e727c9f0f393c39c9f27c3ca4e0e527c0f0a393c39c8d23838e4f0e32748e0e29383849d4a968e4f0e29200a0a393c38808
  | 2, 7 => 0x27c3ca4e0e527c9f0f29383949f27c3cc0b0a60489f0f22696913227c3c80a0a40489f0f393c39c9f27c3ce4f0e727c9f0f29383949f
  | 2, 8 => 0x27c3ce4f0e727c9f0f393c39c9f27c3ce4f0e727c9f0f303c29c9727c3ca4e0e527c9f0f29383949f27c3ca4e0e527c9f0f29383949f
  | 2, 9 => 0x27c3ce4f0e727c9f0f393c39c9f27c3ce4f0e727c9f0f393c39c9f27c3ce4f0e727c9f0f393c3981a27c3ce4f0e727c9f0f393c39c9f
  | 2, 10 => 0x27ebce4fae727c9f8fb93e3dc9f27cbde4f2ef27c9f0ff93c3fc9f6fd7ce4f0e7b7c9f0f393c39c9f27c3cedf5e76fc9f0f397c79cbf
  | 2, 11 => 0x2fcfce5f3e73fedf0ffdbc3fc9fb7c3fb6a0fc0689faff93ebfc9f27ebfe4faff27c9fafe93abf49f27ebfa4eafd27c9faff93ebfc9f
  | 2, 12 => 0x27e3cecfce767f8fcc9f3f35f9de3f323cecd5e778ecc9f3f34f9d43f0048fc07e14ff3f79fcfbcff3fcfdc3b3ae1c8df2f79fcfbcbf
  | 2, 13 => 0xe7d3cfcf4e7e7f9f4f2f393979fe7736fcdcd7e7f9dcdaf333579fe5514fc5447e7f95452f111179f67f3cecfce7e7d9fcf393e39e9f
  | 2, 14 => 0xe7f3ef4f8f7a7f9fcfaf3b3d79fe7f3e90a8b484a9f8fbf3f3dd9fa7e3ef4f8f727f8ecebf3f3cf9de3b3abcecf1e760a8abf3f3c908
  | 2, 15 => 0x4956b4955bff952550125541fe549540495507f952550125541fe549540495506d812550000001240000004955024839fcfbf3f3df9f
  | 3, 0 => 0x4bd4049f507f952f50127d41fe54b74049dd07f952dd0127741fe54b74049dd07f952d50127541fe549dc0497707f9525f01257c1fe5
  | 3, 1 => 0x3e8049ff076950ee0127fc0fa526a9449ff024c80aa0127fc092002a8000aa000012fd0127f41fe54bd4049f507f952f50127d41fe5
  | 3, 2 => 0x4bfc040fa07b152ff0023b817c54bfc024aa449212ff0002a812404bfc049ff07f952ff0127fc1fe54bfc049ff07f952ff0127fc1fe5
  | 3, 3 => 0x4bfc049ff07f952ff0127fc1fe54bfc049ff07f952ff0127fc1fe54bfc049ff06d812ff0127fc1fe54bfc049ff07f952ff0127fc1fe5
  | 3, 4 => 0x4bfe849ffa7f952ff8927fe5fe54bfc949ff2ff952ff0d27fc7fe56ffd449ff07fdd2ff0127fc1fe54bfc06dff47fb52ff0127fc1fe5
  | 3, 5 => 0x1eecdcbff2e589777372ddcbfe7dbfc35bff1ff976ff0c6ebc7360dabc35bff1ad812ffad27feffe54bfeb49ffbff952ffad27feffe5
  | 3, 6 => 0x6bff024eac5b752ff81b7ff1fed23ab06dffc36f48ea41b7fd0dbd230306dd5c36f484041b5550dbd5ffcdcbff2ff9d7ff370eecba62
  | 3, 7 => 0xeb7727dddd7ff7addc8f33357dde33327dddd3ef7a5541f5551ffde95503c4445f7784441f5550fbd6bff06dffc7ff5affc127fe1ff5
  | 3, 8 => 0xcbfe27dffd7fb72ff8967fe5fe5e3bb27dffd3ef78eec8f3bb479d82aa27dffd24a3aff41f7fd1ffdebfd03cee45f778ee41f7fd0fbd
  | 3, 9 => 0x6d554c95507fddb555391411edf25414ed55476ffaffc9f7ff5ffdebff27dffd7ff7affc967fe5ff5ebff23ceed5f77affc842aa5250
  | 3, 10 => 0x27e94edff476fdbf5f3b7d79fff6fd7cc9f5a7fddbf5f393c39edf27c3cedf5e76fdb5553b5551fff6d554ed5547ffdb5553b5551fff
  | 3, 11 => 0x27ebcedffe76fc9faf3b7ff9dbf27ebce4fae727c9faf2b3bb959f02aa8edffe24a1bff53b7fd1fff6ffd4c9ff07fddbff5393e91edf
  | 3, 12 => 0x6fffcc9ffa7fddbfff393eb9edf6fffcaceee5f7dbfff293ab96df6fffc80aaa49492ffa3b7ff9fed4bfe8edffe7fb52ffa327fe9fe5
  | 3, 13 => 0x90000ff55424a24000248000000efffefdfff7fffbfffaf3bbd7dfed554fd5547ffdbfff3b7ff9fff6fffcedffe7ffdbfff3b7ff9fff
  | 3, 14 => 0xfd554ff5547fff65503fd551fedd9540db5507f96d5053fd551dbfb5414f6504727fc4443fd550fbdf1110be4441e7640003fd550928
  | 3, 15 => 0xfd554ff5547ffff55536d541ff7fd554f65047b7ff5552f91117dffd554b64045b7ff55534c441a72fd55492000494bf555248001252
  | 4, 0 => 0xfd554ff5547ffff5553fd551ffffd554ff5547ffff5553fd551ffffd554ff5547ffff5553fd551b7afd554ff5547ffff5553fd551fff
  | 4, 1 => 0xff574ffd5c7ffffd5d2db0316dffddddff776fffff77774cccba72fd7d7ff5f5fffff55fffd57fffffd557ff555fffff5553fd551fff
  | 4, 2 => 0xff776beccd5f7ffddda4a225252ff776ffddd7ffffdddbff775ffff3332ffddd3ef7ccccafb33479d92222ffddd24a3fdd53ff751fff
  | 4, 3 => 0xffd7cfff5e7fffff5f3ffd79fffb7c3cfff5e76fedf0f3dbc39c9f92828fff5e24a3ff553ffd51fffff776ffddd7ffffdddbff775fff
  | 4, 4 => 0xfff7efffdf7fffffdfafbb3d7dfffd7cfff5e7fffff5f3ffd79fffffd7cfff5e7fffff5f3dbc39edfffd7cbee4e5f7fff5f24a829252
  | 4, 5 => 0xfffd4dbff07fdffff52fbb917dffffd492aa0494bfff53fffd1ffffffd4ffff47fff6ff03fffd1feddbfc0dbff07f964aa03fffd0928
  | 4, 6 => 0x92aabb6eaf80224aaae4aaae48592aab92aab8003ffff3ffff9fffffff6ffffd7ffffffdafbbb57dffffd4ffff47ffffff53fffd1fff
  | 4, 7 => 0x92aabfffffa4a24aaafffffe92892aabfffffa4a24aaafffffe92892aabfffffa4a24aaaf6ffee92092aabf6fafa0224aaaefbbbe108
  | 4, 8 => 0xb6abffffffa4eadaafedaabe01a92aabfffffa4a24aaae4aaae00092aabfffffb6b64aaafffffe92892aabfffffa4a24aaafffffe928
  | 4, 9 => 0xf3bbbbeeef9e774eeafffffefadb3abbfffffb6f6ceaeedbabe49d9eeeffffffe5aa7bbbf4eeef862dabebfffffada36afae6ebee360
  | 4, 10 => 0xb7ebff6faff27e4faaffffffdadf3bbbfffffbef7ceeefffffeb38f3bbbfffffbef7ceeeefbbbe79df3bbb92aab8843ceeefffffefbd
  | 4, 11 => 0xb7ebffffffe4eadfafffffffdbfb7ebff6faff27edfafefbbbf59fb7ebfb6eafd27edfafe4aaaf012b7ebfffffff6fedfafffffff93a
  | 4, 12 => 0xdbfeb92aabc9036ffafffffffeddbfebfffffeda36ffaf6ffeffe5f7fbfffffffeffdfefefbbbf79fb7ebfffffff6fedfafffffffdbf
  | 4, 13 => 0xffffff6faffb7fffffe4aaaf252fbffbffffffff7effeefbbbf7dddbfebfffffffb76ffaffffffb68dbfebdbffbff976ffaefbbbf7cd
  | 4, 14 => 0xfffff92aabc94bfffffffffffffffffffffffedebffffffffffffffffffbeeefdf7fffffe4aaaf252fffffffffffffffffff6ffefff7
  | 4, 15 => 0xfffff92aabc94bffffe4aaaf252ffffffffffffffffffe4aaaf252ffffffffffffffffffe4aaaf252ffffffffffffffffffefbbbf7df
  | 5, 0 => 0xfffffd3bbbe9cbfffff4eeefa72fffffd3bbbe9cbfffff4aeafa52fffff9bafbcdcbffffedaabf25afffff92aabc94bffffe4aaaf6d7
  | 5, 1 => 0xfffffbeeefdf7fffffefbbbf7dffffffbeeefdf7fffffefbbbf7dffffff9aeebdf5fffffedbabf6dffffffb6eafdb7ffffff6efefb72
  | 5, 2 => 0xfffffd2fabfb5fffffeffbff7fffffffbeeefdf7fffffefbbbf7dffffffbeeefdf7fffffefbbbf7dffffffbeeefdf7fffffefbbbf35a
  | 5, 3 => 0xfffffdbffbffdffffff6ffefb72fffffdbffbffdffffff6ffefb72ffffffefefff7ffffffdbebfedfffffff6fafe96bfffffdbebfedf
  | 5, 4 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffedebffffffffffffffffffffffffffffffffffffffff
  | 5, 5 => 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb7a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 685 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_672 : ∀ i, 672 ≤ i → i < 685 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 13 672 = true)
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
private theorem wjoin_0_96 : ∀ i, 0 ≤ i → i < 96 → wireDOK i = true := range_split wjoin_0_48 wjoin_48_96
private theorem wjoin_96_192 : ∀ i, 96 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_96_144 wjoin_144_192
private theorem wjoin_192_288 : ∀ i, 192 ≤ i → i < 288 → wireDOK i = true := range_split wjoin_192_240 wjoin_240_288
private theorem wjoin_288_384 : ∀ i, 288 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_288_336 wjoin_336_384
private theorem wjoin_384_480 : ∀ i, 384 ≤ i → i < 480 → wireDOK i = true := range_split wjoin_384_432 wjoin_432_480
private theorem wjoin_480_576 : ∀ i, 480 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_480_528 wjoin_528_576
private theorem wjoin_576_672 : ∀ i, 576 ≤ i → i < 672 → wireDOK i = true := range_split wjoin_576_624 wjoin_624_672
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_576 : ∀ i, 384 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_576
private theorem wjoin_576_685 : ∀ i, 576 ≤ i → i < 685 → wireDOK i = true := range_split wjoin_576_672 wcheck_672
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_384_685 : ∀ i, 384 ≤ i → i < 685 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_685
private theorem wjoin_0_685 : ∀ i, 0 ≤ i → i < 685 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_685
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 685 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_685 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 685 then wireAt i else 0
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
private theorem z4_c0 : span (Z 4) 24 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok z4_c0
private theorem z4 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := z4_b0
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
private theorem z5_c13 : span (Z 5) 4 416 = true := by decide +kernel
private theorem z5_b13 : ∀ i, 416 ≤ i → i < 420 → Z 5 i = true := span_ok z5_c13
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 5 i = true := range_split z5_b4 z5_b5
private theorem z5_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 5 i = true := range_split z5_b6 z5_b7
private theorem z5_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 5 i = true := range_split z5_b8 z5_b9
private theorem z5_m0_5 : ∀ i, 320 ≤ i → i < 384 → Z 5 i = true := range_split z5_b10 z5_b11
private theorem z5_m0_6 : ∀ i, 384 ≤ i → i < 420 → Z 5 i = true := range_split z5_b12 z5_b13
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 5 i = true := range_split z5_m0_2 z5_m0_3
private theorem z5_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 5 i = true := range_split z5_m0_4 z5_m0_5
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5_m2_1 : ∀ i, 256 ≤ i → i < 420 → Z 5 i = true := range_split z5_m1_2 z5_m0_6
private theorem z5_m3_0 : ∀ i, 0 ≤ i → i < 420 → Z 5 i = true := range_split z5_m2_0 z5_m2_1
private theorem z5 : ∀ i, 0 ≤ i → i < 420 → Z 5 i = true := z5_m3_0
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
private theorem z6_c55 : span (Z 6) 9 1760 = true := by decide +kernel
private theorem z6_b55 : ∀ i, 1760 ≤ i → i < 1769 → Z 6 i = true := span_ok z6_c55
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
private theorem z6_m0_27 : ∀ i, 1728 ≤ i → i < 1769 → Z 6 i = true := range_split z6_b54 z6_b55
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
private theorem z6_m1_13 : ∀ i, 1664 ≤ i → i < 1769 → Z 6 i = true := range_split z6_m0_26 z6_m0_27
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 6 i = true := range_split z6_m1_8 z6_m1_9
private theorem z6_m2_5 : ∀ i, 1280 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m1_10 z6_m1_11
private theorem z6_m2_6 : ∀ i, 1536 ≤ i → i < 1769 → Z 6 i = true := range_split z6_m1_12 z6_m1_13
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m3_2 : ∀ i, 1024 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m2_4 z6_m2_5
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m4_1 : ∀ i, 1024 ≤ i → i < 1769 → Z 6 i = true := range_split z6_m3_2 z6_m2_6
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 1769 → Z 6 i = true := range_split z6_m4_0 z6_m4_1
private theorem z6 : ∀ i, 0 ≤ i → i < 1769 → Z 6 i = true := z6_m5_0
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
private theorem z7_c31 : span (Z 7) 22 992 = true := by decide +kernel
private theorem z7_b31 : ∀ i, 992 ≤ i → i < 1014 → Z 7 i = true := span_ok z7_c31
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
private theorem z7_m0_15 : ∀ i, 960 ≤ i → i < 1014 → Z 7 i = true := range_split z7_b30 z7_b31
private theorem z7_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 7 i = true := range_split z7_m0_0 z7_m0_1
private theorem z7_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 7 i = true := range_split z7_m0_2 z7_m0_3
private theorem z7_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 7 i = true := range_split z7_m0_4 z7_m0_5
private theorem z7_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 7 i = true := range_split z7_m0_6 z7_m0_7
private theorem z7_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 7 i = true := range_split z7_m0_8 z7_m0_9
private theorem z7_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 7 i = true := range_split z7_m0_10 z7_m0_11
private theorem z7_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 7 i = true := range_split z7_m0_12 z7_m0_13
private theorem z7_m1_7 : ∀ i, 896 ≤ i → i < 1014 → Z 7 i = true := range_split z7_m0_14 z7_m0_15
private theorem z7_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 7 i = true := range_split z7_m1_0 z7_m1_1
private theorem z7_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 7 i = true := range_split z7_m1_2 z7_m1_3
private theorem z7_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 7 i = true := range_split z7_m1_4 z7_m1_5
private theorem z7_m2_3 : ∀ i, 768 ≤ i → i < 1014 → Z 7 i = true := range_split z7_m1_6 z7_m1_7
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 1014 → Z 7 i = true := range_split z7_m2_2 z7_m2_3
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 1014 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7 : ∀ i, 0 ≤ i → i < 1014 → Z 7 i = true := z7_m4_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446739679823822848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446739679823822848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446739679823822848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [2, 11]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [3, 13]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [6, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282285868052935755296296001096122368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340282285868052935755296296001096122368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282285868052935755296296001096122368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282285868052935755296296001096122368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_113743__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340282285868052935755296296001096122368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (15 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y true) ≠ renamed (Fin.snoc y' true) :=
    ⟨fun i => (15 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_113743__k11.GateElim.gate_elim 6 renamed true u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18446739679823822848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18446739679823822848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_113743__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_113743__k11

theorem PEqualNP.Outside.V_meta_113743__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282285868052935755296296001096122368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282285868052935755296296001096122368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_113743__k11.Seven.upper, PEqualNP.Outside.V_meta_113743__k11.Seven.lower⟩
