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

namespace PEqualNP.Outside.V_meta_112358__k11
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
def goal_63 : Nat := 0xfffffffefffec000fffffffefffec000fffffffefffec000fffffffefffec000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(1, 17), (1, 33), (2, 18), (2, 34), (3, 19), (3, 35), (4, 20), (4, 36), (5, 21), (5, 37), (6, 14), (6, 22), (6, 38), (7, 15), (7, 23), (7, 39), (8, 24), (8, 40), (9, 25), (9, 41), (10, 14), (10, 26), (10, 42), (11, 15), (11, 27), (11, 43), (12, 14), (12, 28), (12, 44), (13, 15), (13, 29), (13, 45), (16, 17), (16, 18), (16, 20), (16, 24), (16, 48), (32, 33), (32, 34), (32, 36), (32, 40), (32, 48)]
def r1sG : List Nat := [1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 9, 9, 10, 10, 10, 11, 11, 11, 12, 12, 12, 13, 13, 13, 16, 16, 16, 16, 16, 32, 32, 32, 32, 32]
def r2sG : List Nat := [17, 33, 18, 34, 19, 35, 20, 36, 21, 37, 14, 22, 38, 15, 23, 39, 24, 40, 25, 41, 14, 26, 42, 15, 27, 43, 14, 28, 44, 15, 29, 45, 17, 18, 20, 24, 48, 33, 34, 36, 40, 48]
def mpG : Nat := 0x3ffffffffff
def pool6G : List Nat := [7834205825060, 35253278347824, 12163466006040, 35214706421793, 17639650102802, 12163886428177, 14323985945102, 17648560123928, 14431275589924, 12232185225512, 17622436548116, 14341165421582, 7744096048142, 35231888316456, 12232287327280, 12124964262926, 12232286539298, 14341435827214, 17729844420912, 7834239373602, 12125232181262, 7752687556622, 35231888315428, 14431209721384]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 2
  | 4 => 33
  | 5 => 518
  | 6 => 1759
  | 7 => 941
  | 8 => 46
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe0a11be542044aa0
  | 4, 0 => 0xfbba8272f3127127f2245ea4f210bb62f136526fefb068a3ebc841eceb3b7289d8a96881c7e2258bbba200b1b402fa44a8ea97df91af426c915fb7fe884e965a86aa5fbe801ed9db78b025ae774639c661692c4d5d1db12d5b52afc35113975e408a2dda2d1d8697267b0311254731032055a03c1935f5ff156628ff1007af500a4dc69a
  | 5, 0 => 0x1f93ee431f44884e1f139f521e131d721d5d84901d25d8a61cf129281c46d5861beb2e0f1b7aef801b0c2e1e1afc54701a85aaba1a30c57219b79ddc19743572190633ba16be3e2116456522163c48ac15e68d4715bfd31615acb9f01523be9d1522063813a14386136f256d134f8851132332ec12d7e2f112b6d5f210d123a510a2d7e6105b3d3c101983c8100e86500fe9caf40fdbf8460e7f82b20e2457b00d2a21ef0c1404440bbcbba10b8a882e09d35b7809b8b9b609b679180895f4a707deed86074d3b48062591a40588b0970524cb0404f021d5046fbdb103ef8ecb032c1565030086590267984d0208b0e3018ad8a50120082000da57b70096b554
  | 5, 1 => 0x3e400e993e0710103ccdc3343cae9b063c5cbf843c3c27ee3bfe42a73bf62f6c3a16e17638b0b1f2389811ca3838a92b3792982f370def8736c961f036b6d08036522a8336477bfd363fe2a935a622bd359bf7e933745df03365aa7632fb92be32ca1f5432c20b6f31f33ef931ea19cd31647ae23117db253108df8230d4136e307888b92ee0a88a2ea44c8a2e34c3e22e2c2d2f2e21d6322d8c9c312c9c16d02c3644192bead0642be352202ac51b3d2a9dd446297dd49429738aeb28f612b92882285027d7402127719d7426b842942678dd5a259c2a8e24c2a0552393acae23799626223ff069221e5683210111c120e001921febe2081fcacef91fc31d6c
  | 5, 2 => 0x5e56b7345ce551e85c9a741c5b896f915b20c7135a6a6e375a5377d659980d20598215085927943b59008956581e88ec57f0183757bccbeb56eb187b56dabce756a5765e55fd3b7955f9515c5583cc1b53b4286f523dcf825213f3eb515079bc505542555040af1a4fd929374f29cdb14e1f5bf64d0ac5384ce1b44e4c0b59364b92cbf84abd08af49c1f68f499e652248ea7d8248dd628748bccaf148b973d24897f1394770f2ed47473136474431e04689c26f45af7a4d453db3c644b7f8aa44a6f2ca4490431a43f9e24143f98936439b30ad43901ad9433b234b4306724b41e20f4841d21bcb409b438b40700db6401bf17b4001095c3f08bf2a3e407519
  | 5, 3 => 0x79cd0197790417c5784e38a077fe660177f1d51a77d79b6177bed80c77abfcaf778a9f907659f05b7652dfce75ba49e874c365bc7445150873a069077381e2d4729ddbaf7281962972784c567261943f720c10e871a3b81270dc4822703c6d3c70272bea70101ca8700d18096ec6144f6ec592996eb5c06c6eb5be896e2b49386e1794226dc57cf96d189b286d0148ea6ba2a2dc6b56f85e6b2997a56af068466aeb727d69930a0569421c41693d9bf068bb288f685663b5674e1a7865bb1f2c65b3f095658cbc30654c635d6520360662531cc861ef5f4761d76a686174c6ce610a38865fd9e9c25fce4c485f9b610f5f72c1935f0531d05f03e2fd5eb132c8
  | 5, 4 => 0x969387219656ab89964a0d699638a09494dd6c0194d67d6d949b8fc99471d3c9945fe02e92b94ea092a10670914baa8990fecae3902304668dfe1bd78d572dc38d4912268d3a73448c5d79288c3d17618bcc6c4d8a7a4b5b8a150d9e899d165b89089f5688c2368988c18c1788b5d943888689e087e2929e87df3d2b8773b74a86bbf400869a8cae85ddfa5085b0bbc885621d65855a0dac85436d5c847e04f58456606d8413970583c61bda8389c1d78259d863823c356281da2d2681d4a82a809b88187f0e21e37ee9e8707ee2d1847e0612dc7d78d0547d4e5cca7c6182667bcf98257b9dd5a37b9916c77b8bbd747b3977957b1162ab7a24665a79f16b8d
  | 5, 5 => 0xba5a375cb99a11c9b8a0a7d5b864fdfbb7d063b9b7a997beb64c508ab5b62cdab521f527b4a45cfdb30c1f4fb2c054b4b1fa8e92b1db2da2b126b247b0b68054b06babbdb02940f8af500badae5ba9deae4c19bcaddd0a5eadcc52bdadbe3c81ac1a0a43ab732be0ab41c2a1ab3f1031a905a175a86dd56ea84ab352a7eef885a7ce5d91a798d34da77b858ea75c2c87a6bb0a37a6979f84a6903f25a6834f7ca6697293a5fb8da1a47dd057a3bdbd7ca37e5842a34536f8a31ee1e9a305b57ba1574f13a10649c2a0992796a051c1309fa3590a9f8d7f0d9f59450e9f50d3879d11ccfc9cf7f9bf9cbfb5d399fe4d2099f6a410978b25a2976c9ffa96aed35a
  | 5, 6 => 0xd88eea79d80b27c4d7a09b3dd7996a11d769ce4bd70767a3d6e9315fd6aead87d5288a90d431dc8bd40d697dd3d08594d319c920d2bad0b0d2a52a75d2044c82cfdc3966cfcf1620cf94641ccf426f07cef8c77cce9f28e7ce2babfdce234197ce112de3cd480678ccdea41fcb24d6decaf38a42caf3285ec8c74b52c7a0b545c780be11c6f40e4ec57299c1c5153fa3c50eb80fc4dc9460c45106bcc395c8a3c355ccf9c3158424c2f1b760c2d94813c2351097c1e7b20ac1c6d95ec184892ec1623b40c118e766c0e147c6c0c76375c0584e7abf7a3732be88b34dbe72e73fbe4d9085bdfd6d92bd183084bcf59e08bc83f5cebbe87f14bb5fb043bae543c3
  | 5, 7 => 0xfd4b152bfcebf0a5fcbe428afbc53f00fb66b112fa839bbaf9707464f8844c2ff798fe70f6db87b9f6d27c7ff69aee1ff4dd1649f49e3d2af478dc3ef44b7ca7f3d6cd3af336f254f2f2f485f2f2dc26f2db0d1df2b0ca33f2477bf1f22c5607f1d380edf1c51655f1377f62f0b2bbacf0132040eed42098eec5f9a1ee842306ee7a4a2fee74c28cedf6f04eedd658b8ec558534e9b38133e80e40a9e7398914e727e803e6b87bebe6a3d098e5c0a377e57bfc44e579d39ee41c2e01e3d5d57be2b96b7de1fd4f8ae1e5a43fe1e1a86ee1528627e0588107e01e0d70dede6c45de0fb36eddea800ddcc282c7dc7c1803db6a9479db41e18ddab9d744d8c458cb
  | 5, 8 => 0xff80c455ff41b04aff3a8b08fe4ecc05fe3ca7e1fda880a5
  | 6, 0 => 0x84de90c0846951a0838a80e0808e29207e8fdfb07a27fec076544d30744552d073d06f2072c6d1f0712e10a070a282407034b7f06fc084b06ac1f1606aa83e806aa428206a973f706a7f96806a0f18c06859ddc065d3d5905ead47705d132ca04acf97404a2b7d3049ba3aa045dd3cc045a31c5041ed5b40413870c04031eb703f7a40b038203d603521989033d4fa70337e1d203347537032c26c1031c72af0300d05102e750dd02a19a7b0291f5960276de4e0272ade90270f0a702620266025e5084021bc78501d1a7a201cfc98501bb3481015e878b01050fb400d31b4700d2cec200cd251700a0b0a5009da5a0007f68e7007a657e006e7ed500454ffe
  | 6, 1 => 0x123aa32011f4ee4611e323be11debcf5119239ac117c6c9f11647fb010db8f9d10d8d95310b4450410b0d6d41094c6c3108d6dfb107ccc2b105be58b10583fa80f6bb7840f6adb3d0f3e842d0f1d4f220f0ea32e0ee4c90c0e7799c10e62efad0e38b01a0dff27980dd920b80d8c2bd40d8afd610d8980780d5989820d4965320d3b0df90d18bfc30cfb57fe0ce0e7820cb292280cb26ec30ca154640c8aade10c80e6530bed97cd0bca147b0bc915af0bbfb28e0bbcbba10b845d9d0b619e5d0b38ebe60a857b820a3430e70a1f1047098ce86609643866095cae8a094735c209447f5108fec1b208df58de088fc13e08896db0087e210f087600ac0864c5f2
  | 6, 2 => 0x1a6cedbe1a3bbaf11a30478719dd4356198075521980145719737123195ba19d194e8d03191cdc0d18f7901a18ac0f7318a570001813de6f17f3474717e81e9317a4fc3a177c84401768039c1766b2a617616bc01756038a174baffd173cd59b1720da6816e7c4d316c82cb9169a44a516961781168abb4f16827204167eee7216764e001642b0ca1602441e15f978b815e7266115dd518d15c7d8c5159fa24f158781a51575aca91501900414d9ca7014b67c2e147ca2171456a98c144353ac1438b5ce13d56c2a13d1216f139bfebd137b0452135ab4b5130cc59b12e4520812a3ef3a12a2e18d12948a1e128e153d128d22c3128c7367125c166f12529928
  | 6, 3 => 0x236fe3412335a38b233463e32332c8b522ed074d22b8718f22a98a4322a1a2a3229cf3d0227d76022253b8b02251ff68224712a02226ea7e221dc49d22094a8b220256a921ad412121971085215bed4a20f75b5a20ee334f20bed2b1209e212c208757682012dee12001fb171ffca32d1ff5872e1fc37ff61faaa9621f5043851f1208151f08f5581f01a0ae1eac8e6b1ea91a451ea40c521e647e261de9dcf51ddcb4371d7f3d131d5b138f1d5569e41d3d16731d2f53de1d2a2b4e1d28f5721d25ea6d1cf129281ca390a31c67ad571c5e45b51c37c9811c1389a81bc500281b69c04a1b2ebe321b17d4d31ae79fb71ac90d1a1a85aaba1a78a32c1a7543dd
  | 6, 4 => 0x2e5ce8c32e34c3e22e1e3c662df5eb342db556352d9753702d7c113b2d5acd8c2d2b7e292d1d0b902d15b2c82d06d4eb2c6fcbe02c224c902c1706cb2bce28e12bc607db2ba593ef2ba24e932b2d316e2b0586a02affde8e2abb43152aa7d91c2a5e4fbe2a5da1ce2a278cf72a1f00432a10d2a929faa0ef29e98c4a29b13d06297dd49429789fa1293ab39028ea49a228b2c6c828a600a228787444287524372858e29d2841f54c274679b4271c0af92710a2c326eca7fb26e2198d2678dd5a266c06c0264d853d262903e825fe4ceb259485e1254a09ad251b1b35242390d32418bf8f241148c523c362392393acae2391042423844d182375690e23714564
  | 6, 5 => 0x37866f113751fce537334e0e372947ae370d76eb36fb740936ed345c36dce18836c3ffbe36a75b37369cb8c6367ff6ad3649c6393626a5f93600bce335bdf35535bd60913575707e3571c985355c5a49355085cb353ea5f83460a2d13459a9a434477e94343038db33bb875633b14036339ae0f83334e2be333277b333292e07331d4d4f32a8f8ba32931cd8321213ce31fe0d0531f93b9e31f109a731e189b731b120433198182a315242993144511730cf848730cbe07c30beefb930a56afb309c702a3093d18330843acc306914e63059663c3058c0652f927d0e2f5edb232f53ef9a2f085c782ee1849e2ec09e212e82d8542e73abb92e672da42e61a2d3
  | 6, 6 => 0x419aab8e417e354b4158260c411f3911411328b240e4399240998d924022c6b93ff1b3ea3fbde8583fa6ae2d3f8917d63f6dc2573f658c073f4d2ac13f349da03f1598ec3ecf576d3ec8bb423e66698b3e65f05e3e5889e93e56970f3e2197f13e1787fc3dc1e23a3d9ddd433d988b833d192f863d0964093cf125383ce31c9c3c9b23ae3c998df33c4bc4c33c32255f3c144d0b3bebdee63bc7d2223bc31e663b819cd73b53c7a33b1828e53ae911df3ae7d0a73aa243643a947d8d3a3ec4f93a0d2d5f39d94ba639b2701b3976ffb9396315143957c87e39506fb638ca7f2e38ca476838b0b1f23882791f387ed2f3383c03dd381b1671380a297437f30883
  | 6, 7 => 0x4b86fea84b6c7b0d4b6a24814b61e6314b558ce54b4823bb4b35336e4b1d9a554b1234654b0e66dc4affe19c4aef72714ae52d904ad83fdc4ab798c44a923ef74a84249e4a68bb704a3793cc4a1d127b49d4a192497971f749109226490a157348ee2f9648dc2ce348aa915d4895a3e94866a60f4864be7f481eb31148092e6f47faf9c947f4547f47f2a32a47e8a62f47abf32c476695b34737352d466710ac4662ea3a4661748a4656d15945bd5ba2456a0da9455665ca44ea626c44d3bb314471ded44419554743ce69ec43bb798643a44fc64398e7904397fdec438696ef433b7a234319c2e042d8a24b42b5e2d442976a3142504f2d4225835b41f6af72
  | 6, 8 => 0x549449de5485cacc546fa0ed5448f6175439d29a5415a57f53d9e84553b4286f5324fd9352f0d9d752e5fe1d52d83cd952c2bfe952aeeac6529fba64529f7bf5529e66845295d8ff51fdb54b51fc5f2e51e7ed3f51d9883e51c8501851c3ae4151aa1af1518c98525170c53451554ac7514a48c150f19bae50d2440450a658f450800a0a5055be174fe6b6ea4fa8ae874fa780704f98c6144f73099e4f5a5bb44f54ea984f4d4ca74f4337e44f2f846c4f17c0474f05ade74ed554144ed1703b4e93893b4e6253334e11a42f4dddbd3a4dd43a164d9404604d6d785c4d6d5f514d5425494d4ed8184ce105324ccff76b4c5b9c684c55b9164c41a5474be71ff0
  | 6, 9 => 0x5df0df425dc0b3195da12ae25d454e925d2a777a5d0ada5e5d06d9565d017bdb5c76ef205c74714a5c22b63d5be77e025b8cab0a5b6021595b419de15b2f8bbf5b1c856a5abdb0d15a9fccc95a82c9205a7fbe6f5a73293c598f40cb5983aba25979cd845948ee2a5948d5da592e0344592bda1e5919391d5918e547591381dd58f5cb1458d383f55821dcde57ada84e57981f09578abe425782090f57701574576df88e56d28a0656bf066156b8adc2569dbf215694a4925672fa275672e7af566ef9fc564bdec556301aa3561c13c355e00d4b55d8b48355d024dc55b4877655b13bb6557ba2615545d1d3550abdec54d6aa0e54d31b0054d02ab7549a0f15
  | 6, 10 => 0x65b3f09565a6801c6581a161657d22846564cbee654c635d654896c865342028652973c36518378f6502e70864ec3b3a64e4416864cf164964a54ffb649ffe176498cad7649790ec648dba3964678459645c31c96403955063b6cc1c63b5b6ab63a95cdc63a25544639bd41963767e4c6361f6766354f8426344cb666343286f62fb132762d7517862d0424562ab7910628a6dec6269df1162697a546216db62619bf316619b7ecf615ffae861313ef860bdcb9f609703086023d3335ff654bb5ff46bb55fce5da45fc9a70c5fbd69ea5fb4ab965f9c3d365f83559f5f634dc05f6056255f5e014b5edb8c485e5dcc0f5e4e28745e4a749e5e1ea9b05e1deb84
  | 6, 11 => 0x6fbb97076f9c06236f8047b06f1821116ea7c7856ea524106e769ed16e75901b6e67fb316e2099916ddd8f946dcccd2d6db1567c6d62cd1b6d07e3fc6cbc1b146c9066906c73f9c46c6352d66bfb29a36be2a0816bdd55766b999e6d6b8e682c6b56f85e6b564fc86b50fa1b6af1b4856aed17256ae811116ae617c06ac265226aa59c146a9ec9ab6a937e0a6a7784b66a2cb86969fd30a169eb9c1569e439ed699eb8cf6962c4946960d00a695fe4d2692ce4c468f336c768d60ea468d3848068bc4c5e68bb288f6814ae6b6810f1656806c50167cd7d89679aee0e6796aba9678a4a4e67804c4c671e27a76704624e66d667ca664c35bf662d86e865c3b997
  | 6, 12 => 0x78634ea77838b88877d79b6177c9e5f277c9e2ae77b77db777a4ca37776215b87730f7cf771adf507713dfa776ed538b76bfe6e576a6a83b768270b7767f7a39766b6d2c76603bd676178598760d33a875f1962675c9bd8f75b293c8756cde63755bad64750ac3d8750a9f4874b5ebe974aa21ab748df5c5740cf7b8737be103736e90817362fa857358a8ea734368da72e4e7ad72b5b26072a45890727e8ec57237ac4e722597be7213fbba720714e97206a3bd71df159671de002571c4d2a971b01bae71aeb491715b5fcd7157192271406e98712cef817108007e70daecb170be493a709f75877094e4687094df4c707dbe04701275936fde726c6fbd6a8e
  | 6, 13 => 0x82832492823c356281f8d22381e036f78199b4cf81989f5e818f83b581831c8581694c888115ff0681029ce3809797d7808bda1d8082700e804f83a1802f7138802683fb7fd69ac67fb6138e7f96bc1e7f4ff6f17f33bddd7f2ee4497eff31c87e1498327de4a6ad7dd29fff7d92c6597d7440407d36d36a7d2293997cff81847cb6e4cb7ca64ce07c696c817c2482037beb928d7bb688c17bb4f0b37b968ad77b54894c7b4643357b10ef017ae098ff7ad66d417ac4318f7a52c6e97a33a75f7a3223ef7a2ddffc7a0d9b9679fd4a7279f7a0c779da817f79cbbf4879c8215079baccb27995a453792eadd879033dfc78eaae9c78c8c111788e6d497875334a
  | 6, 14 => 0x8a90f3578a37faed8a27aab28a0d662289e2b31789bed45189b7e9ab89867d5288cc1a6788a54dd58897308288659a438847cad287bb583487b7621e87b2772887a215718799548b876e5c8d87613c02875f9e6c875c9fc48751f4ce87516d7e86f4177c86ee53f286b7642f86a9da79863c4b9385f987dc85e4d3c685c92b7c85b2a79685a6dfa285a0a7a985972e5d8587a68e856d3301855bc94d85266f5f85164c9d84eb2ff984d4a58184bd147584a4658f84941dc1847e04f58474fd3c846abfbb8441b93e8427d92283d798bb83d2338383cd53da839bcb6a838e82b8833fd516833f4fdc833ea177831ffd5a82e5648582c4b65282b5cbb582b1dc98
  | 6, 15 => 0x93a3241d938889679387f313936636a193566aa3932fb4ad9306338592f8097f92e3794a92aa26149294944c923b4d4391e3f23191d02bb991be74fb9193c3f39184a6c6913376dd912be68e9085827990583bbe90539ba69008da1490057e1c8fb924738f48c3a58f3df72d8f2c0d788ef934e88eee96fb8ee7445a8ebfe1518e9c40878e5fd7478e57bab28e24b6c48e03bf888db5344e8db529bc8d97146f8d827fa68d80a59a8d7d9de38d50bbf48d1d29358d162bd98ce7b9ed8cc53a928ca266bc8c6bdf208c66b7398c5e07ce8c22ca0a8bf8ad168bf354c18bcca44d8b8670258b7d14a98b7127fa8b70a3758b4211188b0dc3298b0d9f6e8af03ffe
  | 6, 16 => 0x9e1568ad9e1259eb9dc023059dae36a09d9930f19d7d37fe9d6fc8f59d2edf449d11ccfc9d03f6a79cd7c86e9ccb56669c64f7779c5d05f59c3e1d799bfdc6b89bf4a0bd9be5e6819b718e509b5960639b50b54e9b0878569af3f66e9af1a6d19aafbc649aac4f249a94acac9a91fdfd9a6f9d909a6137be9a5088a29a0dccab99e249eb9979738a9970388c996f2f4d9941429c993d5a919868164898636bbf98594b849838bfd697eb23e5979dde0e979933ce97620dce974135d9973574c89728d2d0970ee745969ade58967d50c8962ced2c9629fe6695b72b5d9569885d952d84f89526b55494e8850394a0a44b949861fc945f04c8945ed843944c28d9
  | 6, 17 => 0xa6cf8c91a6c1cf20a695aaefa688a08aa6821a40a6697293a6402e78a60e9a5ba5e78c65a5cab584a5779709a55a74b0a54cc840a534271ba52d92a2a51cb025a500f4f5a42185e1a405b46ea3d3b762a34e9104a34c049aa2f7c798a2845312a1f45cc2a1c2be33a1bb5144a19e916aa188d53da17bc44da14033bda1226c62a116c3ada109bfc6a10649c2a0d051c2a0c89a53a060c86ba055e729a05598a7a04686a9a03b1e73a00a35f49fa71d8b9f99ae619f90bdbe9f5d440c9f5933989f550afc9f4c8d889f4a8e769f28829d9f1280a39f0a00199ef98cf49ebc45769eb7a3689eb5cfe19e835cd69e7a808a9e687bc49e21f99c9e20e42b9e17cbfc
  | 6, 18 => 0xb01037e0b0101bebb00776ebafdeaf70afc73476af98dd3caf5121a9af35fc04af3504c1aeffabe2aee7049faebf4213ae57bd81ae14f4e6adfdd08bade5756fadd15b64add09876ada1eb12ad5e3b4dad0bf0e4acf202e9accb79afac9ed1a0ac905595ac7be725ac7324b9ac3dd80eaba6a522aba085baab96558dab6263abab32ee62ab2d3a89ab209b1bab0c0567aac1c22eaabbbd70aa9e0b5faa9cce58aa4d5ccaaa0c4fd3aa0b27dba9f65c2ca9f38682a9d900c1a9c271cda95b7d2da93f0c6fa9348e2ea927c778a8e64c9ba88a08e4a8860ce2a7f96cc7a7e9ae40a7b51e29a791a954a7876473a7402b2ea720c412a719dc19a6f02346a6d91a4f
  | 6, 19 => 0xba07fc03b9f80dc2b9e5d7d3b9829e9cb93a79d0b8e54ac2b8d98466b8b723fbb8ad7f39b8991715b88b60e6b8749894b8391510b81be427b7ed4b8fb7d870d8b7c36885b7a997beb7880a98b755253db74203acb6efaea4b6d8cd6fb6043ba0b601b857b5f839f3b5db4579b5b62cdab587f407b5591343b55163dcb51444fbb5058be7b4fdb552b4f3c0b6b44b9905b4124c57b3f2af44b38e569bb342a566b33b6ccfb32c20e1b2e55436b2d771ebb2c054b4b2ac420db298777bb2539140b24e74b2b2426f8bb1d533d4b1acf4cfb19242abb18b9d34b184f7d2b17ffef1b17d5d6cb13bb3ffb1072594b0a4597bb08cf081b0657eb3b0651da6b04949e8
  | 6, 20 => 0xc606effbc5f2776ac5938cacc5769d1cc54c2219c4f8b4ddc4dc9460c4cb4fdac4bce472c4bb49dbc4573584c444b9b7c438e28cc4300942c3d86648c396b020c395c8a3c34afc7cc341454ac2bd3f7bc290f99bc288d0d5c26fd132c22c862bc223ba82c20278d9c1c6e78bc19962dac183ea12c10baab8c104a0b1c0d262bac0ca83e9c05ef8b4c003e921bffce274bfd040cabfcef5f8bf818b26bf2582a5bf17dff2bf0941aabef7e71bbebda37ebeb1b340be934fb4be521a44be4b8b82be4b7f02be214416bd9f050dbd50df20bcbad3a3bc4af4cebc42098bbc03baedbb343a5ebb1e73e5bb1d02e4baf6df54baed8d9bbae1668cbacc23dbba9a9eb8
  | 6, 21 => 0xce9abd74ce5ac5afce0cb97dce05a239cdfd96b0cdbf8c0bcd4d26edcd391f2ccd1ac15cccd6a789cccb5886ccc8eefccca86f7acc9b7c2ecc679555cc5fb16fcc3a7a0ecc390ac5cbf2dbcecb76f57ecb6d6a53cb269dc3caeed997cae4ca38cac03323cabd5f0aca7fc677ca4e11cdca3d6618ca118b63ca068328c9dda500c9d7e03fc9723bc0c9189a62c91682c8c90bced1c8f9af64c8f46d55c8d6c0e0c8a4b566c861adecc857506ec828ca87c81f4512c813e1c4c7f3b449c7f0881dc7b194f6c7af3e81c7a76919c78466d1c7838ac0c71c2625c709aed7c6feb5c6c6f8458ac6e0ea3bc6c34accc6c0ce4ac6936ca8c65fd4c7c65e3ff9c60715a0
  | 6, 22 => 0xd775e161d775d268d7516d2ad6e942bbd6aead87d694bbb3d6871de9d6306b5ad62dfe99d62a6ee8d60d5102d5c70b38d5becfc7d581b7a4d5620d4dd530a216d5218509d4fd6b31d46c1991d447011ad3dd6a0ad3ca4879d3c3ff33d3b30d2cd3988779d38e3526d36b7282d32a68ddd3218eabd3011eefd2ed4bbbd2b9bc7bd28779c3d27ce222d27b0670d2534c70d230378dd1d895e8d1d2ec3dd1a36cc6d18fb7f8d18e0e53d17c0583d170c263d159b388d1348cf6d123383dd0fec72ed08b30cbd069b8bfd046bf35d0169b68d0147dcfcff852cacfd61482cfc90367cf503e2ecf468f73cf3efdf5cf3c2a5fcf257720cefd3637ceb1e2f6cea0ddae
  | 6, 23 => 0xe0e19311e077b685e0746716e0580566e047c9dbe03dd0ede0055f76e0015e6edfb2d70adf7d60e7df63f66cdf580298df31e557df0a453fde4c9931de279771de02778addf14ce1ddecfb32dde681ddddb835e9dd88b0f3dd7c1569dd2e1100dcde9eaedcc9f9a2dc8c2deedc711ea0dc68c8a8dc404a56dc331ca6dbd5f4c0dbac4fa6db8c67d2da85435ada7b5f73da5e0d86da45ffc3d9fc28ebd99b76ead9984439d960ce75d907e69cd8f6c28dd8d3399bd8b54c6dd8af0c8ed8997d34d88dc970d884918bd84718c9d833f3e3d8323b7ed8220052d801cf71d7efd9ecd7ecf578d7d8b0b6d7b1e63cd7a547b1d794942dd7884408d778a424d7766248
  | 6, 24 => 0xe908ee1ce90016eae8e2d05ee8dd811de8ac5fd4e7f5d1c8e7eb92a8e7dce850e7ad1222e7934fefe7879311e754bd06e6dc491ce6b34bcce6ae5d5de6a3e1f4e6a3d098e692b722e68f825fe689cb6ce6742d63e65b3ebbe65a30e0e5f97befe5e9e77ee5e696c4e5d8ff68e5c42ea4e5c296c6e5bf5f27e598f35be546899ce513c088e50bb6ebe507d126e5004e88e4c5bc9de4aa6efee44ecd9ae4310bdee4109370e39f8ad2e3918820e33301d0e3120e08e307ecace2ea3c64e28233c5e27abc37e25fbd7fe24f79efe235a5a9e21c3aa4e1fe0030e1f565bfe1c8b963e1933521e190c29ee16d968be148ad8ce11ef245e1091038e106812ce0fbb3c9
  | 6, 25 => 0xf2ecd598f2843c28f261284cf22bff2af20eb813f18fefa8f184b01af16f0b5cf123be55f118a607f11285def0f24b23f0e30667f0defd91f0cc9062f0c12065f037184ef01b7901f0132040f0026914efeea7d8efeca372efcc3f19efbb2d48ef924ed6ef324156ef1976a2eee49c29eec1b166ee862914ee086729edd55083edd2b8acedabec1aed9a5f50ed65362eece57c22ece3ed54ecda33f6ec993de7ec73285eec604ec8ec2b8227ebedbbdfebe02e10ebc46f2cebb7a311eb956ce6eb6d7619eb60b92eeb418217eb3e776aeb0b780fea94fe4aea8e0162ea74cc9cea58f01aea208e79ea18acbfea04092de9ffccc4e9eff5dce9c195fce9bf6018
  | 6, 26 => 0xfc9d3e49fc606629fc1d72a4fc194883fc0b271dfbee2455fb7b3aa1fb0411dcfac4307ffac31b0efac1ce00fab7042cfab00132fa4e3850fa407ab6f9ba6bfdf97d1e85f979ff51f95ea9c3f8e35ce1f8dc9939f8ce71c0f8b8da71f88a61d5f83a78a0f821d21ff81669e9f7e8d76ff7b07101f7759eb3f71b773df719df12f7142d35f7122462f6f17fddf6d32e34f6b8ca74f69aee1ff6849336f6846db8f6561caff61e1f9cf5d240b5f55a79e4f52c5680f5170febf503743ff50128d5f496cb4af48d1ed8f486daccf43b6ab1f4289207f428106bf4170662f3fab505f3d6cd3af3c398d9f39aeafff38dfe05f38566fef373afa4f32330cff2ef1263
  | 6, 27 => 0xffef6679ffbed04cff995fd2ff982a3aff6cf4caff63f199ff62afe9fee8feb7febdea76febcfa88fe9f2fb7fe9d1a96fe97aeb1fe94fe9dfe81d4b4fe7c009ffe40c84dfe2cbfc3fe1b79eefe08e54afdff2131fdf889b6fdd0f259fdc28486fd54fe89fd4f77d8fd2716bcfcf7cf8afcebf0a5fce9afccfccb5bb4
  | 7, 0 => 0x1162bb2611228fcc110e5d161109cf3b10ba07d310a735d6108d6dfb107e9cd91073d4a3106456270f1d4f220ee46b7e0eaedc2b0e7799c10e6bec110e239eb20df434990d8bff020cfc97570cb26ec30c6db15d0c5108db0c1f0e000bbdcae60b8506bb0ad3837a0ab417a50a4423ee0a376628092efea2090f95ba08a9cc26089f33cb086460ee07fa652907ca88f7072cc77206fc084b06edc88306ac1f16068b880005fd5b980580a2f704d5ab2904b5c5ac04971f27048961b6041f65f1040f9ee503ce0a45030a85b5027df79d024753ff021bc78501f2afb10143c5010142391700fce9f100d2cec200cd251700bf5a2e00a9b6ee009da5a000276699
  | 7, 1 => 0x241148c523625cbf233e2fb22335a38b23068a012284770822641004224712a021e1a5bf21bdd8fa21bd913e216e0155216351582151742e20c46e74209774912061d50f2050636b20426ff6203d2ca4203c839220349f492012dee11fe5ed231fd30aa21face0891f2268931e3fc1051e268b4a1dc4750a1d96888e1cbeb3591c4d369a1babc2941b75ba961abf489a1ab8ea191a8c5d501a44c5b71a3cac251a3bbaf119421b8b18fbccf41872376217a1d4e016beacff16be2ba416a993be1660a9ab15ecfb50157dfcbb14ba5037148099ea145da40e13d2224a13b45aae137a88fd1318f67212718a341252c7fe12518a1a11f189ee11cf33d111bc967a
  | 7, 2 => 0x3222731331fb38f831e189b731d4a15631b123d5317830773155c7bc30cbe07c30ad9865308d52963058c065304e092f30426352302f7f702ff722cb2f7ab1342e672da42e5ce8c32e33539c2da2f9af2d9753702d15b2c82cec9af42c7a8afd2c79758c2c224c902b832bec2b60b1d12b5a38e42b3059cf2addca162ada44522ac462452aac4f872a9081922a7002102a0b016e29a703d029999734293ab39028f9ea3a28d748e828b66c2d28a752cd2844556e27f476ae27ce15be27bd9fd72783a867271c0af92710a2c326e9630d26e78aef269d98d625f1c52f255e3d8d2527789824fc49b024de89592458c7552452cdc42427675d241d4e53241544ca
  | 7, 3 => 0x445a49b8443626984421c37643839dd5437ad2c44318d0d442fdbfc542d74538425f623e41d1bbf641b38e97416bc30e40cf7f4240cad1fc405b27603faa0f863f904bf93f594dd23f3fdaf63f39a0f53f08f0b43e3740d13e325e973e1787fc3e0563833df6bcbe3d96b8da3d4cb3413c87552c3bca0a203bb48dc83b4b41b53b2b78583ae7d0a73aca590b3ab4eac63a90ed8d3a8189a33907abd038f8099238ed93633882791f3800e7bd37f376e33747a33c3728610b3726a6e336e93c0f369cb8c63626a5f935ee7aef35a0434c35847f2a3542839335092c4e34ee3c5033cfe40333c0338b33ab47e9337bd49d32fa1c9832dbd398328c7aad3237c454
  | 7, 4 => 0x5547b9d8551cf06a54ebfe0954d31b0054ba759953d9c15753cb1d3b53c9293d52d4c1bf5283cb5c51f3fa1b51940cc751554ac75153fc53513ad29951362ac950ce331750c8629350b4682e507949fc505828d05040efe95004196a4fed32064eaf84f14e2b8c134e0334ef4e0075444dbd02604cf333df4ce293504c7f67984c6f61cd4c2c42b44c06b8254bc5b85b4baae61a4b0e66dc4a5318cb4a3abaf449f6935349f314bd49d7509b49a63be64964c3174926913c490ff18948f3301948509f2348476cbe47fb653f47cd49bb47b89e9c4769b008473ddc2347262b3a46e268c946aad186468a39f0467a579345dd3277455ae285453eb0fa45315ed0
  | 7, 5 => 0x65b5203965b1cc9d65440bea64de2bae648dba396424cfef6403955063e804d862ec02f962c48a1a62ab7910626c9aee626b4c7a6222d9da61e3275261ae9954613ba4616104fc9760f571d2608d6d446059882c6058469f60507374603a407f600317915fa7d13f5f7664e15f634dc05ee98ae25ea5d7675e4e28745e099f4d5df407db5d1606c25cf912485c9d32895c64ad2c5c5f41475c5e339a5c49674a5bfab1675bde174d5b419de15b1c856a5acdc93c5ac0007d5a9fccc95a2630c359fe078c59cc82f1598f40cb58f343c758c48c98584e7c4657eef7d65795b1c456e5014556d2657456b6aa0b56a42bcf566162e9561c13c355e5e1475597d1b0
  | 7, 6 => 0x783810287826769478247a4177c869c377bc7acf77a4d5ec7778a69a7733446677161f9976e6d0367634d98b762b060775cfafc575a50a60758f9198755bad64753e177d73c9d6b47333f1ae7320675172b5b2607220167d7213fbba720dae277202970771dc8eb771c04099717442d67147ddb07094e468709395f4704d82d86fde726c6fbc80dc6f5bd5f76f2c12466f1dcb1d6efccbdb6e67fb316d9d83796d2c97716d15c5bb6cbc1b146c72d7106c1b06786bdd55766bd916aa6b528ff76b51130e6b50e7f46ae617c06a7a24be6a154a566a108697698ccbd569312ed568d38480673363ea672bcafc6645b3a5662d86e865fdd91265ea6b2765cf800f
  | 7, 7 => 0x871cce6686e89b8e868fea9e865812738654e00085a4aeb38583242f856d3301856bdd2585678de28533794e851cbea085164c9d850f19b08505f60184b43a9184a986b684941f588402cd1183cd53da83b40fc9831d3b798285997581e036f781c9af7b8199b4cf81989f5e8191497781752d298115ff0680a0c4e6804f83a1804e352d800c08e37fb4639d7ed86a567ec4ae837e6f39f97e584d187df19bd27d7db69f7d483bb77ced3f907ce1ccf97cd795267cd087ee7c8343cb7c70acdb7c4e6ee57c30160c7c12c6ab7bbdec157ba446cd7b3afd9f7b301d977b10ef017ae1cc027a3f5b7a7a3e34e079a3ccf5793b92217925775678ed8fab78e5caf7
  | 7, 8 => 0x99e249eb99cf20bc99a208f7997ef51b9979738a9949cbf999330d2b98c0fff498995e8e988cc24898758bd3983672d69794ee85978f8c23977fb57d9716e5d696d76d9f96d169f596a2744c960124e295fd810195267c5e94f982ed94f7acee94f0857b94c9b8e9945f04c893d864889387f31393566aa39306df019274261d922d4f2d9224dfdb90d6153c904ea41b900c538b8f8d1c798f68ffbf8ee8e5178e2d73338dc45a808d69d10f8ca504ad8c60d3658c2ce74c8c2983ba8c283f288c0f4c408b7127fa8b5ee6068b5e8acf8af4ea418ad89c058a5dd6a78a0d662289b7e9ab899b077d89917c1f898ed1d7896d46be88a54dd5884a1a7e879233e5
  | 7, 9 => 0xab4cedb1ab083cc7aaca9169aab824efaaa2ac27aa5c6920aa0b27dba9578f43a9399454a9219e7ba835d4b7a7e72ad3a77d2f0ea5e78c65a5bbe715a547fd17a52eefeda50cd2f3a4ce7f55a49b422ba45ad57fa3bb02e7a33b3f73a2c412e4a291472fa264a4c8a2421a9da228bd1ea1e21acea1e0e7dda19e916aa1781f09a1537116a13c7f5ea137a000a05598a79fa82ea49f58456f9f4d40e79f47bbb29e7a808a9e1259eb9e0dbd169e0905099e0448249dcdfd5f9dc9e95c9d6fc8f59d60278a9d3c54cf9cd7c86e9cd679fa9cc9eb919cb62c479c5d05f59c467e799c172ec79b13b0519afd85b69ac7edde9ab8b7ce9a8677eb9a5088a299eeea24
  | 7, 10 => 0xbfbcc91cbf8b44f0bf1e0518be855e35be713df6bdc03678bdb3e450bd8d1813bd27e8bbbd1e4c92bca54e74bc4af4cebc434c84bc2d8309bc1b571dbbd0007fbb8024b6bb1d02e4baf3eb10baed8d9bba963ebeba07fc03b9fe2550b9cdc7a0b9586fefb917a88ab8bf053ab8b91c13b8b0067bb7f033fdb7760c77b7604e59b74b3e38b74203acb6c4d658b665dce9b65a9a98b5eea7e8b5caf07ab511a1d5b4f3c0b6b43a8cbdb4368c92b3f83c3eb38e569bb32ec8b4b193d19cb17d5d6cb151fdb6b0d55eebb01eb719b01037e0afa94676aec04cbbaebe3915ae9f33ceae7dab5fadbee75dad78ba00acfc9db3acfa5fb3abd1ce00abadfb45aba085ba
  | 7, 11 => 0xd1f178f1d14559c6cffc5625cfcea77fcfab6502cf764727cf48df1fcf3c2a5fcf14380ccec24d60cea4683ace5e7691ce1679b9ce0cb97dcdffe65ccdf37e53cd974070cc576b08cc35c40ccba5222acb54035dcb157577cafd6bbdcaf3b50fcaeed997caae8294ca821623ca472c2aca3c7572c927175ac9202378c85a12cdc8261d77c74e1866c74069bcc730abb0c71353fdc6936ca8c5dfd410c5c1d921c55711b9c551dce4c54ce7a6c54bd80dc5475b0fc4cc410ec4421c25c40e18f6c3f5a761c3c4d2fec32c5e84c3210f03c2605d6dc25502c8c216fef1c200fca8c18aba8dc167c752c13b59b7c11f18b5c0913df2c09048bdc0804dacc003e921
  | 7, 12 => 0xe148ad8ce1470e65e117b3d2e1077c27e0015e6edeee27ecde5f78ecde15aa77de00f521ddfaecbadde2ecacddba8595ddb835e9ddb3e078dd53a166dcccb1b4dcc7593ddcad4c27dcaa4c93dc657821dc2d1153dc07c560dbacb6aadbab524fdb4f75d6db44c7a0db399693dafbf2fedab80af6da86b7b4da1fed82d9a4faf1d9a2ad71d9984439d94ee17bd93dbef1d8e0665fd8d80e0bd8d3399bd8d24cefd8b486f5d8af0c8ed878299ed74d68bcd70322bed62ae13dd6046ff9d5ca0780d5c7ae39d5bfeeb8d5917888d541c232d5067746d4d32304d4c31f21d4a036c4d3c8b82fd37a265ed3460116d2cbfd42d29d4c98d295d5b1d2869fc0d1fce127
  | 7, 13 => 0xf2a2b254f24db3b8f226975ef2184e9af1ca359af1a5004df101ad9ef0e60ae7f0cdc61bf0c12065f050fcfcf03126f1f002dfd9f0026914efea776eefe7f471efa6e514ef860791ef0811efeecf8610ee4d150fee2bd2d8ee0a67adedf56e48edabec1aed80b709ed66da21ec993de7ec8750edec2db48eebfb57f7ebedbbdfeae4bbcbeaddbe6fea4becf7ea18acbfe909a3aee8f85e2ae8e3d4aae8b9b88ae8937318e7c27ad4e7934fefe766eb92e6cbbc2ce6a3e1f4e64adac5e62e99cae5e68811e5c8a6d5e5bf0f32e4bbaa12e4716d0fe3b8f07de3b4f0e8e36a6108e334c597e27d7739e26bf825e235a5a9e1933521e17d8ef4e16a1d4de15485db
  | 7, 14 => 0xffbd0a64ff7b92f2ff63f199fe40c84dfd54fe89fd53b015fd2be6b5fcf7cf8afc4243fafc3620f5fbdf5e92fbb216adfb75c936fb579f69fa9f5b04fa42ca62fa2d8d55fa0265aef9bc3353f9ba6bfdf9b7fa5ff979ff51f978b0ddf91bc0fbf8e49492f8d00aecf7d55f41f7b07101f78bea83f76d0a1af6fa4ecdf6a2d07af672b767f62e76c6f5ef3d0af566c459f5013eedf50128d5f48b452bf4662174f43dba5df2efe03bf2bf0bd8f2b3260af2aa8548
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410eb01037e0adbee75dabd1ce00aab824efaa0b27dba93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4185164c9d83cd53da804f83a1804e352d75a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x55555555000000003333ffff0000000033333333000000000f0fffff000000000f0f0f0f0000000000ffffff0000000000ff00ff000000000000ffff
  | 0, 1 => 0xff000000ff00000000ffffffff00000000ffff000000000000ff00ff0000000000f0f0f0f000000000cccccccc00000000aaaaaaaa000000005555ffff
  | 0, 2 => 0x333333333333000033330000ffff000033330000333300000f0f0f0f0f0f00000f0f0000ffff00000f0f00000f0f000000ff00ff00ff000000ff0000ffff
  | 0, 3 => 0xf0f00000f0f00000cccccccccccc0000cccc0000cccc0000aaaaaaaaaaaa0000aaaa0000aaaa0000555555555555000055550000ffff0000555500005555
  | 0, 4 => 0x50005000500050000ffffffffffff0000ffffffff00000000ffff0000ffff0000ffff000000000000ff00ff00ff000000ff000000ff000000f0f0f0f0f0f0
  | 0, 5 => 0x220022002200220011001100110011000f0f0f000f0f0f000f00ff000f00ff000f000f0f0f0f0f000f000f00ff00ff000f000f000f000f000a000a000a000a
  | 0, 6 => 0x55005500ff00ff00550055005500ff00550055005500550033333300333333003300ff003300ff00330033333333330033003300ff00ff0033003300330033
  | 0, 7 => 0xcc00cccccccccc00cc00cc00cc00cc00aaaaaa00aaaaaa00aa00aaaaaaaaaa00aa00aa00aa00aa0055555500555555005500ff005500ff0055005555555555
  | 0, 8 => 0xfa00fa00fa00fa00f500f500f500f500f0f0f000f0f0f000f000f0f0f0f0f000f000f000f000f000ee00ee00ee00ee00dd00dd00dd00dd00cccccc00cccccc
  | 0, 9 => 0xffffff0000000000ffff0000ffff0000ff00ffffffffff00ff00ffff00ff0000ff00ff00ff00ff00ff00ff0000000000ff0000ffff000000ff000000ff0000
  | 0, 10 => 0x30333330303333303030f0f03030f0f0303030333333333030303030f0f0f0f03030303030303030202020202020202010101010101010100ffffff00ffffff
  | 0, 11 => 0xa0a0a0a0a0a0a0a0555055505550555050555550505555505050f0f05050f0f0505050555555555050505050f0f0f0f0505050505050f0f0505050505050505
  | 0, 12 => 0xe0e0e0e0e0e0e0e0d0d0d0d0d0d0d0d0c0ccccc0c0ccccc0c0c0c0ccccccccc0c0c0c0c0c0c0c0c0aaa0aaa0aaa0aaa0a0aaaaa0a0aaaaa0a0a0a0aaaaaaaaa
  | 0, 13 => 0xf0f0f0f000000000f0f0000ffff00000f0f00000f0f00000f0a0f0a0f0a0f0a0f050f050f050f050f00ff000f00ff000f000f00ff00ff000f000f000f000f00
  | 0, 14 => 0xffa0ffa0ffa0ffa0ff00ff00ff00ff00f0fffff0f0fffff0f0fffff000000000f0ff0f00f0ff0f00f0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0f0f0f0f0f
  | 0, 15 => 0x11551155115511551111555511115555111133331111333311111111555555551111111133333333111111111111333311111111111111110fff0fff0fff0fff
  | 1, 0 => 0x30303030f0f0f0f030303030303030302a2a2a2a2a2a2a2a22aa22aa22aa22aa2222aaaa2222aaaa22222222aaaaaaaa22222222222222221515151515151515
  | 1, 1 => 0x332233223322332233113311331133113300ff003300ff0033003300ff00ff003300330033003300323232323232323231313131313131313030f0f03030f0f0
  | 1, 2 => 0x3333ffff000000003333cccc3333cccc33333333ffffffff33333333cccccccc3333333333333333333333330000000033330000ffff00003333000033330000
  | 1, 3 => 0x44444444444444443f3f3f3f3f3f3f3f3e3e3e3e3e3e3e3e3c3c3c3c3c3c3c3c33ff33ff33ff33ff33ee33ee33ee33ee33cc33cc33cc33cc3333ffff3333ffff
  | 1, 4 => 0x5500ff005500ff0055005500ff00ff0055005500550055005050f0f05050f0f050505050f0f0f0f050505050505050504444cccc4444cccc44444444cccccccc
  | 1, 5 => 0x55555555ffffffff55555555aaaaaaaa555555555555ffff55555555555555555555555555550000555555550000000055550000ffff00005555000055550000
  | 1, 6 => 0x575757575757575755ff55ff55ff55ff55aa55aa55aa55aa5577557755775577555f555f555f555f5555ffff5555ffff5555ffff000000005555aaaa5555aaaa
  | 1, 7 => 0x8888888800000000888800008888000088008800880088008080808080808080777777777777777766666666666666665f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a
  | 1, 8 => 0xa0a0a0a0a0a0a0a0a0a0a0a000000000a0a00000a0a00000a000a000a000a00099999999999999998a8a8a8a8a8a8a8a88aa88aa88aa88aa8888888888888888
  | 1, 9 => 0xaa0aaa0aaa0aaa0aaa00aa00aa00aa00aa00aa0000000000aa000000aa000000a8a8a8a8a8a8a8a8a5a5a5a5a5a5a5a5a2a2a2a2a2a2a2a2a0aaa0aaa0aaa0aa
  | 1, 10 => 0xaaaa00aaaaaa00aaaaaa0000ffffffffaaaa0000aaaa0000aaaa000000000000aaa0aaa0aaa0aaa0aa88aa88aa88aa88aa55aa55aa55aa55aa22aa22aa22aa22
  | 1, 11 => 0xaaaaaaaa00aa00aaaaaaaaaa00000000aaaaaa00aaaaaa00aaaaa0a0aaaaa0a0aaaa8888aaaa8888aaaa5555aaaa5555aaaa2222aaaa2222aaaa0a0aaaaa0a0a
  | 1, 12 => 0xaaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaaa00aa00aaaaaaaaa0a0a0a0aaaaaaaa88888888aaaaaaaa55555555aaaaaaaa22222222aaaaaaaa0a0a0a0a
  | 1, 13 => 0xaaaaaaaaffffffffaaaaaaaaffaaffaaaaaaaaaafafafafaaaaaaaaaeeeeeeeeaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0
  | 1, 14 => 0xaaff00ffaaff00ffaafaaafaaafaaafaaaeeaaeeaaeeaaeeaaaaffffaaaaffffaaaaffff0000ffffaaaaffaaaaaaffaaaaaafafaaaaafafaaaaaeeeeaaaaeeee
  | 1, 15 => 0xbabababababababaafafafafafafafafafafafaf0f0f0f0fafaf0f0fafaf0f0fafaaafaaafaaafaaaeaeaeaeaeaeaeaeaaffaaffaaffaaffaaffaaff00ff00ff
  | 2, 0 => 0xc0c0c0c0c0c0c0c0c0c0c0c000000000c0c00000c0c00000c000c000c000c000bbbbbbbbbbbbbbbbbbbbbbbb33333333bbbb3333bbbb3333bbaabbaabbaabbaa
  | 2, 1 => 0xcc00cc0000000000cc000000cc000000c8c8c8c8c8c8c8c8c4c4c4c4c4c4c4c4c3c3c3c3c3c3c3c3c1c1c1c1c1c1c1c1c0f0c0f0c0f0c0f0c0ccc0ccc0ccc0cc
  | 2, 2 => 0xcccc000000000000ccc0ccc0ccc0ccc0cc88cc88cc88cc88cc44cc44cc44cc44cc33cc33cc33cc33cc11cc11cc11cc11cc0ccc0ccc0ccc0ccc00cc00cc00cc00
  | 2, 3 => 0xcccccccc33333333cccccccc00000000cccccc00cccccc00ccccc0c0ccccc0c0cccc8888cccc8888cccc3333cccc3333cccc0000ffffffffcccc0000cccc0000
  | 2, 4 => 0xccccccccffffffffcccccccccccccccccccccccccccccc00ccccccccccccc0c0cccccccccccc0000cccccccccc00cc00ccccccccc0c0c0c0cccccccc88888888
  | 2, 5 => 0xccff00ffccff00ffccfeccfeccfeccfeccfcccfcccfcccfccceecceecceecceeccddccddccddccddccceccceccceccceccccffffccccffffccccffff0000ffff
  | 2, 6 => 0xcfcecfcecfcecfcecfcccfcccfcccfcccf00cf00cf00cf00ceeeceeeceeeceeecececececececececdcdcdcdcdcdcdcdccffccffccffccffccffccff00ff00ff
  | 2, 7 => 0xdddd5555dddd5555dd55dd55dd55dd55dd00dd00dd00dd00d5d5d5d5d5d5d5d5d0d0d0d0d0d0d0d0cfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcf0f0fcfcf0f0f
  | 2, 8 => 0xececccccececcccceaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaaeaeaaaaaeaeaaaaaeaaaeaaaeaaaeaaae0e0e0e0e0e0e0e0dddddddddddddddddddddddd55555555
  | 2, 9 => 0xeecceecccccccccceecccccceecccccceeaaeeaaeeaaeeaaeeaaeeaaaaaaaaaaeeaaaaaaeeaaaaaaee00ee00ee00ee00ececececececececececececcccccccc
  | 2, 10 => 0xeeeecceeeeeecceeeeeecccceeeecccceeeecccccccccccceeeeaaaaeeeeaaaaeeeeaaaaaaaaaaaaeeee0000eeee0000eeeaeeeaeeeaeeeaeecceecceecceecc
  | 2, 11 => 0xeeeeeeeececececeeeeeeeeecceecceeeeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeee00000000eeeeeeaaeeeeeeaaeeeeeaeaeeeeeaeaeeeececeeeeecece
  | 2, 12 => 0xf000f00000000000f0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeeeeeecccceeeeeeeeeeeeaaaaeeeeeeeeeeee0000eeeeeeeeeeaaeeaaeeeeeeeeeaeaeaea
  | 2, 13 => 0xf0f0000000000000f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f050f050f050f050f030f030f030f030f00ff00ff00ff00ff005f005f005f005f000f000f000f000
  | 2, 14 => 0xf0f0f0f00f0f0f0ff0f0f0f000000000f0f0f000f0f0f000f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f00f0ff0f00f0ff0f00000fffffffff0f00000f0f00000
  | 2, 15 => 0xf0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f0f0f0f0c0c0f0f0f0f0f0f00000f0f0f0f0f000f000f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0
  | 3, 0 => 0xf0ff00fff0ff00fff0fef0fef0fef0fef0fcf0fcf0fcf0fcf0faf0faf0faf0faf0f5f0f5f0f5f0f5f0f2f0f2f0f2f0f2f0f0fffff0f0fffff0f0ffff0000ffff
  | 3, 1 => 0xf3f2f3f2f3f2f3f2f3f0f3f0f3f0f3f0f300f300f300f300f2faf2faf2faf2faf2f2f2f2f2f2f2f2f1f1f1f1f1f1f1f1f0fff0fff0fff0fff0fff0ff00ff00ff
  | 3, 2 => 0xf5f5f5f5f5f5f5f5f5f5f5f555555555f5f55555f5f55555f555f555f555f555f500f500f500f500f3f3f3f3f3f3f3f3f3f3f3f333333333f3f33333f3f33333
  | 3, 3 => 0xfaeafaeafaeafaeafaaafaaafaaafaaafaaafaaaaaaaaaaafaaaaaaafaaaaaaafa00fa00fa00fa00f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0f8f8f0f0f8f8f0f0
  | 3, 4 => 0xfafaf0f0f0f0f0f0fafaeaeafafaeaeafafaaaaafafaaaaafafaaaaaaaaaaaaafafa0000fafa0000faf0faf0faf0faf0faf0faf0f0f0f0f0faf0f0f0faf0f0f0
  | 3, 5 => 0xfafafafaf0f0f0f0fafafafaeaeaeaeafafafafaaaaaaaaafafafafa00000000fafafaaafafafaaafafaf2f2fafaf2f2fafaf0fafafaf0fafafaf0f0fafaf0f0
  | 3, 6 => 0xfc00fc00fc00fc00fafafafafafafafafafafafafafaf0f0fafafafafafaaaaafafafafafafa0000fafafafafaaafaaafafafafaf2f2f2f2fafafafaf0faf0fa
  | 3, 7 => 0xfcfcccccccccccccfcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0fcf0f0f0fcf0f0f0fcccfcccfcccfcccfcccfcccccccccccfcccccccfccccccc
  | 3, 8 => 0xfcfcfcfcfcfcf0f0fcfcfcfcfcfcccccfcfcfcfcf0f0f0f0fcfcfcfcccccccccfcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0fcfcccccfcfccccc
  | 3, 9 => 0xfefeeeeefefeeeeefefeccccfefeccccfefeaaaafefeaaaafefafefafefafefafeeefeeefeeefeeefeaafeaafeaafeaafdfdfdfdfdfdfdfdfcfcfcfcfcfcfcfc
  | 3, 10 => 0xfefefefefefeccccfefefefefafafafafefefefef0f0f0f0fefefefeeeeeeeeefefefefeccccccccfefefefeaaaaaaaafefefafafefefafafefef0f0fefef0f0
  | 3, 11 => 0xff00cc00ff00cc00ff00aa00ff00aa00ff0000ffff0000ffff000000ffffffffff000000ff000000ff00000000000000fefefefefefefefefefefefefefef0f0
  | 3, 12 => 0xff00ff00ff00cc00ff00ff00ff000000ff00ff00f000f000ff00ff00cc00cc00ff00ff00aa00aa00ff00ff0000ff00ffff00ff0000000000ff00f000ff00f000
  | 3, 13 => 0xff0aff0aff0aff0aff05ff05ff05ff05ff02ff02ff02ff02ff00ffffff00ffffff00ffff0000ffffff00ff00ffffffffff00ff00ff00ff00ff00ff00ff00f000
  | 3, 14 => 0xff2aff2aff2aff2aff22ff22ff22ff22ff11ff11ff11ff11ff0fff0fff0fff0fff0fff0f0f0f0f0fff0f0f0fff0f0f0fff0eff0eff0eff0eff0cff0cff0cff0c
  | 3, 15 => 0xff55ff55ff55ff55ff55ff5555555555ff555555ff555555ff33ff33ff33ff33ff33ff3333333333ff333333ff333333ff32ff32ff32ff32ff30ff30ff30ff30
  | 4, 0 => 0xffaaaaaaaaaaaaaaffaa0000ffaa0000ffa0ffa0ffa0ffa0ffa0ffa0ff00ff00ffa0ff00ffa0ff00ff88ff88ff88ff88ff88ff88ff00ff00ff88ff00ff88ff00
  | 4, 1 => 0xffaaffaa00000000ffaaff22ffaaff22ffaaff0affaaff0affaaff00ffaaff00ffaaff00ff00ff00ffaafaaaffaafaaaffaaeeaaffaaeeaaffaaaaaaffaaaaaa
  | 4, 2 => 0xffaaffaaffaaaaaaffaaffaaffaa0000ffaaffaaff22ff22ffaaffaaff0aff0affaaffaaff00ff00ffaaffaafaaafaaaffaaffaaeeaaeeaaffaaffaaaaaaaaaa
  | 4, 3 => 0xffccccccffccccccffccccccccccccccffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ffc0ff00ffc0ff00ffaaffaaffaaffaaffaaffaaffaaff00
  | 4, 4 => 0xffccffccffccffccffccffccffccff00ffccffccffccccccffccffccff00ff00ffccffccccccccccffccffcc00000000ffccff00ffccff00ffccff00ff00ff00
  | 4, 5 => 0xffeeffeeaaaaaaaaffeeffaaffeeffaaffeeff00ffeeff00ffeeeeeeffeeeeeeffeeccccffeeccccffeeaaaaffeeaaaaffeaffeaffeaffeaffddffddffddffdd
  | 4, 6 => 0xffeeffeeffeeffeeffeeffeeffeeff00ffeeffeeffeeccccffeeffeeffee0000ffeeffeeffaaffaaffeeffeeff00ff00ffeeffeeeeeeeeeeffeeffeecccccccc
  | 4, 7 => 0xfff0fff0ff00ff00fff0fff0f0f0f0f0fff0fff000000000fff0ff00fff0ff00fff0ff00ff00ff00fff0f0f0fff0f0f0fff0f0f0f0f0f0f0fff00000fff00000
  | 4, 8 => 0xfffaff00fffaff00fffafafafffafafafffaf0f0fffaf0f0fffaaaaafffaaaaafff5fff5fff5fff5fff0fff0fff0fff0fff0fff0fff0ff00fff0fff0fff0f0f0
  | 4, 9 => 0xfffafffafffaff00fffafffafffaf0f0fffafffaffaaffaafffafffaff00ff00fffafffafafafafafffafffaf0f0f0f0fffafffaaaaaaaaafffaffaafffaffaa
  | 4, 10 => 0xfffcfffcfffcfffcfffcfffcff00ff00fffcfffcf0f0f0f0fffcfffcccccccccfffcff00fffcff00fffcf0f0fffcf0f0fffcccccfffcccccfffafffafffafffa
  | 4, 11 => 0xffff0000ffff0000ffff0000ff000000ffff0000f0f00000ffff0000cccc0000ffff0000aaaa0000ffff00000000ffffffff000000000000fffefffefffefffe
  | 4, 12 => 0xffff555555555555ffff3333ffff3333ffff333333333333ffff0f0fffff0f0fffff0f0f0f0f0f0fffff00ffffff00ffffff00ff00ff00ffffff0000ffffffff
  | 4, 13 => 0xffffaaaa00000000ffffaa00ffffaa00ffffaa00ffff0000ffffa0a0ffffa0a0ffffa0a0ffff0000ffff8888ffff8888ffff8888ffff0000ffff5555ffff5555
  | 4, 14 => 0xffffc000ffffc000ffffaaaaffffaaaaffffaaaaffff0000ffffaaaaffaaaaaaffffaaaafafaaaaaffffaaaaeeeeaaaaffffaaaaaaaaaaaaffffaaaaaaaa0000
  | 4, 15 => 0xffffccccfcfcccccffffcccceeeeccccffffccccccccccccffffcccc00000000ffffcc00ffffcc00ffffcc00ffff0000ffffc0c0ffffc0c0ffffc0c0ffff0000
  | 5, 0 => 0xffffeeeeffff0000ffffeeeeeeeeeeeeffffeeeeeeeeccccffffeeeeccccccccffffeeeeaaaaaaaaffffccccffffccccffffccccffff0000ffffccccffcccccc
  | 5, 1 => 0xfffff0f0fff0f0f0fffff0f0fcfcf0f0fffff0f0fafaf0f0fffff0f0f0f0f0f0fffff0f000000000fffff000fffff000fffff000ffff0000ffffeeeeffffeeee
  | 5, 2 => 0xfffffafafffffafafffffafaffff0000fffffafafafafafafffffafafafaf0f0fffffafaf0f0f0f0fffffafaaaaaaaaafffff0f0fffff0f0fffff0f0ffff0000
  | 5, 3 => 0xffffff00ffccff00ffffff00ffaaff00ffffff00ff00ff00ffffff0000000000fffffcfcfffffcfcfffffcfcffff0000fffffcfcf0f0f0f0fffffcfccccccccc
  | 5, 4 => 0xffffffaaffff0000ffffffaaffaaffaaffffffaaffaaff00ffffffaaff00ff00ffffffaaaaaaaaaaffffff00ffffff00ffffff00ffff0000ffffff00fff0ff00
  | 5, 5 => 0xfffffff0ffff0000fffffff0ff00ff00fffffff0f0f0f0f0ffffffccffffffccffffffccffff0000ffffffccff00ff00ffffffccccccccccffffffaaffffffaa
  | 5, 6 => 0xffffffff88880000ffffffff55555555ffffffff33333333ffffffff0f0f0f0fffffffff00ff00ffffffffff0000ffffffffffff00000000fffffff0fffffff0
  | 5, 7 => 0xffffffffc000c000ffffffffaaaaaaaaffffffffaaaa0000ffffffffaa00aa00ffffffffaa000000ffffffffa0a0a0a0ffffffffa0a00000ffffffff88888888
  | 5, 8 => 0xffffffffeeeeeeeeffffffffeeee0000ffffffffccccccccffffffffcccc0000ffffffffcc00cc00ffffffffcc000000ffffffffc0c0c0c0ffffffffc0c00000
  | 5, 9 => 0xfffffffffcfcfcfcfffffffffcfc0000fffffffffafafafafffffffffafa0000fffffffff0f0f0f0fffffffff0f00000fffffffff000f000fffffffff0000000
  | 5, 10 => 0xfffffffffff0fff0fffffffffff00000ffffffffffccffccffffffffffcc0000ffffffffffaaffaaffffffffffaa0000ffffffffff00ff00ffffffffff000000
  | 5, 11 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffaaaaffffffffffff5555ffffffffffff0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xafe5f960eb19de583
  | 4, 0, 0 => 0x2d89f5e96d5000ac65f498774002bf97e375f9000b62947a5264002b19de276d9000b62a55f9264002b19de50499000b629d5f9644002d89f6185f9000b628c861264002bf97e573a9000ac65f7a50a4b62c997e50499400ac677865c84002b197d7e449000ac6777a5d94
  | 4, 0, 1 => 0x2b19de42595000b628c7a5644002b197e58411000ac65f5a5264002bf97e50499000ac65f5f89a4002b197de9275000ac6778dd7e4002d8a75b54992d8ac68a941265002bf97e19721000afe5f7a5d94002bf97e425952b197e345f9105002d8a15e95f9000ac67795cea4
  | 4, 0, 2 => 0xafe5f89db64
  | 5, 0, 0 => 0x2bf97de96d9265002c4a09e96d97e5002bea1de95f9265002817a57e3a8055002b197de9498ca5b62c997e42498ea6002d4a09e95f8ea5002b197e585a1265002b197df6498705002b197de9498b85002b197d7e5784b50025f7897e498ea5002b197def5f9335002b197e50499045002d0a8a085f9265002b19d60c5f9265
  | 5, 0, 1 => 0x2d8a49e95f9265002d89f5e96d97e5002b19d5e96d5265002b197df95f8935002b197dfc5f88f5002d1a857e498ac5002d8a32197a5265002d8a01e95f8ea5002b197e276d9045002c4a0a197a57e5002cba41e9498ea5002d89f9e95f8ea5002b197de96d9245002d8a31e96d9265002b197de9610935b62b197de9765076
  | 5, 0, 2 => 0xafa757a57e498ac60025f7a5d941c0e5002caa45e96d9265002b18617e498245002d8a757e498ac5002b197de96bd565002b197de96a8935002d8ab5e9498ea5002d89f6197a57e5002b197e357a57e5002c5a05e95f9655002b197d654244b5002bd9d9e9498705002b197db6634935002d8a76715f9265002b197de975d7e5
  | 5, 0, 3 => 0x2b18dd7e440245002b197d6a498ea5002b197de95f8c35002b197def4cc705002c3ac65f8dd7e5002b197e185f9645002d8a31e9498ea5002b197d7e4f4795002bf97de95f9655002b197de95f87a5002caa46197a5265002d0a89b65f9265002c4a09e95f8ea5002b17bd261c0245002b197e145f9265002c5a05e93a8705
  | 5, 0, 4 => 0x2c57a57e3a8165002b197d7e3a8995002b197d7e595355002b197de96112c5002b197de9765075002d8a4de9498ea5002b197e50795265002d89f5e95f8ea5002d87a57e4981a5002cba41e9595265002b197e3777d7e5002b17a57e498da5002c4a09e9708ea5002b19de195f9265002b197de95f8ba5002d0a8a195f9265
  | 5, 0, 5 => 0x2b197d7e24c415002b16112612c245002b197de96d90c5002d0a897e498ea5002b197d261ac4b5002b197de9765795002d2a8a195f9265002b197d6c498355002b197de75f9655002b194168498245002b197e195f5265002d8a35e9498ea5002b197e0e5f8935002caa45e9498ea5002c7a1de95f92650025f7a5844980e5
  | 5, 0, 6 => 0x2d1a857e3a8935002b197d89498475002b197e14498705002b197db04984b5002bea59e95f9265002d8a31e9595265002caa45e9695265002b197d7e5953d5002b197de97651c5002d8a19e95f9265002d8a568c7a5265b62b19ee195f9266b62c997de96d9266002d8a9a9d5f9265002c4a09e95f9655002b17d97e24c245
  | 5, 0, 7 => 0x2b17a57e498b05002b17a58b24c245002b19de42498ea5002d85f9263a8115002d8a757e3a89350029d5f9263a8005002d2a897e498ea5002b197de924c665002d89f5e95f9655002b197de9611265002c597e24714ea5002c5a69e95f8ea5002cb97de96cd265002c4a09e93a8705002cc9d9e95f9265002b197e57410ea5
  | 5, 0, 8 => 0x2b197de96a9265002b197e4e7a5265002b197d654d47050025f5f92c12c0e5002d8965e95f9645002b197de9761265002b197e195f9145b62cb97e507a5266002b197d8b24c4b5002b197db6635265002be9d57e4984b5002bd7a57e498185002d89f5e93a8705002caa45e9595265002b197df95f9265002c9ac65f941265
  | 5, 0, 9 => 0x2d2aa1e95f9265002d0a89263a8705002d3a9de95f9265002b197df75f9265002b197d263a8765002d89c5e95f8935002717a57e498005002b197de9609265002b197df15f9265002cba41e9710ea5002bd97de95f9645002d29d9e95f9265002b197e135f9565002b197de941c515002d8aa5e95f8ea5002d0a897e595265
  | 5, 0, 10 => 0xb62b19e5e95f9656002c5a05e9714ea50025f7a57e4cc0e5002b197def5f8935002b197d7e4b04b5002b197de95f9585002d1a85b65f9265002b17757e498ea5002cea45e9498ea5002b197de9765745002b17a57e4b0245002b17a57e3a8965002b197de95f88e5002b197e195f9115002b197d7e55c4b5af6767a57e498ac6
  | 5, 0, 11 => 0x1e95f9263a8255002d8a76195f9265002d8a39e9498ea5002b197de96a5265002bf97de9720ea5002cba423f498ea5002b197e585f9105002b197e0e5f9265002bf97e275f8ea5002d8ab97e498ea50025f7a57e5900e5002d8a75b65f9265002bea9de95f9265002b15f9263a84e5002b197e195f9255002d1a86195f9265
  | 5, 0, 12 => 0x2b197de95f9335002bd97de96bd265002d1a857e498ea5002b197df1498705002b17a572498ea5002be9d5e96bd265002cbabde9498ea5002827a57e3a8065002b197de95f92e50025f7a57e3a8945002b17d97e498245b46b1a465f941266002b197d7e498415002b1a8a165f9265002b197de963c935002b197de95f8895
  | 5, 0, 13 => 0x2b197e185f8935002b197e155f8935002b197db54984b5002b17a58b498245002b197de94e8675002d8a757e498ea5002917a5263a8045002b197de9498665002b197de95f9375002b197e19444705002b19dde96d9265002b17a5b5498245002b197de95f9645002b197e375f91d5002d89c9e95f9265002d89c1e95f9265
  | 5, 0, 14 => 0x2cca5de95f92650025f7a5331c00e5002cba59e96d9265b628c7a5263a8ac6002b197def24c705002b197d864984b5002b197d8b4984b5002b197d2c1c04b5002b197de96d5645002c5a06245f8ea5002d8a327d7a4ea5002b197de9560705002b197e505d5265002b197e375f9225002b197de95f9345002b197db664d265
  | 5, 0, 15 => 0x2b197de96d9085b627d7a57e3a8ac6002b197e0d5f9265002d6a45e9498ea5002d8966185f9265002d89c5e95f9265002c4a0a215f8ea5002d1a86105f9265002b1a2a5f9412650025f7a57e498ae5002d8a65e9498ea5b62717a57e4981a60025f7bd7e4980e5002d0a8a3a498ea5002bd9d97e4984b5002d8a31e9498e65
  | 5, 1, 0 => 0x2b197d7e498365002b197de9765215002b197e0c6bd265002b197de96c4935002cb97e3f710ea5002b197e375f89b5002b19dde95f9655002b197de9430585002d1a857e595265002bd97e185f9265002767a57e498085002b197e195b1265002b197de9224705002d87a57e3a8175002d89f5e95f8e65002c5a057e3a84b5
  | 5, 1, 1 => 0x2b197d8424c4b5002d0a8a1f5f8ea5002d8a1a7d7a57e5002cba59e9498ea5002b197de95f95e5002bd9d9e95f9565002b197de9590705002b197def5f9265002d89fde95f8ea5002c1ac65f7a5d95002b197e505a0935002907a5263a8035002d8a7d7e498ea5002b197de94cc705002d8a757e595265002d1a85263a8705
  | 5, 1, 2 => 0xb62d197e505f9266002bd97de95f95d5002b197d7e4c4425002d8a3de9498ea5002d1a863e498ea5b62b1a2a195f9266002be7a57e498195002be9d5e95f95d5ac65f8d1e95f9266002cba41263a84b5002b19d5e95f9645002b197e375f9045b62b197e375f9106002b197de96a15d5002d8a75263a8705002b197de94dc705
  | 5, 1, 3 => 0x2caa463c498ea5002bd97e135f9265002b197de9595095002d8a99e95f9265b62b197e505a1266002b197e0d498705002be9d5e95f8935002d8a817e498ea5002d89c5e9498705002be9d6135f9265002d8a797e498ea50025f7bd261c00e5002b197e136a1265002d197e165f9265002b197de963d2650025f8617e4980e5
  | 5, 1, 4 => 0x2d89d1e95f9265002b197def498705002d89f57e3a84b5002d8a8de95f9265002b17a5d941c245002b19e65f7a5d95002d8a11e95f8ea5002cba41e96b5265002b197e185f9265b62c397de95f9656002b197e155f9265002ca7a5263a8125002d8a31263a84b5002c4a097e3a84b5002b19d5e95f95650025f8dd7e4400e5
  | 5, 1, 5 => 0x2b197e50498785002b197de94ec795002c5a05e95f8ac5b62b1a2a42498ea6002b1a0a21708ea5002b197e0c5f95d5002b19ee5f8dd7e5002caa45263a84b5002b197e375f91050025f6112612c0e5002b197e186d5265002b197d844b04b5002b197dd941c4b5002b197de9498595002b197e425950450025f941684980e5
  | 5, 1, 6 => 0x2d8a0de95f9265002c69d9e95f92650025f7a57e47cea5002c47a57e3a8155002cca45e96d9265002b197de96c5265002b1a09e95f9625002b197de97649e5002d1abd7e498ea50025a7a57e498ea5002b197e377917e5002b1a8a3a87cea5002b197d7e44cea5002d05f9263a80f5002b197de942cea50025f7d97e24c0e5
  | 5, 1, 7 => 0x2b197de9765045002b197e18498705002b197de96c1265002c6a21e95f9265002d8a768c498ea5002b197df65f8935002cba41e9498ac5002b197d844984b50025f7a58b24c0e5002cda59e95f9265002b197de95f95f5002b197e505a1265002d8a61e95f8ea5002b17a584498245002b197de94986b50025f5f9263a84c5
  | 5, 1, 8 => 0x2b197d7e498465002b197de96d4935002d197e3e88cea5b629d5f9263a8ac6002d1aad7e498ea5002cba69e9498ea5002bf97e195f9265002d8a767d5f8ea5002b197de95953b5b62c197de96d9266002b19d6185f9265002b197e365f9265002b19dde9720ea5002b197d93498585002b197e505e9265002b19de275f8ea5
  | 5, 1, 9 => 0x2d8a31e9498ac50025f7a57e4b00e5002b197e19721045002c4a09e95f8ac5002b197de93a89c5002b197de962c935002d8a32717a5265002be9d5e95f9265002b197de96312650025f7a57e498e25002b197e37440705002b197df662c935002b197de86d9265002d8a757e498e65002d1a86235f8ea5002cca45e9498ea5
  | 5, 1, 10 => 0x2b197de95f9575002bd9d9e96a1265002b197de957c705002b197e195ac935002c5a1de95f8ea5002bd97de96d5265002b197e50781265002d89f5e95f8ac5002d4a897e498ea5b62717a57e498ac6002b15f92c12c245002b197d7e2384b5002d89f6717a57e5002d8965e96d5265002c5a05e95f95c5002bd9d9e95f8935
  | 5, 1, 11 => 0x2b197da94984b5002a15f9263a8015002b197de95f1655002b1a463c700ea5002b17a5263a8735002c597de95f96250025f7d97e4980e5002b197de95f92c5002d87a5263a8145002b197df624c705002caa45e9498ac5b62b1a29e96d9266002d8a917e498ea5002a25f9263a8025002b197d7e4402e5002b197de96488a5
  | 5, 1, 12 => 0x2b197d7e4cc4b5002d6a897e498ea5002b17a57e590245002b19d5e96a1265002b197d7e498d150025f7a5b54980e5002be9d5e9498705002b17a57e4cc245002b197d7e4b84b5002b197d261c0465002cba41e93a8935002b197df44986c5002bf97e42498ea5002c6a09e95f8ea5002b197de95f92a5002d0a897e498ac5
  | 5, 1, 13 => 0x2c5a06197a57e5002d89cde95f9265002d8a31e93a89350028c7a5263a8005002d15f9263a8105002c5a05e96d97e5b62c997e195f9266002bd9d5e95f9265002b17a57e468ea5002b1a45e96cd265002b197df65f9265002b197d7e5904b5002c5a1de95f9655002d8a55e95f92650025f7a58b4980e5002d1a9e195f9265
  | 5, 1, 14 => 0x2b197de962d265002b197de94b07050025f7a5263a8715002b197d7e498b55002c4a09e95f9545002cb7a5263a8135002d1a9d7e498ea5b62b1a46507a5266002b197df662d265002c6a09e95f9655002caa45e9700ea5002cea09e95f8ea5002b197de96d5265002c5aade95f8ea5002b197ded5f9265002bd9da0c5f9265
  | 5, 1, 15 => 0x2cba42197a5265002c5a05e95f8ea50025f7a577498ea5002b197e4f5f9265002b17a5331c0245002caa45e93a8935b62b1a8a375f9266002cba41e96d9265002757a57e498075002b197e587a5075002b197db64204b5002bd9d9e95f9265002d89c57e4984b5002b197de96192650027d7a57e3a8005002b197d7e450355
  | 5, 2, 0 => 0x2d8aa97e498ea5002b197d331c04b5002d0a897e3a8935002b197d68498275002b197e195ad265002b17bd7e498245
  | 6, 0, 0 => 0x2cba2e5f7a5263a9800ac65f8657e4984b6002be97de95f8de24d800ac6275f9103a8246002b1abde95f9263a9800ac6767a57e354936002b197e136bd263a9800af65f7a57e558ea60025f5f9263a84b039800ac65f941e95f9266002b197de95f92619d800ac65f8f17e498ea6002b197de95f9652f1800ac65f5f92f498ea6002b197e415f9263a9800ac65f6117e4984b6
  | 6, 0, 1 => 0x2b197de95f9263fd800ac65f7a5263f4ea6002d1a865f5f9263a9800ac65f895e95f8ea6002c5ac5e95f965091800ac6a297e1f5f8ea6002b19f65f7a4ea1c1800ac65f7a5c5595266002c797de95f95b499800ac65f7a5af3a8936002b197df57a57e499800ad2b197de96d9266002b197de9721743a9800ac65f6d92641c4b6002b197e1f7a57e595800ac65f88e107a57e6
  | 6, 0, 2 => 0x2be97de96b17e499800ac65f7a57e3a8646002b197e375f926441800ac65f7a526398706002b197e237a57e595800ac65f7a5b65b9266002b197e507a52641d800ac65f7a5c05f8ac6002b197e4267968499800ac65f7a57e558de6002b18317e498ea091800b165f7a57e5711e6002b197e2777d7e3a9800ac65f7a57e574ac6002c5ac6817a57e3a9800b629d7a57e498ea6
  | 6, 0, 3 => 0x2b1aa65f7a57e3a9800ac65f7a57e408ea60025f7a57e5940e029800ac65f7a53b498ea6002b197de9498fb1c1800b46b197e195f8936002b197de95f9263d5800ac65f8857e595266002b197de95f959499800ac65f7a57e24c356002c5ac65f5f96512d800ac65f7b9e95f9266002ca97de96d97e499800b465f7857e498ea6002b197e245f9263a9800ac65f7a57e498fa6
  | 6, 0, 4 => 0x2b197de9661263a9800ac65f8f1a55f9266002b197e19499101c1800ac6757a57e498e66002b19d9e96a126355800ac65f7a5b64985f6002d8a765f5f9263a9800b629d9657e498ea6002b1a46387a5263a9ab19d5e95f9263a8ac7002b197de95f92637d800ac65f7a5b95f8ea6002b1a465f7a5c03a9800ac66c97de96d9266002b197e1f7a4ea1c1800ac65f9317e498ea6
  | 6, 0, 5 => 0x2b197e135f9262b1800b26b197e195f9266002b197de95f965475800ac65f7a57e54d266002b197de96d926279800ac5e95f9263a8246002b1a1de95f965499800ac65f88de93a8706002b17a57e49879091800ac67197de95f8936002ca97e197a57e499800ac65f90de95f9266002b197e5090968499800002cba41e9498ea5002b1a45e95c165499800ac65f9097e595106
  | 6, 0, 6 => 0x2b197de962d7e24d800ac65f7a5263a8566002b1a8a5e5f9263a9800ac65f7a57e2b0936002b197de96d97e559800af6767a57e498d56002b197dff7a57e499800ac65f8e5e9498ea6002b1a897e498ea141800ac65f7a57e498806002b197d7e498f90ed800ac65f7a597498586002b197db66252612d800ac5e96d92631c246002d097e1f7a57e3a9800ac65f885263a8706
  | 6, 0, 7 => 0x2b197e197fd7e499800ac65f89de96d9076002b197de95f9263c9ad8b2e5f865e95f9267002d8b465f8657e499800ac65f7a57e498c96002b197db6498c712d800b165f889e95f8ea6002b1a05e96d97e499800ac65f7a57e511266002b197de9444ea1c1800ac65f7a57e4ccea6002b197d7e498ea12d800ac65f909e5498ea6002b197d7e4987912d80097e195f9263380e6
  | 6, 0, 8 => 0x2b1a0a5f7a5651c1800ac65f865e95f9566002b197df05f9263a9800ac65f7a57e590ea6001e95f96549824039800ac65f7a57e595226002b17a5c2498ea091800b2eb1a41e9498ea6002b17a57e59507091800ac65f7a57e595416002b197d7e498ea0e5800ac67997de95f9656002b197e407a5263a980097de95f9563a80e6002b1a59e96d97e499800ac6687a57e498a86
  | 6, 0, 9 => 0xac65f7a57e498ea2ddc00ac65f7a59e498706002b17a5b649870091800ac6ab7a57e498ea6002cb97de95d965499800b627197de95f9266002d89c6597a57e499800ac681865e95f9266002b1a8a195f926091800b125f7a57e498ac6002b197dfb7a57e3a9800ac65f7a59f5f9266002b1991e9498ea1b5800ac65f7a57e498616002817a57e498ea039800ae65f7a57e498ea6
  | 6, 0, 10 => 0x2b190968498ea091800b2e907a576498ea6002b1a86237a57e3a9800ac65f5f9263204b60025f7a5ad5f92603980097d7e5952612c0e6002b197de96a1262b1800ac6377a57e498246002b197e3c5f965499800ac65f709263a84b6002b19b5e95f9263a9800ac5e96957e498246002b197e195f92603d800ac65f7a5d65f9266002b197e3e88de93a9800ac65f5f96541c4b6
  | 6, 0, 11 => 0x25f8657e4980e031800b2a5f7a57e498ea6002b197e0c5f9563a9800ac65f6d9261c04b6002b19d9e95f9263998007a5263a8700900e6002b197e195f92610d800b465f841e15f9266002b197de96d926411800b625c7a57e498ea6002d8965e95f9262b1800ac65f7a568498586002b697de95f9262a9800ac6a297e505f9266002b197de95f965029800ac65f7d97e498936
  | 6, 0, 12 => 0x2b197e3c498ea1c1800002d8a31e9498ea5002bd97de95f9262b180097de95f8932040e6002c597de95f9233a9800ac6ae97d7e498ea60025f7a57e498ee039ad8b065f7a57e498ea7002b1a8a1d5f9263a9800ac69d97db65f9266002b197e375f92612d800ac65f8c5e95f9266002b1865e949870091800002c4a09e95f8ea5002b1a8a198197e499800ac65f6957e4984b6
  | 6, 0, 13 => 0x2b1841e95f926091800ac65f89db65a1266002b19e1e95f9263a9800a765f5f9263a80e6002b197de96d9af499800ac65f865261c04b6002b197e005f9263a9800ac65f8fdc45f8ea60029197de96d926039800b465f7857e5952660025f498ea1c04b039800ac65f941e9498706002b1a0a215f9183a9800ac65f8917e595266002b197def7a57e499800ac65f7a5261c0676
  | 6, 0, 14 => 0x2b197e1978d7e499800b12b1a09e95f8ea6002b1a5de968d7e499800ac65f7a57c498ea6002b19d5e95f926355800ac65f7a57e538ea6002b197de95f9652798009d9e95f9263540e6002b197d7e498ea1a5800ac65f8657e498ce6002b19ade95f9263a9800ac65f7a17e498ea6002b1a765f8657e499800ac65f7a57e4986c6002b1a3a5f7a5263a9800ac5eb7a57e498ea6
  | 6, 0, 15 => 0x2b197e197a5af499800ac5e95f965498246002b197e24498ea1c1800ac65f7a5263e8706002b197e105f92612d800b62717a57e498ea6002b197de95b1263a9800ac65f7a57e498426002b197de97657e441800ac65f7a5a1498ea6002b197de95f92d3a9800ac65f7a5263a8446002b197de95f9563a980097de96bd263a80e6002b197de95f96526d800ac65f8659b5f9266
  | 6, 1, 0 => 0x25f7a57e4983503980097de95f9263bc096002b197de9751c45f9800ac65f7a5414ed266002b1a59e95f9263a9800b165f7a5b65f91e6002b197de962d2624d800b2a5f7a5a55f9266002d8ac68c7a5263a9800ac6817a57e498ea6002b197de95f8ea0c9800002d89f5e95f8ea5002b197de95f926401800b465f785263a8706002b197e507a56d499800ad6b197de95f9656
  | 6, 1, 1 => 0xb2a917a5263a9400ac65f5f9654c44b6002b17a5263a870091800ac6a28197e498ea6002b197e135f95d3a9800ac6905f9263a84b6002b197de9498ea291800ac65f7a57e40c816002b197df85f9263a9800ac6768317e498d56002b197d7e4f5262b1800ac65f7a5ad5f9266002b197d7e5952612d800ac66497de96d9266002d197e195f926039800002b197de9765075
  | 6, 1, 2 => 0x2b197e1a5f9263a9800ac65f7a4ac24c706002c697de95f9263a98009c65f7a57e4980e6002b197de97357e499800ac65f7fde9498706002d8ac67d7a57e3a9800ac5e95f941498246002b19ca5f7a57e499800ac65f7a57e3a8556002b197e195f926031800ac65f7d97e24c816002c597e197a57e479800b26b197e42498ea60025f7a57f498ea02d800ac65f7a57e498d96
  | 6, 1, 3 => 0x25f7a57e498ac039800002d0a897e498ea5002d07a57e498ea091800b025f7a57e498ea6002b197e197217e441800ac69197de96d9266002d197e3e785263a9800ac65f7a57e595046b62b197de95f965441c00ac65f7a5333a8706002b197d263a87012d800ac65f7a585498ea6002b1a89db5f9262b1800ac65f7a57e24c816002b197de95f9261f1800ac65f7a57e498ee6
  | 6, 1, 4 => 0x2b197de95f92635d800ac6755f9263a84b6002b197de96c97e499800ac65f7a57e570936002b197df0498ea1c1800ac6767a57e498d56002d8b2e917a5263a9800ac65f7bd7e498ea6002b197d7e24c4b0ed800b465f8f57e498ea6002b1a465f7a5d9499ad8b2e5f909e9498ea7002b197d7e5052612dad1ac69197e195f9267002b1a765f5f9263a9800b46a17857e498ea6
  | 6, 1, 5 => 0x2b1a327d97de93a9800ac65f5f968498356002b197de95f9652f5800ac65f7f17e3a88b6002b197e3a87de93a9800b425f5f9263a84b6002d8b46a25f9263a9800ac65f7a5af498ea6002b197e45865e9499ad8ac68a7a57e498ea7002b197de9611260ed800ac65f7a5c8484ea6002b197de9681263a9800afa5f7a57e498de6002ca97de95f965499800b2ab1a45e9498ea6
  | 6, 1, 6 => 0x2d197d7e498ea135800ac5e95f92617c246ac68c97de9498ea2b1c00b42b1a897e498ea6002cbac65f7a526161800ac66397de9498ea6002b197de95f951499800ac65f7a57e440796002b15f9262b04b091800ac676819e95f9266002b197e497a57e499800ac65f84d7e3a8936002b1a45e95ed263a9800ac65f89d7e440ac6002b18f9e9498ea091800ac65f8117e498ea6
  | 6, 1, 7 => 0x2b1a465d7a5263a9800ac65f7a58b24c816002b197e087a57e24d800981e95f9263a80d6002b197e3e498ea12d800ac65f7a57e430ac6002b197de95f92c499800ac65f91a3a7a5266002ca97de9498ea1c1800ac65f7a57e554ea6002d1ac65f8657e499800b2eb197de9710ea6002c1ac65f7a5c83a9800ac65f7a57e498356002b197e0c5f9262b1800ac65f861e95f9266
  | 6, 1, 8 => 0x2b197de97297e499800ac65f7a57e534936002b197def7a5261c1800ac6a7865e95f9266002b1a665f7a5263a9800ac65f7a57e4cc5f6002b197d7e4985f12dab19c65f7a57e4981a7002b197de95f965559800002b197de9611265002c597de95f91e3a9800ac6a8819e95f9266002b1a45e96f9263a9800ac65f625263a8436002b197de9638ea24d800ac6a15f9263a84b6
  | 6, 1, 9 => 0x2b197e19498ce1c1800ac65f7a57e594bb6002b197de9498701b1800ac65f5f9263a8336ac67d97de95f8ea2b1c00b125f7a57e3a8936002d8ac6827a57e595800ac65f5f92612c476002b197e577a5073a980097de95f9654400e6002cb97de9711763a9800ac65f81de95f9266002b19c65f7a57e499800ac65f7a5b55f9266002b1a05e95f965499800ac65f7a57e498836
  | 6, 1, 10 => 0x2b197e377a57e441800ac65f7a5563a8706002b198a5f8657e499800ac68297e215f8ea6002b197de962d7e499800ac65f7a57e3a8656002b197de95f92b499800ac65f7a57e3a8176002b197de95f9262b1800ac65f7a5a83a8936002b197e195f97549980097de95f926464ea6002b197d7e498ea231800ac6825f9183a84b6002b197de9795b6499800ac65f7a57e550936
  | 6, 1, 11 => 0x25f7a5b65f893039800ac5e95f9263a86e6002b197e015f9263a980097de95f91e3a8056002ce97de95f9263a9800ac65f7a57e518936002b1a05e9498ea1c1800ac65f915e9498ea6002b197de95f926149800ac5e9595261c0246002b197de96597e499ab197de95f926398ac7002d8965e95f8ea24d800b16b197de95f95c6002597a57e498ea001800ac6907a5ad5f9266
  | 6, 1, 12 => 0x2b197de9709262b1800ac5e96d968498246002b197de94e5263a9800ac65f7a5975f8936002b197de96b5261c1800ac65f595261c04b6002b197e2c7a57e499800b2e5f7a5b66b1266002c497de95f954499800af65f7a57e3a8936002b197e378657e441800ac65f7a57e24c8f6002b197e488f17e499800ac65f8b57e498ea6002c697de95f965499800ac5e95f9263a8106
  | 6, 1, 13 => 0x2b197e2e7a57e499800ac65f6d9684984b6002b197e185f9263a9800ac6a77a57e498ea6002b197e2f7a57e499800ac67f97de95f8ea6002b17a57e49858091800b2e5f7a5c3498ea6002b1a2a5f8657e49980097e197a57e24c0e6002b197de96d97e575ab1a465f941e96d9267002b1a7e5f5f9263a9800ac65f7a57e53cea6002b1a765f5f965499800ac67697de95f9566
  | 6, 1, 14 => 0xac69197e50865e9499c00ac65f941b65a1266002b197de9498ea169800ac65f7a57e5948b60025f7a57e574ea039800b2eb197e3f498ea6002beac65f7a5af499800ac65f90968498ac6002b1a1a7d97de95f9800ac5e95f9293a81d6002b197de924c811c1800ac65f95d68498ea6002b17a5c45f8ea091800ac65f7a5af595266002b197e527a5263a9800ac65f7a5c06d97e6
  | 6, 1, 15 => 0x25f7a5c05f8ea039800ac65f941e95a1266002b17a57e498ea24580097de95f9262040e6b46b1a465f909263a9c00af65f7a5a8498ea6002b19ee5f7a57e595800ac65f865e95f95d6002b197d7e4985812d800ac65f7a57e595106002d397e0f7a57e499800ac69d97d263a87060025f7a5262b070039800b62b197de95f9646002b1a465f7a5a5499800ac65f89d7e474ea6
  | 6, 2, 0 => 0x25f5f92612c3b039800ac65f7a5844984b6002cb97e3f5d9263a9800ac65f7a538498ea6002b197de95f965075800ac65f7a57e498626002b197e195f926395800ac6a297d7e498356002be97de9498de1c1800ac65f7a57e300796002b19d9e9498d51c1800ac65f865e97017e6002b197de95f92609d800ac65f5f92c12c3b6002b197dc45f8ea12d800ac65f7bd263a8706
  | 6, 2, 1 => 0x25f7a57e498ea25d800ac65f7d9e95f8936002b197de97917e59580097de95f95c4980e6002b17a57e498ea059800b46b197e375f9266002b197e136d97e499800ac65f7a57e4d8ea6002b18657e49824085800ac68f97de9498ea6002b197e097a57e499800ac65f942195a1266002b197de96a126379800b165f7a57e5951e6002b197de97197e3a9800ac65f8657e595106
  | 6, 2, 2 => 0x2b197e195f96824d800ac65f7a57e3a8406002b17a5261c05f091800ac65f961e95f9266002b19d5e96bd263a9800ac5e9721073a8246002b1a0a1d7a57e3a9800ac67997de9720ea6002d896de95f9263a9800ac65f7a57e498856002b197e338917e499800ac65f7a5b65f8936002b197e375f9103a9800ac65f89d7e488ea6002be9d5e95f926379800ac65f7a5945f9266
  | 6, 2, 3 => 0x2b197e197f17e24d800ac6a2821db5f9266002bd97de95f92637980097de95f9653000e6002b197e1984d7e499800b165f7a57e3a8956002b17a57e460ea055800002b197d7e4b04b5002d1ac65f865261c180097e135f9263a80e6002b1a89db5f8ea24d800b225f7a57e498ea6002b18e9e9498ea091800ac65f7a5261c0356002b197de95f95a499800ac65f7a5d95f8936
  | 6, 2, 4 => 0x2c9ac65f7a5b6499800b2e907a57e498ea6002b1a41e95f9262b1800ac65f865e95f8936002b197de94cc7017d800ac65f4987017c4b6002b197de95f8ea0d1800ac65f721073a84b6002b1a7a5f5f9263a9800ac65f7a57e4983d6002b197de96997e499800b165f7a51e3a8706002b197e177a57e49980097de95f8ea24c0e6002d497de95f9263a9800ac65f5f9083a84b6
  | 6, 2, 5 => 0xac69197e507a5263a9c00ac65f8b57e595266002b197def5f92617d800b125f7a5b65f9266002b197de95f965459800ac65f5f9263044b6002b1a825f5f9263a9800ac67197de9498706002d1ac65f8417e499800ac65f7a57e58d266002cb97de96b1263a9800ac65f7a5905f8ea6002b197e3a498ea12d800ac6a27997e498ea6002b197de96d90724d80097e087a57e4980e6
  | 6, 2, 6 => 0x2b197de95f926205800ac57e3a89312c246002b197de9498ac1c1800ac65f7a57e498f66002b197e425d5263a9800ac5e95f9260ec246002b197de95f95d3a9800ac65f7a5b66a12660025f7a57e498ea009800aee5f7a57e498ea6002b1a9a5f7a57e499800afa5f83de95f9266002b1a31e9498ea091800ac65f7d97e4988160025f7a57e53526039800b0a5f7a57e498ea6
  | 6, 2, 7 => 0x2b197e275f94d441800ac65f7a59c5f9266002b197e505a1263a9800ac6917a5b668d266002c5a05e95f9263a9800ac65f499093a84b6002b1a325f498ea12d80097de96a1263a80e6002b197e0c5f8ea24d800b125f865e95f92660025f7a57e5512603980097de95f9263a8046002b197de95f965481800ac63f5f9263a8246002b197de97017e3a9800b62597a5b65f9266
  | 6, 2, 8 => 0x2b197de9720ea279800ac67d7a57e3a8246002b197de95f926175800ac65f891c5498ea6002b197e275f8ea26d800ac65f7a57e5953a6002d097de95f9262b1800ac65f7a57e571266002b197de96d92600d800ac69a7a57e498ea6002bd97de96d97e499800b62c5a09e95f8ea6002b197d7e4984b0ed800ac65f865e96a1266002b197de9739b65f9800ac6757a57e498ac6
  | 6, 2, 9 => 0x25f7a5975f926039800ac65f7a53a3a8636002b197de9711ad5f9800ac65f84d7e498ea6002b197df65f8ea24d800ac6767a57e549266002b1a125f7a57e3a9800ac6918f170498ea6002c5ac65f7a5d95f9800afa7597de95f9266002cb97de9498ea1c9800ac6767a57e498b26002cbac5e96d926091800ac65f611263a84b60025f7a57e51926039800b6259865e95f9266
  | 6, 2, 10 => 0x2cbac65f6d92612d800ac65f8f9e9498ac6002b197de95f8ea24d800ac67497de95f9266002b197de95f8931e5800ac65f7a57e594c06b62b197de97657e499ed8ac65f8657e5a1267002b19f65f5f8ea12d800af65f865e95f92660025f7a57e498ea2c5800b465f88de15f8ea6002b1a8e5f7a57e499800ac65f7a57e4fd266002b1a2a5f909263a9800ac5e95f926398246
  | 6, 2, 11 => 0xac65f7a57e4cd400afe5f7a57e498ea6002b17a570498ea049800ac6a17a57e498ac6002b197de96d8c724d800002d1a857e498ea5002b197dff7a57e451800b625d7a57e498ea6002b197de9701a55f9800ac61f7a57e3a8246002d8b165f7a57e595800ac65f7a5c95f9266002d8a71e95f9263a980097de95f926378076002b197e0c6a1263a9800b0eb197e195f9266
  | 6, 2, 12 => 0x2d697de95f9263a9800002b197de95f9645002b197de95f8e124d800b2eb197e507a5266002b197de96ad7e499800ac65f8dd7e595106002b197de95f9243a9800ac65f7a565440706b62b197de96d92641dc00b628c7a57e498ea6002b197d7e498e612d800ac65f7a58e498ea6002b18657e49910091800ac65f7a58b498816002b197e087a57e499800ac5e9715263a8246
  | 6, 2, 13 => 0x2b1a21e95f952499800af2b197e195f9266002b1a09e95f9182b180097de95f9263b40e6002b197de95f964399800af65f8317e498ea6002b18857e498ea091800ac65f5f9263a8316002b197dc5498ea12d800ac65f9417e499106002b197e1977d7e499800ac65f7a57e498ab6002b188de95f8ea091800ac65f87d7e3a84b6002b197e0b5f9263a9800ac65f7a57e535266
  | 6, 2, 14 => 0x2b197de9721043a9800b46b1a857e498ea6002b199e5f7a57e499800ac65f8657e498c46002b197de94d8ea1c1800ac65f7a57e551266002b197de965d7e431800b46b197e3e498ea600000b629d5f9263a940097de95f96524c0e6002b197de95f92616d800ac65f89d7e410ea6002b197de9498ea151800ac65f7a5c23a8936002c497de95f9263a9ad8ac65f89d7e440ea7
  | 6, 2, 15 => 0x2b197de95f8d024d800ac65f7a5d6715266002b197e425a0ea24d800ac65f8dde95f8936002b1a89db6d97e499800ac65f8a9e95f9266002be9d5e95f9263a9800ac65f7a5a55f8936002d8965e95f9263a9800ac65f7a57e4c9266002b197de96d8931c1800ac65f8317e498de6002b17a57e498f1091800ac6a297e195f8936002b197e235f8ea12d800ac65f7a5a8498ea6
  | 6, 3, 0 => 0x2b197de95f92623d800b62b1a45e96d92660025f7a4ea24c70039800ac65f7a5ce5f8ea6002c497de9709263a9800ac65f5f935498ea6002b197de97657e41d800ac6827a57e594246002beac65f7a57e575800ac65f6357e3a89360025f7a5b65f926039800afa6f97de95f9266002b1a45e968d263a9800ac65f7a57e5955d6002b197de95f946499800ac65f7a58b3a8936
  | 6, 3, 1 => 0x2b1a8a1976d7e499800ac65f7a57e594db6002c5ac65f7a57e1e5800ac6a28e17e498ea6002b17a59e5f926091800ac65f7a5975f9266002b197e197a4931c1800b62b1a757e498ea6002b197de970954499800a89db5f9263a80e6002bd97de95f9263a9800ac5e96d9260901f6002b1a4570498ea12d80097de97657e4980e60025f8657e5a126039800ac65f7a5c05f9656
  | 6, 3, 2 => 0x2b797de95f9263a9800ac65f7a56b3a8936002b197de9574ea1c1800ac65f7a57e3a8576002b197de75f9263a9800ac65f8fdad5f92660025f7a5b649907039800ac65f89db65f91060025f865e95f926039800ac69897de95f8ea6002b19a5e95f9263a9800ac68297d7e5944b6002b197def4987017d800ac65f8657e498dd6002caa45e95f9263a9800ac68397de95f9266
  | 6, 3, 3 => 0x2b197de96d9261a1800ac65f831b65f926600000b62717a57e4996d1ac69197de96d9267002b197de9700ea1c1ab197de95f9563a8ac7002b197de9498811c1800ac65f8c6237a57e60025f7a576498ea00d800ac65f7a57e498d86002b197de9755263a9800ac65f841e95f8936002b197d9e5f92612d800ac65f8657e498786002b197d935f9262b1800ac5b65f92612c246
  | 6, 3, 4 => 0x2b197de95f9263b5800ac5e95f926354186002b17a57e498ea0658005f9263a84b0900e6002b1941e95f926091800afab197e135f9266002b197de97117e2b1800ac63c5f9263a82460025f7857e498ea005800ac6757a57e574ea6002b197e135f965499ad8b465f9097e498ea70025f89d7e440ea039800ac65f911e95f9266002cb7a576498ea091800ac65f7a5263a8876
  | 6, 3, 5 => 0x2b197d7e4f5263a9800ac6907a57e3a8936002cb97d76498ea12d800ac65f7a5654e8706002b197de9571261c180097e0c5f9263a80e6002caa45e95c1263a9ad8ac65f7a57e595077002b1a465f7a526161800ac6195f92612c246002b197de95f96524d800ac69da325f498ea6002b197d261c04b0ed800b12827a57e498ea6002c597de95f965039800ac65f89e195f9106
  | 6, 3, 6 => 0x2d17857e498ea091800ac6245f9263a8246002b197e0a7a57e499ab197e507a57e498297002b197df67a57e499800ac65f84d263a8706002d8ac65f8617e499800b62b19c5e95f9266002c5ac65f8dde95f9800ac65f7a57e4983a6002b197e505f92612d800ae2b197de95f9656002b1a8a5f8217e499800ac6827a57e3a8986002b1a05e9715263a9800ac65f8660c5f9266
  | 6, 3, 7 => 0x2b197de95f94124d800002b197de94cc705002b197de95f94b499800ac6a276d7e498ea6002b197de97657e499800ac65f8657e5a1266002b197de95f92c3a9800ac69d9f65f5f8ea6002c497de95f965499800ac65f7a4ea24c706002b17a57e498f406dad8ac65f90968498ea7002b197de9594c01c1800ac65f7e9e95f8ea6002b197de96d97e499ad8ac65f8dde95f9267
  | 6, 3, 8 => 0x2b197d7e498f512d800ac65f92de95f9266002b197e3a7a5262b1ab1a765f5f9263a8ac7002d89f5e95f9263a980097de95f9263a80e60025f7a57e49879039800ac65f865fc5f9266002b197de96117e499800ac65f7a5a8595266002b197de9721072b1800ac65f7a5cc5f9266002b497de9498ea1bd800ac65f7a57e41c796002b197e087a5261c1800ac67584d7e498ea6
  | 6, 3, 9 => 0x2cd97de96b17e499800ac65f7a5a45f92660025f7a5dc5f9263a9800ac65f7a57e531266002b197de96fd7e3a9800ac65f7a5b6499076002b197de9535261c1800ac65f7a57e3a8a16002b197e197a57e499800b62597a57e595266002b197de95f9263c1800b61e95f9263a82660025f7a5b6498c7039800ac6757a57e3a893600000ac65f7bd7e499400b2e5f7a57b498ea6
  | 6, 3, 10 => 0x2b17fde95f926091800b425f821e95f9266002c497de9498ea1c1800ac68c9c65f7a5266002b197e4d7a57e499800ac65f7a5073a8536ac65f7a5af498ea2b1c00b2a5f8f17e498ea6002b197de96d975499800ace5f5f9263a84a6002b197de97652641d800ac65f7a5c26d9266afa5f7a57e498de2b1c00b425f7a57e3a8936002b197d7e498df12dab19d9e95f926354ac7
  | 6, 3, 11 => 0x2b1a325f7a5262b1800ac65f8657e5e92660025f7a5c2498ea039800b16b197de95f9656002b197e1b5f9263a980097de95f96541c0e6002b15f9263a84b091800ac65f7a57e585266002b19ee5f89d7e3a9800ac65f89d7e440ea6002bd97de95f965499800ac65f7a554498706002b17a57e2b093091800ac65f7a57e498846002b197d885f9263a9800b465f7997e498ea6
  | 6, 3, 12 => 0x2a297e195f926039800ac65f7a57e430ea6002b197de9519261c1800ac65f865f45f9266002b197d7e2b09312d80097de95f9263a8d66002b1a85e95f8ea24d800ac682971e95f8ea6002b197de95f965055800ac65f7fd7e4984b6002b197e0c5f9263a9800ac65f865e9709266002b197e426d968499800ac65f8f9e93a8936002b17a57e498f2091800b62597a5263a8706
  | 6, 3, 13 => 0x2bd97de9498ea1c1800b2eb197de96b52660025f8dde95f926039800ac65f8657e529266002b19f67197de95f9800ac65f4d5263a87060025f7a5a55f926039800ac65f7a5d5595266002b1a09e95f9523a9800ac65f8dde95f9076002b197e277917e3a9800ac65f7a57e24c5f60025f7a5b649870039800ac65f7a5b65e5266002b197e2b865e95f9800ac65f8fd7e498ac6
  | 6, 3, 14 => 0x2b197df65f9263a9800ac67d97de95f8ac6002b197de973dc05f9800ac65f7a5b6625266ac67197de95f9262b1eb197de95f9263a8b47002b197e4286568499800ac65f5f9263a8376002b1a2a5f7a5b6499800ac67697de96a1266002b197de965d261c1ad8b265f7a57e498ea7002b197de95f96538d80097de95f971498ea6002b1a25e95f9263a980097e425a1263a80e6
  | 6, 3, 15 => 0x2b197de9498d81c1800ac65f909263a8786002b197de95f9263a9800b29e95f9263a8246002b197de95f9261e5800ac65f8de275f9106002b197de96d926371800b2e5f7a5ad5d9266002b197df4498ea1a1800ac65f7a57e594056002b17a57e498ea04d800ac65f7a5b6498b960025f865e949870039800ac65f5f9263a8226002b197de96d926471800b165f7a5c5478ea6
  | 6, 4, 0 => 0x2b197de9715262b1800ac65f7a57e498e16002c59f25f7a57e3a9800ac65f87de95f8ac60025f841e95f926039800ac6a497d7e498ea6002b197d7e498ea29d800ac65f8657e498b66002b197de96757e49980097de95f9263a8746002b197de95f9142b1800af67697de95f9266002b197e1e7a57e3a9800ac65f7a5b6498c76002b1a45e9498ea1d5800ac65f7a5955f9266
  | 6, 4, 1 => 0x2b197de9709263a9800ac65f7a57e595076002b197de95f9260f1800ac65f7a57e51cea6002b19da5b7a57e499800ac6195f926338246002b1a41e96d97e499800ac6a276d7e595266002b1a09e95f954461800ac65f7a5263a8146002b197e197797e499800ac65f845e95f9266002b197de9594931c1800b12827a57e460ea6002ca97d7e498ea12d800ac6818917e498ea6
  | 6, 4, 2 => 0x2b197de96d96824d800a41e95f9263a80e6002b17a57e558ea091800ac65f8ade95f8ea6002b197e215f9262b1800ac65f7a5b6498e46002b197de96d5263a9800b168197de95f8ea6002b197e517a57e3a9800ac65f5f9414f5266002b197e375f968499800ac65f88de95f8ac6002b197de95f960499800ac65f7a57e498c860025f7a57e59526039800ac65f7a5b6498636
  | 6, 4, 3 => 0xb62b1a89e95f965499c00ac65f8dde95f9266002b197e5066d7e499800ac65f7a5b6648936002b197dff7a56c499800b626f7a57e498ea6002b197de96957e499800ac690865e95f926600000ac65f8617e499400ac65f865e05f9266002b197de96d9261c1800ac65f7a57e3a87b6002b197de95f92639d800ac6a297e195f9266002b1999e95f8ea241800ac65f8b21f7a57e6
  | 6, 4, 4 => 0x2b17a57e498f33a9800ac65f5f9563a84b6002b197de96bd26355800ac65f89d7e595106002b197de95f893161800b325f7a5b65f9266002b197e575f9103a9800ac65f5f926440356002b197de962d263a9800ac65f7a57e498d06002b197e185f926399800ac65f90968498ea6002b1a89db498ea1c1800ac65f7a5d9498706002b197e195a1261c1800ac65f7a5b6498126
  | 6, 4, 5 => 0x2b1a057e498ea12d800ac65f7a57e3a87d600000ac65f7bd261c1400ac65f7a57e498516002b197de95f926381ad8ac6797a57e498ea7002b19d5e96d97e49980097de9498ea1c00e6002b17a5ad5f926091800ac57e5952612c246002b197e476d97e499800ac65f5f92612c426002b197d8d5f9263a9800ac6917a570498ac6002b197e205f9263a9800ac65f5f92d3a84b6
  | 6, 4, 6 => 0x2be97de95f926399800ac65f6b57e4984b6002b1a09e95f9655498009d5e95f9263a80e6002b197de95f93c499800b42a276d7e498ea6002b197de96d96d499800ac65f7a57e3a83f6002b197e0c5f96549980097de95f9414980e6002d097de96d97e499800ac65f865e9498706002d1ac65f88d7e3a9800af6767a57e498ea6002b197e325f9263a9800ac65f7a57e5e5656
  | 6, 4, 7 => 0x2b197e3e7a5b6499800ac6917a5b6498246002c5ac65f7a5651c1800ac65f7a5ae5f9266002d097e197a57e499800002b197e375f9105002b1498ea1c04b091800ac65f7a57e4987e6002b197e107a57e499800ac65f7a57e5951c6b62d197de96d97e499c00ac65f7a56b498ea6002b17a57e24c81091800ac65f8ba215f9266002b197e27440ea1c1800ac675865e95f9266
  | 6, 4, 8 => 0x2b197de95f9262b5800ac65f7a57e594866002b197d7e24c8112d800ac65f865f4498706002b1a565f7a57e499800b165f7a57e56cea6002b197e0c498ea1c1800ac65f909e9595076002b1a85e96d97e499800ac69d5f9263a8246001e95f9262b024039800ac65f7a5c1498ea6002b197e375f94a499800ac65f9097a498ea6002b197df37a5263a9800ac65f7a57e515266
  | 6, 4, 9 => 0x2a17a57e498ea039800ac65f8f17e498ac6002b197d9764d7e499800ac5e96bd263a8246002b197e4b8f9e9499800ac65f5f9103a8306002b197e3a7a4ea24d800ac69197db64984b60025f8f9e9498ea039800ac65f615263a84b6002b197de95f965499800af9e95f926378246002cb97de95d9262b1800ac65f7a4931c05f6002cba425f7a5263a9800ac65f8657e498016
  | 6, 4, 10 => 0x2be97d7e498de12d800b6eb197de95f9656002b197d7e498d712d800ac6765f9263544b6b62b197de96d968499c00ac65f7fd7e498a56002b1a09e96d97e461800ac65f7a57e4987f60025f7a57e4985f039800ac6a1865e95f9266002b197de95f9654c5800ac65f8ea087a5266002c597e245f91e3a9800ac6907a57e498ea6002b197e3e865e949980097d7e498ac12c0e6
  | 6, 4, 11 => 0x2b197de9498ea1c1800ac65f7a57e498286002b197d7e498ea1a9800ac65f7a5261e4706002d1ac6195f926091800ac65f8657e4991d6002b17a57e49835091800ac65f7a5cb5f9266002b197de96d974499ab197de95f95d3a8ac7002b197daf498ea12d800ac65f7a5b45f9266002b197d844984b0ed800ac69197e507a5266002b19da5f8317e499800ac69197e3c498ea6
  | 6, 4, 12 => 0x2b197de95f8930ed800b325f7a57e498ea60025f7a57e498ea019800b15e95f91e3a8246002b1a0a197a57e461800b465f7857e498ac6002b19ce5f7a57e499800ac65f5f9263a88d6002b197de95f941499800ac65f8917e498ac6002b1a325f7a4ea24d80097de96d9260380b6ac65f7a57e498ac205c00ac65f7a5c2595266002b197d7e498f83a9800a09e95f9183a80e6
  | 6, 4, 13 => 0x2b197de97214641d800ac65f90968595266002d097de95f9263a9800b4a5f865e95f9266002b19c5e95f926091800ac65f5f92c4984b6002b19d5e95f9263a9800ac65f91d7e498ea6002b197e3f5f8ea24d800ac65f5f92612c356002b27a57e498ea08d800ac65f7a599498ea600000ac65f94168499400ac65f7a5b65e1266002b197de94ed262b1800b46b197e505f9266
  | 6, 4, 14 => 0x2b197e325f965499800002b197df65f8935002b197e195f9260f9800ac65f7a57e498c26002b17a57e498ac091800ac65f7a57e24c8a60025f7a56549870039800ac65f7f5e95f9266002b197de9595071c1800ac65f8657e499226002ddac65f8657e499800002b197d844984b5002c597d7e478ea12d800ac6a297e375f9266002b197de96d926311800b62be9d9e95f9266
  | 6, 4, 15 => 0x2b197e3e7a5263a9800ac65f7a5a5498706002b197e42781263a9800ac68297de95f9546002b19ba5f8657e499800ac6a297e19498706002b197de95f8ea079800ac5e95f9263a8496002b197de97657e435800b2eb197de96d8936002c4a0a5f7a57e3a9800ac65f7a5c55712660025f7a57e498ec039ab197e135f9263a8ac7002b19c65f5f92612d800ac66197d7e498ea6
  | 6, 5, 0 => 0x25f7a97e498ea031800ac65f7a5d96d9076002b197de9714ea24d800ac65f7a526380706002b1a45e9701703a9800ac65f7a57e4985f6002b197de95f965205800ac65f7a5c46d97e60025f7a5b65a126039800ac65f7a57e398936002b197d7e498ac12d800b628c97de9498ea6002b1a85e95f9263a9800b628c965e9498ea6b62b197de9721073a9c00ac65f8dde9498706
  | 6, 5, 1 => 0x2b197e197a5c45f9800ac65f7a5b64980b6002b1a09e95f9183a9800ac65f7a5b6498786002b197de95f8ea281800ac65f7a5b665d2660025f7a5c45f8ea039800b165f7a5c35f8ea6002b19d9e95f956355800b165f7a57e5955b6afab697de95f9263a9c00ac65f7a57e498476002b197e195f91024d800ac65f87e087a57e60025f7a57e49858039800ac65f5f9263a8a66
  | 6, 5, 2 => 0xafa757a57e499400ac65f7fd7e498356002b197de95f974595800b4a5f7a57e498ea6002b1aaa5f5f9263a9800b62cb97de96d9266002b197e107a5261c1ab197de96a1263a8ac7002b1a41e95f965499800b0eb197de95f9656002b197e215f8ea24d800b627d97de95f8ea6002d89f6597a57e3a9800ac65f7a57e498386b62b1a46197a57e499c00ac65f7a5c7498ea6
  | 6, 5, 3 => 0x2b1a45e95c0ea24d800ac65f7a57e4cd266002b197de95f926071800ac65f7a5c86d9076002b197de974db65f9800b62597a57e498e6600000ac65f7a58b24d400b2a5f7a57e498ac6002b197de96d942499800ac65f8657e4989b6002b197de95f9263a5800ac65f5a1263a8296002b17a57e59510091800ac65f951e95f8ea6b62597a57e498ea2b1c00ac65f5f930498ea6
  | 6, 5, 4 => 0x2b17a5805f9263a9800ac65f7a57e498e86002b19aa5f7a57e595abd97de95f9263a8ac7002caa465f7a5263a9800ac65f7a5b85f8ea6002b19dde95f9263a9800ac5e95f9650901d6002b197de95f95d355800b42a27a57e498ea6002b197de977d7e595800ac65f7a5d9721076002b197de9595261c1800ac65f8e9e96d9266002b1a09e9709183a9800ac65f7a5d9509266
  | 6, 5, 5 => 0x2b17a57e4a1263a9800ac65f7a5cf5f92660025f7a5261c05f039800ac65f8857e551266002c5a05e95f91e3a9800ac65f7a57e5912660025f7a5c841cea039800ac65f7a57e520ea6002bd97de95f926399800ac65f5f9313a83e6002b197e3c7017e3a9800ac6907a5263a8706002c497e215f9263a9800ac65f5f9654404b6002b197de95f9263b1800ac6a28e9db498ea6
  | 6, 5, 6 => 0x2d0a8a5f5f9263a9800ac65f7a5d95a1266002b197d935f9263a9800b425f7a57e595266002b17a581498ea07d800ac65f8ea197a5266002b197de96d968499800aceb197e195f9266002b197de96797e24d800afab19d5e95f9266002b17a5b65f893091800ac65f7a57e4982e6002b197e197a5c841d800ac6757a57e595266ac69197e197a5b6499c0097e3a7a5263a80e6
  | 6, 5, 7 => 0x2b19fa5f7a57e3a9800ac65f6d97e24c4b6002b197de95f926161800ac65f7a541498706001e95f8ea24c24039800ac65f7c9e9498ea6002b1a86107a57e499800ac65f7a56c498ac6002b197e30865e95f9800ac65f7a57e558ac6002b197de95f9331c1800ac68c97de96d9266002b197de96d992499800b16b197de9714ea6002b197e3e841e9499800ac65f7a5263f85f6
  | 6, 5, 8 => 0x2b197e3e7a565499800b2e5f7a5763a89360028c97de9498ea039800ac6757a5263a8706002b197e135f926355800ac65f8657e499046002b197de97457e499ad8ac65f8657e499107002b197de95f92c0ed800ac6197a57e24c246002b1a0a5f7a5d95f9800ac65f7a5c45f8ea6002be97de96bd26379800ac65f8fdb65f9266002b197e196d968499800ac6817a57e498ac6
  | 6, 5, 9 => 0x2b197e245f95c499800ac65f7a5d0498ea60025f8fd7e498ea039800b469c97d7e498ea6002d8ac65f7a5b549980097d7e3a89312c0e6002b197e507a57e24d800ac65f8f17e3a8936002b1a325f865e949980097de95f9260ec0e6002d097de9498ea1c1800ac6a17a57e595266002b197de9765073a9800ac68097de95f8ea6002b197d7e498ce0d5800ac65f7a5bb498ea6
  | 6, 5, 10 => 0x2b197de95f926181800ac65f7a57e3fc936002b17a5c05f8ea091800ac5e95f926204246002b197de9498c21c1800ac5e9498ac1c0246002b197e3f8657e499800ac69297de95f9266002b197de96f1263a9800ac65f7a5b65e9266002b19f65f7a5b65f9800ac65f7a52641c586002b197e195f89312d800ac65f7a57d498ea6002d8979e95f9263a9800ac5e95f95d3a8246
  | 6, 5, 11 => 0x2b197de965d26289800ac6a17a5263a8706002b197e19721684998009f65f7a57e3a80e600000ac65f7a57e4b1400ac65f5f95d3a84b6002b1a09e95f965461800ac65f7a5d1709266002b197de95f926209800ac65f8657e498216002b197e4d8fd7e499800ac69d9c65f5f9266002b197dfe7a57e499800ac65f921e95f9266002b197de969d263a9800ac65f8657e498bd6
  | 6, 5, 12 => 0x2b17a57e57126091800ac65f7a5d35f8ea6002b197dc05f8ea12d800ac6ad97de9498ea6002b19f65f865e95f9800ac65f5f9262044b6002d197de15f8ea24d800ac65f7a57e4982f6002b17b17e498ea085800b2e5f7a5b64980e6002b197e245f8ea24d800ac65f498ac1c04b6002b197de95f9083a9800ac65f5f9263d84b6002b15f92612c3b091800ac65f7a5b35f9266
  | 6, 5, 13 => 0xb62b1a8a275f9263a9c00ac65f8c1e95f8ea6002b197de95f926305800ac65f8dde95f91560025f7a57e498e6039800ac6a287ddb5f8ea6002b197de95f92633d800ac65f7a57e4f9266002b197e3a7a5263a9800ac65f7a5c56d9266b62b19ede95f9263a9c00ac69d97d7e498ac6002b197de94987017d800ac65f87de96d97e6002b197de9721073a9800ac6827a5be5f8ea6
  | 6, 5, 14 => 0x2b197de96d92648580097e195f9264400e6002dcac65f7a5b6499ad8ac691909e9498ea7002b17a57e3a893091800ac65f885b65f9266002b197e1f865e95f9800ac5e95f9653002460025f7a5c5498ea039800ac65f88de96d97e6002b1a09e9460ea1c1800ac65f7a5af498ac6002b197d7e5712612d800ac65f7a5263a82d60025f87de95f8ea039800ac6135f9263a8246
  | 6, 5, 15 => 0xac65f8317e498ea2b1c00ac65f955e9498ea6002d8ac6a28657e499800ac65f7a5c85e4ea60025f88de95f8ea039800aeab197de96d9266002b197de9499093a9800ac68c97de9498ea6002be97de95f95b499800ac65f7fde95f8936002b197e287a57e499800ac6087a57e498246002d8a2de95f9263a9800ac65f7a5923a8866002b197e337a57e499800ac65f865e9715266
  | 6, 6, 0 => 0x2b197de94cd261c1800b465f8897e498ea6002b197e218657e499800ac65f8fd7e498ea6002b197de9498c7161800ac5e95f94d498246002ca97de97017e3a9800ac6917a5b65c1266002b197d7e3a89312d800ac65f88e197a57e6002b1a863e7a5263a9800ac65f7a57e4983b6002b197de95f965435800ac65f5f9653004b60025f8857e498ea039800ac68297de95f8796
  | 6, 6, 1 => 0x2d197e1983d7e499800ac65f8657e4983b6002b17a57e55126091800ac65f7a5c8470ea6002cb97e3d7a5263a9ad9ac65f7a57e498ea7002b197de960d7e499acbac69197e197a5267002c47a57e498ea091800ac65f94d7e498ea6002b197de9611263a9800ac65f8217e4984b6002c597de95f91e2b1800b06b197de96d9266b62b197e507a57e499c00ac65f7a57e324936
  | 6, 6, 2 => 0xac65f7d97e499400ac65f7a5b6595076002b1a46197a570499800ac65f7a57e4981a6002b197de95f965455800ac65f7a57e404ea6002b197de9781b6499ad8ac6917a57e595267002b197de95f926229800ac5e96a1263a8246002b197d7e5352612d800ac65f859e95f9266002b19d9e968d7e499800ac65f7a5c45f96560025f7a57e49cea029800a45e95c1263a80e6
  | 6, 6, 3 => 0x2b17a57e51926091800ac65f7a5d0595266002b197d7e5512612d800b2eb197de9765266002b1a4e5f7a5263a9800a0a5f7a57e5940e6002c497d7e498ea12d800ac65f7a5d9595076002d1ac65f5f9260d5800b2eb197de96d9266002b1a0a5f7a5c23a9800ac6907a5c45f8ea6002b197e035f9263a9ad8b0e5f7a57e498ea7002c5ac65f8917e3a9800ac67d97de95f8ea6
  | 6, 6, 4 => 0x2d89657e498ea12d800ac65f7a57e498fb6002ca97de95f8ea24d800af5e95f9263a8246002b197e4a865e9499800ac65f7a5261c0586002b197d7e498f73a9800ac65f7a5d45f9266002b197de95f9143a9800ac65f8997e498ea6002b197de95f926399800ac65f849e95f92660025f7a59e5f926039800ac65f7a57e5951b6002b197da8498ea12d8007a5b65f9260900e6
  | 6, 6, 5 => 0x2b19ee5f8657e499800ac65f8657e4991060025f6d97e4984b039800ac65f8f1b65f9266002b17a57e498ea2a5800ac65f5f9464984b6002b197e42499043a9800ac65f7a5c5498ea6002b197de96d9262f1800ac65f7a57e4b04b6002cb97de96d976499800ac65f87de95f8ea6002b17a5975f926091800ac65f7a5c43a8706002b1a0a5f8dde95f9800ac65f7bd7e498706
  | 6, 6, 6 => 0x2b197e565f9263a9800ac65f8e9e959526600000ac65f7a5b5499400ac65f88de95f8ea6002b197de95f94127d800ac6817a57e571266002b197de9498ea28d800ac65f65d7e4984b6002b197de95f943499800ac65f7a5c8595076002bd97d7e498ea12d800ac65f7a5263a85c6002b197de96457e3a9800865e95f9260900e6002be97de95f9262bd800ac68d97de9498ea6
  | 6, 6, 7 => 0x2b197de96d973499800ac65f865e45f92660025f8657e4984b039800ac65f8f2195f9266002b197de95f965485800ac66697de95f9656002b197de96d526399800ac65f7a57e501266002b197d7e498ea0b1800ac65f8657e3389360025f941e95f926039800b2e5f865e95d92660025f8f17e498ea039800ac6a297e3a498ea6002b197e467a57e499800ac65f8857e498ea6
  | 6, 6, 8 => 0x2b197de95f90024d800ac6625f9263a8486002b197de95f9263c5800ac5e95f96524c246002b197de95f9113a9800ac6a6a765f5f9266ac65f7a57e498ea2cdc00ac65f7a58a5f926600000ac65f7a58b499400b465f785b65f9266002b197e197957e49980097de95f9263a84f6002d197e0f5f9263a9800ac65f891b65f9266002b1a09e95f9233a9800ac65f8ed7e498ea6
  | 6, 6, 9 => 0x2c1ac65f7a57e59580097de95f9263a80860025f8917e498ea039800afa5f7a57e574de6002b197de9498fc3a9800002bd9d9e95f9265002b1a325f7a565499800ac65f7a52633c706002b197de9498ea081800ac6877a57e498ea6002b1a1a5f7a57e499800ac67a7a57e498ea6002b197e4c6d97e499800ac6817a57e3a8936002b1a568c97de9499800ac6917a570498ea6
  | 6, 6, 10 => 0x2b197e4a7a5263a9800ac5e96d97e498246002b197df85f8ea24d800ac65f7a5263a82b6002b197de96d92607d800ad65f7a57e3a8926002b197e3f5f965499800b465f865e15f9266002b197e248657e499800ac65f7a5ad5f8936002b197d7e5949312d800ac65f7a5af574ea6002b1a0a5f7a57e595800ac65f5f9263a82a6002b197e21709263a9800ac66597de95f8ea6
  | 6, 6, 11 => 0x2b197de97497e499800ac65f7a57e4985e6002b197e196dd7e499800ac5db5f9263a80f6002b197e297a57e499800ac65f7a57e504796002b197de96a1563a9800b425f8e9e9498ea6002b17a5d95f926091800ac6195f968498246002b197de95f9263ad800ac65f7a57e364936002d89f1e95f9263a9800ac6908fd7e498ea6002b17a4ea24c70091800ac65f7a59e5f9266
  | 6, 6, 12 => 0xac6769a1e95f9263a9c00ac6197a57e498246002b197de95f962499800ac65f3a8931c04b6002b197de95f9253a9800ac5e95f9263c0246002d1a85e95f9263a9800ac65f7a5261c03b6002bdac6767a57e499800ac65f6d97e4984b6002b197e505f968499800ac67d97de95f9656001e95f9263a824039800002c5a05e95f8ea5002b197d875f9263a9800ac65f7a5263a8456
  | 6, 6, 13 => 0xafa5f84d7e498de6002b197d7e498ea045800b0eb197e275f8ea6002b197de9498ea221800ac69d97d7e3a8936002cb97de95d9263a980097de95f8ac24c0e6002b1a45e969570499800ac65f8fd263a87060025f7fde95f926039800ac65f7657e4984b6002b1a465f7a5b624d800ac5e96d92641c246002b197d7e4b0ea12d800ac67997de96d9266
  | 7, 0, 0 => 0x2b6ac65f7a57e498ea7002b1a8a5f9097e498ea7002b197e427a57e595267002b197e597a57e3a8937002b197de95c1263a870700000ac65f8657e4984b6002b197e197a57e499187002b197de95f9263a8727ac65f7a57e498ea354ac8002b197e197a57e3a89370000097d7e498ea12c0e600000ac65f941e95f9266002b197de95f96d498ea70025f7a57e499183a80e700000ac65f8f17e498ea6002beac65f7a57e498ac7
  | 7, 0, 1 => 0x2b197de976d7e498ea7002b1a465f5f9263a84b7002b197d7e498ea12c0e7002b197de95f9263a86f7002b197de97857e498ac700000b465f7857e498ea6002b197de95f941498ac700000ac65f8917e498ea6002cbac65f7a576498ea7002b197de95f9263a8817002b197de9498ea2b0707002b197de97217e3a8937002b197de95f9262b0aa7002b197e3e7a57e498ea7002b1a45e95f9263a8247002b17a57e498ea0900e7
  | 7, 0, 2 => 0x2b17a57e499103a8247002b197de96d97e498de7002b197de95f974498ea700000ac5e95f9263a8246002d897e597a57e498ea7002b199a5f7a57e3a8937002b197de95f9263a86d7002c3ac65f7a57e498ea7002b19da5f7a57e498ac7b62b197de95f968498ea8002b197de9498fe3a8707002b197de95f95c498ea7002b197de95f926478ac7002b197d7e498ea12c3b7002b197e427a5263a8707002b197de95f965498c77
  | 7, 0, 3 => 0x2b19aa5f7a57e498ea7002b197de95f965498707002b197e087a57e498ea70025f7a57e498ea3780e7002b17a57e498ea0901d70025f7a9e95f9263a80e700000ac65f5f9263a84b6002b197de977d7e498ea7002b197de95f978498ea7002b197de95f926460ea700000ac65f7a57e2b0936002b197de95f9653a8c07002b197de9498ea31c70700000ac65f7fde95f92660025f7a57e498ea0380b7002d1ac65f7857e498ea7
  | 7, 0, 4 => 0x2cbac65f7a57e3a8937b62b197de97217e498ea8002b197de96d97e5a1267002b197e5b7a57e498ea7002b1a8a5f7a57e3a8937002b197de9498ea1c0637002c5ac65f7a5c85f8ea7002b197de95f94d498ea7002b197de95f9263d0ea7002b197de95f9263a8c47002b1a0a5f7a57e3a8937002b197e197a57e498de7002b197de95f9263a8297002b197de95f9263a8cb7002b197d7e499103a84b7002bcac65f7a57e498ea7
  | 7, 0, 5 => 0x2b197d7e5d9263a84b7002b197de95f9263a8dd70025f7a5b65f9263a80e7002b197de95f946498ea7002b197de97697e498ea7002b1a89e976d7e498ea7002b197e197a57e5a1267ac65f7a57e498ea2b093800000b2a5f7a57e498ea6002b197de9765b65f92670025f7a57e5a1263a80e7002b17a57e5d9263a8247002b197de96d97e4990d7002b197de970926460ea7002b197de95f954498ea7002b197de95f92645cea7
  | 7, 0, 6 => 0x2b197dea7a57e498ea7002d8b2e5f7a57e498ea7002b1a09e95f926460ea7002b197de95f9263a8cd70025f865e95f9263a80e7002d8ac65f7a57e498ac700000ac65f8657e498ce6002b1a8a5f76d7e498ea7002daac65f7a57e498ea7002b197de95f9263a8a87002b197de976d7e595267002b197e597a5b65f9267002b197de95f9263a80b7002b197de95f9263a8787002b197de965d7e498ea7002b197e197a5b65f9267
  | 7, 0, 7 => 0xac6817a57e498ea6002b197de95f9261c05f7002b197de97217e41cea700000ac5e95f965498246002b197e59865e95f9267002b197de95f942498ea7002b17a57e498ea12c24700000ac65f7a57e558ea6002b197de9765c85f9267002b197e197a57e4991570025f965e95f9263a80e7002c5ac68297de95f8ea7002caac65f7a57e498ea7002b197e277a57e440ea7002b197de95f9263a8de7002b197de9721b65f9267
  | 7, 0, 8 => 0x2b1ac25f7a57e498ea700000ac65f7a5ad5f926600000ac65f5f9654984b6002b17a57e498ea300247002b197de95f965499187002beac65f7a57e3a8937002b197de95f9653a8937002b197e197a5c85f9267002b197de976d263a8707002b17a57e498ea354247002b197dec7a57e498ea7002b197de95f97b498ea7002b197de9498ea1c06f7002b197e3a7a57e498ea7002b197e0c7a57e498ea70025f7a5c85f9263a80e7
  | 7, 0, 9 => 0x2b197d7e498ea3004b7002b197dfc7a57e498ea7002b1a325f7a57e498ea7002b197de96497e498ea7002d097de976d7e498ea7002b197e057a57e498ea7002b2ac65f7a57e498ea700000ac5e9498ea1c0246002b197de96f97e498ea7002b197d7e498ea3544b7002b197de95f968498ea7002b197de9498ea1c06d7002b197e5d7a57e498ea7002b1a725f7a57e498ea7ac69197e197a57e498ea8002b197d7e498ea12c247
  | 7, 0, 10 => 0xac69d97d7e498ea60000097de95f9262b00e6002b1a0a5f7a5b65f9267002b197de97857e3a893700000ac69197de96d926600000ac65f498ea1c04b6002b197de9499183a8707002b197de97657e498ea7002b197e195f968498ea700000ac65f7a57e24c816002b197de95f95c4991e7002b197de95f949498ea7002b197de95f9263a8be7002b197de96d97e498ea7002b197e277a57e498ac7002b197de95f926434ea7
  | 7, 0, 11 => 0x2cbac65f7a5b65f9267002b19da5f7a57e3a893700000ac65f7a5af498ea6002d1ac65f89d7e498ea70028297de95f9263a80e7002b197e597a57e498ea7002b197de95f97a498ea700000afa5f7a57e498de6002b197de95f91e3a8937002d8afa5f7a57e498ea700000ac6767a57e498d56002b197de96d92641cea7002b1a8a5f7a5b65f9267002b197de95f926454ea7002b197e197a57e498ea7002b197de97117e498ea7
  | 7, 0, 12 => 0xb46b197e195f926600000ac65f7a57e498356002b1a465f7a57e498ac7002cb97de95f9263a80e7002b197de95f9262b00e7002b197de95f94a498ea7002b1a8a5f865e95f9267002c5ac65f7a57e594ea7002b197de97217e498ea7002a297de95f9263a80e7002b197de95f92646cea7002b197df47a57e498ea7002b1a0a5f865e95f9267002b197de96b57e5d9267002b197e1c7a57e498ea7002b197de95f9263a89f7
  | 7, 0, 13 => 0x2b17a57e498ea09023700000ac67197de95f9266002b197de95f92643cea7002b197e1983de95f9267002b197de95f9563a8d57002b197e37865e95f9267002b197de95f965509267002d3ac65f865e95f9267002b197de97212641cea700000b165f7a57e478ea6002b197e227a57e498ea7002beac65f7a57e498de7002b197de95f965498de7002b197de97157e498ea7002b197e427a568498ea7002cbac65f865e95f9267
  | 7, 0, 14 => 0x2b1a45e95f970498ea7002b197de95f926440ac7002b197de96d9263a8c77002b197de95f968595267002b197de97797e498ea7002b197de95f9263a8797002b5ac65f7a57e3a893700000ac65f7a57e498ac6002baac65f7a57e498ea7002b17a57e498ea24c247002b197d7e498ea12c437002b197de9498ea378707002b197de95f9263a8b67002b197de95f926484ea7002dcac65f7a57e498ea7002b199a5f7a57e498ea7
  | 7, 0, 15 => 0x2b197de95f96541cea7002b197d7e498ea3384b7002b197de97817e498ea7002b197de95f92648cea7002b1a8a5f7a57e498ea7002b197de95f929498ea7002b197de97657e595267002b197de95f9263a8a27002beac65f7a5b65f9267002b197d7e498ea24c4b7002b197de96d97e595267002b1a0a5f7a57e498ea7002c1ac65f7a57e498ea7002b19d5e95f9263a8de7002b17a57e498ea338247002c5ac65f7a57e478ea7
  | 7, 1, 0 => 0x2b197de96957e498ea7002b197de95f9263a84a7002b197e597a57e595267002b197de95f9263a8267002b197de96d9263a8707002d3ac65f7a57e498ea7002b1a8a5f8657e498ea7002beac65f865e95f9267002b19f65f7a57e498ea7002d8ac65f7a57e3a8937002b197de95f9263a8007002b197e197a57e595267002be97de95f9263a80e7002cbac65f7a57e498ea7002b197de95a1263a87070025f7a57e595263a80e7
  | 7, 1, 1 => 0x2b197de96d97e4991e7002b197e1f7a57e498ea7002cfac65f7a57e498ea7002b197de95f965529267afab197de95f9263a807800000ac65f7a57e595106002b197de97217e595267002b197de95f9263a8bc7002b197de95f9263a81b7002cb97de95f976498ea7002b197de95f976498ac7002b1a425f7a57e498ea7002b197de9785b65f9267002b197e0f7a57e498ea7002b197de96697e498ea7002b197e377a57e498ea7
  | 7, 1, 2 => 0x2c5ac65f5f9263a84b7002b197e107a57e498ea7002b197de95f973498ea7002b197de95f9263a8017002b197de9721263a8707002b197e237a57e498ea7002b197df47a5263a87070025f7a57e4991e3a80e7002b197e3a7a5db498ea7002b197e197a5e15f9267002b197de96d9a35f9267002b197e597a5263a8707002b19da5f7a5b65f9267002c5ac5e95f9263a82470025f7a5e15f9263a80e7002b197e197a5263a8707
  | 7, 1, 3 => 0x2b197de95f9262b0247002b197e425f926440ea7002b197de95f965498ea70000097de95f8ea24c0e6002b197de95f965498797002b197de95f9263a8c67002cbac65f909e9498ea7002b197de95f9262b04b7002b197e3c5f970498ea7002b19da5f865e95f92670025f7a57e498ea0380a7002b19d65f7a57e498ea700000ac65f7a5b65f8936002b197e277a57e3a89370027697de95f9263a80e7002b197e197a57e4991e7
  | 7, 1, 4 => 0x2b1a8a5f7a57e595267002b197e50909e95f926700000ac65f7a57e574ea6002b1a865f7a57e498ea7002b197de95f9263e4ea7002b197de95f926300ac7002b1a0a5f7a57e595267002b197de95f8ea24c927002d1ac5e95f9263a8247002b1aa25f865e95f9267002b197de95f926474ea7002b197de95f9263a81f7002b197de95f926354ac700000ac65f865e95f8936002b197d7e498ea12c487002beac65f7a57e498ea7
  | 7, 1, 5 => 0x2b1a0a5f7a5263a8707002b197de95f926488ea7002ddac65f7a57e498ea7002b197de97857e498ea7002b1a465f7a57e3a8937002b17a57e499073a8247002b197de95f941498ea7002b19e65f7a57e498ea7002b197de95f8ea24c0e7002cbac65f7a57e59526700000ac65f7a5c05f8ea600000ac65f7a57e498816002b197de96f57e498ea7002d1ac65f5f9263a84b700000ac65f7a5262b0706002b197de95f9263a8aa7
  | 7, 1, 6 => 0x2b197de968d7e498ea7002b197e1f7a5db5f8ea7002b19da5f7a57e498ea7002b19be5f7a57e498ea7002b4ac65f7a57e498ea7002b19ba5f7a57e498ea7002c5ac65f89de95f8ea7002b197d7e499073a84b7002b1a8a5f7a5263a8707002b197de95f926478ea7002b197e377a57e59526700000ac65f7a57e571266002b17a57e5c1263a8247002b197de95f9263a83e700000ac65f5f92612c3b6002b1a0a5f7a57e460ea7
  | 7, 1, 7 => 0x2b197de96d97e498587002b1909e95f9263a8247002b1aa25f7a57e498ea7002b197de95f8ea24c8b700000ac65f7a57e3a8936002b197de95f96e498ea700000ac65f7a57e594c06002b197dff7a57e498ac7002b198a5f5f9263a84b7002b197d7e5c1263a84b700000ac65f84d7e498ea6002d8ac65f7a5b65f9267b62b197e277a57e498ea8002b17a57e498ea2b0247002cbac65f7a5263a8707002b197de95f9263a80a7
  | 7, 1, 8 => 0x2b17a57e498ea31c247ac65f909e95f9263a829800000b125f7a57e498ea6002b197de95f9263a89e7002b197de95f94d499107002b17a5815f9263a8247002b197e425f9263a84b7002b1a225f7a57e498ea700000ac65f7a57e535266002d8ac65f865e95f9267002b197de95f9263a85f7002b19b25f7a57e498ea700000ac65f821e95f9266002b197d7e498ea2b04b7002d897de95f9263a80e7002b197de95f9103a8937
  | 7, 1, 9 => 0xac65f7a57e519266002b197e277a57e41cea7002b197de95f9262b0937002b197d7e498ea31c4b70025f7a57e49d263a80e7002b197e107a5e15f926700000b62597a57e498ea6002b197e215f926460ea7002b5ac65f7a57e498ea7002b197e277a5b65f926700000ac65f7a5a8498ea6002ca97de95f970498ea7002beac65f7a57e59526700000ac65f7a57e551266002b197de95f9263a89b7002b197d895f9263a84b7
  | 7, 1, 10 => 0x2b197de95f9262b0a57002b17a57e498ea1c0247002b197d7e4c5263a84b7002b197de97857e59526700000ac65f7a5975f9266002beac65f7a5263a870700000af65f7a57e498ea6002c4ac65f7a57e498ea7002b3ac65f7a57e498ea7002b197e27865e95f9267002b197de95f926338ac7002b197de9595263a8707002b197de95f9263a8bf70000097de96d97e4980e60025f89de95f9263a80e7002b197de95f9763a8937
  | 7, 1, 11 => 0xac67697de95f9263a8188002b1a465f7a5b65f9267002beac67697de95f9267002b197de95f926438ea7002b197de96d97e4980e7002b197d7e498ea1c04b7002b19da5f7a57e595267002b197de95f950498ea7002b197de95f926410ea7b62b197de95f926440ea8ac65f7a57e498ea378ac8002b197de95f9654991e7002b197de96d968498ea7002d8ac65f7a57e498ea7002d8ac6597a57e498ea70000097e197a57e4980e6
  | 7, 1, 12 => 0x2b197de95f9263a8bd7002b197de94991e3a8707002b197de95f9263a8d47002b197de95f8ea24c2470029197de95f9263a80e7002b197de95f9263a8957002b197de95f9263a8d2700000ac65f7a57e594936002b197e3f7a57e498ea7002b197de95f8ea24c4b7002b197de96e97e498ea7002b19a25f7a57e498ac7002bdac65f7a57e498ea7002b197de9785263a8707002b197de95f9263a8587002c7ac65f7a57e498ea7
  | 7, 1, 13 => 0x2b197e277a57e498ea7002b197de95f9263a8c57002b1a225f7a57e595267002b197de95f927498ea7002b197de95f8ea300937002b197de972168498ea7002c5ac65f7a57e498ac7002b1a325f965e9498ea7002b19da5f7a5263a8707002b197de95f9263a8217002b1a465f865e95f9267002b4ac65f7a5263a8707002b197de95f8ea354937002b197e275f968498ea7002b197e197a57e4980e7002b197de96bd7e498ea7
  | 7, 1, 14 => 0x2b197e3d7a57e498ea7002b19f65f965e95f8ea7002b1a85e97857e498ea70000097de95f9263a80e6002b197de9498ea1c05f7002b197e3e7a5e1498ea7002b197de95f956498ea700000ac6a276d7e498ea6002b17a5db5f9263a824700000ac65f7a5d95f926600000ac65f8657e5a1266002b197de96d97e499107002b1a0a5f7a5c85f8ea700000ac65f7a4ea24c706ac65f7a5b65f9263a8ac800000ac65f7a5b65f9266
  | 7, 1, 15 => 0x25f7a57e498ea038097ac65f965e95f9263a8ac8002b197de95f9263a8927002b197e197a57e499107002b197de95f9263a8bb7002b197ddb5f9263a84b7002d8ac6827a57e498ea700000ac65f7a5b64990760026097de95f9263a80e7ac65f865e95f9263a8ac8002b1a6e5f7a57e498ea7002b197de95f9263a875700000ac65f865e95f92660025f7a57e499103a80e7002b197de96a1263a8d57002b19925f7a57e498ea7
  | 7, 2, 0 => 0x2b197de96d97e5d926700000ac65f8317e498ea6002b1a465f7a57e498ea7002b197de95f9263a84d7002b197de95f9263a80e7002b197e3789de95f9267002bd97de95f9263a8d5700000b16b197de95f965600000ac57e498ea12c246002b197de95f9263a8077002b1a5e5f7a5b65f9267002b17a57e499183a8247002b197e217a57e498ea700000ac65f89d7e440ea6002d1ac65f7a57e498ac7002d8ac6a27a57e498ea7
  | 7, 2, 1 => 0x2d8ac65f7a5263a8707002b197de95f9033a8937002b197e197a57e5d9267002b197de95f970498ac7002b197de95f96f498ea70025f7a57e5d9263a80e7002c7ac65f7a57e595267002b197de96797e5a1267002b197de95f926378d57002b197de95f92641cac7002b197d7e499183a84b7002b17a57e498f43a8247002b197de95f92624c817002b197de95f967498ea7002b197de95f9263a83b7002d8ac65f7a57e595267
  | 7, 2, 2 => 0x2b197de95f9263a8097002b197e277a57e595267002b197e577a57e498ea7002b197de96d97e4984b7002b197e5e7a57e498ea7002b19825f7a57e498ea7002b197de95f9263a8e67002b197de95f9263a8507002b19ee5f7a57e498ea7002b197de95f926440ea700000ac65f7a5b6498c76002b197de95f9263a88b700000ac65f7a57e498ea600000ac65f7a57e498796002b1a465f7a570498ea7002cbac65f7a5b6498ea7
  | 7, 2, 3 => 0xac65f7a5c2498ea6002b1a465f909e9498ea7002b197de97917e498ea70025f7a57e498ea12c0e700000ac65f7a57e595076002b197e3c7a57e498ea7002b197de95f926418ea7002c597de95f926478ea7002b197de96d97e498d57002b197e195f926440ea7002b197e507a5b65f9267002b197de95f8ea338937002b1a8a5f89d7e498ea7002b197de95f9263a81d7002b197de96d97e498247002b197e427a57e498ac7
  | 7, 2, 4 => 0x2b197e197a57e498d57002b197e50865e95f926700000ac65f7a5b6498706002b197e277a5263a8707002b1a5e5f7a57e498ea7002b197de95f92631cac700000ac6a297e195f9266002b197e197a57e4982470025f7a57e498ea3540e7002cbac65f7a5c8498ea70025f7a57e498ea0900e7002b197e197a57e4984b7002b197de97957e498ea7002b197de96d97e498c070000097de95f9654980e6002b17a57e498ea378247
  | 7, 2, 5 => 0x2b197de95f926458ea7002b19925f7a5263a8707002b197e19819e95f92670000097de9498ea1c00e6002d197de97857e498ea7002b197e247a57e498ea7002b197e197a57e498c07002b197de95f976498ea700000ac65f90968498ea600000ac65f8dde95f9266002d1ac65f9097e498ea7002b17b1e95f9263a82470025f7a57e498ea3000e7002b1ab25f7a57e498ea7002b197d7e498ea3784b700000ac65f7a5a55f9266
  | 7, 2, 6 => 0x2b197de95f9262b0707002d8ac6767a57e498ea7002c5ac65f7a57e3a8937002b197de96797e498ea7002b17a5b65f9263a8247002b197e0c5f9263a8d57002b197de96dd7e498ea7002b2ac5e95f9263a8247002b1a0a5f7a57e594ea7002b197de95f9263a8307002b1a2e5f7a57e498ea7002b197e1d7a57e498ea7002b1a465f7a57e595267002b17a57e5a1263a824700000ac65f865e9498706002b197de95f9654980e7
  | 7, 2, 7 => 0x2b197de95f965499107afab197de95f9263a8ac8002b197de95f9263a8187002b197de95f9263a8247002b1965e95f9263a8247ac65f7a57e595263a8ac800000ac65f7a57e595266002b197de95f93a498ea7002b197de95f9263a84b7002b1865e95f9263a8247002b197db65f9263a84b7002b1a465f7a5263a8707002b197de9498ea1c00e700000ac65f841e95f9266002b197d7e5a1263a84b7002b197de95f926480ea7
  | 7, 2, 8 => 0x2b197de9499103a8707002b197dc85f9263a84b7002b197de95f9263a8d3700000ac65f7a5263a8706002b197e067a57e498ea7002d1ac65f7a57e3a8937002d8b165f7a57e498ea7002b6ac65f7a57e498ac7002b197e595f9263a84b7002b197de95f9263a8c07002b197de97017e5c0ea7002b197e195f9263a84b7002b17a5c85f9263a8247002b197de95f9263a8d57002b197e507a57e498ea700000ac6907a57e498ea6
  | 7, 2, 9 => 0x2b197de96a17e498ea700000ac5e95f9262b0246002b197de95f9703a8937ac67697de95f9263a8ac8002b197e197a57e498937002b197de96d99b5f9267002b197de95f9765952670025f7a57e498ea24c0e700000b425f7a57e498ea6002b197de95f9073a8937002c9ac65f7a57e498ea7002b197de96d97e498ce700000ac6757a57e498ea6002b197de976d7e498ac7002b197de96d97e49893700000ac65f7a57e505266
  | 7, 2, 10 => 0x2b197de97017e498ea700000ac65f5f9262b04b6002b197de95f926460ac700000ac6a17a57e498ea6002b1a09e95f9263a824700000ac65f8f9e9498ea6002b197de95f8ea2b0937002b197de95f95d498ea7002b197dff7a57e498ea7002b197e237a5e15f8ea7002b197e197a57e498ce7002b197de971526478ea7002d8b465f7a57e498ea7002b197de95f966498ea70025f7a57e498ea3380e7002b1a41e95f976498ea7
  | 7, 2, 11 => 0x2b197de95f9654984b7002b197de95f946499077002b197de96bd263a8de7002cbac5e95f9263a8247002b1a0a5f5f9263a84b7002b19f25f7a57e498ea7002b197de95f9263a80f7002b197e427a57e3a8937002b197de95f9263a8037002b197de95f9263a8db7002b1a89e95f9263a824700000ac65f7a57e4985f6002b17a57e4a5263a8247002b197de95f9263a8cc7002d0ac65f7a57e498ea7002b197de95d9263a8707
  | 7, 2, 12 => 0x2b197de95f8ea24c867002b197de95f8ea24c907002b197de95f8ea31c937002b17a57e498ea0901b7002cbac65f5f9263a84b7002b197de95f965498d57002b1a065f7a57e498ea7002b197de95f9263a82370025f7a57e498ea0380c7002cdac65f7a5b65f9267002b197de95f965498247002b197de95f92640cea7002b197de95f9263a8437002c5ac65f7a5b65f9267002b1a8a5f5f9263a84b700000ac6827a57e460ea6
  | 7, 2, 13 => 0x2b197de965d7e498ac7002b8ac65f7a57e498ea7002b197de9498ea1c0247002b197de95f9263a8ce7002b1a765f7a57e498ea700000ac65f7a565498706002b197de94e9263a8707002b197de9498ea1c04b7002c5ac65f865e95f9267b62b197de95f92641cea8002b197d7e498ea12c4a70025f7a57e498ef3a80e7002d5ac65f7a57e498ea7002b197de95f9263a8937002b197de95f965498c07002c597de95f9263a80e7
  | 7, 2, 14 => 0x2b197de95f9263a8987002b1a765f9657e498ea7002d8ac65f7a57e498e67002b197de95f8ea24c707002b197de95f926378ac7b62b197de95f9263a8ac80025f7a57e498ea0380d7002b197e195f9263a8ce700000ac65f7a5b65a1266002b197de95f9263a8a57002d1ac65f7a5b65f9267002b197de9498ea300707002b197de95f9262b0a87002b197de966d7e498ea7002b197de978d7e498ea7002b197de9498ea354707
  | 7, 2, 15 => 0x2b197d7e595263a84b7002b197de95f9263a80c7002b197de96d97e499077002b17a57e498ea0901f7002b197de95f95b498ea7002d8ac6917a57e498ea7002d1ac65f865e95f926700000ac65f7a5c45f8ea6002b19a25f7a57e498ea7002beac5e95f9263a8247b62b197e427a57e498ea8002b19da5f7a57e498d57002b17a57e595263a824700000ac65f7a57e498586002d197de95f9263a80e7002b1a0a5f89de95f8ea7
  | 7, 3, 0 => 0x2b17a5e15f9263a8247002b197de96d97e498ac7b46b1a465f7a57e498ea8002b197de95f9263a8157002b197de95f9263bcea7002b197de97217e440ea7002b197e197a57e499077002cdac65f7a57e498ea7002c5ac65f7a57e498ea70025f7a57e499073a80e7002b197de95f968498ac7002b197e245f926478ea7002beac65f5f9263a84b7002b197e197a57e498357002b197de96d97e5c1267002b197de96b57e498ea7
  | 7, 3, 1 => 0x2b197de15f9263a84b700000ac65f8e9e9498ea6002b197e427a5b65f92670025f7a57e498ea2b00e7002b197de95f9263a8487002b19c65f965e95f926700000ac65f7a5261c05f6002b17a57e4991e3a8247002b197de95f9263a8e3700000ac65f7a5c841cea6002b1a465f7a5b6498ea7002b197e197a57e5c1267002b197de95f8ea24c817002b197de95f9263a86870025f7a57e5c1263a80e7002b197d7e498f93a84b7
  | 7, 3, 2 => 0x2b197de95f9262b09f7002b197d7e4991e3a84b7002b197de95f9263a8b27002b197de95f9263a8057002b197e5c7a57e498ea7002b197e597a57e498ac7002be97de95f9263a8de7002b197d7e498ea12c3e7002b197de95f965498937002b197e087a5db5f9267002b19d9e95f9263a8d57002b197de97117e5d8ea7002b197de95f9263a80d7002b197e197a57e498ac7002b19d9e95f9263a8247002b197de976d7e3a8937
  | 7, 3, 3 => 0xac65f7a57e4983b60025f7a57f5f9263a80e7002b1a465f7a5c8498ea7002b197de95f9263a835700000ac68c97de9498ea6002b197de96d97e498c77002b197de97217e498ac7002b197e42865e95f9267002b197de95f9263a8af7002b19da5f5f9263a84b7002b197de95f952498ea7002d1ac65f7a57e498ea700000ac5e95f8ea24c246002b197de95f965498ce7002b197de97997e498ea70025f909e95f9263a80e7
  | 7, 3, 4 => 0x2b198a5f7a57e498ea7002b19c65f7a57e498ea7002b197de95f970498ea7002b197de95f975498ea7002b197de97097e498ea7002b197de9498ea338707002b197e197a57e498c77002b197de96d9ac5f9267002b197de95f92641cea7002b197de95f9263a85370025f7a57e498ea31c0e700000ac65f8fd7e498ea600000ac65f5f8ea24c4b6002d1ac65f8657e498ea7002b197de95f9183a8937002b197de9498ea24c707
  | 7, 3, 5 => 0x25f7a57e498ea1c00e7002b197de95f979498ea7002c5ac65f7a57e59526700000ac65f7a57e498e66002b197e425f968498ea7002b197de95f9263a8ac7002b197e275f926440ea7002b197de95f954499187002b197de95f926414ea7002c497de95f926460ea700000b2eb197de96d9266002b197de96d97e498707002b197de95f95d3a8de700000ac67d97de95f8ea6002b197de970d7e498ea7002b197de95f96556d267
  | 7, 3, 6 => 0x2b197de96957e5c1267002b197de95f926470ea7002b3ac65f5f9263a84b7002d8ac5e95f9263a8247002b197de96257e498ea7002b197de95f9263f8ea7002b1a8a5f7a57e498ac7002b197e3f5f976498ea700000ac65f8657e499106002b1a2a5f7a57e498ea7002b197de95f9262b0a2700000ac65f7a5c5498ea6002b197e427a57e498ea7002b197e197a57e498707002b1a0a5f7a57e498ac700000ac65f87de95f8ea6
  | 7, 3, 7 => 0x2cbac69197de9498ea7002b197e197a57e5b5267002b197de95f9263a8c77002d7ac65f7a57e498ea7002b197de95f8ea378937002b197e427a52641cea7002b197de95fd7e498ea7002b197de96057e498ea7002b197de95f9263a8dc700000ac65f8857e498ea6002c5ac65f7a5263a8707002b1a05e95f926478ea7002b197de95f9263a8b9700000ac65f88de95f8ea6002cbac65f7a57e498ac7002b197e135f9263a8de7
  | 7, 3, 8 => 0x2b197e027a57e498ea7002b197de95f92612c3b7002b197de96b17e498ea7002b17a57e498ea090217002b197de95f931498ea7002b197de95f965440ea7002b197de976db65f9267002d1ac6a297d7e498ea700000ac6917a570498ea6002b197de95f9263a8e57002b197de95f965549267002d1ac65f7a57e595267002b197de95f9263a8867002b197de95f9263a8907002b197de9498ea1c0687002d8ac65f5f9263a84b7
  | 7, 3, 9 => 0x2b197e137a57e498ea7002b197de95f9263a8707002d1ac65f7a5263a8707002b197e197a5db5f9267002b197e387a57e498ea7002b197de95f9683a893700000ac65f7a59e5f9266002b197de95f96549907700000ac5e96d97e498246002b189de95f9263a8247002b197de96897e498ea70025f7a5db5f9263a80e7002b197de95f9263a8e47002b197de95f9263a863700000ac68297de95f9656002dbac65f7a57e498ea7
  | 7, 3, 10 => 0x2b197de9499073a8707002b197de95f965498ac700000b2e5f7a576498ea600000ac6197a57e49824600000ac65f6d97e4984b6002b197e275f9263a84b7002b197de96d97e499187000007a57e498ea0900e6002b197de95f970595267002b197de96d97e3a8937002b197de95f9263a8127002b197dfc7a57e3a8937002b197de96497e3a8937
  | 8, 0, 0 => 0xafab197de95f9263a9eb197de95f965498ea7b2eb197de95f9263a9eb1a8a5f7a57e498ea7ac68297de95f9263a9c00ac65f7a57e498ac6ac65f7a5c85f9263a9eb197e597a57e498ea7ac65f865e95f9263a9eb197de96d97e498ea7ac65f7a57e5a1263a9eb197de95f9263a8de7002b197d7e498ea12dab197de95f926460ea7002b17a57e498ea091ab197de976d7e498ea7
  | 8, 0, 1 => 0x2b197de95f965499ab197de95f9263a84b7ac65f7a57e5d9263a9eb197de95f926440ea7002b197de95f9263a9ab1a465f7a57e498ea7ac65f7a57e498ea039c00ac65f865e95f92660025f7a57e498ea039800ac65f7a5b65f9266ac65f89de95f9263a9ed8ac65f7a57e498ea7002b197de95f8ea24dab19da5f7a57e498ea7ac65f7a57e4991e3a9eb197de97857e498ea7
  | 8, 0, 2 => 0xac65f7a57e498ea1c1eb197de95f9263a8c77ac65f909e95f9263a9eb197de95f9263a8ac7ac65f7a57e5c1263a9eb197de95f92641cea7b46b197de95f9263a9ec5ac65f7a57e498ea7ac65f7a57e498ea339eb197de95f9263a8937002b197de9498ea1c1ab197de95f9263a8c07ac65f7a57e498ea355eb197de95f9263a8247
  | 9, 0, 0 => 0xac65f7a57e498ea6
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
  | 0, 0 => 0x7c71cc73301fffffffff07ff03c0f0c1fffffffff07c0ffc00fc1fffffffff07c0003fffc00ffffffff
  | 0, 1 => 0xf800003fffc1fffffffff07c0000000000ffff0000003f003ff000003f0fc3c0038e338ccc1fffffffff
  | 0, 2 => 0xffff03c0f0fe0fffffffff83f03c0f0fff03ff003ff83ffffffffe003ff003fffc0003ffffe0ffffffff
  | 0, 3 => 0x3f003ff000003f0fc3c0000fc3f0f000e38ce3330038e338ccfff1c731cccf83ffffffffe01c731ccc
  | 0, 4 => 0xffc00000033ffffffffffffc00000003e0fffffffff800000000000ffff0000003fffc000000fc00ffc0
  | 0, 5 => 0xc0fff000000c0ffc0ffc00ffff0000ffffffc0ffc00ffff0000ffffffc000000fc0000000033
  | 0, 6 => 0xffc0003ffffff0000ffffffc00007333fffc0f03c3ffc0003fffffffc0f03c3ffc0003ffffff000003c3
  | 0, 7 => 0xfc3f0f0000000fc3c0038e338ccc00e38ce33300000038ccfff1c731cccffc0003ffffff1c731ccc
  | 0, 8 => 0x3ffcfff0000ffcc003f003ff0000fc00ffc00000003ff00000000ff3fffc0003f3f00003f0fc3c
  | 0, 9 => 0xf80000000001fffff0000fffffffffffe0ffff0000ffc0003ffffe00000000007c000000001f00000000
  | 0, 10 => 0xffff03c0f0fff03ff003fffff03c0f0fff03ff003fffc003c000c00000c0003ffc000c0003ffffffffff
  | 0, 11 => 0xe3000cfff00731cccffc71cc7333ff03ff003fffc71cc7333ff03ff003fffc0ffc00ffff0073000c
  | 0, 12 => 0xff000ffff03f3003c0000fc3f0f00003f0fc3c0000fc000f000038ce3330038e338ccc00e38ce333
  | 0, 13 => 0xf80000000001f0000000007c000000000003ff0033ffc0ffc003000ffff0000003fffc00000003ff0000
  | 0, 14 => 0xfffffcc0003ffffc0fffffffffffe00000000007ff003ff03fffffffffff83f003ff03ff03ff003f
  | 0, 15 => 0xffc700c7333ff1c731cccffff03c0f0fff1c731cccffff03c0f0ffffc0f03c3ffc700c0303ff03ffffff
  | 1, 0 => 0x3f003ff0000fc0003c00038e300ccc00e00ce3330038e338ccc00e38ce33300380300c0fff1c7300cc
  | 1, 1 => 0x3f03c0c0ffffc0f00c0003fffc000000ffff0000003f03c000000fc0c03c3ffff00c0f0000fc00ffc0
  | 1, 2 => 0xf80000000001f03f0fc3cfffffffffffe003f0fc3cffff03c0f0fe00000000007c000000001f00000000
  | 1, 3 => 0x1c07033ffffff03ff003fff00ffc00fff003fcffff03ffffc00fc0fff3f003f03ff0f3ffffffffff
  | 1, 4 => 0x3fffc000000ffff000000071cc000000fc00ffc0003f003ff00001c001cc00000fc3f0f00003f0fc3c
  | 1, 5 => 0xfffffffffffe0e38ce333fffffffffffff1c731cccffc00000003e00000000007c000000001f00000000
  | 1, 6 => 0xffc71fc733fff1c73ffff00071cf8ccfff1c731fcfffc71cc73fffffffffffff80000000001fe38ce333
  | 1, 7 => 0xe000000000000e000ffff1fc7f3c00e07c1f0fffc7ffc73fc001f8c1cf3
  | 1, 8 => 0x380038c0000000000000000000000000e0000000ffc7e0f83c000038ce0330000e038ccc000380e030
  | 1, 9 => 0x38e3000cc00e38c00000000000000000000000000038e038cc3ffe073e30c00380338c0c00e000e333
  | 1, 10 => 0x38ccc1fffffffff0000000000000000000000038e338c0000e38ce030fff8e30733000e38c0303
  | 1, 11 => 0x38ccc00000000000038e30000000e000e3000000e0380c3e01c731ccc00380300c0c00038c0033
  | 1, 12 => 0xe0380c000000000000038e30000000e000e3000000e0380c01f1c731ccc00380300c0c00038c0033
  | 1, 13 => 0x7ffffffffc00ffffe333003fe33ffcc00e3fcff3f003fffffffc00e38ce3330038e30000000e000e300
  | 1, 14 => 0xffc0003fffc00e38cfff30038e33fcffe0fffffffff83fffffffc00ffffe333003fe33ffcc00e3fcff3f
  | 1, 15 => 0x3fe338fcfffe3ffe33fffc0ffc00ffff03ff003f0038fff8ccc00e3fce33ffff8e33ffffff0000ffff
  | 2, 0 => 0x3f0000000000000000000000000000000000ffffe3f8fcffffc0f03c3ffff03c0f0c00ff8fe333
  | 2, 1 => 0xe03f0c0000070fc0cffc003ff00fff0003fc000000003ff00000000fc3c
  | 2, 2 => 0x3f0fc000000fc380c00003f01c0cffc0fc00f0fff03f000c00000fc000f00003f00000
  | 2, 3 => 0x7ff03c0f0c00000000000000fc00000000000fc000000e0380c3e0fc0f03c307ffffffffc0000000000
  | 2, 4 => 0x7ffffffffc0003f0fc3c0000fc00000000000fc00000000000000003f000000000003f000000380e030
  | 2, 5 => 0xffc0003fffc0003f0ffff0000fc3fff00003f0ff3fffc0fc3f3f00003f0fc3ff83ffffffffe0ffffffff
  | 2, 6 => 0xffff0fc0003fffc3c0000ffc00000003fcff3f0000ff3f0ffff03f3fc3cffc0fc3ffffff0000ffff
  | 2, 7 => 0xffc71cc7333ff1ff31ccc0007fcc0003ff1c73fccc0007003f303ff03fffc3fffc0ffc00ffff03ff003f
  | 2, 8 => 0xfc3f0f000e38cff330038e338ccc00e38ce3330038e338ccc00e000ff00ffc7fcff3f3ff1c731ccc
  | 2, 9 => 0xfc3f0f00003f0fc3c0038ff38ccc00e38ce3330038e338ccc00e3fc00000038fc3fcf00003f0fc3c
  | 2, 10 => 0xfc3fcfc0003f0fc3c0000fc3f0f000e38ce3330038e338ccc00000000000038ff3fccc00e3fcfc3c
  | 2, 11 => 0xff3f0fc0003f0ff3f0000fc3f0f000e38ce3330000000000000e3fce3330038e33fccc0003fcfc3f
  | 2, 12 => 0x38ff3fcfc0003f0fc3c0038e338ccc00000000000038ff38ccc00e38cff33
  | 2, 13 => 0xfc00fc00003f0038c0000fc001cc0003f0000f03fffc00003fffff000003000fc000000
  | 2, 14 => 0x7c0ffc00fc0000000000003f0000000000000fc0000380038c03e003ff003f07ffffffffc0000000000
  | 2, 15 => 0x7ffffffffc00fc00ffc0003f0000000000000fc000000000000000fc0000000000003f00000e000e300
  | 3, 0 => 0xffc0003fffc00fc00ffff003f003fff000fc00fff3ffff003ff3000fc00ffc3f83ffffffffe0ffffffff
  | 3, 1 => 0x3f03fff0c00fc0fffc0003f03c000000fc0cfff3003f033ff0ffffc03ffc0ffff003ffffff0000ffff
  | 3, 2 => 0xffff1cfff33ff1c731cccffc71cc7333fffc731ccc003f1cc0003fffc0fffc3ffff03c0f0ffffc0f03c3
  | 3, 3 => 0x3fe33fccc00ff8ce3330038e338ccc00e38ce333003fe30000000ff80fff0003f003ff0000fc00ffc0
  | 3, 4 => 0x3f003ff0000e38cff330038e338ccc00e38ce3330000000000000ff8cffc0003f003ff0000fc00ffc0
  | 3, 5 => 0x3f003ff0000e38cff330038e338ccc0000000000003fe338ccc00fc0cffc3003f003ffcc00fc00ffc0
  | 3, 6 => 0x3ffc0000000ff8cfff3003f003ff0000e38ce3330000000000000ff8ce333003f033ff0c00fc00fff3
  | 3, 7 => 0xfc3f0f00000000000003ffc3ff0000fc00ffc0003f003ff0000fff0fc3c0000fc3f0f00003f0fc3c
  | 3, 8 => 0x3f003ff000003f0fc3c003f003ff000003f0fc3c0000000000000fc00ffc0003f003ff000003f0fc3c
  | 3, 9 => 0x38ff3fcfc0003f0fc3c0038e338ccc00fffcfff3003fff3fcfc00fffce333fffffcffff000fff0fffc
  | 3, 10 => 0xfc3f0f000ff8cfff3003f003ff0000e3fcff3f0000fc3f0f000e38ce333003fe33ffcc00fc00ffc0
  | 3, 11 => 0xfc0000000e38c0000f800003fffc1fffffffff000000000000000000000003fff3fffc00fc00ffc0
  | 3, 12 => 0xfc000000000000000003f00000000003f000000038e3000001f0000ffff0000000000000fc000000
  | 3, 13 => 0x3fffc00cfffffff000c003fffc000fe0fffffffff83fffffffc1fffffffff003fffc000000fc000000
  | 3, 14 => 0x3fffc0ccc00ffff0303ffffffc0303ffffff003fffc0ffc00ffff03ff003f003fffc00fc00ffff003c
  | 3, 15 => 0xffffffc7333ff1c731cccffc71cc7333ffffff03c3ffff03c0f0ffffc0f03c3003fffc0f0c00ffff03c0
  | 4, 0 => 0x38e338ccc0000000000003ffff8c0000ffff0000003fffc000000ffffe030003fffc000000ffff0000
  | 4, 1 => 0xffff0303003fffc00cc00ffff0000003fffc000000ff8ce3330038ff38ccc00e38ce333
  | 4, 2 => 0x38e338ccc0000000000003fffc0c0c00ffff0033003fffc000000ff8ce3330038ff38ccc00e38ce333
  | 4, 3 => 0xfc3f0f00003f0fc3c0000000000000fffffc00003fffc000000ffff0000003ffff8ccc00ffff0000
  | 4, 4 => 0x3fffff0f000ffff00000000fc3f0f000ffff00000000fc3f0f00000000000003fffc000000ffff0000
  | 4, 5 => 0x38e338ccc00ffffe333003fffc000000e3fcff3f0000fc3f0f000e38ce333003fffffccffffffffcfc
  | 4, 6 => 0x3fffffcfc00ffff00000000fc3f0f00000000000003ffff8ccc00ffff00000038ff3fcfc0003f0fc3c
  | 4, 7 => 0x3fffc000000fc00ffc00000000000000ffff0000003fffc000000fc00ffc0003f003ff000000000000
  | 4, 8 => 0x3fffc000000ff8cfff3003f003ff0000e38ce333fffffffff3000ffffffc0003fffc000000fc00ffc0
  | 4, 9 => 0x3fffc000000fc00ffc0003ffff8ccc00ffff0000003fe33ffcc00fc00ffc00038e338ccc00ffffe333
  | 4, 10 => 0x3fffffff000ffff0000003f003ff000003f0fc3c003fffc000000fc00ffc00000fc3f0f000fffffff3
  | 4, 11 => 0x7c0000000000000000000000000000000000000000000000000000ffffffff0000000000000ffffffff
  | 4, 12 => 0xffc71cc7333fffc0f03c3ffff03c0f0fff03ff003fffc0ffc00ffff0000ffffffc0003fffc1fffffffff
  | 4, 13 => 0x1fe38c000007c000000001fe000e30007c000000001f0380e03007c00000003ff1c731ccc
  | 4, 14 => 0x7c000000001fe38ce33307c0000000000e38ce3330038e338ccc00e38ce3330038e338ccc0000000000
  | 4, 15 => 0xfc3f0f00003f0fc3c0000fc3f0f0000000000007c0fc000001f0000000007c0003f0001f00000000
  | 5, 0 => 0x7c0000000000e3fcff3f0000fc3f0f00003f0fc3c0038e338ccc1f03f0fc3c07c000000000003f0fc3c
  | 5, 1 => 0x3f003ff0000fc00ffc0003f003ff0000fc00ffc0000000000001ffc00000007c000000001fe3fcff3f
  | 5, 2 => 0x7ffe33ffcc1f00000000003fe33ffcc00fc00ffc0003f003ff0000e38ce33307ff003ff001f00000000
  | 5, 3 => 0x3fffc000000ffff0000003fffc0000000000000007fffc3fff01f00000000003f003ff000003f0fc3c
  | 5, 4 => 0x7c0000000000ffffe333003fffc000000ffff00000038e338ccc1fffff000007c0000000000ffff0000
  | 5, 5 => 0x7c0000000000ffff0000003f003ff001ffffffc3c07c0000000000ffff00000000fc3f0f01fffffe333
  | 5, 6 => 0xf8000000003ff1c731cccffff03c0f0fff03ff003fffc0003ffffe0fffffffff80000000001fffffffc0
  | 5, 7 => 0xf8000000003e0e38ce333f8000000003e0e38c0000f8000000003e0e000e300f8000000003e00380e030
  | 5, 8 => 0xf838ff3fcffe000000000f800fc3f0f3e000000000f800fc00003e000000000f800003f003e000000000
  | 5, 9 => 0xf83ffc3fff3e000000000f83fe33ffcfe000000000f83f003ff03e000000000f83f0000003e000000000
  | 5, 10 => 0xf83ffffff03e000000000f83fffff0f3e000000000f83ffff8ccfe000000000f83fffc0003e000000000
  | 5, 11 => 0xffffffc0003fffc00ffc0ffc0fc3f0f3ffe38ce333ffc71cc7333ff00000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3830c431100d6c952541035201405040b25b5241502c049400540724906d5501c000125540024902400
  | 0, 1 => 0x38000024aa80f6db56d5503d24952554086db52400011b241b5000225b06c14005861184440e2cb12c44
  | 0, 2 => 0x6b7603c0f0da0b49a268268240280a096b036f003f5809b6890a960024a002a39c00036ffce02490b6aa
  | 0, 3 => 0x202d242da004227f0fc3c1009b42d0a021e38ce3330828a228889ce1c731ccc700d348d221c014521488
  | 0, 4 => 0x94800000031efffffffff7bf6dbf6ffde0b6dab6aa782492a4aa908ffff2400402db68900084fc90ffc0
  | 0, 5 => 0x8400000c0e94000000c0dcc092800fef3000092bf9ec049400fe770000497f9cc000000fc2100000033
  | 0, 6 => 0xb5c00016776d6000018ccb5800006333b5900a03c3bd400024faebd480503c3adc00012f5eb5000003c3
  | 0, 7 => 0x10896c3f0f0420000d83c0868a238ccc216184e33308400030ccfd614521cccbd800026bbade0c311ccc
  | 0, 8 => 0x29400036fced60000dbcc212d243ff00846c90ffc021000036f00630000db3fb58000363f04226d0fc3c
  | 0, 9 => 0xfc2492a4aab17b6da6d55bfdb6d7fffef86db5b6aabdc00036ffef0000092aa87d249525561700004955
  | 0, 10 => 0xee6403c0a0f79024f002bcf5203c050f3b012f0017ce4003c000c21000c0003c60000c0003f7b6daffff
  | 0, 11 => 0x840c3000cfde006318ccf6851cc52337a026b002ed7831cc31335b0167001dd68018c00335a0063000c
  | 0, 12 => 0x18c0db000ff5a0363003c1089fc2d0f04227f06c3c1080d8000f021030cc3330868e3288cc21638c6133
  | 0, 13 => 0xdc0092800aa1f4925495586c0494005529036f0033d680dbc003108b7ff2400421bffc900108036f0000
  | 0, 14 => 0x6b40dbf6fcd8c036fdbc0feedffedafff0924a92aaa6ed6d6da577f6fff6d7fdd1bb69b5ab7b036f003f
  | 0, 15 => 0xf78600c6333dc1c5314c8ef2602c0b0b9e1c330cc4e75601c07079c180300c0e70600c0303ff036fdbff
  | 1, 0 => 0x213f241bf0084d80003c00870c300ccc21c00cc3330878a328c8c21e18c631308700300c0fde186300cc
  | 1, 1 => 0x4a7603c0c0f9cd80f00c0423fb7c900108fdbf2400423603c0000a5d80c03c3e73600c0f0084fc90b7c0
  | 1, 2 => 0xfc2492a4aaa5d6ed5b569efff6fdbf5fb2b5ba6e96ef7603c0f0fb0900a028287d249525561d48050141
  | 1, 3 => 0x10811c07033ffdb6f03ff39f6db00ffcc6db6003fcfff603f6ffd6bd80fdb3f52b603f60f3fdfedfb7eb
  | 1, 4 => 0x422fbec9001087df7240042071cc100084bc90bec0211f241f700841c101cc01089bc2f0b04225f07c1c
  | 1, 5 => 0xf7df7ddf777d171c67199f78f3ccf333de1c731cccf78618c6333d01042108887d249525561e08210844
  | 1, 6 => 0xffc71fc733fff1c73dfff4a471cf1ccfff1c731fcfffc71cc73fffebefbbeeefc2492a4aaa3eaaa9aa66
  | 1, 7 => 0x802008000010040100008e008000002080e000fff71fc7f3c63c47c1f0fffc7dfc73fca51f1c1cf3
  | 1, 8 => 0x382038c0000800082000010001040000e0802000e70ee0f83c021238ce0330848e038ccc002380e030
  | 1, 9 => 0x878e3080cc00e38c20000020820000000410400000038e038cc35ae0e3e30c08782338c0c21e080e333
  | 1, 10 => 0x8504130ccc0f6db56d550050411044400000000000038e338c0000e38ce030b5b8e30e33021e38c2303
  | 1, 11 => 0x8608230ccc20820882220078e31844401e184e3110058e1384c5c15556559908704310c4c21430c4133
  | 1, 12 => 0x878e338ccc21c30cc3330838e32888820e288e3220828e2388c82e8e398e6608708320c8c21830c8233
  | 1, 13 => 0xbfbef7bddc29efbde733097be73bdcc23e7bcef370879e739ccc21e38ce3330878e338ccc21e38ce333
  | 1, 14 => 0xbdd04136ffca5e38cfbf318f8e33ecfde1f7def7bb782db6adaa921f7dee733287de73decc61e7dcf73b
  | 1, 15 => 0x297ee338fcf7be3efe33fdee0dbe08ff7b436f413f4a78fbf8ccc63e3ece33fbdf8e33effef78208dbff
  | 2, 0 => 0x9243f0000000009000000000120000024902400ef7ee3f8fcfbdda0f83e3ef7643d0f4d29fb8fe333
  | 2, 1 => 0x900000000012000000009e43f0c04224f0fc0cce4927ff00f182493fc002109243ff00422490fc3c
  | 2, 2 => 0x27f0fc000009fc390c04227f03c0cad49fc09f0e9427f024c01089fc090f00027f02400
  | 2, 3 => 0x135291645a440024090280089fc1b0500225b0fc140088e83a0d1a2912a4a9603db6d5b5540201204814
  | 2, 4 => 0x13dbfd7f5f44227f0fc3c1089fc3f0f04227f0fc3c1080d8360f04027f0b4281009b43f0a04023c0f038
  | 2, 5 => 0xbdc04836ffce727f0ffff3189fc3fff06327f0ff3fb589fc3f3f06327f0fc3f78adfebfaf9e0b6dab6aa
  | 2, 6 => 0x5ac9ffff0fd4a27fffc3c4209ffc90006327fcff3f18c9ff3f0ff5a27f3fc3cbdc9fc3fffef70240dbff
  | 2, 7 => 0xf7875cd7373de3ff33ccc420ffcc9003de3cf3fccc210f243f3037b27fffc3fdec0dbe40ff7b036f483f
  | 2, 8 => 0x1099fc3f4f021e79cff330878e33cccc21e38ceb330879e739ccc00e490ff00f78ffcff3f3de1e739cec
  | 2, 9 => 0x10a9fe3f0f04267f4fc3c0879ff39ccc21e3cce3330878eb38ccc00e7fc240010b9fc3fcf042a7f0fe3c
  | 2, 10 => 0x18d9fd3fcfc4367f4fd3d1089fc3f0f023e3aceb370878e338ccc03412449150879ff3fccc42e7fcfc3c
  | 2, 11 => 0x18e9ff3f8fc63a7f8ff3f18a9fe3f8f861e3ccf33b182092248a823e7fcef3708f9ef3fcdc6367fcfd3f
  | 2, 12 => 0x240000000004800000018f9ff3fcfc63e7fcff3f18f8fb3ecfc63c36cdb3f1879ff3dcec61e7dcff3b
  | 2, 13 => 0xfc90fc00003f2439c0084fc903cc0213f2409f0273fc90243f94bf240903000fc902400
  | 2, 14 => 0x22e44964a548090009280013f241b500046c90fd40013a203ad01644a4a496a03db6d5b5540448004940
  | 2, 15 => 0x23ff6d7ff5484fc90ffc0213f243ff0084fc90ffc021360036f0080fc90b680202d243fa0080f080f380
  | 3, 0 => 0xbdd20036ffce7fc90ffff31bf243fff0a5fc90fff3b5bf243ff30a5fc90ffc3793fb6bffa9e0b6dab6aa
  | 3, 1 => 0x6b7f27fff0d8cfc9fffc0423f27c9000a5fc9cfff3297f273ff0f9cfc93ffc0bdff243fffef79000dbff
  | 3, 2 => 0xf7bf3cfff33de9c739eccf7971cd7733defcf33ccc423f3cc9003bdfc9fffc3ef7603e4f0fbdd80f4bc3
  | 3, 3 => 0x87fe73fccc21ff9ce733087ce338ccc21eb8ce333003fe70900084ff90fff0213fa43ff8084fd90ffd0
  | 3, 4 => 0x213f243ff0025ef9cff73097ae33adcc21e38ce3330152411254484ff9cffc0213fa63ff0084fd94ffc0
  | 3, 5 => 0x293fa63ff88a1f79cffb3287ce33cecca0920892a2097fe73bdcca5fd9cffd3297f653ffcc85fd94ffd1
  | 3, 6 => 0x3ffc09000a5ff9cfff3297fe73ffcca5fb8cfbf32976c336fcca1ff9cf7b3297fa73ff8ca5fe98fff3
  | 3, 7 => 0x1089fc3f0f00649204954213ffc3ff0084fed0ffc0213f6c3ff0042fff0fc3c10adfc3f0f0426ff0fc3c
  | 3, 8 => 0x31bffc3fff0c6fff0fffc313fb43ffa0c2b7f0febc30249024aa086fdb0ffd4213f243ff00466ff0fd7c
  | 3, 9 => 0x19fbff3fdfc476ff4fd7d09faeb3addca5fffcfff318ffff3fcfc21fffce733f7bffcffff0c6fff0fffc
  | 3, 10 => 0x39ffff3fffce5ffdcfffb393fb63ffa8e3f7fcffbf38adfe3faf8e1f3ccf3bb29ffef3ffdc87fdb4ffd5
  | 3, 11 => 0x21bfd4900008ebad20003a124964aa80f6db56d5502124940000000000000039ffff3fffce7fffcffff
  | 3, 12 => 0x423fffc900108db6f0000403fb68900100b7fa2400403cf38800107924a49554024928000008fdb52400
  | 3, 13 => 0x4a7fffc90cf5affff240c4a7fffc900de8ffffb6aa782db6adaa90fffff6d55423fffc900108ffff2400
  | 3, 14 => 0x4a7fffc9ccd29ffff2703e73fffc93037bffff243fdee4dbc00ff7b4b6f003f5affffc90fd4affff243c
  | 3, 15 => 0xf7bfffcf333de9e7b1cccf7975dc7333bdffff27c3ef7693c0f0fbdd92f03c36b7fffc9f0d8cffff27c0
  | 4, 0 => 0x878e338ccc0949254111423ffff9c0108ffffa600423fffd940108ffffe430423fffe908108ffff6410
  | 4, 1 => 0x482492a088929ffff67134a7fffd94cd09ffff6511423fffc900029ffbde7330a7bff79ccc29ebade333
  | 4, 2 => 0x4a7efbf8ccd29db6fc3334a7fffe9c8d29ffffa6334a3fffe988921ffdee733487dffb9ccd21f3cee333
  | 4, 3 => 0x129bfd7f0f04227f0fc3c0292495205108fffffc00423fffed00108ffff6c004a7ffff9ccd29ffffe733
  | 4, 4 => 0x52bfffff0f14afffffc3c52bfffff0f148ffffb42850adfebf0f140924a902842bfffdb05108ffff2400
  | 4, 5 => 0x587cf3bcced2bffffef3742ffffdb4546beffdff3f12dbfd7f4f42bebadeb374a7fffffccfdefffffcfc
  | 4, 6 => 0x5affffffcfd6bffffff3f5affffffcfd6bdb6fdb3f5a7ffffdced68ffffb62a58fdffbfcfd62b7fafe3e
  | 4, 7 => 0x623fffeda0184fedaffc0602492a4a010cffff6d40423fffc90008cfdb5ffc0213f243ff000c49254940
  | 4, 8 => 0x437fffdb544adffbdfff3237f6d7ff442debadeb73f7bffffff318cffffffc0633ffffff018cffffffc0
  | 4, 9 => 0x6b7ffffffcdadfffffff36a7ffffdecda8ffffb6a2697ff7bffcda4fedaffe2687cf3bcecd2dffffef73
  | 4, 10 => 0x73bfffffff1c8ffffb6a8713fb6bffa1c2b7fafebc43bfffdb5508efdb5ffd4139bfd7f5f1adfffffff3
  | 4, 11 => 0x87d24952556184925000085120012502120120481484504110446102490240084000000001efffffffff
  | 4, 12 => 0xf7871cc7333bfd92f4bd7ef7603c0f0f7f4b6f497fdec0dbc00feff4925dbffbdc00036ffe1f6db56d55
  | 4, 13 => 0x8c20822088a1febad695587f2cb525561fe9a5eb5587f24972d561f6ba5e97587d2c9725d7df5d775ddd
  | 4, 14 => 0x87db6d5b5563febadeb778ff2cb72dde39ebade3338d7ae33adce33e3aceb378c78e338cce31c30cc333
  | 4, 15 => 0x959bfc3f5f25367f4fd3d9489fc3f0f2500240902887dbfd5b5561f4b65495587db6d7f5561f4925d955
  | 5, 0 => 0x9ff2db76dfe73e7fcff3f9cf9ff3fcfe72a7f8fe3e9c78f33ccee5f6ff5fd7d97d2d9765f65a6ff5fc3c
  | 5, 1 => 0xa73f6d7ff0296fdb0ffd4a57f653ff4694fc90ffc0a4240024a021ffdb56d5587f649525567feffdff7f
  | 5, 2 => 0xafffef7ffdebfdb2ddbf7ad7fe73ffceb5ff9cfff3ad3fa63ff8ab1f38cf3b3a7ff6d7ff569fd925dbd5
  | 5, 3 => 0xc6bfffdb05319ffff6511c63fffc900310924a0000b7fffd7fff6dfdb65dbfdb53fb43ffa2d2b7f0febc
  | 5, 4 => 0xcff6dbf2ddf39ffffe733ce7ffff9ccf38ffffa622cc7cf3b8ccf1fffff6d55c7f6dbd25571cffff6d40
  | 5, 5 => 0xe7f6dbf6f5798ffffb680e53fb6bff035ffffffd7dd7f6dbf65f758ffffb428d4adfebf0f33fffffef77
  | 5, 6 => 0xfc24d2b4aebfe9e7b9eeeff7693e4faffb936f92bffde492b6ffff0b6dab6aafc2492a4aab9fffffffd5
  | 5, 7 => 0xfc2db6adaabf1f3cef3bbfc74d3b4eeff0f3ceb2aafc34d3a4aabf0f2caf3aafc3492b4eabf0b3caf2ba
  | 5, 8 => 0xfcfdffbfefff3d36edbbffcadfebfafbf2936adabefc2dfeadaabf0936a92aafc2db6bfaabf0924adaaa
  | 5, 9 => 0xfdbffebfffbf6db6adbfefd7ff7bffeff5db4edbfbfd3fb6bffabf4da4adbeafc3fb6adaabf0da4a92aa
  | 5, 10 => 0xff3ffffffabfcdb6fdbeafebfffffafbfadb6fdabefe7ffffdeeff9db6fd3bbfe3fffedaabf8db6f92aa
  | 5, 11 => 0xfffffffffffffffffffffffffffffffffffbeffbfffff7dff7fffffdb6fdbff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 42 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 42 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 734 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_720 : ∀ i, 720 ≤ i → i < 734 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 14 720 = true)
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
private theorem wjoin_0_96 : ∀ i, 0 ≤ i → i < 96 → wireDOK i = true := range_split wjoin_0_48 wjoin_48_96
private theorem wjoin_96_192 : ∀ i, 96 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_96_144 wjoin_144_192
private theorem wjoin_192_288 : ∀ i, 192 ≤ i → i < 288 → wireDOK i = true := range_split wjoin_192_240 wjoin_240_288
private theorem wjoin_288_384 : ∀ i, 288 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_288_336 wjoin_336_384
private theorem wjoin_384_480 : ∀ i, 384 ≤ i → i < 480 → wireDOK i = true := range_split wjoin_384_432 wjoin_432_480
private theorem wjoin_480_576 : ∀ i, 480 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_480_528 wjoin_528_576
private theorem wjoin_576_672 : ∀ i, 576 ≤ i → i < 672 → wireDOK i = true := range_split wjoin_576_624 wjoin_624_672
private theorem wjoin_672_734 : ∀ i, 672 ≤ i → i < 734 → wireDOK i = true := range_split wjoin_672_720 wcheck_720
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_576 : ∀ i, 384 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_576
private theorem wjoin_576_734 : ∀ i, 576 ≤ i → i < 734 → wireDOK i = true := range_split wjoin_576_672 wjoin_672_734
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_384_734 : ∀ i, 384 ≤ i → i < 734 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_734
private theorem wjoin_0_734 : ∀ i, 0 ≤ i → i < 734 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_734
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 734 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_734 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 734 then wireAt i else 0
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
private theorem z4_c0 : span (Z 4) 32 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 32 → Z 4 i = true := span_ok z4_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c1 : span (Z 4) 1 32 = true := by decide +kernel
private theorem z4_b1 : ∀ i, 32 ≤ i → i < 33 → Z 4 i = true := span_ok z4_c1
private theorem z4_m0_0 : ∀ i, 0 ≤ i → i < 33 → Z 4 i = true := range_split z4_b0 z4_b1
private theorem z4 : ∀ i, 0 ≤ i → i < 33 → Z 4 i = true := z4_m0_0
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
private theorem z5_c16 : span (Z 5) 6 512 = true := by decide +kernel
private theorem z5_b16 : ∀ i, 512 ≤ i → i < 518 → Z 5 i = true := span_ok z5_c16
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 5 i = true := range_split z5_b4 z5_b5
private theorem z5_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 5 i = true := range_split z5_b6 z5_b7
private theorem z5_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 5 i = true := range_split z5_b8 z5_b9
private theorem z5_m0_5 : ∀ i, 320 ≤ i → i < 384 → Z 5 i = true := range_split z5_b10 z5_b11
private theorem z5_m0_6 : ∀ i, 384 ≤ i → i < 448 → Z 5 i = true := range_split z5_b12 z5_b13
private theorem z5_m0_7 : ∀ i, 448 ≤ i → i < 512 → Z 5 i = true := range_split z5_b14 z5_b15
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 5 i = true := range_split z5_m0_2 z5_m0_3
private theorem z5_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 5 i = true := range_split z5_m0_4 z5_m0_5
private theorem z5_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 5 i = true := range_split z5_m0_6 z5_m0_7
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 5 i = true := range_split z5_m1_2 z5_m1_3
private theorem z5_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 5 i = true := range_split z5_m2_0 z5_m2_1
private theorem z5_m4_0 : ∀ i, 0 ≤ i → i < 518 → Z 5 i = true := range_split z5_m3_0 z5_b16
private theorem z5 : ∀ i, 0 ≤ i → i < 518 → Z 5 i = true := z5_m4_0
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
private theorem z6_c54 : span (Z 6) 31 1728 = true := by decide +kernel
private theorem z6_b54 : ∀ i, 1728 ≤ i → i < 1759 → Z 6 i = true := span_ok z6_c54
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
private theorem z6_m1_13 : ∀ i, 1664 ≤ i → i < 1759 → Z 6 i = true := range_split z6_m0_26 z6_b54
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 6 i = true := range_split z6_m1_8 z6_m1_9
private theorem z6_m2_5 : ∀ i, 1280 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m1_10 z6_m1_11
private theorem z6_m2_6 : ∀ i, 1536 ≤ i → i < 1759 → Z 6 i = true := range_split z6_m1_12 z6_m1_13
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m3_2 : ∀ i, 1024 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m2_4 z6_m2_5
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m4_1 : ∀ i, 1024 ≤ i → i < 1759 → Z 6 i = true := range_split z6_m3_2 z6_m2_6
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 1759 → Z 6 i = true := range_split z6_m4_0 z6_m4_1
private theorem z6 : ∀ i, 0 ≤ i → i < 1759 → Z 6 i = true := z6_m5_0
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
private theorem z7_c29 : span (Z 7) 13 928 = true := by decide +kernel
private theorem z7_b29 : ∀ i, 928 ≤ i → i < 941 → Z 7 i = true := span_ok z7_c29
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
private theorem z7_m0_14 : ∀ i, 896 ≤ i → i < 941 → Z 7 i = true := range_split z7_b28 z7_b29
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
private theorem z7_m2_3 : ∀ i, 768 ≤ i → i < 941 → Z 7 i = true := range_split z7_m1_6 z7_m0_14
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 941 → Z 7 i = true := range_split z7_m2_2 z7_m2_3
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 941 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7 : ∀ i, 0 ≤ i → i < 941 → Z 7 i = true := z7_m4_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446744069414502400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069414502400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446744069414502400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [9, 12]⟩, ⟨.or, [5, 13]⟩, ⟨.or, [4, 12]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [6, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374607427473162240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340282366920938463463374607427473162240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374607427473162240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374607427473162240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_112358__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340282366920938463463374607427473162240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y false) ≠ renamed (Fin.snoc y' false) :=
    ⟨fun i => (14 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_112358__k11.GateElim.gate_elim 6 renamed false u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y false)) = (fun x : Fin 6 → Bool => (18446744069414502400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z false) = (fun x : Fin 6 → Bool => (18446744069414502400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_112358__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_112358__k11

theorem PEqualNP.Outside.V_meta_112358__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374607427473162240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374607427473162240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_112358__k11.Seven.upper, PEqualNP.Outside.V_meta_112358__k11.Seven.lower⟩
