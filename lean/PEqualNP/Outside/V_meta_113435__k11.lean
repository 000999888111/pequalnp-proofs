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

namespace PEqualNP.Outside.V_meta_113435__k11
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
def goal_63 : Nat := 0xfff0e00088000000fff0e00088000000fff0e00088000000fff0e00088000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(11, 27), (13, 45), (14, 46), (15, 31), (15, 47), (19, 27), (20, 52), (21, 53), (22, 54), (23, 31), (23, 55), (24, 56), (25, 27), (25, 57), (26, 27), (26, 58), (28, 60), (29, 31), (29, 61), (30, 31), (30, 62), (36, 52), (37, 45), (37, 53), (38, 46), (38, 54), (39, 47), (39, 55), (40, 56), (41, 45), (41, 57), (42, 46), (42, 58), (43, 47), (43, 59), (44, 45), (44, 46), (44, 60), (48, 52), (48, 56), (49, 53), (49, 57), (50, 54), (50, 58), (51, 55), (51, 59)]
def r1sG : List Nat := [11, 13, 14, 15, 15, 19, 20, 21, 22, 23, 23, 24, 25, 25, 26, 26, 28, 29, 29, 30, 30, 36, 37, 37, 38, 38, 39, 39, 40, 41, 41, 42, 42, 43, 43, 44, 44, 44, 48, 48, 49, 49, 50, 50, 51, 51]
def r2sG : List Nat := [27, 45, 46, 31, 47, 27, 52, 53, 54, 31, 55, 56, 27, 57, 27, 58, 60, 31, 61, 31, 62, 52, 45, 53, 46, 54, 47, 55, 56, 45, 57, 46, 58, 47, 59, 45, 46, 60, 52, 56, 53, 57, 54, 58, 55, 59]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [43100721917492, 48503572011821, 16617969694747, 16660565799981, 47403808660280, 43066496398382, 56264729308728, 56264796679732, 16682159971117, 48546522340141, 16682142931758, 47404295271451, 16592115938331, 25478470376244, 48563685169966, 47468835976238, 56294877967405, 48503790775604, 25474310353965, 33205049891640, 43006249152027, 33174815714606, 33174580833592, 56204331326264]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 9
  | 5 => 252
  | 6 => 1440
  | 7 => 922
  | 8 => 46
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x86e625cb6f670da963cd3e134be420a928f5cf27289c4a8f269bc58a1ebc0a8105a383bd
  | 5, 0 => 0x3d6a6bde3d2cd9cb3c753dcd3b821b443a58d9c0392ecdac379bd56d358355f9347921b8341c972e3298c17d30380ba03030ad782fb81f222f3ac3f92ac7584e296fc96f295b3668291d4eae2819240c27d740212726855e26e0490924e668072249b8ef21394d8b210111c120c535392062e9f51fcacef91f44884e1f139f521efd5a451ec204db1e40478f1de1169e1caa710f1c61030319001d811517dfec13194e5212e4afda10d76d95104f0ba20ea7aed70ea0eb660e7033040defdf1f0db4d4be09c1d96306c1fdb3068f7f4c055d40b30524cb040443ccd7036a2c06034b7d4f0300865902fde7fc0208b0e300d8983f00cf9f65007c54ae0035837b
  | 5, 1 => 0x7c18a72f7bba89477b690bce7aed95b07a9bcf9e79952a227957b42877607d8e7659f05b75ad4dac750747107477ff10732ee80772cca59c72764bc672579c9c6f0007fd6efe0bd46ef1a6646e933b7b6c92b6766ab73f5068be070265d6d8556545c72364ea64446411c1926299a30762531cc86159cd90600683de5fd9e9c25f32447a5e56b7345d18df8a5aeed45d5a0a539159f2b0ab57bccbeb53bf85225152c9f2515079bc4ffaa5d14f29cdb14dbeb28b4b9a74a94b710abb4ae0773548ea7d82480cce9c47ff2420457fa4444563fff344dd82f842ddac9a4274db5341cef6ff40a50ebc3fb122063fa1b4663f01617d3e400e993e04ca573dc19258
  | 5, 2 => 0xc6324e4dc62aa338c50eb80fc50863f4c3c808c7c3158424c23c8c8cc222749dbfa774d5be3be723bc506f0ebb7cd64db9225fb6b87f7408b83d025bb721c3dfb61b1eedb5d4e474b55dfe95b4758f5ab10b664fb0b68054afa7c44faf500badaef31e20ab732be0aa012ffaa9c42effa997b247a905a175a84ab352a7c53cb4a596b292a54295a0a40c430ba12b0dc4a0d3edc5a056bf9d9ddfc25b9d38ad4c9aca663398d58d0998d009bd9827d5f597595bbe96ca69b596b7c18e93fb258a91db119590906a8390865abf90189f1c8d278fcb8cf745428a88da658a2c9e548445674383ac1cfc8321800a80f963947fec79637fa5ccf77e8f0d237c2f47dd
  | 5, 3 => 0xffef6ba5ff36f3e0fe9b1159fe353fe6fcbe428afacfd6ddfa610f79f96e9b1bf95b65b6f9590dbef7e9dc5bf709db77f6616b9ff60cb806f5c72ab4f34b5c66f2fbe334f2f2f485f2f2dc26f28ab457f23f14b1f12a96ebf0a5d6f0eed4b2e3ed1baa99ec23025deb8abd9de9f9caebe7fa26e9e7fa00c7e749a81ee727e803e682e345e61da712e4ca4972e41f6e98e269f306e19d40d9e1528627dfdf59fbdef5a645de6daadfdd02171adaa76a56da320cadd891eb21d870fba8d7c7c4d9d769ce4bd75bc975d0785eedcfd85452ccd8b166cbc8e274c98cef2ec8da7bd9c8d74be8c7c943ecc77cdcc6c6ccf1da
  | 6, 0 => 0xde3c6b80dd920b80dbc8ad60d8980780d6c005c0ceed2df0ce0e7820cb26ec30c9536490c4cfba40bed97cd0b9a8fd50adb14780ad328f40ad0faae0aa8196609dde1750989a6b009447f5108d010fd08cea7750871fc6c0846951a0815a76e0813f2c10809d437077d9260076544d3071d956806fc084b06c1fdb306a0f18c068c446b0649d2be063a1bbd05d820880591e87b0578b830053de0eb049ea066045f910d045dd3cc041ed5b40411e6180399d232033acba0032fa050032c26c102931e600268e32c02458fbc0231ec2701d658cf01d1a7a201cfc98501b0da2c0179c445015e878b00f5e29e00d2cec200c2f1ec009a58ef0083fc0b00668cc1
  | 6, 1 => 0x18fe4e7e18f7901a18a57000181fff1e180f632b17b7d90c17b01df217a4fc3a173201d6172c9edc16f2b71316a6419d1603c07b15c7d8c515bfdec715ad423315231f5a1517dfec14ba439b14b67c2e14800fa21444ffe614390a6913f8877413bd662913a0a4171388ab8e1357029e1300680312f56ad912cfa252128d050e127fcc1a125720661252992811ce2b6711ad9df2116e9047116d304411647fb010e4d0ef10cd113010b0d6d4108d6dfb107d912510583fa810306e6210130d2d0fe266f10fe1a8740f83e01a0f6b3a320f4cb4460f2d224d0f25242b0f1d4f220f1a6ba10ec97f570eb2e30e0eabf9e60e62efad0e38b01a0defdf1f0de9941a
  | 6, 2 => 0x24a018cd247d35e923e266a523df3e7a23cfa15a23b7c92e239759de23844d182378056223210e4522f4695d22e375f822cbf1f52253b8b021e610cf21c625b8215bed4a21442ef421394d8b20f75b5a20f4f61620cce04720b95de6209e212c2093f33b2079e9312028fd9920232cb22012dee11ffca32d1fcdac661fa9db7a1f9d062a1f87832b1f7fcdb01f4400ec1efd5a451eb7d2601e852f501e19118e1e14779f1dbeb5c51d9d3f6a1d9b67cf1d7e276b1d5b138f1d5416331d41fc761d2d54fd1c4fd5821c3e218e1b2e92191abfe6461ab036231a967c5819c2bfe6198ff65619801457197916fb195fc4ba195d11de195bbb351933589d190f85b2
  | 6, 3 => 0x2f7745ae2f3a6ce92e6cbbee2e6976b92e63948d2e5ce8c32e30d4252dd3b0c72d95a6d62d512e302d40990a2d15b2c82d0276a82cd4fb9f2c6fcbe02c1706cb2c0ba61b2c07d9562be61b3c2bdc6d1a2ba593ef2b2d316e2b0ee77d2ae931522ac9c01e2abb28ac2a72682829f975fa29e98c4a29d6dfe129c8a72629b13d062986c81e293ab390293028fc291d7b1629167dba28b8edb7287524372860e3f22857ee9b2841593b28361d3a2822d4a2281185382811473c2771742227651b752761067a274262f9270e321a26e062f026a38d71269a6d5e2686b2d4264d853d262c23dc2624f0ac25be5fb425939c47257d56be254d644325343acb24d092db
  | 6, 4 => 0x3a588f6b3a40e0bb39efcfc439d715a539d5d0ac3958205139424d5239084ce838f2d42038d81a4f3882791f386328d4381b167138167ae63812bc1737e53f8637bb2a42376dbca73738c8fc3731aaf6372947ae36a75b37367d90333665e183363250b435bd609135a90238356243c9354ed70934ff4d9c34ecdbd434cd8b4b348b321434477e94343d7f8c33ba1cc53399ddb33334e2be332e550832a9bdff32931cd8328f0b85323a3099321213ce31fb91e131cb3db9319c0e4f315a4b0830cf848730cbe07c30acd89e3098a7a1308c36d73073fd1f306914e6305a5ddd3058c0653020e8262ff0bbd72fdf1d8d2fd05fd62fbb95322f98a0ac2f7dafa6
  | 6, 5 => 0x454921574509764244fdf95544bc1bd744a77b0d449c87c844920245445a1ada4423555643f18ef843c6392d4310dc7242ea2c6742692cb741d0b38c41ac7d9641676f024158d7a84151da4c4147802a411f39114114ea4140e41ea940afac2a40af2504407f84da4058006540564dd840174a3b3f7dbf8b3f7c844c3f6dc2573f658c073f4d2ac13f0f2d2f3eb295ca3e9d2e6c3e34a48a3e275b273e2197f13e1787fc3e13f52c3d6a6bde3d5525143d0964093d03a79b3cfe4f663c9b23ae3c998df33c9377be3c88317d3c585c8b3c55f1333c1dc3373c0eb80e3c03a8f23b2fc5ef3b2b8c203afe19303ae911df3ae7d0a73ae393553a9a58ff3a784918
  | 6, 6 => 0x4f9097724f6cd6a04ee6f56b4eac93ee4ea3d3374e9b2bc44e87b7754e4335134e24dc4f4d7f81104d7d48da4d54c2514d5425494d4ed8184d4e38404d0522bd4cfc41ec4cf673834ce105324cc978274cb8ee9f4c90df3d4c78dc1e4c4210494c0777b84b9a13a24b3cfb964b367c5a4aee035f4ae88f264ae52d904ade30344a5bf59449d5f35049d4a19249c2f1f649aa6efd4979c31949363034491b744b490a157348e048ae48dc2ce348cbcb90488277b7486b64bf47ba613147a138654775c97b4771761f4760095c46f731e746e501f346d93eaa46d7851d46c276fb46b84c094603484245f6acbe45ecefed45aa191f4568aa13456799e3455665ca
  | 6, 7 => 0x5b8cab0a5abdb0d15aaf9ff45a9fccc95a85f5e55a82c9205a4a35135a3ab9d0598f40cb5951222e59103f3e58c3bd3f58b8db0a589f88a758980891587f0243584542ad57e86c0c57b7e0de57701574575614875722f9d85720956c56d0823d56cf1f1956aaf6ad569dbf21567eff6f56212af65605320655b487765539abf8550abdec54da633554d31b0054c1c6e254b8988e548d40e6546fa0ed5448f6175415a57f53d9e84553639fec5346aa805300a5b052f41fe152e5fe1d52d7247952c2bfe95297bbb55205b3f851d9883e51b6349851b33ae9515120d7511376e151042cd051021f63509e85665078263750222280501631724fbb12c84fa8ae87
  | 6, 8 => 0x66801858665cdd996659dae1664c1a9c6632b3ca65c5644c65acf1296581a1616564cbee6553f43364f44b3164cf164964abbb3b648dba39644cb1436403955063cc1f8063b5c28c63a95cdc6343286f63289ee862d7517862d0bb8b62c92c5362ac4624629186a0627534ba62697a54626026a8624a9f34624a6bf4621b66bf6191bb0f6176eefd615ffae8614757af614436c661313ef8612fbfda61104d2d6093b994604a91e85ff46bb55ff120485fce5da45fb4ab965fa703105f634dc05f32447a5f23304a5f17fec25ee1a3815e3ea4d45dda99f75d9d2f0e5d95c30e5ccd21f85c8091a95c7be4695c6f92b05c4b29b15c2041e55c1890c65bfcaf82
  | 6, 9 => 0x72c15277722597be7206a3bd720601d37202062f71fe82f271cc3ae8715b5fcd715462717152866a713e117a70e8ab1970caec6670be493a7094df4c70924b2e70778bd670744668705b80cb704b95256fbb97076fa29ee66f8e87076f8047b06f6bc4636f145be56ee6533f6ec3c95b6e9c42ba6e67fb316e3f9ba66cd739f56ca642986c6352d66c59e3cf6c204b5c6c0cf96f6c08eb346b9577d26b748c796b6be00d6b324e146ade6b6c6ad318476ad09ef86a937e0a6a5b304c6a5b1790698c7d69695fe4d26941336c692d3cc66886ba73681424566809bfca67cafabc67bdb267679aee0e67961ed3671e27a76710b3c066f9fad266ef3cf966e7f080
  | 6, 10 => 0x7eada4507e9d8cbd7e83b9fe7e685c9b7e598b9a7e37fc557e282b557dc90b447dc42c327da707077da64c047d92c6597d81f04f7d36d36a7cea5cdb7c7b64437c696c817c4da85f7c0129ff7beb928d7b7a46e57b78f9ed7aecbf2a7acce3327a9b833a7a808d847a2ddffc7a205e4e7a13881a79fd4a7279dcfad579baccb27928344578eaae9c78a24aec788e6d497884f44f7872a9277848c61c782a92d077c9458c77c33c61777851a0776f8041776634ae7730f7cf76e3448f76b49a0b7697a14d76921639763d172c761785987601fb9d75f19626759d65f3752b526674fd45bd74fb71a5749da263744921fa73aa2f2d737d9e1e737be103733edaf1
  | 6, 11 => 0x8950959a8921a23c88f8e66888a54dd588a00abd8884cad288747dc68847cad2882bd40887c9e39987ba6903878245b7875f26c0875c9fc48759805b8719c605870e083b86ee53f286669efe864adbad863550b885d58be585bfb1f985a6dfa2859f625c85972e5d8587a68e84f91ec584d4a58184c50b8584bd147584a4658f8478f1b3846abfbb8459391a8427d92283cd53da83bd106a8398f88d833ea177833ccb0882e564858285f21b82435bd381ebdfc581e036f7818f83b5818c4e238186da21817c8ffe8157277a81348e9c8115ff0681029ce380bfad44808bda1d802683fb7f8d50a47f8ce1837f4005a57f3be11a7f25be987f189e0e7ee97d90
  | 6, 12 => 0x949861fc94649efa94627244945f04c8945ed84393b5a37793ac14f393abbc85938e4bc9938889679387f313933cded8930eec5892e3794a92e11d1f92c49f5a923b4d4391c45f6691a67efe919859b69183b672917fece4915639819144d80e91434a08913376dd91219e1690a79bbb9093fc12906b762e90571a8c904b76be9044dd878fd0bd4d8fc3eaba8f867e048f4780bc8ef934e88ebfe1518e412cf98e03bf888dd4abe98dcdae0c8dc9aa2c8db6df418d5331338d37ced38c847e8c8c22ca0a8c1fe6898bcca44d8bcc62f88b4e68da8b1bebc08af03ffe8ae92c2b8ad473e48a71e7b58a5821538a07665b89bdc50d89b7e9ab899ab1318965880f
  | 6, 13 => 0xa05598a7a04e9b4ba04b6c789ffcfb109f90bdbe9f6e240c9f5933989f4cdf489efa81329ee8db649eb5cfe19eaee4659e87c1369e7a808a9e687bc49e2917319dfb0e8b9dd25b2f9d717e7a9d07c8ca9ce920829cdeb6199cd3274e9ccb56669c79a0d59c64f7779c3e1d799c2f7d309bbd4d489bbafde49b6f75cd9b41a0529b3834b99b1a84369a9475c89a2c86ee9a0a351c99f75bf799be2ee299b5081e9955506a9941429c993d5a9198fb09d698f8281698465a7d9758a7fa972b49bc96ea78a596da11df96b7eb41969ade589610d474960467d69601fc7395efeff19594b111957a51329569885d9547e34b94f42ed794e8850394c6b6f094c11a0a
  | 6, 14 => 0xab0abcb2aad92bafaacf6b57aabbbd70aa9e0b5faa08b27ea9f65c2ca9f38682a99e78cfa994c2b6a98abeeca93f0c6fa9115877a9112103a8d97d79a8bdde0aa8b72938a8b44da7a8860ce2a7ff474ca7d4876fa7af5e17a7876473a780d10ba76714d6a76625afa74832bda7352ac6a71550b8a70a29ada6fe2c77a6fa02a4a6d91a4fa69c0578a696d19ca6728a7aa6411feca6402e78a5f068aaa5860be7a52d92a2a475bc7ba4234eb8a413ad02a352d74ba30fd076a2c3da9ca2c27d31a2875fbea2822732a258083ca252df2ba210f606a20d00a8a1f9219fa1d60dc3a1a0e4a1a1550e8fa137312ea107b81fa088327ba07a0ca7a074ef02a067309a
  | 6, 15 => 0xb53933beb52bf568b4de47eeb4a9ac4fb4a11db5b4967f01b47a33c7b4255024b41fb7deb4124c57b3efb153b3cd69dab3487eb5b31d9618b3082e40b2f9fbd7b2e55436b2cad819b27834beb23e9c82b20295ffb1acf4cfb1a2d3e1b190acfcb18b9d34b179608bb165e7a0b0cefa4ab0c28d96b09f589bb094842fb075012cb04bb348b04949e8b043c4f8b042d1b4b01037e0aff18c23ae864223ae761a3eae2ec3cbae2d2d01ae1a46bfade3b66aadd15b64adc40645adb5adc4ad98754aad80c69aad5e3b4dad224d01acf202e9acc45963acb904a5ac37cd3bac0ec2d1abf5954babda2062abcfc589ab954ab2ab857787ab759d1dab6263abab49523a
  | 6, 16 => 0xc05073f3c0365962c003e921bfd040cabf8cf89ebf3f03b7bf176b9dbea96116bea02e3bbe4b7f02be33f1f2be287505be251f1ebe1a6529be082568bde87088bdd1f6bdbd84ffc2bd531483bd41608fbd3b65d3bd1e8435bcf785dabca2df68bc8706b1bc82cd3abc61c022bc526b07bb77577ebb330b29bb2cd60fbb1e73e5bb1d02e4bae11e44baca3eaaba7213bfba3f65f1b9e5d7d3b9e573e4b9e46027b99766f6b93bdf8eb939f0c4b9287050b8d98466b8c2e8eab84e8d88b7fb9545b7ed4b8fb7cc6bbeb7a9809eb7a8c8b1b7a2c903b78887c6b74203acb709cdf7b6b4a1ddb62a24beb62a1246b5dd9537b5a724e5b587f407b57c3a49b57af67c
  | 6, 17 => 0xcb674dedcb5c7530ca9bbd7dca6bfb37ca57ec73ca3df291ca30b0e2ca0f04f8c9dda500c9dcccb0c9cfd946c9ba607ec8fd91fbc8f46d55c8e55ee7c8d6c0e0c8aeb713c861adecc82cadc6c8214645c7fde1eac7f0881dc7af3e81c6f8458ac6ef3d96c6afe9e5c69b0de9c66e8666c6522c07c61c3308c606effbc5e4b17fc5e36a4fc5de68a4c5cbebe2c5938cacc57a8edcc56ca22bc4f8b4ddc4573584c444b9b7c413ad8fc3c5fb9fc3880913c3141773c2f26ad5c2e17fa7c2d4eaadc292ca17c2268819c20f981bc20ef12ac203743dc1d3980bc1d02f57c1d01f48c183ea12c14a5b8ec135d686c1161de2c0fb0f87c0d0eb67c094a830c07d2ccf
  | 6, 18 => 0xd7884408d775e161d70c055fd6e942bbd6c76f17d694bbb3d643a811d62dfe99d61a96fad6169237d6028c9dd5ff7197d4c1f92dd49a26f2d48eede0d459d9bfd4261054d3ca4879d3bb1c89d38a77c7d3621b0ad3011eefd2ce36d3d2b9bc7bd2ad33fed2a19f05d24421bfd1fba9c4d1d895e8d1cf1f7dd1be1376d1773c20d15bff66d15bca1bd123383dd0fec72ed069b8bfd04f4769d04df49dd019e300d0178b08cff0f89bcf6027c4ced6efc8ce1e4839ce18f1c9cdfd96b0cde3143ecdd158b1cdc5dbc4cdc5c0efcdbf8c0bcdb7ea88cdb29d5acd7e04c3cd6f5d7cccefe047cccb3550ccc48a70cc5fb16fcc5a1f5acbec7053cb72cf32cb6d6a53
  | 6, 19 => 0xe4162ea8e3a2a648e381959ce3451700e32f9e38e321e133e3120e08e257233ae24d6482e24d63abe21c3aa4e1fd85c2e1f5804ee19ee6d7e1933521e143845ce116929ee1091038e0fe51e1e0dd8604e07e4a0ce03b2f70dfb2d70adf2a9a28df1ac6fddf0a453fdec2fc49de29729cde1ec6e1ddfb9ed0ddb835e9dd9afd6fdd807afddd2e1100dca9a128dc8c2deedc68c8a8dc404a56dbeb0fa8dbd753a7db70220adb6c606cdb15c103db039208dae18d5dda80909dda5e0d86da0b8be9d9fc28ebd9db5950d9c9a431d9984439d94a0415d91ad608d9022a6ad8af0c8ed891eb21d88dc970d87318dbd801cf71d7ecf578d7b0afd5d7af302cd7a547b1
  | 6, 20 => 0xf054d6b3f0354225efeea7d8efd04255efbc91e9ef990b2bef8d8e3eef37de27ef370ff6ef045642ee1da001ee086729ee00586aedef1a14edd0674eedbc2da0ed559ca8ed1ce0b4ecf0a546ecd78c36ec793d68ec696376ec469e9cec19d6cdebf5631aeba47f2aeb955f74eb813f8beb735b7feb6d7619ead0603ceaadadfeea58f01aea18acbfea0333f7e9f56816e8ee5800e8b6f010e8b1101ce83d2b9ce7ac08c3e788c630e724024ae6f02eeee6c6a498e6bd83fde6a3e1f4e689cb6ce65ca490e632b7aee6013856e5aaba0ee598f35be597b23ee572c578e5662c21e55cd9d3e546899ce4d0671ae4c491f1e49990a6e4995840e431cb3ce42633c4
  | 6, 21 => 0xfbeef878fbdff09cfbbcf22efbb00253fba30bcafb7326b3fb66f1a7fad88e56fac1ce00fab7042cfa876b37fa407ab6fa3b6715fa38f263f9b31e9af8ce71c0f8c7445ff80e7297f7f7cad5f7de6ad3f777e805f72fdda0f72469f7f719df12f70d7b72f6d32e34f6cbef38f6ac6bfff6846db8f6782336f65ee8adf5c72ab4f5bbd78ff58341b2f582fd0ff50128d5f4e4012df4ca832ef48d1ed8f4289207f3dafe7ff3ba14f3f3521ca4f3115bfcf308f2f9f2ef1263f209f6d1f1fc85f7f1d2a76df1a4a29af19d343af18965e0f185ee43f16f0b5cf15b797df14485cff13b4365f12c59a3f118a607f1010551f0d3738cf0c0b67ef0afaa15f0642e4d
  | 6, 22 => 0xffe65423ffcd5bcdffc422c2ffacf1c7ff7c7c7aff7150baff63f199ff62afe9ff5800a2ff482d77ff1950a2fed977edfe94fe9dfe858f6efe46eaa6fe1b79eefe1216f5fe0fd99afe08e54afdff2131fdbaf7a3fd37faa6fd1cb711fcffee83fcf7cf8afceec11bfcd77fedfccb5bb4fc93b9f8fc7258b5fc194883fc187622
  | 7, 0 => 0x1073d4a310645627104edd5f0f1d4f220ee46b7e0eaedc2b0e6bec110e239eb20df434990cfc97570cdc55ab0cb26ec30c9536490c6db15d0c5108db0c1f0e000bbdcae60b9a8fd50b8506bb0ad6e1610ab417a50a4423ee0a37662809559fcd092efea20916179c090f95ba089f33cb0889bb03086460ee07fa652907ca88f70758a4b0072cc772071954df06fc084b06edc883068b8800065f23a305fd5b980580a2f7053de0eb0521868c05165154050d062a04d5ab2904b5c5ac04ab783f04971f27048961b6041f65f1040f9ee5029c6889027df79d024753ff01f8b0d30143c50100fce9f100f5e29e00d2cec200bf5a2e00ab104000a9b6ee00276699
  | 7, 1 => 0x216351582151742e20d876ba20cce04720c46e7420bdcc172061d50f20426ff6203d2ca4203c839220349f492012dee11fe5ed231fd30aa21fcdac661face0891e268b4a1dcdd8041dc4750a1d96888e1d919b581d51ade61c4fd5821c4d369a1babc2941b75ba961abf489a1ab8ea191a8c5d5019a03eb418fbccf418cba8c41872376218195e9a16c8772b16be2ba416a993be16a8496116a6419d1660a9ab161ca384150a66d214ba5037148099ea145efc6a145da40e1426c87513bcccb013b45aae137a88fd1318f67212f56ad912718a3412518a1a11f189ee11cf33d111bc967a1162bb26110e5d161109cf3b10ba07d310a735d6108d6dfb107e9cd9
  | 7, 2 => 0x317830773155c7bc30f9371a30cbe07c30ad98653073fd1f305e65283058c065302f7f702ff722cb2f7ab1342e5ce8c32dd3b0c72da2f9af2d15b2c82cec9af42c7a8afd2c6225072bf829422be3a8ff2b832bec2b60b1d12b5a38e42b3059cf2ae931522addca162ada44522ac462452aac4f872a9081922a70021029a703d029999734293ab39028f9ea3a28d748e828b66c2d28a752cd2844556e280f9e2127f476ae27bd9fd72783a86726e9630d26c4925a269d98d625f1c52f25be5fb42527789824fc49b024de895924d092db2458c7552452cdc42427675d241d4e53241544ca233e2fb222d6281522847708226410042226174d21bd913e216e0155
  | 7, 3 => 0x42d74538422a5d5741d1bbf6417edaa8416bc30e4136a7ba4114ea4140cf7f42405b2760404afab33faa0f863f904bf93f594dd23f3fdaf63f08f0b43e3740d13e325e973e275b273e1787fc3e0563833df6bcbe3dc3e2e03d96b8da3d4cb3413d37f9163c87552c3c12717d3bca0a203bb48dc83b4b41b53b2b78583ae7d0a73aca590b39084ce838ed936338d81a4f38c478a83882791f3800e7bd37f376e33728610b3726a6e336d5afdb3686c9cc361062af35f3c47c35ee7aef35a0434c35847f2a3542839334ee3c503499b06f348b321433cfe40333c0338b33ab47e93399ddb33380075e337bd49d328c7aad3237c454320176c331fb38f831b123d5
  | 7, 4 => 0x513cf906513ad299511376e150ce331750c8629350b4682e507949fc505828d05040efe9500fc61b5004196a4fed32064ec2265e4eaf84f14e0075444d94237d4d5d8cc74cf333df4ce293504cd677234cd50d014cb8ee9f4c8f8b814c7f67984c2c42b44c258fbc4c06b8254bbb63f04a73a3844a4c2d884a3cd3554a3abaf44a1f669f49f6935349f314bd49d7509b49aa6efd49a63be64926913c490ff18948f3301948509f2348476cbe47cd49bb47b89e9c4769b008470a126f46e268c946aad186468a39f045ecefed45dd3277455ae285453eb0fa45315ed04509764244fdf95544f5657844a77b0d443626984421c37643839dd5437ad2c44318d0d4
  | 7, 5 => 0x648dba396424cfef6403955063e804d862ec02f962c48a1a624424396222d9da61e3275261ae9954617cb57a613ba461613564c160f571d2608d6d446059882c6058469f603a407f600317915fa7d13f5f8f9c1d5f634dc05ee98ae25ea5d7675e3d3ec55e099f4d5df407db5d1606c25cf912485c9d32895c909a9e5c64ad2c5c5f41475c5e339a5c49674a5bfcaf825bfab1675acdc93c5ac0007d5a9fccc95a63b2a65a2630c3598f40cb58f343c758c48c98584e7c465795b1c456e5014556b6aa0b56a42bcf566162e955fa5e6455e5e1475597d1b05547b9d854ebfe0954d31b0054b8988e53d9c15753c9293d539eb8de51f3fa1b51940cc75153fc53
  | 7, 6 => 0x7a3f5b7a7a3e34e079a3ccf5793b92217925775678ed8fab78e5caf778247a4177c869c377a4d5ec7733446677161f9976b49a0b75a50a60758f9198754f335c753e177d74cbf73073c9d6b47333f1ae7220167d720dae277202970771c040997189da48717442d67147ddb070caec66709395f4704d82d86fb69bbc6f5bd5f76f2c12466f1dcb1d6eef8cd86e86f1a16e67fb316e1475e36d2c97716d02737b6c6028536c1b06786bfca8066be8ca6a6bd916aa6b528ff76b51130e6a7a24be6a6a39cf6a108697698ccbd569312ed56833eab1672bcafc6710b3c0668268046645b3a565fdd91265ea6b2765cf800f65b1cc9d65440bea64f44b3164de2bae
  | 7, 7 => 0x8d8a8fee8d69d10f8ca504ad8c2ce74c8c2983ba8b5ee6068b5e8acf8af4ea4189fb9d2b89b7e9ab899b077d898ed1d7896d46be88a54dd58861512b884a1a7e87f4901c871e73af871cce6686c24e33868fea9e8654e00086304c0485fce68985a4aeb3856bdd258533794e851cbea0850f19b084b43a9184a986b684941f588438049883cd53da83b40fc983673d738285997581e3a36a81e036f781c9af7b8115ff06804e352d800c08e37ed86a567ec4ae837ebdc4967e6820437e584d187d81f04f7d7db69f7d483bb77ce1ccf97cd795267c70acdb7c4e6ee57c45ad7e7c30160c7c12c6ab7bbdec157ba446cd7b3afd9f7b301d977aee79cd7ae1cc02
  | 7, 8 => 0x9e7a808a9e0905099e0448249ddf81a89dcdfd5f9dc9e95c9d2d330c9cd679fa9cc9eb919cb62c479c172ec79be0d8e19ba29a059b1a84369afd85b69ab8b7ce9a8478e99a2c86ee9a14481b99eeea2499cf20bc99a208f7997ef51b9955506a9949cbf999330d2b992c389698c0fff4983672d6978f8c239716e5d696d76d9f96b7eb4196a2744c95fd810195efeff1957a513295267c5e94f982ed94f95daa94f7acee94f0857b94c9b8e9945f04c893dd017f93d864889387f313932d86a29329d65f9306df0192f17729922d4f2d9224dfdb91a67efe9167163a90ec1f3a904ea41b901a8c90900c538b8fcdd41e8f8d1c798f4780bc8e2d73338dc45a80
  | 7, 9 => 0xb190acfcb17e4e9cb1679528b151fdb6b0d55eebb01eb719b01037e0afa94676aec04cbbae9f33ceae7dab5fade3b66aadbee75dadb7f668adb5adc4acfc9db3acfa5fb3acc109e7ac4a050dabd1ce00abbc5538abadfb45aba19132ab759d1daaca9169aab824efaaa2ac27aa2903a5a9a272cca98c50e3a9578f43a9399454a9219e7ba9050f13a835d4b7a7e72ad3a77d2f0ea6efb4ada6728a7aa66b02e7a5bbe715a547fd17a52eefeda4ce7f55a49b422ba4656b12a45ad57fa34c9010a33b3f73a2c412e4a264a4c8a2421a9da228bd1ea1e0e7dda1537116a13c7f5ea08bd44aa0898188a05598a7a04e9b4b9fa82ea49f58456f9f47bbb29eeb2b10
  | 7, 10 => 0xc532d206c4cc410ec4421c25c40e18f6c3f5a761c3c4d2fec39557abc33703dec32c5e84c3210f03c2746a7cc2605d6dc25502c8c216fef1c200fca8c1c7ad75c18aba8dc11f18b5c0913df2c0804dacc003e921be855e35be713df6bdc03678bdb3e450bd8d1813bd531483bd3b65d3bd27e8bbbd1e4c92bd158983bcd099bebca54e74bc97c672bc434c84bc2d8309bc1b571dbbe6bb7ebbd0007fbb8024b6bb1d02e4baf3eb10ba963ebeba4012e6ba26f742b9fe2550b9cdc7a0b9586fefb8bf053ab7f033fdb7760c77b74b3e38b74203acb6c4d658b6b4a1ddb511a1d5b4fc0d5cb4b799afb43a8cbdb4368c92b3f83c3eb3573cd9b32ec8b4b2f2ee24
  | 7, 11 => 0xd5ca0780d5c7ae39d5bfeeb8d541c232d5067746d4d32304d4a036c4d3c8b82fd37a265ed3460116d29d4c98d27b6f78d1fce127d1f178f1d1be1376d1b47341d194fba2d14559c6d0fa61ccd0bfbff8d04f4769d04b8feecff0f89bcfcea77fcfab6502cf14380ccec24d60ce5e7691ce22c4f4ce1679b9cdffe65ccde3143ecd974070cc42b533cc35c40ccc3398d0cba5222acb54035dcafd6bbdcaf3b50fcaae8294ca9bbd7dca472c2aca3c7572ca33a57dca033ec1c9cfd946c9b9ab2ec927175ac9202378c85a12cdc8261d77c74e1866c74069bcc730abb0c71353fdc5e4b17fc5dfd410c5c1d921c5622e4dc54f379bc54ce7a6c54bd80dc5475b0f
  | 7, 12 => 0xe65e2186e64adac5e5e68811e5c8a6d5e5bf0f32e56514f8e4bbaa12e47e11c5e4716d0fe3b8f07de3451700e334c597e27d7739e26f020fe26bf825e1f513efe1933521e16a1d4de15485dbe1470e65e1077c27e08f6067df1ac6fddf033558deee27ecde5fb41fde5f78ecde00f521ddfaecbadde2ecacddba8595ddb835e9ddb3e078dd807afddd53a166dcccb1b4dcc7593ddcad4c27dcaa4c93dc657821dc2d1153dc07c560dbcd980cdbacb6aadbab524fdb399693dab80af6da86b7b4da1fed82d9c9a431d9a4faf1d9a2ad71d9984439d93dbef1d8e0665fd8d80e0bd8d24cefd8b486f5d8af0c8ed753dabfd70322bed6814e29d62ae13dd6046ff9
  | 7, 13 => 0xf8e49492f8d00aecf7f7cad5f7d55f41f799c4cdf78bea83f76d0a1af6a2d07af69b10b1f6782336f672b767f62e76c6f5ef3d0af5bbd78ff50128d5f500897ef4f42780f48b452bf365d986f2efe03bf2bf0bd8f2b3260af2aa8548f2a8d5f2f283dbbcf2764df7f226975ef2184e9af1ca359af127c846f101ad9ef0e60ae7f0cdc61bf0ab56aff050fcfcf002dfd9efea776eef860791ef0811efeecf8610ee4d150fee2bd2d8ee0a67aded80b709ed66da21ed559ca8ec8750edec60ff4aebfb57f7eb813f8beae4bbcbeaddbe6fea18acbfe9e711a8e9bd5441e920290ee909a3aee8f85e2ae8e3d4aae8937318e86fb3aee6cbbc2ce6c6a498e6a3e1f4
  | 7, 14 => 0xfffb26d5ffd2a1d6ffbd0a64ff9b4bc7ff7b92f2ff63f199ff482d77fe6ceccffda0718afd53b015fcf7cf8afcd77fedfc3620f5fbdf5e92fbd1083dfbb216adfb75c936fb643083fb579f69fa9f5b04fa8d6fedfa42ca62fa0265aef9bc3353f978b0ddf91bc0fb
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410eb01037e0adbee75dabd1ce00aab824efa93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804e352d75a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe0954b8988e455ae285437ad2c4416bc30e3e1787fc348b321433cfe403317830772ff722cb2b3059cf28b66c2d20c46e741c4fd582108d6dfb106456270cb26ec3089f33cb
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000cccccccc00000000aaaaaaaa00000000555555550000000033333333000000000f0f0f0f0000000000ff00ff000000000000ffff
  | 0, 1 => 0xffffffffff000000ff000000ff00000000ffffffff00000000ffffff0000000000fffff0f000000000ffff000000000000fff0fff000000000ff00ff00
  | 0, 2 => 0xaaaaaaaaaaaa0000aaaa0000aaaa000055555555555500005555000055550000333333333333000033330000333300000f0fffffffff00000f0f00000f0f
  | 0, 3 => 0xffff0000cccc0000ffff0000aaaa0000ffff000000000000fff00000fff00000ff000000ff000000f0f00000f0f00000cccccccccccc0000cccc0000cccc
  | 0, 4 => 0xf000f000f000f0000ffffffffffff0000ffffffff00000000ffff5555ffff0000ffff3333ffff0000ffff00ffffff0000ffff0000ffff0000ffff0000ff00
  | 0, 5 => 0xcc00cc00cc00cc00aa00aa00aa00aa00550055005500550033003300330033000fffff000fffff000f0f0fffffffff000f0f0f000f0f0f000f000fffffffff
  | 0, 6 => 0xff00ff00ff000000ff00ff00cc00cc00ff00ff00aa00aa00ff00ff0000000000ff00f000ff00f000ff000000ff000000f0f0f000f0f0f000f000f000f000f0
  | 0, 7 => 0xffff0000ffff0000ff0fff00ff0fff00ff00ffffffffff00ff00ffff00ff0000ff00ff55ff55ff00ff00ff33ff33ff00ff00ff00ffffff00ff00ff00ff00ff
  | 0, 8 => 0xf0000000f0000000c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a050505050f0f0f0f0505050505050505030303030f0f0f0f030303030303030300ffffff00ffffff
  | 0, 9 => 0xf0f0f0f0f0f00000f0f0f0f0f000f000f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f000000000f0f0f000f0f0f000f0f00000f0f00000f000f000f000f00
  | 0, 10 => 0xf0f0fff0f0f0fff0f0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0f5f5f5f5f0f0f0f0f3f3f3f3f0f0f0f0f0fff0fff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f
  | 0, 11 => 0x22222222222222221111111155555555111111113333333311111111111111110fff0fff0fff0fff0ff00ff00ff00ff00f0fffff0f0fffff0f0ff0f00f0ff0f0
  | 0, 12 => 0x333330303333303033330000333300003330333033303330332233223322332233003300330033003232323232323232303030303030303022222222aaaaaaaa
  | 0, 13 => 0x3333333333ff33ff333333333333ffff333333333333333333333333333300003333333333003300333333332222222233333333000000003333330033333300
  | 0, 14 => 0x333f333f333f333f3333ffff3333ffff3333cccc3333cccc33333f3f33333f3f333333ff333333ff33333333ffffffff33333333cccccccc3333333377777777
  | 0, 15 => 0x44444444cccccccc44444444444444443f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c373737373737373733ff33ff33ff33ff33cc33cc33cc33cc3377337733773377
  | 1, 0 => 0x55555500555555005555505055555050555500005555000055505550555055505544554455445544550055005500550054545454545454545050505050505050
  | 1, 1 => 0x55555555777777775555555555ff55ff555555555555ffff55555555555555555555555555550000555555555500550055555555444444445555555500000000
  | 1, 2 => 0x5577557755775577555f555f555f555f5555ffff5555ffff5555aaaa5555aaaa55555f5f55555f5f555555ff555555ff55555555ffffffff55555555aaaaaaaa
  | 1, 3 => 0x8080808080808080777777777777777766666666666666665f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a575757575757575755ff55ff55ff55ff55aa55aa55aa55aa
  | 1, 4 => 0xa000a000a000a00099999999999999998888cccc8888cccc8888aaaa8888aaaa8888888888888888888888880000000088880000888800008800880088008800
  | 1, 5 => 0xa8a0a8a0a8a0a8a0a888a888a888a888a800a800a800a800a5a5a5a5a5a5a5a5a0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a000000000a0a00000a0a00000
  | 1, 6 => 0xaa00aa00aa000000aa00aa0088008800aa00aa0000000000aa00a000aa00a000aa000000aa000000a8a8a8a8a8a8a8a8a8a8a8a888888888a8a8a0a0a8a8a0a0
  | 1, 7 => 0xaa88aa00aa88aa00aa80aa80aa80aa80aa55aa55aa55aa55aa22aa22aa22aa22aa0aaa0aaa0aaa0aaa00aaaaaa00aaaaaa00aa00aaaaaaaaaa00aa00aa00aa00
  | 1, 8 => 0xaaa8aaa8aaa8aaa8aaa0aaa0aaa0aaa0aaa0aaa0aa00aa00aaa0aa00aaa0aa00aaa0a0a0aaa0a0a0aa88aa88aa88aa88aa88aa88aa00aa00aa88aa8888888888
  | 1, 9 => 0xaaaaa0a0aaaaa0a0aaaaa0a0aaaa0000aaaaa000aaaaa000aaaa8888aaaa8888aaaa5555aaaa5555aaaa2222aaaa2222aaaa0000aaaa0000aaaa000000000000
  | 1, 10 => 0xaaaaaaaa55555555aaaaaaaa00000000aaaaaaa0aaaaaaa0aaaaaa88aaaaaa88aaaaaa00aaaaaa00aaaaaa00aaaa0000aaaaaa00aa00aa00aaaaa8a8aaaaa8a8
  | 1, 11 => 0xaaaaaaaaaa88aa88aaaaaaaaaa00aa00aaaaaaaaaa000000aaaaaaaaa8a8a8a8aaaaaaaaa0a0a0a0aaaaaaaa88888888aaaaaaaa88880000aaaaaaaa88008800
  | 1, 12 => 0xaaaaaaaaaaffaaffaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0aaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaaaa0aaa0
  | 1, 13 => 0xaabbaabbaabbaabbaaafaaafaaafaaafaaaaffffaaaaffffaaaaeeeeaaaaeeeeaaaaafafaaaaafafaaaaaaffaaaaaaffaaaaaaaaffffffffaaaaaaaabbbbbbbb
  | 1, 14 => 0xafafafafafafafafafafafafaaaaaaaaababababababababaaffaaffaaffaaffaaffaaffaaaaaaaaaaffaaaaaaffaaaaaafaaafaaafaaafaaaeeaaeeaaeeaaee
  | 1, 15 => 0xc0c0c0c0c0c0c0c0c0c0c0c000000000c0c00000c0c00000c000c000c000c000c000c00000000000bbbbbbbbbbbbbbbbbbbbbbbb33333333bbbbaaaabbbbaaaa
  | 2, 0 => 0xc8c8c8c8c8c8c8c8c8c8c8c888888888c8c8c0c0c8c8c0c0c8c0c8c0c8c0c8c0c888c888c888c888c800c800c800c800c3c3c3c3c3c3c3c3c0c0c0c0cccccccc
  | 2, 1 => 0xcc00cc00cccccccccc00cc00cc00cc00cc00cc00cc000000cc00cc0088008800cc00cc0000000000cc00c000cc00c000cc00c000cc000000cc000000cc000000
  | 2, 2 => 0xcc88cc88cc00cc00cc88cc8888888888cc88cc00cc88cc00cc80cc80cc80cc80cc44cc44cc44cc44cc33cc33cc33cc33cc0ccc0ccc0ccc0ccc00cccccc00cccc
  | 2, 3 => 0xcccc0000cccc0000cccc000000000000ccc8ccc8ccc8ccc8ccc0ccc0ccc0ccc0ccc0ccc0cc00cc00ccc0cc00ccc0cc00ccc0c0c0ccc0c0c0cc88cc88cc88cc88
  | 2, 4 => 0xccccc8c8ccccc8c8ccccc0c0ccccc0c0ccccc0c0cccc0000ccccc000ccccc000ccccc000cccc0000cccc8888cccc8888cccc4444cccc4444cccc3333cccc3333
  | 2, 5 => 0xcccccccc88008800cccccccc33333333cccccccc00000000ccccccc0ccccccc0cccccc88cccccc88cccccc00cccccc00cccccc00cccc0000cccccc00cc00cc00
  | 2, 6 => 0xccccccccccc0ccc0cccccccccc88cc88cccccccccc00cc00cccccccccc000000ccccccccc8c8c8c8ccccccccc0c0c0c0cccccccc88888888cccccccc88880000
  | 2, 7 => 0xccccccccddddddddccccccccccffccffccccccccccccffffcccccccccccccccccccccccccccccc00ccccccccccccc0c0cccccccccccc8888cccccccccccc0000
  | 2, 8 => 0xcceecceecceecceeccddccddccddccddcccfcccfcccfcccfccccffffccccffffcccceeeecccceeeecccccfcfcccccfcfccccccffccccccffccccccccffffffff
  | 2, 9 => 0xddddccccddddcccccfcfcfcfcfcfcfcfcfcfcfcfcccccccccdcdcdcdcdcdcdcdccffccffccffccffccffccffccccccccccffccccccffccccccfcccfcccfcccfc
  | 2, 10 => 0xee00ee00aa00aa00ececececececececececececcccccccceaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaae0e0e0e0e0e0e0e0dddddddddddddddddddddddd55555555
  | 2, 11 => 0xeecceecceecceecceecceecccccccccceecceeccaa00aa00eeaaeeaaeeaaeeaaeeaaeeaacc00cc00eeaaeeaaaaaaaaaaee00ee00ee00ee00ee00ee00cc00cc00
  | 2, 12 => 0xeeeeeeeeaaaaaaaaeeeeeeee88888888eeeeeeee00000000eeeecccceeeecccceeeecccccccccccceeeeaaaaeeeeaaaaeeeeaaaaaaaaaaaaeeee0000eeee0000
  | 2, 13 => 0xf0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f00ff00ff00ff00ff000f000f000f000f000f00000000000f0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeecccccccc
  | 2, 14 => 0xf0f0f000f000f000f0f0f00000000000f0f0e0e0f0f0e0e0f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f00f0ff0f00f0ff0f00000f0f00000f0f0000000000000
  | 2, 15 => 0xf0f0f0f00f0f0f0ff0f0f0f000f000f0f0f0f0f00000f0f0f0f0f0f000000000f0f0f0c0f0f0f0c0f0f0f0a0f0f0f0a0f0f0f000f0f0f000f0f0f000f0f00000
  | 3, 0 => 0xf0f0f0f0c0c00000f0f0f0f0c000c000f0f0f0f0a0a0a0a0f0f0f0f0a0a00000f0f0f0f0a000a000f0f0f0f080808080f0f0f0f050505050f0f0f0f030303030
  | 3, 1 => 0xf0f0f0f0f0f0a0a0f0f0f0f0f0f00000f0f0f0f0f0c0f0c0f0f0f0f0f0a0f0a0f0f0f0f0f000f000f0f0f0f0f0000000f0f0f0f0e0e0e0e0f0f0f0f0c0c0c0c0
  | 3, 2 => 0xf0f0f0f0fafafafaf0f0f0f0f5f5f5f5f0f0f0f0f3f3f3f3f0f0f0f0f0fff0fff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f0f0f0f0c0c0
  | 3, 3 => 0xf3f3f3f3f3f3f3f3f0fff0fff0fff0fff0f0fffff0f0fffff0f0f0fff0f0f0fff0f0f0f0fffffffff0f0f0f0fffff0f0f0f0f0f0fff0fff0f0f0f0f0fcfcfcfc
  | 3, 4 => 0xfafaaaaaaaaaaaaafafa0000fafa0000faf0faf0faf0faf0faf0f0f0faf0f0f0faaafaaafaaafaaafa00fa00fa00fa00f8f8f8f8f8f8f8f8f5f5f5f5f5f5f5f5
  | 3, 5 => 0xfcccfcccfcccfcccfc00fc00fc00fc00fafafafafafafafafafafafaf0f0f0f0fafafafaaaaaaaaafafafafa00000000fafaf0f0fafaf0f0fafaaaaafafaaaaa
  | 3, 6 => 0xfcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcccccfcfcccccfcfcccccccccccccfcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0fcf0cc00cc00fcf0f0f0fcf0f0f0
  | 3, 7 => 0xff00aa00aa00aa00ff0000ffff0000ffff000000ff000000ff00000000000000fefefefefefefefefcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfccccccccc
  | 3, 8 => 0xff00f000ff000000ff00f00000000000ff00ee00ff00ee00ff00ee00cc00cc00ff00ee00aa00aa00ff00cc00ff00cc00ff00cc00cc00cc00ff00aa00ff00aa00
  | 3, 9 => 0xff00ff00aa00aa00ff00ff00aa000000ff00ff0088008800ff00ff0000ff00ffff00ff0000000000ff00fc00ff00fc00ff00fa00ff00fa00ff00f000ff00f000
  | 3, 10 => 0xff00ff00ff00aa00ff00ff00ff000000ff00ff00fc00fc00ff00ff00fa00fa00ff00ff00f000f000ff00ff00ee00ee00ff00ff00cc00cc00ff00ff00cc000000
  | 3, 11 => 0xff00ff0fff00ff0fff00ff00ffffffffff00ff00ff55ff55ff00ff00ff33ff33ff00ff00ff00ffffff00ff00ff00ff00ff00ff00ff00f000ff00ff00ff00cc00
  | 3, 12 => 0xffaa0000ffaa0000ffa0ffa0ffa0ffa0ff88ff88ff88ff88ff55ff55ff55ff55ff33ff33ff33ff33ff0fff0fff0fff0fff0f0f0fff0f0f0fff00ffffff00ffff
  | 3, 13 => 0xffc0ffc0ffc0ffc0ffaaffaaffaaffaaffaaffaaff00ff00ffaaffaaaaaaaaaaffaaffaa00000000ffaaff00ffaaff00ffaaaaaaffaaaaaaffaaaaaaaaaaaaaa
  | 3, 14 => 0xffccffccffccffccffccffccff00ff00ffccffccccccccccffccffcc00000000ffccff00ffccff00ffccccccffccccccffccccccccccccccffcc0000ffcc0000
  | 3, 15 => 0xfff0f0f0ff000000fff0f0f0f0f0f0f0fff0f0f000000000fff0f000fff0f000fff0f00000000000fff00000fff00000fff00000ff000000ffeeffeeffeeffee
  | 4, 0 => 0xfff0fff0fff0fff0fff0fff0ff00ff00fff0fff0f0f0f0f0fff0fff000000000fff0ff00fff0ff00fff0ff00ff00ff00fff0ff0000000000fff0f0f0fff0f0f0
  | 4, 1 => 0xffff00000000ffffffff000000000000fffcfffcfffcfffcfffcfffc00000000fffc0000fffc0000fffafffafffafffafffafffa00000000fffa0000fffa0000
  | 4, 2 => 0xffff0000fafa0000ffff0000f0f00000ffff0000eeee0000ffff0000cccc0000ffff0000cc000000ffff0000aaaa0000ffff0000aa000000ffff000088880000
  | 4, 3 => 0xffff0000ffff3333ffff0000ffff00ffffff0000ffff0000ffff0000fff00000ffff0000ffcc0000ffff0000ffaa0000ffff0000ff000000ffff0000fcfc0000
  | 4, 4 => 0xffff555555555555ffff3333ffff3333ffff333333333333ffff0f0fffff0f0fffff00ffffff00ffffff000fffff000fffff0000ffffffffffff0000ffff5555
  | 4, 5 => 0xffffaaaaffff0000ffffaaaaaaaaaaaaffffaaaa00000000ffffaa00ffffaa00ffffaa00aa00aa00ffffa0a0ffffa0a0ffff8888ffff8888ffff5555ffff5555
  | 4, 6 => 0xffffcccc00000000ffffcc00ffffcc00ffffcc00cc00cc00ffffcc0000000000ffffc0c0ffffc0c0ffffc0c0ffff0000ffffc000ffff0000ffffaaaaffffaaaa
  | 4, 7 => 0xfffff00000000000ffffeeeeffffeeeeffffeeeeccccccccffffeeeeaaaaaaaaffffeeee00000000ffffccccffffccccffffccccffff0000ffffcccccccccccc
  | 4, 8 => 0xfffffafafffffafafffffafa00000000fffff0f0fffff0f0fffff0f0ffff0000fffff0f0f0f0f0f0fffff0f000000000fffff000fffff000fffff000ffff0000
  | 4, 9 => 0xffffffaaffffffaaffffffaa00000000ffffff00ffffff00ffffff00ffff0000ffffff00ff00ff00ffffff0000000000fffffcfcfffffcfcfffffcfc00000000
  | 4, 10 => 0xffffffff0000ffffffffffff00000f0fffffffff000000ffffffffff00000000fffffff0fffffff0fffffff000000000ffffffccffffffccffffffcc00000000
  | 4, 11 => 0xffffffffaa00aa00ffffffffa0a0a0a0ffffffff88888888ffffffff55555555ffffffff33333333ffffffff0f0f0f0fffffffff00ff00ffffffffff000f000f
  | 4, 12 => 0xfffffffff000f000ffffffffeeeeeeeeffffffffccccccccffffffffcccc0000ffffffffcc00cc00ffffffffc0c0c0c0ffffffffaaaaaaaaffffffffaaaa0000
  | 4, 13 => 0xffffffffffccffccffffffffffaaffaaffffffffff00ff00ffffffffff000000fffffffffcfcfcfcfffffffffafafafafffffffff0f0f0f0fffffffff0f00000
  | 4, 14 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffaaaaffffffffffff0000fffffffffff0fff0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x875fd438b84841da5f1694851da5f1674849da5f1684841da649654875cd5f1694875d15f16747edbd4f0e54875cf5f1684
  | 5, 0, 0 => 0x21d7f5c84f0e550024a6f5924f08c50021d72d7c4f0b850023b875da648a35001c85c53c3940d500254875da4f0ac5002546f53c39457500212769924c4d659521d6f5764f0e5600254875da4f09b5002547e93c3945b50021d731924f0e550020e7697c494e5500212769925953c50024276971498e550024a6f592438e55
  | 5, 0, 1 => 0x21d72d7c438e550021d7f5da4f0c350020e7697c4f0ce500254875c5648a3500242721714f0e550023f6f5924f0e55002427e9da4f0e5500254721714f0e55002127697c4f0d650021476992594e550025472171498e5500214745924b4e55001f972d924f0e550021d81192438b850020e759923946d5002547e96c4f0e55
  | 5, 0, 2 => 0x20e759924f0b75002547e9c84f0e550020e7698e4f0e159521d71d7c424e5600254875923947950020e6493c3943950021d7457c4b4e5595235875da5f0e560020e7698e4e0e550021972d924f0e5500254769924f0cb59521d6f592564a360024a6f57c4f0e5500254875da6489d5002548756d4f0e5500254875da648a65
  | 5, 0, 3 => 0x20e759924f0e5500214769924b4da50024a6f5924f0d35002546f5794a8e559521d7697c484e568d21d7697c4f0e560025d875da5f16950021d5f13c2e03d5002545b13c3942b50021d72d7c4f0de50020e769924e0e150024a6f5923946d50020e71d7c4f0e5500254875bf6490e500254875da5d4a3500261875da5f1685
  | 5, 0, 4 => 0x2548753c3945a5002388ba1d7697c5002547f1bd4f0e550021372d924f0e559521d7697c424e560021d74d7c4f0b859521d7697c48ce560021d72d834f0b850021d805924f0b8500254875c4648e55875c77197c4f0e56002545c53c3943e50021172d924f0e5500254769924f09450021d73d854f0d650021972d3c394505
  | 5, 0, 5 => 0x24a6f5924f0e55001da6493c3942550021d74d7c438e559521d6f57c438b860021d80592438e550020e7593c394505002546493c3943f5001d66493c3942650021d72d86438e55002546f9924f0e55002196493c3943d500254769923947550021d5f10e3943d500254875cf6496850022d875cf6493c50021d811c84f0e55
  | 5, 0, 6 => 0x20e71d924f0e55002546f5774f0e55001fd7693c39421500254875cd64969500254875d16496750025487600438b850021d72d3c2e05650024a6f5794f0e55002546f5764f0e55002545e53c394405002147697c4b4e550022b875cb6493c500254769724f0e55002546f5794f0b850022d875da6493150021d76992394715
  | 5, 0, 7 => 0x21d72d7c4f09950024a6f53c394505002546f5784f0e55001bd6493c3940f500254875c36493c5002546f579438e550021d72d8b4d4e550020e75992434e550021d769924f09050020e739924f0e55951fa5b13c3945060021972d8b4f0e550021d7693c3942a50021d7f53c3943850021d745884b4e550021d7357c4f0e55
  | 5, 0, 8 => 0x254849da64968592a1d6f5764f0e5600238839d6648e55002016f5924f0e550020e759924e0e5500235875cb648e550021972d924d4e550025471d704f0e5500212769854f0d650020e7598e4f0e55002546f5794f08c50021d72d0e394565001cb5f13c2e0215002547e96c4f0c650021d7f5da4f0b85951c85c53c394506
  | 5, 0, 9 => 0x254875c1648b850024a801bd4f0e550020e7697c4f0e150021d8116c4f0c6500254721714f0b450021d7f5da4f08c500254721714f0b850020e7697c4e0e5500254875da6496659521d7e56b4f0e560021d72d8b4f0b85001cb5f10e394215002547e56c4f0e550021d7f5da438e55002547e96c4f0b850020e759924f0e15
  | 5, 0, 10 => 0x25472171438e55002546f5794f0d3500254841da649695002547213c3945950021d72d8b438e550021d6493c3943c500214769884b4e550021d769924b8e55002547e96c438e550020f769924f0e550021972d924f0b8500254851da649675002546f5793946d50025487592448e5500254875da404e550021d72d7c438b85
  | 5, 0, 11 => 0x20e759924f0b850021d72d8b4f0de500254875da3947c50021d7f5da464e5500237875d1648e550021d769924f0d750021972d92438e550024a6f5924a8e5500254721714f08c5001fd7e9da4f0e55001cb6493c394225002547e96c470e55002107697c4f0e55002547e96c4f08c50021d8116c4f0b8500242769714f0cf5
  | 5, 0, 12 => 0x8d21d7697c438e56002546f5794f0e559521d71d7c438e560021d72d7c2e06d5002547693c3945850021972d924f0de50021d8116c438e55001f972d7c4f0e550021d73d7c4f0d650021972d924f08c50021d72d7c4388c50020e7fdda4f0e55001bd5e53c3940d50021172d924f0b8500254721714f0cf50021d7f5da3946d5
  | 5, 0, 13 => 0x24a6f5924f0b850020e759924f08c50021d72d7c4d4e550025476992480e550021372d92438e5500254721713946d50022e839d66493c50024d7f5bd4f0e550021972d7c4f0e55875fd719bd4f0e5600254875924f0bd50025471d714f0e55002547e96c3946d50020e75992438e550021d8116c470e550021d72d7c46ce55
  | 5, 0, 14 => 0x2377697c47ce550021d72d7c3947a50021d7f5da4f0e550021d7ad7c4f0b85839cb6f57c4f0e560021d7693c39455500254875924f09850024a6f5764f0e550021972d923946d50025d875da64965500237875da648da50021273d924f0d65002547e992438b850021d72d7c4f0c550024a6493c3944050022d7697c4f0c95
  | 5, 0, 15 => 0x952317697c438e560025472171428e550020e7597c4f0e55001fa5b13c3940d50021d7697f4f0e55002547e56b4f0e550021d7d17c438e5500265875da5f1675875cb71d7c4f0e560021d7fdcb4f0e55002047e96c4f0e550020e741924f0e55
  | 6, 0, 0 => 0x254876007693c30d8009521d769924f0d9600254875da5f11c395a42875da6493c3945070021d7697c4f0e50998009861d769923586d6002547dd92438e50858009521d769924f0c5600254875cf648e51b580095230769923246d600254875d16493c395800875924f0e50e00d60021d779924f0b80358009521d709924f0b860025476992440e50858009521d7699259d0e6
  | 6, 0, 1 => 0x2547e9da6493c23180087604769924f0b8600254875da5f1313958009521d7597c4f0e569521d81d6c4f0e5141c009524b6f5924f0e5600254875da6493c3198009521d769984f0e569524a875bd6493c395c009961d7699259d2d600254875da649682318009521d7699239478600244839da5f13c3958008759252ce50e00d60021d7adda5f13c39580095238875da394506
  | 6, 0, 2 => 0x254875da2e06d141800951fa76992470e5600254915fa7693c3958009521d769924f0f2600254769924f0e5081800951da6492639421600254875da648f93958009521d7697c494e5600254875da6490e2c98009521d769923946a600254875da649163958009521d769924f0f0600254875da5f13c33d8009b61d72d924f0e5600000875cb5f13c2e14009521d7693c384506
  | 6, 0, 3 => 0x254875da6253c3958009521d6493c3d02e600254875d16213c395800951da6b53c2a821600254875da6053c39580095245721714f0e5600254875da649614f1800951da6493c3942160021d769924f0b80358009521d64926394386002548ba1d769921b58009521d769923947a600254875da5f13c3798009521d5f93c39438600254769924f0990858009524d6f5924f0b86
  | 6, 0, 4 => 0x1da66d3c394210358009521d76992410b8600254875cb6490e2318009c60e76992438e5600254875da6493c3bd80095214769923946d60024d929bd6493c3958009521d769922306d6002547699252ce50858009521d715924f0e569521d769925a4a3171c009521d6493c26438600254875fe7693c3958009524d6493c39440600000951fa5b13c3954009521d72d7c4f0b86
  | 6, 0, 5 => 0x2546493c2e0380858009521d769924f8e56002548a1da6493c2158009521d76992438d369521d6f5925653c395c0087609769924f0e5600254875f76490e2e18009521d6b53c2a838600254875da649674c5800951da6493c3941c600254875da444e51418009521d6493c39438600254875de6493c2e1800875ee6493c2e00d600254876075b13c319800875da6493c2080d6
  | 6, 0, 6 => 0x254875d76493c39580000254721714f0e5500254875df6493c395800952247693c39449600254865da4f0e5141800909da6493c39421600254875ea6493c2e180098612769924f0d660021d66d3c394380358009521273d924f0e56002548d9da6491f395800951da5e53c39421600254875da4a8e51418009521d6494b39438600254875cf6493c359a54875c86493c394507
  | 6, 0, 7 => 0x21d77992438e50358009c60e769924f08c60025c875da6493c22180090a1d6493c39438600254875da649262e18009521276992438e5600254875924f0e50cd800952075b13c39421600254875794f0e50e18009521d769924f0a4600254875da648cf1b5800875da72d7c4f0e560021d7697c3946d0358009c62e839da6493c600254845da6493c3958009521d759923946d6
  | 6, 0, 8 => 0x2547e9da5f13c3958009521d769924f0b860025484dda6493c395800875924f0f40e00d600254875da5f1683958009521d769923786d60022d875da5f13c3958009521d799924f0b860021d769924f0e50258007693c394500840d600254769884f0e50858009521d7693539450600254875da6493c3418009521d7699259ca3600254875da60d3c2e18009521d769924a4e56
  | 6, 0, 9 => 0x2547699b4f0e50858009c60e759924f0e560021d7699b4f0b80358009521d769924f0b4600000875cb5f10e3954009521d7699252cb860021d811da6490e395800875da6493c3680d6002548ba12769924f18009521d72d922e06d600254875da648e51c18009521d769924f0eb600254875d14f0e51418008753c394500e00d600254875884f0e50e18009521d769923fcda6
  | 6, 0, 10 => 0x254875da6413c39580095212769924f08c600000865cb6493c3954009522f769924f0c960025485dda6493c39580092a1d769924f0e560021d73d924f0e50358008c1da6493c3240d600254875da5f1674f18009521d769a94f0aa695234875da6490e395c009521d769754f0e5600254875ee6493c2e18009521d765924f0e5600254875da6493c2098009521d769924f0896
  | 6, 0, 11 => 0x254721924f0e50858009521d769924f0f8600242875da6493c2e1800875da648e518c0d60021d7693c3945612d8009521d769924848c600254875da6493c3018009b61d72d3c394506002548759b4f0e50e1800951bd649794f0e5600254875da5e53c2e18009524d6f592438e5600254875da6495c28d8009521d76992520e5600254881da6493c3958009521d7693c318506
  | 6, 0, 12 => 0x254875da6fd924f18009521d81d6c4f0b8600254769924f0f40858009521d769764f0e5600254875924f0e50ed8009521d769925690e600254875da6493c211800875da6493c3a405600254875da6493c3818009521d72d7c438e5600254875da5f0e51b58009521d769924f086600254875da5f13c3398009521d769924f0f3600254875da5f16928d800875da6490e3940d6
  | 6, 0, 13 => 0x254875da63938395800951da4f0e514021600254875da6490c395800875da4f0b81400d600254875da6213c2e18009521d77992438e5600254875da648fa17d8009521972d924f0e5600258875da6493c3958009521d7697c4f0b2600254849da649313958009521d768e51e85060021d811da6493c2318009521d76986438e560024a875da5e53c3958009521d769924c4d66
  | 6, 0, 14 => 0x259875da5f13c3958009761d769924b4e5600254905bd6493c3958009521d7698c4f0e5600254875da2306d1418008ba1d769924f00d60021d811da6491c3958009521d6493c3d038600245876047693c39580095192438e50e021600254849da6493c2a9800951da5f53c3942160021d7699b4f0e501d8009521d76992550a369521d6f57c5ad3c395c009521d769924f0ca6
  | 6, 0, 15 => 0x254875dc6493c3958009521d7699b4f0b8600214769924f0e50358009521d7699239467600254875924f0e50e5800875da6493c2300d600254875c96493c3958009521d769924f0da600254851da648ff3958009521d6494b3d038600254875cb649353958009521d4f0e5140386002547e9da648e51b58009521d8196c4f0e5600254935bd6493c2318009521d769924f05e6
  | 6, 1, 0 => 0x254875da6913c3958009861d769924f0d6600254875d66493c2dd8009521d769774f0e5600254875da648e51898009521d73d924f0e5600254875da649671b58009521d7698e4f0e16002548c1da6493c3258009521d6493c264826002548b5da6493c325800951da4f0e515821600254875da649063958009522c769924f0c9600271839da5f13c3958009521d52ce5140386
  | 6, 1, 1 => 0x254875da6490e395800951924f08c0e021600254875c86493c2e18009521d4f0e515838600254875da648e518d8009521d7dd924388c600254875da648e51b98009521d7699243899600254875da649692818009521d769924f0b669521d745924f0e51b5c009521d78d9239463600254875da5f13c34d800839cb6f5924f0e5600254875da6495228d800875da6491c3940d6
  | 6, 1, 2 => 0x21d7699b438e50358009521d71d7c4f0e5600254875da649143958009521d721924f0b4600221769924f0e50298009521d7699258ce560025476992438b8085800951da4f0e512c2160021d769924f0cf0358009b61d6493c3943d6002548a9da6493c3258009521d769ad438aa60021d769924c4e503580098e1d72d924f0e560021d759924f0e50358009521d76992454e56
  | 6, 1, 3 => 0x25487592438b80e18009521d4f0e512c3860021d769924f0de0358009521d769924988c600254875da649383858009522b875da6493c600254875eb6493c2e1a54875cb6f5924f0e579520e72dbd6493c395c009521d7693c2e050600265875da6492d3958009521d6493c2e0346002548759e4f0e50c18009521d769922c86d60021d831da6493c395800952127697c4f0e56
  | 6, 1, 4 => 0x254875da64969279800875da6493c3942860021d769924f0e503d800952377699247ce5600254875da4f08214180090a1d76992438e5600254875da649433958009521d72d923947a600254875da5e50e3958009521d769ab4f0aa60025f875cb6493c3958009521d7a1da6493c6002548ba1d769924f18009521d7bd92438e5600254875da6213c3698009521d76992558a36
  | 6, 1, 5 => 0x2659521d7699259d800839da6493c39400600254769854f0e5085800876047697c4f0e56002388760e7697c3958009561d769924f0e5600254851da6493c3958009521d7699239413600254875da6493c2318009521d769924f0bf600000839d66493c39540092a1d7693c394506002548e99247ce50e18009521d769784f0e560021d72d924f0b80358009521d7b93c2e0506
  | 6, 1, 6 => 0x24e875da6493c395800875da438e51400d600254875da6210e395800875da66d3c2300d60021d769924b4e500d8009521d76992470e5600254875ec6493c2e1a54876007693c394507002548e5da6491f3958009521d7699252c8c600254875f46490e395800875fd769924f0e56002548b1da6493c2cd8009521d81d6c438e5600254875da4f0b81598009c60e769923946d6
  | 6, 1, 7 => 0x265875da6212d3958009521d769924c4e560021d7697c4f0e50358009521d769794f08c600254875d66493c395a54875f97697c4f0e5700254839d66493c3958009521d76992564a3600254875924f0e50d58009521d7698a4f0e56002547699241ce50858009524d6f57c4f0e5600254875854f0e50e18009120e769924f0e5600254875da648d31b58009521d76992498cf6
  | 6, 1, 8 => 0x254875da66d0e3958009521d4f0f414038600254875c06490e3958009521d73d925a53c600254875da649253958009521d769924f093600254875da69d7c4f18009521c769924f0e5600254875da6d17c3958009521d7693c2e04b6002047e9da6493c3958009521d769924f0cf600242875da6493c231a54875da5f10e3fce570021d7697c4f0e50f58009521d76992578e56
  | 6, 1, 9 => 0x254875da4f0da1418009521d7dd7c438e560021d769925a0e50358009521d769924bcb8600254875da6493c379800951da6493c30821600254875da6493c259800951da6491839421600254876075b13c2318009521d6493c3d0b860025476992510e50618009523a7699247cb869521d72d92438fc395c009521d769964f0e5600254849da648e51b58009521d64907394386
  | 6, 1, 10 => 0x254875cf4f0e51418009521d64918394386002548c1da4f0c91418009421d769924f0e5600254875cb6493c2e18009521d769924f4e5600254875c86490e3958007e9da6493c3940d600254876075b11c39580098e1d7699242ce5600254876035b13c395800952197698b4f0e5600254851da6213c3958009517c4f0e50e02160021d7693c230500358009521d769884f08c6
  | 6, 1, 11 => 0x254875da648e51d18009521d769924f0df600254875da6490e3d18009521d769854f0b8600254875da6493c2f98009523a875d1648e560021d811da648e51b58009521d769874f0e5600254875da6493439580090a1d769924f0cf60021d839da4f0e51598009521d6493c30838600261875da4f0d61418009521d7699228c5c600254875da6493c3498009521d769944f0e56
  | 6, 1, 12 => 0x254801da4f0e5085a54875da6f57c4f0b8700254875da6493c361800951da6e8ff3942160024c839da6493c39580087601769924f0e560021d72d925f13c2e18009521d7690e3945060025486dda6493c3958009521d7699b4f08c60025487592438e50d18009521d7697c498e5600254875da394631418009521d7698b4d4e5600254875da6493c3b9800875da649674f00d6
  | 6, 1, 13 => 0x265875da4b4e51418009521d7699257ca060021d769923946d035800875da74d7c4f0e5600254875da5f13c39580095215769924f0e5600260875da6493c359800875da6496928c0d600265875da648e51c9800951da6491f39412600254875da649072e18009521d7697b4f0e56002548c21d73d924f1800951da6393c39421600254935bd648e51b58009521d7697c4f0996
  | 6, 1, 14 => 0x254769924388c0858009521d775924f0e5600254875da438e51598009522e875da4f05060021d769924f0b203580095241769714f0e5600254875da5f14b395a54875da6496928c9e7002548758e4f0e50e1800951da5f13c2e021600254876004f0e50e18009521d769923fcb2695236875da5f13c395c009521d721924f08c600254875ba3fce50e1800875cb6490e3940d6
  | 6, 1, 15 => 0x254875da649694c5800951923946d0e021600254851da4f0e51418009521d7693c230506002548757c4f0b80e18009521d769924f0f1600254875da6492b3958009b61d72d8b4f0e5600254875da649683958009521d769924f083600254849da6493c3598009521d755924f0e5600254875da649182e18009521d7699240ce5600254875f56490e395800951fa6496c4f0e56
  | 6, 2, 0 => 0x929bd6493c3954009524d6f5924f0d369521d769924f0da1b5c00875da6493c2ac0d600254875da438e512d8009521d721924f0cf600254875da470e514180095244769704f0e56002577697c4f0e50858009521d769924f0cd600254875ee649182e1800951da6493839421600242875da5f13c3958009521d6490e23038695245769714f0e5141c00951fa769924f0e56
  | 6, 2, 1 => 0x254875da4c4e51418009521d769ba3fcb8600269875da4f0e515980095219769924d4e5600254875da4f08c15980095230769924f095600254875d64f0e5141800875da6493c34c0d600254769924f0e507d8009521d6493839438600254875da6e8e51f5800951da62d3c394216002548e1da648e50858009521d7dd923947a600254721925c53c3958009521d7699259d3c6
  | 6, 2, 2 => 0x2548758b4f0e50e180095235875da648e56002548e21d648e50e1800951da6493c38421600261875da6153c3598009521d7694e39446600254875cf6153c3958009521d76992464e5600254875da648991b58009521d7698e4f0b8600254875da4f0cf1418009523d875da648e5600254876007693c2e18009521d769803946d600254875da6953c2a98009521d745925a4e56
  | 6, 2, 3 => 0x254769922e06d085a548da1d72d92438e5700254929bd6493c3958009521d769924f08f600254875da4f0de141800839da5f13c394c9600254875da648e51ad800951da5c53c39410600254875da6b4aa1b58008760672d7c4f0e5600254875cb6490e395800875da6493c3580460020e7697c4f0e50858009521d769923946d600254875da6493c3398009521d769925a4a36
  | 6, 2, 4 => 0x21d72d925f10e3958009521d769924f08b600254875cb4f0b81418009521d76992524e560021d8397c4f0e50e18009521d769924cce5600254875da5f1534f18009521d7693c2304b60021d7699b3946d0358009521d769924e8e56002548c21d769924c58009521d6493c38438600254875da6493c2c9800849da6493c3940d60025481dfa5b13c3958009521d76985438e56
  | 6, 2, 5 => 0x254875c85f13c39580095227875da6493c69521d769924f0e511dc0090a1d769923946d600254875da649382e18009521d6493c39437600254875da6493c2698009521d7693c3944a60026d865cb6493c3958009521d769793946d60021d7f5da6f53c395a54875da6f57c438e5700264839da6493c3958009523a7699247c8c600254875da6353c3958009521d648b81b4386
  | 6, 2, 6 => 0x263875da6492d3958009521d769854f08c600254875da6494f2318009b61d72d924d4e5600254875da648bc1b5800951da6492a39421600254875da62d3c2e18009521d81d6c3946d6002548e21d769922e18009521d7697c4f0f46002547697c438e5085800951bd5c56c4f0e5600254875da6493c2ad8009c60e769924f0e5600267875da5f13c3958009521d745924b4e56
  | 6, 2, 7 => 0x2548757c438e50e1800935bd6493c3940d600254915714f0e50e1a54875fd769bd4f0e5700254875da6c10e3958009820e769924f0e560021d7699b4f0ab035800875da3946d1400d600254875da620e51b58009521d76992438c2600254769bd5e53c3958009521d769924f0c7600254875da6493c34d80098654875da649686002618b61d769924f18008760e7698e4f0e56
  | 6, 2, 8 => 0x254875bd5e53c3958009521d76992394a5600254875c76493c3958009521d7696839450600254769924d4e50858009521d761924f0e5600254875da6490e2bd8009521d7699241c8c600254865924f0e50e18009521d769924f0f6600254769924f0ba0858008760e7697c4f0b8600254875da6494a3958009521d6492a394386002548f21d769924f18009521d648e51e8636
  | 6, 2, 9 => 0x254875da64921395800875f76490e3940d60021d769cb4f0e51598009a5da5f13c394216002547e9da4f0e5141800951da5f13c230216002548fa1d7699228d8009521d769824f0e5600237875da5f13c3958009521d769924f0dd600254875da66ce51b58009521d769794f0d3600254875da61531395800875da5f13c39402600254869da6493c39580095212769924f0e56
  | 6, 2, 10 => 0x2698757c4f0e50e18009521d5f13c23038600254875da6496747d8009521d769674f050600254875924f0b80f58009523a875da648da6002548d9da649083958009521d7698e438e5600254876007690e3958009521d769924608c600254769924f0c9051800951d16493c39421600254875cb6493c3798006493c394380840d600254875924d4e50e1800875cb6493c394016
  | 6, 2, 11 => 0x254769924f0e508d8009521d75992434e5600254875da5f10e2e1800951da6493c31821600254875da649072a9a548ca1d7697c4f0e5700254875da5f13c2c580095245769714f0b8600254875da649423958009521d76992428e5600254876076490e2e180097654875da6496960021d811da6493c3958009523a7699239476600254875ce6493c3958009521d721923946d6
  | 6, 2, 12 => 0x254875da66d3c2ad8009521d72d0e3945060025d875da5f13c3958009523a7697c47ce5600254875da3946d141800951da6493c3b416600254865da6493c2e18009521d7696928c5060026d72d924f0e50858009521d769924f0b760021d76992498e50358009521d769924a8b860021d72d7c4f10e395a548d21d769924f0e579521d801cb6f53c395c009521d769923d06d6
  | 6, 2, 13 => 0x254875d26493c3958009521d6493c3c038600254875da6393c2318009521d801da4f08c60021d769924f0e503580092a1d769924a8e5600254875da4f0b21418009521d769ba3fc8c600254875da6953c29d80096a1d7693c3944b600254769924f0e50ad8009521d6493c3183860021d769924f0990358009524d6f5924f0e5600254875da649473958009521d769844f0e56
  | 6, 2, 14 => 0x254875da6193c3958009661d6493c3943460021d801fd7693c3958009521d7699257ca360021d7699252ce50358009521d6493c3c8386001da6493c2e0210358009521d769a76493c600254875da649352e18009521d769925693c600254875da6d1923958009521d7699239468600254875da6493c3b1800951da648e51e821600271769924f0e5099800875da6b53c2a80d6
  | 6, 2, 15 => 0x254875da6d8ff3958009521d769924f0e7600254875da649463958009521d7dd92438e5600254875923947a0e18009524d6f5794f0e560021d81e045b13c395800951da6488c1b421600269875da5f13c2e18009521d7698b438e5600254875da3946d1598009521d769924f08a600254875da4f0e513d8009521d768ff39441600254875da649103958009521d76992410e56
  | 6, 3, 0 => 0x254875922306d0e18009519252ce50e0216002548ea14769923958009521d7697c41ce560021d7697c4f0e50218009521d76992438e1600271839da4f0e51418009521d7598e4f0e5600254875d36493c2e1800875da5e53c3940d600254875da6e0fe3958009521d7697c554e5600254875d16493c2e1800951924f0e50e02160021d6493c2e0380358009521d80d924f0b86
  | 6, 3, 1 => 0x95228875da5f13c395c00769cb5f13c3942160026d875cb6493c2e18009521d76992534e5600254875da649263958009521d769925a4da60021d81d6c4f0e50358009521d768e51b44b6002548e22e875da6498009521d769924e08c600254875da5f93c39580095200769714f0e560021d769974f0e50358009521d7693c34c50600254849da649694f18008760e7697c438e56
  | 6, 3, 2 => 0x254875da6b53c2718009521d7cd92438e5600254875da6493c26580095208769924f0e5600254875da4f0f61418009521d7697c4f0c2600254875da62d3c2318009521d769804f0e56002548e2147699239580095238875da6488c600254875da5f118395a54875da649674f06d70021d769884f0e50358009521d769834f0e5600254769924f0a40858009521d8196b4f0e56
  | 6, 3, 3 => 0x254875f1769923958009521d759924e0e5600254875da648b81e98009521d769ad4f0aa600254915da4f0e51658009521d6490e3943d69521d839da5f10e395c00875cb5f13c39438600254875da6c8fc3958009521d81d3c3945b600254875da6493c395800952127693c39450600254769924f0e50898009521d7893c3944860022e8760e7697c4f18009521d769925753c6
  | 6, 3, 4 => 0x254875da614e51b580090a1d76992498e560021d7699b4f0e503580099637875da648e560021d839da5f13c2318009524576971438e5600254875da649413958009521d7699252ce5600254875c86490a395800951da6493c2e021600254875ee6493c265a54875da6496928c6d700254889da6493c3958009521d7699244c8c69521d769924f0e5111c00875da5f13c3940a6
  | 6, 3, 5 => 0x254875d66493c38580090a1d769924f0e5600254875da648e51cd8009521d769794f0e560021d811da4f0e5141800929da6493c39421600254875bd6490e2e18009521d769924b4da600254875924f0b80e180095230849da6493c6002547b9924f0b80858009521976992438e5600254769924f0820858009221d769924f0e5600254931bd6493c3958009521e769924f0e56
  | 6, 3, 6 => 0x1da6490e3942103580092a1d6493c39438600254875da65d3c3958009521d769924f0c4600254875da62d3c3798009521d769ab4f0a9600254875924f0820e18009521d769923945d600254875da6493c3458009521d769924f0e2600254899da648e51998009521d6490e394636002548759252cb80e1800875c86493c3940d600254875da6491a3958009521d745924f0da6
  | 6, 3, 7 => 0x21d7693c394500358009521d769884f0e5600254875da5f10e2318009521d745924f0b6600254915da5c53c231800875da72d7c4f0b860025487592520e50e180095214769925a4e5600254769924f0e5079800951da5f0e51b421600254875da6493c2f18009521d7693c3d84b600254845da6493c2e18009521d81d6c4f0e5600254935bd4f0e5141800875da6493c3d00d6
  | 6, 3, 8 => 0x254865da6493c2318009761d769924f0d6600254875da63d3c3958009521d6493c3cc38600254875db6493c395800952007e9da4f0e5600254875d16490e39580087592438e50e00d600254876036490e3958009521d769923086d600254875da6493c2398009521d769924a88c60021d769994f0e50358009521d769924f0b0600254875da649283958009a61d7697c438e56
  | 6, 3, 9 => 0x254875da649534f1800951fa7696c4f0e56002547e5da5f13c3958009521d7699b4f0e5600254875da6490e3198009513c394500e021600265875d16492d3958009521d751924f0e5600254875f7438e51418009521d7697c4e0e560021d819cb6493c395800951924f0f40e02169521d7697c438fb395c009521d74d92438e56002548757c3946d0e180090a1d769714f0e56
  | 6, 3, 10 => 0x254875da4f0e5145800875da72d8b4f0e5600265875da649653958009b61d72d92438e56002548e21d7697c3958009521d7d992438e56001da6493c230210358009521d6493c3943a600254875da6493523180095245769714f0cf600254861da6493c3958009521d72192498e5600254875ca6493c3958009521d76992414e5600254769924f0da085800875da4f0e51580d6
  | 6, 3, 11 => 0x21d7699b5f13c3958009521d6493c36838600254875da638e51b58009521d6490e3942c60025487600768e51b580095214769924b4e5600261769924f0d60858009a61d7697c4f08c60025473d924f0e508580092a1d769924f0b8600242876077693c3958009521d769924f08d600254849da6153c3958009661d5f13c394386002548760076919395a54875da6c57c438e57
  | 6, 3, 12 => 0x21d7693c3944b035800952306493c3243869521d76992438e5125c009521d791924f08260025476992394630858009521d769924f087600254875da6e8ff2c98009521d7694d39450600254875fa5b13c395a549121d7697c438e5700254875da498e514180095214745924f0e5600254875d16493c2318009521d721924f0e560021d6493c230380358009521d7697c4f0e16
  | 6, 3, 13 => 0x254875da6494b3d18008e9da6491f3940d600254875da649373958009521d769994f0e5600254875da4f0e51418009521d769924f0f5600254875da5f0b81b58009521d7699249ce5600254875da4f099141800951da6493c39424600254865da6493c3798009521d769924f0f4600261875924f0d60e1800951da721714f0e560025476992438e5085800875da6490e2e00d6
  | 6, 3, 14 => 0x257769924f0e50758009521d76992470c6600254875da52ce51418009521d769a14f0aa6002547693c2e050085800995da6492d3942160021d72d7c4f0e52e18009521d6490e3943860026d875cb6493c23180095a1d769924f0e5600254875da5f11b3958009521d7697d4f0e560021d769924f0b90358009521d648e518c3860021d769924f0e50458009521d7697a4f0e56
  | 6, 3, 15 => 0x2547699250ce50858009522e769924f0c960026c839da6493c3958009c60e7698e4f0e569521d72d92438ff395e1d839da72d7c4f0e5700254875da6713c39580092a1d769764f0e5600254876025f13c3958009522e769924f02169521d7697c4f0e5199c00875da6693c3940d600254911da5c53c3958009521d721714f0e5600242875c86493c3958009521d769924d4de6
  | 6, 4, 0 => 0x2548ba1d6493c0e18009521d7698b3946d60021d769cb5f10e3958009521d7697c4a8e5600242875da4f0e51418009521d7693c39453600254769924f08c0858009521d7693c39452600254875da4f0e51598009521d769922307a60021d769854f0e50358009521d4f0b814038600252875da6493c3958009961d6492d3943869521d769924f0e5109c009521d769c1648e56
  | 6, 4, 1 => 0x254875924f08c0e1800875da649073940d600254875924f0b82098009521d769924f08160025476992470e50858009521d81dc84f0e5600219769cb6493c3958009521d7693c3944c600254875da6913c2e18009521d73d924f0b8600254875da534e512d800952197697c4f0e5600254875da648e50658009521d76992530e5600254875cd6493c3958009521d769814f08c6
  | 6, 4, 2 => 0x254759924f0e50858009521d6494b23038600254875da6490e2e18009521376992438e5600254875da4f0e512d8009b61d72d924f0de600254875da6493c2c58009521d769924f0d560021d839da5f0e51b58009521d769924f0c3600254875da648b818d8009521d769923946460021d769924f0e5031a54875fa7697c4f0e5700254851924f0e50e18009521d769923846d6
  | 6, 4, 3 => 0x951da649714f0e5125c00875da649183940d6002548e9da6491f3958009521d769923947f60025487dda6493c3958008761972d924f0e5600254769924f0cf0858009521d76992560e560021d815da5f13c395800875de6493c39408600254769924c4e50858007697c4f0e50840d600271839da649383958009521d6491c39438600254875da5f1353958009521d769924f0c16
  | 6, 4, 4 => 0x20e769bd5f13c3958009521d7457c4f0e5600254875cb6493c2658009521d649313943860021d5f13c39438035800875da5f13c3944b69521d72dbd6493c2e1c0092a1d76992438e56002718e20e769923958009961d769924b4b860021d769cb5f13c2318009521d7b992438b8600254875da6492f3958009521d769924388260021d769924f0c20358009521d769924f0b96
  | 6, 4, 5 => 0x25472d924f0b80858009521d7693c39457600254875da6494f3958009521d769924f0176002548e1da6491f3958009521d7dd92438c2600271839da6493c3858009521d769924f0e46002548756c4f0e509d8009521d7699256ce560025f875cb6493c2e18009521d7699a4f0e56951fa769924f0e5141c009521d6493c33c38600254875da5f13c315800951da6493c378216
  | 6, 4, 6 => 0x254875da6493c2b58009521d6494b3942f60026d875cb5f13c395800876047696c4f0e5600254875c84f0e51418009524d801bd4f0e5600254875da6493c38d8009521d769925a0c9600254851da6493c2e18009521d6493c37838600254875da648e51ed8009521d7697c4f0c669521d6f57c5b13c395c009521d73d92430e5600254915da5c4e51b58009521d769854f0e56
  | 6, 4, 7 => 0x21d769924f0e502d80092a1d769924f08c600254875da649073958009521d7693c3d05060020e7697c4f11f395800951da438e514021600254875da648e5195800875da6393c3940d60021d801da4f0e50358009521d76992470b869521d769bd5f13c395e54839da6f57c4f0e5700254865da648e51b5800875da6e8ff3940d600254875da6496828d8009521d76992554e56
  | 6, 4, 8 => 0x254875da649312e1800875da5f13c2e00d600254875da6493f3958009521d785da4f0e5600261875cf6493c359800951fa769924f0c6600254875da6490d3958009521d759924f0b8600254875da6493c2b98009521d7697c3947a69121d769cb5f13c395c009521d7693c3dc45600254875da4f0e51398009521d6490e3d038600254875da6b5072a9800951da6753c3941a6
  | 6, 4, 9 => 0x2548c1da6490e3258009521d769924f0d4600254875924f0b80b58009521d769b04f0e5600269875da5f0e51b58009521d769924f0c2600254875da5f08c1b5a54875da71d7c4f0e5700254875ff7693c3958009521d76992460e560021d769924388c0358009521d76992438da600254875da6495e2e18009521d438e5140386001da648e51b421035800951da5f13c394216
  | 6, 4, 10 => 0x2548757c52ce50e1800951da4f08c14021600254875da6492a34d800875da649383940d600254875da649023958009521d769914f0e5600265875da6492d369800951da649683942169521d6496c4f0e5121c009521d769924f0dc600254875da6493c2498009521d745923946d60021d648e51b4380358009861d76992438d66002548757c4f0e50e18009521d73d92438e56
  | 6, 4, 11 => 0x254875924f0f10e18009521d769a04f08060021d7698b4f0e50358008e21d769923940d600264875da6492d3958009521d6496839438600254875da648c61b58009521d769924f060600254876005b13c395800839da759924f0e5600263875cb6490e3958009521d6493c3943e60021d769bc5f13c3958009521d769924f0af600254875da649393958009521d769b83fce56
  | 6, 4, 12 => 0x254875da6493c2ed8009521d7690e2e050600254875da6393c3958009521d801da4f0e569521d7697c438fc395e54875da6f5925a4a37002547e9924f0e50e18009521d769ba3fce5600000951bd5e53c395400951da649674f021600254851da6493c3698009b61d72d923946d600254781924f0e506d8009521d769924f0e860025480dbd6493c3958009521d4f08c140386
  | 6, 4, 13 => 0x254875da5f13c2e1800951da6496928c21600254875da648e51dd8009523a7691f394506002548759259d3c0e18009521d7693c394296002548ba1d76992439a54875ff7697c4f0e570021d839d66493c3958009a21d7697c4f0e560021d76992400e50358009521d73d924f08c6002548cdda6491f3958009521d76992514e560021d769924f0e1035a54875cb6f592438e57
  | 6, 4, 14 => 0x9524d875bd5f13c395c009521d6496928c38600254875da5f13c209a54875da5f13c39485700254875da648e51b1800951da6493c2c821600261875da649654f18009521476992438e5600254875da6490e2318009521d7699f39461600254875da6496528d8009521d769922306360025472d92438e50858008fe1d769924f0e5600254769923946d085800875da648b81b40d6
  | 6, 4, 15 => 0x254875924f0b20e180095e1d7697c4f0e560021d839cb6493c2e18009521d769924e0e5600254839da6493839580099614769924b4e5600265875da6492d2318009521d769925a0b860021d859da5f13c3958009861d769924c4d6600254875da4f0aa10d80092a1d7697c4f0e5600254875cf649313958009521d769925a4a1600254875923946d0e18009521d7b97c4f0b86
  | 6, 5, 0 => 0x254875da649303958009521d649493943860021d7697c438e50358009521d75992438e560021d76992500e50198009521d769954f0e5600254875da6493c25d800951f9769924f0e560026c875cb6493c395800915da5c53c3940d600254935bd6492a395800951fa769924f0b8600243875da5f13c395a1d811da6493c39450700254875cf6493c2a9a1d839da5f16b4f0e57
  | 6, 5, 1 => 0x254875da649133958009521d769924f0e1600254839da6493c385800951da6493c34c21600254875da6493639580095214769924f08c600254875da64924395800865da6493c3940d60021d769cb5f0e51b58009521d795924f0b8600254875da41ce51418009521d76992438cf600254875da62d3c395800875da6492a3940d6002548e21d769923958009521d769924f0156
  | 6, 5, 2 => 0x254875da648b81b5800875da649353940d60025f875da6493c3598009521d7693c30850600254875da460e514180097e1d769924f0b5600254875924f0e50d98009521d5f13c3d03860021d7699243ce50358009521d769924708c600246875da6493c3958008760e7697c4f0e5600254875ed6493c2e18009c60e6493c39438600254875da649003958009521d76992438de6
  | 6, 5, 3 => 0x24b875cb6493c3958009521d7699246ce5600254875da649511f98009521d769923946f60025476992394a50858009521d769924c48c60021d7697c4f08c03580087604769924f0c6600254875d66493c2318009521d7697c4f0da695240875da5f13c395c009861d769924f09160021d7699b400e50358009521d769a13fce5600254875924f0d30e18009521d72d92438b86
  | 6, 5, 4 => 0x24a875da648e51b58009521d73d7c4f0e5600254875da6493c3a9800952307697c4f0c9600254876007213c3958009521d769925413c600254875da6495c2818009521d7699245ce560021d745924f0e5035a1d839da5f13c3f8e5700254875ee648b81b58009521d7697c418e5600254875da648821b58009524576971498e560025487592528e50e18009521d745923fce56
  | 6, 5, 5 => 0x254875da5f10e395800875da6493c3180d600254875da648f81b580095245769714f0e560021d769984f0e50358009521d7697c3946360025488d924f0e50c98009521d76992444e5600254875da64968369800952126493c39438600254875da6492c395800875cb6f57c4f0e5600254875da6490e3618009521d809924f0e560021d7d1da5f13c3958009861d7697c4f0d66
  | 6, 5, 6 => 0x254875da649312a980097a1d7697c4f0e5600254865da6493c395800929da6f5924f0e560023b875da6493c3958009c60e769924f0b8695236875da5f10e395c0095225875da648e5600254875da4f0e51358009861d769925a0d6600254875da64d3c395800811da6493c39421600254875da4f0bb1418009521d769924a8e569521d76992498e5141c000021d7f5da4f0e55
  | 6, 5, 7 => 0x254875923d06d0e1800875da648e51e80d60021d839cb6490e3958009521d7699243ce5600254875da4388c1418009521d769924f0ba69521d7697c438fe395c0098a1d7697c4f0e5600254875da6493c3998009521d769923286d60021d811924f0e50e1800951da3946d14021690a1d839da5f13c395e54875cb6f57c4f0e5700265875da5f12d39580096e1d76992394696
  | 6, 5, 8 => 0x254875da4f0e515180092a1d769924f0d3600254875da6493b395800951da6493c3b021600254875da66d0039580092a1d6f5924f0e5600254875da5e52a395800951fa76992438e56001da6493c394210358009521d7f5da4f0e5600254875da649353958009521d7693c39431600245909da5c53c3958009521d76992474e56002546f5924f0e50398009522e875da5f13c6
  | 6, 5, 9 => 0x254875da649574f18009521d7693839450600254875e56490e3958009521d769b23fce5600254849da6493c2e18009520b769924f0e5600269875da5f13c395800875da6488c1b40d600254851da5f13c3958009521d7697c4f08c600254841da6493c3958009521d769923686d6002548759251ce50e18009521d6494b438e5600254875d06493c3958009521d3946d140386
  | 7, 0, 0 => 0x25487605769924f0e5700254915da6493c39421700254769924f0e50840d70025c9521d769924f0e57002548ea1d7697c4f0e57002548760e769923946d700254875da5c53c394507002548c21d76992438e5700254875da6493c39456700254875ee769923946d7000009521d745924f0e5600000875924f0e50e00d600254875da6496e4f0e5700254875da6492d438e570021d769924f11f3940d7002619521d769924f08c7
  | 7, 0, 1 => 0x254875da6e9924f0b2700254875da72d924f08c7002619521d769924c4e57000009b61d72d924f0e5600254875da649514f08c7002699521d7697c4f0e579521d769925f13c39450800254875da6493c3945f700254875da4f0e5230507000009521d769924f0c6600254875bd6496c4f0e5700254875da6493c2e0a0799654875da6493c3946d800254875da6e9923946d700254875da6493c230887002549361d7697c4f0e57
  | 7, 0, 2 => 0x2639521d769924f0e57000009521d769923947a6002548c21d769924f08c7002549121d7697c4f0e5700254875da4f0f739450700254875da649674f0e5700254875da6493c4b48c7002619521d769924f0aa700254875924f0e50e02e700254875f7769924f0b8700254876077693c39450700254875da6f5924f0e5700254839da6f5924f0e57002549161d6493c39438700254875924f0e50e00d700254875da6493c3944b7
  | 7, 0, 3 => 0x254875da649854f0e5700254875da6493c47ce5700254839da6493c47ce57000009521d769922306d600254875da64969394a3700254875da4f0e52a85070021d769924f0e50340770026d9521d72d924f0e5700254769924f10e39421700254875da649744f0e5700254875da6490e3947a700000951da6493c39421600000875da6493c2e00d6002718760e769924f0e570025489a1d769923946d700254875da6493c394497
  | 7, 0, 4 => 0x254875da6495c4f0e5700254875da6493c3b4e5700254875da6493c394a77000009521d6494b394386002548ea1d769923946d700254875da6493c39427700254875da6493c394b2700254875924f10e3943870025f9521d769924f0e57002548a61d769924f0e5700254875e9769924f0e570021d769924f0e53580d700254769924f0e50841870021d779da6493c3940d7000009521d6493c39438600254875da709924f0e57
  | 7, 0, 5 => 0x254769925f13c39421700254875da6490e3f0e57002619521d7697c4f0e5700254875da649624f0e5700254875da6493c478e57002719521d76992438e5700000875da72d7c4f0e56002699521d769923946d700254875da5f1694f0e5700254875da5f13c394a970025487612769924f0e57002549361d769923946d79521d769bd6497c4f0e5800254875da4f0e5140467002549161d769924f0b8700254875da6493c2e00d7
  | 7, 0, 6 => 0x254875da6493c39407700254875da72d7c4f0e5700254875da6493c3945b700254875da681924f0e5700254875da6493c438b8700254875da6490e394a07000009521d769924f0b8600254875925f13c39438700254875da6493c394d370021d769ad6493c3940d700254875da649544f0e5700254875da6f1924f0e5700254935da6f5924f0e5700254875da6492d394a370021d769925b13c3940d700254875da6490e420e57
  | 7, 0, 7 => 0x2689521d769924f0e5700254875f776992438e5700254875da5f13c4b4e570000092a1d769924f0e5600254875da6493c394d67002549361d769924f0d3700254875de769924f0e57002548e9da6493c47ce5700254875da6493c394b570021d7b9da6493c3940d7002719521d769924f08c7000009521d7b9924f0b86002549361d6f5924f0e57002729521d769924f0e57000009521d769924f082600254875da6493c394857
  | 7, 0, 8 => 0x254875da6f53c39450700254769924f0e532421700254875e0769924f0e5700000875da6490e3940d600254875da6498e4f0e5700254875da4f0e51404b70025487600769924f0e5700254875ea769924f0e570021d769ba6493c3940d700254875da6e9923fce579521d769bd6493c394a3800254875da649524f0e5700254769924f0e50e0217002548c21d7697c4f0e570021d839da6493c3940d7002659523a875da648e57
  | 7, 0, 9 => 0x2579521d769924f0e5700000951da4f0e514021600254875da6cd924f0e5700254875924f0e532438700254875da6496c4f0e5700254875da4f0e51404970025487616769924f0e5700254875da6497c4f0b870025492a1d769924f0e5700254875924f0e50e02170025494e1d769924f0e5700254769924f0e528c217002719521d759924f0e57002619521d769923946d700254875da649693946d7000009521d7697c3946d6
  | 7, 0, 10 => 0x254875da6ed924f0e57002549161d76992438e5700254875da6490e3940d79521d769924f0e51b450800254875da649674f12d700254875da649564f0e5700254875da6493c394a1700254875da6b5924f0e57000009521d6493c3d038600254875f7769924f08c700254875da6493c41ce5700254875924f0e528c38700254875e3769924f0e570025490e1d769924f0e5700254875da67d924f0e5700254875e6769924f0e57
  | 7, 0, 11 => 0x2548760e769924f0e5700254875da6498b4f0e570026d9521d7698b4f0e57000009861d769924f0d6600254875da6492d3946d7000009521d73d924f0e5600254875da5c56c4f0e570000095230769924f0c9600254875da6493c460e5700254875ee769924f0e5700254875da6e1924f0e5700000875da6493c2300d6000009521d769924f0da600254875da72d923946d7000009521d4f0e514038600254875da4f11f394507
  | 7, 0, 12 => 0x254875da6493c2300d700254875da649594f0e57002659521d769925a4e5700254875da6493c324b87000009521d76992438e5600254875da6e9924f0e570024d875da6493c3940d700254875da6493c488e57000009521d7699239463600254875da6493c2e021700254875e2769924f0e5700254875ef769924f0e5700254875da6493c3947e700254875da6493c2e0387002548c21d769923946d70023a875da6493c3940d7
  | 7, 0, 13 => 0x254875da6493c42ce5700254875cb6f5924f0e5700254875da6e93c3fce57000009521d7693c2e05060026195212769924f0e57000009961d769924b4e5600254875f4769924f0e57002619521d769924f0d6700254875da6e5924f0e5700254876077696c4f0e57002719521d7697c4f0e5700254875da6493c2e0a370021d839da6497c4f0e57002548da1d76992438e57002549161d769924f08c700269875da6493c3940d7
  | 7, 0, 14 => 0x25b9521d769923946d70000095214769924f0e56000009521d769924f08c60025e9521d769924f0e5700254769924f0e51b4217002549161d769924f0cf700254875924f0e50e030700254875da4f0e53585079521d839da6497c4f0e5800254875da6493c39499700254876067697c4f0e5700254875da6493c4c8e57002749521d769924f0e570025489a1d769924f0e5700254769924f0e50841d7000009522e875da6493c6
  | 7, 0, 15 => 0x254875da6493c3948070026d95219769924f0e5700254875924f0e51b438700254875f77697c4f0e57002548ea1d769924f0e57002659521d745924f0e57000009521d76992470e56002629521d769924f0e5700254769924f0e52e021700254875da6497c438e57002659521d769924b4e5700254915da649714f0e5700254875da6493c4388c700254875da6b53c394aa700254875da701924f0e5700254875da6493c3945c7
  | 7, 1, 0 => 0x2719521d769923946d700254875da6493c394007000009521d769924f0cf600261875da6493c3940d7002699521d769924f0e5700254875da5b13c3945070021d769925a53c3940d7000009521d769924c4e5600000875da5f13c3940d600254875da6493c2e0b37000009521d759924f0e5600254875924f0e52e038700254875da721924f0e5700254875da6493c4e0e57002549361d769924f0e5700254875da649444f0e57
  | 7, 1, 1 => 0x2549361d769794f0e5700254875da6493c39416700269875da6497c4f0e5700254875da6497c4f08c7000009521d769924f0de6002549121d769924f0e5700254875eb769924f0e5700254875da685924f0e5700254875f8769924f0e5700254875da6a1924f0e5700254875da6493c39434700254875da6493c39426700254875da6b53c3945070026e9521d769924f0e570026d9521d769924d4e57002548e21d769924f0e57
  | 7, 1, 2 => 0x254875da5f16b4f0e5700265951da6493c3942170021d769cb6493c3940d79521d769925c53c39450800254875da6490e394c97000009521d72d924f0b86002549161d7697c4f0e5700254875ee7693c39450700254875f2769924f0e5700254875da5f13c3940d70026b9521d769924f0e5700254875da6490e3942179521d769924f11f3947689521d769924f0ff39450800254875da6490e39438700254875da6493c3949f7
  | 7, 1, 3 => 0x254875da5f1704f0e5700230875da6493c3940d7000009521d7690e394506002659521d6493c39438700254875ec769924f0e5700254875da649734f0e5700254875da6493c39401700254875da6e93c39450700254875f5769924f0e579521d769924f0e523050800254875e27693c3945070021d769924f12d3940d700254875da6490e394a370025487600769bd4f0e57002548760e7693c39450700254875da6493c2e06d7
  | 7, 1, 4 => 0x254875da6493c4a8e5700254875da6493c3941a700254875da6493c3248c700254875da5f13c438e5700254875924f0e50e0327002619521d769924f0e5700254875da6493c23021700254875da649694f0e5700000875da648e51b40d6000009521d7697c4f0e5600254875da6493c394a9700254875da6493c2303879521d81dda6493c3945080021d769924f0e5034067002548be1d769924f0e5700254875f7769923946d7
  | 7, 1, 5 => 0x254769924f0ff39421700254875da649514f0e57002548ce1d769924f0e5700000951fa769924f0e5600254875da648e51b40d700254875da6c9924f0e570026d9521d6493c394387000009521d7693c23050600254875da5f13c3f8e5700254875da6493c394887000009521d769925a0e56002549321d769924f0e5700254875da6493c3d0e5700254875da6493c28c8c700254875da648e51b46970026d951da6493c394217
  | 7, 1, 6 => 0x2548b21d769924f0e5700254875924f0ff394387002549361d7693c39450700254875da6493c4b4e5700254875da6493c324aa7000009521d7699259d3c600254769925c53c39421700254875da6493c3942f70025487607769924f0c67002548ea1d7699247ce57002548ea1d7693c39450700254875da6493c4d4e57002759521d769924f0e5700254875da72d924f0e57002659521d769924f0b87002549161d769923946d7
  | 7, 1, 7 => 0x9521d769923946d600254875da6496f4f0e57000009521d769925a4a3600254875e4769924f08c70025488e1d6493c39438700254875925c53c39438700254875da6b59241ce5700254769924f0e5230217002699521d7693c39450700254875da6493c39406700254875da6493c2a8a3700254875da699924f0e570021d769cb6497c4f0e57002548c21d769924f0e57002548b61d769924f0e570025a9521d769924f0e57
  | 7, 1, 8 => 0x254875da5f13c394387002547699d6493c39421700254876076493c394387002548fa1d769924f0e5700254875da6490e394b8700254875da6493c394457000009521d769924f0b260026d9521d769924f0b87002548aa1d769924f0e5700254875924f0e523038700271875da6493c3940d700254875da6490e3946d70025481dda6493c3942170025493e1d769924f0e57000009521d72d92438e5600254875da648e51b4637
  | 7, 1, 9 => 0x254875924f0e52a83870021d769925013c3940d700254875da5f13c394a3700254875da649714f0b87000009c60e769924f0e56002659521d769924f0da70025b9521d769924f0e5700254875da5f13c394c9700254875ee76992460e57002619521d769925a53c700254875da6493c3fcb8700254875da5f13c39421700254875da6493c3947a7002548759e6493c39438700254769924f0e52a821700254875da6493c3947d7
  | 7, 1, 10 => 0x254875da6493c230827002659521d76992438e5700254769924f0e5140217002548759252d3c394387002619521d7693c394507002649521d769924f0e57002599521d769924f0e5700254875da6493c2e08c700254875da6496947ce5700254875da5a53c39450700254875da6493c394a27000009521d769924f0d360021d7ddda6493c3940d700254875da6497c3946d79521d769bd6493c39450800254875da6493c2306d7
  | 7, 1, 11 => 0x254875da648e51b438700254875da6bd924f0e57002548a21d769924f08c7002609521d769924f0e5700254875da72d3c39450700254875da6493c394437002669521d769924f0e570026195230875da6493c700254875da6493c420e5700254875924f0e514038700254875da6495f4f0e5700254875da6493c3f0e570000095212769924f0e56002719521d769924f0e57002719520e769924f0e570025487607769924f0b87
  | 7, 1, 12 => 0x87604769924f0e56002548c21d7693c39450700254875da6493c3941b70025a9521d7693c39450700254875da648e53246d700254875da6b1924f0e5700254875da6493c394a0700254875da6492d47ce5700254875da4f12d39450700254875da6493c394c8700254875da648e51b421700245875da6493c3940d700254875da6493c39472700254875da6493c394c2700254875da6493c2e0aa70025487606769924f0e57
  | 7, 1, 13 => 0x254875da6490e3fce5700000875da6493c3940d600254875da4f0e514045700254875da6493c2e050700254875da649644f0e5700254875da695924f0b87000009524d6f5924f0e5600254769bd6493c394217000009521d768e51b450600254875f7769924f0e5700254875da6493c394a8700254875da649404f0e5700254875da648e528c6d70026d9521d76992438e570026595214769924f0e57002659521d769924f08c7
  | 7, 1, 14 => 0x2619521d769854f0e57002549161d76992498e570021d769924f0e503405700254875da64971438e5700254875da6493c39469700254875da6493c3949e79521d769925a53c3946d800254875da5f13c3946d700254875bd6493c39438700221875da6493c3940d7002549261d769924f0e5700254875da6493c3945970021d769924f10e3940d7002548921d769924f0e570025487604769924f0e57002548e21d839da648e57
  | 7, 1, 15 => 0x2548760776992438e5700254875924f11f39438700254769924f0ed39421700254875da6496b4f0e5700254875da6493c3942e7002549161d769924f0e5700254875da6493c3943d700254875da6493c3940d700254875da6490e3948c700000951924f0e50e021600254875da6493c39404700254769924f11f39421700254875f3769924f0e57000009521d7dd92438e5600254875da5f13c394b870026d9521d769924f08c7
  | 7, 2, 0 => 0x254875da6490e394aa7002549161d769714f0e570024590a1d769924f0e57002719521d7693c39450700254875da648fa3946d7000009521d769924f099600254875da6f5924f0b879521d769924f12d3946d800254875da649714f08c700254875da6493c358a3700254875da649704f0e579521d769925b13c3945080021d769925f13c3940d7000009521d76992498e5600254875da6493c358c9700254875da6493c3fc8c7
  | 7, 2, 1 => 0x875da66d3c3940d6002548760d769924f0e570025487619769924f0e57000009521d7699252ce5600000951da6493c2e0216002548861d769924f0e5700254875da6493c394e17002659521d7697c4f0e5700254875da6493c394407002548da1d769924f0e5700254875da6493c438e57000009521d769ad4f0aa60026d9521d769924f0de700254875da6493c394637000009521d769924f0e5600254875da6ad7c4f0e57
  | 7, 2, 2 => 0x25f9521d769924f0b87000009521d769794f0e56002548760776992470e5700254769924f0e5358217002549161d81dda4f0e5700254875da745924f0e570021d769924f0e50e00d7000009521d6493c2e03860025487603769924f0e5700254875da6493c3f8e5700254875da6493c47cb8700265875da6493c4b4e5700254875da648e52e06d700254875da6493c3941870025487607769924f08c700254875da6493c394057
  | 7, 2, 3 => 0x9521d81d6c4f0e5600254781da6493c3942170021d769924f0e528c0d700254875da66d3c3940d7002549461d769924f0e5700254875924f0e535838700254875da648ff394a3700254875f77693c3945070025491e1d769924f0e5700254875da6493c2a88c70021d769924f0e53240d700254875da6493c2e0a7700254875da6490e3945070000090a1d769924f0e560021d769924f0e50840d700254875da74d924f0e57
  | 7, 2, 4 => 0x254875da6b9924f0e5700257951da6493c39421700254875da6493c3942c70025490a1d769924f0e5700254875f0769924f0e5700254769925b13c39421700254875da6493c470e57002548921d7693c3945079521d769924f0e528c9e89521d769925f13c438e5800000875da4f0e51400d6000009521d769884f0e560026d875da72d924f0e5700254875f6769924f0e5700254875da6497c4f0e570026d9521d7697c4f0e57
  | 7, 2, 5 => 0x2547b9da6493c39421700254875da6493c2e0b5700254875ad6493c394387002549161d7693c39450700254875da4f0e51400d700254875da5f1714f0e57000009521d7699b4f0e56002549361d769924a8e5700254875925b13c39438700254875da6493c4c4e5700254875da6493c230507002659521d769923946d700254875da68d924f0e5700254875da5f13c3fce5700254769ad6493c394217002549161d721924f0e57
  | 7, 2, 6 => 0x254769ba6493c394217002639521d76992438e579521d769cb6493c3fce5800254875da6493c394c9700254839da6493c394c97002548760a769924f0e5700254875da6494b394387000009521d721924f0e5600254875da6493c39414700254875da6493c39421700254839da6493c39421700254875da5f13c3948c700254875da6f592438e5700254875da6493c358b8700254875da6494e4f0e5700254875da6493c394387
  | 7, 2, 7 => 0x9521d6490e39438600254875da6496c4f0b8700254875da6491f438e5700254875da4f10e39450700254875ba6493c39438700254875da6493c394c67000009521d7693c39450600254875e7769924f0e570026d9521d769923946d70025c9521d769924f08c7002548760e6493c394387000009521d769924f0f4600254875da6493c394a3700254876077697c4f0e5700000951da6490e39421600254875ee6493c394387
  | 7, 2, 8 => 0x254875ee769924f0b8700254875da6496a4f0e570021d769924f0e52e00d700254875da6a5924f0e5700000951da6493c23021600254875da649713946d7000009521d7693c3945660021d769924f0e51b40d70025481dfa769924f0e5700254875da6495c438e5700254875da648ff3946d7002679521d769924f0e5700254875da6b5924f0b8700254875da5f13c394aa700254875da6f5924f08c79521d769925b13c3945b8
  | 7, 2, 9 => 0x254935da6493c39421700254875da6e9924f0b8700254769925113c39421700254875da6493c394b370026c9521d769924f0e57002719521d7698e4f0e5700254875da5f13c39450700254875da6d5924f0e57000009521d6493c23038600254875da6493c47c8c7002548e9da6493c394217002548760e769924f0b879521d769924f0ff3947d800254875da648e52306d700254875da649684f0e5700254875e4769924f0e57
  | 7, 2, 10 => 0x21d769924f0e503408700254875da6493c3e8e5700254875da6493c394307002549361d6493c394387000009523a7699247ce5600269951da6493c394217002548ea1d6493c394387002548de1d769924f0e5700254875da6493c3940e70025487607769923946d7000009521d76992438b86000009521d7693c3944b600254875da6493c39402700254875da6493c394cc700254875f7769924f0c2700254769bd649714f0e57
  | 7, 2, 11 => 0x254875cb6493c438e5700254875da6493c3946d700254875da649694f0a3700265875da6493c3940d700254875da648e51b461700254875da648e51b466700254875da6493c3d0387002659521d769923fce5700254875da648e52a86d700254769924f0e508416700254875da5f13c394567002699521d6493c39438700254875da649694f0c97002548e61d769924f0e5700254875da6493c3941d700254875da6490e394d67
  | 7, 2, 12 => 0x254875da689924f0e5700254875da73d924f0e5700254875da4f0e532450700254875da681924f08c70025d9521d769924f0e5700254875da4f0e514021700254875da6493c394b870025492e1d769924f0e57000009521d769854f0e5600254875da5393c39450700254875da4f0e5140387002719521d769924e0e5700254875da6493c2e099700254875924f0e50e03470021d769924f0e93940d70026f9521d769924f0e57
  | 7, 2, 13 => 0x254875da6493c394767002549361d769924f0b87002719521d769924f0e1700254875da6b592438e5700254875da648e51b450700254875da6493c3588c70021d769924f0e50340a700254875ee6493c394b8700254875da6493c394827000009521d7699241ce5600254875da4f0e528c50700254875da6493c230857002548ea1d769924f0b879521d769bd649694f0e5800254875da6f57c4f0e5700254875da6496c438e57
  | 7, 2, 14 => 0x254875da5f13c47ce5700254875da6493c39408700254875ee76992438e570024d92a1d769924f0e57000009521d769924f0c26002548c21d769924f0a37000009521d76992460e5600254769924f0e50841a700254875da649654f0e57002548a21d769924f0e5700261951da6493c394217002548c21d769924f0c97002699521d769924f0b8700254769925a53c3942170026d875da6493c3940d700000951da5f13c394216
  | 7, 2, 15 => 0x254875924f0f439438700254769cb6493c39421700254875da6b5924f08c700254875da6493c39412700254875da6493c3a4e5700254875da6e992438e570026a9521d769924f0e57002659521d769924f0e570021d769924f0ff3940d700254875da6496c4f08c7002619521d6493c394387002548760e76992438e5700254875da6ad924f0e5700254875925a53c394387000009521d5f13c3943869521d769cb6f5924f0e58
  | 7, 3, 0 => 0x2548c1da6493c394217000009521d7698e4f0e5600254875da6f5923946d700254875cb6493c394387000009521d801da4f0e560021d769924f0e52300d700254875da6493c394327002548ba1d839da6493c700254769924f12d39421700254875da6493c394da7000009521d769ba3fce569521d769925c53c39459800254875da648e51b45f70021d81e04769924f0e5700254875da6493c3944870021d769925c53c3940d7
  | 7, 3, 1 => 0x254875da649694f0b87000009521d7697c4f0b8600254875da759924f0e570021d81dda6493c3940d700254875da6493c2307e700254875924f12d39438700254875da6493c39495700254875da6493c3940370025487614769924f0e57002548760e769924f08c700254875da6490e42ce5700261875da6493c394d6700254875924f0e50e02f7002548c1da6493c394c9700254875da6493c3940a700254875ee769924f08c7
  | 7, 3, 2 => 0x9521d648e51b438600254875da6491f3946d700254875da4f0e51b45070021d7699b6493c3940d700254875da6493c3942d7002659521d769884f0e57000009521d769924388c69521d769924f0e528c6d800254875da6b5924f0aa7002619521d769924f0b8700254875da6e9924f08c700254875da6493c394917002548c21d6493c39438700254875da649604f0e570026d9521d769924f0e5700000951da648e51b4216
  | 7, 3, 3 => 0x2699521d76992438e5700254875da6dd924f0e570025488e1d769924f0e57002548ba1d769924f0e5700254875da649714f0e5700254875da72d924f0b8700254875da649794f0e57002549361d76992438e5700254875da6d9924f0e5700254875da4f0e52e0507000009521d769924e0e5600254875da6493c3fce5700254875da6493c394417002548ea1d76992438e570021d769924f0e52a80d700254875da5f13c394d67
  | 7, 3, 4 => 0x2548ea1d769924f08c7000008760e7697c4f0e560021d769924f0e51400d700254875da649884f0e57000009521d769924f0e1600254875da5f16c4f0e57002548c21d769924f0b87002548b21d769924f0b8700254876076496c4f0e5700254875da6493c3948c700254875f76493c438e5700254875da6493c3f4e5700254875da6493c4b4b8700254875da64968394d67000009521d7698b4f0e560000095238875da648e56
  | 7, 3, 5 => 0x254875da6493c394cf700254875da6e17c4f0e57002659521d7693c39450700254875da6493c3949c7002699521d769924f08c700254875da6493c498e57002599521d6493c39438700271951da6493c39421700254875da679924f0e5700254875da6493c3dce57002549361d769924f08c7002549061d769924f0e5700254875da6493c230807000009521d769922e06d60025487607769924f0e5700254875da6b57c4f0e57
  | 7, 3, 6 => 0x9521d769924f0e532495800254875da6493c394de70021d839da72d924f0e5700254875da6493c39461700254875da6493c39466700254875da4f0e5140487002719521d6493c394387002548760e7697c4f0e57002619521d73d924f0e5795245875da6493c39450800254875da6493c394aa7002709521d769924f0e5700254875da648e53586d700254875ee7697c4f0e5700254875da66d924f0e5700254875da675924f0e57
  | 7, 3, 7 => 0x21d769bd6493c3940d700254875da6493c394db70000095219769924f0e5600254875da6493c39446700254875cb6493c394b87002739521d769924f0e5700254875e5769924f0e5700254875da6a9924f0e57002619521d76992438e57000009521d769924a8e5600254769924f0e50841b700254875da6494b4f0e5700254875da64969438e57000009521d7697c438e560000095245769714f0e5600254875da6e97c4f0e57
  | 7, 3, 8 => 0x769924f0e50840d6000009521d769924d4e5600254875da6b5923946d700254875da6493c39410700254875da6c992438e5700254875e3769923946d700254875da67d923946d7002548ea1d76992394a3700254875ed769924f0e5700254875da6493c3945079521d839da72d924f0e580026d9521d7693c39450700254875fa769924f0e5700254875da6496c3946d7002547ddda6493c39421700254875da695924f0e57
  | 7, 3, 9 => 0x254875da6495f4f0b8700254875da6491f3fce5700254875da4f0ff3945079521d769925a53c3945c800254875da649694f08c7000009a61d7697c4f0e56000009521d7697c4f08c6002719521d769924f0b8700254875da72d92438e5700254875f76493c394387
  | 8, 0, 0 => 0x9a654875da6493c395e549361d769924f0e579523a875da6493c395c009521d769924f08c600254875da6490e395a54875da6e9924f0e579521d839da6493c395e54875ee769924f0e579521d769ad6493c395e54875da6496c4f0e579521d769924f0e5359c009521d769924f0b8600254875924f0e50e1a54875da6493c47ce5700254769924f0e5085a54875da6f5924f0e57
  | 8, 0, 1 => 0x9521d769924f0e50e1e54875da6497c4f0e579521d769924f10e395c009521d769924f0e5695245875da6493c395e54875da6493c3940d70021d769924f0e5035a54875f7769924f0e579c654875da6493c395c009521d769923946d695230875da6493c395e54875da6493c4b4e579521d769cb6493c395e619521d769924f0e579521d769925a53c395c009521d7697c4f0e56
  | 8, 0, 2 => 0x9521d769924f0e5141e54875da6493c394aa79521d81dda6493c395e54875da6493c3948c79521d769925c53c395e54875da6493c3fce579b654875da6493c395e659521d769924f0e579521d769924f0e52e1e54875da6493c3946d700254875da4f0e5141a54875da6493c394a379521d769924f0e5325e54875da6493c394217
  | 9, 0, 0 => 0x9521d769924f0e56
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
  | 0, 0 => 0x7c1f780000018c73d00000018daec0000019c9440000001ce3080000000f821000000001f800000000001f
  | 0, 1 => 0x3ffffffc0000fe000000000007ffffc000001fffff0000007ffff8000001fffe00000007fff7c000001ff81f
  | 0, 2 => 0x19b318daec0066cc0001b00e64ce725100399320000400e1c39ce30803870e00002001fc07ffffc007f0000001
  | 0, 3 => 0xffff80007403fffe0001b00ffff80000003fffe0001f00ffc000007c0380fe0001e001e3c631cf40078f00001d
  | 0, 4 => 0xff000000008003fffffffff00ffffffff8003ffff9c95f00ffff9ce37c03fffe007ff00ffff80007c03fffe0001f
  | 0, 5 => 0xf0003c001c833000cc006a033000c8005003c000e000c0ffffff8000fffc7f01fffffff1fc0000087fc0001fffff
  | 0, 6 => 0xff003f801f83fc00fe00720ff003f801a83fc00fe00000ff003f801f83fc0000007e000e03f801f780000fe007c0
  | 0, 7 => 0xffffc0001ffffc7ffe007e1ff003ffffffffc00ffff81fff003fe73f93fc00fe73fe2ff003f801ffffc00fe007e0
  | 0, 8 => 0x3e003c078000c021cc198000c084cc19000f8213306400320003c07000f8210f01c000e003fffffe007ff
  | 0, 9 => 0xff1fc003e083fc7f000f801ff1fc0030087fc7f0003021ff1fc0000003fc7f000f821ff000003e080007f000f801
  | 0, 10 => 0xff1fff83e087fc7f01fffffff1fc07c1f7bfc7f019f965ff1fc01fe38ffc7f000ffe1ff1fc003e0fffc7f000f821
  | 0, 11 => 0xc018318c2080f81039c94403e0409ce3080f810210840ff1fff83ff84007ffe0ffc1ffffff83e0ffff80fe0f83e
  | 0, 12 => 0xfe0039ce3083c0000738c000e1c39ce30833870c7388200e1c01ce00833860e730c200e0039c030830060c636bb
  | 0, 13 => 0xfe1c39cff883f870e738df0fe1c39ce3083f870e738c00fe1c39ce0083f870e630820fe1c38000003f8700738c2
  | 0, 14 => 0xffe1c39ce3883ffffe738df0f1e3c1ce3743fff0e738c30fe1ff9ce3083f870ffffff0fe1c3e31cf43f870fff9c6
  | 0, 15 => 0x30060c631cf4c018318c104ffffc39fe38fc3f80e7c0e33fe7c39fe30bff87fe73fe2f0e1fc1cfc88ff873e739c2
  | 1, 0 => 0x33e640672510cf80339c9443300006725000399339c94430e64c6724100399019c80430e60ce7051003803390144
  | 1, 1 => 0x33e64cffe718cf99339cfe433e64ce7257ccf99339c94433e64ce72500cf99339c80433e64ce30410cf993200000
  | 1, 2 => 0x3fe64fe72713ff99339c96433ffffe7257ccc66cd9c95b33ffcce72514cf99ff9c94433e64cfffffccf9932636bb
  | 1, 3 => 0x30001860ff9f3fff9c63c078f7bc61bffff339f965ccf98ce4c594ff9f339f944ffe67fe73f933399cd9cea4
  | 1, 4 => 0x18006b0fe1c210e79c01e3c0018f70066cc0063bc018300018e70060c000000c0000000188000600000019
  | 1, 5 => 0x1833181a6f0060c06063b00180018006ccc19cc6ce9a00003318daec0000cc6069a00003300000000000060680
  | 1, 6 => 0x198018c000006600000190019800000000000006301a00000018c0030060cc606bbc018330018e70000cc606ba
  | 1, 7 => 0xc0198018d8ec0066c06361b33198c98c56c30660c6309bcc198018c0ec0066cc6301b00198018daec0066006301b
  | 1, 8 => 0xc019b318daec0066cc6369b0019b318c06c0066006369b00003318da6b0066c06363bc019b018c06f0066c000639
  | 1, 9 => 0xcc003318daeb3000cc636a0cc000018daeb3060c0636b9cce64c98da9330060c636a2cc000018da8330000000000
  | 1, 10 => 0xcc19b36725133066cc00000cc19b318daef3066c0636bbcc198018daef306600636a0cc198018c06f3060cc636bb
  | 1, 11 => 0xcc19b318d8ef3066cc6301bcc19b318c0033066cc606bbcc19b3181a6b3066cc00639cc19b30018833066cc00019
  | 1, 12 => 0xcc19b318dfef3066cc636bfcc19b318daef3066cc636bbcc19b318daeb3066cc636b9cc19b318da833066cc6369b
  | 1, 13 => 0xcf19b398dbeffc66cc636bbccffff98daff307efc636bfcc1ff318daef3066fe636bbcc19b37fffff3066cc73efb
  | 1, 14 => 0xff1ff31bfaeffc7fcc636bbcf19f318faeffc66fe637fbff19bf98daeffc66cc637fbcc19bf98dfeff066fc637bb
  | 1, 15 => 0x3c601c700000f000000000000601c000000018001c0000000000033fe7ce73efbcff9f39ce30b3c66cc73efb
  | 2, 0 => 0xc0183c601cf70060f000639c0003c601cf00060f18071dc018306018f40060018001d0f01fc60fc700000f18c73d
  | 2, 1 => 0x1e00631cf40078018c01d001e0063000000780000019001e000000000000018c01c0000006300000000018c000
  | 2, 2 => 0xc01e306300770078c000639c01e006318f40078c18c61d301e0c6304743c780f8c0ddf01e006300f40078f18c01d
  | 2, 3 => 0xf00000631c83c0000000000c01e3c631cf40078f18c71d001e3c6300740078018c71d00003c631c730078c18c63d
  | 2, 4 => 0xf0183c631cf7c000f18c73cf0003c631c83c000018c73cf00000631c83c060c18c739f0060c631c93c3870f8c722
  | 2, 5 => 0xf01e3c000067c078f0738c2f01e3c000003c078f18c73df01e30631cf7c078018c73df01e00631c83c078018c01d
  | 2, 6 => 0xf01e3c631c77c078f18c63df01e3c630077c078f18c000f01e3c601cf7c078f18071cf01e3c0018e7c078f000620
  | 2, 7 => 0xf01e3c673df7c078f18c7fdf01e3c631cffc078f18c73df01e3c631cf7c078f18c73cf01e3c631ce7c078f18c720
  | 2, 8 => 0xfc1e3f631ef7cc78f38c77dff1e3c631cf7c3ffff8c73ff01fbf631cffc07ff18c73df01e3fe31cf7c078f1fffff
  | 2, 9 => 0xf31e3c673df7fc7ff18ff3dff1ffc631cf7cc79f18cf3dff1e3fe31ff7fc78ff8c73dff1e3c631ff7c078ff8c7fd
  | 2, 10 => 0x1f8018c06fc078fdec7bff01e3f631cf73066fde37bfcc19bf18daec0000fde079ef3fe7ce73df7cff9f39c944
  | 2, 11 => 0xf01fbc7bdcffc07ef18c73df01fbc18c06f307ecdef6bfcc1fb3630077307ecc636bb001f807bc07c007e018c01d
  | 2, 12 => 0xfc1fbf18daeff07efc00639fc1fbf000003f078f1ef7bdfc1e3c631cf7f066cdef7bbfc19b318daeff00001ef7a0
  | 2, 13 => 0xe03c7c1c780380cdf069effe0007c00f8038001f001e00e000000000000001f0000fc1fbf7bdefff07efd8c73d
  | 2, 14 => 0xe0007c00780380000000000003f7c1f780000f1f07dc0000337c1f68007f01f07c10000007c1f0000000000000
  | 2, 15 => 0xe03f83e0840380fe007c000e03f8000780380fe0000000e03c7c1f780380cdf07de00e0007c1f78038001f07c0
  | 3, 0 => 0xe03fe01c000380ff8001c00e03f981a680380fe6068000e03f9800680380fe0061800e03fe405100380fe700c2
  | 3, 1 => 0xe03ffc1f680380fff07c000e03ffc1c780380fff069e00e03ffc00780380fff000000e03ff81e780380ff8071c
  | 3, 2 => 0xe03ffcdffc0380fffcfde00e03ffcff780380fff07fe00e03ffc1f7c0380fff07de00e03ffc1f780380fff07dc
  | 3, 3 => 0xfe1fffcff7bff80fff07fe00fffffc1f7c0380fff07de00e03ffffffc0380ffffffe00e03fffff7c0380fffc7ff
  | 3, 4 => 0xcc19b318daef300001f37e000f9bffcdf7c0380fff37deccf9b37cdafc03e601f301fc0f83ffc1ffccf99fffcfde
  | 3, 5 => 0xf0fe3c7f1cfc03f801fc01fccf9bffcdfff33e6fff07deccf9bf98daef33e6fe00000cce03ffcdffb3066cdf37fb
  | 3, 6 => 0xf0fe3f800003c380fffc7fef01e3c7f1ff7c078f18c73df000007f1f8003f8fffc7df00fe3fe300740380fffc7de
  | 3, 7 => 0x198018c06c0000ffff8000000007fe00000000000000fcffbfffdfffc3f8fffc7fff0fe3ffc1f7bc3f8ff8c73d
  | 3, 8 => 0xe0007fe00003800000000001f807fe07c007e018c01d001f8018c06c007801ff81d001e00630074006601ff81b
  | 3, 9 => 0xffc018c06c03ff006300000ffc000006403ff00007e000ffc000000003f801ff81f00f9807fe07c038001ff81e
  | 3, 10 => 0xffc07fe06c03ff01ff80000ffc07f007c03ff01f301f00ffc07c007803ff01ef01f00ffc063007403ff018c000
  | 3, 11 => 0xffc07fe07c03ff01fffff00ffc07fe57c03ff01ff8df00ffc07fe07c03ff01ff81f00ffc07fe07803ff01ff81d
  | 3, 12 => 0xcc00007ffa8003ffcdffe9fc0fff07ff8fccfff33ff95f0fffc3ffe37fffff01ff83fff1fc07fe08403ffffff81f
  | 3, 13 => 0xfffc7ffc7f33ffcdffebfccfff37fe07f33ffcc636bbccfff300000333ff01ffebfcc19b37ffaef3066cc636bb
  | 3, 14 => 0xf0fffc7ffcffc3fff1ff81ff0fffc631cf7c3fff000000f0ffc07ffcffc078f1fff3df01e3c631cf7c00001fff20
  | 3, 15 => 0xe03fffe0000380fff07de00e03f800000038001fffde00e000000000000001fffc00000007fe003f3fffdfffbf
  | 4, 0 => 0xffffffff7c03ffffff81f00fffffc1f7803fffe0000000ffc07fff7c03ff01ff81f00ffc00000000380fffffde
  | 4, 1 => 0xff000000007ffc000000000f0ffffffffffc3fffe00000f000007fff8333fffffffffccffff800003300001fffe0
  | 4, 2 => 0xff00007cdf83fc0001f07c0ff00007bde83fc00018c720ff0000630003fc0000636a0ff000018c003fc000000620
  | 4, 3 => 0xff00007fff8bfc0001fffe0ff00007fff83fc0001fffc0ff00007ffc83fc0001ffea0ff00007fe003fc0001fc7e0
  | 4, 4 => 0xffe64ce72513ff870ffffe2ffe1c39ce30bfc7f01fffe1ff003fffff83fc0001fffe0ff00007ffffffc0001fffe4
  | 4, 5 => 0xff19b37fff83fc66cc636bbff19b3000003fc6601ffffbff198018c06ffc00cdffffaff18307fffe7ff9933fffe4
  | 4, 6 => 0xff1e3c000003fc7801ffffdff1e00630077fc780000000ff003c7ffff3fc00f1fffe0ff00007fff83fc66cdffffb
  | 4, 7 => 0xffe000000003fc7efdfffffff1fbf631cf7fc7efc636bbff1fbf000003fc78f1ffffdff1e3c7fff83fc78f18c73d
  | 4, 8 => 0xfff9bfffffffffe6fe00000ffe03ffffffbff80fffffe0ffe03ffc1f7bff80fe00000ffe0007ffffbff8001fffe0
  | 4, 9 => 0xfffff37fffffffffcc00000ffffc07fffffffff01fffe0ffffc07fe07fffff0000000fffe3ffffffffff8fe00000
  | 4, 10 => 0xffffff80007ffffffe00001ffffff800003fffffe00000fffffffffffffffffe00000fffffc7ffffffffff000000
  | 4, 11 => 0xffffff98c06ffffffe6069affffff8018e7ffffff9c944ffffff9ce30bfffffe0f821ffffff801f83fffffe00020
  | 4, 12 => 0xfffffffc007bffffffef7bfffffffe31cf7ffffff8c720ffffffe30077ffffff8071cffffff98daeffffffe636a0
  | 4, 13 => 0xfffffffffcffffffffffebfffffffffe07fffffffff800ffffffff1ffffffffff37fffffffffc1f7bfffffff07c0
  | 4, 14 => 0xffffffffffffffffffffffefffffffffff7ffffffffffbffffffffff83fffffffffdf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x280820000000a52290000002948a4000000000000000000000000000000502100000000000000000000000
  | 0, 1 => 0x2948a4000000000000000002948a4000000a52290000002948a4000000a52290000002948a4000000a5229
  | 0, 2 => 0x28912948ec00a2440001200420400001001081000004002081000008008204000020000002948a400000000000
  | 0, 3 => 0x6a9500005801aa5400016006a9500005801aa5400016006a9500005801aa5400016004a142948f401285000014
  | 0, 4 => 0x1aa54a523f006a952948fc01aa5400016006a9500005801aa5400016006a9500005801aa5400016
  | 0, 5 => 0x5000280014011000880048011000880050014000a000c0006a95000058000000a5229000000000000000000a5229
  | 0, 6 => 0x55002a8017015400aa005c055002a8017015400aa005c055002a8017015400aa005c0556abf8017595400aa005c0
  | 0, 7 => 0x556abf8017595400aa005c055002aa95fa55400aaa57e955002a8017015400aa005c055002a8017015400aa005c0
  | 0, 8 => 0xaa154003e0868050000d02188110001c0848811000d821220440022000280500078210a014000a00155aafe005d6
  | 0, 9 => 0xaa154003e086a855000f821aa154003e086a855000f821aa154002a002a855000f821aa154003e086a855000f821
  | 0, 10 => 0xaa154003e086a85500afa29aa15402aa822a855000f821aa154003e086a855000f821aa154003e086a855000f821
  | 0, 11 => 0xc21831082080e0102108400380408421000e010210840ff156a83f787fc55aa0fde1aa7fd503e0dea9ff540f837
  | 0, 12 => 0xfa1c394a3083e050a528c00fa1c394a3083a870c528820aa1c114a00836860e520c205a08394030830860ce72ab
  | 0, 13 => 0xfa1c394a3083e870e528c20fa1c394a3083e870e528c20fa1c394a3083e870e528c20fa1c394a3083e870e528c2
  | 0, 14 => 0xfa1c394a3083faf5e528d60fcb5694a3503e870e528c20fa1c394a3083e870ef7aeb0fa1c3bdebac3e870e528c2
  | 0, 15 => 0x30460c6b4cb4c1183108104afb5c397e38e96d20e5d0e32fa5c396a3097e87ae52dc25aa1e914b4087e872e529c2
  | 1, 0 => 0x33c64cc62510cf193318944338448c62500cf19331894432c64c4624108b19111880431c60cc6051047083310144
  | 1, 1 => 0x33c64cc62510cf19331894433c64cc62510cf19331894433c64cc62510cf19331894433c64cc62510cf193318944
  | 1, 2 => 0x37c64ec62710cf19331894433eeddc62558ceb3671895233c64cc62510cf19331894433c64cef6db4cf1933bdb6d
  | 1, 3 => 0x400830281860ff9f3f5a9c63c678f52861aef5d331f96599d30cc5c594ef1d331a94477c66ec637119b199918c84
  | 1, 4 => 0x289138086b0e61c2b5e79c05a342958f700e2c4a563bc018302958e70060c000410c010202958a6006040a5239
  | 1, 5 => 0xc438b3395aef00e2c4e563b8038913948ed98b3cce8e9a4428b3395aed10a2cce069a4428b3101249100088e0688
  | 1, 6 => 0x88399139c8ee20e644e723b88399110804a20e644e723b88110039c8a710e2cce56bbc438b3395aef10e2cce56bb
  | 1, 7 => 0xc839b139d8ef20e6c4e763b993999b9cdee30e64ce72bb88399139c8ee20e644e723b88399139c8ee20e644e723b
  | 1, 8 => 0xcc39b339daef30e6cce76bbcc39b339daef30e6cce76bbcc39b339daef20e6c4e763bc839b139d8ef20e6c4e763b
  | 1, 9 => 0xcc39b339daef30e6cce76bbcc39b339daef3064c8e76b9cc532639dab730c68ce76abcc112239daa730448842480
  | 1, 10 => 0xcc39b310924b30e6cc42492cc39b339daef30e6cce76bbcc39b339daef30e6cce76bbcc39b339daef30e6cce76bb
  | 1, 11 => 0xcc39b339daef30e6cce76bbcc39b339daef30e6cce76bbcc39b3389a6b30e6cce76bbcc39b339daef30e6cce76bb
  | 1, 12 => 0xcc39b339daef30e6cce76bbcc39b339daef30e6cce76bbcc39b339daef30e6cce76bbcc39b339daef30e6cce76bb
  | 1, 13 => 0xcd39b3b9dbef30e6cce76bbcc7bb739daff31eedce76bfcc39b339daef30e6cce76bbcc39b339daef30e6cce76bb
  | 1, 14 => 0xee3df33bfaefb8f7ccefebbce39f339faef74e6eee77fbdd39bbb9dfef74e6eee77fbdd39bbb9dfef70e6ece77bb
  | 1, 15 => 0x504a3c681c714128f100514500028681c20012851a021c004a144000533ee7cef7efbcfb9f394b34b3ee7cef7efb
  | 2, 0 => 0xd05a3c695cf74168f1a573dd05a3c695cf74168f1a573dc05a346958f6016851a523d5a4b7c68bc714128f1a573d
  | 2, 1 => 0xa05e146b48f6817851ad23da05e146b48f6817851ad23da05e14420052817851ad23da05e146b48f6805001ad229
  | 2, 2 => 0xe05e346b58f78178d1ad63de05e346b58f78178d1ad63db05e1c6b4cf695785bad2fda05e146b48f6817851ad23d
  | 2, 3 => 0xf014286b5ca7c050a108500f05e3c6b5cf7c178f1ad73df05e3c6b5cf7c178f1ad73df05e3c6b5cf78178d1ad63d
  | 2, 4 => 0xf05e3c6b5cf7c178f1ad73df05e3c6b5cf7c178f1ad73df05e3c6b5cf7c070e1ad739f0562c6b5cb7c0d2a5ad72b
  | 2, 5 => 0xf05e3c6b5cf7c178f108514f05e3c421453c178f1ad73df05e3c6b5cf7c178f1ad73df05e3c6b5cf7c178f1ad73d
  | 2, 6 => 0xf05e3c6b5cf7c178f1ad73df05e3c6b5cf7c178f1ad73df05e3c6b5cf7c178f1a871cf05e3c6b5cf7c178f1ad73d
  | 2, 7 => 0xf05e3c6b5cf7c178f1ad73df05e3c6b5cf7c178f1ad73df05e3c6b5cf7c178f1ad73df05e3c6b5cf7c178f1ad73d
  | 2, 8 => 0xf45e3e6b5ef7c578f3ad77df05e3c6b5cf7c1faf5ad73ff07ebd6b5cffc178f1ad73df05e3c6b5cf7c178f1ad73d
  | 2, 9 => 0xf3de7cef7df7e97df1aff3dfa5f7c6bfcf7c979f1adf3df55e3eeb5ff7d578fbad7fdf55e3eeb5ff7d578fbad7fd
  | 2, 10 => 0xa87f957bc8ffd1fafded7bff47ebf7b5eff71eefde77bfdc7bbf79defd51aafde079ef3de7cef7df7cf79f318d54
  | 2, 11 => 0xf87fbd7bdcffe1fef5ef73ff87fbd7bdcffb1feddef6bfec7fb77bdaffb1feddef6bfa87f957bc8fea1fe55ef23f
  | 2, 12 => 0xfc7fbf7bdefff1fefdef7bffc7fbf52965bf17cf9ef7bdfc5f3e7bdef7f0f6edef7bbfc3dbb7bdeeff054a9ef7a9
  | 2, 13 => 0x50eabd7c1c7913aaddf069e00ea957c087803aa55f021e00ea95540058020001f0208fc7fbf7bdefff1fefdef7bf
  | 2, 14 => 0x55eabffc1f7957aaff505d655eabffc1f795728fbf07dc55a8bbfc1f695600abf07c855802afc1f215600ab505c0
  | 2, 15 => 0x55eabfd557dd57aaff505d655eabfd4175957aaff505d655eabffc1f7957aafff07de55eabffc1f7957aafff07de
  | 3, 0 => 0x55eabffc1f7957aafff07de55eabffc1f7957aafff07de55eabffc1f7957aafff07de55eabfd4175957aaff505d6
  | 3, 1 => 0x55eabffc1f7957aafff07de55eabffc1f7957aafff07de55eabffc1f7957aafff07de55eabffc1f7957aafff07de
  | 3, 2 => 0x55eabffd5ffd57aafff07de55eabffc1f7957aafff07de55eabffc1f7957aafff07de55eabffc1f7957aafff07de
  | 3, 3 => 0x5febfffcbf7957aafff07de55eabffc1f7957aafff07de55eabffd5ffd57aafff57ff55eabffd5ffd57aafff57ff
  | 3, 4 => 0xddb9bbfddfef7644abf77e9ddfbbffddfff77eefff77ffccfbb77ddafe23ee55f723fd5fabffd5ffddfbbfff8fde
  | 3, 5 => 0xf0febd7f5cfe83fa55fd23fddfbbffddfff77eefff27deddfbbffddfff77eeff525d6ddfbbffddfff76e6eff77fb
  | 3, 6 => 0xf5febfd6175bd7fafffd7fff5de3eff5ff7d778fbfd7fdf5942aff5fa7d7fafffd7fff5febfff5fffd7fafffd7ff
  | 3, 7 => 0xaabdd17fe8eeaa5501ffa29aa95407fe8a6aa55015a800fdffbfffdfffd7fafffd7fff5febffe1f7bd7fafffd7ff
  | 3, 8 => 0xaaffd57fe8feabff555a816aaffd57fe8feabff55ffa3faaffd57fe8feab7d51ffa3daadf547fe8f6aaf745ffa3b
  | 3, 9 => 0xaaffd57fe8feabff55ffa3faaffd57fe8feabff555a816aaffd556a05aabff55ffa3faaffd57fe8feabff55ffa3f
  | 3, 10 => 0xaaffd57fe8feabff55ffa3faaffd57fe8feabff55ffa3faaffd57ea87aabff55ffa3faaffd57fe8feabff55ffa3f
  | 3, 11 => 0xaaffd57fe8feabff55ffa3faaffd57fe8feabff55ffa3faaffd57fe8feabff55ffa3faaffd57fe8feabff55ffa3f
  | 3, 12 => 0xee95627ffaa7bbffddffebfeafff57ff8feefff77ffb7fafffd7ffebfeabff55ffa3faa95407fe8a6abff55ffa3f
  | 3, 13 => 0xfafffd7ffcffbbffddffebfeefff77ffaffbbffddffebfeefff756b25bbbffddffebfeebdf37ffaefbaf7cdffebb
  | 3, 14 => 0xfafffd7ffcffebfff5fff3ffafffd7ffcffebfff55ad16fafffd7ffcffeb7df1fff3dfadf7c7ffcf7ea55a1fff29
  | 3, 15 => 0xfffffffffffffffffffafdeffffffd6b75bfffffffffffffffffd6b75bfe55abfffe9ff956affffa7fbfffdfffbf
  | 4, 0 => 0xffffffffffffffffffffffffffffffebf7bffffff5add6fffffffffffffffffffffffffffffd6b75bfffffffffff
  | 4, 1 => 0xff956ad6b703fe55ab5adc0ffffffffffffffffff5add6ff956affffa7fffffffffffffffffd6b75bfe55abfffe9
  | 4, 2 => 0xff956affffa7fe55abfafc8ff956affffa7fe55abfffe9ff956affffa7fe55abfffe9ff956affffa7fe55abfffe9
  | 4, 3 => 0xff956affffa7fe55abfffe9ff956affffa7fe55abfffe9ff956affffa7fe55abfffe9ff956affffa7fe55abfffe9
  | 4, 4 => 0xffd76ed6b713fed7affffebffb5ebd6b70bfe55abfffe9ff956affffa7fe55abfffe9ff956affffa7fe55abfffe9
  | 4, 5 => 0xffbdfbffffeffef7efffffbffbdfbd6b74bfef7efffffbffbdfbffffeffef7efffffbff9d7affffe7ff5dbbfffed
  | 4, 6 => 0xffdf7ed6b753ff7dfbffffdffdf7efffff7ff7dfb5add4ffdf7efffff7ff7dfbffffdffdf7efffff7fef7efffffb
  | 4, 7 => 0xffffffd6b75bffffffffffffffffffffffffffffffffffffffffd6b75bff7dfbffffdffdf7efffff7ff7dfbffffd
  | 4, 8 => 0xffffffffffffffffff5add6ffffffffffffffffffffffffffffffebf7bffffff5add6fffffffffffffffffffffff
  | 4, 9 => 0xffffffffffffffffff5add6fffffffffffffffffffffffffffffffffffffffff5add6ffffffffffffffffff5add6
  | 4, 10 => 0xffffffd6b75bffffff5add6ffffffd6b75bffffff5add6ffffffffffffffffff5add6ffffffffffffffffff5add6
  | 4, 11 => 0xfffffffffffffffffffafdeffffffffffffffffff5add6ffffffd6b75bffffff5fdf7ffffffd6b75bffffff5add6
  | 4, 12 => 0xfffffffebf7bfffffffffffffffffffffffffffffffffffffffffffffffffffffafdefffffffffffffffffffffff
  | 4, 13 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffebf7bfffffffafde
  | 4, 14 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 630 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_624 : ∀ i, 624 ≤ i → i < 630 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 6 624 = true)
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
private theorem wjoin_576_630 : ∀ i, 576 ≤ i → i < 630 → wireDOK i = true := range_split wjoin_576_624 wcheck_624
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_576 : ∀ i, 384 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_576
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_384_630 : ∀ i, 384 ≤ i → i < 630 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_630
private theorem wjoin_0_630 : ∀ i, 0 ≤ i → i < 630 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_630
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 630 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_630 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 630 then wireAt i else 0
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
private theorem z4_c0 : span (Z 4) 9 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok z4_c0
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := z4_b0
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
private theorem z5_c7 : span (Z 5) 28 224 = true := by decide +kernel
private theorem z5_b7 : ∀ i, 224 ≤ i → i < 252 → Z 5 i = true := span_ok z5_c7
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 5 i = true := range_split z5_b4 z5_b5
private theorem z5_m0_3 : ∀ i, 192 ≤ i → i < 252 → Z 5 i = true := range_split z5_b6 z5_b7
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 252 → Z 5 i = true := range_split z5_m0_2 z5_m0_3
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 252 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5 : ∀ i, 0 ≤ i → i < 252 → Z 5 i = true := z5_m2_0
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
private theorem z6_m2_5 : ∀ i, 1280 ≤ i → i < 1440 → Z 6 i = true := range_split z6_m1_10 z6_b44
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m3_2 : ∀ i, 1024 ≤ i → i < 1440 → Z 6 i = true := range_split z6_m2_4 z6_m2_5
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 1440 → Z 6 i = true := range_split z6_m4_0 z6_m3_2
private theorem z6 : ∀ i, 0 ≤ i → i < 1440 → Z 6 i = true := z6_m5_0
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
private theorem z7_c28 : span (Z 7) 26 896 = true := by decide +kernel
private theorem z7_b28 : ∀ i, 896 ≤ i → i < 922 → Z 7 i = true := span_ok z7_c28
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
private theorem z7_m2_3 : ∀ i, 768 ≤ i → i < 922 → Z 7 i = true := range_split z7_m1_6 z7_b28
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 922 → Z 7 i = true := range_split z7_m2_2 z7_m2_3
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 922 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7 : ∀ i, 0 ≤ i → i < 922 → Z 7 i = true := z7_m4_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18442486766968504320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442486766968504320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18442486766968504320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [5, 13]⟩, ⟨.and, [6, 14]⟩, ⟨.and, [12, 15]⟩, ⟨.and, [11, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340203833473043085531196013021358981120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340203833473043085531196013021358981120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340203833473043085531196013021358981120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340203833473043085531196013021358981120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_113435__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340203833473043085531196013021358981120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (27 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y true) ≠ renamed (Fin.snoc y' true) :=
    ⟨fun i => (27 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_113435__k11.GateElim.gate_elim 6 renamed true u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18442486766968504320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18442486766968504320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_113435__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_113435__k11

theorem PEqualNP.Outside.V_meta_113435__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340203833473043085531196013021358981120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340203833473043085531196013021358981120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_113435__k11.Seven.upper, PEqualNP.Outside.V_meta_113435__k11.Seven.lower⟩
