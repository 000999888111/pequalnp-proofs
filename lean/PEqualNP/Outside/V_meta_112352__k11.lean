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

namespace PEqualNP.Outside.V_meta_112352__k11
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
def goal_63 : Nat := 0xffffffeeffe0c080ffffffeeffe0c080ffffffeeffe0c080ffffffeeffe0c080
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(1, 33), (2, 34), (3, 7), (3, 35), (5, 7), (5, 21), (5, 37), (6, 7), (6, 14), (6, 22), (6, 38), (8, 24), (8, 40), (9, 25), (9, 41), (10, 14), (10, 26), (10, 42), (11, 15), (11, 27), (11, 43), (12, 14), (12, 28), (12, 44), (13, 15), (13, 29), (13, 45), (16, 24), (16, 48), (17, 21), (17, 25), (17, 49), (18, 22), (18, 26), (18, 50), (19, 23), (19, 27), (19, 51), (20, 21), (20, 22), (20, 28), (20, 52), (32, 33), (32, 34), (32, 40), (32, 48), (36, 37), (36, 38), (36, 44), (36, 52)]
def r1sG : List Nat := [1, 2, 3, 3, 5, 5, 5, 6, 6, 6, 6, 8, 8, 9, 9, 10, 10, 10, 11, 11, 11, 12, 12, 12, 13, 13, 13, 16, 16, 17, 17, 17, 18, 18, 18, 19, 19, 19, 20, 20, 20, 20, 32, 32, 32, 32, 36, 36, 36, 36]
def r2sG : List Nat := [33, 34, 7, 35, 7, 21, 37, 7, 14, 22, 38, 24, 40, 25, 41, 14, 26, 42, 15, 27, 43, 14, 28, 44, 15, 29, 45, 24, 48, 21, 25, 49, 22, 26, 50, 23, 27, 51, 21, 22, 28, 52, 33, 34, 40, 48, 37, 38, 44, 52]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [14448371114529, 20916676857366, 14319757957134, 20946740516885, 21045559437360, 39664361674017, 6751909318178, 12249433514530, 14379652615701, 6683188792854, 39638575093800, 20976839300374, 12176333870616, 6751908072982, 22145037510704, 39664125871912, 6653509247239, 20917096884231, 22016608572694, 14320027181326, 22046673346823, 6653240808711, 6644635408398]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 8
  | 5 => 180
  | 6 => 1150
  | 7 => 862
  | 8 => 45
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfff88324fe1b35a0a5999fa29d19174084f0b9f075361ab774774d3e40e85356
  | 5, 0 => 0x588214025808866957bccbeb56dabce755fd3b7953e6450d520444a6515079bc50ef77414f29cdb14c8d8e094c5d3aca4b63a1d24b5e79944abd08af48ea7d82486eeedf46ca93444436e40f42ddf1323e400e993cae9b063c5cbf843c3c27ee3ba90299389811ca36c3a96236522a8335227d87327a776a3117db252fd1901e2e80b8b42e34c3e22de673a62bcf7eec2ad994f12a5e38b427d7402125d5e38023a090f022bfd831210111c11fcacef91fc31d6c1f44884e1f139f521d9ce0491654fe9c15e68d4712b6d5f20fdbf8460dd5f3e70d87a3ab07f0497706e8767a06206ad10524cb0403803e90030086590208b0e301a50b2400da57b700a6c88c
  | 5, 1 => 0xb0b68054af500badac215501ac035a76aba4f31aab732be0ab3f1031a905a175a86dd56ea84ab352a82f7fd8a544bcb3a40491a99fa4aa2c9f81c1ee9d2a82ec9578903092b94ea0914f40748e6f4a8b8c99fc3c8bcc6c4d8ae040368ad778fc89b1b7b887df3d2b877c4cdc87006f97869a8cae84f0b9f084739ded81d4a82a81c977087f6c50057cf423fc78d605fa77c1ada377abfcaf7702e02a7659f05b7519c0357445150870101ca8700d18096b6f55f46b56f85e69f2b7b867ea94da668d1f60663bbcb365d2052e65d1dbd3654c635d642fbcf362531cc86226b28261ef5f475fd9e9c25fb595b95e56b7345ddeba6d5cee725f5ce551e85a810dbf
  | 5, 2 => 0xff80c455ff3a8b08fcbe428af3584b62f2f2f485f2f2dc26f2477bf1eec0192aec558534ec1bd608ea38d1c9e727e803e52f40c5e3d5d57be38ad0c6e1528627df1b67afdf0579f1dedbbb0dde46ac78ddaefc40dcbcae8ed8c458cbd80b27c4d7ec42ddd769ce4bd319c920d30ed24bd2bad0b0d29ac4acd0da7f21d0160c19cf7fdd14cc902fabc8691cbac66b6b06c50eb80fc48e1d82c45106bcc34130edc3158424c1c6d95ec1b7b0dcc0e147c6c0584e7abfc5e050bee64d43be72e73fbd5080a4b7d063b9b25c00b5b22b215b
  | 6, 0 => 0x10583fa80f3e842d0f1d4f220e7799c10e62efad0e38b01a0de3c6b80dd920b80dd5f3e70d8980780d5989820d4d0ee80d3b0df90d2b58b30d024bcf0ce0e7820cb26ec30c8aade10bed97cd0a25592709c5901d095cae8a094735c209447f510900ea4a08fec1b208df58de088fc13e087600ac084de90c0846951a07e8fdfb07a27fec0758be92072c6d1f06fc084b06b19df906ac1f1606aa83e8060fc5cf04acf974045dd3cc045a31c5041ed5b40413f7350413870c040f9ee504031eb7038203d603521989033d4fa7032c26c102e750dd02620266025e5084022ba843021bc78501d1a7a201cfc985015e878b01050fb400d2cec20081e951007f68e7
  | 6, 1 => 0x1d5b138f1d285a801c378d041c1389a81c0b28a71ad222e91ac90d1a1a6cedbe19d909551980755219801457195ba19d1939724f18f7901a18b9d01318a5700017b577ad17a4fc3a178791461768039c1766b2a617239c5216eca40216c82cb91682720416764e00166f4b441669472d1642b0ca160dc9d815f978b815ca650815c7d8c515b07305159fa24f156585c3156323f1150fb63a1501900414fd8a4e14b67c2e14811fe91456a98c144353ac13d56c2a139bfebd137f9474133c75d612f1aae21291c058128d22c3128c736712529928123aa32011e323be119239ac117c6c9f11647fb010db8f9d10b445041094c6c3108d6dfb107ccc2b1065cf83
  | 6, 2 => 0x2ba593ef2b2d316e2affde8e2ae09e972abb43152a5e4fbe2a278cf72a10d2a929e98c4a293ab39028b2c6c828752437276a4e4d2747b56f26e2198d26b7adad268100b8266c06c0264d853d262c23dc25b8c282259a9d0a254d7c21250324b1241148c523c362392392f8542391042423844d182375690e236fe341235f236b233463e32332c8b522ed074d22a8c3ab227d76022260cf322251ff68224712a0223159e92226ea7e22094a8b220256a921ad4121215bed4a20ee334f20be069f209e212c2028733520232cb22012dee12001fb171ffca32d1ff5872e1ff3d2c91f69216d1f5043851f1208151f01a0ae1ef4fbe41eac8e6b1ea40c521e85cffa
  | 6, 3 => 0x37334e0e372947ae370d76eb36fb740936a75b37369cb8c63635d4973626a5f935c9ccf035bd609135aee4e5355c5a49353ea5f8349cce1f345da92334477e94343038db33b140363334e2be333277b333292e07331d4d4f3314b06032c9e4fa32872e22327a776a32631be5325dd8cc325d230a32387bf4321213ce31fe0d0531f93b9e31f109a731edca9031e189b731c299903144511730d3dabe30cf848730cbe07c309c702a3093d183306914e63058c0652f53ef9a2f40bbe82f0d146e2ef30acf2e672da42e61a2d32e5d7cbc2e5ce8c32e34c3e22e1e3c662df5eb342d7c113b2d1d0b902d15b2c82d0007422c6fcbe02c1706cb2bce28e12bc607db
  | 6, 4 => 0x48d7016f488c79da4877783d47faf9c947e8a62f47abf32c4768e364476781d1472f484046c276fb469a7725466710ac4661748a45846c294569841e455665ca44fc023744d3bb314478554b43ce69ec439e8cbd42cf4f9941f6af724158260c411f391140e243d540afac2a40998d923f72ef1b3f6dc2573f658c073f4d2ac13ecf576d3e3495853e2197f13e1787fc3d192f863d0964093d07449d3ce31c9c3cde31853c9b23ae3c998df33b97efe33b8a72603b819cd73ae911df3ae7d0a73a3ec4f93a0d2d5f39e56b5339d94ba63976ffb939631514394f3c4e3919ff2d391246b43882791f387ed2f33842c449381b1671380a297437f3088337866f11
  | 6, 5 => 0x5415a57f5408310353d9e8455346aa805331882d5324fd93530ce41e52f0d9d752e5fe1d52e498df52d83cd952c2bfe952be0c2952aeeac6529fba645295d8ff51fdf42c51e7ed3f51d9883e51c8501851c6c7c35170c5345147d57b511fcf9450f19bae50d2440450a658f4509ce30e502fe9644fa8ae874fa780704f5a5bb44f4d4ca74f4337e44f3fb9f84ef52f784ed1996f4e93893b4def34be4de7ae424d9404604d701e354d6d785c4d5425494d4ed8184ce105324cc381784cc1e3d64b95593b4b6a24814b63a1d24b1d9a554affe19c4afa81cb4aef72714ae52d904ad038224a87337e4a3793cc49d4a19249c14387497b2539490a157348dc2ce3
  | 6, 6 => 0x62697a546200a49d61f1c8eb618166fc615ffae861313ef860fe384b60f263af60dfba3a605f4d415ff654bb5ff46bb55fce5da45fbd69ea5fb4ab965f83559f5f634dc05f459f525e4e28745e1deb845df0df425dc0b3195d0ada5e5d06d9565c22b63d5bf7c11e5b8cab0a5abdb0d15a9fccc95a7c800d5a73293c598f40cb5979cd845948ee2a5948d5da592e0344592bda1e5918e547591381dd5890fe33578abe4257701574576df88e5746356256d28a0656bf0661569dbf215694a49256934c7f5672e7af561c13c355d024dc55b48776557ba261550abdec54facecc54d6aa0e54d31b0054b5fefb549a0f155485cacc544c680f5448f6175439d29a
  | 6, 7 => 0x70be493a7094df4c6f8047b06ea524106e6c5dd66e67fb316e3fd4996defeb646d07e3fc6cfd091c6c73f9c46c6352d66be2a0816bdd55766bda00cd6b56f85e6b536b336b33bd4b6aed17256a9ec9ab6a937e0a6a7be9356a77798b69e439ed699eb8cf6960d00a695f93d3692ce4c468f336c768d60ea468d3848068169b10681424566811c815679aee0e674c24b86704624e662d86e865d63a9a65c3b99765a6801c6584949b6581a161657d22846564cbee654c635d6518378f64e4416864cf1649649790ec648dba39646e4d7364678459643b9bd864271f216403955063a95cdc63767e4c6361f6766354f84262de265e62d7517862ab79106269df11
  | 6, 8 => 0x808bda1d8082700e802683fb7fd69ac67fb6138e7f33bddd7eff31c87e42c1317e26fd0f7e09abc97de4a6ad7dc26e057dc0bc8a7d92c6597d36d36a7d24f7ed7d2293997d099a8e7d08a3037c696c817c34eebd7beb928d7b4643357ae098ff7ad66d417a33a75f7a2ddffc7a0d9b9679fd4a7279da817f79baccb27995a45378ed8fab78eaae9c788e6d497875334a77d13a497730f7cf7713dfa777039f5376ed538b76bfe6e576836e8b76611b707657cbac7642941b7617859875f1962675bb660f755bad64750a9f4873f63b11737be103736e90817362fa85735682aa72e4e7ad72a45890729c434e7298c597727e8ec5722597be7206a3bd715b5fcd
  | 6, 9 => 0x8bf354c18bcca44d8b7d14a98b6eadde8b5515138b313e368b0dc3298b0d9f6e8af03ffe8a90f3578a526cba89e2b31789b7e9ab898adeee89867d5288d3d4e588a54dd588659a438847cad287bb583487b2772887a215718799548b877c4cdc876c3f8387613c02875c9fc48756ab2f87406f7b86ee53f286498b4a8638c832861b183485f987dc85e4d3c685a6dfa285a0a7a985972e5d8587a68e855bc94d85266f5f85164c9d84bd147584a4658f84941dc18427d92283edf39383da7b5d83cd53da833ea17782ed349f82e5648582b5cbb582b1dc98828937018284e8cd82335e5c81f8d22381f7e2f181e036f781831c8581403e3e8115ff0681029ce3
  | 6, 10 => 0x9a6137be9a11fa2699a0ef589970388c996f2f4d9941429c993d5a9198594b849838bfd6980facca97eb23e5979dde0e979c8cb3973574c89728d2d0969ade58967d50c8962ced2c9629fe6696188cd795f2c4f695aaf9f295a0b5119569885d952d84f894e29013949861fc945f04c8945ed843938889679387f31393733b599339a2d792e3794a92cfdff0923b4d4391fee71291e3f23191d1ef2c91d02bb99193c3f3913376dd90fadd7790dff35d90a504d290539ba69008da1490057e1c8ef934e88ef4e0b88ee7445a8ec0eaf28ebfe1518e24b6c48e03bf888dfb79fb8d827fa68d7d9de38d6ff02a8ce7b9ed8c6bdf208c46f0ff8c22ca0a8c0d23dd
  | 6, 11 => 0xab0c0567aabbbd70aa9e0b5faa4d5ccaa9f65c2ca9f38682a95b7d2da8fb1b0aa8860ce2a870f621a791b822a791a954a7876473a77e123fa7402b2ea6f02346a6d91a4fa6a9c46ca6821a40a645c626a6402e78a60e9a5ba5e78c65a5a348c3a5894032a57861d3a55b544aa52d92a2a51cb025a49d2f4ca3d3b762a3cb217aa38efe62a34c049aa343322fa2f7c798a2845312a22b9cf5a2035ab6a19e916aa188d53da14033bda116c3ada109bfc6a05598a79fc6456d9fa9cfbd9f90bdbe9f5d440c9f550afc9f4c8d889e7a808a9e687bc49de085149d7d37fe9d6a72479d03f6a79ccb56669c64f7779c3e1d799b718e509b5960639b0878569a91fdfd
  | 6, 12 => 0xb8d98466b8b723fbb8b6ca15b8749894b81be427b7ed4b8fb7db88b2b7d870d8b773b5b2b74203acb621a874b6043ba0b587f407b56b2277b533010cb4f3c0b6b4a5707ab4124c57b3fbcdbdb38e569bb3878608b32c20e1b3111696b2e55436b2d771ebb2b2d4fab24e74b2b23e4e19b1acf4cfb19242abb18b9d34b13bb3ffb1072594b08a62bfb075012cb0651da6b04949e8b043c4f8b01037e0afc73476af8d2de0af5121a9aeffabe2aee7049fae064349adde4373add15b64ada9b0a7ada1eb12ad88f4b1ad832244ad5e3b4dacf202e9acad506cac9ed1a0ac7be725ac3dd80eac230071abb3f97eaba6a522aba228a7ab96558dab6263abab32ee62
  | 6, 13 => 0xc90bced1c8f46d55c8d6c0e0c8c5334ac861adecc83ab4abc7f0881dc7af3e81c7a76919c71c2625c719b06ec709aed7c6e0ea3bc6a71a0ec606effbc5ebaa19c5b94867c5938cacc591f4c2c525c1b0c444b9b7c3dcc8edc396b020c386462ec34afc7cc290f99bc26fd132c26d7433c2442120c183ea12c10baab8c0d30d19c075be13c059f9f1c003e921bfde607cbfd4ca81bfd040cabf17dff2bef7e71bbe93ffcebe934fb4be4b8b82be4b7f02bdd718cdbd9f050dbd5fe011bc730fdabc1b571dbc16e74ebbf9cb49bbcd06e1bb732f6cbb1d02e4baed8d9bbae1668cba9c55cfba126b31ba0da37eba07fc03b9e72fc8b9e5d7d3b9cb3344b9829e9c
  | 6, 14 => 0xd5c70b38d5becfc7d5abc77fd59a6537d5620d4dd40bd0c3d3ca4879d3c3ff33d3988779d3976826d3218eabd32121c4d2ed4bbbd2b9bc7bd2a19f05d28779c3d2534c70d229e40ed1ee49e4d1d895e8d18fb7f8d18e0e53d17c0583d1348cf6d123383dd0fec72ed069b8bfd046bf35d03fda5cd01750ced0169b68cf57f0a4cf468f73cf257720cedeba5ccea0ddaece9abd74ce773038cdfd96b0cdbf8c0bcd715336cd4d26edcd1ac15ccd19dcd5ccd6a789cc679555cc5fb16fcc3a7a0ecbd18687cbd0e412cb6d6a53cb47619ecb269dc3caf4afa6cae4ca38cac03323cabd5f0aca4b97b1ca3d6618c9ef455ec9e4d5e2c9dda500c9d7e03fc983ad6e
  | 6, 15 => 0xe3120e08e28233c5e27d7739e25fbd7fe21c3aa4e1fe0030e1933521e190c29ee16d968be148ad8ce116aac5e1091038e077b685e047c9dbe0315bf9e0055f76e0015e6edfb2d70adf7d60e7df580298df0a453fde4c9931de279771ddb835e9dd7c1569dd5b4d98dd2e1100dcde9eaedcb2ea35dc9f79b2dc8c2deedc711ea0dc68c8a8dc404a56dc331ca6dc078996dbd5f4c0db8c67d2db8b834bdaabe2acda85435ada7b5f73da45ffc3d99b76ead9984439d957c808d8f6c28dd8af0c8ed88dc970d833f3e3d8323b7ed801cf71d7f553e4d7ecf578d7b1e63cd7a547b1d794942dd77cb5e5d778a424d775e161d775d268d6e942bbd694bbb3d62dfe99
  | 6, 16 => 0xf22bff2af16f0b5cf118a607f0fbb5f9f0f24b23f0c74a18f0026914efeea7d8efeca372efe91a23efcc3f19ef9e407fef9b0472ef924ed6ef8cbbaeef492c0beee96a41eedfb432eec0192aee862914ee086729edd9e01fed5ee482ece57c22ecc464b5ec993de7ec5a18ebec48cb62ebedbbdfebc34147eb6d7619eb60b92eeb44d4bdeb112028eb0b780fea04092de9ffccc4e9fbbe01e9eff5dce93baf3fe9240345e8e2d05ee8ac5fd4e7dc16d3e7ad1222e6dc491ce6d02c2ee6ae5d5de6a3e1f4e68f825fe689cb6ce6742d63e66b488ee65b3ebbe5d8ff68e59f57d4e598f35be546899ce513c088e50bb6ebe507d126e4c5bc9de3337c46e33301d0
  | 6, 17 => 0xffef6679ffbed04cff995fd2ff6cf4caff63f199ff62afe9ff265338febcfa88fe40c84dfe1b79eefdf889b6fdd0f259fdc28486fd47ac96fd369144fcf7cf8afccb5bb4fc606629fc194883fb356879fb0411dcfaff73f6facbbf61fab00132fa81fc75fa407ab6f9ba6bfdf97d1e85f971c79ef945d08bf8e35ce1f8ce71c0f88a61d5f83ff783f83ea9c5f83a78a0f813c818f7e8d76ff7531661f719df12f6f17fddf6eb383af6d32e34f679dd7af6561caff6447800f61e1f9cf61a6ac5f59df86ff55a79e4f53485d2f5170febf50128d5f496cb4af48d1ed8f428106bf38dfe05f38566fef32330cff2ef1263f2b153edf261284c
  | 7, 0 => 0x11f189ee11cf33d111bc967a1162bb26110e5d161109cf3b10ba07d310a735d61095f667108d6dfb107e9cd9107d60a21073d4a3106456270f1d4f220ee46b7e0eaedc2b0e7799c10e6bec110e239eb20df434990cfc97570cb26ec30c6db15d0c623d2a0c5108db0c1f0e000bbdcae60b8506bb0ab417a50a4423ee0a376628092efea2090f95ba08a9cc26089f33cb086460ee07fa652907ca88f7072cc77206fc084b06edc88306ac1f16068b880005fd5b980580a2f7050d062a04d5ab2904b5c5ac04971f27048961b6041f65f1040f9ee5027df79d024753ff021bc78501fc841c01f2afb10143c50100fce9f100d2cec200bf5a2e00a9b6ee00276699
  | 7, 1 => 0x25f1c52f255e3d8d2527789824fc49b024de8959246bb5092458c7552452cdc42427675d241d4e53241544ca241148c5233e2fb223068a012284770822641004224712a021bdd8fa21bd913e216e0155216351582151742e20c46e742061d50f20426ff6203d2ca4203c839220349f492012dee11fe5ed231fd30aa21face0891e268b4a1dc4750a1d96888e1cbeb3591ca63d3d1c4d369a1babc2941b75ba961abf489a1ab8ea191a8c5d501a44c5b718fbccf41872376216be2ba416a993be1660a9ab15ca65081502b3ab14ba503714b33fef148099ea145da40e13b45aae137a88fd1318f67213159a4e12718a341252c7fe12518a1a12143a1811fbf13d
  | 7, 2 => 0x35847f2a3542839335092c4e34ee3c5033cfe40333c0338b33ab47e9337bd49d332af0ac32fa1c98328c7aad3237c45431fb38f831e189b731d4a15631b123d5317830773155c7bc313297d530da0ebd30cbe07c30ad98653058c065302f7f702ff722cb2ff1a1b42f7ab1342e7477fe2e672da42e5ce8c32da2f9af2d6758192d15b2c82cec9af42cc816092c7a8afd2c100d5c2be3a8ff2b832bec2b60b1d12b5a38e42b3059cf2addca162ada44522ac462452aac4f872a9081922a7002102a0b016e29a703d029999734293ab3902939234628f9ea3a28d748e828b66c2d28a752cd2844556e27f476ae27bd9fd72783a86726e9630d269d98d625ffd44e
  | 7, 3 => 0x47b89e9c479702754769b00847262b3a46e268c946aad186468a39f0467a579345dd32774569841e455ae285453eb0fa45315ed044fe51e3445a49b8443626984421c37643839dd5437ad2c44318d0d442d7453842cf4f9941d1bbf6416bc30e40cf7f4240cad1fc405b27603faa0f863f904bf93f594dd23f3fdaf63f08f0b43e3740d13e325e973e1787fc3e0563833df6bcbe3d96b8da3d4cb3413c87552c3be403123bca0a203bb48dc83b4b41b53b2b78583b0c847d3ae7d0a73aca590b3ab4eac63a90ed8d3a8189a338f8099238ed93633882791f3800e7bd37f376e33728610b3726a6e33709155636e93c0f369cb8c63626a5f935ee7aef35a0434c
  | 7, 4 => 0x596a63ac595c1ae858f343c758c48c98584e7c465795b1c456e5014556d2657456b6aa0b56a42bcf566162e9561c13c355e5e1475597d1b05547b9d854ebfe0954d31b0053d9c15753cb1d3b53c9293d539eb8de52d1c64d5283cb5c51f3fa1b51940cc75153fc53513ad29951362ac950ce331750c8629350b4682e507949fc505828d05040efe9503c2a78500fc61b5004196a4fed32064f161cee4eaf84f14e2b8c134e0075444def34be4d02db804cf333df4ce293504cd677234c7f67984c2c42b44c06b8254baae61a4a7891e54a3abaf449f6935349f314bd49d7509b49a63be64926913c490ff18948f3301948dff8e748509f2348476cbe47cd49bb
  | 7, 5 => 0x6d2c97716c1b06786bdd55766bd916aa6b528ff76b51130e6a7a24be6a154a566a108697698ccbd569312ed568d38480673363ea672bcafc6645b3a5662d86e865fdd91265ea6b2765cf800f65b1cc9d65440bea64de2bae648dba396424cfef6403955063e804d862ec02f962c48a1a62ab79106222d9da61e3275261ae9954618166fc613ba4616104fc9760f571d2608d6d446059882c6058469f60507374603a407f6013d73a600317915fa7d13f5f634dc05ee98ae25ea5d7675e4e28745e099f4d5df407db5d1606c25cf912485c9d32895c64ad2c5c5f41475c5e339a5c49674a5bfab1675acdc93c5ac0007d5a9fccc95a2630c3598f40cb598009fc
  | 7, 6 => 0x804e352d800c08e37ed86a567ec4ae837e584d187df19bd27d7db69f7d483bb77ced3f907ce1ccf97cd795267c8343cb7c70acdb7c4e6ee57c30160c7c12c6ab7bbdec157ba446cd7b3afd9f7b301d977ae1cc027a3f5b7a7a3e34e079a3ccf5793b92217925775678ed8fab78e5caf778247a4177d13a4977c869c377a8227577a4d5ec7778a69a7733446677161f997634d98b75a50a60758f9198755bad64753e177d73f63b1173c9d6b4733675f17333f1ae7298c5977220167d720dae277202970771dc8eb771c04099717442d67147ddb0709395f47051442e704d82d86fe300196fbc80dc6fb69bbc6f5bd5f76f2c12466f1dcb1d6efccbdb6e67fb31
  | 7, 7 => 0x96a2744c95fd810195267c5e94f982ed94f7acee94f0857b94c9b8e9945f04c893d864889387f3139306df019274261d922d4f2d9224dfdb90fadd7790d6153c904ea41b900c538b8ffa387b8f8d1c798f8821bc8ee8e5178dc45a808d69d10f8d5e72bd8ca504ad8c2ce74c8c2983ba8b5ee6068b5e8acf8af4ea4189b7e9ab899b077d898ed1d7896d46be88a54dd5884a1a7e88083ac2879233e5871cce66868fea9e865812738654e00086304c0485a4aeb38583242f856bdd2585678de28533794e851cbea085164c9d850f19b084b43a9184a986b684941f588402cd1183cd53da83b40fc9831d3b7982c568298285997581e036f781c9af7b8115ff06
  | 7, 8 => 0xa9578f43a9399454a9219e7ba8af8f5ca835d4b7a7e72ad3a77d2f0ea5e78c65a5bbe715a55b544aa547fd17a52eefeda50cd2f3a4ce7f55a49b422ba45ad57fa33b3f73a30dd66ea2f85a16a2c412e4a291472fa264a4c8a2421a9da228bd1ea1e0e7dda19e916aa1537116a13c7f5ea137a000a05598a79fa82ea49f58456f9f4d40e79f47bbb29e7a808a9e0905099e0448249dcdfd5f9dc9e95c9d60278a9d3c54cf9cd679fa9cc9eb919cb62c479c467e799c172ec79b13b0519afd85b69ac7edde9ab8b7ce99eeea2499cf20bc99a208f7997ef51b99595eda9949cbf999330d2b98c0fff498bbfcc5983672d6978f8c23973aef199716e5d696d76d9f
  | 7, 9 => 0xbf1e0518be855e35be713df6bdc03678bdb3e450bd8d1813bd27e8bbbd1e4c92bcdb9dfebca54e74bc434c84bc2fca57bc2d8309bc1b571dbbd0007fbb8024b6bb1d02e4baf3eb10baed8d9bba963ebeba07fc03b9fe2550b9cdc7a0b9586fefb917a88ab8bf053ab8b91c13b8b0067bb7f033fdb7760c77b74b3e38b74203acb6c4d658b665dce9b65a9a98b5e5cf7cb533010cb511a1d5b4f3c0b6b43a8cbdb4368c92b38e569bb34a8473b32ec8b4b151fdb6b0d55eebb01eb719b01037e0afa94676af969bdaaec04cbbae9f33ceae7dab5fadbee75dacfc9db3acfa5fb3abd1ce00abadfb45ab083cc7aaca9169aabe9f12aab824efaaa2ac27aa5c6920
  | 7, 10 => 0xd2cbfd42d29d4c98d295d5b1d1fce127d1f178f1d14559c6cfcea77fcfab6502cf48df1fcf14380ccec24d60ce5e7691ce1679b9cdffe65ccdf37e53cd974070cc576b08cbd18687cba5222acb9fab22cb54035dcb045f54cafd6bbdcaf3b50fcaaf1268caae8294ca472c2aca3c7572ca033ec1c927175ac9202378c85a12cdc8393e20c8261d77c74e1866c74069bcc730abb0c71353fdc6eb9d8dc5dfd410c5c1d921c55711b9c54ce7a6c54bd80dc5475b0fc4cc410ec4421c25c40e18f6c3f5a761c3e0fed7c3dcc8edc3c4d2fec32c5e84c3210f03c26d7433c2605d6dc216fef1c200fca8c18aba8dc11f18b5c0913df2c0804dacc003e921bfd79ce2
  | 7, 11 => 0xe334c597e27d7739e26bf825e1933521e17d8ef4e16a1d4de15485dbe148ad8ce1470e65e1077c27e0301383e0015e6edeee27ecde5f78ecde15aa77de00f521ddfaecbadde2ecacddba8595ddb835e9dd53a166dce8d6aedcccb1b4dcc7593ddcbc7251dcad4c27dcaa4c93dc657821dc2d1153dc07c560dbacb6aadbab524fdb8b834bdb44c7a0db399693dab80af6da86b7b4da1fed82d9a4faf1d9a2ad71d9984439d93dbef1d8e0665fd8d80e0bd8d24cefd8b486f5d8af0c8ed7f553e4d74d68bcd70322bed62ae13dd6046ff9d5ca0780d5c7ae39d5bfeeb8d541c232d5067746d4c31f21d4a036c4d4823c91d3c8b82fd3976826d37a265ed3460116
  | 7, 12 => 0xf6a2d07af672b767f62e76c6f5013eedf50128d5f48b452bf2efe03bf2bf0bd8f2b3260af2aa8548f2a2b254f2764df7f24db3b8f238b68ff226975ef2184e9af1ca359af1a5004df101ad9ef0e60ae7f0cdc61bf050fcfcf04a5a4cf03126f1f002dfd9f0026914efea776eefe7f471ef9981c2ef860791ef0811efeecf8610ee4d150fee2bd2d8ee0a67aded80b709ed66da21ec993de7ec8750edec5a18ebec2db48eebfb57f7ebedbbdfebcba282eb112028eae4bbcbeaddbe6feadcbe92e909a3aee8f85e2ae8e3d4aae8b9b88ae8937318e792017be6cbbc2ce6a3e1f4e64adac5e5e68811e5c8a6d5e5bf0f32e4bbaa12e4716d0fe3b8f07de3b4f0e8
  | 7, 13 => 0xffc22430ffbd0a64ff9b4bc7ff7b92f2ff63f199fe40c84dfd53b015fcf7cf8afc3620f5fc0d8537fbdf5e92fbb216adfb75c936fb579f69facbbf61fa9f5b04fa42ca62fa2d8d55fa0265aef9bc3353f9ba6bfdf978b0ddf91bc0fbf8e49492f8d00aecf7d55f41f78bea83f76d0a1af74446bef6fa4ecd
  | 8, 0 => 0xfacbbf61fa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410eb01037e0adbee75dabd1ce00aab824efa93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4185164c9d83cd53da804e352d75a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000aaaaaaaa00000000555555550000000033333333000000000f0f0f0f0000000000ffffff0000000000ff00ff000000000000ffff
  | 0, 1 => 0xf0f00000f0f000000ff00ff00ff000000ff0000ffff000000ff000000ff00000000ffffffff00000000ffff000000000000ff00ff0000000000f0f0f0f0
  | 0, 2 => 0xaaaa0000aaaa0000555555555555000055550000ffff00005555000055550000333333333333000033330000ffff000033330000333300000f0f0f0f0f0f
  | 0, 3 => 0xffff000000000000ff00ff00ff000000ff000000ff000000f0f0f0f0f0f00000f0f00000f0f00000cccccccccccc0000cccc0000cccc0000aaaaaaaaaaaa
  | 0, 4 => 0x33003300ff00ff0033003300330033000f0f0f000f0f0f000f000f0f0f0f0f000f000f000f000f0000ffffffffffff0000ffffffff00000000ffff0000ffff
  | 0, 5 => 0x5f005f005f005f005555550055555500550055555555550055005500ff00ff00550055005f005f005500550055005500333333003333330033003333333333
  | 0, 6 => 0xf000f0f0f0f0f000f000f000f000f000cccccc00cccccc00cc00cccccccccc00cc00cc00cc00cc00aaaaaa00aaaaaa00aa00aaaaaaaaaa00aa00aa00aa00aa
  | 0, 7 => 0xffff0000ffff0000ff00ffffffffff00ff00ffff00ff0000ff00ff00ff00ff00ff00ff0000000000ff0000ffff000000ff000000ff000000f0f0f000f0f0f0
  | 0, 8 => 0x50f050f050f050f050505050f0f0f0f0505050505050505030f030f030f030f030303030f0f0f0f030303030303030300ffffff00ffffff00ffffff00000000
  | 0, 9 => 0xf0f00000f0f00000f000f000f000f000e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0aaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a07070707070707070555055505550555
  | 0, 10 => 0xf0ff0f00f0ff0f00f0f3f3f0f0f3f3f0f0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0f0f000000000f0f0c0c0f0f0c0c
  | 0, 11 => 0x111155551111555511113333111133331111111155555555111111113333333311111111111111110fff0fff0fff0fff0ff00ff00ff00ff00f0fffff0f0fffff
  | 0, 12 => 0x30303030f0f0f0f0303030303030303022aa22aa22aa22aa2222aaaa2222aaaa22222222aaaaaaaa22222222222222221f1f1f1f1f1f1f1f1155115511551155
  | 0, 13 => 0x333333333f3f3f3f33333333333333333333333330303030333333330000000033330000ffff0000333300003333000033003300ff00ff003300330033003300
  | 0, 14 => 0x3f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c33ff33ff33ff33ff33cc33cc33cc33cc3333ffff3333ffff3333cccc3333cccc33333333ffffffff33333333cccccccc
  | 0, 15 => 0x555500005555000055005500ff00ff00550055005500550050505050f0f0f0f050505050505050504444cccc4444cccc44444444cccccccc4444444444444444
  | 1, 0 => 0x55555555ffffffff55555555aaaaaaaa555555555f5f5f5f555555555555555555555555550055005555555550505050555555550000000055550000ffff0000
  | 1, 1 => 0x5a5a5a5a5a5a5a5a575757575757575755ff55ff55ff55ff55aa55aa55aa55aa55775577557755775555ffff5555ffff5555aaaa5555aaaa555555ff555555ff
  | 1, 2 => 0x8888888800000000888800008888000088008800880088008080808080808080777777777777777766666666666666665f5f5f5f5f5f5f5f5f005f005f005f00
  | 1, 3 => 0xa0a0a0a0f0f0f0f0a0a0a0a0a0a0a0a0a0a0a0a000000000a0a00000a0a00000a000a000a000a000999999999999999988aa88aa88aa88aa8888888888888888
  | 1, 4 => 0xaa00aa0000000000aa000000aa000000a8a8a8a8a8a8a8a8a5a5a5a5a5a5a5a5a2a2a2a2a2a2a2a2a0ffa0ffa0ffa0ffa0aaa0aaa0aaa0aaa0a0aaaaa0a0aaaa
  | 1, 5 => 0xaaaa5555aaaa5555aaaa00aaaaaa00aaaaaa0000aaaa0000aaaa000000000000aaa0aaa0aaa0aaa0aa88aa88aa88aa88aa55aa55aa55aa55aa00aa00aa00aa00
  | 1, 6 => 0xaaaaaaaaa0a0a0a0aaaaaaaa88888888aaaaaaaa55555555aaaaaaaa00aa00aaaaaaaaaa00000000aaaaaa00aaaaaa00aaaaa0a0aaaaa0a0aaaa8888aaaa8888
  | 1, 7 => 0xaaaaaaaaafafafafaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0a0aaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaaaa0aaa0aaaaaaaaaa00aa00aaaaaaaaa8a8a8a8
  | 1, 8 => 0xaeaeaeaeaeaeaeaeaaffaaffaaffaaffaaffaaff00ff00ffaaaaffffaaaaffffaaaaffff0000ffffaaaaffaaaaaaffaaaaaaaaaaffffffffaaaaaaaaffaaffaa
  | 1, 9 => 0xbbbbbbbbbbbbbbbbbbbbbbbb33333333bbbb3333bbbb3333bbaabbaabbaabbaaafafafafafafafafafafafaf0f0f0f0fafafaaaaafafaaaaafaaafaaafaaafaa
  | 1, 10 => 0xc0f0c0f0c0f0c0f0c0ccc0ccc0ccc0ccc0c0ccccc0c0ccccc0c0c0c0f0f0f0f0c0c0c0c0c0c0c0c0c0c0c0c000000000c0c00000c0c00000c000c000c000c000
  | 1, 11 => 0xcc88cc88cc88cc88cc33cc33cc33cc33cc00cc00cc00cc00cc00cc0000000000cc000000cc000000c8c8c8c8c8c8c8c8c4c4c4c4c4c4c4c4c3c3c3c3c3c3c3c3
  | 1, 12 => 0xcccccccc00000000cccccc00cccccc00ccccc0c0ccccc0c0cccc8888cccc8888cccc3333cccc3333cccc0000cccc0000cccc000000000000ccc0ccc0ccc0ccc0
  | 1, 13 => 0xccccccccccccc0c0cccccccccccc0000ccccccccccc0ccc0cccccccccc00cc00ccccccccc8c8c8c8ccccccccc0c0c0c0cccccccc88888888cccccccc33333333
  | 1, 14 => 0xcececececececececcffccffccffccffccffccff00ff00ffccccffffccccffffccccffff0000ffffccccccccffffffffcccccccccfcfcfcfcccccccccccccccc
  | 1, 15 => 0xdddddddddddddddddddddddd55555555dddd5555dddd5555dd55dd55dd55dd55cfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcfcccccfcfcccccfcccfcccfcccfcc
  | 2, 0 => 0xececececccccccccececccccececcccceaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaaeaeaaaaaeaeaaaaaeaaaeaaaeaaaeaaae0e0e0e0e0e0e0e0e0e0c0c0e0e0c0c0
  | 2, 1 => 0xeecceecceecceecceecceecccccccccceecccccceecccccceeaaeeaaeeaaeeaaeeaaeeaaaaaaaaaaeeaaaaaaeeaaaaaaee00ee00ee00ee00ecececececececec
  | 2, 2 => 0xeeeeeeee00000000eeeeeeaaeeeeeeaaeeeecccceeeecccceeeecccce0e0c0c0eeeecccccccccccceeeeaaaaeeeeaaaaeeeeaaaaaaaaaaaaeeee0000eeee0000
  | 2, 3 => 0xf0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeeeeeecccceeeeeeeeeeeeaaaaeeeeeeeeeeaaeeaaeeeeeeeee0e0e0e0eeeeeeeecccccccceeeeeeeeaaaaaaaa
  | 2, 4 => 0xf0f0000000000000f0e0f0e0f0e0f0e0f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f00ff00ff00ff00ff000f000f0f0f0f0f000f000f000f000f000f00000000000
  | 2, 5 => 0xf0f0f0a0f0f0f0a0f0f0f000f0f0f000f0f0e0e0f0f0e0e0f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f00f0ff0f00f0ff0f00000f0f0f0f0f0f00000f0f00000
  | 2, 6 => 0xf0f0f0f0f0f00000f0f0f0f0f000f000f0f0f0f0e0e0e0e0f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f00f0f0f0ff0f0f0f000000000f0f0f0c0f0f0f0c0
  | 2, 7 => 0xf0fff0fff0fff0fff0fff0fff0f0f0f0f0f0fffff0f0fffff0f0fffff0f0f0f0f0f0f3f3f0f0f3f3f0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0c0c0
  | 2, 8 => 0xf8f8f8f8f0f0f0f0f5f5f5f5f5f5f5f5f5f5f5f5f0f0f0f0f555f555f555f555f3f3f3f3f3f3f3f3f3f3f3f3f0f0f0f0f3f0f3f0f3f0f3f0f1f1f1f1f1f1f1f1
  | 2, 9 => 0xfaf0faf0faf0faf0faf0faf0f0f0f0f0faf0f0f0faf0f0f0faaafaaafaaafaaafaaafaaaaaaaaaaafaaaaaaafaaaaaaafa00fa00fa00fa00f8f8f8f8f8f8f8f8
  | 2, 10 => 0xfafafafaf0f0f0f0fafafafaaaaaaaaafafafafa00000000fafaf0f0fafaf0f0fafaf0f0f0f0f0f0fafaaaaafafaaaaafafaaaaaaaaaaaaafafa0000fafa0000
  | 2, 11 => 0xfcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0fcf0f0f0fcf0f0f0fcccfcccfcccfcccfcccfcccccccccccfcccccccfcccccccfc00fc00fc00fc00fafafafafafafafa
  | 2, 12 => 0xfcfcfcfcf0f0f0f0fcfcfcfcccccccccfcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0fcfcccccfcfcccccfcfcccccccccccccfcfc0000fcfc0000
  | 2, 13 => 0xff0000ffff0000ffff000000ffffffffff000000ff000000ff00000000000000fefefefefefefefefefefefef0f0f0f0feaafeaafeaafeaafcfcfcfcfcfcfcfc
  | 2, 14 => 0xff00ff00cc00cc00ff00ff00aa00aa00ff00ff0000ff00ffff00ff0000000000ff00f000ff00f000ff00cc00ff00cc00ff00aa00ff00aa00ff005500ff005500
  | 2, 15 => 0xff00ffff0000ffffff00ffaaff00ffaaff00ff00ffffffffff00ff00ff00ff00ff00ff00ff00f000ff00ff00ff00cc00ff00ff00ff000000ff00ff00f000f000
  | 3, 0 => 0xff555555ff555555ff33ff33ff33ff33ff33ff3333333333ff333333ff333333ff0fff0fff0fff0fff0fff0f0f0f0f0fff0f0f0fff0f0f0fff00ffffff00ffff
  | 3, 1 => 0xffa0ffa0ffa0ffa0ffa0ffa0ff00ff00ffa0ff00ffa0ff00ff88ff88ff88ff88ff88ff88ff00ff00ff80ff80ff80ff80ff55ff55ff55ff55ff55ff5555555555
  | 3, 2 => 0xffaaff00ffaaff00ffaaff00ff00ff00ffaafaaaffaafaaaffaaeeaaffaaeeaaffaaaaaaffaaaaaaffaaaaaaaaaaaaaaffaa0000ffaa0000ffa0ffaaffa0ffaa
  | 3, 3 => 0xffaaffaaffaa0000ffaaffaaffa0ffa0ffaaffaaff00ff00ffaaffaafaaafaaaffaaffaaf0a0f0a0ffaaffaaeeaaeeaaffaaffaaaaaaaaaaffaaffaa00000000
  | 3, 4 => 0xffccccccffccccccffccccccccccccccffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ffc0ff00ffc0ff00ffaaffaaffaaffaaffaaffaaffaaaaaa
  | 3, 5 => 0xffeeaaaaffeeaaaaffccffccffccffccffccffccffccccccffccffccff00ff00ffccffccccccccccffccffcc00000000ffccff00ffccff00ffccff00ff00ff00
  | 3, 6 => 0xfff00000fff00000ffeeffeeffeeffeeffeeffeeffaaffaaffeeffeeff00ff00ffeeffeeccccccccffeeffeeaaaaaaaaffeeffaaffeeffaaffeeccccffeecccc
  | 3, 7 => 0xfff0fff0fff0f0f0fff0fff0ff00ff00fff0fff0f0f0f0f0fff0fff000000000fff0ff00fff0ff00fff0ff00ff00ff00fff0f0f0fff0f0f0fff0f0f0f0f0f0f0
  | 3, 8 => 0xffff0000aaaa0000ffff00000000ffffffff000000000000fffcfffcfffcfffcfffcfffcf0f0f0f0fffafffafffafffafffafffaf0f0f0f0fff0fff0fff0fff0
  | 3, 9 => 0xffff00ffffff00ffffff00ff00ff00ffffff0000ffffffffffff0000ffff0000ffff0000fff00000ffff0000ff000000ffff0000f0f00000ffff0000cccc0000
  | 3, 10 => 0xffff8888ffff0000ffff8080ffff8080ffff5555ffff5555ffff555555555555ffff3333ffff3333ffff333333333333ffff0f0fffff0f0fffff0f0f0f0f0f0f
  | 3, 11 => 0xffffaaaaeeeeaaaaffffaaaaaaaaaaaaffffaaaa00000000ffffaa00ffffaa00ffffaa00ffff0000ffffa0a0ffffa0a0ffffa0a0ffff0000ffff8888ffff8888
  | 3, 12 => 0xffffcc00ffffcc00ffffcc00ffff0000ffffc0c0ffffc0c0ffffc0c0ffff0000ffffc000ffffc000ffffaaaaffffaaaaffffaaaaffff0000ffffaaaaffaaaaaa
  | 3, 13 => 0xffffeeeeaaaaaaaaffffccccffffccccffffccccffff0000ffffccccffccccccffffccccf0f0c0c0ffffcccceeeeccccffffccccccccccccffffcccc00000000
  | 3, 14 => 0xfffff0f0fff0f0f0fffff0f0f0f0f0f0fffff0f000000000fffff000fffff000fffff000ffff0000ffffeeeeffffeeeeffffeeeeffff0000ffffeeeecccccccc
  | 3, 15 => 0xffffff00ff00ff00ffffff0000000000fffffcfcfffffcfcfffffcfcf0f0f0f0fffffafafffffafafffffafaf0f0f0f0fffff0f0fffff0f0fffff0f0ffff0000
  | 4, 0 => 0xffffffccccccccccffffffaaffffffaaffffffaaffff0000ffffffaaffaaffaaffffffaaff00ff00ffffffaaaaaaaaaaffffff00ffffff00ffffff00ffff0000
  | 4, 1 => 0xffffffff00ff00ffffffffff0000ffffffffffff00000000fffffff0fffffff0fffffff0f0f0f0f0ffffffccffffffccffffffccffff0000ffffffccff00ff00
  | 4, 2 => 0xffffffff80808080ffffffff55555555ffffffff55005500ffffffff33333333ffffffff0f0f0f0fffffffff0f0f0000ffffffff05050505ffffffff03030303
  | 4, 3 => 0xffffffffc000c000ffffffffaaaaaaaaffffffffaaaa0000ffffffffaa00aa00ffffffffaa000000ffffffffa0a0a0a0ffffffffa0a00000ffffffff88888888
  | 4, 4 => 0xffffffffeeee0000ffffffffe0e0e0e0ffffffffccccccccffffffffcccc0000ffffffffcc00cc00ffffffffcc000000ffffffffc0c0c0c0ffffffffc0c00000
  | 4, 5 => 0xfffffffffafafafafffffffff0f0f0f0fffffffff0f0f000fffffffff0f0c0c0fffffffff0f00000fffffffff000f000fffffffff0000000ffffffffeeeeeeee
  | 4, 6 => 0xffffffffffccccccffffffffffcc0000ffffffffffaaffaaffffffffffaaaaaaffffffffffaa0000ffffffffff00ff00ffffffffff000000fffffffffcfcfcfc
  | 4, 7 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffaaaaffffffffffff0000fffffffffff0fff0fffffffffff0f0f0ffffffffffccffcc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x835cc6786f48359e3a8204835cb66cf04835cb684ea4835cc678ea47319e3a80b4835cc3a82b4861cc5f11a4
  | 5, 0, 0 => 0x20d641393c02050023b7fd393c08450023b7fdde4e4f0500232801393c084500231731a14e4f05002398c5cc684f050021e7317c55d1950022e835cb684f050020d7858f4e4f050020d7317c3c0a450020d731b96846e50020d7317c3c08f5001cc5d5393c0be5002328b9cc6acbe500231805934e4f050020d679393c0205
  | 5, 0, 1 => 0x20d7317c46898500231805393c0be5002398c6013c0be50023b729a14e4f050022e879e15f0f0500231731a13c05350020d731392f87450020d7319e55cf050020d7317c3a8ba5001cc6e5a13c00b50020d5f1393c0af50020d7317c4e492500231805a14e4f050020d731233c0be50020d7317c4e49a50020d7319e5f0ea5
  | 5, 0, 2 => 0x23a835cc684ea50022e895cc6b0be50020d72d7c3a8be50020d731c0684ea50020d5f1393c08950023b4e4f02f80e50023b7fd392f86e5001ff4e4f02f8005001cc5f0ea2dc0b500225731ac59cbe50022e835cc678ea500232801392f86e50020d731a13c02550020d731b9684f050023b811ff4e4f050020d7319e3a8be5
  | 5, 0, 3 => 0x20d7319e4e46e58ca31731a14e4f060020d4e4f02f83f500232801a14e4f05002257b57c59cbe500231731b9684f050021a7317c4e51950020d5bd393c0be50023a835cc66cf050020d5f1392f872500221731ac4e4be50020d7318f478d350020d7317c3a8b750020d731c066cf0500231804f02f85350020d730f02f8595
  | 5, 0, 4 => 0x20d7319e3c003500231731a76853958ce32731a14e4f060020d7597c4e51e500232801393c0be50022e895ed5f0be50020d5f12a3c0be50020d7e5b7684f050021e7857c55cf05001cc5f1392f87050022e88dcc6b8be50017c4e4f02f82150022e875e25f0f05002177317c4e51e50023b7fda14e4f050020d7317c450be5
  | 5, 0, 5 => 0x22e891ee5f0be50020d7317c3a88558ae217317c3c0be68ee328b9cc684f06001cc679393c00b500232801994e4f050020d731393c02b5001cc5f1393c0865002318b9cc684f0500231805b93c0be5002257b5ac4e4be50023b7d9e95f0be50020d731bf684f050023b7fd393c0be5002217b57c4e4be50022e8359e3c0205
  | 5, 0, 6 => 0x2318ba013c0be50021e7859d4e4f05002257317c59d1850020d7318f3a8be50020d7319e3c0d3500232801bd3c0be50020d731b969da150023b8b9e95f0be50020d731a1534f050023b7fcf02f85350020d7319e4e4f0500231685393c020500231805a74e4be500000835cc678ea40020d7318f55cf0500232800f02f8535
  | 5, 0, 7 => 0x1cc4e4f02f83d5001cc5f1393a0be50020d7318f4e51950021a7857c4e4f050020d6e5a13c0205001c65f1393c0be50020d805b969cbe50020d73139378be5002314e4f02f80c50020d7317c360be50020d7ddcc684f05002217317c4e51850020d7319e3c05350020d72da14e4f050022e895cc5f11850020d731904e4f05
  | 5, 0, 8 => 0x20d7317c2f87650020d5f0ea2dc2050023b7d9de5f0f058c5cc6d9a14e4f06001cc5f1393c0b5500232801ab4e4be58d631731a14e4f0600232731bd6acbe500232825393c0be50022e835cc6786e500231731393c02a50023b7fde94e4be58ca2b731a14e4f060023b7fdf63c0be5001cc685393c00250021b731a14e4f05
  | 5, 0, 9 => 0x22e861cc5f11e58ca21731a14e4f0600231805393c0845002004e4f02f80150020d7317c3acb750020d5f0f02f85750023b80d393c0be50020d7319b5f0ea5002014e4f02f80250023b8b9ff3c0be50022e879cc5f11950020d7317c3a8b850020d7319e4e4ea5002328ba003c0be50020d730ea2dc3c50020d7317c2dc6f5
  | 5, 0, 10 => 0x1cc5f0f02f85450020d731393c08c500232815393c0be50022e835cc678f05002324e4f02f80d500239835cc684f050020d7319e3a8b750020d5f13938cbe50020d7319e3c0ea500232815a14e4f050020d731b93c02a50020d731393c0a950023b8b9de5f0f050022e7319e3c00b500231731a14e46e50022e835cc3c02b5
  | 5, 0, 11 => 0x23b821393c0be500231805392f86e5001cc5f1323c0be50022e7319e4c4f05
  | 6, 0, 0 => 0x20d7317c3c0ca2f98008ca00731393c0be60020d731ad5f1392f9800835e97317c2f85360020d7317c55cbe1b9800835cc6ad995f13960022e7d5cc5f0f02f9a31835cc6e57c3c0be70020d731a14e4f00f1800879cc5f1392cc6e60020d6b939374be081800835e25f1392b46e60020d7319d55cf02f9800731393c0be0f00b60020d7317c3c0be27d800835cc5f139478946
  | 6, 0, 1 => 0x232835cc685391b980084e0d731a15f0f060020d7317c4e46e0a98008c9cc5d1393c0be60020d7317c498f02f9800835cc6b1393c0be60020d7317c4e4f031d80084dcc5f0f02f80b60020d731c0531213c1800895cc5f139460e760020d731ae5c9392f9800835cc5f1394648460020d7317c3c0bf00d8008960d7b57c4e4be685a0d7317c4e4f02f9c008edff5f1393c0be6
  | 6, 0, 2 => 0x20d5f1393c0be081800835cc6ad7c2f85360020d779cc5f1391b98008358f4e4f02f82060020d731393c0be0bd8008edff731393c0be60023b7fdc54e4f02f9800835f96dd7c3c0be60020d731a14e4f02ada0d7857c4e4f02f88470020d7317c4e4f02d1800835cc5f15b4e4be60020d731a75f0be14d800836077317c4e4be60020d7317c4e4ce2f9800835cc5f0f0320536
  | 6, 0, 3 => 0x1cc685393c0a802d80083601729393c0be60020d7317c4e4841b9800835cc6257c4e4f060020d731b85f0f02f9800836014e4f02f84160020d7317c4d4f02f9800835cc4e4f0318306000008c5cc685393c14008357c560f027820600231731a75f1392f9800835cc5f1394649e60020d7319d4e4f02118008ba0d731995f0f060020d7317c488f02f9800835cc5f139444f06
  | 6, 0, 4 => 0x8ae0d731a15f1393c1c00835cc5b5393c02a60020d731bf5f0f02f98007317c4e5152f80b60020d7557c4e4f01fd800835cc685894e4f060020d7317c4e4f03098008ee32731a14e4f060020d7317c4e4f028d800835cc560f02783c600225731aa5f1392f9800835cc5f13940cf060020d7317c4e4f72f9800835cc4e4f02f83c60020d731c05e0f02f9800835cc5f1453c0846
  | 6, 0, 5 => 0x23b779c55f1393c1a0d7317c5011e3c0be70020d7b5a15f1393c1800835cc5f1393e4be68d60d731a15b5393c1c00835cc685393c0a660020d731855f1392f98008c60d731a14e4f060020d7457c3c0be13da31835cc69d7c4e4be7001ed5f1393c0be02d800865cc5f1393c0be60020d731a15f139455800835cc5f139474be60020d7b57c4e4d32f98008357c4e4d52f8206
  | 6, 0, 6 => 0x20d7317c4e4f0281800835c0484f02f82060022e835cc5f0ed2f9800836006ad7c4e4be60020d731393c0a10f1800835cc4e4f02f8906835cc6d9a15b5393c1c00835db5f1393c0be60020d731bd6ad7c2f9a0d7317c4e4f02f88e70020d731c0685391b9800835cc675393c09e60020d7317c530f014d8008ea0d731783c0be60020d8257c4e4f02f980084e0d7317c3c0be6
  | 6, 0, 7 => 0x1cc3c0be14c3c02d800835cc5f0f0210036002318b9cc5f0f02f98007317c4e4f03000b68c5cc5f1393c0be14dc008ba0d7857c3c0be60020d6857c3c053081800731a14e4f002c0968960d731b95f0f02f9c00835e25f1393c0bb60017c3c0be14c2002d8008c9cc665744e4f060021a7317c4e4f02cd8008edc55f1393c08468ee32835cc685393c1c00859cc5f1393c0816
  | 6, 0, 8 => 0x1e25f1393c0ad02d800835cc6797c4e4f060020d7317c4b4f02f9800835cc685393c0a860020d7657c4e4f02f9800835cc5ed393c0be60020d7fdcc685393c1a3b8ca2e7317c3c0be70020d7317c468f02f98008357f5f1393c0be60020d6657c4e4f0081800835e45f1393c0be60020d7317c4e4b71b98007fdcc4e4f02f80b60020d731a13c0530f18008ba0d5f0f0210206
  | 6, 0, 9 => 0x20d731ac3c0be14d800835cc5f0f031c5360020d731994e4f00f1800835cc4f8f02f83c60020d7317c538f02f98008ba0d730f02103c60020d7317c3c0be0dd800835cc5f139454be60022e836005f0f02f98007317c55cf02f80b60020d731a1525393c1800835cc685764e4f0600224835ee5f1392f9800835cc5f1383c0be60020d7317c4e50d2f9800835cc5f115400be6
  | 6, 0, 10 => 0x8ae0d7317c3c0d32f9c007317c4e4f00a80b6001cc5f1393c0c1019800835cc5f1393c0ba60020d731c95f0ea2f9800835ee7317c404be60020d5f9393c0be081800835cc5f1393c0bf60020d7b57c4e4f02f9800835cc5f1392f82860020d7317c4b11e2f9800835cc5f1393c0cc600232731743c0be14d800835cc7097c490f060020d731a15f1573c1a318ba0d7317c3c0be7
  | 6, 0, 11 => 0x20d7317c2106e14d800779cc5f1393c00b60020d731895f0f014d800835cc5f1393c0c960023b835e95f1392f9800835df7317c4e4f060020d731a14e4f0025800895cc6857c4e4e76001cc5f13a3c0be0218008357c3c0be14c2060020d7319d4e5192f9800835cc5f13933c6260022e861cc5f0f02f98008ba0d7b97c388be600232731a14e4f002d800835cc5f1393c0826
  | 6, 0, 12 => 0x22e835cc5f0f02f5800835ff731393c0be600232801744e4f02f98008ba0d5f0f02dc206001cc5f1393c08402d80000231805393c0be5002315f1393c0be081800881cc5f1393c0be600232731bd5d0f02f9800835cc5f0f72f85360020d730f02f8530f1800835cc5f0f02dc0360020d8056d4e4f0211800835cc5f1393c05d60020d7317c4e4f0301800835cc689393c0be6
  | 6, 0, 13 => 0x231731393c0be0f18008ee32805393c0be60020d7317c3e4be14d800835cc5f1573c0be60020d731a14e4f00e5800835cc5f1683a8be60020d7adcc5f0f02f9800835cc5f14d3c0be60021e7317c4e4f02cd800835cc5f1393c0ae60020d785393c0be0f1800835cc5f1394606e60020d7897c4e4f02b5800835cc4e46e0f03060020d7317c3c4be00d800835cc685393c04e6
  | 6, 0, 14 => 0x20d789915f1393c1800835cc675392f86e60020d731ae4e4dd211800835bd5f0f02f82060020d7318e4e4f02f9800835f67a5cc5f0be60022e7317c3a8be02da27835cc5f1393c0be70020d731a15b5391b98000020d731b9684f05835cc5f1393c0be20de21835cc6857c4e4f070020d7319e4e4f02f98008ba0d730f02dc3c60020d731864e4be1a1800835cc6e5a75f0be6
  | 6, 0, 15 => 0x20d731935f1391b98007357c4e4f02f80a60020d731bd3c0be0f1800835cc5f1393648460020d7317c4e5132f98008ca0d731a14e4f060020d731a15e5393c1800835cc5f1393c02a6001cc5f0f0350be02d8008c9cc4e4f02f83e6001cc701a14e4f002d8008c60d805393c0be60020d741cc5f0f02f9800835cc5f1673a8be60022e835cc6857c3a9800835393c0840f0206
  | 6, 1, 0 => 0x20d7317c4e4f0191800835cc5f1694e4f060022e835cc5f0f02e1800835cc5f1394306e60020d815a15f1393c1800835fc7317c3c0be60022e835cc679393c1a0d7317c4e4f02f84478ca0d731ca685393c1c00895cc5f13939cbe60020d819915f1393c180084dcc5f0f02f80360020d7313f3c0be0d9800835cc5f1412f86e60020d801393c0be0f1800835f97257c3c0be6
  | 6, 1, 1 => 0x20d7317c454be14d8007317c4e4f02dc0b60020d7317c4e4be04d800835cc5f1393c08460020d731393c0be1a5800835ee4e4e22f83c60017c3c0be0800b021800835cc5f1394486e60022e835cc66d7c3c1800835cc684f02a05360020d7317c4e51e24d8008357c4b0f02f82060020d7318f4e4f0211800835cc7117c34cbe60020d731925f1393c1800835de7317c4e4f06
  | 6, 1, 2 => 0x22e8357c2f86e081800835e27317c4e51560022f835cc5f0f02dd800835cc5f0fa3c0be60020d7317c2f86e00d8008ba0d7317c3a8be60020d5f1393c0be035800835cc62d393c0be6001cc5f13939cbe011800730f02f83c02c086835cc6e57c3c0be14dc00835ed5f0f02f85360020d7312c3c0be0f18008edc55f1392f86e600225835cc5f1394618007157c4e4f02f8006
  | 6, 1, 3 => 0x22e835cc2f86e0f18008ba0d7317c3c03068860d7317c4a0f02f9c00835cc6c57c4e4f060020d8157c4e4f02f9800835cc6c97c4e4f060020d7317c3c0c914d8008b9cc5f1313a8be60020d731a14fd393c1800835cb5f1393c0be60020d7317c4e4be1b58008b9cc5f1653c0be6001cc6857c4e46e02d800835cc5f0f0350be60020d731c0685393c1800835cc5f139438be6
  | 6, 1, 4 => 0x20d731a13c0531398008357c4e4f02f86b600000835cc5f0ea2dd400835cc6857c4e519600235731985f1393c18008ea0d731a14e4f060020d7fdcc3c0be14d8007317c3c08414c0b68ca0d731bb4e4f02f9c00835cc701a13c0d360020d7317c3c0be1198007317c4e5192f80b68ba0d7317c3c0be109c008c20d7317c3a8be60020d731c0484f02118008357c4e4f42f8196
  | 6, 1, 5 => 0x20d7ddcc5f0f02f9800835cc6517c4e4f068860d731c05f0f02f9c00835cc6b97c4b0be60020d7317c4e51834d800731393c03c0c00b60020d7317c4e4f02dd8008ba0d7a5cc5f0be60020d7317c4e4f012d800835cc4e4f02f8a260020d731a14e4f02e5800879cc5f0f02cc5360020d7317c4e49816d800835e25f0f02b45360020d731704e4f02f98008357c3c0be080086
  | 6, 1, 6 => 0x20d731a153d393c1800835e15f1573c0be60020d5f16834cbe081800835ee6957c4e4be6001cc6856d4e4f002d800835cc6d5ac4e4f060022e835cc6717c3c18008357c404f02f82060020d731ae4e4ec2f9800879e15f1393c0b360020d7317c511393c1800835cc3c0be0f00860020d7317c4e4f12f98007317c4e5183c00b60020d5f1393c0be049800835cc5f1393e0be6
  | 6, 1, 7 => 0x2257317c4e4be1c58008ba0d7319e3c0b760020d5f139388be045800835cc5f1303c0be60022e835cc69d7c2f98008ca0d731a13c05360020d7317c3c0d32dd8007319d4e4f02f80b60020d8056d4e4be1b9800835cc6dda14e4f06002297317c4e4f02f9800835b95f0f02f82068ca0d731a1645393c1c00835cc5f0f014c2a60020d7317c4e5163c1800835cc5f1392f8356
  | 6, 1, 8 => 0x20d7317c4e4be1bd800731935f1393c00b60020d731a15f1391b9800835cc5f1392f82960020d7316834cbe0f1800835cc5f1393c0326002257317c39cbe14d800835cc404f02f83c60020d731a05f1393c18007317c4e4be1b80b60020d5f1393a8be081800835cc4e4d62f83c60020d805935b5393c1800835cc5f1403c0be6001cc5f1394789802d800835cc6859d4e4f06
  | 6, 1, 9 => 0x1cc5f1393c0be00980086dcc5f1393c0be60020d811cc5f1393c1800879cc6617c4e4f060020d7d97c3c0be0818007317c4e50c3c00b6002227317c4e4f02f9800835cc4e4ea2f83c60020d731393c0990f1800835de7317c3c053600232835cc665393c18008ba0d731ab5f0be60020d7317c4e51c3c18008b9cc5f1553c0be60020d731b93c0be0f1800836015e5393c0be6
  | 6, 1, 10 => 0x20d7317c4e5183c1a0d7457c4e4f02f84f70020d731393c03c0c1800835e15f1393c08460020d731ae4e50c375800835cc5f14a4e4f060020d730f035cbe0f1800835f6730f02f83c6001cc5f139448f002da36835cc5f1393c0be70020d7317c4e51e3a5800835392f86e0f02060020d7317c3c08414da2b895cc5f1393c0be70020d5f1393c030081800835cc5f139464be6
  | 6, 1, 11 => 0x20d7c1cc5f1392f9800835cc63d392f86e60020d731c0684f014d800835cc6856d4e4f060022e7317c3c0be155800835e25f1393c08a60022e835cc5f14c3c1800835cc5f0f02f84d68560d7317c4e4f02f9c00835cc5f16234cbe60023b715a15f1393c1800835cc5f1682f87760020d7a57c4e4be081800835cc6b1673c0be60020d731ae4e4be1d58008c5cc5f1393c0846
  | 6, 1, 12 => 0x1cc5f1393c0b3015800835cc6f57c3c08460020d7317c4e4be1b9a328adcc5f1393c0be70020d781cc5f1393c18008b97c3c0be0800b60020d731a15f0f000d800835cc5f1394789860020d7a5cc4e4be0f18008c9cc6ad744e4be60020d809cc5f1393c1800835cc5f1393f4f06001cc5f0f02f80b00d800835cc5f0fb2f84c60020d7319d4e4f02f9800835e25f139440f06
  | 6, 1, 13 => 0x20d7317c4e4eb2f9800835cc701a1490f060020d7317c4e4ef2f9800835e15f1393c09e60020d7317c504f02f9800835cc64d7c4e4f060020d7317c514f02f98008357c59cf02f82060021f7317c4e4f02f98008ba0d6857c3c02060020d5f1283c0be03d800836005f1393c08460020d7317c5609e1b980000232801393c0be50020d69d7c4e4be0818008edfe5f1393c0be6
  | 6, 1, 14 => 0x8ba16835cc5f0f02f9c00835cc685393c02360020d7317c3c0be10d8008720d731a14e4f060020d7b97c4e4e2211a0d731a15f1393c04570020d7317c3c0b714d800835cc4e4f02f82760020d731673c0be0f1800835cc685724e4f060022e835cc684f00f1800835ab5f1392f82060020d731a74e4be0f1800835cc659393c0be60020d7317c4e50c3c18008b9cc3c0be0f00b6
  | 6, 1, 15 => 0x21e835cc5f139465800879dd7317c4e4f060020d731c0484be1b9800835cc6bd7c4e4f06001cc5f0f02100b0218008edc55f1393c0be6002328b9cc5d0f02f98008ba0d731ac3c0be60020d731ab4e4be0f1800835cc5f12c3c084600232836004e4f02f9800835d47317c4e4f060020d7317c3e0be14d800835cc5f139448f060022e88dcc5f0f02f98000023b7fd393c0be5
  | 6, 2, 0 => 0x22e835cc6257c3c1800731a15f1393c00b60020d75d7c4e4f02f98008ba0d5f0f02f82060020d7bdcc5f1393c1800836016856d4e4f060020d7317c4e51e2c1800835cc63d393c0b360020d5f14c4e4f0081800835cc6857c1b85360020d5f13c3c0be081800835cc5f0f02f80360023b835ff4e4f02f98008056d4e4f02f80b60020d7e5283c0be0f18007317c2f86e14c0b6
  | 6, 2, 1 => 0x835cc5f1393c0be115c00731ae4e4dd2f80b60022e5f1313c0be081800835cc5f0f02f86760022e835cc3c0be0f18007317c4c4f02f80360020d7317c5a8f02f9a31879cc5f1393c0be70020d731995f1391b9800835cc531393c03c60020d731c0490f02f98008ba0d7317c2106e68c5cc5f139478f02f9e0d745cc6857c4e4f070020d7317c464be14d800835cc5e9393c0be6
  | 6, 2, 2 => 0x20d7b57c59cf02f9800835cc6e5a14e4f060020d7317c3c0be1598008b9cc4c4f02f83c68ca0d731393c0be1f5c00835cc5f1183c05360020d685393c03c081800835ff7d9cc3c0be60020d730f014c3c0c1800835cc6b9a14e4dd60020d5f1393c0ad0518008357c4e4f02f8156001393c0be0f02002d80087a0d7319d4e4f06001cc5d1393c0be005800835e15f139464be6
  | 6, 2, 3 => 0x20d7317c4789814d800835cc6117c4e4be6002325d1393c0be081800835ac4e4f02f82060020d731955f1393c1800835cc674f02f85360023b835de5f1393c18008b9cc5f0f02f80860020d7317c3c084021800835cc6856d3c05360020d7317c4e4f00b9800835cc63d584e4f060020d731a1601393c18008620d7317c4e51e60020d7b97c4e4be1cda0d7317c4e4f02f8887
  | 6, 2, 4 => 0x1cc5f1393c0be02d800835cc5f16834c84600231731a15b5393c180084dcc5f0f02f85160020d731935f0f014d800835e1675393c0be60020d731a163d393c1800835cc5f1013c0846835cc6859f5f1393c1c00835cc5f139428f060020d7317c4e4f0215800836015b5393c0be60020d7fde9731392f98007318f4e4f02f80b60020d7317c2f86e14d8008357c4e4f0310176
  | 6, 2, 5 => 0x20d7317c4e4ea2118008c5cc5f1392f86e60020d731393c0b40f1800835cc5f1514e4f06001cc5f16e4e4f02f9800835cc5f13942cf060020d7317c585392f9800835cc5f10c3c05360020d7317c4e4be1e9800835cc6857c4e4f060023b5f1393c0be0898007317c560f02780b60020d7857c4e4be1b9800835cc6e57c3c08460020d7317c414f0279a32885cc5f1393c0be7
  | 6, 2, 6 => 0x20d731ae4e4dd2f9800835cc5f1123c05360020d5f1392106e081800835cc5f1393c065600232731794e4f02f9800835895f1393c020600231731935f1393c18000020d7319e4e4f050022e835cc6797c3c1800835f6779cc5f0f060020d7317c34cbe1098008ba0d731a13c0a860022e835cc5ecf02f980083dcc4e4f02f83b68ca0d731a14e4f034dc008ba0d7317c2dc6e6
  | 6, 2, 7 => 0x20d8017c4e4be1b9800835ee7217c4e4be60020d731894e4f00f1800835cc691a14e4f060022e835ed5f0f02f9a348c5cc5f1393c0be70020d731bd5f0be1b98008357c4e4f03082060023b7157c3c0be14d800835f67317c3c084600226835cc5f0f02f9800835cc68d393c0be60020d4e4f02f83c0818008ba0d7317c454be60020d7317c4e51b3c1a32835cc685394a0f07
  | 6, 2, 8 => 0x20d7317c4e51e2d980084e0d5f0f02f82060020d7cd7c4e4f02f9a31835cc64d7c4e4f07001cc701213c0be02d800835cc68539424f060020d7a5de7317c4e58008ba0d7317c3c08260020d7b97c4e5102f9800835cc6b9774e4be60022e835cc5f0f02e9800835cc6c1a15f13960020d7317c4e4d92f98008ba0d7317c3c0bf60020d731392106e0f1a32835cc685393c0847
  | 6, 2, 9 => 0x239835cc5f0f02f9800835cc60cf02f84e600213835cc3c0be0f1800835cc5f1583c09160020d7317c400f02f9800731a15f0f014c0b60020d7318f560f0279800835cc4e4f02f81e6002257317c59ce72f9800835e97317c4e48460020d7318f4e4f02f98008357c4e4f0280206835cc67d7c4e4f02f9e0d7317c4e4f02f88b70020d731c0685213c1800835cc4e4f02f82c6
  | 6, 2, 10 => 0x20d731a75f139211800731995f1393c00b60020d80dcc4e4f02f9800835cc63cf034cbe60020d7317c4e4ea2dd8008ba0d7fdcc3c0be60022e7317c3c08402d800835cc685393c08d60020d7317c52d393c18007317c2f86e02c0860020d731a65f1392f9800835cc5f1583c09e60020d7e57c3c0be161800835cc700f02f85a60020d7317c4e4f02f9800835cc5f12c2f86e6
  | 6, 2, 11 => 0x20d7317c4e4f0285800835cc5f139354be60022e835cc678f02f9800835cc5f1393c03160020d7317c4e5062f9800835e271d7c4e4f060020d685393c0a8081800835ee5f139448e260020d7317c3c0be0418008ba1e7317c3c0b360020d731a15c5393c1800835cc6697c4e4f060022e835e25f0f02b5800835ed6b1393c0be60020d7317c59cf0211800895e87317c4e4be6
  | 6, 2, 12 => 0x20d731a84e4f02f98008357c4e4f030cbe60020d73139454be0f1800835cc701213c0be60020d8056d3c0be14d8008ca2e835cc684f060023b7757c4e4f02f98008ba0d7317c3c02a60020d731a15cd393c1800835cc5f1392f85c60020d7317c4e4f02f1800835d35f1392f86a60020d5f139454be081800835cc6c17c4e4be60020d7317c560f02dd800835cc6ad7c4e4846
  | 6, 2, 13 => 0x20d7318a4e4f02f98008c6015b5393c0be60020d7317c3c0be141800835cc5f158490f060020d7317c4e4be0d18008ba0d779cc5f0f060020d731a15f12f3c1800835cc6857c3c053600232835cc6ad392f9800835cc6d1393c0be60020d7b5393c0be0f1800835cc5f1392f85e6001cc5f0f02f85302d8008ba257317c39cbe60020d7317c3c0be185800835f95f1283c0846
  | 6, 2, 14 => 0x20d7317c4e5043c180085dcc5f1393c0be600231731a15f1393c1a25851cc5f1393c0be70020d3c0be14c3c081800835cc5f1393c05f60020d731995f1393c1800835cc5f13e3c0be6002217317c4e4e72f98008b9cc5f0f02dc0b60022e835cc5f0f0211800835cc6b8dd2f85360020d785a15f1393c1800835cc5f0be1b8086001e15f1393c0be02da2e835cc5f0f02f88d7
  | 6, 2, 15 => 0x20d5f1573c0be081800835cc4e4dd2f82660020d731b95f0be1b9800731bd5f0f02f80b60021e5f1393c0b30818008b9cc5f1313c08460020d731a14e4f0005800835cc5f1012f86e6002257317c4e5172f9800835cc5f11e4049860020d731b96856d3c1800835ff4e4f02f82060017c4e4f02102002d800835cc63d39478f060020d7317c58cf02f9800835cc6097c3c0be6
  | 6, 3, 0 => 0x20d731393c0ae0f1800835cc5f11e34c9e60020d7318f3c0be14d800835e24e4f02b43c60020d731894e4f01f58008ba0d731c0684f060020d7317c4e4f0181800836006857c4e4f060020d731b964d7c3c1800835cc5f9393c0be68ca0d731a15b5393c1c00895cc6b13939cbe60020d7317c3c0ea2dd800835cc6f5a15f0f06001cc4e4f02103c02d8008017c4e4f02f80b6
  | 6, 3, 1 => 0x20d7d9cc5f0be1b98008b20d7317c3c0be60020d7317c4bcf02f9800835cc4e4f0314be6001ee5f139388be02d800835cc5f1393b4be60020d7317c3c0be14d8008ca0d685393c02060020d7597c4e4f02f98008357c4e4f00a8206835cc5f139464be211c00835cc55cf02f83c60022e835cb5f0f02f98008ba0d7317c2f86d60021e731393c0b30f1a31835cc6857c4e4f07
  | 6, 3, 2 => 0x2398c5cc5f0f02f9800835de5f1393c02060020d731a15f12c3c1800835e15f1393c0be60020d789cc63d393c1800835cc4e4f00f02a68420d7317c4e4f02f9c008397c4e4f02f81f60020d7317c51cf02f98007317c4b0f02f80b60020d7317c4e46e0c18008ea2e835cc684f06002255f13939cbe081800835ee6857c4e4e2600232731744e4f0211800835cc6b1393c0846
  | 6, 3, 3 => 0x20d7317c4e4be0698008357c4e4f02f83a600231731a14e4f02f9800835cc5f167460f06835cc675393c0be211c00835de731393c03c68b60d7317c4e4f02f9c00835ce731393c0be60022e835cc5f0f12f98008357c4e4f021020684a0d7317c4e4f02f9c00835cc61d7c4e4f06002257313939cbe0f1800731a15f0f002c0860022e835cc5f0f02dd8008c5cc5f1393c0be6
  | 6, 3, 4 => 0x8c60d7317c4e4f02f9c008b9cc5f0be1b80b60022e8357c3a8be081a398c60d7317c3c0be78ce0d731a15f1393c1c00835cc4e4f02103c60020d8017c4e4f02f98008edf67157c3c0be60020d7317c3a8be00da3b835cc5f1013c0be70020d731c0531393c1800835cc6f57c3c0be60020d731a76856d4e5800835cc701733c0be60022e7317c4c4f02dd800835ee7317c4e5126
  | 6, 3, 5 => 0x22e84dcc5f0f02f980084e0d7317c3c08460020d7b97c4e4e22f9a31835cc685393c0be70022e835cc3a8be0f1800835cc5f1392f87960020d7897c4e5152b5a1e859cc5f1393c0be70020d701a14e4f0081800835cc69d935f13960020d731393c0be1f98007317d4e4f02f80960022e835cc5f0be1bd800835cc5f1672f86e60022e835cc6857c1b9a3b8c9cc685393c0be7
  | 6, 3, 6 => 0x8460d7317c4e4f02f9c00835cc5f1393c01860022e835cc3c03c0c1800835cc6857c3c00860020d731213c0be08d8007317c3c0be02c0860020d731393d4f02f9a167317c4e4f02f88170020d731894e4f00a980083608731393c0be60020d731995f0f014d800835cc5f12c3c0be6835cc5f1393c0be11dc008ede97157c4e4be60020d7317c4e4f00b58008ba0d7317c464be6
  | 6, 3, 7 => 0x2257b57c4e4e72f98007317c5a0d32f80b60020d7317c4e5072f98008ba0d731a15b4f060020d731393d8be0cd8007317c404f02f80b60020d805b95b4f02f9800835cc5f1393c0bd60020d761cc5f139479800835cc5f15a4e4be60020d5f1393c0b7081800835e35f1393c0be6002318057c4e4f02f98008ba0d7317c460f060020d7e57c4a0be1b9800835e55f1283c0be6
  | 6, 3, 8 => 0x22e835cc5f0be1b98007317c4e4ea2f80b60020d5f13d3c0be06d8008ba0d7317c4789860020d731b96857c3c1800835cc4e4f02dc3c60020f835cc685393c1800835cc5f14c4e46e60021e835e15f1393c1800835cc5f1422f86e60020d731a15f16834d8008ba0d7319d3c0be68ce0d7317c4e4f02f9c00731b95f0f02f80b60020d5f1393ccf02f9800835cc6857c404f06
  | 6, 3, 9 => 0x20d6857c4e46e081800879cc5f1573c0b360022e835cc5f0ef2f9800835ed5f1393c08460020d7a9cc5f1392f9a3b8ba0d731a15f0f070017c4e4be1b82002d800835cc6057c3c0be60022e835cc64d7c3c1800836006657c4e4f060020d731b36857c4e5800835cc6857c4e4ea60020d7317c4e515211800835cc6f5995f0f060020d7317c3c0cb1298008c601731393c0be6
  | 6, 3, 10 => 0x2327f9cc4e4f02f98008ba247317c3c0be6835cc5f1393c0be149c00731392f86e0f00b60020d7d9cc6857c3c18007317c4e4f00c00b6002317317c3c0be14d800835ec7317c4e4be60020d731393c0a80a9800835cc5f15d3c0be60022e7317c4c4be1b98007d9cc5f0f02f80b60020d7317c420d32f98008ba0d7317c430f060020d7857c3c0be14d8008ba0d7317c3acbe6
  | 6, 3, 11 => 0x20d7fdde731393c1800835cc6217c4e4f060023b8b9c55f0f02f9800835cc66d7c4e4f060020d7317c54cf02f9a0d731a15f1393c04270020d5f0f021053081800835cc6f9a14e4f060020d7317c578f02f9800835cc5f0f02f80860020d731a14e46e0f18008ba0d7317c448f060023b7297c4e4f02f98008357c4e5192f82060020d7317c4e4f02e1800835cc6b139460f06
  | 6, 3, 12 => 0x20d5f139460f00818008360b7317c3c0be60020d7a5cc6857c4e58008c9cc5d1392f86e60020d7317c404f02f9800835804e4f02f81d60020d731ac4e4be1b9800835cc3c08414c3c60020d7317c4e4d62f9a0d815cc6857c4e4f070020d4e4f00f030081800835cc5f1463c07b60020d8017c3c0be14d8007a5cc5f1392f80b60020d73139464be0f1800835cc5f1393c0636
  | 6, 3, 13 => 0x20d73139460f00f1800835cc5f0f02f8256001cc69d7c4e4be02d800835cc5f16734cbe60020d675393c0be081800835cc6cd7c4e4be60020d7317c4e4ea2f9800835a15b5393c02060020d7317c4e4f0265800835cc6d97c4e4df60020d805a75b5392f9800835cc5f1393f0f060020d731b95f0f02f98008ba1d7317c3c0be60020d7fdcc4e4f0211800835cc5f16834cbe6
  | 6, 3, 14 => 0x20d7d9cc5f0f02f9800879cc5f13945cf060020d731895f1391b9800835935f1393c02060020d7317c50cbe199800835cc6d57c4e4f060020d731a15f1673c18008357c4e4be1b82060020d731a76857c4e5800835cc6e5a13c0be60020d5f139478980818007317c59cf02f80b6835cc5f1393c0be125c008b9cc6857c3c00b60020d7b97c388be14d800835cc5f1573c0846
  | 6, 3, 15 => 0x2257317c4e4e7211800835cc5f13928c6e6835cc5f1393c0be109c008c9cc6a9393c0be60020d7317c3c09e1158008357c4e50c3c02060020d731392f86e0f1800835cc6ada15f13960020d801bd5f0f02f9800835cc5f1393c0306835cc685794e4f02f9c00835cc4e51e2603c60020d731c35f0f02f9800731ab5f1392f80b68ba0d7317c3c0be115c00835cc5f0f035cbe6
  | 6, 4, 0 => 0x20d7a5cc5f1392f9800835f96857c4a0f060020d7317c4e4f0059800835cc5f139478df6835cc63d393c0be211c00835cc5f139334be60020d73139430f00f1800835cc5f1573c09e6001cc5f1393c8be01d8007e57c4a0f02f80b600232731a1661393c1800835cc685393c03060020d5f139448f00818008b9cc6f17c3c0be60020d7317c4a0ea2f9800835cc64d393c03c6
  | 6, 4, 1 => 0x1cc5f1293c0be02d8008b9cc5f0f02f80b60020d731c16857c3c1800835cc6717c4e4f06001cc5f14c4e4f002d800835cc7017c3a8be60020d7317c4e51e3918008ba0d7317c3c08560022e836015b4f02f9800835cc4e5123c03c60020d7e9cc5f0f02f98008fa0d7257c3c0be600232835cc4e4f00a9800835cc635393c0be600213835cc5f0be1b98008960d731ac4e4be6
  | 6, 4, 2 => 0x20d7b97c4b0e22f9800835cc729a14e4f06000008ba0d7319e3c14006857c4e4f00800b60021e7317c4e4f021d800835cc685393c04160022e835cc5f0ea2118008357c4e4f02f88060020d7319e4e4f02dd800835cc5f1673c0be60022e835cc6857c3c1800835cc5f1573c0b760020d731a75f1392f98008357c3c0be0800360023b715393c0be0f1800835cc5f1393c0c86
  | 6, 4, 3 => 0x20d731bb685393c1800835cc5f1393f8f060020d731a14e4a81b98008ba0d3c0be0f02060022e731a15f1313c18007317c3c0be27c0b60020d731ab5f1392f9800835cc5f1393fc7860020d7b57c4e5183c18008ba0d731ae374be60020d7317c3c0be1f1800835cc3c0be0f00360020d7317c3a8be279800835cc5f139408f060023a835cc5f0ea2f9800835cc5f13b3c0be6
  | 6, 4, 4 => 0x20d7c57c4e4f02f9800835cc6b13934cbe685a0d731a15f1393c1c00835e65f1393c0be68c6257317c4e4f02f9c00835ed5f1392f86e60020d7e57c4a0f02f9800835cc5f1393306e60020d73d393c0be0e5800836047fdcc4e4f06001cc5f1393c0be1018008c9cc661393c0be60020d7b97c4e4ee2f9800835cc6e9393c0be60020d7e5cc701a13c1800731a14e4f00f00b6
  | 6, 4, 5 => 0x20d7317c3c0be091800851cc5f1392f86c600232731a15d1393c1800835cc6857c498f060022e835cc63cf02f9800835cc6b1a14e4f060020d7317c3a8be14d800835cc5f157464be60020d731704e4f0211800835d27317c4e4be6001cc6b1393c0be02d800835a1601393c02060021e7317c4e5192cd800835cc701393c02a60020d7317c3c0be071800835cc5f0ea2f8b76
  | 6, 4, 6 => 0x22e835cc5f0ea2dd8005f1393c0be0800b60020d7317c3c0be0e1800835cc5f1393c04860020d5b5393c0be031a378c5cc5f1393c0be700231731b95f0f02f9800835cc5f1293c0be60022e835cc5f0f02f98008ede85f1393c0be60020d789cc5f1013c18008357c2f86e14c2060020d7317c531393c1800835cc7057c3c0be60020d7317c4f0f02f9800835cc5f1423c0be6
  | 6, 4, 7 => 0x21e7319d4e4f02cd800835cc4e4f02f80e600223835cc6b9392f9800835ff731392f86e60022e7317c4c4f02f98007317c4e4841b80b68ca317317c4e4f02f9c00731895f1393c00b60020d6857c4e4f0081800835cc2f86e14c3c6002328017c4e4f02f9800835cc5f0f014c3060021d835e25f1393c18007317c488f02f80b6
  | 7, 0, 0 => 0x20d7317c4e4f02108170020d731bd5f1393c0be70020d7e57c4e4f02f82070020d5f1393c0be0800b700216835cc5f1393c0be70020d731c55f1392f86e70020d7317c4a0f02f853700000835cc685393c03c60022e835cc5f1783c0be70020d731a15f1393c0e270020d7317c4e4f02f85570020d731a15f1392f86e700000731393c0be0f00b60020d7317c4e5243c0be7001cc5f1393c0e22f80b70021e835cc5f1393c0847
  | 7, 0, 1 => 0x20d731393c0be0f03070020d731c05f0f02f85370020d7317c4e51e3c09e70020d7317c5b5393c0be70020d7e5cc4e4f02f83c70020d731393c0be0f00b70020d7317c4e4f02f85170020d7317c5d1393c0847000008c9cc5d1393c0be60020d7317c4e4ff3c084700000835cc6b1393c0be60022e835cc5f1313c0be70020d7317c4e4f02f86270020d7317c3c0be2105378960d7317c4e4f02f86e80020d7317c5a1392f86e7
  | 7, 0, 2 => 0x20d7317c3c0be27853700000835cc6257c4e4f06001cc5f1393c0be02c08700232835cc5d1393c0be70020d5f1393c0dd2f82070020d7317c4e52c3c0be7000008357c4e4f02f82060023b731c55f1393c0be70020d731a15b5393c0be70020d74dcc5f1392f86e70020d7317c4e4f02f84f700223835cc5f1393c0be70020d789cc5f1393c08470020d7317c3c0cb2f85370020d7317c4e5183c0be70020d7317c4e4f039c847
  | 7, 0, 3 => 0x20d7317c4e4f02f8a570020d731393c0dd2f83c70021c835cc5f1393c0be70020d761cc5f1393c0be70020d731935f1393c0be7001cc5f1393c0be2cc0b70020d5f1393c0be080197001cc5f57c4e4f02f80b7835cc5f1584e4f02f845800000835cc4e4f02f83c60020d7317c5c9393c0be70022e835cc5f0f02f83c70020d7317c4e5333c0be70020d7317c4e4f0388be700000835cc5f1392106e60020d7317c4e51e2f8987
  | 7, 0, 4 => 0x22e835cc5f1392f86e70000084e0d7317c3c0be60022e835cc5f0f02f89870020d731c75f1393c0be70020d789cc5f1393c09e70020d805cc5f1392f86e70020d7317c3c0be14c4c70020d7317c4e50c3c0be70020d7317c4e4f0310be70020d7317c4e4f02f89b70022e835cc5f0f02f8ad70020d7b9cc5f1392f86e70020d731a15f1393c0b370020d7317c4e4f02f82378ee0d731a15f1393c0be80022e835cc5f0f02f8207
  | 7, 0, 5 => 0x20d7317c4e4f02f80870020d7317c4e4f02f85a70020d7317c519393c0be70020d731a15f1584e4f078960d7317c4e4f02f80480020d731394c4f02f83c70020d7317c4e4f02f8b27001cc5f1584e4f02f80b70020d7317c4e5053c0be70020d7317c5b1393c0be70020d8057c5b5393c0be70020d731a15f139484f07001cc5f139484f02f80b70020d5f1394c4f02f82070020d7317c4e5123c0be70020d7317c4e4f0384be7
  | 7, 0, 6 => 0x835cc5f139454be60020d731a15f1393c0df7001cc7157c4e4f02f80b700225835ee7317c4e4be70022b835cc5f1393c0be70020d731ae5f139374be70020d7317c4e4f02f8b370020d7317d5f1393c0be70020d7b97c4e4f0388be70020d7317c4e4f02f8a77001cc6857c4e4f02f80b70023b835cc5f1393c084700000835cc685393c0a860020d805cc5b5393c0be70023c835cc5f1393c0be70020d7317c4e4f02f87f7
  | 7, 0, 7 => 0x20d7317c4e51e2f86e70020d731a15f1684e4f070020d7317c5b4f02f85370020d5f1393c0be2b42070020d731805f1393c0be70022e835cc5f0f02f80370020d7317c4e5373c0be70020d7317c3c0be14c5170020d731b95f1393c0be70020d731975f1393c0be7001cc5f1684e4f02f80b700000835ed5f1393c0be60020d7317c5a13934cbe70020d731c56857c4e4f070020d7317c4e5013c0be70020d5f1393c0be0f0207
  | 7, 0, 8 => 0x2317317c5b5393c0be70020d7318f5f1393c0be70020e835cc5f1393c0be7000008357c3c0be14c2068960d7317c4e4f02f88480020d7317c581393c0be70020d731393c0be2b43c70020d7317c4e5213c0be70020d7317c3c0be14c4f70020d731c95f1393c0be70020d7f9cc5f1393c0be70020d731393c0be0f02070020d831cc5f1393c0be70020d5f1393c0be2602070021e835cc5f1392f86e78960d7317c4e5283c0be8
  | 7, 0, 9 => 0x835cc3c0be14c3c60020d7317c3c0e22f85378960d731c05f1393c0be80020d7317c5ad393c0be70022e835cc5f0f02f86e7835cc5f1393c0be1b85380020d7317c4e5183c0e770020d7317c4e5083c0be70020d7317c4e4f02f89670020d7317c561393c0be70020d731ae5f1393c08470020d7317c4e4f0368be70020d731393c0be2603c70020d731865f1393c0be70020d7d9cc5f1393c0be70020d7317c50d393c0be7
  | 7, 0, 10 => 0x20d731c55f1393c0be70020d7317c4e5363c0be78c60d7317c5b5393c0be80020d7b9cc5f13934cbe700000879cc5f1393c0b360020d7317c4e4e72f86e700000835e25f1393c0ad60020d7317c4e4f037cbe70020d731a15f1393c0be78ca0d7317c4e5283c0be80020d7317c599393c0be70022e835cc5f0f02f8a8700000835ff731393c0be6000007317c4e4f02100b60020d7317c5d1392f86e78ca0d7317c4e4f034cbe8
  | 7, 0, 11 => 0x20d7317c4e4f02100b70020d7317c4e5093c0be70020d805cc6857c4e4f0700225835cc5f139478be70020d7317c5a1393c0be7002017317c4e4f02f80b70020d7317c4e4f0390be70020d731835f1393c0be78ca0d7317c4e4f02f88480020d7b9cc6857c4e4f070020d731a45f1393c0be70020d7317c4e4f02f87870020d789cc5f1392f86e700000835cc5f1573c0be600232835cc6b9393c0be7001ee7317c4e4f02f80b7
  | 7, 0, 12 => 0x20d731a16617c4e4f070020d7317c4e5152f8ad70020d731b66857c4e4f0700235835cc6857c4e4f070020d7317c5a0f034cbe700000895cc5f13939cbe60020d731aa5f1393c0be70021e835cc5f1393c0b370020d7317c59d393c0be70020d731c05f1213c0be78ee0d7317c4e51e3c0be80022e835cc6857c4e4f07000008ca0d731a14e4f0600000835cc5f1393c02a60020d7e5cc5f1393c08470022e7317c4e4f02f80b7
  | 7, 0, 13 => 0x20d7317c4e4f02f85b700214835cc5f1392f86e700000835cc5f1393c08460021a835cc5f1393c0be70020d5f1393c0be1b82070020d731393c0be0f03670020d7317c3c0be2cc5370020d7317c4e4f02f88d70022f8ba0d7317c3c0be70020d7317c4e4f03a8be70023e835cc5f1393c0be70020d74dcc5f1393c0be70020d5f1393c0be0801f70022e8960d7317c3c0be700000835de7317c4e4f060020d7317c4e4f0370be7
  | 7, 0, 14 => 0x20d7317c5cd393c0be70020d7317c4e4f03b8be70020d805cc5f1393c0be70020d7317c4e4f43c0be70020d7317c4e4f02f87b7000008ba0d7317c3a8be60020d731393c0be1b83c70020d7b9cc5f1393c0be700221835cc5f1393c0be70020d7857c4e4f02f8b370020d5f1393c0be2a020700225835cc5f13939cbe70020d7e57c4e5283c0be70020d7317c4e4f03748470020d7317c560f02f89e70020d7317c5c5393c0be7
  | 7, 0, 15 => 0x20d7317c560f02f8537835cc5f1393c0be27884800235835cc5f1393c0be70021e835cc6857c4e4f070020d7a5cc5f1393c0be70023b835cc5f1392f86e70020d7317c4e4f02f80070020d731a15f139478f070021e7317c4e4f02f80b700000835cc701a14e4f060022e835cc5f1393c0be70020d7317c484f02f8537001cc5f139478f02f80b7002328ba0d7317c3c0be70020d7317c4e51e34cbe70020d731393c0be2a03c7
  | 7, 1, 0 => 0x20d731a75f1393c0be700230835cc5f1393c0be787a0d7317c4e4f02f80580022e835cc5f0f034cbe70020d7317c4e4f02f89470020d7317c4e4f02f81770022e7317c4e5313c0be70020d7317c4e5313c08470020d7e1cc5f1393c0be70020d731985f1393c0be70020d7317c521393c0be70020d731b65f1393c0be78960d7317c5b5393c0be80020d7317c549393c0be70020d7317c4e4f02f83b70020d7317c4e4f02f8227
  | 7, 1, 1 => 0x20d7317c5a0f02f85370020d731ab5f1393c0be70022e835cc5f0f02f8847835cc5f1393c0be2105380020d731835f0f02f8537001cc5f1393c0e72f80b70020d7317c4e4e734cbe70020d731b95f16d3c0be70020d731a15f1744e4f070020d731c55f0f02f853700000835cc5f1393c0b760022e835cc5f1283c0be7002258357c4e4f02f8207001cc5f1744e4f02f80b7835cc5f1394a0f02f85380020d731a15f0f02f8537
  | 7, 1, 2 => 0x7317c4e4be1b80b60020d7317c4e4f02f89d70022e835cc7017c3c0be70020d7317c4e4f02103c7835cc7017c4e4f02f85388ca0d7317c5b5393c0be80020d789cc6857c4e4f07001cc5f1393c0be02c0770020d785cc5f1393c0be70020d731ae5f1392f86e7001e27317c4e4f02f80b70020d731a15f1393c0e7700225835cc4e4f02f83c70020d731995f1393c0be70020d7317c4e52b3c0be70020d7317c4e4f02f8017
  | 7, 1, 3 => 0x22e835cc5f0f02f89e70023a8ba0d7317c3c0be70020d801cc5f1393c0be70020d7317c4e4f0318be70020d7317c4e4f02608470020d7317c4e4be1b86c7002328357c4e4f02f82070020d819cc6857c4e4f070020d7317c4e4f0398be70020d7317c4e4f02f81b70020d7317c4e4f02b484700000835cc6857c4e46e60020d731393c0be0f03970021e835cc5f1393c0be70020d7317c4e4f02102070020d7317c4e51e3c0be7
  | 7, 1, 4 => 0x20d7b9cc5f139388be70020d7b9cc5f0f02f85370020d7317c4e4f03b0be70023f835cc5f1393c0be70020d7317c5d1393c0be70020d7e5cc5f1392f86e70020d5f1393c0d32f82070020d7317c4e4ff3c0be70020d795cc5f1393c0be70020d7317c4e4be1b80b70020d7317c57d393c0be700232835cc4e4f02f83c700000835cc5f0f02105360020d7317c4e4f02f881700000835cc5f139464be685a0d7317c4e4f02f8848
  | 7, 1, 5 => 0x835cc6856d4e4f060020d7317c541393c0be70020d731a75f16d4e4be70020d789cc5f1393c0be70020d775cc5f1393c0be700213835cc5f1393c0be70020d771cc5f1393c0be700225835cc6b97c4e4be70020d731393c0d32f83c70022e835cc5f0f02f8b770020d805cc5f0f02f85370020d7317c4e4f039cbe700000835cc5f139460f060020d5f1394a0f02f82070020d7317c4e4f02f833700000835cc4e4f00f0306
  | 7, 1, 6 => 0x20d731393c0be2103c70023b7317c4e4f02f80b70020d7317c4e4dd2f86e70020d7017c4e4f02f82070020d819cc5f1393c0be70020d7317c4e4be1b868700000835cc5f1392f86e60020d7317c4e5253c0be700000835cc5f1394789860020d731895f1393c08470020d73dcc4e4f02f83c70020d731394a0f02f83c700000835cc675393c0be60020d5f1393c0be2102070022e835cc5f0f02f85370020d7317c4e4f02f8077
  | 7, 1, 7 => 0x214835cc5f1393c0be70021e835cc5f139478f0700000835cc5f139448f060020d7317c4e4f02f87570020d7313f4e4f02f83c70020d5f1393c0be2782070020d7317c4e4f02f87770020d7317c4e50c3c0dd70020d5f13d4e4f02f82070020d731c04e4f02f83c70020d7c9cc5f1393c0be700000835cc5f139430f060023b835cc6857c4e4f070020d7317c4e4f02f84a70020d769cc5f1393c0be700000835cc64d7c4e4f06
  | 7, 1, 8 => 0x20f835cc5f1393c0be70020d731ae6857c4e4f070020d7317c4e4f02a08470020d7317c478f02f85370020d7317c4e4f02f8977001cc6b97c4e4f02f80b70020d7b9cc5f12c3c0be70020d7317c4e5312f86e70022e835cc5f16d3c0be70020d731ae5f13934cbe7835cc5f16d4e4f02f85380020d7317c4e4f02106e70020d731393c0be2783c7001cc5f1393c8f02f80b70020d731995f1744e4f07000008edc55f1393c0be6
  | 7, 1, 9 => 0x20d731393c0be14c3c70020d789cc5f139478f070020d7317c4e50f3c0be70020d7317c4e4f0340be7835cc5f1393c0be2cc8480023b835cc5f1393c0be70023b835c55f1393c0be700000731a15f1393c00b60020d7317c4e4f02107d7000008ba0d5f0f02f82060020d5f1393c0be14c207835cc5f1393c0be14c4f80020d731393d8f02f83c700000835cc5f0f02f80360021e835cc5f0f02f853700224835cc5f1393c0be7
  | 7, 1, 10 => 0x20d7317c4e4be1b8207001f97317c4e4f02f80b70020d7317c4e4f02f87170020d7317c4e4f02f8aa70020d731be5f1393c0be70020d7317c4e4be1b83c70020d7317c571393c0be70020d755cc5f1393c08470021d835cc5f1393c0be70020d7317c5d0f02f85370020d7317c4e4f02f845700228835cc5f1393c0be70021e835e27317c4e4f07000008ba0d730f02f83c60020d7317c4e4f036cbe70022e835cc5f0f0388be7
  | 7, 1, 11 => 0x20d731ae5f1393c0be70020d7317c4e4f02f89c70020d7317c4e4f23c0be70020d7317c4e4be2606e700225835cc5f1393c08470020d7d9cc7157c3c0be70020d789cc5f0f02f85370020d7317c4e4f02f81d70020d7e5cc6857c4e4f0700213835cc5f0f02f85370020d7317c4e4be2b46e70020d731a15f1393c00b70020d7317c55d393c0be70020d7317c4e4f02f89570020d7317c3c0e72f85370020d7317c4e4f02f8ac7
  | 7, 1, 12 => 0x20d7f5cc5f1393c0be70020d7317c4e4f02f858700000835cc6857c4e4f06001cc5f1393c0dd2f80b70020d745cc5f1393c0be70020d731bc5f1393c0be70020d7a5cc7157c4e4be70020d8017c5d1393c0be7000007317c4e4f02f80b60020d7317c3c0be14c4a70020d731bd5f1743c0be7835cc5f1684e4f02f84280020d7317c4e5153c0be700000836015b5393c0be60020d5f16d4e4f02f820700000835cc5f0be1b8536
  | 7, 1, 13 => 0x20d7317c4e4f02f80570020d5f1393c0e22f82070020d731a95f1393c0be700000835cc6b939374be600232835cc5f1393c08470022e835cc5f0f02f8b370023b836015f1393c0be7001cc5f1393c0be02c0670020d7317c4e4f02f86c70020d731a15f1393c0dd70020d7317c4e4f02f8937835cc5f139478f02f86e80020d7316d4e4f02f83c70023b835ee5f1393c0be7001cd7317c4e4f02f80b7835cc6857c4e4f02f8848
  | 7, 1, 14 => 0x20d7317c4e5283c08470020d7317c4e5273c0be70022e835cc5f1213c0be7001cc5f1394c4f02f80b70022e835cc7257c3c0be70020d7317c53139484f070020d7317c4e4f034c8470020d731393c0e22f83c70022e835cc5f1393a8be70020d5f1393c0c42f82070020d7317c4e5203c0be70020d7317c4e4f02f83070020d7e5cc5f1393c0be70020d7317c4e4f02f83e70020d7317c4e4f02f80b700000835393c0be0f0206
  | 7, 1, 15 => 0x20d731c45f1393c0be70020d731ca5f1393c0be70020d735cc5f1393c0be70020d7317c4e4f02f8bb70020d7317c4e4f02f84170020d79dcc5f1393c0be70020d7317c4e4f0374be700000835cc5f1583c09e60020d7317c4e4f02f868700000835cc5f1393c0be60020d7e5cc5f1283c0be70022e835cc5f1583c0be70023b835cc5f0f02f85370020d7317c4e4cf2f86e700000835cc63d393c0be60020d731a15f1394c4f07
  | 7, 2, 0 => 0x20d731a15f1393c03c70020d7317c5e1393c0be70020d5f1393c0be2cc2070020d7e5cc7017c3c0be70020d7317c5dd393c0be7001cc5f1393c0be0f00b70020d7317c479013c0be70020d731bb5f1393c0be70020d7317c4e4f0348be7002257317c4e4f039cbe70022e835cc7157c3c0be70020d7317c4e4be2a06e70020d7317c4e4f02f81970022e835cc6857c3c0be70020d731c05f1393c08470020d7317c4e4f02f8067
  | 7, 2, 1 => 0x20d731a15f1393c09870020d7317c4e5313c0be700000835cc701213c0be60020d6017c4e4f02f8207001cc5f1393c0be2600b70020d829cc5f1393c0be70020d731393c0be2cc3c70020d731a15f1393c0ad70020d731c26857c4e4f070020d731ae5f0f02f85370020d7edcc5f1393c0be70020d7317c4e4f02788470020d731a15f1393c0207001cc5f1393c0be2b40b70022e835cc5f1683c0be7001cc5f1393c0be0800b7
  | 7, 2, 2 => 0x20d7317c565393c0be70022e835cc5f0f03a8be70023e8ba0d7317c3c0be70020e8357c4e4f02f82070020d7b9cc5f139478be70020d7317c4e4f02f82670020d7d5cc5f1393c0be70020d731a55f1393c0be70020d5f139484f02f820700000835cc6857c3c05360020d7317c4e4f0380be70020d745cc5f0f02f85370020d731a16457c4e4f07000007317c3c0be14c0b6002327317c5d1393c0be70020d731ac5f1393c0be7
  | 7, 2, 3 => 0x20d7317c4e4fb3c0be70020d7317c4e4f02f83c70020d6857c4e4f02f82070022e835ee7317c3c0be70020d731584e4f02f83c70020d7e5cc5f0f02f85370020d7317c3c0be14c0b700000835cc6657c4e4f060020d73139484f02f83c7000008ba0d7317c3c08460020d7317c4e4f03a4be70020d7317c4e4f02105370023b835e25f1393c0be700225835cc5f1392f86e70020d7317c531393c0be70020d5f1584e4f02f8207
  | 7, 2, 4 => 0x20d731915f1393c0be7835cc5f1393c0be21081800232835cc5f1392f86e700216835cc5f1393c08470020d731c54e4f02f83c70020d7317c4e4f02f89870020d731a14e4f02f83c70020d5f1684e4f02f82070020d7317c4e4f02f8ad70020d731c25f1393c0be787a0d7317c4e4f02f88480020d7317c4e4f02f81470022e836017317c3c0be70020d7317c4e4f02f82070020d7157c4e4f02f8207835cc5f139478f02f8848
  | 7, 2, 5 => 0x20d7317c4e5282f86e7835e27317c4e4f02f88480020d731a15f1393c06e78ee25835cc5f1393c0be8000008ba0d7317c3c0b76001cc5f1393c0be1b80b7000008c5cc5f1393c0be60020d7317c4e4d32f86e70022a835cc5f1393c0be700000835e15f1393c0be6002308ba0d7317c3c0be70020d7317c5b5393c08470020d7317c3c0dd2f85370020d731684e4f02f83c70020d7317c4e4f02f8ab700000835cc5f0f02f8536
  | 7, 2, 6 => 0x835cc4e4f02103c60020d7317c4e4f038884700000836005f1393c0be60020d7b97c4e4f02f820700000835cc6f57c3c0be60020d7317c4e4be2106e70020d7317c4e5193c0be70020d731895f1393c0be70020d731ab5f1744e4be70020d731a15f1393c0a870020d7317c59cf039cbe70023b8c9cc5f1393c0be70020d7317c4e51f3c0be7001cc5f1393c0be2a00b70020d7317c551393c0be7000008357c4e4f0210206
  | 7, 2, 7 => 0x20d7317c55cf02f8b370022e8357c4e4f02f82070020d7b9cc4e4f02f83c70020d7a1cc5f1393c0be70020d7317c4e4f02f80c70020d731c05f1392f86e70020d7317c4e4f02f80370020d7317c4e4f02f8b070022e87a0d7317c3c0be70020d8057c4e4f02f82070020d5f1393d0f02f82070022e835cc5f11e3c0be70020d7317c4e4f02f8a6700231835cc5f1393c0be70020d7317c4c4f02f85370020d7317c589393c0be7
  | 7, 2, 8 => 0x20d7317c4e4be1b86670022e835cc5f1743c0be7000007317c3c0be02c0860020d7317c4e4be1b86a70020d7317c4e4be2786e70020d5f1393c0be08017700000835cc5f12c3c0be60022e835cc4e4f02f83c70020d7b5cc5f1393c0be70020d7317c4e4f02f81f7001cc5f1393c0be02c0970020d7317c4e4f033cbe70020d7317c4e4f02f83670020d805cc4e4f02f83c700000835ee5f139388be68ee32835cc5f1393c0be8
  | 7, 2, 9 => 0x22e835e27317c3c0be70020d7317c519393c084700218835cc5f1393c0be70020d7317c3c0be14c2070020d7317c4e4f02f8a870020d7fdcc5f1393c0be70022e835cc5f0f039cbe70020d7317c3ecf02f85370020d7317c3c0be14c3c700225835cc6857c4e4f070020d731393c0be0f03b7001cc5f1393c0c12f80b700238835cc5f1393c0be70020d7317c4e4f02f86e70020d7317c4e51e3c0987002257317c4e4f02f80b7
  | 7, 2, 10 => 0x20d7fdcc715393c0be7000008ba0d7317c2f86e60020d7317c4e4be1b85378960d7e5cc5f1393c0be80020d7317c4e4f02cc8470020d7317c3c0be02c087001cc5f1393c0be02c0a70020d731a14e4f02f8a8787a0d7317c5b5393c0be80020d7317c4e4f02f87d70020d7317c3c0be2605370020d7317c4e4f02107f7835cc5f16d4e51e3c0be80020d7317c525393c0be70020d7317c5d9393c0be70020d7317c3c0be2b4537
  | 7, 2, 11 => 0x20d731ac4e4f039cbe70021e835cc4e4f02f83c70020d731a15f1393c02a70020d7317c559393c0be70020d73139478f02f83c70020d7317c4e4f02f80970020d5f1393c0be0801b70020d7317c4e5173c0be700232835cc6857c4e4f070020d755cc5f1393c0be70021e8357c4e4f02f82070020d789cc5f1393c0ad70020d5f139478f02f8207002327317c4e4f02f80b70020d7b9cc6b97c4e4be70020d7317c4e4f02f8737
  | 7, 2, 12 => 0x20d731a15f1394a0f070020d7317c4e4be1b86270020d7317c4e4f02f84e7001cc5f1394a0f02f80b70020d731393c0c62f83c70020d5f1744e4f02f82070020d7317c561393c08470020d7317c4e4f02f81170020d7317c4e4f0304be70020d731a15f1393c0d370022f835cc5f1393c0be70020d7317c4e4f02cc9e700225835cc5f1393c0be700000835cc5f0f02f8086001cc5f1393c0d32f80b70020d7317c4e5213c0847
  | 7, 2, 13 => 0x835cc5f1393a8be60020d731935f16d4e4f070020d7897c4e4f02f8ad70020d7317c4e4f02f80a70020d731a15f1393c08470020d7897c4e4f02f82070020d7317c5b5392f86e70020d731744e4f02f83c700000835cc6e57c3c0be6001cc5f1393c0be2100b70020d7317c4e4f02f83970020d779cc7157c4e4f070020d5f1393c0e72f82070020d7317c4e4f02f8b6700000835cc5f16834cbe600000835cc5f1013c0be6
  | 7, 2, 14 => 0x20d789cc4e4f02f83c70020d7317c4e5103c0be700232835cc5f1393c0be7000008357c4e4be1b82060020d7317c5e5393c0be70023b8ba0d7317c3c0be7001cc7017c4e4f02f80b70020d7317c4e4f02107878ee0d7317c4e4f02f85380020d731393c0e72f83c70020d7317c4e4f02f88a70020d7317c4e4f02f80470020d731c85f1393c0be70020d731c55f1393c08470021e7317c4e4f02f8b370020d731393c0be0f0337
  | 7, 2, 15 => 0x20d7317c4e4f034cbe70020d7317c4e4f02f8427001cc5f1393c0be2780b700000835cc4e4be1b83c600232835cc685393c0be70020d7317c4e4e22f86e70020d7317c3c0be1b853700000835cc5f1393c0306001cc5f13a4e4f02f80b70020d7317c4e4f02f82a78ca0d731ca5f1393c0be800000835f67317c3c0be60020d7317c561393c09e70020d7317c5a1393c08470020d731c06857c4e4f070020d7317c4e4f02f8877
  | 7, 3, 0 => 0x20d731c04e5213c0be70020d7317c4e4f02f88470020d731ae4e4f0374be70020d7317c4e5123c0e270020d7317c4e4f0344be70022e835cc6b97c3c0be70020d7317c4e5192f8b3700000835e97317c4e4be60020d7317c595393c0be70020d73dcc5f1393c0be70020d779cc5f1393c0be70020d7317c4e5283c0be70020d7317c4e52e3c0be70020d7317c591393c0be70020d7317c3c0be2a05370020d731a15f1393c09e7
  | 7, 3, 1 => 0x20d7317c4fd393c0be70020d7317c4e4f032cbe70020d805cc5f1393c08470020d7d1cc5f1393c0be70020d7317c4e4f02107b700000835cc5f1673c0be60020d731c05f1393c0be7000008ba0d731a15f0f060020d731a15f1393c05370020d7b9cc5f1393c084700000835cc69d7c4e4be6835d17317c4e4f02f8538000008b9cc5f0f02f80b6001cc5f1393c0be14c0b70020d7317c4e5343c0be70020d7317c4a0f034cbe7
  | 7, 3, 2 => 0x20d7317c4e4be2cc6e70020d731c05f0f034cbe70020d7317c4e9393c0be70020d7317c4f5393c0be70020d7317c4e4f02f8b1700225835cc5f0f02f85370020d731c0685393c0be70020d7b57c4e4f039cbe70020d7317c4e4f02f891700000835cc6ad7c4e4be60022e835cc5f1393c08470020d7319d4e4f02f8b370020d7318f4e4f02f89e70020d7317c4e4f0394be70020f835cc4e4f02f83c70023b8357c4e4f02f8207
  | 7, 3, 3 => 0x20d7317c555393c0be70020d5f1393c0be0801d70020d7317c4e4f63c0be70023283601731393c0be700000835f95f1283c0be60020d7317c4e4f02f8b970020d7317c4e4f02f86670020d7317c4e4f02f86a70020d7317c3c0be14c4e70023b835cc4e4f02f83c70022e835f97317c3c0be7835f97317c4e4f02f85380020d731a15f139490f070022e835cc5f0f02f80b70020d7317c4e4f02f89e70023a835cc5f1393c0be7
  | 7, 3, 4 => 0x8ba0d7317c3c0be60020d7317c4e4f02f853700232835cc5f0f02f85370020d731a15f16d4e4f070020d731b75f1393c0be70020d7317c4e5212f86e700000835cc5f14c4e4f060020d6b97c4e4f02f82070020d7317c53d393c0be7001cc5f16d4e4f02f80b70020d7317c4e4f02f8b770020d7317c4e4f02f84c70023d835cc5f1393c0be70020d7318c5f1393c0be70020d7317c3c0d32f89e70020d7317c4e4f00f0307
  | 7, 3, 5 => 0x22e835cc5f1393c0b770020d7317c3c0d32f8537835cc5f139478f02f85b80020d7317c4e51e3c0847000008b9cc5f1313c0be600000835a15f1393c02060020d731ae4e4f02f83c7000005f1393c0be0800b60020d7317c561392f86e70022e835cc5f0f0374be70020d7317c4e4f02f80f70020d731865f1392f86e70020d7317c50d392f86e70020d7319d5f1393c0be7
  | 8, 0, 0 => 0x87a0d7317c4e4f02f9e0d7317c4e51e3c0be78ba0d7317c4e4f02f9e0d805cc5f1393c0be7835ee7317c4e4f02f9c00835cc5f1393c0846835cc5f1684e4f02f9e0d731c55f1393c0be7835cc6857c4e4f02f9e0d7317c561393c0be7835cc5f139484f02f9e0d7317c4e4f02f8b370020d731393c0be0f1a0d7317c4e4f0388be70020d5f1393c0be081a0d7317c5b5393c0be7
  | 8, 0, 1 => 0x835cc5f1393c0be2b5e0d7317c4e4f02f8207835cc5f1393c0be0f1e0d7317c4e5313c0be7835cc5f1393c0dd2f9c00835cc5f1393c0be6835f97317c4e4f02f9e0d7317c4e4f02f80b70020d731a15f1393c18007317c4e4f02f80b6835cc6b97c4e4f02f9e3b835cc5f1393c0be70020d7317c4e4be1b9a0d789cc5f1393c0be7835cc5f1393c0e72f9e0d7317c5d1393c0be7
  | 8, 0, 2 => 0x8ba0d7317c3c0be6835cc5f1393c0be14de0d7317c4e4f02f89e7835cc7017c4e4f02f9e0d7317c4e4f02f8847835cc5f1394a0f02f9e0d7317c4e4f034cbe78ca0d7317c4e4f02f9e25835cc5f1393c0be7835cc5f1393c0be2a1e0d7317c4e4f02f86e70020d7317c3c0be14da0d7317c4e4f02f8987
  | 9, 0, 0 => 0x835cc5f1393c0be6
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
  | 0, 0 => 0xfc007e1e380038e71c607d00f1c638e7e0803c0ffe07871000ffe07fe03c03ffffffffff00fffe0001ffc000007ffffff
  | 0, 1 => 0xf000007fe03ffffff80007ffff0001ffffffffc00000007ff00ffffffffffc03fff8000000000001fffe00003c007e007f0
  | 0, 2 => 0x1c7181f7ffc718e39f82ff0001ffffffffc0000e39f82fff03ff81e1c7fc0007ffffffff0001f81e1c43c3ff81ff80f
  | 0, 3 => 0xff00000000000000007fff800000001fffe003c3c007e007f0f00001f801fc0003f001f878e00000007e1e380038e71c607d
  | 0, 4 => 0xfffffe0001fffffc0f80000710f0ffe07fe03c3c3ff81ff80f0f0ffe000003ffffffffffffffffffe0000003fc0007ffffff
  | 0, 5 => 0xfffffe0001e3fffc718e39f82fff1c638e7e0bfffff80007fffffffe0001e3fffc718000782fff03ff81e1c7ffc0ffe07871
  | 0, 6 => 0xf0f001f801fc3c3c0000007f0000fc007e1e38003f001f878e000fc00001e380038e71c607d000e39c7181f40038e000007d
  | 0, 7 => 0xfffffffe003ffffffffffffff0001fffe003fffff80007ffff0000000000003fff800000000fffe0000003c3c007e007f0
  | 0, 8 => 0xf0ffe00e603c3c3ff81ff80f0f01c600e60083c3ff800780f0f0ffe07fe03c3c00f8007801ffffffffffffffc0000000000
  | 0, 9 => 0xffe00000000000001ff800000ff807f803c003f001f800e000e3807181f40038e01c600d0f01fe00fe00fffc718039f82
  | 0, 10 => 0xf00ffff801fc3fc3ffffff87f0fffffffffffc3fc007e007f00f0ffe07fe03c3c3ff80000000f00000000000003ff81f800e
  | 0, 11 => 0xfff00638e7e0bffc01fe07871fff1c638e7e0bffc0ffe07871fff0063806003fffff81ffffff0f00007fffc3fc3fffffffff
  | 0, 12 => 0xf0f001f801fc3c3c007e00070000e39c0181f40000e71c607d000e39c7181f40000e7006071fffffe3ffe03fffc718e01f82
  | 0, 13 => 0xfffffffffe1ffffc0ffe07871fff001f8001c3fc000000000000fffe000000003c0f8000000000001fffe000000007e07800
  | 0, 14 => 0xfffffffffe1ffc3ff07ff807efffffff81fffc003f07e07f8efff03fffffffc03c0f81f878effffffffffffffc3f001f878e
  | 0, 15 => 0xf1c60000000000007fff80000000038e6003c3c007e007f0f0f0003801e000007001f878e000fc007e1e38000700038782
  | 1, 0 => 0xffffffffffffffc38e71c607dfffffe3fffe3fffc718e39f82ff000038e6003ffc000e00780ff0000000000003fff8000000
  | 1, 1 => 0xf0fe383f19e37ffc7f8e3ff83fffffe38e7ffc0038e0e3987dfff1fe38e7fcfffc71fffffff00f1c7c7181f7ffc718e39fff
  | 1, 2 => 0x38000000000000000700000000000000000fff1fff8fffcc0007e703e7f3fffffe3fffe3c000000fff800
  | 1, 3 => 0xf001f801fc00000070000700000000000000000000000000000001c000003fff818fc180c000e3807001f40038001c000c
  | 1, 4 => 0xe01c7001f03c071f039872000039c0181c7ffffff0007ff000e39c0001f40000071c607d
  | 1, 5 => 0xff0e3838e7e080038e000007d000e380000000000000000000000001c7181c00038071c600cfff1c7c719e080000071c6000
  | 1, 6 => 0x1c0001c00038001c000c00f1c638e7e080038e000007d00000000000000038e71c6000000e39c0001c00038e01c000c
  | 1, 7 => 0xfffc7fe1fc0038e71c607d000e39c0001c00038e01c000c000e3800000000000071c6070000001c7180000038071c007c
  | 1, 8 => 0xff9c7f81ffffffff1c67fffffffe0001ffffc38e7ffffffff0001ffffffc0038e7fff87d00ffffffffffc0038e7fff87d
  | 1, 9 => 0xfffe3fff1e1f7ffc0ffe07871fffe3ff81e1c40038e7fc787d0f0fffc7fe1fc3c3ff81ff80f000fffc7181f40038e71ff87d
  | 1, 10 => 0xf0f0000001fc0003f0000078e00000007e1e3803c007e007f00000000001e000000000000000000000000000000000000000
  | 1, 11 => 0xe0007e0033ffc0f81f807100000007e000000000000000000000000000000038001c078c0001c000e1e083c00f8007f81
  | 1, 12 => 0x3f001f8000000fc00001e00003f001c000cff0fc1f81e1c4003f0000000000000000000000000001f8780
  | 1, 13 => 0xfc00001e00003f0000000000000007e1e000000001f8000000e000701e30000000000780000e00070003003c0ffe07871
  | 1, 14 => 0xff807f9e3ffffff81f87fffffffe0001ffffc3f07ffffffff0001ffffffc03ffffffffff000ffe07ffe3c003f001f878e
  | 1, 15 => 0xffffc63fe7e3bffc718e39f82ffffc638e7e0bffc718ff9f820f0ffe07ffe3c3c3ff81ff80f000ffe07e1e38003f001fff8e
  | 2, 0 => 0xfc007e1e38003f001f878e000e39c719ff40038e71c607d000e39c7181f40038e71c607d000001c001fc0000000000780
  | 2, 1 => 0xfc1c7f9e38003f001f878e000fc007e1e380038e71fe07d000e39c7181f40038e71c607d000001c7f8000003f071f87fe
  | 2, 2 => 0x3fe71fe07d000ff807e1e38000000000780000fc007e1e38003fe71c607d000e39c7181f4003fe0000000
  | 2, 3 => 0x3fe71fe7ff000ff807e1e38003fe71c607d000e39c7f81f40000070007f0000fc007e1e380038e71c607d
  | 2, 4 => 0x7e007f0000001f801e00000007e000700f0ffff80003c03c007e007f0000001f800000000000000000
  | 2, 5 => 0xf001f8001c003c007e0000000f001c001fc003c00000078000f001c0001c03fc0001ff80f00f001f801fc003c000000000
  | 2, 6 => 0xf0f0000000003c00007e00000f00001c001fc3c00000000780f00001c0001c3c03ff81ff80ff00000000000003c007e00780
  | 2, 7 => 0xfffffff801fffffc007e007f0fff001fffffffffc007e007f0fff001f81ffc7c3fffffffffff0f001f801fc3c3c000000780
  | 2, 8 => 0xf0f001f801fc3ffc71fe39ff2fff001f801fc3ffc71fe39f82fff03ff81ffc7ffc007e007f0f0f001f81ffc3ffc01fe01ff0
  | 2, 9 => 0xf0f001ff19fc3c3c007e007f0f0f001f801fc00038e7fc607d000e39c7181f40038e71c607d000001ff18003c3f807fc07fc
  | 2, 10 => 0xf0f001f801fc3c038e71c607df000000000003c3f8e7e007f0f0f001f801fc003f8e71c607d000e39c7181f403f8e0000000
  | 2, 11 => 0xf0f001ffe1fc3c3c007e007f0f0f001f801fc0003f07ff878e000fc007e1e38003f001f878e000001ffe0003c3f8e7fc67fd
  | 2, 12 => 0xf0f001f801fc3c03f001f878ef000000000003c3ff07e007f0f0f001f801fc003ff001f878e000fc007e1e3803ff00000000
  | 2, 13 => 0xff00000001ffc03ffffffffff0000000000000000000000000f0fff9fff9fffc3c007e007f0000e39fff81f7c3ff07ff87fe
  | 2, 14 => 0x7e00000000071c600000fffe0001ffc000000000000000001f8000000000001f8000000001c718000000000e39800
  | 2, 15 => 0xff0001ffffffc000007fff87d00ffffffffffc000007fff800000001f8000000000001f80000000000000000000007e00000
  | 3, 0 => 0xfff1c638e7e0bffc0fffff871fff03ff81e1c7ffc0ffe078710f0ffffffe03c3c3ff81ff80f0f0ffe07fe03ffc0007ffffff
  | 3, 1 => 0x1fffe1c0000007fff800000001fffe000003807fff80c000001fffe000000007fff800fff1c7ffffe0bffc718e39f82
  | 3, 2 => 0xe39fffe000000007fff800000e39ff181f40038e71fe07d000e39c7181f40038e71c607d000e380000000000007fff87d
  | 3, 3 => 0xe380000000000007fff870000001fffe0000038e7fc607d000001f8001c00038e71fe07d000e39c7181f4000000000000
  | 3, 4 => 0xfc007e1e38003f001f878e000fc00000000000007ffff80000001fffe000000007fff800000e39fffe1f40038e71c607d
  | 3, 5 => 0xff9c7181f4003f07ffff8e000fc007e1e38000007fff800000fc007e1e38000000000000000fc1fffe000000007fff800
  | 3, 6 => 0xf0000000000003fe7ffffff000e39fffe1f4000007fff800000fc007e1e380038e71c607d000ff9fffe1f4003fe01f878e
  | 3, 7 => 0xf0f001f801fc3c00007fff800f0f001f801fc3c0000000000000f001fffe000000007fff800f0f001f801fc3c3c007e007f0
  | 3, 8 => 0xe380000000000007ffffff0000000000003c3ff07fffffef0f001f801fc3c3f8e7fffffdf0f001f801fc3c3c007fffff0
  | 3, 9 => 0xfffffe0001ffffffff80007ff00ffffffffffc03fff800000000f000000000000000000000000f0000000000003f00000000
  | 3, 10 => 0xfffe000000003fff8000000fffffe38e7e0bffc718e39f82fffffff81e1c7ffc0ffe078710ffffe07fe03c3c3ff81ff80f
  | 3, 11 => 0xff9c7181f40038e71c607d000000000000003ffff1c600000fffe000000003ffff00007000fffe000000003fff81c000c
  | 3, 12 => 0xfffe07e000003fff800000000fffe0001e0003fff800000000fffe000000003ffff1c607d00fffe00000000038e71c607d
  | 3, 13 => 0xe39c7181f403fff81f878e00fffe0000000003f001f878e00f0000001e00003fe01f878e000fc007e1e38000000000000
  | 3, 14 => 0xf0f001f801fc3c3c007e007f0f00000000000003ffffe0000000fffe000000003ffff1fe7ff00fffe0000000003f001f878e
  | 3, 15 => 0x1fffe000000000000000f0ffffffe1ffbc3c007e007f0f0ffffff19ff7c3c007e007f0f0fffff801fc3c3fff8000000
  | 4, 0 => 0xfc007e1e3803fffffff87d00fffe00000000038e7fff87d000001fffe0000038e71c607d00fffffffe00003fff8000000
  | 4, 1 => 0xfffffe0001ffffc0007ffffffff00000000003c3fffffffff0f0f001f801fc003ffffffff8e00fffe0000000000007fff800
  | 4, 2 => 0xff00000000003ffc718e39f82ff000038e6003ffc0ffe07871ff0ffe07fe03ffc3ff8000000ff01c600e600bfc00f8007801
  | 4, 3 => 0xff00000000003fc38e71c607dff0e380000003fc00071c6000ff00000000003fc0007000070ff00000000003fc38001c000c
  | 4, 4 => 0xff0ff80000003fc00070007f0ff0fc007e1e3bfc3f00000000ff000007e0003fc0000000000ff00000001e03fc0000000000
  | 4, 5 => 0xfffe39ff19ff7ffc007e007f0fff001f800003ffc000000780fff0000000003fc0007e00000ff00000000003fc3fe71fe7ff
  | 4, 6 => 0xff0fc007e1e3bfc3f00000000ff0e39fffe1f7fc38e71c607dff0e380000003fc0007fff800ff00000000003ffff07ff87fe
  | 4, 7 => 0xfffffffffe003ffffffe007f0fffffe07e1e3bffffff1c607dfffffe0000003ffc007fffff0fff001f801fc3fc3f07ffff8e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x26c04b60e500058630c20b40060c21862c0001406a402820000492024a00000c9212483b40032480000ad0000001248194
  | 0, 1 => 0x70000049402cccc9200006ff330000492177ccc00000004df0076dadb6aed001db6a492a20004492db6a40001c9236483b4
  | 0, 2 => 0x1100014510375998308e39f0266000069a5659980000a2950255501bb01e185540005a4d1d555000120141041c12481b780b
  | 0, 3 => 0x770001249512d11124ffff9004400016db4401c1c927e487f47000016921750889b013f879e2200004da16784458671c60fd
  | 0, 4 => 0x99b26c0000bd66640b00000610f0924049402c2c36d809280b0b0924000002ddddb6fffffff7776dbb6df9addc0005b6d5df
  | 0, 5 => 0xaba964000182fba8510a29702aae1c61863c0aaacd300006b6aaa144000180aaa8510000602dd902d20141866740fa402861
  | 0, 6 => 0xb0f248d921fd2c2c9200006f4222b404da1e7888bf012d879e222b400001a784468a51440fd111e38c3083f44468a00000fd
  | 0, 7 => 0xccbb6d6db4c82effffb6dafffbbcdb6db6b52eeeedb00006ffbb8924000112e23fffa492a2088bb6c0000883c2c925a487f4
  | 0, 8 => 0xf09a600c602c3816580b38020e018600c60083c24d800780b0d04b6025e0043400d8007801ffbb6d6db5ffffe249492544b
  | 0, 9 => 0x80db6024a0001012481b7800030db006d802c0836001b000a111e3806183f40430c01860090f01b600de00eba8718031e02
  | 0, 10 => 0x780db76b6b7517c36dc9b784b0f7ffedffeefc3dedb376d3bf0f0db606de02c3c36d81b780b0f0924049402c2836d81b280a
  | 0, 11 => 0xeec00638a740b77001cc05841cce0c63866c0333407ac03820ccc0063006002fefff81b7effb4b6da06dfbd1fc36ddbffddf
  | 0, 12 => 0xd0f249f920fd3434026c00060111a3980183f44440e71460fd111639c3183d44440e6006061cfcdb636de02fbb8518c01e02
  | 0, 13 => 0xddd4bfb25e1877740fec07861ddd02db01418776009480504188f6fe924a8822340fa402820444493fb7e40111004ec07800
  | 0, 14 => 0xdfddbfb6de1af4b7626db006afffb7fb01fbfd99ad4ec07e9effd03ffdbf7feab40fb76adbeddf6fffb7efd7769b95add3d5
  | 0, 15 => 0x88e1c6104280111124befb90044408238e640383c923e487b4e0e0403821c0088870137879e2227c04be1e58888700238702
  | 1, 0 => 0xeef7defbefedbba5c738e34b6eee5d63aefc0bbb8718e39f02eec18638e740bbb8510e29702ee8104208500a23df7a492a20
  | 1, 1 => 0xe1ec703e39c27bf87d8e3ff03fffbee38e7ffd556aa8e399fdfff1ee38e7d8fff871df7dfdf99e1c75552b77ff8718e39fdf
  | 1, 2 => 0x80004000200038000800000004004700000000801040094fff1ffb8ffd8cccc7e623e763efedf63effc2d111248fbf900
  | 1, 3 => 0x107249d920fd04048270400f41000010000100004822000020000001c100003333819dc189c111e2847003f40038011c009c
  | 1, 4 => 0x10410000001042082000101e09c7003f0784e3f0718f6111239c1183d6eeedb70406ff111a29c1003f44448271440fd
  | 1, 5 => 0x661e38aaad4884478e20820fd001e388208080002080000000101619c7183d00038471c609caaa555c7198080010471c6000
  | 1, 6 => 0x111a29c5103f44438851c40dd1168e31c72d244468a41040fd11082104101240078e71c6020101e39c3083d00078e31c20bc
  | 1, 7 => 0x111ebbc75a3f44478e71c60fd111e39c7183f44478e71c60fd111e3986181a44478e71c60fd110c31c7181244478a71c40fd
  | 1, 8 => 0x131fb9c7d83feeefdf71c66ffbbbb6d0411bfddc78e7bef5ff7708216db577d5478e7bef1fd117efbdf7aff4457aef7de9fd
  | 1, 9 => 0xddde3ff71e3f77760fed07869ddde3fb21e1855578efdc78fd1f1fbfc7de3fc7c36dc1b784b191fbfc75a3f4547aef1f78fd
  | 1, 10 => 0xb0b2484921fd088ad0124879e2222404da1e7881c9236487b42022404921e508000000004000022400000800000001248100
  | 1, 11 => 0xe804fe06726652b13f81610004804fe0400000000120000000480024000080b9013c879c2223c049e1e58b489d924ff95
  | 1, 12 => 0x220900048102800bf013f8300202fc04b61e5000bf011d029c552fc1225490400bf000902000009000000000809b013f8794
  | 1, 13 => 0x222fc04fe1e7888bf001b060a222fc04fe1e788836013f850a222f404fa1e7888ad0136879e220f00478127889646a522c2a
  | 1, 14 => 0x232ff04ff9e7eeeffb13f87ffbbbb6c0481bfddcbf05bfd7df7709016db577c89ff6b7fafbe222fd24febe7888bf013f879e
  | 1, 15 => 0xeeefc67fe7e7bbba718f39f0aeeefc63ae7c0bbb9719ff9f022f2ff64fffe7cbc36d81b7c0b2a2ff64febe7898bf493fff9e
  | 2, 0 => 0x322fc14fe1f7888ff233f87be313e79cf39ff4c478e71c64fd113e79c718bf44478e73ce1fd303249c921fd080c9232487b4
  | 2, 1 => 0x222fd1cff9e7888bf053fc79e222fd0cfe9e78447ae73fe1fd111e39c7983f4447ae71d60fd000491cff8400c8ff273f87fe
  | 2, 2 => 0x330921049112c44ffe73fe3fd223ff8cfe9ef888eda33687be222fe04fe1e7844ffe71d62fd111f39c7183f400ffe2092220
  | 2, 3 => 0x40009000000ccffe73fe7ff333ff9cff9ffcccffe71f66ff331fb9cff97fccceda736c7ff332fe14ff1f7ccc7ce71e64ff
  | 2, 4 => 0x8080000000001c1c927e487f4606241f921e51414827e481f44b4925f92042d01c927e483b4404001f920401000004800000
  | 2, 5 => 0xd0f249f920fd303c927e48320b0f249d921fd283c9236487b490f249d100bd21fc92252522b80f248d920ed203c922400220
  | 2, 6 => 0xf0f249b001983c30007e48540f0b249e921fd3c28905a487d4f09209e1013d3c2124c892c40f08001200110383c927e487b4
  | 2, 7 => 0xfbfb6df921fffefedb7e487fff7f249fdb5fffdfc927f6d7fff5f249f935fd7c3db6fedaff4f0f249f921fd3c3c927e487f4
  | 2, 8 => 0xf0fa49fd21ff3fbcf3fe79ff6fef34df9a5fdbbb871fe79f02fdf27ff93ffd7f7c9b7e4d7f5f4f25bf93ffd3f3c93fe49ff4
  | 2, 9 => 0xf0f659ff39fd3c3c927f4c7f4f0f659fb29fd14578e7fce1fd511e39e7183f44578e75c60fd404411ff38403c3f927fc87fc
  | 2, 10 => 0xf1fa69fd31ff7c678e79c64fdf188212411127c3f9e7eca7f4f0fa69f921fd247f9e75c62fd919e39c7183f603f9e2482220
  | 2, 11 => 0xf0f6c9ffe1fd3c3c927f687f4f0f6c9fb61fd189bf07ff879e622fc16fe1e7889bf037f879e404481ffe0403c7f9e7fce7fd
  | 2, 12 => 0xf2fb49fda1ffbcabf05bf87def28901248112bc3ff27ed87f4f0fb49f921fd28bff237f87bea2afc04fe1e7a03ff22490220
  | 2, 13 => 0x334492924b37c01db6b6dabb4004492924a000000000000000f3fff9fff9fffcfeda7f6c7ff515eb9fff87f7cbff27ff87fe
  | 2, 14 => 0x4404816ff44011010479e70004432492494ad1100004925000404493fb6a40001124b7fa900004493d75a00111124aebb900
  | 2, 15 => 0x7700016db577d55124ffff9dd4476dbfffeed111124ffff900444493fffe40111124ffff900444493b6de001110007f6d100
  | 3, 0 => 0xeee5d6baefc0b7752fffff961ddd03fb49e1877752fec978614f4db7fffe42d3c36dc9b780b0f4db696de02ddd124ffffddf
  | 3, 1 => 0x54569bfffe7d151124ffff94044569bfffe481113a4ffff99c444c93fffe421111a4ffff994eee5d7ffffc0bbb871cf3df02
  | 3, 2 => 0x445ebbfffe4811132cffff900515ebbff7a7f4457aef7fe9fd115ebbd75a3f44478e71c60fd005eba924a081555a6ffff9fd
  | 3, 3 => 0x555ebbb6de1a5557aeffff9fd554cb3fffe5255578e7fef1fd555a29fdb47f5547ae7bff1fd551e39e79c3f5542084925049
  | 3, 4 => 0x226fd2dfebe7888bf013f879e006fd2924a801919b4fffff94644493ffff401119b4ffffb00555ebbfffe7f5557aefdf78fd
  | 3, 5 => 0x117ffbd75abf599bf4fffff9e666fd3ffffe7999364ffffd0a662fc16ff5e7998240492540a446fd3fffec0111364ffff900
  | 3, 6 => 0x80f6da924a881ddffefffffff775fbbffff7fddd36cffffd4b772fe16ff5f7ddc7ce79e74ff557ffbfffeff489ffeb7fafbe
  | 3, 7 => 0xf4f6dbfffffd3d3124ffffd40f4f249fdb5fd3d20004925440c4f6dbfffec8313124ffff900f0f6dbfb6bfd3c3c927e487f4
  | 3, 8 => 0x889f3c82080822224912481948889240000003dbff6ffffffef6fb49fdb5ffbd7fbeffffffdf5fa69fdb5ff7d3db6ffffff4
  | 3, 9 => 0xbbfffe924bbfeeeedb00006ff88fffedb6aed223fffa492a2088fffe924a8822336da49280088fb6c900088222bf90090200
  | 3, 10 => 0x88fffe964a8a223fffb4d2ab4eefffebaefc8bbba798e39f02ddffffb25e9877764fec078618ffffe96de8ae3e36d81b780b
  | 3, 11 => 0x99bffdc758bf6667cf71c60fd998925041012623ffff5d6a2088ffff965a88263ffff4d2af498ffff924a98223fffb5d2abc
  | 3, 12 => 0x88fffedfeac8223fffa5b2a20a8fffedb6bed2a3fffa492e2088fffedb6ac8267ffff5d6afd99ffff965a9a6677eff5d68fd
  | 3, 13 => 0xbb9f3dc7993feabfffb7fafbeaafffe96cb8aaabbfdb7faf9eaafb6cdda1efaaafff33fa7beaaafe44fe1e7aaa249012040a
  | 3, 14 => 0xf8fffffb6bfd3e3edb7e487f4f88925200110323ffffedab20c8ffffb24a882efffff7fefffbbffff96db9aeeebf953fc7df
  | 3, 15 => 0xcccdb7fffe403322494925000faffffffebffbebedb7f687fef9ffffff7bff7e7edb7f4c7fdf8fffffb6bfd3e3fffec92e60
  | 4, 0 => 0xeeafe56ff5e7b77fffffffbfdddffffb6de9a7777efffff9fdddcdb7fffe527767cf79e70fdccfffffffec8333fffedb7a20
  | 4, 1 => 0xffbb6d2495bfffe2495b6d5dfff8925249512ff3fffffffff4fcfb6dfdb5fd3bbffffffffbeeeffffb6df8abbb36dffffd0a
  | 4, 2 => 0xff8b25659537fffa79cf3df4bffc9a73cf752fff64fed27c6bff8db726df12ffe36dc9b7c4bff89a724d712ffe24dc927c4b
  | 4, 3 => 0xff89256db552ffe7cf79e74ffff9f3da69d1affe34d79e744bff8d35a69d12ffe6cb79654ffff9b2da4951affe3c959e54df
  | 4, 4 => 0xffbffda6dd9affeedb7b6d7ffffafe56ff5f7ffebf949b564bff8da56ff552ffe36949b544bffab656db5f7ffead9492564b
  | 4, 5 => 0xffff7dffbdfffffedb7f6d7fffffb6dfdb5dafffedb7f6d7fffffb6db4959afff2497f6d54bffc925b49512ffefff7bff7ff
  | 4, 6 => 0xffeff7fffff7fffbfdedb7e4bffdfbfffff7ffff7effdf7cffffdfbfb6df1afff36dffffd4bffcdb7b6df12fffffb7ffd7ff
  | 4, 7 => 0xffffffffffdaffffffffffffffffffffffffffffffffdf7effffffffb6df9affffffffffffffffffffffffffffbfdfffffdf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 576 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wjoin_0_576 : ∀ i, 0 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_576
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 576 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_576 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 576 then wireAt i else 0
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
private theorem z4_c0 : span (Z 4) 8 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok z4_c0
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := z4_b0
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
private theorem z5_c5 : span (Z 5) 20 160 = true := by decide +kernel
private theorem z5_b5 : ∀ i, 160 ≤ i → i < 180 → Z 5 i = true := span_ok z5_c5
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m0_2 : ∀ i, 128 ≤ i → i < 180 → Z 5 i = true := range_split z5_b4 z5_b5
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 180 → Z 5 i = true := range_split z5_m1_0 z5_m0_2
private theorem z5 : ∀ i, 0 ≤ i → i < 180 → Z 5 i = true := z5_m2_0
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
private theorem z6_c35 : span (Z 6) 30 1120 = true := by decide +kernel
private theorem z6_b35 : ∀ i, 1120 ≤ i → i < 1150 → Z 6 i = true := span_ok z6_c35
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
private theorem z6_m0_17 : ∀ i, 1088 ≤ i → i < 1150 → Z 6 i = true := range_split z6_b34 z6_b35
private theorem z6_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 6 i = true := range_split z6_m0_0 z6_m0_1
private theorem z6_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 6 i = true := range_split z6_m0_2 z6_m0_3
private theorem z6_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 6 i = true := range_split z6_m0_4 z6_m0_5
private theorem z6_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 6 i = true := range_split z6_m0_6 z6_m0_7
private theorem z6_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 6 i = true := range_split z6_m0_8 z6_m0_9
private theorem z6_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 6 i = true := range_split z6_m0_10 z6_m0_11
private theorem z6_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 6 i = true := range_split z6_m0_12 z6_m0_13
private theorem z6_m1_7 : ∀ i, 896 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m0_14 z6_m0_15
private theorem z6_m1_8 : ∀ i, 1024 ≤ i → i < 1150 → Z 6 i = true := range_split z6_m0_16 z6_m0_17
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 1150 → Z 6 i = true := range_split z6_m4_0 z6_m1_8
private theorem z6 : ∀ i, 0 ≤ i → i < 1150 → Z 6 i = true := z6_m5_0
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
private theorem z7_c26 : span (Z 7) 30 832 = true := by decide +kernel
private theorem z7_b26 : ∀ i, 832 ≤ i → i < 862 → Z 7 i = true := span_ok z7_c26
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
private theorem z7_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 7 i = true := range_split z7_m0_0 z7_m0_1
private theorem z7_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 7 i = true := range_split z7_m0_2 z7_m0_3
private theorem z7_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 7 i = true := range_split z7_m0_4 z7_m0_5
private theorem z7_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 7 i = true := range_split z7_m0_6 z7_m0_7
private theorem z7_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 7 i = true := range_split z7_m0_8 z7_m0_9
private theorem z7_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 7 i = true := range_split z7_m0_10 z7_m0_11
private theorem z7_m1_6 : ∀ i, 768 ≤ i → i < 862 → Z 7 i = true := range_split z7_m0_12 z7_b26
private theorem z7_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 7 i = true := range_split z7_m1_0 z7_m1_1
private theorem z7_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 7 i = true := range_split z7_m1_2 z7_m1_3
private theorem z7_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 7 i = true := range_split z7_m1_4 z7_m1_5
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 862 → Z 7 i = true := range_split z7_m2_2 z7_m1_6
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 862 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7 : ∀ i, 0 ≤ i → i < 862 → Z 7 i = true := z7_m4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c0 : span (Z 8) 32 0 = true := by decide +kernel
private theorem z8_b0 : ∀ i, 0 ≤ i → i < 32 → Z 8 i = true := span_ok z8_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c1 : span (Z 8) 13 32 = true := by decide +kernel
private theorem z8_b1 : ∀ i, 32 ≤ i → i < 45 → Z 8 i = true := span_ok z8_c1
private theorem z8_m0_0 : ∀ i, 0 ≤ i → i < 45 → Z 8 i = true := range_split z8_b0 z8_b1
private theorem z8 : ∀ i, 0 ≤ i → i < 45 → Z 8 i = true := z8_m0_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446744000693059712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744000693059712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446744000693059712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [11, 5]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [14, 6]⟩, ⟨.and, [4, 13]⟩, ⟨.or, [16, 15]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374607358751719552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340282366920938463463374607358751719552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374607358751719552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374607358751719552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_112352__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340282366920938463463374607358751719552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y false) ≠ renamed (Fin.snoc y' false) :=
    ⟨fun i => (7 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_112352__k11.GateElim.gate_elim 6 renamed false u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y false)) = (fun x : Fin 6 → Bool => (18446744000693059712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z false) = (fun x : Fin 6 → Bool => (18446744000693059712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_112352__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_112352__k11

theorem PEqualNP.Outside.V_meta_112352__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374607358751719552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374607358751719552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_112352__k11.Seven.upper, PEqualNP.Outside.V_meta_112352__k11.Seven.lower⟩
