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

namespace PEqualNP.Outside.V_meta_112746__k11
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
def goal_63 : Nat := 0xfffffeeeffecf000fffffeeeffecf000fffffeeeffecf000fffffeeeffecf000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(1, 33), (2, 18), (2, 34), (3, 19), (3, 35), (4, 12), (5, 13), (5, 21), (5, 37), (6, 14), (6, 22), (6, 38), (7, 15), (7, 23), (7, 39), (8, 12), (8, 24), (9, 13), (9, 25), (9, 41), (10, 14), (10, 26), (10, 42), (11, 15), (11, 27), (11, 43), (16, 18), (16, 24), (16, 48), (17, 19), (17, 21), (17, 25), (17, 49), (20, 21), (20, 22), (20, 28), (20, 52), (32, 33), (32, 34), (32, 48), (36, 37), (36, 38), (36, 44), (36, 52), (40, 41), (40, 42), (40, 44), (40, 56)]
def r1sG : List Nat := [1, 2, 2, 3, 3, 4, 5, 5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 9, 9, 9, 10, 10, 10, 11, 11, 11, 16, 16, 16, 17, 17, 17, 17, 20, 20, 20, 20, 32, 32, 32, 36, 36, 36, 36, 40, 40, 40, 40]
def r2sG : List Nat := [33, 18, 34, 19, 35, 12, 13, 21, 37, 14, 22, 38, 15, 23, 39, 12, 24, 13, 25, 41, 14, 26, 42, 15, 27, 43, 18, 24, 48, 19, 21, 25, 49, 21, 22, 28, 52, 33, 34, 48, 37, 38, 44, 52, 41, 42, 44, 56]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [22144971051568, 7868666877196, 7851538912545, 18739615635474, 22020971569429, 44027997131298, 12180645483800, 12124979273996, 7770267719701, 18778270338069, 18777782357004, 12266763333666, 7783086960658, 18846653424161, 18778201792789, 18846435320112, 22145038094896, 18777782362389, 44054084717592, 7868566220834, 39668655069196, 22020904460565, 44053818249761, 44135370527244, 39630001935649, 18778268899349, 44066970602520, 39655769380129]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 6
  | 5 => 196
  | 6 => 1130
  | 7 => 826
  | 8 => 44
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf544d065ef968238d427eb7dc0ded9d94b911e781b9dd304
  | 5, 0 => 0x4bb6d03248ea7d8246d3d7b9423463cf406c58a54047b856401bf17b3e400e993db30a803c8615a23a16e17639723aa6389811ca37ef6e53370def873396b3fc3108df822cb01b1f2ba2501b2b7a67612b718e242b55c4642882285027d7402127851c8b257edb3a24ab8dd123de72d82393acae22ec2e38212ac5b3210bef42210111c120e0019220304a081fcacef91f44884e1f139f521decd1911c8c2e361c1aa5081b4dbba41a85aaba1a6b5d561974357215726ef0154bee17136f256d12b6d5f2110c81bc10c12e000f34a3500e2457b00b5d0e0d0b14d8aa0a9a2be60a76087b0588b0970524cb04046fbdb103008659025ec81d0208b0e300da57b7
  | 5, 1 => 0xa94ac580a905a175a84ab352a77b858ea705ce58a6bb0a37a48b50a2a0992796a0653c6c9f61bf289f59450e9e30409b9b30e69d9abadc5f9a554163990f63959880b1e2978b25a2974b2f1f973820c392b94ea0905111208d3a7344899d165b89058372869a8cae85ddfa5082df8e8d7f5f1e237e63f3057e3297927b1162ab7a24665a79f16b8d77bed80c771710ad7659f05b7445150870101ca8700d18096e77f8596819e1c76441206762531cc861ef5f476174c6ce611da2ed6050fdc6604faedf5fd9e9c25e56b7345c5df43d5c573ec15b787c9c59e6296159d9ca915856ea3257bccbeb55fd3b79515079bc5026f7de4fdccbc74f29cdb14d2c9e97
  | 5, 2 => 0xfcebf0a5fcbe428afbaebb9cfb38127af75d1342f6bb4aaaf6a358e3f478dc3ef2f2f485f2f2dc26f2db0d1df276d352ee80b1d0edb1bee0eb16a4b7ea0e9618e7b7c1bee727e803e69e142fe57bfc44e34b82dee1528627dec61852d83aa827d769ce4bd70767a3d682eb98d5ef5755d4a92c19d1ae6e3dd156ae94cf618a00cef8c77cce234197cdf227decd2c72c6caf38a42ca15cf62c951738ec8d1ed88c8c74b52c5af8930c5153fa3c50eb80fc45106bcc38e1325c3158424c17d99d9bf531f64be9aeb72be72e73fb90c71eab7d063b9b77318dcb76dbfdfb72c774bb491b55ab0b68054af500badae5ba9dead602530ac035a76ab732be0ab3f1031
  | 5, 3 => 0xfeda51dcfe7f6d0cfe636104fdcf651f
  | 6, 0 => 0xcfb57fe0ceed2df0ce0e7820cb26ec30ca154640c80e6530c3c1ee20bed97cd0b8473b50b845d9d0b38ebe60a450ed20a1f1047095cae8a094735c209447f5108df58de088fc13e0883171b087600ac086d2a680846951a0838a80e076544d30744552d073d06f2073a1e580712e10a06fc084b06b19df906ac1f1606aa83e806a0f18c069cd6c306859ddc05f8968a04acf974045dd3cc045a31c5041ed5b40413870c038203d6035219890337e1d203347537032c26c1031c72af0300d05102e750dd02c7c3f70270f0a7025e5084024b661801d1a7a201cfc985015e878b012e6ae9012911ec01050fb401016d0600d2cec2007a657e003333de00094a57
  | 6, 1 => 0x19ffae0b19807552198014571939724f191cdc0d18fae46918f7901a18a5700017febdff17f3474717b577ad17b01df217a4fc3a1756038a173201d616f4bd9116e7c4d316c82cb91642b0ca15e7266115c7d8c515c180f21575aca914ea855a14d9ca7014ba439b14b67c2e148964fb1456a98c144353ac13d1216f137b04521357029e13416f15130cc59b12eca43512e25bb912b9696b12a2e18d12529928120adf74117c6c9f11647fb010b44504108f86a7108d6dfb105be58b10583fa80f6adb3d0f40c0270f3e842d0f1d4f220e62efad0e38b01a0dff27980dfb1ccd0dd920b80dc9ed240d8980780d5989820d4d0ee80d4965320d3b0df90d024bcf
  | 6, 2 => 0x2a5e4fbe2a14711329e98c4a29b13d06293ab390291e187f29136dc028b2c6c82875243728525c1a2710a2c326d994be26d843e726b7adad264d853d263971db262c23dc250324b124f23b8224a018cd241148c523e2316c23b7c92e2393acae23844d1823714564236fe3412335a38b233463e32332c8b522a8c3ab227d76022226ea7e22094a8b22056e6021ad4121212ac5b320f75b5a20ee334f209e212c209296132080c8032012dee12001fb171ffca32d1fde25e81faaa9621f01a0ae1ef4fbe41eac8e6b1e647e261d7f3d131d5b138f1d3d16731d34d2c11d2f53de1d1fde3d1c67ad571c62aff41c5e45b51c1389a81b69c04a1b671f781a85aaba
  | 6, 3 => 0x3692e3203687f2d835bd609135adb6fc35561907353ea5f834b3e7ec346f8b8f3460a2d134477e94343038db33b1403633a554dc3386b123337d025e3335b1f23334e2be332e550833292e07331d4d4f331535e13214d910321213ce31fe0d0531f93b9e31e189b73198182a3174cb8a317313cb3144511730cf848730cbe07c3093d1833082e2d3306914e6305ceb183059663c3058c065300c4c0b300587042f5ab2ba2eadf68a2e82d8542e81f2c72e672da42e5ce8c32e30d4252e1e3c662df5eb342d77f2592d15b2c82d06d4eb2c6fcbe02c224c902c1706cb2be61b3c2bdc6d1a2bce28e12bc607db2ba593ef2b2d316e2ae09e972abb43152aa7d91c
  | 6, 4 => 0x456a0da9455665ca454a8f0c45178d9044ea626c44bc1bd744a080a44471ded4444ca6ac43ce69ec43ae7f024398e7904397fdec433b7a2342bb22d84158260c411f391140e4399240af250440998d923fd37fca3fc061a43fbde8583fb1f4b13fa14d473f8917d63f6dc2573f658c073f4d2ac13e66698b3e3495853e2197f13e19c86e3e1787fc3d988b833d192f863d0964093ce827fd3ce31c9c3c9b23ae3c998df33c32255f3c0eb80e3bebdee63ae911df3ae7d0a73a947d8d3a590e3d3a3ec4f93a0d2d5f39ddb26639d94ba639d5d0ac396315143882791f383c03dd381b167137e6862037866f1137334e0e372947ae36c989cd36a75b3736a04e4a
  | 6, 5 => 0x52e5fe1d52d83cd952c2bfe9529fba645295d8ff5290449e51e7ed3f51e6a48651d9883e51d53b5d51ce767d51c85018518c985251585e445149c4d650f19bae50d2440450a658f450800a0a5026f7de4fa8ae874fa780704f7b00dd4f4d4ca74f4337e44f05ade74def34be4de972574dddbd3a4dd99c784dd581524dd467a74d9404604d6d785c4d5425494d4ed8184ce7223f4ce105324c90df3d4bb2f3174b6a24814b61e6314b3cfb964b295b844b1d9a554aef72714ae52d904a923ef74a3793cc49d4a192490a157348ee2f9648dc2ce348aa915d4895a3e94864be7f483abf194827a5e4481eb31147e41fba4768e364466710ac45c0774645aa01d4
  | 6, 6 => 0x62697a54615ffae861313ef860fe384b60bfcbf3604a91e86023d3335ff46bb55fce5da45fbd69ea5fb4ab965f98a71c5f83559f5f634dc05e5dcc0f5e1deb845df0df425deb3b935dc0b3195d2a777a5d06d9565ca277bc5c6f92b05c22b63d5b8cab0a5b1c856a5abdb0d15a9fccc95a7c800d5a6d8e54599f16e6598f40cb5979cd845948ee2a592bda1e5918e547591381dd58a952bb586d6b11579e8b14577015745722f9d856d28a0656bf0661569dbf215672e7af56720c04561f94b85605320655d024dc55b48776557ba261555596c0550abdec54d31b0054d02ab75485cacc546fa0ed5448f6175415a57f53d9e8455346aa80531b27ed52f0d9d7
  | 6, 7 => 0x70be493a709f75877094df4c701275936fde726c6fbb97076f8047b06eeef0fd6ea524106e67fb316c6352d66c4d68bd6c1e5d556c0345aa6bdd55766b748c796b564fc86b324e146aed17256ae811116ae617c06ae2d1656aa59c146a937e0a6a77798b69eb9c1569e439ed699eb8cf695fe4d2690203f568f336c768d60ea468d384806814ae6b67b6a333679aee0e6768aae7674c24b8671e27a7671a0cde662d86e865fe35a565c3b99765a6801c6581a1616564cbee6518378f6502e70864cf1649648dba39646c648764678459645c31c964506ced6403955063c441aa63a95cdc638a82046354f8426343286f633f0da662d7517862ab79106269df11
  | 6, 8 => 0x808bda1d8082700e803226f5802683fb801533007fd69ac67fb6138e7f33bddd7eff31c87e3297927e14bd517de4a6ad7d92c6597d5206097d36d36a7d2293997c7b64437c696c817c499e3b7c0129ff7beb928d7b8c09027b10ef017ae098ff7ac4318f7a52c6e97a2ddffc7a0d9b9679fd4a7279baccb27995a453792eadd8792834457920f92c79134aa078eaae9c788e6d497875334a7869facb77a4ca37778651267730f7cf7713dfa776bfe6e57697a14d766b6d2c76603bd67630cf677617859875b1bfe5750a9f4873ce6cb2737be1037358a8ea72e4e7ad7287fa77724acee57237ac4e722597be7206a3bd71c4d2a9715b5fcd71406e98713f41d6
  | 6, 9 => 0x8d92b46a8d8b155c8c66b7398c22ca0a8c17a3398bcca44d8af03ffe8a90f3578a71e7b58a27aab28a0d662289e2b31789b7e9ab89867d5288cc1a6788a54dd58884cad288659a438847cad287be881287bb583487b277288799548b876e5c8d87613c02875c9fc48735fe308733c81786ee53f28654e00085f987dc85e4d3c685a6dfa285a0a7a985972e5d8587a68e855bc94d84eb2ff984d4a58184bd147584a4658f84941dc1846abfbb8427d92283dbee6383d2338383cd53da83b2c97183afcc39839bcb6a833ea17782e5648582b5cbb582b1dc988283249281f8d22381f7e2f181e036f781831c8581694c8881437a598115ff0681029ce380eddcb9
  | 6, 10 => 0x9bbafde49b50b54e9b0878569af1a6d19ab61b029a6f9d909a5088a29a2c86ee99e249eb996f2f4d9941429c993d5a9198c2252c988e8ab4988bdc3d98636bbf98594b849838bfd697eb23e597a3bd98979933ce97620dce975c61c5973574c89728d2d09716d45f9710d803970ee745970528f3969ade58967d50c89629fe669569885d952d84f8949861fc945f04c8945ed84393fa3879938889679387f31393566aa3932a29bb92e3794a92aa26149271bf46923b4d4391f0004291d02bb99193c3f39171fda3913376dd90dff35d90539ba6901f394190057e1c8f2c0d788f1b5b5b8ef934e88ee7445a8ebfe1518e24b6c48e03bf888dd4abe98d97146f
  | 6, 11 => 0xab40d826ab0c0567aabbbd70aa9e0b5faa0c4fd3aa0b27dba9f65c2ca9f38682a93f0c6fa927c778a903b9cba88be59ca8860ce2a791a954a7876473a7402b2ea720c412a71550b8a705ce58a6d91a4fa6ba2feda695aaefa68fadf3a67597d1a645c626a6402e78a60e9a5ba5cab584a5a348c3a55a74b0a54cc840a533cea9a52d92a2a51cb025a40b7e37a3d3b762a3951c9ea37fa95fa34e9104a34c049aa2f7c798a1c2be33a14033bda116c3ada05598a7a03cdbf5a03b1e739f99ae619f90bdbe9f5d440c9f550afc9f28829d9f0723329eb5cfe19e7a808a9e687bc49e0728c79d7d37fe9cd814c89ccb56669c64f7779c3e1d799c2a65bb9bfdc6b8
  | 6, 12 => 0xb7d870d8b7c36885b74203acb6ee64e1b6d8cd6fb6becd2bb630370ab6043ba0b5ad79c7b587f407b53933beb532593cb51e363cb5058be7b4fdb552b4f3c0b6b4ec3df2b47a33c7b4124c57b3985e08b38e569bb31d9618b2e55436b2d771ebb1d533d4b1acf4cfb18b9d34b1872ea0b17ffef1b17d5d6cb1761377b13bb3ffb1072594b0afbbb6b099040ab08cf081b075012cb0657eb3b0651da6b04949e8b02b4f8bb01037e0aff446e2afe7dc87afdeaf70afbd5ed0af35fc04aee7049fae9a16dbae1a0d34add15b64adb1b80dad7dd02fad5e3b4dad3f4249ad0ef62bacf202e9ac9ed1a0ac80b5c9ac3dd80eabf5954baba6a522ab759d1dab6263ab
  | 6, 13 => 0xc8d6c0e0c88e204ac861adecc83637e1c81f4512c7fde1eac7f3b449c7f0881dc7af3e81c71c2625c719b06ec709aed7c6f8458ac6a9041ac6936ca8c65e3ff9c60715a0c606effbc5de68a4c5938cacc4f8b4ddc4bce472c48f42f4c4573584c444b9b7c396b020c3922af3c290f99bc1f8d1e5c1c6e78bc19962dac184527ac183ea12c0d262bac003e921bfd040cabf851e44bf176e63bf0941aabe934fb4be4b8b82be4b7f02be251f1ebd9f0e1dbd9f050dbd62c6a2bc42098bbbb55b86bb678bc3bb1e73e5bb1d02e4bae1668cbaa33badb9e5d7d3b9cb3344b8d98466b8b0067bb88b60e6b8749894b8509e1fb8391510b80183a2b7ed4b8fb7e9bb8a
  | 6, 14 => 0xd6c76f17d694bbb3d6871de9d62dfe99d61a96fad5ff7197d5f2bbd5d5c70b38d5620d4dd48eede0d447011ad3ca4879d3988779d38a77c7d35fd4bed3011eefd2ed4bbbd2eaeb30d2b9bc7bd2a19f05d28e64c0d28779c3d2534c70d1d895e8d17c0583d1348cf6d123383dd0fec72ed069b8bfd046bf35d0169b68cf7e45bacf333b43cf257720cea0ddaece0ad32cce05a239cdfd96b0cdbf8c0bcd035af2ccb36bd2cc807bc5cc5fb16fcc3a7a0ecc0b9be1cbf93cb1cb861a34cb76f57ecb6d6a53cb222afccaf4afa6cac03323cabd5f0acaa25201ca6ad76fca118b63c9dda500c9d7e03fc9b252a3c9973af8c91682c8c90bced1c8f9af64c8f46d55
  | 6, 15 => 0xe5004e88e4aa6efee4109370e37aaf6be3451700e33301d0e33148e7e31fc00be3120e08e28233c5e25fbd7fe2588179e21c3aa4e1fe0030e1a55fc4e19ee6d7e1933521e14a12a0e11ef245e1091038e106812ce0f0fd7ae0b4b003e07e4a0ce0015e6edfb2d70adf580298df3e982ddf2ada4edf0a453fde711e67ddee4a8cddb835e9dd2e1100dcdee54ddcde9eaedc8e1467dc8c2deedc711ea0dc68c8a8dc448241dc404a56dc331ca6dbd7834adbd5f4c0db9a336dda6d4c0ada5e0d86da59f2bdda45ffc3da14e222d99b76ead9984439d8f6c28dd8bcdf9bd8af0c8ed88dc970d8220052d801cf71d7ecf578d7b1e63cd7a547b1d775e161d6e942bb
  | 6, 16 => 0xf6d32e34f6849336f6561caff61e1f9cf5d240b5f5b8ea1af55b3fc5f55a79e4f5170febf50128d5f48d1ed8f43b6ab1f3fdc3b5f38dfe05f38566fef32330cff2ef1263f185ee43f16f0b5cf118a607f0c12065f07894a5f01b7901efeea7d8efeca372efcc3f19ef924ed6ef324156ef09e2fcee46a2afee086729eddcaf22edaed38dece57c22ece3ed54ec993de7ec48cb62ebedbbdfebeb0905eb856dbeeb6d7619ea208e79ea18acbfea1491f6e9ffccc4e9eff5dce908ee1ce8e2d05ee8ac5fd4e8700ea0e8194f49e817cf0ee7eb92a8e7aa6fc9e6dc491ce6a3e1f4e689cb6ce6742d63e5d8ff68e5bf5f27e59f57d4e598f35be546899ce507d126
  | 6, 17 => 0xffef6679ffcd5bcdffbed04cff982a3aff6cf4caff63f199ff62afe9ff549f7cfe7c009ffe2cbfc3fe1b79eefe08e54afdff2131fdc28486fd47ac96fd2716bcfcf7cf8afcebf0a5fccb5bb4fc606629fc1cc558fc194883fbee2455fb37048dfb07ce0cfb0411dcfac1ce00fab7042cfab00132fa407ab6fa0a95c6f9c84bc8f9ba6bfdf95d7ec7f8ce71c0f8ba72a6f81669e9f7e8d76ff777e805f71b773df719df12f6f17fdd
  | 7, 0 => 0x11bc967a1162bb2611228fcc110e5d161109cf3b10ba07d310a735d61095f667108d6dfb107e9cd91073d4a3106456270f1d4f220ee46b7e0eaedc2b0e6bec110e239eb20df434990d4d711c0cfc97570cb26ec30c6db15d0c5108db0c1f0e000bbdcae60b8506bb0ad3837a0ab417a50a4423ee0a376628092efea2090f95ba08a9cc26089f33cb086460ee07fa652907ca88f7072cc77206fc084b06edc88306ac1f16068b88000675dea205fd5b980580a2f70521868c050d062a04deddba04d5ab2904b5c5ac04971f27048961b6041f65f1040f9ee5030a85b5027df79d024753ff0143c5010142391700fce9f100d2cec200bf5a2e00a9b6ee00276699
  | 7, 1 => 0x25ffd44e25f1c52f2597ea112527789824fc49b024de89592458c7552452cdc42427675d241d4e53241544ca241148c5233e2fb22335a38b228477082264100421bd913e216e0155216351582151742e20c46e742061d50f20426ff6203d2ca4203c839220349f492012dee11fe5ed231fd30aa21face0891f2268931e268b4a1dc4750a1d96888e1cbeb3591ca63d3d1c4d369a1babc2941b75ba961abf489a1ab8ea191a8c5d501a3cac2519ffae0b18fbccf41872376216f4bd9116beacff16be2ba416a993be1660a9ab15ecfb5014ba503714b33fef148099ea145da40e13b45aae137a88fd1318f67212718a341252c7fe12518a1a11f189ee11cf33d1
  | 7, 2 => 0x3747a33c3728610b3726a6e33692e32035ee7aef35a0434c35847f2a3542839334ee3c5033cfe40333c0338b33ab47e9337bd49d328c7aad3237c45431fb38f831e189b731d4a15631b123d5317830773155c7bc30cbe07c30ad9865305e65283058c065302f7f702ff722cb2f7ab1342e672da42e5ce8c32da2f9af2d15b2c82cec9af42c7a8afd2c224c902b832bec2b60b1d12b5a38e42b3059cf2addca162ada44522ac462452aac4f872a9081922a7002102a0b016e29c0cf4729a703d029999734293ab39028f9ea3a28d748e828b66c2d28a752cd28a7513d2844556e27f476ae27bd9fd72783a8672777f9d22710a2c326e9630d26e78aef269d98d6
  | 7, 3 => 0x49f6935349f314bd49d7509b49a63be64926913c490ff18948f3301948509f2348476cbe47fb653f47cd49bb47b89e9c479702754769b00846e268c946aad186468a39f0467a579345dd3277455ae285453eb0fa45315ed0443626984421c37643839dd5437ad2c44318d0d442fdbfc542d74538423d6f4541d1bbf641b38e9741a8a422416bc30e40cf7f4240cad1fc405b27603faa0f863f904bf93f594dd23f3fdaf63f39a0f53f1629953f08f0b43e3740d13e325e973e1787fc3e0563833df6bcbe3d96b8da3d4cb3413cc5ed543c87552c3bca0a203bb48dc83b4b41b53b2b78583ae7d0a73aca590b3907abd038ed93633882791f3800e7bd37f376e3
  | 7, 4 => 0x5e099f4d5df407db5d1606c25cf912485c9d32895c64ad2c5c5f41475c5e339a5c49674a5bfab1675bde174d5b1c856a5acdc93c5ac0007d5a9fccc95a2630c359fe078c598f40cb58f343c758c48c98584e7c4657eef7d65795b1c456e5014556b6aa0b56a42bcf566162e955e5e1475597d1b05547b9d854ebfe0954d31b0054ba759953d9c15753c9293d529f66c25283cb5c51f3fa1b51940cc75153fc53513ad29950ce331750c8629350b4682e507949fc505828d05040efe95004196a4fed32064f7b00dd4eaf84f14e0075444def34be4dbbb3ec4cf333df4ce293504c7f67984c2c42b44c06b8254bc5b85b4a9d762e4a5318cb4a3abaf44a1f669f
  | 7, 5 => 0x72b011097220167d720dae277202970771c040997189da48717442d67147ddb0709395f4704d82d86fde726c6f5bd5f76f2c12466f1dcb1d6e67fb316d9d83796d7bfd536d2c97716d12018e6c1b06786bdd55766bd916aa6b528ff76b51130e6ae617c06a7a24be6a154a566a108697698ccbd569312ed568d38480672bcafc6645b3a5662d86e865fdd91265ea6b2765cf800f65b1cc9d65440bea64de2bae648dba396424cfef6403955063e804d862ec02f962c48a1a62ab7910626b4c7a6222d9da61e3275261ae9954613ba4616104fc9760f571d2608d6d446059882c6058469f603a407f600317915fa7d13f5f7664e15f634dc05ee98ae25ea5d767
  | 7, 6 => 0x868fea9e8654e00085a4aeb38583242f856bdd258533794e851cbea0850f19b084b43a9184a986b684941f5883cd53da83bb97e083b40fc98325922d8285997581e036f781c9af7b8115ff06804e352d800c08e37fb4639d7ed86a567ec4ae837e6f39f97e584d187df19bd27d7db69f7d483bb77ce1ccf97cd795267cd087ee7c70acdb7c4e6ee57c45ad7e7c30160c7c12c6ab7bbdec157ba446cd7b3afd9f7b301d977b10ef017ae1cc027a3f5b7a7a3e34e079a3ccf5793b92217925775678ed8fab78e5caf77838102878247a4177c869c377a4d5ec7778a69a7733446677161f99762b060775a50a60758f9198753e177d73c9d6b47333f1ae73206751
  | 7, 7 => 0x9c172ec79b13b0519afd85b69ab8b7ce9a5088a29a2c86ee99eeea2499e249eb99cf20bc99a208f7997ef51b9949cbf999330d2b98c0fff4983672d69794ee85978f8c239716e5d696d76d9f96d169f596a2744c95fd810195267c5e94f982ed94f7acee94f5682494f0857b94c9b8e9945f04c893d864889387f31393566aa39306df019274261d922d4f2d9224dfdb90ec1f3a904ea41b900c538b8ffa387b8f8d1c798f68ffbf8ee8e5178e2d73338dc45a808d69d10f8ca504ad8c60d3658c2ce74c8c2983ba8c283f288b9e55908b5ee6068b5e8acf8af4ea418a0d662289b7e9ab899b077d898ed1d7896d46be88a54dd58865dea0884a1a7e871cce66
  | 7, 8 => 0xb17d5d6cb151fdb6b0d55eebb01eb719b01037e0afa94676af2e2725aec04cbbaebe3915ae9f33ceae7dab5fadbee75dad0ef62bacfc9db3acfa5fb3abd1ce00abadfb45ab759d1dab4cedb1ab280454aaca9169aab824efaaa2ac27aa0b27dba9578f43a9399454a9219e7ba835d4b7a7e72ad3a77d2f0ea6e9585ba5bbe715a547fd17a52eefeda50cd2f3a4ce7f55a49b422ba45ad57fa34c9010a33b3f73a2c412e4a264a4c8a2421a9da228bd1ea1e21acea1e0e7dda1781f09a1537116a13c7f5ea08bd44aa05598a79fa82ea49f6e672d9f58456f9f47bbb29e7a808a9e0905099e0448249dcdfd5f9dc9e95c9d4c0f8b9cd679fa9cc9eb919cb62c47
  | 7, 9 => 0xc5c1d921c5622e4dc54ce7a6c54bd80dc5475b0fc4cc410ec4421c25c40e18f6c3f5a761c3c4d2fec32c5e84c3210f03c2605d6dc25502c8c216fef1c200fca8c18aba8dc13b59b7c11f18b5c0913df2c0804dacc0579f48c003e921bfd79ce2bfbcc91cbf8b44f0bf70b8b3bf1e0518be855e35be713df6bdc03678bdb3e450bd8d1813bd27e8bbbd1e4c92bca54e74bc434c84bc2d8309bc1b571dbbd0007fbb8024b6bb1d02e4baf3eb10ba963ebeb9fe2550b9cdc7a0b9586fefb8bf053ab8b91c13b8b0067bb7f033fdb7760c77b74b3e38b74203acb6c4d658b665dce9b630370ab5caf07ab511a1d5b4f3c0b6b43a8cbdb4368c92b38e569bb32ec8b4
  | 7, 10 => 0xda86b7b4da3cd856da1fed82d9a4faf1d9a2ad71d9984439d93dbef1d8e0665fd8d80e0bd8d24cefd8b486f5d8af0c8ed70322bed62ae13dd6046ff9d5ca0780d5c7ae39d5bfeeb8d541c232d5067746d4a036c4d4823c91d443aeabd3c8b82fd37a265ed3460116d2cbfd42d29d4c98d1fce127d1f178f1d14559c6cfcea77fcfab6502cf14380ccec24d60cea4683ace5e7691ce1679b9cdffe65ccdf37e53cd974070cc576b08cc35c40ccba5222acb54035dcb222afccb157577cafd6bbdcaf3b50fcaae8294ca472c2aca3c7572c927175ac9202378c85a12cdc8261d77c7dc267fc74e1866c74069bcc730abb0c71353fdc6a9041ac6936ca8c5dfd410
  | 7, 11 => 0xec993de7ec8750edec2f8c84ebfb57f7ebedbbdfeae4bbcbeaddbe6feabc4b18ea4becf7ea18acbfea1491f6e909a3aee8f85e2ae8e3d4aae8b9b88ae8937318e7c27ad4e6cbbc2ce6a3e1f4e64adac5e62e99cae5e68811e5c8a6d5e5bf0f32e4bbaa12e4a979f7e4716d0fe3b8f07de3451700e334c597e27d7739e26bf825e1933521e17d8ef4e173b94ee16a1d4de15485dbe1470e65e117b3d2e1077c27e0301383e0015e6edeee27ecde5f78ecde00f521ddfaecbadde2ecacddba8595ddb835e9ddb3e078dd53a166dcccb1b4dcc7593ddcad4c27dcaa4c93dc657821dc2d1153dc07c560dbacb6aadbab524fdb4f75d6db44c7a0db399693dab80af6
  | 7, 12 => 0xffc22430ffbd0a64ff7b92f2ff63f199fd53b015fcf7cf8afc4243fafc3620f5fbdf5e92fbb216adfb75c936fb579f69fa9f5b04fa42ca62fa0265aef9bc3353f9ba6bfdf9b7fa5ff978b0ddf91bc0fbf8e49492f8d00aecf7d55f41f78bea83f76d0a1af6a2d07af672b767f62e76c6f5013eedf50128d5f48b452bf4662174f43dba5df2efe03bf2bf0bd8f2b3260af2aa8548f2a2b254f226975ef2184e9af1ca359af101ad9ef0e60ae7f0cdc61bf0c12065f050fcfcf03126f1f002dfd9efea776eefe7f471ef860791ef0811efeecf8610ee4d150fee2bd2d8ee0a67aded80b709ed66da21
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410eb01037e0adbee75dabd1ce00aab824efaa0b27dba93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804e352d75a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x55555555000000003333ffff0000000033333333000000000fff0fff000000000f0f0f0f0000000000ffffff0000000000ff00ff000000000000ffff
  | 0, 1 => 0xff00ff00ff000000ff000000ff00000000ffffffff00000000ffff000000000000ff00ff0000000000f0f0f0f000000000cccccccc00000000aaaaaaaa
  | 0, 2 => 0x55550000ffff00005555000055550000333333333333000033330000ffff000033330000333300000fff00000fff00000f0f0f0f0f0f00000f0f00000f0f
  | 0, 3 => 0xff000000ff000000f0f0f0f0f0f00000f0f00000f0f00000cccccccccccc0000cccc0000cccc0000aaaaaaaaaaaa0000aaaa0000aaaa0000555555555555
  | 0, 4 => 0x33003300330033000f0f0f000f0f0f000f000f000f000f0000ffffffffffff0000ffffffff00000000ffff0000ffff0000ffff000000000000ff00ff00ff00
  | 0, 5 => 0xaaaaaa00aaaaaa00aa00aa00aa00aa00555555005555550055005500ff00ff00550055005500550033333300333333003300ff003300ff0033003300ff00ff
  | 0, 6 => 0xff00ff00ff00ff00ff00ff0000000000ff00f000ff00f000ff000000ff000000f0f0f000f0f0f000f000f000f000f000cccccc00cccccc00cc00cc00cc00cc
  | 0, 7 => 0x30303030f0f0f0f030303030303030300ffffff00ffffff00ffffff0000000000ffff0000ffff0000ff0fff00ff0fff00ff00ffffffffff00ff00ffff00ff00
  | 0, 8 => 0xaaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a0555055505550555050505050f0f0f0f05050505050505050505000005050000033303330333033303030f0f03030f0f
  | 0, 9 => 0xf0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f000f0f0f000f0f00000f0f00000f0a0f0a0f0a0f0a0f000f000f000f000ccc0ccc0ccc0ccc0c0c0c0c0c0c0c0c
  | 0, 10 => 0xfff00000fff00000ff00ff00ff00ff00f5f0f5f0f5f0f5f0f0fffff0f0fffff0f0ff0f00f0ff0f00f0f0fff0f0f0fff0f0f0f0fffffffff0f0f0f0ff0f0f0f0
  | 0, 11 => 0x1133113311331133111155551111555511111111555555551111111133333333111111111313131311111111111111110fff0fff0fff0fff0fff0fff00000000
  | 0, 12 => 0x2a2a2a2a2a2a2a2a22aa22aa22aa22aa2222aaaa2222aaaa22222222aaaaaaaa2222222222222222151515151515151513131313131313131155115511551155
  | 0, 13 => 0x33330000ffff000033330000333300003300ff003300ff0033003300ff00ff0033003300330033003030f0f03030f0f030303030f0f0f0f03030303030303030
  | 0, 14 => 0x3333ffff000000003333cccc3333cccc33333333ffffffff33333333cccccccc333333333333ffff333333333333333333333333333300003333333300000000
  | 0, 15 => 0x3f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c373737373737373733ff33ff33ff33ff33cc33cc33cc33cc3377337733773377333f333f333f333f3333ffff3333ffff
  | 1, 0 => 0x55005500ff00ff00550055005500550050505050f0f0f0f050505050505050504c4c4c4c4c4c4c4c44cc44cc44cc44cc44444444cccccccc4444444444444444
  | 1, 1 => 0x555555555f5f5f5f555555555555ffff555555555555555555555555555500005555555550505050555555550000000055550000ffff00005555000055550000
  | 1, 2 => 0x5a5a5a5a5a5a5a5a55ff55ff55ff55ff55aa55aa55aa55aa55775577557755775555ffff5555ffff5555aaaa5555aaaa55555555ffffffff55555555aaaaaaaa
  | 1, 3 => 0x88888888888888888888888800000000888800008888000088008800880088008080808080808080777777777777777766666666666666665f5f5f5f5f5f5f5f
  | 1, 4 => 0xa2a2a2a2a2a2a2a2a0a0f0f0a0a0f0f0a0a0aaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a0a0a000000000a0a00000a0a00000a000a000a000a0009999999999999999
  | 1, 5 => 0xaa88aa88aa88aa88aa55aa55aa55aa55aa22aa22aa22aa22aa00aa00aa00aa00aa00aa0000000000aa000000aa000000a8a8a8a8a8a8a8a8a5a5a5a5a5a5a5a5
  | 1, 6 => 0xaaaaaa00aaaaaa00aaaaa0a0aaaaa0a0aaaa8888aaaa8888aaaa5555aaaa5555aaaa2222aaaa2222aaaa0000aaaa0000aaaa000000000000aaa0aaa0aaa0aaa0
  | 1, 7 => 0xaaaaaaaaa8a8a8a8aaaaaaaaa0a0a0a0aaaaaaaaa0a00000aaaaaaaa88888888aaaaaaaa55555555aaaaaaaa22222222aaaaaaaa00aa00aaaaaaaaaa00000000
  | 1, 8 => 0xaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0aaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaaaa0aaa0aaaaaaaaaa00aa00
  | 1, 9 => 0xaaeeaaeeaaeeaaeeaaaaffffaaaaffffaaaaffff0000ffffaaaaeeeeaaaaeeeeaaaaaaaaffffffffaaaaaaaaffaaffaaaaaaaaaaeeeeeeeeaaaaaaaaafafafaf
  | 1, 10 => 0xbb33bb33bb33bb33b3b3b3b3b3b3b3b3afafafafafafafafafafafaf0f0f0f0fafafaaaaafafaaaaaeaeaeaeaeaeaeaeaaffaaffaaffaaffaaffaaff00ff00ff
  | 1, 11 => 0xc8c8c8c8c8c8c8c8c3c3c3c3c3c3c3c3c0c0c0c0c0c0c0c0c0c0c0c000000000c0c00000c0c00000c000c000c000c000bbbbbbbbbbbbbbbbbbbbbbbb33333333
  | 1, 12 => 0xcccc0000cccc0000cccc000000000000ccc0ccc0ccc0ccc0cc88cc88cc88cc88cc33cc33cc33cc33cc00cc00cc00cc00cc00cc0000000000cc000000cc000000
  | 1, 13 => 0xcccccccc00cc00cccccccccc00000000cccccc00cccccc00ccccc0c0ccccc0c0cccc8888cccc8888cccc4444cccc4444cccc3333cccc3333cccc0000ffffffff
  | 1, 14 => 0xcccccccccccccc00ccccccccccccc0c0cccccccccccc8888cccccccccccc0000cccccccccc00cc00ccccccccc0c0c0c0cccccccc88888888cccccccc33333333
  | 1, 15 => 0xccff00ffccff00ffccccffffccccffffccccffff0000ffffcccceeeecccceeeeccccccccffffffffccccccccffccffccccccccccccccffffcccccccccccccccc
  | 2, 0 => 0xdddd5555dddd5555dd55dd55dd55dd55d5d5d5d5d5d5d5d5cfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcf0f0fcfcf0f0fccffccffccffccffccffccff00ff00ff
  | 2, 1 => 0xeccceccceccceccceaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaaeaeaaaaaeaeaaaaaeaaaeaaaeaaaeaaae0e0e0e0e0e0e0e0dddddddddddddddddddddddd55555555
  | 2, 2 => 0xeeaaaaaaeeaaaaaaee00ee00ee00ee00ececeeeeececeeeeecececececececececececececec0000ececececccccccccececccccececccccecec0000ecec0000
  | 2, 3 => 0xeeee0000ecec0000eeeceeeceeeceeeceeeaeeeaeeeaeeeaeecceecceecceecceecceecccccccccceecccccceecccccceeaaeeaaeeaaeeaaeeaaeeaaaaaaaaaa
  | 2, 4 => 0xeeeeeeee00000000eeeeeeaaeeeeeeaaeeeeeaeaeeeeeaeaeeeecccceeeecccceeeecccccccccccceeeeaaaaeeeeaaaaeeeeaaaaaaaaaaaaeeee0000eeee0000
  | 2, 5 => 0xeeeeeeeeececececeeeeeeeeececcccceeeeeeeeecec0000eeeeeeeeeaeaeaeaeeeeeeeee0e0e0e0eeeeeeeee0e00000eeeeeeeecccccccceeeeeeeeaaaaaaaa
  | 2, 6 => 0xf0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeeeeeecccceeeeeeeeeeeeaaaaeeeeeeeeeeee0000eeeeeeeeeeeceeeceeeeeeeeeecceecceeeeeeeeeeaaeeaa
  | 2, 7 => 0xf030f030f030f030f00ff00ff00ff00ff000fffff000fffff000f000fffffffff000f000ff00ff00f000f000f0f0f0f0f000f000f000f000f000f00000000000
  | 2, 8 => 0xf0f0a0a0f0f0a0a0f0f00f0ff0f00f0ff0f00000f0f00000f0f0000000000000f0e0f0e0f0e0f0e0f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f0a0f000f0a0f000
  | 2, 9 => 0xf0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f00f0f0f0ff0f0f0f000000000f0f0f0c0f0f0f0c0f0f0f0a0f0f0f0a0f0f0f000f0f0f000f0f0c0c0f0f0c0c0
  | 2, 10 => 0xf0f0fffff0f0fffff0f0f0fff0f0f0fff0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f0f0f0f00000f0f0f0f0f0a0f0a0f0f0f0f0f000f000
  | 2, 11 => 0xf555f555f555f555f3f3f3f3f3f3f3f3f333f333f333f333f300f300f300f300f0fff0fff0fff0fff0fff0fff0f0f0f0f0fcf0fcf0fcf0fcf0f5f0f5f0f5f0f5
  | 2, 12 => 0xfaaafaaaaaaaaaaafaaaaaaafaaaaaaafa00fa00fa00fa00f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0f8f8f0f0f8f8f0f0f5f5f5f5f5f5f5f5f5f5f0f0f5f5f0f0
  | 2, 13 => 0xfafaaaaaaaaaaaaafafa0000fafa0000faf0faf0faf0faf0faf0faf0f0f0f0f0faf0f0f0faf0f0f0faeafaeafaeafaeafaaafaaafaaafaaafaaafaaaf0a0f0a0
  | 2, 14 => 0xfc00fc00fc00fc00fafafafafafafafafafafafaf0f0f0f0fafafafaaaaaaaaafafafafa00000000fafaf0f0fafaf0f0fafaf0f0f0f0f0f0fafaaaaafafaaaaa
  | 2, 15 => 0xfcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0fcf0f0f0fcf0f0f0fcecfcecfcecfcecfcccfcccfcccfcccfcccfcccccccccccfcccccccfccccccc
  | 3, 0 => 0xfcfcfcfcfcfcf0f0fcfcfcfcf0f0f0f0fcfcfcfcccccccccfcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0fcfcccccfcfcccccfcfccccccccccccc
  | 3, 1 => 0xff000000ff000000ff00000000000000fefefefefefefefefefefefef0f0f0f0feeefeeefeeefeeefeccfeccfeccfeccfeaafeaafeaafeaafcfcfcfcfcfcfcfc
  | 3, 2 => 0xff00ff0000000000ff00fc00ff00fc00ff00fa00ff00fa00ff00f000ff00f000ff00cc00ff00cc00ff00aa00ff00aa00ff0000ffff0000ffff000000ffffffff
  | 3, 3 => 0xff00ff00ffffffffff00ff00ff00ff00ff00ff00ff00f000ff00ff00ff000000ff00ff00f000f000ff00ff00cc00cc00ff00ff00aa00aa00ff00ff0000ff00ff
  | 3, 4 => 0xff33ff33ff33ff33ff333333ff333333ff0fff0fff0fff0fff0fff0fff00ff00ff0f0f0fff0f0f0fff0cff0cff0cff0cff00ffffff00ffffff00ff0fff00ff0f
  | 3, 5 => 0xffa0ffa0ffa0ffa0ffa0ffa0ff00ff00ffa0ff00ffa0ff00ff88ff88ff88ff88ff88ff88ff00ff00ff88ff00ff88ff00ff55ff55ff55ff55ff555555ff555555
  | 3, 6 => 0xffaaffaa00000000ffaaff00ffaaff00ffaaff00ff00ff00ffaafaaaffaafaaaffaaeeaaffaaeeaaffaaaaaaffaaaaaaffaaaaaaaaaaaaaaffaa0000ffaa0000
  | 3, 7 => 0xffccccccccccccccffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ffc0ff00ffc0ff00ffaaffaaffaaffaaffaaffaaff00ff00ffaaffaaaaaaaaaa
  | 3, 8 => 0xffccffccff00ff00ffccffccccccccccffccffcc00000000ffccff00ffccff00ffccff00ff00ff00ffccfcccffccfcccffcceeccffcceeccffccccccffcccccc
  | 3, 9 => 0xfff0f0f0f0f0f0f0fff00000fff00000ffeeffeeffeeffeeffeeffeeff00ff00ffeeeeeeffeeeeeeffeeaaaaffeeaaaaffccffccffccffccffccffccffccff00
  | 3, 10 => 0xfffafffafffafffafff0fff0fff0fff0fff0fff0ff00ff00fff0fff0f0f0f0f0fff0fff000000000fff0ff00fff0ff00fff0ff00ff00ff00fff0f0f0fff0f0f0
  | 3, 11 => 0xffff0000ff000000ffff0000f0f00000ffff0000cccc0000ffff0000aaaa0000ffff00000000ffffffff000000000000fffcfffcfffcfffcfffcf0f0fffcf0f0
  | 3, 12 => 0xffff333333333333ffff0f0fffff0f0fffff0f0f0f0f0f0fffff00ffffff00ffffff00ff00ff00ffffff0000ffffffffffff0000ffff0000ffff0000ffcc0000
  | 3, 13 => 0xffffa0a0ffff0000ffffa000ffffa000ffff8888ffff8888ffff8888ffff0000ffff7777ffff7777ffff5555ffff5555ffff555555555555ffff3333ffff3333
  | 3, 14 => 0xffffaaaaffaaaaaaffffaaaaff00aa00ffffaaaaeeeeaaaaffffaaaaaaaaaaaaffffaaaa00000000ffffaa00ffffaa00ffffaa00ffff0000ffffa0a0ffffa0a0
  | 3, 15 => 0xffffcccc00000000ffffcc00ffffcc00ffffcc00ffff0000ffffc0c0ffffc0c0ffffc0c0ffff0000ffffc000ffffc000ffffaaaaffffaaaaffffaaaaffff0000
  | 4, 0 => 0xffffeeeeaaaaaaaaffffeeee00000000ffffccccffffccccffffccccffff0000ffffccccffccccccffffccccff00cc00ffffccccccccccccffffcccccccc0000
  | 4, 1 => 0xfffff000fffff000fffff000ffff0000ffffeeeeffffeeeeffffeeeeffff0000ffffeeeeffeeeeeeffffeeeeffcceeccffffeeeeeeeeeeeeffffeeeecccccccc
  | 4, 2 => 0xfffffafafffffafafffffafaf0f0f0f0fffff0f0fffff0f0fffff0f0ffff0000fffff0f0fff0f0f0fffff0f0fcfcf0f0fffff0f0f0f0f0f0fffff0f000000000
  | 4, 3 => 0xffffffaaff00ff00ffffff00ffffff00ffffff00ffff0000ffffff00ffccff00ffffff00ff00ff00ffffff0000000000fffffcfcfffffcfcfffffcfcf0f0f0f0
  | 4, 4 => 0xffffffff0f0f0f0fffffffff00ff00ffffffffff0000ffffffffffff00000000fffffff0fffffff0ffffffccffffffccffffffccff00ff00ffffffaaffffffaa
  | 4, 5 => 0xffffffffa0a0a0a0ffffffffa0a00000ffffffffa000a000ffffffff88888888ffffffff88880000ffffffff77777777ffffffff55555555ffffffff33333333
  | 4, 6 => 0xffffffffcc000000ffffffffc0c0c0c0ffffffffc0c00000ffffffffc000c000ffffffffaaaaaaaaffffffffaaaa0000ffffffffaa00aa00ffffffffaa000000
  | 4, 7 => 0xfffffffff0f00000fffffffff000f000fffffffff0000000ffffffffeeeeeeeeffffffffecec0000ffffffffccccccccffffffffcccc0000ffffffffcc00cc00
  | 4, 8 => 0xffffffffffaaffaaffffffffff00ff00ffffffffff00f000ffffffffff000000fffffffffcfcfcfcfffffffffcfc0000fffffffffafafafafffffffff0f0f0f0
  | 4, 9 => 0xffffffffffffccccffffffffffffaaaaffffffffffff5555ffffffffffff3333ffffffffffff0000fffffffffff0fff0ffffffffffccffccffffffffffcc0000
  | 4, 10 => 0xffffffffffffff00fffffffffffff0f0fffffffffffff000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x8ede1679544bd4008920f6792f492e0a6795431963b7859e55136500224785944bd2247859e5512d5
  | 5, 0, 0 => 0x24b86df4550f8500233785b95d4f858fe3a7859e5513660022483dc0550c650024b80d9e550c6500246901e15a4f85002487859e5513658ede1679543e0c66002397859e5505a50020467954318055002247859e3e0a85002488159e550c65002247859e3e09750022483daf3e0c65001e1661543e0c6500244879b2550f85
  | 5, 0, 1 => 0x224679543e0b45002398159e60cc6500224711544d8225002247859e550995002247853e3e0c65002247859e550a0500245785b4550f85002247859e5d52f592df6679543e0c6600224785943e0be5002398159e550c6500224811c8550c650023a8119e3184f5002247859e55132592e2480d9e550c660023a8119e551365
  | 5, 0, 2 => 0x2398159e5513650022b7859e55136500246901e15e8c6500224855e16792f50022483dd65a4f85002247e19e504f850023a6795431814500224785543187b5002397859e60d36500224879d06c8f85002247859e5512e5002247859e61d3450024b8059e550c6500244785493e0c65002397859e55136500224811c4550c65
  | 5, 0, 3 => 0x22483dd65e8c6500224784f83185658920b80de16795468ede167954450c66001e1679834d80d5002247e19e5511450024b8059e3184f500224679543e0925002397859e4d84f50022483d9e450c650024b8059e551365002247859e60c5a50023a785c7618c65891e16795444cc66002398159e3184f5891e1679544d9106
  | 5, 0, 4 => 0x92e247859e5512f6001e1679543187450019e550f831823500224785c4551285002247859e5a0f850022483d9e62136500224785c0524c650022483dc955136592e4680d9e550c6600224550f83183b50023a8119e618c6500224645543e0c65002247859e60d365891e1679544a8f86002246795431876500224785c8551345
  | 5, 0, 5 => 0x24b8059e550c250023a8115431837500239815c4550c65002247859e61d365001e1679543e090500244879d03e0c650023a811c7550c650024b84601678c65001e1679544bc0d5001e1679544d8065002246795445422500224679463e0c65002337e19e5d4f850020567954318065002469020f3e0c6500224785594d8375
  | 5, 0, 6 => 0x22478594450c650023981554318375001e1711544d80d58920a7859e550c66002337e1b9550f8500224785c45505a5002327859e551295002337e19e5512950023e785d65a4f8500244879c0550c650024b826016795450022483dc2550c650024b8019e550c6500239785c4551365002247859e5512f50024b67954318155
  | 5, 0, 7 => 0x23e785d65e8c65002247855438cc65002247859e378c650023a8119e5508d500224785c455136500224815c460cc6500224785c95253650024b8055431837500224785c8551365891e1679544bd1f60024b8219e550c6500239785544d8375002398119e550c65002247859e4bc4f500239679544d82250022483dc9620c65
  | 5, 0, 8 => 0x22483d9e3e0be5002247859e5d51450024b86e01550c650023e7859e6213650024b86e113e0c6500224785946213650023e785c955136500224785c861cc65002247859e6212b5001e1550f8318385001e1679543c0c65002396795431813500224785c460d3650022f7e19e550f85001db679543e0c6500224879d0700c65
  | 5, 0, 9 => 0x23a8319e550c650024b8059e5508d5002397859e55134500224785834d83750024b805f467954500224785a255136500224679834d8225002247859e4e52f50023a8119e551285002247859e4d8405002398159e5508d5002247859e3187e50024b845f4678f8500224785c44d84f5001e1679543e0bb5002247859e589365
  | 5, 0, 10 => 0x892037859e55136600224679543a4c6500224785a24d84f50023a8319e551365002247859e56536500224785543e0ae50023e83dd63e0c650024483d543e0c6500224678f83185350023a7859e551335002397859e55128500224849e167936500224785aa55136500224879be551365002247859e5052950024b7759e551365
  | 5, 0, 11 => 0x23a8119e550c65001e16794d3e0c6500224871e155136500224785544bc37500224679544bc225002247859e5505b50023e785c9620c650020167954318005001e1678f831850500224785543e0955002398159e55122500224785544d8295002248559e5fd3650024583d543e0c65002247859e551155002407859e5312f5
  | 5, 0, 12 => 0x224785d94e536590a247859e55136600224785d867936500245785c2550c65
  | 6, 0, 0 => 0x2247859e5d4c61c98008f9e1679883e0c6600224785c0679544d9800902107859e3e0c6600243891e1679544d98008cde1679542e07260022472554388c6089800891f9679542c87260022478594620f83198008f9e1725543e0c6600224785b95d4f831980091a2483d543e0c66001e1550f831837035800891e1550ff3e0c6600224785544ecf8319800891e1679543e0bd6
  | 6, 0, 1 => 0x2247859e3e0c213d800891e1679884d84f600224785c6679544d9800892177859e3e0a4600224785d65a5393e18008e9e1679544a0ee600224785c964d54319800891e1679544a48d60023a8920467954319800891e1678f8350c6600246875e1550f83198008ea24679544d822600224879e170154319800892017859e3184f6002247859e619363e18008f1e16795449cf86
  | 6, 0, 2 => 0x2247859e550f82e5800891e167979550c6600224785ba67954471800891e17019e3184f692e467859e550f4319c00891e167954360c66001e1679544d80d025800891e1679543e0cf600224785c4551363e1800891e167954494f86001e167954470c60358008ea24785544d83760024678597550f8319800891e1679433e0c6600224785c7550f8319800891e1679543e0d26
  | 6, 0, 3 => 0x2247859e551363b580089215651453e0c66002247859e551213e18008919e550f8318226002248319e551363e18008919e550f81682268920d785c9679544d9c00891f47859e55072691a24879e1551363e1c0089215679454d8f86002247859e588f83198007859e5e9543180d6002247e19e550f830980092e1b785543e0c660024b86dda550f8319800892157399e3e0c66
  | 6, 0, 4 => 0x2247859e3e0c6101a4b919e1679543e0c2700224879df550f8319800891e16795423472600224785cf678f83198008921e550f83183d6002247859e550f8189800819e1679544d8f8600224785543e0d10b9800891e1679693e0a4600224679763e0a4089800911e17019e550c66002247859e55129291800891e1710f83184f600224785b9550f8235800891e16793a3e0c66
  | 6, 0, 5 => 0x224679493e0c60898008f9e167969550f8600224679833e0c6089a49892057859e550c67002247859e6295431980090224785943e0c66002247859e55136425800891ea679543e088692e24815c967954319c00891e1679543e0a7600224785763e0a40dd800891e167954430f86002247859e61cf4319800891e1550f831837600224785543e05a0dd800785ba550f82b00d6
  | 6, 0, 6 => 0x224785833e0c60dd800891f1679543e0c66002247859e5a4f813d800901e16794c4d8f860024b7d1da679543e1800891e167939450c66002397859e550f8235800891e1679544d8306002247859e5a9543e1800891e1681543e0c66002247999e3e0c6131a247859e550f431872700204679543e0c60358008b9e1679543e0c6600224785a2550f8319800679544d8f80880d6
  | 6, 0, 7 => 0x2247859e5e954319800891f9679543e0c260019e3e0c613c220358008bde1679543e0b860024b7759e550f8319a4b8bde1679543e0c670024b7699e550f82358008a5e1679543e08a6002247859e6210a319800891e1679544d8096002247859e550f8295800891e1550f831835600224759393e0c6089800785544d8f80dc0d600224785493e0c60dd800891e167954470c66
  | 6, 0, 8 => 0x2247859e550be1c980086de1550f83180d600224785aa550f8319800919e165d544d8f86001e13e0c613c37035800892057115439cc66002247859e50d363e1800891e171d544d8f8692e4677d9e550f8319c007859e5507218c0d6002247859e5a5413e18008e9e1679543d0c66001e1679543e0ca0358008921e6f9543e0c6691a2480de167954319c00002398159e550c65
  | 6, 0, 9 => 0x1e1679753e0c6035800891e16e965550f86891e1711543e0c61c9c008e6248159e550c66000008e5e1679544d9400891f8679543e0b26002247859e5511a3198007e59e550f82c80d6891e167954450c6235c008920f6795431872600224785ba550f82b1800891ef679543e0c66002247859d550f8319800891e17259e5505a600224849e1678f8319800891fb679543e0c66
  | 6, 0, 10 => 0x2247859e550f8305800891e1679543e0c8600224785d65e93931980089194550f8318226002248119e550f8319800891e1711544d8e76002247859e550ea2358000024b8059e550c6500246785973e0c613d8008a2247859e55136600224785ba679753e18008919e551363e022600224785c73e0c613d800891e1678f83484f6002247855a3e0c60dd800891e16796c3e0c66
  | 6, 0, 11 => 0x2247d5e1679543e18008f9e1550f8318376001e1679553e0c6029800891e1679543e0b3600224678f83184f089800891e172554458c66002247859e5512f319800891e16e5544a4c66002247859e550d918d8008e6247859e55136600224785544d8f80dda247859e550f83187d7001e17259e55136035800891e1679543e08b6001e1679543e0cb0218008f99e550f8318226
  | 6, 0, 12 => 0x2357859e550f8319800891e1679544d91c600224784f83184f0dd800891e1679593e0c66002248798f550f8235800891e1679541c8636002247859e550f81758008920f63d543e0c66002247859e544f8319800891e1679543e0ca600224785bb550f8319800891e16788d1c84f6001f47859e550f8035800891e1679543e0d360024b89201679543198008919e551093e0226
  | 6, 0, 13 => 0x2247e1543e0c60dd800891e16797a551366002247859e551281c9a247859e550f831842700224785a23e0c613d800891f9679543e0b2692e247859e550f82f9c00902247859e5512f600224679413e0c6089a4b891e1679543e4c670022478554424f80dd800891e1679884d90a60022486de1550f83198007859e550f82340d60022478595550f83198009119e550f8318226
  | 6, 0, 14 => 0x224785c9550e2235800891e16795431873600224785ae550f831980089211805e1678c6600224785c9551394d98007859e550f831804600224785a7550c61ad800891e1741c0678c6600244785543e0c60dd800891e1679753e0c6692e2483d9e550f8319c00891e1679544d8af6892037859e550f8319c00891e1679883c8c66002247859e5acf83198008cde1679543e0b86
  | 6, 0, 15 => 0x224785c9679544d9800891e16797a3184f600246785543e0c60e5800891e16798b5e954600224785543bcc60dd800891e57859e3e0c66002247859e621394d9a247859e621544d9207002247859e5511d3e1800891543e08d0dc226002247e5b0679543e1800891e16e554318726002247859e550c61858008f9e16797a550c66002247859e470c613d800891e1504f8318376
  | 6, 1, 0 => 0x2247859e550f8195800891e167989550f8600224785c8550f4319800891e167954464726002247859e550f4309800892187859e3e0c660023a7859e550ee319800892156797f3e0c66002247855b3e0c60c9a3f891e1679544d8f8700224855de678f8319800891e16c99e550726001e2679543e0c60318008919e3e0c6298226002247859e55123319800891e1678f8318556
  | 6, 1, 1 => 0x1e1679543e8c6035800891e1679543e08d6001e1679543e0e8319800891e1550f83186c6002248155439cc60dda247859e550f8318797002247859e551221c9800891e16e8f82b04f6002247859e55136269800891e1550f8318296002247859e550fc3198008e5e16795431872600224785b1679543e1800891f47859e550f86002248119e551363e180091a40785393e0c66
  | 6, 1, 2 => 0x1e1679543b8c6015800891e167954438726002248119e550e731980089204678f83184f600224679544d8e708980083d9e550f83180d600224679363e04f089800891e17119e55136600224785c955136459a247859e550f83088d70024b7699e550c61c98008ea247859e551286001da679543e0c600180089205785c4550c66001e1679543e0be035800891e167954318156
  | 6, 1, 3 => 0x224871e1550f8319800891e16795446cc660022d7859e550f8319800919e166d543e0c660022486de1551363e1800891e1679493e08d6002247859e560f8319800891e1679833e08d60022467954450c6089800891e1679033e0c6600224785544d8e70dd800891e14d8f813c37600224785cb679543e18008e5e167954488f8600224785ba504f82b1800891e16ad543e0c66
  | 6, 1, 4 => 0x2247859e3e0c61118007859e551293180d600224785d64e4f823580089209805e167954600224679543f8c606d800891e16787218c4f600224785d94e4f8319800891e1679754d8f8690a247859e550f8319c00891e15511431837600224785d8678f8319800891e1691543e0c66002247859e3e0d313d800901e1679843e0c66002247859e550d6319800891e167954318826
  | 6, 1, 5 => 0x2247859e550f811d800891e16e9543e0c06002337859e3e0b813d800891e16795427c5a600224785d9679544d9800891f9678f82c84f6002247859e550f931980091a24785493e0c6600224679543e0c61bd8007859e550f818c0d600224785d24e4f8319a24815e8679543e0c6700224785ba679544a58008921b784f83184f6001e1678f82344f035800891e1725543b4c66
  | 6, 1, 6 => 0x2337e19e550f82e1800891e16795f550f86001e1679543e0c61dd800002247859e60d365001e1679544a0f80358008919e550f83181460022483d9e550f8319800892137859e3e0c6600224785b3679543e18008e9e1679544d8ee6002247859e550f82f9a247859e550f8268637002247859e408f83198008921e785c955136600224679543e0c6049800891e1679543e8c66
  | 6, 1, 7 => 0x2248798f550c61c98008f5e1679543e0c66002247419e3e0c6089800891e167954498f86002247859e550c60c5800891e16795443cc66002247e19e5d4f8319800891e1711544d8c660022467988374c60898008919e550f8318576891e87859e551363e1c00892056f99e550c66002247859e550f819d800902247859e621366002247859e580f8235800891e1725543ccc66
  | 6, 1, 8 => 0x22478594550f8235800891e1679543182a60022478588374c60dd800891e1679543e02f689204679543e0c61c9c008e9e1678ee3184f6001e16795431872035800921e1679543e0c6600224879b263d543e18008c9e1679543e0b86001e1679544d89f0358008e9e167954318756002246795439cc604d800891e16794b3e0c6600224785c96793613d800785b9550f83180d6
  | 6, 1, 9 => 0x1e1679543e0c60098008c1e1679543e0c66002248459e3e0c60898007859e551193e00d6002377859e550f8319800891e1679544d827600224785be679544d98008f9e1679543e08d6002247d1e1678f813d8008920f679453e0c66002247859e551343e1800901e1679733e0c6600224785d03e0c60dd800785b2679543e00d6892027859e550f8319c008920f679493e0c66
  | 6, 1, 10 => 0x224785c9551193898008920f7599e3e0c66002247859e599543e18008ea04679543e0c6600224845e13e0c60dd800891e1711543b8c6600224679543d0c60898007859e551223e00d6002247859e551363c5800891e1679543e063600224550c61c837089800891e1678f82344f68fe3a7859e550f8319c008920f759393e0c66002247859e62142319800891e1679544a4c66
  | 6, 1, 11 => 0x224821e167954319800901e1678f8318516002247e59e550f824d800902247859e5a4f86002247859e504f8235800891e1550f4318376001e167954438f8035800891e1679883187f6002248059e550c6089800891e171d863e0c6600224785c9550c61f1800891e17099e550c66002447859e550f8235800891e1679544a0f860024b8ea0567954319800891f8679543e08d6
  | 6, 1, 12 => 0x1e1679543e0b801d800891e16795431872600224785a43e0c613d800891f77859e550f86002247859e55072169a247859e550f83187a7002247859e5513627da4b8919e550f831888700224805e1550c60dd8008920f678f8318a46002247859e551073e18008919e550f8308226002246798855136089800891e16790431848600224785b9550f8319800891f967954480f86
  | 6, 1, 13 => 0x2247859e551193e1800891e1679542e872600246891e1504f8319800891e1679543d8c660022483d94550f8319800891f8679543e0a4600224785543e0c20dd800891e1621544d837600224785b2679543e18008920f679544d8f8600224679863e0c60898008d1e1679543e0c6600224679453e0c6041800891e167976290726002247019e550c608980092e3a7859e551366
  | 6, 1, 14 => 0x1e1679544d872035800891e167949318726002247859e3e0c60fd800891e167983318726002397859e550f8319800891e16797b550c66002248359e551203e1800892056795439c8d6002247859e3e0be13d800891c4550f831822600224785543e0c60a1800891e1618f8318376002247859e550f82318008fa0f679543e0c6600224785c0550c60dd800891e16d5543e0c66
  | 6, 1, 15 => 0x233891e1679544a5800891e157154318726002337cde1679543e1800891e1679544d9296002247859e5510e3e1800891e1679542b472600224785d64e4c61c9800891e16795435cc6600224785ca679543e180092dda679543e0c66002247a5e1679543e1a2a891e1679543e0c679422483d9e550f8319c008920f678f83184f6002247859e551223e1800891e1678f83184d6
  | 6, 2, 0 => 0x2247859e4a4c613d800891e1679544508d6002247b19e550f831980089204679543d0c660022481de1679543e18008ea247859e5505a60022467969550f80898008919e551363f822600224785c962139319800891e167983488f860021e63d543e0c603580089215514f8318376002247859e605544d98007859e3187213c0d6002397859e60cf8319800891e1679543185f6
  | 6, 2, 1 => 0x2247859e550ea319800891e17259e618c66002247859e57554319800785c9550e23180d6002406794c3e0c6089800891e1678f831869600224855e167914319800891e1678f818c4f600224785c2651543198007859e530f8318036002247859e630f8319800891e15a5543e0376002247858f524f83198008ade1679543e0c66002247859e4fcc61c9800891e1679544c4c66
  | 6, 2, 2 => 0x22478594550c61c9800901e1530f831837692e247859e524f8319c00891e1679544a0e76002247859e4a0f813d800926247859e551366002247859e551361c98008921b845e13e0c66002398159e550f83198008e9e1679544d80d600224679543e0b20598008919e550f8318176001543e0c60dc2203580078597550f8318016002247e19e55129319800891e16e5544d8f86
  | 6, 2, 3 => 0x2247859e4d89f13d800891e16999e550c66002247859e5e96955180091997550f8318226002247859e3e0c612d800891c7550f831822600224785b4679543e1800891e16e4f83184f60024b891f4679543e1800002247859e5512f50023e7859e550c61c9800891e1679543e02d60022c891e1679544d9a247859e551103e0c67002248159e550c61e180089204679863e0c66
  | 6, 2, 4 => 0x8a2247859e551363e1c007859e550f81680d6002247859e620dd23580089de1678f83184e600224785b2678f813d800891f86e5543e0c66002247859e551091c9800891e16795445cf86002247859e550f823d8008921e63d543e0c660022486e01785543198008e5e1679544d8f8600240891e16797a319800891e1678c61c84f600224679543e0ce065a24785c9679544d9207
  | 6, 2, 5 => 0x2247859e5bd543e18007859e641543e0c66002247859e551183e1800891e167980550c66002247859e464f813d80092dda679544d8f86002247859e550f833180092d9e550f8318246001e1679763e0a4035800891f86795431872600224785543e0cf0dd800891e17419e3e08d6002247859e551361e180092e01679543e0c66001e1679543e0c6035800891e167954318836
  | 6, 2, 6 => 0x2248798f524f8319800891e1679223e04f60022467954234720898007859e5513c3e0c66002247859e550f8199800919e1671543e0c6600244785b2679543e18008e5e1678f83184f600224845f47859e3e1800891e1678dd3183e6002247859e504c61c98008919e5513d3e0c6600226785543e0c60d9a247859e550f83189a7002447859e550c61c9800891e1550f82e4376
  | 6, 2, 7 => 0x92e2478594550f8319c00891e16797b504c66002247859e438f813d800891e15508d1c8376002247859e5511e319800892057759e550c660024b7699e3e0c613d800892117859e3e08d6001e1679493e0c60358007859e60cf83180d60023a891e1679544d9800891e16f1543e0c6600224550f831837089800891e1679544c0f86002247f9e172554319800891e172554388c66
  | 6, 2, 8 => 0x23a7859e618ee319800901e1679503e0c6600224805e1679542358008919e550f8294226891e1679543e0c6251c008919e5511c31822600224785543e0c60b1a4b8f9e1679543e0c67001e1679543e0c6161800891e1679544d8bc6002248399e550f8319800785d64e4f83180d600224785ba551163e1800892017d1e1679546002247859e550f4235800891e16798c4d8f86
  | 6, 2, 9 => 0x224785ba550f8259800891e167967550f8600224785bf67954319800891e1679763e0a46002248559e3e0c6151800891e15511c31837600224785d63e0c6165800891e1679543e0c66002247859e550f81698008919e5e95431822600224785a53e0c6129800891e1679544d805600224785dd679544d9800891e1679763e098600224785544d8370c1800891e1550f8318206
  | 6, 2, 10 => 0x2248159e5512239d800891e1678f831811600224785ba649543e1800891e16d194550f86002247859e4d87213d8008e6056795439cc6600224855e1679884d98008920471d543e0c66002247859e618f8235800891e172577550c6692e447859e550f8319c00891e1679543e0ba6002247857a550c60dd8008e9ff7859e550c6600224785c0679542358008921f785543e0c66
  | 6, 2, 11 => 0x1e1651543e0c6035800891e1711543e08d6002247859e5d8f82f98008ea047859e550c66002247859e60d544d9800891e1679544b0f86001e1679544d8f8035800891e1679493e0c66002247859e60cf8319800891e167954444c66002247e5dc679543e1800891ba550f82b0226002247859e551360f9800891e1679393e0be6002247859e504f82e18008921e63d544d8f86
  | 6, 2, 12 => 0x2248559e514f8235800891e170d543e0c6600224679543e0cd319800891e1725544d8e2691a2483de1550f8319c00891e1679543e0ad600224785d64e4f83198008921e63cf83184f6002397859e5513639d80092df3679543e0c66891e1679544d8f8269c00891e1679543185c6002247859e550f830d800891e8679543186e68e5e1679543e0c61c9c00891e172dc0679546
  | 6, 2, 13 => 0x224785c9388c613d800891f86e99e550f860024a891e14e4f83198007e19e550f83180d60022483dc9550f8319800891e16e954470ac6002247859e551053e18009121e63d543e0c66002247859e5d9413e18007859e551093e00d600224785cc550f831980089204550f8318376001e1678f83184f035a4b925e1679543e0c6700224551363e037089800891e1571543e0c66
  | 6, 2, 14 => 0x224785cd551163e1800891e1659543e0c6600000891e1711544d9400891e167954434f86002247859e580f83198008ea247859e4d84f6002247859e551343d18007859e504f83180d68ea287859e550f8319c00890f83184f0dc226002247859e550f8179800891e1679544d8ec6002247859e568f8319800891e16793f3e0c6600224679541c8630898008920f679883e0c66
  | 6, 2, 15 => 0x246891e15a5543e18008919e5d4f83182260022478554388c609d800891e17419e31872600224785593e0c60dd800891e1679544d8f8600233679543e0b8089800901e16794c3e08d6002247859e550f8239800891e15507218c376002247859e551361b9800892157499e3e0c660023a7859e551273198008921b550f83182260019e550f823422035800891e1679823e0c66
  | 6, 3, 0 => 0x91a247dde1679543e1c00891e1679544d848600233785543e0b80dd800891e16b19e551366002247859e551142e1800891f9550f82c837692e247859e55114319c008f9e1679543e0c6600224785a9550f8219800891e1679543e0606891e177d9e551363e1c00891e1741b2678f8600224785ce4e4f83198008e9e171d543b8c660022478594550f8319800785543e08d0dc0d6
  | 6, 3, 1 => 0x224845e1678c61c9800891e1679494d8f8600224811c967954319a247859e550f8234637002247859e528f8319800891e1679834d8f8600224785543e0d03198008159e550e73180d6942247859e550f8319c00891e1678f83184f6002247859e550e7169800891e1679885510e6002247859e3e05a13d800891c9679544d8226002247859e62d543e1800891e15d4f8318376
  | 6, 3, 2 => 0x891e16795445110319c00891e1679563e0c66002247d19e550f8089800891e1725544d8376002247e19e550f8319800891e1651453e0c6600225679543e0c6085800891e1679633e0c66001e1679543e0c60198008e99e550ee3182260024678597550f8235a247ade1679543e0c6700224785543e0c61b5800891e167954424f8600244785544e4f8319800891e171d543e08d6
  | 6, 3, 3 => 0x22478de1550f8319800891e1731544d8f8600224679543e08d0898007859e5513639c0d6001e1679363e04f0358009022483d9e3e0c66002247859e504f8319800891e16a19e550f860022483d9e5a5543e18008e9e1550ee31837600224679543f0c6089a4b919e1551393e0c6792e247859e54cf8319c00891e167988438dd600224785d64e5363e1800911e1679543e0c66
  | 6, 3, 4 => 0x1e167954450c6035800891e16795430872600224785543e08d0dd80092e117699e3e0c66002397859e550f4319800891e1759943e0c66002407859e530f82f9800891e1679543181c692e467859e550f8319c008e6057859e550c66002247859e619283e1800891e1679543bcc66001e1679543e0c90358008f9e1759393e0c66002247d1e1550f80dd800891e167976551146
  | 6, 3, 5 => 0x24b805da67954319800891e1679873e0c66002248159e550e7319800891e16795431881600224785943e0c6291800891e1679544acf860023a7859e5513649d800891e1701b267954600224785543e0c621d8007859f550f83180b60024b7699e550f4319800891e1678f8318a66002247859e618c61c98008921e651543e0c66002247859e5513618da4b891e17419e3e0c67
  | 6, 3, 6 => 0x2247859e6350a3e18008921567945318726002247859e3e0c6149800891e1679543e01a60024b7699e550f8309800891e167976428f86002247859e5e954235800891e1679543e0c5600224785393e0c6095800891e1551003e0c660023e7859e551363e180089221785543e0c660022478594551363e1800891e1711543187260024b805e167954319800891e1679544708d6
  | 6, 3, 7 => 0x2247859e55112319a4b91a05679543e0c670022478554404c60c1800891e1679544d8a9600239785c4550f8319800891e1650f83184f6002247859e550f83258008921e7418f3e0c66002247859e550f8311800891e167978550c6600224679543e0be089800891fa679543e0c66002247859e551292c9800891e1679544d8e76002247859e4d8f813d800892056798339cc66
  | 6, 3, 8 => 0x224679573e0c6075800891e167954450c6600224785543e0be0dd800891e16796955072600233891f8679543e1800891e16793613c486002457859e550f8319800891f8679544d8f86001e17419e3e0c60358008919e550fd3e0c669423e7859e550f8319c008f9e1678f83184f600224785c4551223e18008ea04679543b8c66002247859e551353e18007859e620dd3180d6
  | 6, 3, 9 => 0x92e467859e551363e1c008cde1679753e0b86002248119e550f8235a4b891e17019e550c67002247859e424f813d80067954318720880d600224785a3678f8319800891e1679834d8e76002247859e505363e18008920f550f8318376002247859e3e0d51198009121e785543e0c66002397859e55136319800891e167976450a4600246891e15e954319800911e1679544d8f86
  | 6, 3, 10 => 0x24b77d9e550f8319a3a891e1679544d805700224679544a4c6089800891e1679543e0bf600224785c167954319800891e171d544a0f8600246869e1550f831980078554318720dc0d6002447859e3e0c613d800892037859e550c6600224785543e0ac0ad800891e16797c3e0c66002407859e530c61c9800845e1678f83180d6002247e19e3e0c613d800891e167954318496
  | 6, 3, 11 => 0x2397859e550ee319800891e155129318376002248159e5513639d800891e1679543e064600224785d04e4f8319800891e1550f83183a60022483d9e5e9543198008921b7d1e1550f86002247859e5c4f8319800891e1679543d4c6600224679543e0630898008919e3e08d13c226002247859e5f4f83198007859e550f43180d6002247859e62154169800891e1679533e0c66
  | 6, 3, 12 => 0x1e167988551360358008921e7018f550c6692e2477d9e550f8319c00891e167954418f8600224785d0678f83198008921b785543e08d6002247e5e1679413e1800891e167988374c6600224679544a0f8089800891e1550f818c3760024678597550c61c9800891a1550f83181f600224785c7550c61c9800891e13e08d13c376002247859e584f8211800805e1679543180d6
  | 6, 3, 13 => 0x22467954318720898008919e5513627c22692e247859e550f831dc007859e618f83180d692624879e1550f8319c0089205678e73184f6002247859e5d4f8235800891e1551283e03768ea247859e551454d9c00891e1678f8318266001e17019e550c6035a4b891e167969550f87002246e5543e0c6089800891e16bd393e0c668ea247859e524f8319c007859e550f83080d6
  | 6, 3, 14 => 0x22478554318720dd800891e167954318416002247859e5513637d800891e15513627c376001e1711543e0c6035800891e169d9e551366002247859e579544d9800891e16795431871600224845e1678f83198008cde16795449cf86002246c99e550f8089800891e16797f551366891f67859e550f8319c00891e16795e318686002247859e5512f3e1800891ee679543e0c66
  | 6, 3, 15 => 0x2247859e620ec319a4d891e1679543e0c6700239679543e0c6089800891e1679544bcbe6002247859e550f4319800891e16c9543e0376002247859e4d8e713da4c891e1679543e0c670023a7859e550ee235800891e16795429c72600246785c5550f8319800915e1651543e0c66002247859e3e0a410d8008919e551193e0226002247859e55136451800891e1679544d89d6
  | 6, 4, 0 => 0x224859e1678f8319800891e1701544e4c6600246891e1725544d9a4b919f9679543e0c6700239785543e0c60dd800891e1679143184f600224785ad550f8319800892017859e550c66002247859e550f8061800891e1679544d8e460022478554464f80dd800891e167985551366002247859e5d4f82918007859e550fb31809600215679453e0c60358008919e551223e0226
  | 6, 4, 1 => 0x2247e5e1679544518008919e550f83188960022478554438f80dd800891e1679863e0c66002247859e5d4f82f9800891e17019e550c6600224785c9679544a18008921e7419e3e0c660024b769543e0c60dd800891e1721543e0c66002247859e550f8309800891e167988551366001e167969550f8035800891e1679544d8eb60022467954438f8089800891e1551223e0376
  | 6, 4, 2 => 0x224785d1550f8319800891e1741943e0c66002247859e551083e1800891e16e9542b072600224785c4550f8319800785544ecf83180d600224785d0679363e1800891e167954424806002248119e551283e1800891e1678f8318856002247859e5510b3e1800891e1679884d8dd6891e17819e550f8319c00891e1725493e0c66002337859e550f8245800891e1679403e0c66
  | 6, 4, 3 => 0x2337859e551292e1800892117859e4d8f86002247859e3e0c60798008920c679543e0c6600224825e1679543e1a24835e17259e550c6700224785c967954465800891fd679543e0c66002248119e550c61c980089215679453e0c6600224791543e0c60d18008919e551361c8226002248559e524f83198007859e550f83183c600246785b7550f831980089205679543d0c66
  | 6, 4, 4 => 0x2247859e550f831d800891e1679542cc7260024b7fd9e550f83198008919e3187213c2260022483d9e550f8235800891e1679544d8f46002247859e5a5543e1800891e1679544d8fe6002287859e550c61c1a24879e1725544d8c6700224785544d8720dd800891e1679754a4c66002067859e550f8319800891e1711833e0c660022479de167954319800785c7550f83180d6
  | 6, 4, 5 => 0x224784c61c84f0dd800891e1679543dcc6600224679543e0cc0898008ca247e59e550f86001e16793a3e0c6035800892017859e5513660019e550f8318220358000023a8119e550c65002247859e3e0c60cd800891e1679543e045692e247859e5e954319c008918f550f83180e6002247859e55109169800892157859e3e0be6002247859e60d36319800911e17419e3e0c66
  | 6, 4, 6 => 0x233785b9550f82e1800891e1678f43184f600224785543e0c603d800891e1678f83186a60022486de1550c61c9800901e16794c3e0c66001e16795423472035800891e167964551366891f97a99e550f8319c00891e1679544ccf86
  | 7, 0, 0 => 0x2247859e62154318727002247859e550f82348a700224785d4679543e0c67002248559e550f831822700224679543e0c60880d700229891e1679543e0c6700224785d6679544d8f8700224785da67954318727002247859e514f83184f7002247859e550f8318517891e1679543e0c62c88d800224785ba6795431872700000785543e0c60dc0d6002247859e551413e0c67001e1679543e0e73180d700233891e1679543e08d7
  | 7, 0, 1 => 0x2247859e551363e0a47002247859e63d543e0c6700224855e1550f831837700224785543e0c60dc0d7002247859e550f83184e7002247859e65d543e08d700000919e165d543e0c66002247859e551093e08d700000891e171d543e0c6600240891e16794c3e0c6792e247859e551523e0c68002247859e550f8318637002247859e3e0c62344f7002247858f551393e0c678ea247859e550f83187288921e7859e551363e0c68
  | 7, 0, 2 => 0x246891e165d543e0c6700224679543e0e231822792e247859e5d9543e0c68002247859e551483e0c67000008919e550f83182260024b785da679543e0c67002247a1e167954318727002247859e550f83184c700238891e1679543e0c67002247e5e1679543e08d792e247859e551393e0c68002247859e3e0d53184f7002247859e551283e0c67002247859e550f83b88d700224785543e0c60dc2e700224785d6678f83184f7
  | 7, 0, 3 => 0x231891e1679543e0c67002247b5e1679543e0c67002247859e551363e04f700224785b2679543e0c67001e1679543e0c62e00d700224679543e0c60881b7001e167d9e550f83180d7891e167976550f831843800000891e1550f8318376002247859e64d543e0c67002247859e5514e3e0c67002247859e550f839cc6700000891e167954234726002247859e551363189f7002247859e3e0c62904f7001e1679543e0c60340a7
  | 7, 0, 4 => 0x2247859e551223e0c67002247859e550f8398c6700240891e16795431872792e247859e621543e0c6800224785dc679543e0c67002247e5e1679543e0a4700224879e167954318727002247859e3e0c613c487002247859e551193e0c67002247859e550f8338c67002247859e550f8318a1700224815e16795431872700224785ba679543e0b87002247859e550f8318257002247859e550f8318a9700224785543e0e2318377
  | 7, 0, 5 => 0x2247859e550f8318597002247859e585543e0c6700224785ba67976550f878ea247859e550f83180580022478554530f8318377002247859e550f8318b77001e167976550f83180d7002247859e5510e3e0c67002247859e639543e0c67002248799e63d543e0c67891e1679543e0c623472800000891e16797a550c66001e1679544e4f83180d70022467954530f831822700000891e167954470c66002247859e60cf839cc67
  | 7, 0, 6 => 0x1e17699e550f83180d70023a892057859e550c670023f891e1679543e0c6700224785c967954388c67002247859e550f8318b87002247859f679543e0c67002248159e550f839cc67002247859e550f8318ab7001e16e99e550f83180d70024b891e1679543e08d700000891e16e9543e0ac600224879e163d543e0c670024e891e1679543e0c67002247859e550f8318887002247859e63d544d8f87002247859e550f83180a7
  | 7, 0, 7 => 0x8ea247859e551453e0c68002247859e5513631872792e24879e1679543e0c68002247859e63cf83184f700224679543e0c62c822700224785a1679543e0c67002247859e551523e0c67002247859e3e0c613c4e700224785d0679543e0c6700224785b6679543e0c67001e167988550f83180d70000089204679543e0c66002247859e62154374c67000008919e551363e0226002247859e5510a3e0c6700224679543e0c60dc227
  | 7, 0, 8 => 0x225891e1679543e0c67000008919e3e0c613c226002247859e5fd543e0c6700224785543e0c62c8377002247859e551393e0c67002247859e3e0c613c4c792e247859e550f831800800224785de679543e0c6700224869e1679543e0c6700224785543e0c60dc2270022488de1679543e0c6792e40891e1679543e0c6800000891e1551363e037600224679543e0c627c227002247859e551363e0e7700233891e167954318727
  | 7, 0, 9 => 0x2247859e3e0e73184f7002247859e635543e0c6700000891e1679541c8636002247859e551283e0ee7002247859e551143e0c67002247859e550f83189d7002247859e5d9543e0c6700224785c9679543e08d7002247859e550f837cc6700224785543e0c627c37700224785a7679543e0c6700224845e1679543e0c67002247859e579543e0c67002447859e63d543e0c67002247859e55114318a4700224785af679543e0c67
  | 7, 0, 10 => 0x891e1679753e0c6600246891e1725543e0c67002057859e550f83180d700224785da679543e0c67002247859e551503e0c67000008cde1679543e0b86002247859e550ee318727002247859e515393e0c6700000891f9679543e0b26002247859e550f8390c6700224785ba679543e0c67002247859e615543e0c67000008921b785543e0c66000007859e550f82340d6002247859e65d5431872700000891e13e0c613c376
  | 7, 0, 11 => 0x2247859e551363e0b87002247859e619543e0c6700224785d6679393e0c6700000891e17259e55136600224855e1679543e08d7002407859e550f83180d7002247859e550f82340d7002247859e551163e0c670023a891e1679544d8c67002247859e621543e0c670021e7859e550f83180d7002247859e550f83acc6700224785a5679543e0c6700224785bd679543e0c67002247859e550f8318807002247e5e167954318727
  | 7, 0, 12 => 0x224679543e0c61c822700224785543e0c60dc327002247859e3e0c62e04f7002247859e4e4f8318a47002247859e550f8318967002247859e550f83c8c6700251891e1679543e0c67002247a1e1679543e0c6700224679543e0c608821700000891f47859e550f86002247859e550f8384c67002247859e55136428f87002247859e620f8374c67000008e9e1679543b8c6600224785c5679543e0c6700233891e1679543e0b87
  | 7, 0, 13 => 0x891e1679543e0e731872800224815e1679543e0c6700236891e1679543e0c67002247e19e550f8318b8700224679543e0c62b02270023a891e1679543b8c67002248559e551453e0c67002247859e550f83888d7002247859e5d8f8318a47002247859e551394d8f8794a4b891e1679543e0c68002247859e649543e0c67002247859e550f83185a700228891e16795431872700000891e1679543e08d60022f891e1679543e0c67
  | 7, 0, 14 => 0x2247859e550f831800700224785ba679544d8f87002337859e550f83180d700240891e1679543e0c67002247859e4e4f83184f7001e1679544d8f83180d700224785543e0c62b0377002247859e651543e0c67002247859e550f83d0c6700224879e1679543e0c67002247859e550fe3e0c67002247859e635544d8f87002247859e550f83188470023e7859e551393e0c6700224785543e0c61c8377002247859e5d9544d8f87
  | 7, 0, 15 => 0x2247859e550f8318197002407859e5514c3e0c67002247859e5514c3e08d700224851e1679543e0c6700224785b7679543e0c67002247859e591543e0c6700224785cd679543e0c67002247859e5c1543e0c67002247859e550f831836700224785da679544d8f87002247859e550f8318247002247859e5d8f83184f7891e1679543e0c62908d800247891e1679543e0c6700224805e1679543e0c670024b891e167954318727
  | 7, 1, 0 => 0x1e1679543e0ee3180d7000008920f679543e0c6600224785d06798f3e0c6700224785da678f83184f700000891e1679543e0be6891f9785c9679543e0c680023a8919e550f8318227001e167997550f83180d700224785ba678f83184f700224785c0679543e0c6700243891e1679543e0c67002247859e55136458f87002247859e5511c318ac7002247859e621544d8f87002247859e550f83189b700224879e1679493e0c67
  | 7, 1, 1 => 0x2247859e551363e05a7002247859e550f8318a37002247859e550f823437700224785ba679413e0c67002247e5e16e99e550f87001e1679543e0c6034097002247e1e1679543e0c6700224785c967954318727001f97859e550f83180d70023a891e1550f831837700224785b8679543e0c67002247859e551473e0c67002247859e550f8318017002247859e620f83184f700224785c6679543e0c6700224785a5678f83184f7
  | 7, 1, 2 => 0x224879e1679544d8f8700000891e1679544a4c6600224875e1679543e0c67002247859e550f8344c67002247859e550f827c8d700224815e1679544d8f87002247859e550c61c8707002468919e550f8318227002247859e550f83b4c67002247859e550f83181d7002247859e550f82c88d700224785543e0c60dc34700233891e1679543e0c67002247859e550f8234227002247859e551363e0c67000007859e550c61c80d6
  | 7, 1, 3 => 0x224815e16795439cc6700224815e1678f83184f7002247859e550f83ccc6700252891e1679543e0c67002247859e65d543e0c6700224855e16795431872700224679543e0dd318227002247859e551093e0c67002247f1e1679543e0c67002247859e550c61c80d700240891e1679544d8f8700000891e1679543e0636002247859e5f9543e0c6700246891e1550f831837700000891e1678f82344f6002247859e550f83188a7
  | 7, 1, 4 => 0x224679543e0c623422700240891e1678f83184f7002247859e550f8318097002247859e5b9543e0c6700224785c06798f550c67002247e5e1679543e0c67002247cde1679543e0c6700227891e1679543e0c67002247c9e1679543e0c6700224785543e0dd31837700224879e1678f83184f7002247859e550f83b8c6700224785cd679544d8f8700000891e1679544a0f860022467954514f8318227002247859e550f8318307
  | 7, 1, 5 => 0x2247c1e1679543e0c6700000891e16c99e550f8600224785543e0c62343770024b7859e550f83180d7002247859e550e2318727002247599e550f831822700224881e1679543e0c67002247859e550c61c86b700000891e167954318726002247859e551423e0c6700000891e1679544d89f600224785a9679543e08d700224791e1550f83183770022478554514f831837700000891e16e5543e0c6692e24785c9679543e0c68
  | 7, 1, 6 => 0x92e24855e1679543e0c6800228891e1679543e0c6792e247859e550f83180d800233891e1679544d8f8700000891e167954488f86002247859e550f83187c7002247855b550f831837700224679543e0c6290227000008e5e1679543e0c66002247859e550f83187f7002247859e551193e0e270022467957550f831822700224785d6550f831837700224835e1679543e0c6700000891e167954464f86002247859e550f8318467
  | 7, 1, 7 => 0x892057859e550f831872800233891e1678f83184f700239891e1679543e0c6700226891e1679543e0c67002247859e550f82b08d7002247859e5513639cc67002247859e4d8f83184f7002247859e550f83189e7001e17259e550f83180d7002247859e5514c31872700000891e167954438f86002247859e550f823472700224785543e0c6290377001e1679543ecf83180d70000092dda679543e0c6600224785c4550f839cc67
  | 7, 1, 8 => 0x2247859e550f83184370023c891e1679543e0c67891f97859e550f831816800233891f97859e550f87002247859e550f8380c6700224785543e0c613c377002247e5e1679544d8f87002247859e5511c3e0c67002247859e550f8368c67002247859e551363e0ee70024b891e1679543e0c670024b891da679543e0c67002247859e550f823486700224679543e0c613c2270022478554404f8318377002247859e65d544d8f87
  | 7, 1, 9 => 0x2247859e5d5543e0c67002247859e550f83189c7002247859e550ee39cc67002247859e3e0ee3184f7002247859e550f8318b17002247859e550c61c8227002157859e550f83180d7002247859e550f8318757002247859e550f8318af700000891e1679544d872600224785d5679543e0c67002247859e550c61c8377002247859e5e9543e0c67002247a9e1679543e08d700232891e1679543e0c67002247859e65cf83184f7
  | 7, 1, 10 => 0x8921e63d543e0c66002246798f550f831822700000891e1678c61c84f600224785c9679543e0c67002247859e550f8318a2700224835e1679544d8f87002247859e550fb3e0c67002247859e550c627c727002247859e621393e0c670023a891e1679543e08d700224845e17699e3e0c67002247e5e1678f83184f7002247859e550f83181f700227891e1678f83184f7002247859e550c62c872700224785c9551393e0c67
  | 7, 1, 11 => 0x2247859e550f8318707002247859e550f83189a7002247858f550f83183770024b89205679543e0c67001e27859e550f83180d700224865e1679543e0c67002247859e550f8318547001e1679543e0e23180d700224799e1679543e0c6700224785d3679543e0c6700224805e17699e550c67000007859e550f83180d68ea24879e1679543e0c68002247859e3e0c613c467892057859e550f8318138002247859e551243e0c67
  | 7, 1, 12 => 0x2247859e551383e0c67002247859e550f83182e70024b891e1679544d8f8791a24815e1679543e0c6800224855e1679543e0c67002247859e550f8318397002247859e550f83180d7000008ea247859e55136600000891543e0c60dc226002247859e550f831807700224679543e0e731822700224785c4679543e0c6700000891e172554388c6600246901e1679543e0c6700246891e1679543e08d7001e1679543e0c6034087
  | 7, 1, 13 => 0x224855e1679453e0c6700240891e1679763e0c670024b891e1678f83184f7002247859e550d9318727891e1679543e0ee318728002247859e551453e08d7002247859e551443e0c6700240891e1679393e0c67001e167954530f83180d70023c891e1679544d8f87002247859e5a5544e4f87002247859e550f82e0b27002247859e550f83748d700224785543e0e731837700224679543e0ce318227002247859e550f81c8637
  | 7, 1, 14 => 0x2247859e550f83181b700224785d6679543e08d7002247859e550f831808700224785c9679544d8f8700224785d9679543e0c6700224785df679543e0c6700224789e1679543e0c67002247859e550f8318c27002247859e550f83183d7002247859e621544d8c67002247f9e1679543e0c67002247859e550f8388c6700000891e1679763e0a46002247859e550f83186b700000891e1679543e0c6600000891e1679543e05a6
  | 7, 1, 15 => 0x1e1679543e0c62c80d700240891e1679883e0c67001e1679543e0c60880d7002247859e66d543e0c67000007859e551363e00d600000891e1679493e0c6600224679543e0c62e022700000891e1679833e0c6600224855e17599e3e0c67002247859e669543e0c67001e1679543e0c60dc0d700224785d2679543e0c67002247859e550f8370c670023a7859e550f83b8c67002247859e550c62b072700224879e1725543e0c67
  | 7, 2, 0 => 0x224799e1678f83184f7891e1679543e0c627c9a8000007859e3e0c613c0d6002467859e65d543e0c6700224855e1678f8318a4700224785c7679543e0c67002247859e5514c3e0c6700000891e1759393e0c66002246859e550f8318227001e1679543e0c627c0d700224889e1679543e0c6700224785543e0c62e03770022487a15679543e0c6700224785c9678f83184f70022485de1679543e0c67002247859e550f82908d7
  | 7, 2, 1 => 0x2247859e550f83c4c67002247859e550f82344f70024b891f9679543e0c670023a891e167954318727002247859e5a5543e0c670022467976550f831822700224855e1651543e0c67002247859e5dd543e0c67002258919e550f8318227002247859e550f831827700224841e1679543e0c6700224785be679543e0c6700224855e1679544d8f8700224679544e4f8318227002247859e551363e00d7002247859e550f8394c67
  | 7, 2, 2 => 0x224785d7679543e0c6700000891e1651543e0c66002247859e551363e0e2791a247e5e1679543e0c68002247859e550f8318167002247859e550f8318227002247699e550f831822700000891e1679544d8f86002247859e551043e0c67002247859e550f8318377002246e99e550f83182270022478576550f831837700224855e1678f83184f7002247859e3e0c613c0d792e247859e550f831872800224785544e4f8318377
  | 7, 2, 3 => 0x891e167954424f86002247859e3e0e23184f70022478588550f8318377002247859e550f8318b0700000891e1678f83184f600224785b0679543e0c67002247859e5e9544e4c6700246891e1679543187270024b8e9e1679543e0c6700229891e1679543e08d700224785da550f8318377002247859e550f83189f7000008f9e1679543e0c6600224785ba550f83183770022467988550f8318227002247859e550f8318b27
  | 7, 2, 4 => 0x2247859e618f83b8c670024b919e1679543e0c67002247859e551373e0c67001e1679543e0c62b00d7002247859e5c9543e0c67000008919e550f8234226002247859e55145318727891f97859e550f83188d800000891e1679413e0c66002247859e5514c4d8f87001e1679543e0c61c80d700000911e1679543e0c66002247859e550dd3187270023e891e1679543e0c6700000891f8679543e0c66002247859e63d543e08d7
  | 7, 2, 5 => 0x224785d667954318727002247859e550f8318037002247859e550f8318b57002248799e550f831822700224679543f8f8318227002247859e550f8318aa700244891e1679543e0c67002247859e530f83184f7002247859e605543e0c6700000891e1550f8234376002247859e550f839c8d7002248159e550f8318227002247859e550c6234727002247859e551293e0c6700224785a9679543e0c6700224785ba679543e0ac7
  | 7, 2, 6 => 0x1e1679543e0c60340b7002247859e551363e0227002247859e550f8364c67002247859e550f831832700224879e1550f831837700224785c967988550c6700000892056795439cc6692e46891e1679543e0c68002247859e551363e0377002247859e5510e3e0dd792e247859e671543e0c68002247859e5d4f8318b87002408919e550f831822700224815e1550f8318377002247fde1679543e0c67002247859e550f83180e7
  | 7, 2, 7 => 0x2247859e3e0c613c3770024b891e1679543d0c6700224785543e0c60dc367001e1679543e0cb3180d700249891e1679543e0c67002247859e550f8318727002247859e551363e09f70023a7859e550f83180d7002247859e550c61c8687002247859e550c61c86e7002247859e550c629072700224679543e0c608819700240891e1550f8318377002247859e551363e0b2700224811e1679543e0c67002247859e550f8318217
  | 7, 2, 8 => 0x224785ba550f8318ac7002247859e550f8318867002247859e3e0c627c4f7002247859e550f8234887002247859e595543e0c67002247859e665543e0c67002247859e3e0c62c84f7002247859e585543e08d792e247859e551453e0c680022c891e1679543e0c67002247859e3e0c613c227002247859e550f8318ac70022486de1679543e0c6700000891e1679544d8e7600000891e1679363e04f6002247859e410f83184f7
  | 7, 2, 9 => 0x2247859e551273e0c67002247a9e1679543e0c67002338919e550f831822792e24785d6679543e0c68002247e5e1679543e0b2700224679544d8f8318227002467859e550f83180d700224815e17259e550c67002247859e550f83187870022486de1769543e0c670024b891e1679543e0c27002247859e550c61c84f7002247859e550f82e08d700000891e167954450c6692e247859e550f83188d8001e1679543e0c60340c7
  | 7, 2, 10 => 0x22467997550f8318227002247859e5d9543e08d7002247859e550f8318137002247859e550f832cc6700241891e1679543e0c67002247859e550f82e0a4792e247859e550f8318a480023a891e1679543e0c67001e1679543e0dd3180d7002247859e551393e08d700224785c7550f83b8c6700233891e1550f8318377002247859e5d1543e0c6700224785544d8f8318377002247859e550f83180b700224679543e0c60881d7
  | 7, 2, 11 => 0x224785ba679543e08d700246891e1551393e0c67002247e59e550f8318227002247859e63d543187270022478597550f831837700000891e17419e3e0c66001e1679543e0c62340d7002247859e550f8318347002247d1e17699e550f8700224679543e0ee318227002247859e550f8318bc700000891e167988374c66002247859e550c61c8637002247859e550f83184a7001e167954514f83180d700224785543e0d1318377
  | 7, 2, 12 => 0x8919e550c61c8226002247859e551363e0ac7002247859e671543e0c67001e17599e550f83180d7002247859e550f823480700224785543e0ee318377002247859e550f8318937002247859e550f831805700224785dd679543e0c6700224785da679543e08d7002337859e550f8318b8700224785543e0c60dc307002247859e551363e072700224785b26798f550f87002247e59e550f8318b27002247859e550f83180c7
  | 7, 2, 13 => 0x891e1550c61c837600246891e16e9543e0c6700224785c9679544d8c67002247859e550e7318727002247859e3e0c61c84f7001e167955550f83180d700224855e1679883e0c67002247859e550f83182b791a24785df679543e0c6800000892117859e3e0c66002247859e5d9543e0a47002247859e621543e08d7002247859e550f8318917002247e5e1550f8318377002247859e551203e0c6700246891e1679543e0c67
  | 7, 2, 14 => 0x2397859e550f839cc67002247859e55129318b8700000892017859e550c66002247859e611543e0c67002247859e5513649cf8700224791e1679543e0c67002247d1e1679543e0c67002247859e551453e0c67002247859e551493e0c670022483d9e551393e0c67002247859e60d543e0c67002247859e3e0c62b04f700000891e1679543d0c66002247859e550f8374c67002247859e550f83183e7001e1679543e0c62900d7
  | 7, 2, 15 => 0x891e1679863e0c6600224785d6679543e0c6700224785c9679543b8c6700224815e1679543e08d700000891e17019e550c66001e1679543e0c613c0d7002247859e5514f3e0c6792e247859e63d543e0c680023a891e1679544d8f8700000891e1679543e0c2600000891e16798855136600224785d6551393e0c67002247859e550f83188d700224785c9550f8388c67002247859e551223e0e77002247859e550f836cc67
  | 7, 3, 0 => 0x2247859e55d543e0c67002247859e550f8318b6700000891e1711543e0c660023a891e1678f83184f7002248119e550f83b8c67002247859e550f831898700240891e1679543e08d700224785b9550f8318b87002247859e550f83b0c6700226891e1550f83183770024b8919e550f8318227002247859e56d543e0c67002247859e550f8354c6700224879e1679543e08d70022483de1679543e0c67002247859e550f8234847
  | 7, 3, 1 => 0x224679543e0c60881f7002247859e551013e0c67002468921e785543e0c670000089215679453e0c66002247859e550f8318c07002247859e55136480f8700246891e1679544d8f87002247859e550f8318687002247859e550f83186e7002247859e3e0c613c4a70024b891e1550f831837700240892157859e3e0c67002247859e550f8318a470024a891e1679543e0c67002247859e550c62e0727002247859e555543e0c67
  | 7, 3, 2 => 0x2247859e5795431872700224785b9679543e0c67002247859e550f83184f700246891e1678f83184f700224785ce679543e0c67002247859e5513931872700000891e167969550f86002247859e551363e0dd7002247259e550f8318227002247859e5b5543e0c67001e16798f550f83180d7002247859e550f8318be7002247859e550f83184870024f891e1679543e0c6700224785ac679543e0c67002247859e5cd543e0c67
  | 7, 3, 3 => 0x240891e1679543e0be7002247859e3e0dd3184f7002247859e551363e08d700000901e16794c3e0c6600224785c9550f831837700000679543e0c60880d6002247859e551454d8f87002247859e5d954318727002247859e550f831810700224785a767954318727
  | 8, 0, 0 => 0x8ce247859e550f8319e247859e551363e0c67902247859e550f8319e24879e1679543e0c67892057859e550f8319c00891e1679543e08d6891e167988550f8319e24785da679543e0c67891e16e99e550f8319e247859e5d9543e0c67891e1679544e4f8319e247859e550f8318b8700224785543e0c60dda247859e550f839cc6700224679543e0c6089a247859e63d543e0c67
  | 8, 0, 1 => 0x891e1679543e0c62c9e247859e550f8318227002247859e551363e1a247859e550f8318377891e167954530f8319e247859e550f8388c67002247859e550f8319a24855e1679543e0c67891e1679543e0c6035c007859e550f83180d6891e17259e550f8319e4b891e1679543e0c67002247859e550c61c9a247e5e1679543e0c67891e1679543e0ee319e247859e65d543e0c67
  | 8, 0, 2 => 0x891e1679543e0c613de247859e550f8318a47891e17599e550f8319e247859e550f83188d7891e167954514f8319e247859e550f8374c6791a247859e550f8319e3a891e1679543e0c67891e1679543e0c62b1e247859e550f8318727002247859e3e0c613da247859e550f83189f7
  | 9, 0, 0 => 0x891e1679543e0c66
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
  | 0, 0 => 0x1e1c718e26001fffffffff001ffc0f81e1001fffffffff0001ffff801f001fffffffff001ffc007fff000003ffffff
  | 0, 1 => 0xffffc007fff0fe000007fff001fffffffff001ffc000000000003ff8000001e00007fe0000003f07e1e0001e38e71d9
  | 0, 2 => 0xffe003ffffffffe000718e26fffffc0f81e1ffe003ffffffffe0000f81e1ffe003fffffff0e1ffff801ff0e003ff801f
  | 0, 3 => 0xf00003ff80000f1e00007fe00f0000007fe0000003f07e1e000003f07e1e0001e38e71d90000038e71d9fffe1c718e26
  | 0, 4 => 0xffffc0001e1f0e1ffff801f00e1fc00001ffffffffffffffffffc000000ffe003ffffffffe000000000f00003ff8000
  | 0, 5 => 0x1e38e71d90001e00071d9fffe1c718e260ffffc007fff0ffe1c000e26fffffc0f81e10ffffc007fff0ffffc007fff
  | 0, 6 => 0xffffc007fff0fe0000000000f1ffc007fe0001ffc0000000f1e00007fe00f1e00007fe0000003f07e1e000000007e1e
  | 0, 7 => 0xf0e1ffff801ff0e1fc0f8001ffffffffffffffe000000000f01fffff8000ffffffffffff0fffffffffff0fe003ff8000
  | 0, 8 => 0x1e38e71d90001e38e0019fffe1c718e26f0e1ffff801ff0e01c71800600001c000000fffffc0f81e1f0e1ffff801f
  | 0, 9 => 0xf0e1ffff801ff0e000000000f001ffff80000001fc000000f001e3ff8019f00003ff8000000003f07e1e000003f0001e
  | 0, 10 => 0x1ffc000000ff1e03ffffe0ffffffff8e3fffe1ffffffff0f01fc007fe0ffe1fffffffff0fffffffffff0fe00007fe0
  | 0, 11 => 0xfffffc0181e1fffe1c718e26fffe1c718e26fffffc0f81e1fffffc0f8021fffe1c018020ffffffffffffffe000000000
  | 0, 12 => 0x1e38e01d90001e00e71d90001e38e71d90001e38e71d90001e00e01c1fffe1c718026fffffc0f8021fffe1c018e26
  | 0, 13 => 0x1ffc000000001ffc000000f00003ff8000f00003ff8000f000000f80000f1e00007fe00f1e00007fe00f1e000001e0
  | 0, 14 => 0xffe000000000001ffff07e1effffffffffffffe003f07e1efffffffffffffffffc0f81e1fffffc000000ffe000000000
  | 0, 15 => 0xffffffff81ff0f1e03f001fefffffc7f81e7fffffc0ffffff000000ffe1efffffc0f8fe7fffffc0f81ffffffffffffff
  | 1, 0 => 0xf00003ff8000f000007180000f1e00007fe00f1e00000e20000003f00e1e000000707e1e000003f07e1e000000700e06
  | 1, 1 => 0xffffffff8e3ffffe1ffffffffffe1c718e26fffe1c000000fffe00000e20ffe000000000001ffc000000001e1c000000
  | 1, 2 => 0xf1fe38e0e39fffffc71fffff001e071f1d9fffffc718fe7fffe1fffffff001e1f8e71d9ffffffffffffffe1e38e71d9
  | 1, 3 => 0x3807018000000000000000000000000000003800000000000007000fffffc7f8fe70001e07e0fc7ffffffff8e3f
  | 1, 4 => 0x1e00e71c10f0000007fe00000038e71d90000000071c0000000000000000000000000000000000000fffe1f81f038
  | 1, 5 => 0x38e70180ffe1f8e0e260001e38e01c10000038e00000000000000000000000000000000038071d8f0e01c71f1c6
  | 1, 6 => 0x1e38e00000001e00071c00001e3807018ffe1e0718e260001e00e01c10001e00000000000000000000000038e71c0
  | 1, 7 => 0x38071d80000000071c0000000000000000003807018001e1c718e260001e00e01c10001e00071d9000000000000
  | 1, 8 => 0x1e3ffffff0001e38e71d90001e38e00000001e00071c00001e38070180001e00000000000038e71c00000038e0000
  | 1, 9 => 0x1e38e7fdfffe1e3ffffffffe003ffffff0001e3fe7fdf001fffffffff0001e3fff1d90001e3fe7fdf0001fffff1df
  | 1, 10 => 0xffffff8f81e1fffffc0ff1e1f0e1fffff1dff0e1ffff801f0001ff8e71d90001e3fe71df0fffff8e7fff0ffffc007fff
  | 1, 11 => 0x3807e18f0e1fc0ffe01000000007e00000000000000000000000000000000000000ffffff8ff1f9fffffc0f81e1
  | 1, 12 => 0x3f07e00000003f070180ffffff001e1000003f00000000000000000000000000000
  | 1, 13 => 0x7e1e000000000000000003f00000000000007e00000003807018000000700e06ffe0000f81e1001fffffffff
  | 1, 14 => 0x3f00000000000007e00000003807018000000000000000003f00000000000007e00000003807018001ffc0f81e1
  | 1, 15 => 0xffffc007fffffe003ffffffffe003ffffff000003fe7fdf001fffffffff000003fffe1e000003ffffff000003f07e1e
  | 2, 0 => 0xfffe1c718e26fffe1ff18e26fffe1c71fe26f0e1fffffe1ff0e1ffff801ff0e1ffff801f0ffffff07fff0ffffc007fff
  | 2, 1 => 0x3f07e1e0001e38e7fd90001e38e71d90001e38e71d90001e38e71d9000000007fc0fffe1ff1fe3efffe1c718e26
  | 2, 2 => 0x1e38e71d9000003fe0000000003fe7fdf000003f07fde000000000000000003f07e1e000003f07e1e000000000000
  | 2, 3 => 0x3fe7fde0001e3fe7fd9000003fe7e1e000003f07e1e000003f07e1e0001e3fe71d90001e38e71d9
  | 2, 4 => 0x1e3fe71d90001e38e7fd90001e3f07e1e000003f07e1e0001e38e71d90001e38e71d90001e0000000
  | 2, 5 => 0x3f07fde000003f07e1e0000000000000001e38e7fd9000000007fc0000000000000000003f07e1e0001e38e71d9
  | 2, 6 => 0x1e3fe7fdf0001e3f07e1e0001e38e71d90001e0000000000003fe7fde000003fe7e1e0001e3fe71d9
  | 2, 7 => 0xf1e000001e000e1fc00001fffe003ffffff001fffffffff000003ff8000001e00007fe0000000000000000000000000
  | 2, 8 => 0x1e000071c0f0fe03ff801f001e00000000000000000000000000007fc0000000007e000000000071c0000000000000
  | 2, 9 => 0xf0000007e000f00000071c00f01ffff801f0f0000000000001e00007e00001e000071c0001e00000000001e00007e00
  | 2, 10 => 0xfffe03ffffff0ffe00007fff0f1fffffffff0f1e00007fe00f1e000000000f1e000000000f00000071c00f0000000000
  | 2, 11 => 0xfffe1c718e26fffffc0fffe1fffffc0f81e1f000000f80000ffffc007fff0ffe00007fe00f1e00007ffe0ffe1c007fe6
  | 2, 12 => 0x1e38e71d90001e38e71d90000038e00000f1e03807ff80f1e00007fe00f1e00007fe0fffe1c71ffe60f1e1c007fe0
  | 2, 13 => 0x1e38e71d9001fe00000000f1e038e7fe00f1e00007fe00f1e00007fe00001e38e7fd90001e38e71d90000000071c0
  | 2, 14 => 0x3f000000f1fe38e7ff90f1e00007fe00f01e38e71d90f00000000000f1fe0007fe00f1e00007fe0001fe38e71d9
  | 2, 15 => 0x1e000000000f1e03f07fe00f1e00007fe00f1e00007fe0000003f07fde000003f07e1e000003f07e1e000003f07e1e
  | 3, 0 => 0xf1e00007fe00f1e00007fe00f0003f07e1e0f00000000000f1e00007fe00f1e00007fe0001e03f07e1e000003f07e1e
  | 3, 1 => 0xf1fe3fe7fff0f1e00007fe00001e3fe7fdf000003fe7e1e0001e3fe71d90f1e03f07ffe
  | 3, 2 => 0xf00000000000000003f000000000038e0000000000000000000003f000000000038e00000fe000007fff001fffffffff
  | 3, 3 => 0xf01ffffffffff00003ff8000f00000000000f00000000000f00000000000f00003f00000f000038e0000f01ffc007fff
  | 3, 4 => 0xffffffff81e1fffffc0f81e1f0e1ffff801ff0e003ff8000f0e1ffff801ff00003ff801effe003fffffff0e003ff801f
  | 3, 5 => 0xf00003fff1c0f00003ff8000f00003ff8000f00003fff018f00003ff8000f00003ff8000fffe1fff8e26fffe1c718e26
  | 3, 6 => 0xf00000000000f001e3ff8000f00003ff80000001e38e71d90001e3fe71d90001e38e71d90001e38e71d90001e0000000
  | 3, 7 => 0x3f07e1e000000000000f00003fffe00f00003ff8000f00003ff8000f001e3fff1d9f00003ff8000f001e38e71d9
  | 3, 8 => 0xf00003ff8000f00003f07e1ef00000000000f00003ff8000f00003ff8000000003f07e1e000003fe7e1e000003f07e1e
  | 3, 9 => 0xf1e00007fe0001e00000000f001e3ffffdff00003ff80000001e3fe7fdf0001e38e71d9f00003fffe1ef00003ff8000
  | 3, 10 => 0xff1fe3fffff9ff1e03ffffe0ff0003ff8000ff1e00007fe0ff0000000000f01e03ff8000f00003ff80000f1e00007fe0
  | 3, 11 => 0x1e000000000000000000000001e0000000000003ffffff000000000000ff1e03fffffe0f1e00007fe0
  | 3, 12 => 0xfffffc0f81e1f0ffffff801ff0e1ffff801f0ffffc007fff0ffffc007fff001fffffffff001ffc000000000000000000
  | 3, 13 => 0x1ffc000000001ffc000000001fff807018001ffc000000fffffc7f8fe7fffffc718e26fffe1c718e26fffffc0f81e1
  | 3, 14 => 0x1e38e71d90000038e00000001e38e71d90001e38e71d9000000000000001fff8e0000001ffc000000001ffc0071c0
  | 3, 15 => 0x1ffff00000001ffc000000001ffc007e00001ffc000000001ffc000000001fff8e71d9001ffc000000
  | 4, 0 => 0x1e38e71d9000000000000001ffff07e1e001ffc000000000003f07e1e000003f00000000003f07e1e000000000000
  | 4, 1 => 0x1ffc000000001ffc000000001ffffe7fdf001ffc0000000001e3fe7fdf000003fe7e1e0001e3fe7fdf000003f07e1e
  | 4, 2 => 0xf1fff8e7ff90f1e00007fe00f1ffc007fe00f1ffc0000000f1e00007fe00f1e00007fe00f1e00007fe00f0000000000
  | 4, 3 => 0xf00003ff8000f01fffff8000f01ffc000000f00003ff8000f00003ff8000f000000000000f1ffff07ffe0f1e00007fe0
  | 4, 4 => 0xffe1ffff801ffffffc007fffffe003ffffffffe000000000ff1fffffffe0f01ffffffe1ef00003ff8000f01ffffff1d9
  | 4, 5 => 0xffe0000071c0ffe000000000ffe000000000ffe003807018ffe000000000fffffc7f8fe7fffe1c718e26fffffc0f81e1
  | 4, 6 => 0xffe000000000ffe000007e00ffe000000000ffe000000000ffe1e38e71d9ffe1e0000000ffe0038e0000ffe000000000
  | 4, 7 => 0xfffe00000000ffe000000000ffe000000000ffe1e3fe7fdfffe000000000ffe003f07e1effe000000000ffe003f00000
  | 4, 8 => 0xffe1e3fff1d9ffe003ff8000ffe000000000ffe000000000fffe03f07ffefffe00000000ffffe38e7ff9fffe00007fe0
  | 4, 9 => 0xfffffff07e1effffff8e71d9fffffc718e26fffffc0f81e1fffffc000000fffe03ffffe0ffe003fffe1effe000000000
  | 4, 10 => 0xffffffff8000fffffc007fe0fffffc000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc0c318622000ac89792e0000ac80780e00006ed25248a0000ad25000a00066492b6ea00066400248a000000929260
  | 0, 1 => 0x36664006d9f036000004915000eedb7b6ea000eed25248a000889b79260000e4092b6e0000425b0360a0002e18630c8
  | 0, 2 => 0x664000d29a64664000508a24552ac80f81e15520009a93615520000a81613360024849153060af6d001f306002480015
  | 0, 3 => 0x740002da9260470e4092ffe047000092db60224427f07e1e224002d05a141122e38e71d91120028a5151664c0c718e26
  | 0, 4 => 0x9b35000018130e13648001f00e13400001f776eefffffff776eef6d6d9f776002dadb7577600248491574088bff9260
  | 0, 5 => 0x1123628a71d90123600061996ed414508e260ad674002c8e0ad414000c065db3500a81e10bf35000499509b77400258b
  | 0, 6 => 0xbf774006d9f0bf1100049150b9774006d8a08977400248a4f164092ffe00b1640006d80224426d07e1e024424006c1e
  | 0, 7 => 0x90a1bd2d000b90a1980d00017ff776daffff7ff1124849157c9776dab6ea3bf776486d9f0bfffdb7ffff0bf999b7db75
  | 0, 8 => 0x1123e30c61991021a30c0019aad41c610c06a0c0bd65000ea0c01c61000680801c21000299b3d80d0181b0e19a4d0015
  | 0, 9 => 0xb0e1bf6d001fb0e112480015b081bf6d000a8081bd25000ab021ab6d0019b0008b6d0000224427606c1e20402760001e
  | 0, 10 => 0x8897fd25248abb16cb6d6d80baf5bf6d0c1ff7e1bfffdb7fc781bdb7db6ab3e1bf6d491fb0efffffb6ffb0ef52dab6f5
  | 0, 11 => 0xcdbb580181a1eed818518a24cc9c1c318622cc9ad80780e0cc9898058020cc9818018020bbf7ff6d6d9fbbf112484915
  | 0, 12 => 0x1123e30e01d91123e00e61d91123c28e51d11123e18e31c91123c00e01c1ecd81c618026dcb9980d8021cedc1c018c26
  | 0, 13 => 0x889ffd25248a889bd8050080f4088adf9260d40889bf9260d408880f80604f1a4092dbe04d1e4092b7e04d1a400281e0
  | 0, 14 => 0xfff112484915aadbdad55a94ddbffdbfb7ebddb535b8370bddbbd89f93e1ddbbd80f81e1ddbbd80d0181ddb110080101
  | 0, 15 => 0xfdfbff6f81ff6d5a676281fefdfbdc6f81e7dffffc0fedffd64cac0fec7edfffdc0f8de7ddfbfc0f81fffffbdadfdbf5
  | 1, 0 => 0xe40889f79260e408087182204e1e4092bee04e1c00108e20224427700e1e224424706e1e224425f03e0e224404700e06
  | 1, 1 => 0xeedcbd758e2eeedc1cf39e66eedc1c718e26eedc1c610c06eedc10508e24eed010400804889efd25248a889c1c210402
  | 1, 2 => 0x5e3da31c8e39efff7c71efbfe52b6871e3b9efff5c718fa7fffc1efbdf7799bc1eab5553eedefdf7beeeeed2f1c638cc
  | 1, 3 => 0x23807018000002004010000021002008000003801000000000807000ffffdc7f8fe73367c47e0fc7fefdbf7d8e3f
  | 1, 4 => 0x1123c08e71c147024092fbe01122428a71d10102408271c0010000004100000240002080000000821040cc983b81f038
  | 1, 5 => 0x1000a38e70581ad4978e1c461123c38e11c11000838e10401000020800000000810400000102638271d8a1c25ce371c6
  | 1, 6 => 0x1003e38e30c80103e18671c80003e38470986643e154aaac1123e10e21c90003e10420880001000000001102c38e71c0
  | 1, 7 => 0x1123638a71d91123428a71d1112342086191112123887119112d0e39c7331123c20e41d1112362086199112102084111
  | 1, 8 => 0x1123e39ef3f91123e38e71d91123e38e71d91123e38e71d91123e38c71991123e30c61991123c38e71d11121838e5151
  | 1, 9 => 0x1367e78e7ddf7763e3defbfd776102dadb753363e3de7bdd112fefbff7fb112bebbff3f91127e7be77db1123efaf71db
  | 1, 10 => 0xddbbdb8f91e1ddbbd88ff1e1b1e3ffef71dfb1e1bf6d411f91a3ffaf71db3163e7ee71df1bf7f78e7ddf1bf776086d9f
  | 1, 11 => 0x20423907e1892a5989d7e01020400907e00020000004800000400002400000000901200ddbbfb8ff1f9ddbbda0fc1f1
  | 1, 12 => 0x42520240a000000000000220403f07e00200023f0721829b353f01381200003f01200200002400000000001200000
  | 1, 13 => 0x224426406c1e224002404814200427f0360a020425b07e0a000427a0741a224425702e0e5524252aa56b000eedb7b6ea
  | 1, 14 => 0x224427f07e1e224427f07e1e224427e07c1e224427606c1e224003f05a14224402d07e14224023c0781c224aca47c8f4
  | 1, 15 => 0xbf775206d9f776427faff7f776002dadb75336427fa7f5f224eeff7fefe224caff7fe7e224427f2fe7e224427f07e1e
  | 2, 0 => 0xeedc3d71ae2eeedc1ff19e26eedc1cf1fe26b2e5bffd7e1fb2e1bf6d481fb0e5bf6d241f2bf777f07f9f2bf776406d9f
  | 2, 1 => 0x224427f27e5e1327e39e7fd91323e38e79d91127e38e75d91123e39e73d9030640927fc0eedc3ff1fe3eeedc1e71ce36
  | 2, 2 => 0x1123e3ae71d9300083fe1240336667fa7fdf234667f27fde234667606d9e234427f07f1e224667f07e9e00066520248a
  | 2, 3 => 0x76520248a3346e7fe7fde3327e3fe7fd93244a7fe7e5e324427f87e1e2244a7f47e1e3123e3fe73d93123e3ce71d9
  | 2, 4 => 0x3361024849153127e7fe77db1327e7be7fdb2247e7f47e9e224527f07e1e1127e7ae75db1123e38e71d90007e524248a
  | 2, 5 => 0x336767fa7fdf336767f87f9f336767686d9f3367e3de7fdd336742da7fd5336742486d95336527f87f1f3363e3ce79dd
  | 2, 6 => 0x8000000003367e7fe7fdf3367e7fc7f9f3367e7ee7ddf3367e76c6d9f3367e7fe7fdf3365a7fe7f5f3363e3fe7bdd
  | 2, 7 => 0x4d1a409293e044e93492927f776802dadb75440eedb7b6ea440889b79260440e4092b6e0440800929260440000000000
  | 2, 8 => 0x91e408275c0387e42482495081e40002480081000000000470e4092ffe0460c0092fe60450a4092f3e0440a4092b2e0
  | 2, 9 => 0x4f1400907f004f12408279c04f10ad25490a4f10000049004e1e4092fee04d1e4092f7e04c1e4092b6e00a1e40907e80
  | 2, 10 => 0x7f7e42dafff54f7e4092fff54f1eedb7ffea4f1e4092ffe04f1e4092ffe04f1e40006d804f1a4092fbe04f180092db60
  | 2, 11 => 0xeedc1cf39e66dfbfd89fffe1ddbbd89f93e1d408889f92604fff7492ffff4fff5092fff54f5e6492fffe4fde5492ffe6
  | 2, 12 => 0x5523e38e71d9112be38e71d95408839e92604f1e6392fff84f1e4292fff04f1e6192ffe8efde5cf3ffe6cf9e5cb3ffe2
  | 2, 13 => 0x1933e38e71d9081fe10424885f1ec39effe05f1e429affe04f1ec196ffe0572fe39efff9552be39ef3f9552b429af3f1
  | 2, 14 => 0x640803f292605f3fe39efff95f3f429afff15f33e38e79d95f31020849114f1fe196ffe84f1f4092ffe0193fe38e75d9
  | 2, 15 => 0x81e6520248a6f1e43f2ffe06f1e42d2ffe04f1e41b2ffe0674e67f2fffe664c27f2fe7e664427f07e1e224c27f07e1e
  | 3, 0 => 0x6f5e67f2fffe6f5e42d2fff46f5427f07f1e6f50024049144f1e65b2ffea4f1e4092ffe02a5e67f07e9e2a5427f07e1e
  | 3, 1 => 0x8008892500008000000000007f7fe7feffff7f7f42dafff5776fe7feffff764ca7fefe7e752be3fef3f96f5e67f2fffe
  | 3, 2 => 0xf40002480000e4088bf79260d4088bbf9260c40889b79260a0088bf5120090088baf1040836889254915800eedb7b6ea
  | 3, 3 => 0xf40eefffb6eaf4088bff9260f4088bff9260f4088b6d0000f40802da9260f40003f81200f40083ce1040f4066648248a
  | 3, 4 => 0xfdbbdbff93e1ddbbd92f81e1f4e9bfff927ff4e99bff9275b0e9bf6d001ff448afff927ef7688bffdb75f4688bff9275
  | 3, 5 => 0xf50acbfff3e0f5088bffd360f40acbffb2e0f408abfff278f4088bffd270f408abffb268fedc9fff9e66eedc9d758e26
  | 3, 6 => 0xf52102484111f40bebffb2e8f4098bff9260d52bebbff3f9b12bebff73d9912bebaf71d99123e38e71d9800be9252088
  | 3, 7 => 0xa24427f07e1e800cad25240af60c8bfffe60f6088bffda60f40c8bffb660f52bebfff3f9f5298bffd371f523e3ce71d9
  | 3, 8 => 0xf6488bffda74f64427f87e1ef64002484814f40cafffb66af4088bff9260e64caff7fe7eb24cafff7e5ea24caff57e1e
  | 3, 9 => 0xcf1e4092ffe0881ec9252480f76feffffffff7698bffdb75b36fefff7fdf912fefaf75dbf64caffffe7ef64caffffe7e
  | 3, 10 => 0xff3febfffff9ff1ecbffffe0ff188bffdb60ff1e42daffe0ff1002484900fc1ecbffb6e0fc188bff9260cf1ec9b7ffe0
  | 3, 11 => 0x889999250000889f5000248088953520240a8893f1042088889110929260889110000000ff5eeffffffecf1eedb7ffea
  | 3, 12 => 0xddbbd80f81e1b8ffff6d249fb8f1bf6d001f8bfffd256d9f8bf774006d9f889ffdb7b6ea889ffd25248a889dbd25240a
  | 3, 13 => 0x899ffd25658a889ffda734ca889fffa5749a889fff25649afffffd7fafefeedffd75aeaeeedd1c718e26ddbffd2fa5eb
  | 3, 14 => 0x99bbfbaf71d999b99baf515199b7f7ae75db99b3f38e71d999b112084111989fffaf34ca989fff2d248a899ffda775ca
  | 3, 15 => 0xaad112404814a89ffff5368aa89fff65248a8a9ffdb57e8a8a9ffd256c8a889ffdb5368a99bfffaf75db99bfff2d659b
  | 4, 0 => 0xbbf3f3ce79ddbbf112484915aadffff57e9eaadfff656c9eaaddbff57e1eaad99bf55a14aad537f07e1eaad537606c1e
  | 4, 1 => 0xcc9ffdb7b6eacc9ffd25248abbffffff7fdfbbffff6d6d9fbbffffff7fdfbbfdbfff7f5fbbf7f7fe7fdfbbf537f87f1f
  | 4, 2 => 0xdfbfffbffffbdfbf529afff1cf9ffdb7ffeacf9ffd256d8acf9fd9b7ffe0cf9f75b2ffeacf9f5092ffe0cf9110004900
  | 4, 3 => 0xfdb99bffd371fc9fffffb6eafc9fff6d248afc9dbfffb66afc999bff9260fc9112480000efdffff7fffeefdf52d2fff4
  | 4, 4 => 0xfff1bf6d491ffff776486d9ffff112dadb75fff112484915ff9fffffffeafedffffffefefed99bffda74fdbffffff7fb
  | 4, 5 => 0xfff352ca79d5fff352486995fff112ca5955fff133c8791dfff13348691dffffde7fcff7fffd1e79cf37fffbda4fc9f5
  | 4, 6 => 0xfff113684915fff512d87f15fff512486d15fff112d85b15fff3f3ce79ddfff3f34c699dfff193ce5955fff1934c4915
  | 4, 7 => 0xffff52486d95fff912dadb75fff912484915fff7f7fe7fdffff777686d9ffff537f87f1ffff537686d1ffff113f85b15
  | 4, 8 => 0xfffbfbfffbfdfff99bffdb75fff99bffdb75fff99b6d4915ffff77faffffffff77686d9ffffff3defffdffff52dafff5
  | 4, 9 => 0xfffffffd7f9fffffffef7ddfffffff7defbfffffff6fedffffffff6d6d9fffffdbfffff5fffdbfffff7ffffdbf6d6d1f
  | 4, 10 => 0xffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 595 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_576 : ∀ i, 576 ≤ i → i < 595 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 19 576 = true)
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
private theorem wjoin_384_595 : ∀ i, 384 ≤ i → i < 595 → wireDOK i = true := range_split wjoin_384_576 wcheck_576
private theorem wjoin_0_595 : ∀ i, 0 ≤ i → i < 595 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_595
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 595 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_595 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 595 then wireAt i else 0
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
private theorem z5_c5 : span (Z 5) 32 160 = true := by decide +kernel
private theorem z5_b5 : ∀ i, 160 ≤ i → i < 192 → Z 5 i = true := span_ok z5_c5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c6 : span (Z 5) 4 192 = true := by decide +kernel
private theorem z5_b6 : ∀ i, 192 ≤ i → i < 196 → Z 5 i = true := span_ok z5_c6
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 5 i = true := range_split z5_b4 z5_b5
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 196 → Z 5 i = true := range_split z5_m0_2 z5_b6
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 196 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5 : ∀ i, 0 ≤ i → i < 196 → Z 5 i = true := z5_m2_0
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
private theorem z6_c35 : span (Z 6) 10 1120 = true := by decide +kernel
private theorem z6_b35 : ∀ i, 1120 ≤ i → i < 1130 → Z 6 i = true := span_ok z6_c35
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
private theorem z6_m0_17 : ∀ i, 1088 ≤ i → i < 1130 → Z 6 i = true := range_split z6_b34 z6_b35
private theorem z6_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 6 i = true := range_split z6_m0_0 z6_m0_1
private theorem z6_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 6 i = true := range_split z6_m0_2 z6_m0_3
private theorem z6_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 6 i = true := range_split z6_m0_4 z6_m0_5
private theorem z6_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 6 i = true := range_split z6_m0_6 z6_m0_7
private theorem z6_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 6 i = true := range_split z6_m0_8 z6_m0_9
private theorem z6_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 6 i = true := range_split z6_m0_10 z6_m0_11
private theorem z6_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 6 i = true := range_split z6_m0_12 z6_m0_13
private theorem z6_m1_7 : ∀ i, 896 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m0_14 z6_m0_15
private theorem z6_m1_8 : ∀ i, 1024 ≤ i → i < 1130 → Z 6 i = true := range_split z6_m0_16 z6_m0_17
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 1130 → Z 6 i = true := range_split z6_m4_0 z6_m1_8
private theorem z6 : ∀ i, 0 ≤ i → i < 1130 → Z 6 i = true := z6_m5_0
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
private theorem z7_c25 : span (Z 7) 26 800 = true := by decide +kernel
private theorem z7_b25 : ∀ i, 800 ≤ i → i < 826 → Z 7 i = true := span_ok z7_c25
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
private theorem z7_m0_12 : ∀ i, 768 ≤ i → i < 826 → Z 7 i = true := range_split z7_b24 z7_b25
private theorem z7_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 7 i = true := range_split z7_m0_0 z7_m0_1
private theorem z7_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 7 i = true := range_split z7_m0_2 z7_m0_3
private theorem z7_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 7 i = true := range_split z7_m0_4 z7_m0_5
private theorem z7_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 7 i = true := range_split z7_m0_6 z7_m0_7
private theorem z7_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 7 i = true := range_split z7_m0_8 z7_m0_9
private theorem z7_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 7 i = true := range_split z7_m0_10 z7_m0_11
private theorem z7_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 7 i = true := range_split z7_m1_0 z7_m1_1
private theorem z7_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 7 i = true := range_split z7_m1_2 z7_m1_3
private theorem z7_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 7 i = true := range_split z7_m1_4 z7_m1_5
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 826 → Z 7 i = true := range_split z7_m2_2 z7_m0_12
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 826 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7 : ∀ i, 0 ≤ i → i < 826 → Z 7 i = true := z7_m4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c0 : span (Z 8) 32 0 = true := by decide +kernel
private theorem z8_b0 : ∀ i, 0 ≤ i → i < 32 → Z 8 i = true := span_ok z8_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c1 : span (Z 8) 12 32 = true := by decide +kernel
private theorem z8_b1 : ∀ i, 32 ≤ i → i < 44 → Z 8 i = true := span_ok z8_c1
private theorem z8_m0_0 : ∀ i, 0 ≤ i → i < 44 → Z 8 i = true := range_split z8_b0 z8_b1
private theorem z8 : ∀ i, 0 ≤ i → i < 44 → Z 8 i = true := z8_m0_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446742901182230528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742901182230528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446742901182230528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [2, 11]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [4, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [9, 15]⟩, ⟨.and, [6, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282345291627051920774040525626933248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340282345291627051920774040525626933248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282345291627051920774040525626933248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282345291627051920774040525626933248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_112746__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340282345291627051920774040525626933248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (12 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y true) ≠ renamed (Fin.snoc y' true) :=
    ⟨fun i => (12 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_112746__k11.GateElim.gate_elim 6 renamed true u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18446742901182230528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18446742901182230528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_112746__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_112746__k11

theorem PEqualNP.Outside.V_meta_112746__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282345291627051920774040525626933248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282345291627051920774040525626933248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_112746__k11.Seven.upper, PEqualNP.Outside.V_meta_112746__k11.Seven.lower⟩
