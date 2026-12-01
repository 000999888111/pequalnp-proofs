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

namespace PEqualNP.Outside.V_meta_112640__k11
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
def goal_63 : Nat := 0xffffeca0fc00c000ffffeca0fc00c000ffffeca0fc00c000ffffeca0fc00c000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(5, 37), (6, 14), (7, 15), (7, 39), (10, 14), (10, 26), (10, 42), (11, 15), (11, 27), (11, 43), (12, 14), (12, 28), (13, 15), (13, 29), (13, 45), (16, 48), (17, 49), (18, 26), (18, 50), (19, 27), (19, 51), (20, 28), (20, 52), (21, 29), (21, 53), (22, 30), (22, 54), (23, 31), (23, 55), (24, 26), (24, 28), (24, 56), (25, 27), (25, 29), (25, 57), (32, 48), (33, 37), (33, 49), (34, 42), (34, 50), (35, 39), (35, 43), (35, 51), (36, 37), (36, 52), (38, 39), (38, 46), (38, 54), (40, 42), (40, 56), (41, 43), (41, 45), (41, 57), (44, 45), (44, 46), (44, 60)]
def r1sG : List Nat := [5, 6, 7, 7, 10, 10, 10, 11, 11, 11, 12, 12, 13, 13, 13, 16, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 24, 25, 25, 25, 32, 33, 33, 34, 34, 35, 35, 35, 36, 36, 38, 38, 38, 40, 40, 41, 41, 41, 44, 44, 44]
def r2sG : List Nat := [37, 14, 15, 39, 14, 26, 42, 15, 27, 43, 14, 28, 15, 29, 45, 48, 49, 26, 50, 27, 51, 28, 52, 29, 53, 30, 54, 31, 55, 26, 28, 56, 27, 29, 57, 48, 37, 49, 42, 50, 39, 43, 51, 37, 52, 39, 46, 54, 42, 56, 43, 45, 57, 45, 46, 60]
def mpG : Nat := 0xffffffffffffff
def pool6G : List Nat := [45187538229808, 41829276133902, 48426177403918, 41880446051632, 12258225691178, 38538927024677, 12202221116442, 38582112497701, 12202743441946, 48425975293226, 12245340068906, 12284297094414, 14483370356773, 45187537178140, 12193833294862, 41971060715562, 25388191655205, 12150850198030, 27677509300272, 12194001784346, 27535774456858, 38672306805285, 12258223468586, 25452163504668, 25336751206426, 25465048406576, 25345240474908, 45178947250725, 38539162824741, 41889405676060]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 3
  | 4 => 9
  | 5 => 217
  | 6 => 1512
  | 7 => 974
  | 8 => 47
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xde1119d9d2a7be5d4c701d85
  | 4, 0 => 0xf3cd4e67db287bb8c81793878047e3c559b88fdb4e6fb3aa4bd5c06b441904dd42b68740
  | 5, 0 => 0x4f29cdb14cf9f46c4c44a86b4bb4278d4a879aa749f6934148ea7d82489b3f9f474f32214626ec0f45e673ea448e28573e400e993ca11cc83c468f9b3b2907e33aacdafb399e0cff370f43e1303471fb2f03ed372ed481512ae34c8327d740212790959026a6da4925bc5033256ed4722377c1f52346638522db8c0e21d73f48210111c11fe7f6c91fcacef91f44884e1f139f521ec7b9b31dee46831cd7284a176ef74a16ec3b10162463ea14c25fdd145dcb03143fee20143446fd137abb8d1366ab7e127207a111aa65d10e5b4c150da40fcc0d9fbff00d97b3e90c3e7b6f0a6cc9a3062a347b0524cb0403008659025848600208b0e301a9aab8004ee37d
  | 5, 1 => 0x9d069f529ce9c6b69cadc1f49ba4c2369b6605009acd80ab9a3c2fce99ad522998e35e8b9818784997c1b40697a02bbe97832620960c04e092d410eb91a969b68f4a38ab8f3132fa8d1060158a81909586002ce782f702527ee4b7c87e680ef07d9d5ccd77f0cb1d7696b44e7659f05b75bc5a507556a843752124e97477ff10746b8d6672b248f4714b8d8f6f465c026f1dc8d06c8e211c6c4636476c38a06b6c0e857669d57509684838f0656685b064be07b6640edb5c632c0fc26268301e62531cc85fd9e9c25e56b7345c37d7445b2f55815aac5cbd595b457858eb6c4458344f8957bccbeb55bf4e9455a113235526ebc8538d9502515079bc4fb3ee28
  | 5, 2 => 0xe0fd236fdf631e07de86d100dc64f137d9ae6e0cd96724b3d83bdbb5d769ce4bd75e413ed64aa0a6d5aa9390d59a74ead4231c95d2a68e0bd1796273d12e74c3cecb8ed3cbe66215ca919000ca3d1a8bc9f3ced3c62d1b01c5c0a023c50eb80fc4694eadc3158424c2ebeed2c23bd49fc23357bfc1fe8c33bfcaf8b4bfc07adfbf60e69fbf10ef9abe72e73fbd9725a6bd356096bcc6d318bbb396e8ba521cc1b6715f67b40cb19ab243ecfab0b68054af500badabf6b56bab732be0ab117e3aaade7866aa6ff2b6aa2e6f02a905a175a84ab352a7c5603ea75acaf7a6c5e7fba540392aa45a3166a4232440a2db8b5da21b26bfa1e42f77a187b261a0a58d46
  | 5, 3 => 0xfddd14b0fcbe428afbef59c7f8ca009ef88a718df6dfb796f6c7d87df6a45224f54852fbf535545bf2f2f485f2f2dc26f2269fd1f0944444efac9ae5ef1dbd40e727e803e6e9b2ebe518d219e491a8dbe48b34c4e381db07e2b4f8a8e2aa88b0e1528627
  | 6, 0 => 0xa8f191a09faf7ec09e33d1b09d6c38109534d29094735c209308a8508df58de08d010fd08cea775089e46ce0890e91d08896db00885999c081ce2960813f2c107e8fdfb0730c5e9072c380e06fc084b06b19df906aa83e806a9bf1d06a0f18c065916420604336d05d132ca0578b8300559699a053de0eb04d144fe0431f85c0425e619041fddb20411e618040f9ee503f9f89503e762c703aeb811033acba0032c26c10328857a0299e30a028e06ff0276de4e0268e32c025e5084025da04a023a834601d1a7a201cfc98501b0da2c01b052b501765b48015e878b013bad3a00d6807800d2cec2008473600083fc0b0081e951004ee37d0044de7a00094a57
  | 6, 1 => 0x14800fa2147ca2171478c2a51450c3d01440bb001435a85213ef796e1388ab8e13692a08132a9c221326db15130cc59b1300680312f56ad9125720661252992811912a05117c6c9f11647fb01120eaba10f64c7310e0d3ab10d5488e10c2d2d710b4450410b0d6d4108d6dfb1065cf8310583fa81045747f103cb77710306e620f7157fb0f6b3a320f6adb3d0f3e842d0f1d4f220f1a6ba10eff6bfe0eea920e0ec97f570ebdca3a0e62efad0e38b01a0e35ce700dd920b80dc9ed240d8980780d175e4e0ce0e7820ce094770cc0f8d90cb26ec30bed97cd0be3ffc30ba0a2210b9a8fd50b9658c30b8506bb0b38ebe60b3716a10b1d022d0b0f92d60aaa7d3a
  | 6, 2 => 0x1fddb2491fc1d7dc1faaa9621fa9db7a1f84781b1f64287e1efe0db01ef4fbe41ee2fa5f1eac8e6b1e25af531e19118e1e1032fb1e080dae1d9b67cf1d65378b1d5b138f1ccc2c0f1c7200081c1b380d1c1389a81bcc48671ade1e521ab036231a8473661a7543dd1a749d371a6b01df1a04909619f0ceac19c2bfe619801457195fc4ba195d11de1939724f1904cbc71903006a18f7901a18d5b58118a57000184f69af184b8856184038d517b577ad17a4fc3a178dd1661766b2a617442904172c9edc16f2b71316e7c4d316e6d747169a44a51631d0491627d0d115f582e615c7d8c51584d33a152f5ae514fbe9f214d4e9af14b67c2e149369871492531c
  | 6, 3 => 0x2a25a11829e98c4a29a565f22988b0dc293ab39028be973528b0994228752437286fd6452822d4a227b4092e27581f0127175de726c3059626b7adad26acd48f269c4776269a6d5e2686b2d4267d68a9265f084e265693b4264d853d262c23dc261b8db225fe661125cb7c4425939c4725826ef3256163b2250324b124d092db247d35e9243361de23df3e7a23b8b18123844d1823708f7423657fba235f77532332c8b522ff1e5d22fc112422e375f822d90ce822cbf1f522a8a9c522620b692253b8b0223d13082225c94e222366d921f09a2a21c625b8215bed4a2152e59c20f75b5a209e212c2079e9312038b58220232cb22012dee12001fb171ffca32d
  | 6, 4 => 0x355a3f8f353ea5f834d3cd2334cd8b4b34c87da2348f5927348b3214344a042034477e94343038db3399ddb333905d71338dbb513382f504336f1c143335b1f23334e2be33292e0733201ef3331d4d4f331a168c32e8562732b211fe3276173d32631be53255c253321213ce315a4b08315627e83146f457310d84d530d9089d30cbe07c3058c0652f7dafa62f7c77152f5ab2ba2f3f17542ed712c62e672da42e5ce8c32e4278472e2738662dd3b0c72dc80cf12d7e91402d35a2012d1bc1ab2d15b2c82cd4fb9f2cab5dc82c6fcbe02c4ad57d2bdc6d1a2bce28e12ba593ef2b90449d2b8f08662b2d316e2b0586a02ae09e972abb28ac2a9e467e2a5e4fbe
  | 6, 5 => 0x3f2cff073ef819793e7307f63e5889e93e3495853e2197f13e1787fc3deb88d63dcee1bd3db96b483d9d43143d973d023d75b7c83d58d59a3d0964093ce31c9c3c9b23ae3c998df33c87552c3c631bf23c370faf3c144d0b3bd2ed453ba996df3b8209543b810c3b3b5429933ae911df3ae7d0a73ae588ec3ae393553ad0183e3a7849183a3ec4f93a12ae1d39efcfc439d94ba639ace06439504fc238f9ae0b38ca7f2e3882791f386a585f383c03dd381b167138167ae6378b21f737866f113738c8fc37334e0e372ec033372947ae36f346ac36a75b3736a04e4a363250b435bd609135a90238359e05143582136a3572f32d3571c98535676a72356243c9
  | 6, 6 => 0x4bc75c214bbe19544b9a13a24b86fea84b367c5a4b31b3d74aef72714ae52d904a8175ff4a5bf5944a5051be4a3a347d49fc2a2a49d6c2f049adbe0e49aa6efd49363034491b744b490a157348dc2ce348d83da648d0040748ae5398489a261d47b6759a479bd6974768e364476695b34760095c475d3b6c475281cd4745c13046e95f6c46d93eaa46d6d10146c276fb46ade5e54677a63245ecefed45e673ea452209ab451d05fc44a080a4447fdc734471ded4434afcaa4345efd942bb22d842afd543427fa2ca41676f024158d7a8411f39114114ea4140bba6ab407f84da4023311f4018fc263fc95b313f8917d63f7dbf8b3f6dc2573f598c363f4d2ac1
  | 6, 7 => 0x55b4877655a11323557ba261550abdec54d45cb054d31b0054ccc1b95485cacc54835b5c546fa0ed5448f6175415a57f541366c453d9e845539b2a71539a2d66531b61cf52e5fe1d52d83cd9529fba645247eb0452384ea75205b3f851d9883e51c3ae41515e6cf9511376e151042cd050f3d63550c3a06450489996502222805018a23e501631724fdd36e14fbb12c84fb632954fa863c04fa25b594f8ccc7f4f6cd6a04f5c44154f4337e44ea54b154e2f67324def34be4dea550b4dddbd3a4da210a14da018084d95c9a24d6835ec4d5425494d4ed8184d2cfd6a4d0e0a514d0522bd4cf673834ce105324c78dc1e4c4ec5324c18075c4c0777b84be88e4d
  | 6, 8 => 0x617e5c6161737be1615ffae8614757af61313ef860dfba3a60bfcbf3608d6a52607ed8046057f0215fff84315ff46bb55ff120485fd341775fce5da45fc9a70c5fb4ab965f472e985f3c19ed5f13fdbd5ee1a3815e047cd25df0df425dc0b3195d9d2f0e5d06d9565c7be4695c6d5d795c681c785c22b63d5c2041e55b80a65b5b4934de5b419de15b0f21b05abdb0d15aae4c025aaab28c5a9fccc95a4a35135a3ab9d05a2e1bb3592bda1e5918e547591381dd58d062a458c3bd3f5886260b585b3212584542ad5834624057d4b4c757d2d9175799dad3577bc00857701574575a7dd1575614875733760b5717daa556b8adc256afd6175672e7af56268644
  | 6, 9 => 0x6a937e0a6a7784b66a77798b6a5b304c69ee052769ecb1ed695fe4d2692d3cc668fc363068d60ea468d3848068b085336817d7476814ae6b680cedd8679aee0e671e27a76710b3c066d0fe6c66c6b0286666b78a664c1a9c6632b3ca662d86e86628f90d65d63a9a65ccf43a65acf12965ab14d865ab0aa865a6801c6581a1616564cbee6552e9ed654e7b1965382343652973c364dfbe9564cf1649648dba396486675a64678459644cb143644229cf643bdc2a6403955063f4179363ce05fd63cc1f8063b5c28c63a95cdc63a192d26371a439635c27d36354f842634afbfd6343286f62eade4c62d75178627534ba6269df11624a6bf46241176061aa4e78
  | 6, 10 => 0x77c9e2ae77c33c6177b8fdbf779a970a779a4025775fc391774c2aae7730f7cf7723d22d76e3448f76d95926762b4250760d33a87601fb9d75f1962675e39846759d65f375464425752124e974fd45bd74fb71a5749da263749bc67a745928af73c1b73e73aa2f2d73a01f72737d9e1e733edaf17237ac4e722597be7206a3bd7202062f715b5fcd70e8ab197094df4c70778bd6704b9525701b844b6fa29ee66f96436a6f8047b06ea524106e9c42ba6e75901b6e67fb316e3f9ba66dc5ca206d37cce96d327b946c7be8976c6352d66c57425e6c138ede6bfa6d0d6bf6acb06bec80e66bdd55766bb1c1956b9577d26b6be00d6b3b45946b00f3086ae81111
  | 6, 11 => 0x83013f3182e5648582d2062982b5cbb582b13dda82954d888256b78f82435bd3822a77ed820c9b5481f8d22381f7e2f181e036f78193a21c818f83b581831c858115ff0681049d6f81029ce380e0ed8880d625bd809fa5f5808bda1d804b21bb802683fb801533007f960c2f7f8f54a47f199e6d7e6c50b17e685c9b7e509ae17e41425e7de4a6ad7dce46727d36d36a7d24f7ed7cef36237cd6dda47c948efd7c696c817c3def1e7b62fde27aecbf2a7ae098ff7aa4dedb7a9eb5eb7a808d847a59afaf7a3223ef7a2ddffc79feb24f79fd4a7279dcfad579baccb279715e36794aeecc791436eb78ed8fab78eaae9c78c8c111788e6d49784b952477d27680
  | 6, 12 => 0x8c6e553a8c6cdaab8c6aa49d8c22ca0a8c1fe6898bcca44d8b1bebc08af03ffe8acaaaa68a90f3578a27aab28a20c82389fb9d2b89b7e9ab89affc2a899b077d893e7ae08921a23c890589f888f8e66888a54dd588a00abd88659a438847cad2883bcfd187f0a94d87c9e39987bb5834878245b78764f81d87613c02875c9fc48759805b875536438735fe30871a62ca86f3200386ee53f286dc3e6986b25e3c867defec8654e000863c4b93863550b885e4d3c685d58be585c92b7c85add12885a6dfa285972e5d8587a68e855bc94d84f91ec584c50b8584bd147584a4658f83d798bb83cd53da83b994ca83aec6b88398f88d83441bde833ea1778338e4aa
  | 6, 13 => 0x96855558965db8e5962cd02c9618f2c7960467d69601fc7395efeff19569885d956870619557d9409551033e9545b3bd94e88503949861fc947052bf945f04c8945ed843945abb4d9456a94c944c28d9940a0bbf93ec522f93bf2c8b93957d8f938e4bc9938889679387f313930eec5892e3794a92d7056692766803926bdd13923b4d43921916fa9211fbaf91e5172691d02bb991c45f669183b67291760406916aa19a91563981913376dd90f4a3c290dff35d90a217fc90a1332690958dd7908c45e39075970e90583bbe90571a8c90539ba6901152f78fc15fa18f7a8c0f8f6a9b5e8f5b1dec8f58018a8f2c0d788ebfe1518e24b6c48e03bf888db529bc
  | 6, 14 => 0xa067309aa0570c04a05598a7a0303647a01b3a339f90bdbe9f8abb5c9f5d440c9f5933989f1ada149f15bd259eceee459eaceaa39e7a808a9e687bc49e5499a99e14409d9dfb0e8b9d704a089d6fc8f59d5ddd8e9d4ec5969ce920829cb62c479c64f7779c4fe18a9c3e1d799c341a279c2f7d309b7a383c9b6f75cd9b5d5b049b0c8a479af2fc579acf7e069a9475c89a8472b59a61b0119a6137be9a5f1f119a3c2fce99e249eb99cf6c5a99903105996f2f4d9941429c993e4bf0993d5a9198fb09d698f4454498bb67c1988bdc3d98594b8498465a7d9838bfd697f66f0a97eb23e597707cc79731b5c7972b49bc971f9756970ee74596f89760969ade58
  | 6, 15 => 0xab31f666aaf14160aad92bafaabbbd70aab09c49aa7fd5c6aa380085aa35f153a9f65c2ca9f38682a9e238aca9435ca8a93f0c6fa90b9588a8f8eb29a8e18891a8bef6f2a7ff474ca7fe8f5fa7af5e17a791a954a7876473a76714d6a76625afa74832bda7413c57a7402b2ea72b1c00a71550b8a6fe2c77a6d4637fa6b33699a69dbdd1a67597d1a6601db1a659fc6ba6411feca6402e78a63840f7a60e9a5ba5f1f7dda5d39200a53c8a08a52d92a2a512dde6a46cdf88a44e6c8ea41f11b2a3a2a797a35f9fd5a3501cc8a33050cca30fd076a2875fbea2822732a25f8e54a1d60dc3a138dcc6a137312ea107b81fa0ecfa3ca0c89a53a07a0ca7a074ef02
  | 6, 16 => 0xb5a724e5b58fea87b587f407b57af67cb51eae03b4de47eeb4909cdfb47eb3d7b4124c57b321bfb6b2f9fbd7b2e55436b2cad819b27834beb24c9dceb23e9c82b1fb0419b1acf4cfb190acfcb18b9d34b184f7d2b16fdd3fb1072594b0b59da7b0b208f8b09f589bb0954e0ab0819fafb075012cb04949e8b043c4f8b03a8612b02599dbb01037e0aff18c23af8d2de0af855c3aaf455a95ae898d7eae1a46bfadd15b64adc437daadb5adc4ad89fd59ad84b975ad838a09ad5e3b4dad30bc3bad0a27c7acf202e9acc45963ac9ed1a0ac8845bcac65d5f9ac4a9aa3ac44923cac37cd3bac27b00eac05f031abb598f2abaa3e3eab92581bab6263abab326613
  | 6, 17 => 0xc003e921bffae932bfb89599bf7b9903bf585df2bf176b9dbef7e71bbe4ce737be4c855bbe4b7f02be43ef97be1a6529bd84ffc2bd50df20bd336f56bd20fbfebd1e8435bcf785dabcbad3a3bca6a34dbca2df68bc8da53abc82cd3abc811ed7bc75785abc6ef27cbc526b07bb9e01f2bb9df1ffbb85e15cbb6e40e0bb64dd77bb5d2faabb46a5b1bb1e73e5bb1d02e4bb0ab1c1bae1668cbab9d668ba7213bfba3f65f1b9f80dc2b9cb3344b94377d6b8dffdc6b8d98466b87c9882b8391510b7ed4b8fb7dbe09bb7d870d8b7d6e8e9b7cd6d02b7cc6bbeb7bdb280b7b29f24b74203acb709cdf7b6ee5cecb630370ab62a24beb6149ba4b6043ba0b5ac9716
  | 6, 18 => 0xcaf4afa6caae8294caa5f5ceca8ab1a8ca3df291ca30b0e2c9ed3531c9e1d335c9883325c92249cbc8ff8727c8fd91fbc8f46d55c8e8569ac8e55ee7c8d75c1bc8d6c0e0c86d4370c861adecc7f3b449c7af3e81c71c2625c719b06ec709aed7c6b338f6c6afe9e5c65e3ff9c606effbc59c8622c5938cacc5812ff6c536a0dfc52444d2c4f8b4ddc4caa742c4b41a90c4726fc5c4573584c44b3c18c444b9b7c3eeda54c3d57869c386462ec364b02dc33b7b66c2f26ad5c2e24138c2d4eaadc2c93be5c25d03a1c25bd6cdc2278493c1fe8c33c183ea12c14dc08dc13dd85fc1161de2c107291bc07bd4b1c0703ce0c0507792c0474ca5c0365962c013db1c
  | 6, 19 => 0xd70c055fd6f7dcf9d6f41cafd6e9ac51d6e942bbd656ff04d643a811d5c70b38d5620d4dd4fe5787d49a26f2d4813af0d46c1991d4235df4d41d558dd3ca4879d3bfc934d3a02b02d3988779d36e230ad355e9aed301a9bdd3011eefd2e33d95d2ce36d3d2a19f05d29ce071d2534c70d234dbe3d1d895e8d1cf1f7dd17e3002d1678902d15bff66d123383dd0fec72ed0ef8261d0747275d069b8bfd046bf35d0425655cff0f89bcfb5886bcf6a6ca5cf6027c4ced6efc8ce7d85b8ce64c7f7ce2d2e4bce18f1c9cdfd96b0cd9e73b7cd537ae8cd42e197cd380d04ccb36bd2cc5fb16fcc5a1f5acbcd9f62cb6d6a53cb54035dcb42f746cb386321cb28e019
  | 6, 20 => 0xe21c3aa4e1fe0030e1bf96cce1933521e1377f07e12b4448e1095c53e1091038e0e62142e0d380e5e0d059afe03b2f70e0015e6edf580298df5374bddf332520df1ac6fddf0a453fde852e0fde5554a4de47b8f6de2b48bdde29729cde17d9c7de15b8ecde0a3a45ddb835e9dd8a942ddd5061ecdd3e035ddd2e1100dcf881addcd8bc5fdca9a128dc8c2deedbeb0fa8db9d19bedb9a336ddb94e040da80909dda5e0d86da537008da499a3bd9d5f427d99c726ed99b76ead92de8d4d8fdbd27d8f6c28dd8e398f2d8d3c869d8bcdf9bd8af0c8ed8997d34d88e60f8d84718c9d801cf71d7ed2244d7ecf578d7b0afd5d7a547b1d7a3211ed775e161d75cce08
  | 6, 21 => 0xeba47f2aeb735b7feb70c905eb6d7619eb60b92eeb605b08eaf69719eaadadfeea87845bea58f01aea18acbfe9f6bdd6e9eff5dce9cf6fdfe9b19299e97d01b5e957ad7ee945fffbe8f85e2ae8ee5800e8e2d05ee89f1598e87f09b8e8490031e83d2b9ce83b3bdfe832a85be805aa34e7879311e757abd0e755823de6f02eeee6e6fc24e6c6a498e6bd83fde6a3e1f4e689cb6ce6742d63e66b4418e641dde0e632b7aee62548ace6119e3de60a5d44e6063958e5d8ff68e5c296c6e5aaba0ee59f57d4e598f35be546899ce507d126e5004e88e4d0671ae4cb52f2e44e3babe4162ea8e39be048e33301d0e32e73f5e3120e08e29091b2e28233c5e224fbc1
  | 6, 22 => 0xfa16c0def9fd64c9f9398525f8ce71c0f7f7cad5f777e805f719df12f6782336f6561caff58341b2f582fd0ff55a79e4f551100cf5392904f50128d5f4d2b85ef48d1ed8f486283cf4289207f4170662f398411ff3521ca4f351f1a6f308f2f9f2ef1263f2ecd598f2e9132ef2e0340cf2993c92f296c63cf27da12cf23e2a50f202efb8f15b797df14485cff1385405f118a607f0fcf230f0c74a18f0afaa15f072e7f6f0452349f0354225f02f1c02efeea7d8efd04255ef924ed6ef52b502ef1dbd40ef0e13f6eef273bfee70bfd5ee484ac1ee086729edf63508ed7399e7ed3b2b25ed214f0ded1ce0b4ecf0a546eceabe4dec793d68ec40473cebf5631a
  | 6, 23 => 0xfff22dc1ffe9bb3bffcdf4f6ffc422c2ffbed04cffacf1c7ff982a3aff7c3e98ff6cf4caff63f199ff62afe9fee8feb7fed977edfebfab31fe94fe9dfe858f6efe695640fe3526a8fe22bd51fe1b79eefe08e54afdfb2e21fcf7cf8afcd77fedfc7258b5fc23a1b0fc194883fbdff09cfbb00253fba30bcafb872f22fb7326b3fb43fd17fb3bb51ffb2b683efad479e1fac1ce00fa7ab6a3fa407ab6fa1c2448
  | 7, 0 => 0xeaedc2b0e6bec110e239eb20df434990d8bff020cff90bc0cfc97570cdc55ab0cb26ec30c6db15d0c5108db0c1f0e000bbdcae60b9a8fd50b8506bb0b1211600ad3837a0ab417a50a8f191a0a4423ee0a37662809d6c38109559fcd092efea2090f95ba08a9cc26089f33cb0889bb03086460ee084bb7c307fa652907ca88f707978f740758a4b0072cc77206fc084b06edc883068b88000675dea205fd5b9805c16e280580a2f7053de0eb04d5ab2904b5c5ac04971f27048961b6041f65f1040f9ee5032f52740298d1d7027df79d024753ff01f8b0d30143c5010142391700fce9f100d2cec200bf5a2e00ab104000a9b6ee00472e260028900600276699
  | 7, 1 => 0x2012dee11fe5ed231fd30aa21face0891e268b4a1dc4750a1d96888e1d51ade61d2c03951ca116c71c4d369a1babc2941b75ba961abf489a1ab8ea191a8c5d501a6b01df1a3cac251a0381c218fbccf418cba8c418723762184b8856184038d518195e9a16e6d74716beacff16be2ba416a993be16a849611660a9ab162b893614ba503714b33fef148099ea145da40e13d3d5aa13b45aae137a88fd13659f5c1318f67212f56ad912718a341252c7fe12518a1a11f189ee11cf33d111bc967a1162bb26110e5d161109cf3b10f64c7310ba07d310a735d61095f667108d6dfb107e9cd91073d4a310645627105b00a60f1d4f220f13f97e0ee46b7e0ec8db06
  | 7, 2 => 0x2da2f9af2d15b2c82cec9af42c7a8afd2c6225072bf829422b60b1d12b5a38e42b3059cf2b2bdc5c2addca162ada44522ac462452aac4f872a9081922a7002102a25a11829a703d0299997342962d87d293ab3902939234628f9ea3a28d748e828b66c2d28a752cd2844556e27f476ae27bd9fd727b687b82783a8672777f9d226e9630d269d98d625f1c52f25d677f725b6467b2527789824fc49b024de895924d092db2484a3232458c7552452cdc4243361de2427675d241d4e53241544ca23c76841233e2fb2228477082264100421bd913e21929846216e0155216351582151742e20c46e742061d50f20426ff6203d2ca4203c839220349f49201eedab
  | 7, 3 => 0x3eb2b85e3e3740d13e325e973e1787fc3e0563833df6bcbe3dc3e2e03d96b8da3d4cb3413cc5ed543c87552c3bca0a203bb48dc83b4b41b53b2f7a493b2b78583ae7d0a73aca590b38ed936338a530ae3882791f3800e7bd37f376e3378b21f73747a33c3728610b3726a6e33635668a35f3c47c35ee7aef35a0434c35847f2a35428393348b3214340c034a33efb1fa33cfe40333c9d70033c0338b33ab47e93399ddb3337bd49d332af0ac33201ef3331a168c32f0feb8328c7aad3237c45431fb38f831b123d5317830773155c7bc310d84d530f9371a30cbe07c30ad98653058c065302f7f702ff722cb2f7ab1342f3f17542e672da42e5ce8c32dd3b0c7
  | 7, 4 => 0x4ce293504cd50d014c7f67984c2c42b44c06b8254bbb63f04baae61a4b4314be4a3cd3554a3abaf449f6935349f314bd49d7509b49aa6efd49a63be64926913c490ff18948f330194887870648509f2348476cbe47cd49bb47b89e9c479702754769b0084745c130470a126f46e95f6c46e268c946aad186468a39f0467a57934650251245ecefed45dd3277455ae285453eb0fa45315ed0452209ab443626984421c37643839dd5437ad2c443511705434afcaa4318d0d442d74538425fb333422a5d574203767241f7bc0441d1bbf6416bc30e4114ea4140cf7f42405b2760404afab33faa0f863f904bf93f594dd23f3fdaf63f1cb4233f08f0b43ef8d7bc
  | 7, 5 => 0x5e6e6bde5e3d3ec55e0f9ee25e099f4d5df407db5d1606c25cf912485cf762715c9d32895c64ad2c5c5f41475c5e339a5c49674a5bfab1675b419de15acdc93c5ac0007d5a9fccc95a2630c3598009fc596a63ac58f343c758c48c98584e7c465800af935795b1c45717daa556e5014556b6aa0b56a42bcf566162e9565c8c945637f07a55e5e1475597d1b05547b9d854ebfe0954d31b005404d90853d9c15753c9293d53a382e3530589cf529f66c25283cb5c51f3fa1b51940cc75153fc53513ad299511376e150ce331750c8629350b4682e507949fc505828d05040efe9500fc61b5004196a4fed32064ec2265e4e0075444def34be4dbd02604cf333df
  | 7, 6 => 0x70300dc96f5bd5f76f2c12466f1dcb1d6e67fb316e1475e36dba8b396d7bfd536d508f746d2c97716c6028536bdd55766bd916aa6b528ff76b51130e6a7a24be6a154a566a108697698ccbd569312ed568d384806833eab167e78b16672bcafc6710b3c06645b3a5662d86e86628f90d66077b5565fdd91265ea6b2765d4c13e65cf800f65b1cc9d65440bea64de2bae648dba396424cfef6403955063f86b9f63e804d863ce05fd62ec02f962c48a1a62a9da606222d9da61e3275261ae995461959945617cb57a613ba46160f571d2608d6d446059882c6058469f603a407f600317915fd341775fa7d13f5f8f9c1d5ee98ae25ecc520e5ea5d7675e75f30c
  | 7, 7 => 0x81a360e581752d298115ff0680a0c4e6804e352d800c08e37f29db1a7ed86a567ec4ae837ebdc4967e584d187e26d7447df19bd27d7db69f7d483bb77ce1ccf97cd795267c70acdb7c4e6ee57c30160c7c12c6ab7bbdec157ba446cd7b3afd9f7b301d977aee79cd7ae1cc027a3f5b7a7a3e34e079a3ccf5793b92217925775678ed8fab78e5caf7788a0f2b78247a4177d2768077c869c377a4d5ec7778a69a7733446677255e1c77161f997634d98b75e3984675a50a60758f9198753e177d751d4ba074cbf73073c9d6b4734110bf7333f1ae7306f3a572b011097220167d720dae277202970771c04099717442d67147ddb07134d348709395f4704d82d8
  | 7, 8 => 0x945f04c893dd017f93d864889387f3139329d65f9306df01926bdd13922d4f2d9224dfdb91e51726917853b2914c0baa904ea41b901a8c90900c538b8f8d1c798e2d73338dc45a808d8a8fee8d69d10f8d13ca228ca504ad8c2ce74c8c2983ba8bbdd7668b9539878b5ee6068b5e8acf8af4ea4189fb9d2b89b7e9ab899b077d898ed1d7896d46be89404f1a88a54dd5884a1a7e87d0b47b87a82f6b8786864c871cce66871a62ca86e89b8e86c24e33868fea9e8654e00085a4aeb3859ba7a1856bdd2585678de28533794e851cbea0850f19b084b43a9184a986b684941f588438049883cd53da83b40fc9831a15d582859975823479d081e036f781c9af7b
  | 7, 9 => 0xa52eefeda4ce7f55a49b422ba45ad57fa3c0adf6a33b3f73a2daddbea2c412e4a264a4c8a2421a9da228bd1ea1e0e7dda1537116a13c7f5ea08bd44aa05598a7a0451f0a9fa82ea49f58456f9f47bbb29f15bd259e7a808a9e0905099e0448249dcdfd5f9dc9e95c9d6fc8f59cd679fa9cc9eb919cb62c479c296cd39c172ec79ba29a059afd85b69acb4d9c9ab8b7ce9a190d909a14481b99eeea2499e249eb99a208f7997ef51b997cdd4f9949cbf999330d2b98eb3ddb98c0fff49847b04f983672d69831b2f197f66f0a978f8c239716e5d696f293b496dc2e2596d76d9f96a2744c95fd810195efeff195267c5e94f982ed94f7acee94f0857b94c9b8e9
  | 7, 10 => 0xb665dce9b645ef01b630370ab6245d62b6149ba4b5ac9716b5183c56b511a1d5b4b8b3c8b4b799afb43a8cbdb4368c92b32ec8b4b20d9da0b1ce9eb1b190acfcb1679528b151fdb6b0d55eebb01eb719b01037e0afa94676af969bdaaf455a95aec04cbbae9f33ceae898d7eae7dab5fae5d2921adeb8e97adbee75dadb5adc4ad8192d2ad78ba00acfc9db3acfa5fb3acc109e7abd1ce00abadfb45aba19132ab083cc7aad70a0aaaca9169aab824efaaa2ac27aa7b5a2aaa62649baa5c6920a9a272cca98c50e3a9578f43a9399454a9219e7ba8f8eb29a835d4b7a7e72ad3a77d2f0ea727e641a6b33699a66b02e7a659fc6ba5d39200a5bbe715a547fd17
  | 7, 11 => 0xc81ab465c74e1866c74069bcc730abb0c71353fdc6d6c48fc5dfd410c5c1d921c5906acac54ce7a6c54bd80dc5475b0fc4cc410ec44b3c18c4421c25c4222444c40e18f6c3f5a761c3c4d2fec32c5e84c3210f03c2605d6dc216fef1c200fca8c1d46443c1c7ad75c18aba8dc11f18b5c0913df2c0804dacc0703ce0c05c9a54c0162ac8c003e921bf569422be855e35be713df6bdc03678bdb3e450bd8d1813bd27e8bbbd1e4c92bca54e74bc5d01e8bc434c84bc2d8309bc1b571dbbd0007fbb8024b6bb64dd77bb1d02e4baf3eb10ba963ebeba72233db9fe2550b9cdc7a0b9586fefb8bf053ab7f033fdb7760c77b756617ab74b3e38b74203acb6c4d658
  | 7, 12 => 0xda86b7b4da1fed82da1744e0d9a4faf1d9a2ad71d93dbef1d8e0665fd8d80e0bd8d24cefd8b486f5d8af0c8ed70322bed62ae13dd6046ff9d5fe3bfcd5ca0780d5c7ae39d5bfeeb8d5bea044d541c232d5067746d4d32304d4a036c4d4823c91d3c8b82fd37a265ed3460116d29d4c98d29ce071d27b6f78d1fce127d1f178f1d14559c6d0fa61ccd04b8feecff0f89bcfcea77fcfab6502cf14380ccee2f620cec24d60ce5e7691ce1679b9cdffe65ccd974070cd5739facd44cd80cc576b08cc35c40ccc3398d0cbc63ce5cba5222acb54035dcb157577cafd6bbdcaf3b50fcaae8294ca472c2aca3c7572c9b9ab2ec927175ac9202378c85a12cdc8261d77
  | 7, 13 => 0xe9e711a8e9bd5441e909a3aee8f85e2ae8e3d4aae8b9b88ae8937318e8490031e78db220e758e99fe6c6a498e6a3e1f4e65e2186e64adac5e6119e3de5e68811e5c8a6d5e5bf0f32e535fe94e4bbaa12e47e11c5e4716d0fe3b8f07de3b4f0e8e334c597e27d7739e26f020fe26bf825e1933521e16a1d4de15485dbe1470e65e117b3d2e1077c27e0cf511de0655558e0015e6edf1e7feedf1ac6fddeee27ecde5f78ecde00f521ddfaecbadde2ecacddba8595ddb835e9ddb3449cdd64d1eddd53a166dcfb0037dcccb1b4dcc7593ddcad4c27dcaa4c93dc743a4adc657821dc2d1153dc07c560dbcd980cdbacb6aadbab524fdb44c7a0db399693dab80af6
  | 7, 14 => 0xfbb216adfb75c936fb579f69fa9f5b04fa42ca62fa0265aef9bc3353f978b0ddf91bc0fbf918b0a2f8e49492f8d00aecf7f7cad5f7d55f41f78bea83f76d0a1af738a0e1f6a2d07af69b10b1f6782336f672b767f65560c0f62e76c6f5ef3d0af529912bf5013eedf50128d5f4b826c9f48b452bf33eb280f2efe03bf2e9132ef2bffb5af2bf0bd8f2b3260af2aa8548f2a2b254f226975ef2184e9af1ca359af1c331a0f101ad9ef0e60ae7f0cdc61bf050fcfcf002dfd9efea776eefa6e514ef860791ef0e13f6ef0811efeecf8610ee4d150fee2bd2d8ee0a67aded80b709ed66da21ec8750edebfb57f7eafad8feeae4bbcbeaddbe6fea3a2400ea18acbf
  | 7, 15 => 0xffe9bb3bffc22430ffbd0a64ff7b92f2ff63f199fea9ff6bfdf88911fda0718afd53b015fcf7cf8afcd77fedfc3620f5fbdf5e92fbd1083d
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410eb6149ba4b01037e0adbee75dabd1ce00aab824efa93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804e352d75e3984675a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe094745c130455ae285437ad2c4416bc30e3e1787fc348b321433cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000aaaaaaaa000000005555555500000000550055000000000033333333000000000f0f0f0f0000000000ff00ff000000000000ffff
  | 0, 1 => 0xf0f0f0f0f0f00000f0f00000f0f000000ff00ff00ff000000ff000000ff00000000ffffffff00000000ffff000000000000ff00ff0000000000f0f0f0f0
  | 0, 2 => 0x5555ffffffff0000555555555555000055550000ffff00005555000055550000555500000000000050500000505000003333333333330000333300003333
  | 0, 3 => 0xcccccccccccc0000cccc0000cccc0000aaaaaaaaaaaa0000aaaa0000aaaa0000aaaa000000000000a0a00000a0a000005f5f0000ffff00005f5f00005f5f
  | 0, 4 => 0xffff00ffffff0000ffff0000ffff0000ffff0000ff000000ffff000000000000ff00ff00ff000000ff000000ff000000f0f0f0f0f0f00000f0f00000f0f0
  | 0, 5 => 0xaa00aa00aa00aa0055555500555555005500555555555500550055005500550033003300330033000f000f000f000f0000ffffffffffff0000ffffffff0000
  | 0, 6 => 0xff00ff00ff00ff00ff00ff0000000000ff00cc00ff00cc00ff000000ff000000fc00fc00fc00fc00f000f000f000f000cc00cc00cc00cc00aaaaaa00aaaaaa
  | 0, 7 => 0x3030f0f03030f0f030303030303030300ffffff00ffffff00ffff0000ffff0000ff55ff00ff55ff00ff33ff00ff33ff00ff00ffffffffff00ff00ffff00ff00
  | 0, 8 => 0xa0a0a0a0a0a0a0a055505550555055505055555050555550505050555555555050505050505050503ff33ff03ff33ff03ff03ff03ff03ff0303333303033333
  | 0, 9 => 0xf0f0f0f0f000f000f0f0f0f000000000f0f00000f0f00000f0a0f0a0f0a0f0a0f000f000f000f000c0ccccc0c0ccccc0c0c0c0c0c0c0c0c0a0aaaaa0a0aaaaa
  | 0, 10 => 0xf5f0f5f0f5f0f5f0f0fffff0f0fffff0f0ff0f00f0ff0f00f0f5f5f0f0f5f5f0f0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0f0fff0fff0f0f0f0f0f0f0f0f
  | 0, 11 => 0x2222222222222222151515151515151511551155115511551111555511115555111111115555555511111111111111110fff0fff0fff0fff0ff00ff00ff00ff0
  | 0, 12 => 0x33330000333300003330333033303330332233223322332233003300330033003030f0f03030f0f0303030303030303022aa22aa22aa22aa2222aaaa2222aaaa
  | 0, 13 => 0x333333ff333333ff33333333ffffffff33333333cccccccc3333333333ff33ff3333333333333333333333333300330033333333000000003333330033333300
  | 0, 14 => 0x3f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c33ff33ff33ff33ff33cc33cc33cc33cc3377337733773377333f333f333f333f3333ffff3333ffff3333cccc3333cccc
  | 0, 15 => 0x555055505550555055445544554455445500550055005500545454545454545450505050f0f0f0f0505050505050505050505050000000004444444444444444
  | 1, 0 => 0x55555555550055005555555550505050555555554444444455555555000000005555550055555500555550505555505055554444555544445555000055550000
  | 1, 1 => 0x55555555ffffffff55555555aaaaaaaa5555555577777777555555555f5f5f5f5555555555ff55ff555555555555ffff55555555555555555555555555550000
  | 1, 2 => 0x55aa55aa55aa55aa5577557755775577555f555f555f555f5555ffff5555ffff5555aaaa5555aaaa555577775555777755555f5f55555f5f555555ff555555ff
  | 1, 3 => 0x66666666666666665f5f5f5fffffffff5f5f5f5f5f5f5f5f5f5f5f5f0f0f0f0f5f5f5f5f000000005a5a5a5a5a5a5a5a575757575757575755ff55ff55ff55ff
  | 1, 4 => 0x99999999999999998888aaaa8888aaaa888888888888888888888888000000008888000088880000880088008800880080808080808080807777777777777777
  | 1, 5 => 0xa0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0a0a00000a0a0a0a0a000a000a0a0a0a080808080a0a0a0a000000000a0a00000a0a00000a000a000a000a000
  | 1, 6 => 0xa8a0a8a0a8a0a8a0a5a5a5a5a5a5a5a5a2a2a2a2a2a2a2a2a0aaa0aaa0aaa0aaa0a0aaaaa0a0aaaaa0a0a0a0ffffffffa0a0a0a0f0f0f0f0a0a0a0a0f0a0f0a0
  | 1, 7 => 0xaa00aa00aa00aa00aa00aa0000000000aa000000aa000000a8a8a8a8a8a8a8a8a8a8a8a8a0a0a0a0a8a8a8a888888888a8a8a8a800000000a8a8a0a0a8a8a0a0
  | 1, 8 => 0xaaa0aaa0aaa0aaa0aaa0aaa0aa00aa00aaa0aaa0a0a0a0a0aaa0aaa000000000aaa0a0a0aaa0a0a0aa88aa88aa88aa88aa55aa55aa55aa55aa00aaaaaa00aaaa
  | 1, 9 => 0xaaaaa0a0aaaa0000aaaaa0a0a0a0a0a0aaaaa0a000000000aaaa8888aaaa8888aaaa5555aaaa5555aaaa0000aaaa0000aaaa000000000000aaa8aaa8aaa8aaa8
  | 1, 10 => 0xaaaaaaaa0a0a0a0aaaaaaaaa00aa00aaaaaaaaaa0000aaaaaaaaaaaa00000000aaaaaaa0aaaaaaa0aaaaaa00aaaaaa00aaaaa8a8aaaaa8a8aaaaa0a0aaaaa0a0
  | 1, 11 => 0xaaaaaaaaa0a00000aaaaaaaaa000a000aaaaaaaa88888888aaaaaaaa88880000aaaaaaaa88008800aaaaaaaa80808080aaaaaaaa55555555aaaaaaaa22222222
  | 1, 12 => 0xaaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaaaa0aaa0aaaaaaaaaa88aa88aaaaaaaaaa00aa00aaaaaaaaaa000000aaaaaaaaa8a8a8a8aaaaaaaaa0a0a0a0
  | 1, 13 => 0xaaaaaaaaeeeeeeeeaaaaaaaabbbbbbbbaaaaaaaaafafafafaaaaaaaaaaffaaffaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0
  | 1, 14 => 0xaaffaaaaaaffaaaaaaafaaafaaafaaafaaaaffffaaaaffffaaaaafafaaaaafafaaaaaaaaffffffffaaaaaaaaffffaaaaaaaaaaaaffaaffaaaaaaaaaafafafafa
  | 1, 15 => 0xafafafafaaaaaaaaafafafaf0f0f0f0fafafafaf00000000afafaaaaafafaaaaafaaafaaafaaafaaaeaeaeaeaeaeaeaeababababababababaaffaaffaaffaaff
  | 2, 0 => 0xc0c0c0c0c0c0c0c0c0c0c0c000000000c0c00000c0c00000c000c000c000c000bbbbbbbbbbbbbbbbbbbbaaaabbbbaaaaafafafafffffffffafafafafafafafaf
  | 2, 1 => 0xcc00cccccc00cccccc00cc00ff00ff00cc00cc00cccccccccc00cc00cc00cc00cc00cc0000000000cc000000cc000000c8c8c8c8c8c8c8c8c3c3c3c3c3c3c3c3
  | 2, 2 => 0xccc0cc00ccc0cc00cc88cc88cc88cc88cc88cc88cc00cc00cc88cc00cc88cc00cc80cc80cc80cc80cc44cc44cc44cc44cc33cc33cc33cc33cc0ccc0ccc0ccc0c
  | 2, 3 => 0xccccc0c0ccccc0c0cccc8888cccc8888cccc3333cccc3333cccc0000cccc0000cccc000000000000ccc8ccc8ccc8ccc8ccc0ccc0ccc0ccc0ccc0ccc0cc00cc00
  | 2, 4 => 0xccccccccc0c0c0c0cccccccc88888888cccccccc33333333cccccccc00000000ccccccc0ccccccc0cccccc88cccccc88cccccc00cccccc00cccccc00cc00cc00
  | 2, 5 => 0xccccccccccffccffcccccccccccccccccccccccccccccc00ccccccccccccc0c0cccccccccccc0000ccccccccccc0ccc0cccccccccc88cc88cccccccccc00cc00
  | 2, 6 => 0xccffccccccffccccccfcccfcccfcccfccceecceecceecceeccddccddccddccddcccfcccfcccfcccfccccffffccccffffccccccffccccccffccccccccffffffff
  | 2, 7 => 0xdddddddd55555555dddd5555dddd5555dd55dd55dd55dd55d5d5d5d5d5d5d5d5cfcfcfcfcfcfcfcfcfcf0f0fcfcf0f0fccffccffccffccffccffccffcccccccc
  | 2, 8 => 0xeca0eca0cc00cc00eaeaeaeaeaeaeaeaeaeaaaaaeaeaaaaaeaaaeaaaeaaaeaaae0e0e0e0e0e0e0e0e0e0a0a0e0e0a0a0e0a0e0a0e0a0e0a0dddddddddddddddd
  | 2, 9 => 0xeeaaeeaa00000000eeaaaaaaeeaaaaaaee00ee00ee00ee00ececececececececececececccccccccececccccececccccececa0a0ececa0a0eca0eca0eca0eca0
  | 2, 10 => 0xeeeeaaaacccc0000eeeeaaaaaaaaaaaaeeeeaaaa00000000eeee0000eeee0000eecceecceecceecceeaaeeaaeeaaeeaaeeaaeeaacc00cc00eeaaeeaaaaaaaaaa
  | 2, 11 => 0xeeeeeeeeeeeeeeeeeeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeee00000000eeeeeeaaeeeeeeaaeeeecccceeeecccceeeecccccccccccceeeeaaaaeeeeaaaa
  | 2, 12 => 0xf0a0f0a0f000f000f0a0e0a0f0a0e0a0f0a0a0a0f0a0a0a0f00ff00ff00ff00ff000f0f0f000f0f0f000f000f000f000f000f00000000000f0000000f0000000
  | 2, 13 => 0xf0f0a0a000000000f0f05050f0f05050f0f00f0ff0f00f0ff0f00000f0f00000f0f0000000000000f0e0f0e0f0e0f0e0f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0
  | 2, 14 => 0xf0f0f000f0f0f000f0f0e0e0f0f0e0e0f0f0e0a0f0f0e0a0f0f0c0c0f0f0c0c0f0f0a0a0f0f0f0f0f0f0a0a0f0f0a0a0f0f0a0a0f0f00000f0f0a0a0a0a0a0a0
  | 2, 15 => 0xf0f0f0f0f0c0f0c0f0f0f0f0f0a0f0a0f0f0f0f0f000f000f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f00f0f0f0ff0f0f0f000000000f0f0f0a0f0f0f0a0
  | 3, 0 => 0xf0f5f0f5f0f5f0f5f0f0fffff0f0fffff0f0f0f0fffffffff0f0f0f0f0fff0fff0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f0f0f0f0c0c0f0f0f0f0f0f00000
  | 3, 1 => 0xf5f5f5f5f0f0f0f0f5f5f5f555555555f5f55555f5f55555f555f555f555f555f3f3f3f3f3f3f3f3f3f33333f3f33333f0fff0fff0fff0fff0fff0f0f0fff0f0
  | 3, 2 => 0xfafa0000fafa0000faf0faf0faf0faf0faaafaaafaaafaaafaaaaaaafaaaaaaafa00fa00fa00fa00f8f8f8f8f8f8f8f8f8f8f0f0f8f8f0f0f5f5f5f5f5f5f5f5
  | 3, 3 => 0xfafafafaaaaaaaaafafafafa00000000fafaf0f0fafaf0f0fafaf0f0f0f0f0f0fafaaaaafafaaaaafafaaaaaf0f00000fafaaaaaaaaaaaaafafaaaaa00000000
  | 3, 4 => 0xfcf0f0f0fcf0f0f0fcf0cc00fcf0cc00fcccfcccfcccfcccfcccccccfcccccccfc00fc00fc00fc00fc00cc00fc00cc00fafafafafafafafafafafafaf0f0f0f0
  | 3, 5 => 0xfcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0fcfcccccfcfcccccfcfcccccccccccccfcfca8a8fcfca8a8fcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0
  | 3, 6 => 0xfefefefefefefefefefeaaaafefeaaaafeaaeeaafeaaeeaafe00fe00fe00fe00fcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcccccccccfcfcfcfc00000000
  | 3, 7 => 0xff00ee00ff00ee00ff00cc00ff00cc00ff00cc00fc00cc00ff00cc00cc00cc00ff00aa00ff00aa00ff0000ffff0000ffff000000ff000000ff00000000000000
  | 3, 8 => 0xff00ff00f000f000ff00ff00cc00cc00ff00ff00aa00aa00ff00ff0055005500ff00ff0000ff00ffff00ff0000000000ff00fc00ff00fc00ff00f000ff00f000
  | 3, 9 => 0xff00ffffff00ffffff00ff33ff00ff33ff00ff00ffffffffff00ff00ff00ff00ff00ff00ff00f000ff00ff00ff00cc00ff00ff00ff000000ff00ff00fc00fc00
  | 3, 10 => 0xff88ff88ff88ff88ff55ff55ff55ff55ff55ff5555555555ff555555ff555555ff33ff33ff33ff33ff33ff33ff00ff00ff0fff0fff0fff0fff03ff03ff03ff03
  | 3, 11 => 0xffaaaaaaffaaaaaaffaaaaaaff000000ffaaaaaaaaaaaaaaffaaaaaa00000000ffaa0000ffaa0000ffa0ffa0ffa0ffa0ffa0ffa0ff00ff00ffa0a0a0ffa0a0a0
  | 3, 12 => 0xffc0ffc0ffc0ffc0ffaaffaaffaaffaaffaaffaaff00ff00ffaaffaaaaaaaaaaffaaffaa00000000ffaaff00ffaaff00ffaaff00ff00ff00ffaaeeaaffaaeeaa
  | 3, 13 => 0xffccffccff00ff00ffccffccccccccccffccffcc00000000ffccff00ffccff00ffccff00ff00ff00ffccccccffccccccffccccccccccccccffcc0000ffcc0000
  | 3, 14 => 0xfff0ff00ff00ff00fff0f0f0fff0f0f0fff0f0f0f0f0f0f0fff0aaa0fff0aaa0fff00000fff00000ffeeffeeffeeffeeffeeaaaaffeeaaaaffccffccffccffcc
  | 3, 15 => 0xfffcfffcfffcfffcfffafffafffafffafffaaaaafffaaaaafff0fff0fff0fff0fff0fff0ff00ff00fff0fff0f0f0f0f0fff0fff000000000fff0ff00fff0ff00
  | 4, 0 => 0xffff0000ffaa0000ffff0000ff000000ffff0000fcfc0000ffff0000f0f00000ffff0000cccc0000ffff0000aaaa0000ffff00000000ffffffff000000000000
  | 4, 1 => 0xffff0f0f0f0f0f0fffff00ffffff00ffffff00ff00ff00ffffff0000ffffffffffff0000ffff00ffffff0000ffff0000ffff0000fff00000ffff0000ffcc0000
  | 4, 2 => 0xffff5555ffff5555ffff5555ffff0000ffff555555555555ffff555500000000ffff5050ffff5050ffff3333ffff3333ffff333333333333ffff0f0fffff0f0f
  | 4, 3 => 0xffffa0a0ffff8080ffffa0a0ffff0000ffffa0a0a0a0a0a0ffffa0a000000000ffff8888ffff8888ffff8080ffff8080ffff5f5fffff5f5fffff5555ffffffff
  | 4, 4 => 0xffffaaaaeeeeaaaaffffaaaacccc8888ffffaaaaaaaaaaaaffffaaaa00000000ffffaaa0ffffaaa0ffffaa00ffffaa00ffffa8a8ffffa8a8ffffa0a0ffffa0a0
  | 4, 5 => 0xffffaaaaffffaa00ffffaaaaffffa0a0ffffaaaaffff8888ffffaaaaffff0000ffffaaaaffaaaaaaffffaaaaff00aa00ffffaaaafafaaaaaffffaaaaf0f0a0a0
  | 4, 6 => 0xffffcc00ffff0000ffffcc00cc00cc00ffffc0c0ffffc0c0ffffc000ffffc000ffffafafffffafafffffafaf00000000ffffaaaaffffffffffffaaaaffffaaaa
  | 4, 7 => 0xffffe0a0ffffe0a0ffffccccffffccccffffccccffff0000ffffccccfcfcccccffffccccf0f0c0c0ffffccccccccccccffffcccc00000000ffffcc00ffffcc00
  | 4, 8 => 0xfffff0f0f0f0f0f0fffff0f000000000fffff000fffff000ffffeeeeffffeeeeffffeeee00000000ffffeeaaffffeeaaffffeeaacc00cc00ffffeeaa00000000
  | 4, 9 => 0xffffff00ff00ff00ffffff0000000000fffffcfcfffffcfcfffffcfc00000000fffffafafffffafafffff0f0fffff0f0fffff0f0ffff0000fffff0f0fcfcf0f0
  | 4, 10 => 0xffffffff00000000fffffff0fffffff0fffffff000000000ffffffccffffffccffffffaaffffffaaffffffaa00000000ffffff00ffffff00ffffff00ffff0000
  | 4, 11 => 0xffffffff55555555ffffffff55005500ffffffff44444444ffffffff33333333ffffffff0f0f0f0fffffffff00ff00ffffffffff0000ffffffffffff00005555
  | 4, 12 => 0xffffffffc0c0c0c0ffffffffc000c000ffffffffaaaaaaaaffffffffaaaa0000ffffffffaa00aa00ffffffffa0a0a0a0ffffffff88888888ffffffff55ff55ff
  | 4, 13 => 0xfffffffff000f000fffffffff0000000ffffffffeeeeeeeeffffffffccccccccffffffffccccc0c0ffffffffcccc0000ffffffffcc00cc00ffffffffcc000000
  | 4, 14 => 0xffffffffffccffccffffffffffaaffaaffffffffff00ff00ffffffffff000000fffffffffcfcfcfcfffffffffafafafafffffffff0f0f0f0fffffffff0f00000
  | 4, 15 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffaaaaffffffffffff0000fffffffffff0fff0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x26f82947395e3f688e6f8790c3
  | 4, 0, 0 => 0x95e4a8c1a2495e4a6899b495e1e5890c49be0a430aa495e0a5894749d23660cea495e206898349be1e7312e495e0a689664
  | 5, 0, 0 => 0x2575890c2b82659a65782962430ae6002578c20a5f50c5002578820a5890c5002578f9cc60d4959c64a8920a7312e600257829cc5cd2e500257829c7430ae50025787dcc60d2e5002698ddcc60cea500257829cc4b8b6500257829cc4b89a595e0a72d834b8d460020a70d834b8ea500257881be60d2e50025781983430ea5
  | 5, 0, 1 => 0x257731834b8cb500240829cc60d0c500257829cc60c9f500257829644b8ea500257829cc60ca7595e38881cc60d2e600257829be6bcea5002578190c3a850595e0a689833a88960020a730b11ac0b500257879cc60d0c500257879d960d2e500257829685352e500257829cc5992e500257829625050c500257879cc6812e5
  | 5, 0, 2 => 0x25782993430ae500257829de60d0c595e41829cc60d0c600257829625210c5002578297d430ac595e0a70183430d4695e3e829cc60d48600257829833a87450025782962430b7500257829cc2c46b50026f95e0a430ae500279871cc60d2e500257929a25b0ea500257881cc60d4a5002578c20660d0c5002578f9cc6bd585
  | 5, 0, 3 => 0x257731833a870500257829cc5d50c500257881cc5d12e595e0a7312e2c4056002578b1cc6712e595e0a731834b0d46002578292e3a8585002718720a7312e50025782968430bf500257879cc60c6b50020a7312e2c40b595e0a5f50c3a889600257731834b8935002578aa0a60d0c500257869cc60d4c500257689833a8265
  | 5, 0, 4 => 0x2577316d4b8ea50020a731833a86d5001cc60d2e3a8285002688e1cc60cea50026e82983430ea595e0a6e5835210c60025782183430ea595e2085dcc60d2e60025782962430c750025760d2e3a83c595e0660d0c3a889600257829cc4b8b150025791e2c7312e5002578197d430ea5002576e9834b8ea595e0a731834b8b66
  | 5, 0, 5 => 0x257929cc6b59b5002578297f430ea500257829622b87550025792a0a688ea59d27182983430ea600257829a260c89595e3e881cc60d0c60025781983480ea5002578fa30731af59be5792a0a430ea6002575f50c3a82650021e731834b80b50025782962464c7500257929cc5c52e500257829a341cae59c6578f20a730ae6
  | 5, 0, 6 => 0x2578290c2b859500257829625212e50025792a30731ad50020a5890c2b80b5002578d5cc5c92e500257829a341cbc500240829cc60d2e595e38829cc60d4860025782963430ea50026f829cc4b8aa50026f82979430ea50020a731834b88e500257829a260cae500257829833a842500257879cc60d2e5002067097d4b8ea5
  | 5, 0, 7 => 0x2578e1cc6bcea5002578296244cae50025782967430d4595e3882962430ae60025760d0c3a827500257881b960d0c50025782962430ae5002578297d4308950025782962430d0500257829624309d50026f82983430d450020a7312e2700b59e66f82983430ea695e41829cc60d2e69c657829be4b8ae600257879cc4b8505
  | 5, 0, 8 => 0x2578198343089500257879cc60d4b500257731834b81950025782983444ea500257829cc420ea500257829cc60d47500257829cc4b89c50025782962464ae5002578297d430e3500257829a260cd450020a7312e2c8085002578297d430ae5002578d9b960cea500257829bd60cea595e4a8b1cc60d0c6002798d9cc60cea5
  | 5, 0, 9 => 0x2578290c3a8515001cc4b8b10980b50027993e3a60cea500257829d960d4b50027480183430ea500257929cc6692e500232829cc60d2e50025782967430ea50025781983430e350025781983430ae50020a689833a80b50020a60d2e3a83850020a73183494ea500257829cc5d52e500201731834b8ea595e0a7312e2c4896
  | 5, 0, 10 => 0x2577312e2c426500257829a266d83595e1e731834b889695e0a731834b8d960020a7312e2c00b5002578297d3a875500257829b568983500257829cc3a8765002578297d5490c50020a731834b8d950020a4b8b10dc0b50025781983484ea50025780dbe60cea500257829a260cea595e38881cc60d0c600257879cc5892e5
  | 5, 0, 11 => 0x271879cc5e52e50020a5f50c3a80b500257829a23a85050027195e1e7312e500257829cc4b8b0500271829cc5bd2e500232829cc4b8505002577312e3a855500257819833a8755002578d630731b350025782969430ae500257819835490c5002578e1cc69cea5002578292e2c4375002578297d430d45002578ae0660d0c5
  | 5, 0, 12 => 0x9a657829cc60d4860020a7312e3a852500257829834b897500257879834b83750020660d0c3a80b595e0a5890c2b8896002578297d430ea50025773183474ea50020a7310c2c40b500257881cc6b583595e3b829cc4b8ae6002578c20a689835002578d1cc6a4ea50025782968458bf50025781983430d4500257829834b8c15
  | 5, 0, 13 => 0x20a731734b80b50020a7317a4b8ea50025782962430aa500257829725890c500257829be5992e595e0a6e5835450c60025758d0c3a826500257829cc430b1500257929cc698ea5
  | 6, 0, 0 => 0x95e0a731834b8e322dc009960a731833506b6002577c183430ea09980095e0a731834b8c6600257829cc661834b9a57829cc4b8ae2247a7002578c1cc60cca1ad800829b960d0c3a80b600257829cc43100141800829834b8ea0dc0b60025792a2c731834b980095dcc60d0f3a826600257829cc4b8ea2c58000025781983430ea5002578c1cc60c6b09980095e0a731834b8df6
  | 6, 0, 1 => 0x257829cc60c8f1ad80095e30829831ac37600257829cc60cea1cda5f95e0a731834b8ea79c657829cc4b8ae225c0095e0a731c74b8ae600257829e560d0c3a9800829834e4ea0dc0b6002578ea0a730ea14180093a0a731834b8d460027595e0a430ea14180095e478c20a7312e600257829cc6cd743a980095e0a731834b8dc60027191a0a7312e3a980095e1e731834b8d46
  | 6, 0, 2 => 0x257829cc4b8fb14180095e0a77dcc60d0c60020a73183430d402d8009d60a709834b8ea600257829cc5a92e3a980095e0a731834b8fa600266829cc60d0c3a980095e0a7312e39850600257829835895243180095e20829cc5892e600257829cc6b58322580095e4f6e5834b8ea695e24829cc60d2e41dc0095e0a731834b8c7600257829cc430ae141a57829cc60d2e3a87e7
  | 6, 0, 3 => 0x257829a360d2e3a9a57829cc60d2e3a804700257881cc60d2e2a580095e0a731835490c6002578c20a7317d4b98009e64f801834b8ea6002578ea30829cc60d80095e0a731834b8d6600257829cc60d2e3dd80095dcc60d2e3a82560027595e3082983431800829cc60cae1ac0b60025792a0a731ad3a9800731834b8260700b60025782983588ea1d580095e0a73183430bc6
  | 6, 0, 4 => 0x27195e0a731724b980095e0a731835592e600257829cc60d5843180095e0a6a5624b8ea600257731834b8ea09980095e25829cc60c6b600257829cc60d574b9a57829cc5a12e3a889700257829cc60cea1d580095dcc4b8d414026695e30829cc60d2e225c0095e0a731914b8ea600257829cc60d2e04da578920a731834b889700257731624b8ae099a57829cc60d2e3a8457
  | 6, 0, 5 => 0x2578292e350500dd8009e60073183430ea600257829cc4b8ea0fd80095e51819834b8ea600257829cc60c891ad80095dcc60d393a826600257829cc6b5832b980095e0a5892e2b837600257829bf60d2e3a9a5792a0a73183430d4700257829f57312e3a980095e5160d2e3a83d695e0a731834f92e3a9c0095e0a60d2e3e02f600257829cc6552e2b980095dcc6852e2b8266
  | 6, 0, 6 => 0x257829dc731834b980095e0a731834b8b5600257829a14b8ae0dd80095dcc60d2e1e826600257829b960d0c3a980095e006e583430ea695e20829cc60d2e225c0095e4f829834b8d4600257829cc60d454b980095e0a731103a850600257829834b8ea0dd80095e0a7318f4b88960020a799834b8bf02d80095e2d829cc60d2e60027195e0a7312e2a980095e0a7f1624b8c76
  | 6, 0, 7 => 0x257819cc4b8ea14180095e0a731834b848600217829cc60d2e02d80095e0a731834006b695e0a731834b8ea221c0095e0a689835b0ea695e0a731834b8ea205c0095e3873183470ea600257829835890c351a7995e0a60d62430ea70025787a0a731834b980095dcc6bd2e3a826600257829cc484ea14180095e0a60d393a837600257829cc60d2f3a980095e17731834b8806
  | 6, 0, 8 => 0x257829cc60d2e29980095e0a731833406b600257829af4b8ea0dd80095e0a73183430d46002577319b60d2e099a57829cc60d2e3a844700257829cc60c9d1ad80095e0a731833506460027989600731834b980095e0a765834b8d469c65792a30829cc4b9c0095e0a60d2e1e837600271829cc5e52e2a980095e107312e3a84d695e0a731834b8d41e1e57829cc66d834b8457
  | 6, 0, 9 => 0x257829cc4a0ea14180095e0a731834b8d1600262829cc60d2e35180095e30829cc60d21600257829cc60d593518009e600731834b889600257829be60d0c3a980097e0a731834b884695e38829cc60d0c351c0095e0a731832b86b600257731834b82607180095e0a731834b8b36002577f1624b8ea09980095e4a8c1cc5b12e600257829834b8b40dda578560a731834b8ea7
  | 6, 0, 10 => 0x20a4b8ea1403702da6f95e0a60d2e430ea700257829cc4b85005180095e0a60d2e0dc1c60020a731834b8f102da6c95e0a7318349cea70026c829cc60d2435180095e0a7318338c6b6002578c206731834b980095e0a66d834b837600257829cc60d51431800829cc60d2e3cc0b6002438c20a731834b9a57829cc60d0c3a843700257829da60d2e2fd8007312e3a8500980b6
  | 6, 0, 11 => 0x2578b1cc60d2e0998008c60a731834b80b6002579220a7312e3a980095e0a731834b885600230731834b82602d80095e30829cc60d28600257731835c92e09980095e0a731833806b695e0a731834b8d4261c0093e0a60d2e3a80b695e0a731834b927351c00829cc60d2e3740b69f257829cc60d2e351c0095e0a731834b8ab600257829cc60d2e3d18009be57829cc4b8ae6
  | 6, 0, 12 => 0x257829cc60d363a980095e0a689834b8ea600279801cc60d2e2b980095dcc60d2e2a8266002718c20a731794b980095e0a7312e31c50600257829cc6052e3a9800829835890c3a80b6002578b1cc60d2e3298008c1cc60d2e3280b600257829cc6752e2b9a57829cc60d2e3cc05700257829cc5d92e3a980095e0a799834b8bf600257879cc60d2e3a980095e0a72d834b8ea6
  | 6, 0, 13 => 0x257829cc60d2e40980095e17829cc60d2e60020a731833a86402d80095e2c829834b837600275829c24b8ea14180095e0a73183464d460020a731834b88f02d8008c20a60d2e0dc0b600257829cc4b8fa14180095e0a731834b8da600257829cc60d4e43180095e516e583430ea600257829835c92e0dd80095e0a73183548a560027195e20829cc4b980095e0a6f9834b8896
  | 6, 0, 14 => 0x97e578c20a731834b9c0095e0a731835410c600257829cc60d2e1fda57829cc701834b8d4700257829cc5490c14180095e0a7312e2b80260020a731834b8f301980095e0a731834b8e560025782983430ea16580095e0a60d2e2a83769aa57829cc60d2e2b9c0095e0a731834b882600257829cc60d2e355a57829cc60d163a889700257829cc60d2e3b5800829cc60d0c3a80b6
  | 6, 0, 15 => 0x257829cc60d2e3cd800829cc6152e3a80869c657829be60d2e3a9c009d630829c260d2e6002577312e3a85009980095e0a7318343061695e0a731834b90010dc0095e0a7318340c5f600257731834b88409980095e0a730ea1d45060027195dcc4b8ae099a57829cc60d0c3a8a0700257829a34b8ea14180095e47829cc4b8ce600257829cc60d2e21980095e0a7317d4b8ac6
  | 6, 1, 0 => 0x2578292e3a8500dd80095e0a7ed624b8ea695e0a731834b8ae10dc0095e516e5834b889600257829834b8840dd80095e0a7317e4b8ea600257829cc60d2e3c580095e0a730891ac50600257829be60d2e2b98009c6578292e2b837600225829cc60d2e02d80095e0a731b660d2e600257829cc60d2e3f180095d83430ea0dc26695e0a73183430ea015c0095e27829cc60d2e6
  | 6, 1, 1 => 0x265829cc60d2e35180095e30731834b8ca600257829393a8500dd80095e31829cc60d2e600257731684b8ea09980095e30731834b826600257891cc60d2e09980095e4f829834b8ea60020a731834b88902d80095e23829cc60d2e6002578c20a731831d580095e0a731834b8dd6002578ce0a731834b980095e0a6e50c3a850600257829cf60d0c3a980095e30829a360d2e6
  | 6, 1, 2 => 0x257829f060d0c22580095e0a765834b8ea600257829cc60d2e23d80095e478ea0a730ea6002578c20a60d2e0dd80095e0a73162430ae6002578920a60d2e0dda578e20a60d62430ea795e0a731834b8ea21dc0095e0a731934b8ae600257829d360cea191800829cc60d193a80b6002578c20a6fd834b980095e0a779cc60d2e600257829835890c3a980095e0a731001ac506
  | 6, 1, 3 => 0x20a731834b8d421180095e0f829cc4b8ea600257829cc2b86b14180095e0a73183450ea6002577312e1402607180095e20731834b826600257829cc60d0c3a980095e2a829cc60d2e60025760d2e2243709980095e3076dcc60d2e600257829cc60cea191800829cc60d2e4000b600257829e06f9834b980095e30829b960d0c600257829cc430d414180095e0a5a12e3a8376
  | 6, 1, 4 => 0x257829cc60d133a980095e0a77dcc60c6b60020a731833506b02d800831cc60d2e3a80a60020a7312e3cc5002d80095e0a73183564ea600257829cc4b8ea15d800829cc60d2e3400b600275829834b8ea0e580095e20731834b8ca600257945b960d2e2b980095e30829834e437600257879cc60d2e2a9a5791e0a7312e3a88970020a731834b89d02d80095e0a731a1430ae6
  | 6, 1, 5 => 0x257829cc60d4c29580095e0a731834b860695e0a731834b8ae281c00829cc60d2e38c0b600257829cc60d521ad80095e0a60d7d430ea60027595e0a5f50c3a980095e0a731834307a695e25829cc60d2e059c009b20a73183490ea6002578820a60d2e0dd80095e4a731aa4b8ea600257829894b8ea0c980095e0a731832f06b60020a731834b8ae02d80095e4a811cc4b8ea6
  | 6, 1, 6 => 0x257829e64b8bf14180095e0a7318357ca0695e0a731834b8ea261c0095e0a7c183430ae695e0a7317d4b8ea225e578ea0a731833a889700257829d160d0c3a980095e0a739834b8ea69d65782983430ea225c0095e0a741834b8ea60025793e0a60d203a980095e0a775cc60d2e6002578960a731834b980095e0a731af430ea600257829e760d0c3a98009ea24829cc60d2e6
  | 6, 1, 7 => 0x95e0a7318d60d2e3a9c0095e0a731684b8bf600257829cc66d8343180095e0a731833a84a60020a731834b8e002d80095e0a731833a811600257829cc60d2e225a578c20a731834b83b70027295e0a7312e2b9a57829cc60d0c2b889700257829cc6b58335180095e0a60d62464ea60025760d2e2b837099a57829cc60d2e2b8057002578f983470ea0dd80095e0a731835606b6
  | 6, 1, 8 => 0x2578c20a731764b980095e0a60d2e3a83a600252829cc60d2e3a9800829cc430ea1400b60020a73183490ea00d80095e0a73183464ea60025785e0a7312e14180095e0a731834e489695e30829cc641834b9c0095e0a731834301c695e0a73183448ea225e57829cc60d2e39889700257829fc5890c3a98009e600731833a86b600257829cc4b8ae12d800801cc60d2e3a8006
  | 6, 1, 9 => 0x257829cc60cd41ad80095e0a731834b891600257829cc60d7243180095e09731834b8ea600257829cc4b8f314180095e0a731835092e600257829cc60d2e3418000020a7312e2c40b500257829cc60d2e27580095e0a5890c3a8ae600257829cc61d2e3a980095e0a795834b8be600257829cc6bd2e22580095e0a731834b90069c65782a047312e2b9c0095e0a799684b8bf6
  | 6, 1, 10 => 0x257829cc60d2e25580095dcc60d163a826600257829fc5892e22580095dcc60d323a81e600257829be60cea1ad80095e0a731834b879695e38829cc60d2e2b9c0095e0a765834b8aa6002578b20a7318343180095e42829cc60d2e600257829cc4b8fc14180095e3c829cc60cea600257829bb60d0c3a98008c20a731834300b600257829cc6812e2a980095e0a731834b8ae6
  | 6, 1, 11 => 0x2578c1cc4b85009980095e13829cc60d2e600269829cc60d0b3a9800829cc6b5833a80b600257819cc5f52e3a980095e0a785834b8d460025793e0a4b8ea141800829cc4b8891400b60027595e0660d0c3a980095e0a7312e374506002578ce0a7312e14180095e0a731834b81a600257829cc60d0c2a980095e0a60d2e3a833600257829cc60d392b980095e0a731834b8e36
  | 6, 1, 12 => 0x257829cc60d0c17580095e0a731af4b8ae60025782962430ea141a57819cc60d2e3a889700265829cc4b8d414180095e0a731832945a600257829cc60d4a2b980095e0a7312e2c40b600257829cc6112e3a980095e0a60d163a8376002578c1cc4b8ca14180095e0a70183430ea600262829cc60d2e2a9a57829cc60d2e3a88b700257829fc589193a9a57829cc60d213a8897
  | 6, 1, 13 => 0x20a7312e4005002d80095e0a7317d4a0ea600257829cc5892e31d80095e0a731834b8f6600257829b368d073a980095e0a7312e23c506002578c20a4b8500dd8009c657829cc430ae600257829cc60d2e39180095e0a5f52e430ea600257829e0731834b980095e0a6d1834b8ea695e0a731834f12e3a9c0095e0a731834b8e0600257829cc5dd2e2b980095e0a7313a4b8ea6
  | 6, 1, 14 => 0x25792a0a731724b980095e516e5833a86b60026e829cc60d2e3a980095e0a7318356d2e695e0a731834a0ea225c0095e0a7f1624b8ae600257829cc60d2e36d80095dcc6cd073a8266002578d60a731b33a980095e0a731834b8bb600257829cc430ea14180095e08731834b8ea60025793e30829834b98009e600731834b8d4600257829cc60d0c21180095e0a730ea190506
  | 6, 1, 15 => 0x257829b341cea0dd80000257829cc4b8b1500257829cc60d2e0c18009b20a731243a85069c60a731794b8ea225c00829cc60cea1ac0b600257829cc60d714b980095e5177db960d2e600257829ea60d0c3a98009920a731834b8d460020a7318357ca502d8009b20a731833a86e60020a7312e2b85002d80095dcc60d1c3a8106002578c217731834b980095e30829835890c6
  | 6, 2, 0 => 0x257829d1430ea14180095dcc60d0c224266002578fa0a68d833a98009b257829be60cea695e0a759834b8ea1f5e57829cc60d2e3a883700257829cc6252e2b980095e25829cc4b850600257829cc4b9002b9800829cc60d2e2f00b600257829cc5a10c3a980095e30829cc60d0c600257829cc629833a980095e24829cc60d0c60020a77dcc60d2e02d80095e30829cc60c646
  | 6, 2, 1 => 0x95e0a731834b8d410dc0095e0a731ad60cea60026c8c20a7318349180095d833a86b0dc26695e0a731834b8c7225c0095e0a731a260cea600257829cc4b88914180095e0a73183488ea600275829c25f52e3a980095e0a6f9834b8d460025791dcc4b8ea099800829cc60d524b80b600268829cc60d2e3a980095e0a60d0c3a801600257829c860d2e3a9a7195e2c829cc60d2e7
  | 6, 2, 2 => 0x257829f060cea1d5a57829cc60d524308970027595d83430ea099a578c20a731834b89870020a731834b8af02d80095e0a731835252e600257829f060d5243180095e0a7319460d2e600257829cc464ea14180095e478292e3a837600257829e660d162fda7195e3e829cc4b8ae7002578820a73183431800829cc60d584b80b60025782983430890dd800829cc60d2e2c80b6
  | 6, 2, 3 => 0x9be5792a0a7312e3a9c0095dcc60d0c2b826600271829cc4b8ea14d80095e06731834a0ea6002578c1cc60d2e251a5e95e0a731834b8ea700257829cc5a12e22580095e0660d2e430ea69a657829cc60d0c2b9c009c624829cc60d2e695e0a68d834b8ea225c0095e0a731b33a8776002577317d4b8ea09980095e0a7312e400506002578e9cc60cea09980095e0a731834b8456
  | 6, 2, 4 => 0x2578297d4b8ea0dd80095e36829cc60cea6002578ea0a60cea0dd80095e30829cc60d19600257829cc3506b141a6795e30829cc60d2e700257829cc60d3e4b980095e1a731834b8ae600257731834b8e609980095e0a731622b86b600257829cc4ecea12580095e0a7312e340506002578c1cc60d544b980095e0a731964b8ae600257829cc60d4143180095e0a7312e274506
  | 6, 2, 5 => 0x257829cc684ae1ada57829cc60d2e3a87c70025782983430ae0dd80095e0a6212e3a837600257829cc6b59b60d80095e0a731834b81b60020a731834b8d401580095e0a731833a86b60025792e0a731724b980095e2b829cc60d2e600257829cc60d2e33d80095e0a731834b89e600257945b960d2e35180095e0a7318357ca56002528c20a731834b980095e0a7312e2b8506
  | 6, 2, 6 => 0x257829834b8e60dd80095e0a731834b8bc600257829cc60d554b9a749c60a731834b8ea795e0a6e583430ea225c0095e0a731834b88d600257829cc4b8e314180095e0a77dcc60d2e60020a731834b8d402d80095e0a7318f4b8ea695e0a731834b8c7255c0095e0a731833a86a695e0a60d2e3a8bf1f5c0095e0a769834b8a8600266829cc60d2e3a980095dcc5b12e3a80e6
  | 6, 2, 7 => 0x2578f9cc60d1c225800829cc60d2e3c00b600257829cc4b8e014180095e0a7317f4b8ea600257829cc5a12e2b980095e30829bb60d0c600257829cc60d2e22180095e0a731834dcea600257829cc60c7a1ad80095e0a785834b8ea600257829cc60d524b9a57829cc60d2e350a070020a6f9834b8ea02d80095e0a731833606b6002578d1cc60d0c3a980095e0a731834b0ea6
  | 6, 2, 8 => 0x9c6578820a731834b9c0095e0a731834b815600257829835a50c3a980095e15829cc60d2e695e0a73183430d4225c0095d834b8d40dc266002578660a731834b9a57829cc60d2e35005795e0a731834b8ea0b5c0095e0a731835612e695e0a73183430ea1f5c0095e0a731834b899600275819c260d2e3a980095e0a731834b8b2600257829f060d0c35180095e0a731af3a86b6
  | 6, 2, 9 => 0x257829cc69d0c3a9800829cc3a86b1400b600257829cc60d2e32180099624829cc60d2e600269829cc60d243a98009d60a709834a0ea600257829cc60c6b07180095dcc60d213a826600257881cc60d6c4b980095e0a7f1623a86b600257829f1731834b980095e0a731834b8af600257829cc66d831ad8009e600731834b8ea60026f829cc5e52e3a980095e0a7e9cc4b8ae6
  | 6, 2, 10 => 0x257829cc60d0c2dd80095e0a731634b8ea60000095e1e731834b940095e0660d2e3a837600257829cc60d2e3fd80095dcc60d2e30026600257829cc6a10c3a980095e386e583430ea6002578f9cc60d1c2b980095e0a731834e0ea6002578c20a7310c14180095e0a60d213a837600257829833a87519180095e0a731af5612e6002516e5834b8ea02d80095e4a5b12e3a8376
  | 6, 2, 11 => 0x257829cc6b4ea14180095e0a731834b8e26002578b20a731831ad800829cc4b8ae02c08600224829cc709834b98008c20a731831ac0b695e38829cc60d2e351c00829cc5e52e3a802695e0a71db960d2e3a9c0095e07731834b8ea600257829cc60d721ad80095e0a731744b8ae600257829cc60cea10180095dcc60d283a826600257829ca60d2e3a980095e0a731834b8d46
  | 6, 2, 12 => 0x25a95e0a60d0c3a980095e0a731834b8f0600257731834b8ca05180095e0a731832a86b6001834b8ea0dc2602d80095e0a60d283a83760020a709834b8ea00580095e0a731835452e600257829cc60d6f4b980095dcc60d2e09814695e0a731834b8ea10dc00829f060d0c3a80b600257829fd731834b98009c5cc5e52e3a826600257829cc60d3935180095e0a6f9834b8ea6
  | 6, 2, 13 => 0x257829cc60d4843180095e0a731834b82e6002578c20a731ad60d80095e3e731833a871695e0a731834b8ea241c0095e0a60d2e0dc146002578c20a7318348980095e0a7318352cae600271829794b8ea0dd80095e0a731af4b8d4695e3b829cc60d2e3a9c0095e3873183428ea60025793e478292e3a98008920a731834b924600257829cc60d3d43180095e0a73183458896
  | 6, 2, 14 => 0x257829cc3a86b14180095e47829cc430ea600257731834b8f507180095e1e731835e52e600257829fc5892e351a57829d5731834b8ea700257829cc57ca514180095e0a731832106b600275709834b8ea09980095e0a7312e3a84c695e0a731834b8f3225c009c657829cc2b86b600257829cc60d2e26da57829cc60d2e2b87d700257731834b8c709980095e0a731835b92e6
  | 6, 2, 15 => 0x257731835490c09980096e0a7312e3a84e695e17829cc60d2e2b9c0095e0a77dcc4b85060020a7312e3505002d80095e0a69583430ea695e0a731904b8ea1e9c0095e0a60d2e31c3760020a731624b8ae02da6995e0a731835490c700257829cc60d4e4b980095e0a731834b88c600257945b960d2e3a980095e0a7318f4b884600257829cc60d353a980095e4f8ea0a60cea6
  | 6, 3, 0 => 0x257829cc665834b980095e0a731835412e600257829cc6b1833a980095e0a731524b850600257829cc60cea1a180095dcc60cea1d426600279731834b8ea0a5800829cc6852e2b80b695e4f829834b8ea225c00829cc60d2e3a80b60025768d834b8ea09980095e0a73183458ae600257829cc4b8bc141a57829cc60d2e37489700257829cc6cd0722580095e0a7ed83430ea6
  | 6, 3, 1 => 0x257829cc60d0f3a980095e0a7312e2b808600257829cc5a0ea1ad80095e30829cc60c6b600257829cc4b8ae16580096a0a60d2e3a836600257829835490c0dd80095e24829cc60c6b695e0a60d62430ea225e57829cc60d2e3a8a079960a731834b8d4225c00829cc60d393a80b600257829834b8d60dd80095e0a60d2e3dc37695e30731834b8ca225c00829cc60d2e3c80b6
  | 6, 3, 2 => 0x257829cc60d4f43180095e0a731834b8ec600257829834b8ea0d580095e0a731834d0ea600257829f060d0c3a980095e0a60cea1d437600257829cc5612e14180095dcc60c891ac2660020a731834b87a02da7995e0a731835c92e700257829cc5f50c3a980095e0a731834b861600257829cc60d2e21d800829cc4b8f32c40b60025791e25829cc4b980095e0a731073a83e6
  | 6, 3, 3 => 0x257829cc60d5e29180095e0a731b341cae6002578820a731831ad80095e0a60c891ac3760025760d393a83709980095e3e80dcc60cea600257829cc60d0c3998009e6007312e3a8506829cc60d2e35089211c0095e47829cc4b88960020a731af4b8ea02d80095db960d0c3a826695e0a73183430ea225c0095d834b8ea0dc26600257829cc60d2e3f5a57829cc60d2e3a8057
  | 6, 3, 4 => 0x257829cc5892e341800829cc60d2e2c40b695e25829cc60d2e225c0095dcc60d2e29826695e0a731834b8ea259c0095dcc60d0c35026600257829cc5892e27580095e0a731834b87b60026f829cc60d2e351800829cc60d2e0700b600257829da5892e2b9a799be0a731834b8ea70020a7f1624b8ea02d80095e0a799835352e6002578ea25829cc60d800829cc66d834b80b6
  | 6, 3, 5 => 0x257829cc6852e27580095e0a731ab60d2e6002578520a731834b980095e0a731624b8ae600257829834b8ea08d80095e0a7b183430ea600257829cc4b8ff14180095dcc60cae1ac26695e0a731834b8ea059c0095e0a7317d4b8896002578ea0a731832258009e630801cc60d2e600257731834b8b30998009e624829cc60d2e60027595e0a60d0c22580095e0a731835110c6
  | 6, 3, 6 => 0x257929cc4b8ea15980095e0a6f92e3a850600257829cc59d2e35180095e0a7318d60d2e600257829cc60d704b980095e0a60d0c3503760025791e0a7312e2b9800731834b8f30980b600257829cc6a5043a980095e0a7f12e3a859600257829cc60d2e3a980095dcc60d2e3a827600257829d14b8ea12d80095e4f819834b8ea600257881cc6e5834b980095e0a7312e350506
  | 6, 3, 7 => 0x95e0a73183464ea225c0095e3773183430ea695e3e829cc60d0c2b9c00829cc60d724b80b600257929cc5b10c3a980095e0a731834c4ea600257829cc60d393a980095e0a799834b898600257829cc60d2e3c980095e0a731834b818600257829832b86b0dd80095d834b8370981c600257829cc60d1222580095e0a7a5cc60cea600257829be60d1c3a980095e0a731a14b8ae6
  | 6, 3, 8 => 0x257819cc60d0c3a98008e60a731834b8d4695e0a731834b900225c0095e0a731684b8d46002578f9cc60d584718009320a731834b8ea600257829cc4b8ea03d80095e0a731834b87a600257829e66ed834b9800829834b8f30dc0b695e0a731834e50c3a9c0095e0b731834b8ea600257829cc4b8f32c580095e0a731834b8d860022c829cc60d2e02d8009b239829cc60cea6
  | 6, 3, 9 => 0x257829d8731834b980095e0a749833a86b695e0a73183500ea1e1c0095e0a731833a86f600257829cc5f52e2b980095e3a829cc60cae600257829cc60d2e2d180095e30829be60d2e60000095e0a5890c2b940095e0a731af4b8ea60027595e0a60d0c2b9a5895e30829cc60d2e700257829cc60d4a3a980095e30809cc60d2e60020a731834b8aa02d80095de660d2e2fc266
  | 6, 3, 10 => 0x95e0a731c460d2e3a9c0073183430ea0980b60025785dcc60d2e05180095e0a7319b60d2e60025785dcc60d2e09980095e0a60d0c3a83d600257829cc5f52e38da57829cc60d2e2b889700257829cc60d2e39da57829cc60d3f4b8ea700257849cc60cea19d8009d65782983430e360025782983430ea191a578c20a731834b843700257829cc60d173a9a57829cc60d2e340897
  | 6, 3, 11 => 0x271829cc5e50c3a980095e0a731b24b8ae60020a7312e3a85002d80095e0a731834b8b169c6578ba0a731834b9c0095e4a7316c4b88960020a731834b88402d80095e0a7ad834b8ea600257829834d8ea0dda57829cc60d2e38c89700257829cc60d2e0718009c60a7312e2b80b600257731834b8d509980095e0a7f1624b8ea600257945b94b8ea14180095e0a81983430ea6
  | 6, 3, 12 => 0x2578c20a7306b141a57829cc60d2e38089700257731834b8f309980095e0a731834b8fe600257829c760d0c3a980095e06731834b889600261829cc60d2e35180095e3e73183470d460020a60d0c3a83702d80095e17829834b837600257829cc60d2e22d80095e0a7318348489600257829cc60d0c05180095e0a731834b8d7600257829cc60d2e2e180095e0a73183480ea6
  | 6, 3, 13 => 0x2578b200731834b9800829cc5a12e3a80b60025773d83430ea0998008c20a731834b80b600257829cc60d0c31d80095d2e3a8500dc26600257829cc4b8fd14180095e0a731834b85c600224829cc60d2e02d80095e0a731835c92e600257829cc60d5245980095e0a7c10c3a850697e57829cc60d0c3a9c0095e518c1b960d2e6002578f9be60d1c3a9a57829cc60d2e340917
  | 6, 3, 14 => 0x257929cc5b12e2b98009d60a70983430ea60027595e0a60d213a980095e0a7bd83430ea60025793d834b8ea099800731834b8890980b600257829cc60d2822580095e4a7316c4b8d0600257815cc60d2e3a9a57829cc60d2e3a846700257829cc6b92e3a980095e0a60d2e3cc37600257829c160d2e3a980095dcc60d2e37426600257829cc6bd2e2e180095e2c829cc60d2e6
  | 6, 3, 15 => 0x2578c20a7c18343180095e0a731724b907600257829834b8dd0dd80095e0a60d0c3a82b695e0a731834b8e6229c0095e0a7a183430ea60025760d62430ea09980095e0a73183484ae600265731834b8d40998009c60a731794b889600257829cc4b89d1e9a6995e0a60d62430ea700257829cc60d2e229a578c217731834b889700257829cc60d2e2a9a578c20a731834b8a07
  | 6, 4, 0 => 0x95e0a731834b8d41f5c0095e0a759834b87d600257731833a86409980095e0a731834b85d695e30829cc60d0c225c009c657829cc4b89d600257731834b88f09980095e3060d2e0dc26600257829cc6cd072f1a578c20a731834b805700257829cc4b8ae1e980095e06731834b8ae600220829cc60d2e02d80095e0a68d83430ea60020a60d2e2243702d80095e0a7318352cd46
  | 6, 4, 1 => 0x257829834b88f0dd80095e0a7312e3a850600257829cc60d2e3e580095e1a731834b8ea697657829cc60d2e3a9c0095e0a731834b88460027195e0a7312e2b980095e06731834b8e3600265829834b8d40dd80095e0a6a562430ea60025773183430ea09980095e0a731834b854600257829cc669834b9a5792a24829cc60d2e7002578c1834b8ca0dd8009c657829cc4b8d06
  | 6, 4, 2 => 0x257829cc59d2e3a98009b1cc60d243a82660025782983430ea0dd8009d60a709834b8896002578a60a731834b9a5785e0a731834b8d470025791e0a730ea1ad800731834b8ae0980b695e0a731ad60cea225c0095e0a60cea19037600257829cc60d282b9a57829cc60d2e3a892700257829cc5e12e3a98008f9cc60d1c3a80b600257829cc60d2a3a9800829cc60d2e3ccd46
  | 6, 4, 3 => 0x255829cc60d2e3a980095e0a7318356d2160026c82983490ea0dd80095e0a731bc60cea600257829a360d2e2258009d200731834b8ea60020a60d2e2b83702d80095e0a7312e1e850600257895cc60d2e0998009c60a731794b8ae600257829cc60d2838d800965cc60d2e3a824600257829cc60d1931d80095e0a731393a850600257829cc60d1635180095e0a731924b8ae6
  | 6, 4, 4 => 0x2578960a60d2e0dd80095e0a6f9b360cea6002578360a60d2e3a980095e4a829a34b8ea697e57829cc60d2e2b9c0095e0a7317d3a86b600257829cc6712e35180095e0a731834b8c5600257731834b88909980095e0a7312e3a851695e24829cc60d2e431c0095e0a731684b8ea600257829cc60c891d580095e30829cc60d2e600257829d4731834b980095e24829cc60d2e6
  | 6, 4, 5 => 0x27595e0a60d52431a57829cc63d2e3a889700257829cc60ce61ad80095e0a60d2e22437600257829cc6cd073518009e647801cc4b8ea600275829c260d2e2b980095e0a731834b87c60025773183464ea09980095e0a7319b4b850600271829cc5e52e38180095dcc60d0c0981c695e0a731834b8ea179c0095e0a731833a81f6002578c20a731834e5800829cc60d2e3bc0b6
  | 6, 4, 6 => 0x275829c260d2e38d80095e0a731834b8ba600257929cc6b56c3a9a578820a731834b90c700257829cc60d2e34d8009be5782983430ea600257829cc60d2e30da57829cc60d2e2f089700257731834b90009980095e30829cc6bd2e600257829cc60cea19580095e0a7312e1401c695e0a77dcc60d2e225c0095e0a6e5834308960020a73183430f302d80095e20829cc60d2e6
  | 6, 4, 7 => 0x2578f9cc60d1c3a9800829834b90e3a80b600257829cc4b8fe141a6995e0a731834b8ae700257829cc60cae1d580095dcc60d2e3402669965f829cc60d2e3a9c0095e0a68d834b8ae600257731834b89d099800829cd60d2e3a809695e0a731835492e225c0095e0a60d193a837600257829834e4890dd80095e0a7312e35c50695e17731834b8ea201c009d657829833a8756
  | 6, 4, 8 => 0x9c657829b960d0c3a9c0095e47829cc4b8d4600257829cc5c92e14180095e0a60d2e2743760000095e0a689833a94009e63a801cc60cea695e0a731835612e225c0095e0a731835052e600257829e660d0c2fd80095e30829fc5892e69ae57829cc60d2e3a9c0095dcc60d2e2b826600257829834b9000dd80095e0a60d60430ea60020a73183458ea02d80095dcc60cd41ac266
  | 6, 4, 9 => 0x2578620a731834b98009e600731834b8e6695e3e829cc60d0c351c0095e0a6e583430ae60027495e0a60d0c3a980095e0a731834b8e9600257829834b8ae0dd80095e0a5892e3a82a600257829833506b0dd80095e2f829cc60d2e697e0a731834b8ea211c0095dcc60d2e0981a6002578b20a7312e14180095e0a60d2e34037600230829cc4b85002d80095dcc60d2e38c266
  | 6, 4, 10 => 0x257829cc60d4b3a98009d65782983430d4600257829834e4ea0c580095e0a731834b8ef600257829cc60d2e3a180095e0a731a460cea600257731834b8e009980095e34731834b8ea600257829834e4ae0dd80095e0a60d2e38c376002578f9cc6bd1c3a980095e4a7316c3a86b600257829cc60d2e37980095e0a731834b81d600257829cc4b8aa14180095e17829cc60d0c6
  | 6, 4, 11 => 0x257829834b8e00dda57829cc60d2e3a87d700257829cc60d2e405a57829cc60d2e3a8857002577310c3a85009980095e0a731833a866600257829d260d2e3a980082983430ea02c0960025b95e0a7312e2b980095e0a7317d4b8d46002578ea0a7318335180095e06731833a86b60020a731b341cea02d80095e0a60d0c3a832600257829cc60d5e29580095e2b819cc60d2e6
  | 6, 4, 12 => 0x25792630731834b980095e0a430ea140376001cc60cea1ac2602d8009de5782983430ea600257829cc5a52e2b9a57829be60d2e3a88970025794e0a6ed834b980095e0a7316857d2e600257829cc4b90011d80095e0a7312e3a84f600257829cc4b88414180095dcc6192e3a820695e0a731834b8d4225c0095e3e881cc60d2e60025789a0a731834b980095e0a73183430f36
  | 6, 4, 13 => 0x95e0a731834b8ea1fdc0095e3073183430ca600257829834b8bf0b180095e0a731a74b8ea600257829cc60c6b051a57829cc60d2e3a882700271829cc5e4ea1ad80091e0a7312e3a80b6002578c1cc60d0c09980095e0a73183458ea600257829834b90e3a980095e4f82983430ea60020a731834308902d80095e0a73183430dd6002578c1cc60d2e07180095e1d829cc60d2e6
  | 6, 4, 14 => 0x257879cc60d2e2b980095e0a73183454d4600257829cc6a12e3a980095e0a731834b8ac6002578e1b960d2e3a980095e30829cc5e12e600257829cc6092e3a980095e0a6e583484ea60026c829cc60d2437580095e0a731834b8e16002578c20a7312e1418009d64e829834b8ea6002578920a7312e141800829833a86b0dc0b600265829cc60d0c35180095e0a64d83430ea6
  | 6, 4, 15 => 0x20a7317d4b8ea02da57829cc60d2e3a85b700257829cc60d4c28580095e0a731834b8ad60023a829cc60cea02d8009d60a60d0c3a80b600257829cc60cc71ad80095e4f8960a60d2e600257829cc6712e3a9a7195e4a829cc4b8d4700257829cc60d2e2dd80095e0a6252e2b837600257731ad60cea09980095e0a731834308f6002578c20a60d0c0dd80095dcc4b889140266
  | 6, 5, 0 => 0x25793e0a60d2e22580095e0a7d1cc60d2e600257829cc60d2135180095e30829cc5a12e600257829cc6cd073a980095e3e731aa60cea60020a73183430ae02d80095e0a6b5833a837600275829c260cea1ad80095e20829cc4b85060025773d834b8ea08980095e0a731834b8ee6002578292e224500dd80095e0a731834b8b9600257829cc6412e1e980095e4a7316c4b8d46
  | 6, 5, 1 => 0x2578292e400500dd80095e0a731833a8726002578f9cc470ea14180095e25829cc60d0c600257829835890c22580095e0a769624b8ea600257829a360cea1ad80095e0a731834ccea60020a731834b8e602d80095e06731834b8d4600257829cc60d2e339a57829c960d624b8ea70025782983430ea02580095e0a731834f52e6002578860a731834b980095dcc4b900140266
  | 6, 5, 2 => 0x257829cc60d0c22580095e0a7318b3a862698257829cc60d2e3a9c0095e4a82962430ea600257829cc60d4b2a980095e0a731834b817600257829cc60c8919180095e0a68d834b8bc695e0a7c183430ea225c0095dcc60d2e0981b600257731833a86b099a57829cc60d0c3a898700257829cc60d2e33580095e0a731835212e6002577318357ca509980095dcc4b8ae140266
  | 6, 5, 3 => 0x257829cc4b8ae10d80095dcc60d524b826600271829cc5e52e35180095e0a60cea1ac3760025782983430ea0d180095e28829cc60d2e69a657829cc60d524b9c0095e0a60d5f29437600257829cc60d521d580095e0a4b8ae140376002578d630731834b980095dcc60d2e2f02660025791e0a7312e3a980095ddf731834b8266001cc60d2e3502602d80095e0a731834a0d46
  | 6, 5, 4 => 0x257829cc6812e2b9800829cc60d303a80760024a7316c4b8ea02d80095dcc60d584b826600257829cc6cd1f3a980095e516e583484ea600257829835890c2b980095e0a7318343100600257829834b8bc0dd80095e0a77db960d0c600257829df60d2e0dd800829834b8d40dc0b60026c829cc60d2422580095e3e8c1cc60d1c600257829cc60cb51ad80095e4f829834b8ae6
  | 6, 5, 5 => 0x257829d960d2e2b980095e0a7317d4b8ea60020a73183484ea02d80095e3a829cc60cea600257829cc60d2e05980095e0a7318357d16697e57829cc60d2e351c0095e0a6e5835490c600257829834dcea0dd80095e0a731834309d60027595e0a60d0c3a980095e0a79583430d4600257829cc699833a980095e0a60d524b8376002578c1cc65d834b980095e0a72583430ea6
  | 6, 5, 6 => 0x275829c260d2e35180095dcc60c6b0981c695e0a731834b8ea225c0095e0a731834a4ea600257829835612e0dd80095e42829cc60d0c6002578720a731834b980095e0a73183430ae600206731834b8ea02d80095e0a7318353d2e600257829cc6212e3a980095e0a6e5833a8756002578fa0a731af3a980095e0a731832b864695e0a731624b8ae225c0095e0a73183430d06
  | 6, 5, 7 => 0x257829cc60d1922580095e0a795834b8bf60020a731833cc6b02d8009e60060d2e3a837600257829cc60d2e3eda57829cc60d393a889700257829cc60d132b980095e0a73183430e3695e0a7318e60d2e3a9c0095e0a73183448ea600257829cc60d2e39980095e0a6b5a260cea600257829cc60d5f479a57829cc6852e2b889795e38829cc60d0c2b9e57829cc60d4f4b90c7
  | 6, 5, 8 => 0x95e0a5f50c3a940095dcc60d2e35026600257829cc60d0c38180095dcc58d2e3a8266002578ba0a731834b98009960a731834b88f600257829cc60cd41d580095e16829cc60d2e695e30829cc60d2e1f5c0095e0a731834b81260020a731834a0ea02d80098e0a731834b8d4600257829a360d2e35180095e0a731163a85060026c829cc60d242b9800829cc60d0d3a80b6
  | 6, 5, 9 => 0x9e65792a30731834b9c0095e0a73183548a2600257829cc60d153a980095e2c731834b8c9600257829e660cbf1ad80095dbe60d2e3a82660020a7312e3a8b102d80095e0a60d383a837600257829cc5c9624b9a57829cc60d2e2b898700257829cc60d183a9800829cc60d2e0500b600257829cc60d401e180095e0a731833a86c600257829cc60d444b9a57829cc6bd2e3a8897
  | 6, 5, 10 => 0x257839834b8ea0d1a57829cc60d2e2241c700257829cc60d103a9a57829cc60d2e3a895700257829cc5892e2a980095e0a7318348cea600257829b960d0c35180095e0a73183430db600257829f760d2e3a980095e0a731a15c92e600257829834b8d40dda57829cc66d834b889700257829cc5a1163a9800829cc60d2e23c846002578c20a7318345980095e0a5e562430ea6
  | 6, 5, 11 => 0x268829cc60d0c3a980095e0a68d8341cea69c6578f20a731833a9c009720a731833a869600257819cc60d2e3a980090e0a731834b8ea6002578460a731833a980095e0a73183484ea600257829cc4b8ea085800829cc60d2e31c0b600257829cc60d021ad80095e37731834b8ea600257829834e4d40dd80095e17829cc60c6b600257929cc5b12e3a980095e0a73183464ae6
  | 6, 5, 12 => 0x257829cc60d1a3a9a578b20a731834b8897002576e5834b8ea031800829cc60cea1d40b600257829cc60d0d3a980095e0a7310c22450695e0a7318c60d2e3a9c0095e0a731834b8c0695e0a731835c92e225c0095e30829cc6cd07600257829cc60cf31ad800829a360d2e3a80b600257829cc60d2e3ad80095e0a5892e430ae600257730ea1ac50099800829cc60d524300b6
  | 6, 5, 13 => 0x25793e0a60cea1ad8009c60a731794b8ea60020a731832246b02d80095e4a7319b5b12e600257829cc60cdd1ad80095e0a60d2e3a841600257829834d4ea0dd80095e0a60d39430ea695e0a731834b8aa225c0095e44829cc60d1e600257829cc60d2e31180095e0a3a86b14037600257829cc60d2d3a980095e0a731835952e6001cc60d2e3a82602d80095e0a731834a0ea6
  | 6, 5, 14 => 0x95e0a7319060d2e351c0095e0a731834b814600257829cc60c7518580095e0a75d83430ea600257829834b8ea03580095e0a731a941cea600257829cc4b8ea18d8009e657881cc60d2e6
  | 7, 0, 0 => 0x25f95e0a731834b8ea795e0a731834b8ea29489800257829cc60d2e350be70025782a00731833a86b700257829cc5b12e3a8507002578c20a73183430ea700257829cc60d2e3a853795e0a731834b8ea32889800257829e6731833a86b700000829834b8ea0dc0b600257829cc60d684b8ea700257829cc60d24430ea70020a731834b91c3a80b70027595e30829cc60d2e795e0a731834b8ea2242680026595e0a731834b8897
  | 7, 0, 1 => 0x257829cc60d2e2b8aa700257829cc6cd834b8bc700257829cc709834b8897000009d60a709834b8ea600257829cc60d404b88970027195e0a731794b8ea79e657829cc60d804b8ea800257829cc60d2e3a85f7002578c20a731834b907700257829cc4b8ea2245070000095e0a731834b8c7600257829cc6cd833a86b700257829cc60d2e22484700257829fa731834b8ea700257929cc60d2e3a826700257731834b8ea0980b7
  | 7, 0, 2 => 0x9e657829cc60d624b8ea800257829cc4b9003a85070000095e0a68d834b8ea600257829cc60d5d4b8ea700257829cc60d2e4908970000095e0a731835490c60026595e0a731834b8ae700257829834b8ea0dc2f700257829fc7312e3a850700257829cc60d5f4b8ae700257829cc6e5834b8ea700257801cc6e5834b8ea70025792a0a60d2e3a8377002578c20a731835b12e700257829834b8ea0dc0b700257829cc60d2e3a84e7
  | 7, 0, 3 => 0x257829cc4b8ea2b85070020a731834b8ea02c0870027595e0a709834b8ea700257731834b90c3a826700257829cc685834b8d479a657829cc60d2e430ea800257829cc60d744b8ea700257829cc60d0c3a87570000095dcc60d2e3a82660027982a00731834b8ea70025784a0a731833a86b700257829cc60d2e3a84d70026995e0a731834b8ea70000095e0a731833a8756002578c20a731834b889700257829cc60d624b8d47
  | 7, 0, 4 => 0x25786e0a731834b8ea700257829df731834b8ea70020a731834b8ea3500b70000095e0a6e583430ea600257731834b8ea0981e70020a735cc60d2e3a80b795e0a731a160d2e3a84380000095e0a60d2e3a837600257829cc6f9834b8ea700257829cc60d7b4b8ea700257829cc60d2e470ea700257829cc709834b8ae70000095e0a731832246b6002578c20a7f1cc60d2e700257829cc60d5f3a8a5795e0a759cc60d2e3a8898
  | 7, 0, 5 => 0x25782a02731834b8ea7002578c20a731834b8ae7002579460a731833a86b700257829cc4b8ea1404970025782a00731834b8d4700257829cc60d524b8ea700257829cc60d2e3d4ea700257829cc60d2e490ae700257829cc60d2e3a8a870000095e0a60d393a8376002578fa0a731833a86b700257829e6731834b8d4700257829cc60d2e3a82a700257829cc60d2e3a8bc700257829834b90c3a83770026395e0a731834b8ea7
  | 7, 0, 6 => 0x829cc60d2e3cc0b695e0a731834b8ea2246b8002578820a731834b8ae70020a731835892e3a80b700257829cc60d0c428ea700257731835e52e3a82670000095e0a731832b86b60000095dcc60d2e0981c600257829cc60d0c410ea70000095e0a73183430d4600257829cc6bd2e470ea700257829cc60d584b8ea700257829cc60d2e46cea70027995e0a73183430ea70027195e0a731833a86b700257829cc6cd834b8d47
  | 7, 0, 7 => 0x95e0a799834b8bf6002579460a6e5834b8ea70027a95e0a731834b8ea700257829cc60d2e3a880700257829cc60d2e3a808700257829cc60d2e3a859700257829cc641834b8ea700257829cc60d0c3a8a27002578c20a731834b850795e0a731834b8ea2fc89800257829835e52e3a837700257829cc60d2e3a8d270020a731a160d2e3a80b700257829cc60d464b8ea700257829cc6e1834b8ea700257945cc6e5834b8ea7
  | 7, 0, 8 => 0x2578fa0a731834b8d4700257829cc6cd8341cea700257829cc60d434b8ea700257731834b8ea0dc2670020a801cc60d2e3a80b700257829cc60d2e3cc0b70026c95e3e829cc60cea70027095e0a731834b8ea700257829f073183430ea700257829cc60d2e3a8d4700257829cd731834b8ea7002578f9cc60d2e470ea700257829cc60d2e3a8be70020a799cc60d2e3a80b70027995e0a731834b889795e0a731834b8ea2247d8
  | 7, 0, 9 => 0x257731834b8ea2942670026595e0a731833a86b700257829cc60d5f3a86b7002579460a731834b8d47002578fa0a6f9834b8ea700257829cc6e52e3a850700257731834b8ea32826700257829cf731834b8ea700000829cc60d0c3a80b695e17829cc60d2e3a889800257829cc60d804b8ea700257829cc4b8ea1404e70000095e17829cc60d2e600257829f6731834b8ea700257829e2731834b8ea70020a731b360d2e3a80b7
  | 7, 0, 10 => 0x95e0a731834b8f3600257829da731834b8ea70025995e0a731834b8ea70027995e0a731834b8ae70000095dcc4b8ea1402669b257829cc60d2e3a889800257829cc6a9834b8ea700257829834b8ea32837700257829cc60d624b8ea700257829cc4b8ea1404d70025782a04731834b8ea70025793a0a731834b8ea700257829834b8ea0dc2670027195e0a731834b8d470025795a0a731834b8ea79e67195e0a731834b8ea8
  | 7, 0, 11 => 0x257829cc709833a86b70000095e0a4b8ea14037600257829cc4b91c3a850700257829cc6dd834b8ea70025792a0a73183430ea700257829cc60d0c3a80b700257829cc60d4c4b8ea700257829cc60d2e3a8a3700257829cc685834b8ea7002578c20a731b960d2e700257829f0731834b889700257829cc60d2e424ea700257829834b8ea29437700257829d3731834b8ea70025791e0a731834b8ea700257829cc62d834b8ea7
  | 7, 0, 12 => 0x2578c20a731833a86b70023e829cc60d2e3a80b70025782a00731834b8ea700257829cc60d7d4b8ea70000095e0a60d62430ea60027595e0a7317d4b8ea7000009960a731834b8d4600257829cc60d243a86b70000095e30731834b8ca600257829cc60d2e458ea700257829e6731834b8ea700257829cc6c5834b8ea70000095e30731834b82660000095e4f829834b8ea600000829cc60d2e2240b60000095e0a731834b8dd6
  | 7, 0, 13 => 0x257829cc60d4d4b8ea70000095e0a73183430ea600257829f0731834b8ae7002578b20a731834b8d4700257829cc6cd834b8ea700257829cc60d2e2b8a9700251829cc60d2e3a80b700257829cc60d2e478ea70000095e0a731833a864600257829d1731834b8ea79d657829cc60d2e3a88980000095e0a731834b88f60000095e30829834b8376002578c20a731834b91c700257829e7731834b8ea700257829cc60d2e3a8787
  | 7, 0, 14 => 0x95e25829cc60d2e600257829cc60d2e42cea700257829cc6cd2e41cea795e0a731834b9073a8898000009b20a73183490ea600257829ed731834b8ea70026595e0a731834b8d4700000829cc60d2e2b80b600257829cc60d5f4b8d4700257829cc6c9834b8ea700257829fc731624b8ea700257829cc60d2e350aa7002578e20a73183430ea70025792a0a731834b889700271829cc60d2e3a80b700257829cc60d2e2240b7
  | 7, 0, 15 => 0x257829cc60d2e2b80b700257829cc60d2e3a85a70025c95e0a731833a86b70000095e0a731834b88960026295e0a731834b8ea700257731834b8ea1ac2670025792a0a731834b8d0700257829834b8ea0dc32700257829cc4b8ea35050700257829cc5892e3a8ae700257829cc60d2e3a898700257829cc60d2e49cea70027c95e0a731834b8ea70025784a0a731834b8ea795e0a731835b12e3a889800257731834b8ea098247
  | 7, 1, 0 => 0x27595e06731834b8ea700257829cc60d2e490d4795e0a7f1cc60d2e3a889800257829834b8ea1ac377002578fa0a731834b8ea70000095e0a73183464ea60026795e0a731834b8ea700257731834b8ea2fc26700257829cc60d79430ea70026c95e0a73183490ea700257929cc60d6c4b8ea700257829cc60d2e43089700257829cc6852e3a8ae70025792a0a731834b8ae700257829cc6ed834b8ea700257829cc709834b8d47
  | 7, 1, 1 => 0x27595e0a60d2e430ea70000095e0a731834b8d0600265829cc60d2e3a80b70027195e0a731834b8ea700257829cc5892e3a85070020a7318357d2e3a80b70000095e0a731834b89d600257829834b8ea2fc37700257829cc701834b8ea700257829cc60d2e4acea7002579460a731834b8ea7002578c20a731834b8d470000095e0a731834b900600257829cc60d324b8ea700257829cc60d2e3a87a70027a95e30829cc60d2e7
  | 7, 1, 2 => 0x257829cc649834b8ea700257829f2731834b8ea700257829cc60d2e430ae700257829cc66d834b8ea700257829cc60d2e3a836700257829cc60d2e3a829700257829cc6852e3a850795e0a731834b8ea2b88980027695e0a731834b8ea70000095e0a731834b8ae60027595e0a731834a0ea70000095e0a731833506b6002578ea0a731834b8ea70027995e0a731833a86b700257829cc60d2e3a800700257829e67318357d2e7
  | 7, 1, 3 => 0x20a731c260d2e3a80b700257829cc60d0c3a8ca700257829e67312e3a850700257829ea731834b8ea70027395e0a731834b8ea700257829cc60d0c3a826799657829cc60d2e3a8058002578c20a731835892e700257829cc60d0c3a837700257829cc60d2e3a8a1700257829cc60d2e3a81c700271829cc60d794b8ea700257829cc60d794b88970000095e0a731834b8e36002579260a731834b8ea700257829e3731834b8ea7
  | 7, 1, 4 => 0x230829cc60d2e3a80b70000095e0a7310c3a85060026c95e0a60d2e3a837700257829e4731834b8ea700257829cc60d724b8ea700257829cc60d2e3a801700257829cc6cd2e3a850700257829ee731834b8ea795e0a731834b8ea22450800257829d17312e3a85070020a731834b9243a80b700257829cc60d0c3a8a570025782a007312e3a85070000095e0a731834b8e06002578c20a731a160d2e70026c95dcc60d2e3a8267
  | 7, 1, 5 => 0x2578c20a731834b91e700257829834b8ea0dc3470026595e0a731834b8ea700257829cc60d2e22426700257829cc60d5f4b8ea700000829cc60cea1ac0b6002578c20a801cc60d2e700257829cc60d2e3a8aa700257829cc60d2e22437700257829cc60d2e350a4700257829cc60d794b8ae700257829e6731684b8ea7002578c20a799cc60d2e70020a731834b8ea02c077002578b20a731834b8ea700257829f0731833a86b7
  | 7, 1, 6 => 0x27595e0a60d2e3a83770000095e0a7312e22450600257829cc60d2e3a884797e57829cc60d2e3a88980027195e0a7312e3a8ae7002579420a731834b8ea700257829cc60d2e3e0ea700257829cc60d2e2948970027995e0a731834b8d4700257829cc60cea1ac6970000095e30829cc60d0c60027595dcc60d2e3a826700257829cc60d2e484ea700257829cc60d2e3a820700257829cc60d2e328897002578c20a731b360d2e7
  | 7, 1, 7 => 0x257829cc60d2e350c9700257829fc731834b8c7795e0a731b960d2e3a8898002578fa0a73183470ea7002578fa0a7312e3a850700257829cc60d2e4a0ea70027d95e0a731834b8ea700257829cc60d2e2b837700257829cc709834b8ea70025792a0a731833a86b700257731834b9073a826700257829cc60d404b8ea7002578d60a731834b8ea700257829cc60cea1ac0b70000095e0a731ad60cea600257829cc6a5834b8ea7
  | 7, 1, 8 => 0x2578c20a731bb60d2e700257829cc60d2e2b8a5700257829cc65d834b8ea7002578c20a731834b8ea7002578920a731834b8ea70025b95e0a731834b8ea70025788a0a731834b8ea700257829834b9073a8377002579460a7312e3a85070000095e0a7312e40050600257829cc60d2e490ea700257829cc60d2e328ae700257731835b12e3a826700257829cc681834b8d4700257829cc60d2e3a831700257829cc60d2e2b8267
  | 7, 1, 9 => 0x257829cc60d0c3a86b7002577f1cc60d2e3a82670025794e0a731834b8ea700257829cc60cea1ac6470000095e0a731833a86b600257829cc60d694b8ea70000095e0a7318357ca56002578fa30829cc60d2e700257829d6731834b88970000095e0a7312e2b85060025783a0a60d2e3a837700257829835b12e3a837700257829f0731834b8d4700257731834b8ea2242670027195e0a7312e3a850700257829cc60d2e3a8077
  | 7, 1, 10 => 0x257829cc60d524b90c7002577318660d2e3a826700257829fc60d2e3a8377002579120a731834b8ea70000095e0a731835492e600257829cc60d0c3a8bf70027195e30829cc60d2e700257829cc60d2e3a84770000095e0a731834b8bc6002578820a731834b8ea70000095e0a77dcc60d2e600000829cc60d2e3500b60025794630829cc60d2e700257829834b8ea22437700279829cc60d2e3a80b795e0a731834b91c3a8898
  | 7, 1, 11 => 0x95e0a731834b8ea2fc98800257829cc60d2e2246b700257829834b8ea2b83770020a731834c12e3a80b7000009e600731834b8ea60026c95e0a731834b8dd70025792a0a731834b8d479e65792a0a731834b8ea800257829cc60d2e3500b70025c95e0a731834b8ea700257829e673183458ea70000095e0a731835612e600257829cc60d2e3a8757002578298960d2e3a837700257731834b8ea2b826700257829cc60d2e3a8777
  | 7, 1, 12 => 0x95e0a731834b8ea2248080026c95e0a73183430ea700257731834b8ea140267002578c20a731835c92e700257829834e52e3a837795e0a7319060d2e3a889895e3e829cc60d2e3a86b80026595e0a7312e3a85070026a95e0a731834b8ea70025a95e0a731834b8ea700257829cc60d2e2fc89700257829cc57d2e3a850700257829cc60d2e3a8a4700257829b960d2e430ea70020a7c1cc60d2e3a80b700257829cc60d793a86b7
  | 7, 1, 13 => 0x257829cc60d2e3a84370026d95e0a731834b8ea700257829cc60d2e2b86b70026595e30829cc60d2e70000095e0a6f9834b8ea600257829cc60d2e428ea700257829834b8ea140377002578c20a7318357d2e700257829cc60d534b8ea700257829cc60d2e430d4700257829cc60d2e410ea795e0a731834b8ea3508980000095e0a731834b8d460027995e0a731834b8ea70027995e00731834b8ea700257829cc60d2e2247d7
  | 7, 1, 14 => 0x257829cc60cea3286b700257829cc681834b8ea700257829cc60d2e3a8a2700257829cc4b9243a850700257829cc60d2e3a8c9700257829cc60cea1ac2670024a829cc60d2e3a80b700257829cc60d2e3a86e700257829cc60d2e3a8c2700257829cc60d2e2fcae700257829fb731834b8ea700257829cc60cea1ac37700257829cc695834b8ea70025785e0a731834b88970026495e0a731834b8ea700257829cc7092e3a8507
  | 7, 1, 15 => 0x257829cc60d794b8d47002578fa0a731b360cea70000095e0a730ea1ac50695e0a731a160d2e3a889800257829f0731834b8ea700257829cc60d2e3a8a97002578c20a731c260d2e700257829cc60d304b8ea700257829cc60cea2946b70027595e0a73183430ea70026c95e0a731834b889795e0a731835892e3a88980025791e0a801cc4b8ea7002578c20a7312e3a850700257829cc60d2e3a82270025b95e0a7312e3a8507
  | 7, 2, 0 => 0x20c829cc60d2e3a80b795e0a799cc60d2e3a8898002579360a731834b8ea700257829cc60d2e3a85670020a731834b90c3a80b7002578420a731834b8ea700257829f9731834b8ea7002578ea0a801cc60cea700257829cc60d0c41cea700000829cc60d2e3a80b600257829cc4b8ea140477002578c224829cc60d2e700257829cc60d5a4b8ea7002578c20a731834b92470000095e516e5834b8ea600257731b960d2e3a8267
  | 7, 2, 1 => 0x257731834b91c3a826700257829ec731834b8ea795e0a731b360d2e3a88980000095e0a7c183430ea60027595e0a731834b88970025794e30829cc60d2e795e0a731834b8ea2247880026c95e0a731834b8ae70020a731834b8ea02c0670000095e30829cc60c6b695e0a801cc60d2e3a889800257829cc60d6c430ea700257829cc60d2e3a869700257829cc60d2e3a8a0700257829b960d2e3a83779c66c95e0a731834b8ea8
  | 7, 2, 2 => 0x257829cc60d2e350ca700257829cc60d2e41c89700257829fc73183430ea700257829834b91c3a837700257829cc60d2e35026700257731834b8f53a826700257829cc60d614b8ea700257829cc60d2e3a82f70025791230829cc60d2e700257829cc60d2e3503770025792a0a731834b8ea700257829cc60d2e3a839700257829cc60d2e3a80b700257829cc60d0c3a88970000095d834b8ea0dc26600257829cc60d2e3a8057
  | 7, 2, 3 => 0x95e0a731a14b8ae60027595e0a731834b8e3700257829cc60d2e3a86470000095e0a731834b8ea600257829cc60d0c3a8ae70025792a0a7316c4b8ea70000095e0a7312e3505060027995e0a7312e3a850700257829cc60d033a86b70000095e0a731624b8ae60027595e0a731834b8ae700257829835892e430ea700257829cc60d6c4b889700257829cc60d2e350a5700257829cc60d6b4b8ea70020a731835e52e3a80b7
  | 7, 2, 4 => 0x257829cc60cea2fc6b70027995e30829cc60d2e70000095e0a731834b87a600257829cc60d2e3a81e700257829fc731834b889700257829cc60d2e41cae795e3e829cc60d2e3a889800257829cc60d2e3a806700257829ff731834b8ea70025782a06731834b8ea70000095e0a731834e4ea6002578320a731834b8ea700257829cc60d2e3a8e6700257829cc60d2e3a83d7002578e20a731834b8ea700257829cc60d2e430ea7
  | 7, 2, 5 => 0x257829cc60d0c3a85070020a731834b8ea0980b79c657829cc60d2e3a889800257829cc71d834b8ea795e4a91a0a731834b8ea800257829fc73183464ea700257731834b8ea3502670000095e0a731af4b8ea600257829cc719834b8ea70020a731834b8ea0dc0b700257829cc60d6c4b8ae700257829f8731834b8ea700257829cc60d2e418ea795e51829cc60d2e3a88980026c829cc60d2e490ea795e0a731834b8ea2247a8
  | 7, 2, 6 => 0x257829fc731834b8ae700275829cc709834b8ea700257829ef731834b8ea700257829cc60d794b8ea70000095e0a731834b81c60000095e0a7f1624b8ea60025773dcc60d2e3a82670020a731834b8ea2940b7002579520a731834b8ea700257829834b8ea3503770000095e0a7319b60d2e600257829f07312e3a85070025792e0a731834b8ea700257829cc60d2e2b889700257829cc60d5e4b8d470020a731834b8ea3280b7
  | 7, 2, 7 => 0x257829cc60d2e2245070026c95e0a731833a86b700257829cc655834b8ea700257731a160d2e3a826700257829cc60d2e2b89d700257829cc68d834b8ea7002578c20a7c1cc60d2e70025995dcc60d2e3a826700257829cc60d2e3a82b70025791a0a731834b8ea700257829e8731834b8ea700257731835892e3a826700257829cc60d2e464ea7002578420a7312e3a850795e0a731834b8ea294a0800000829cc4b8ea1400b6
  | 7, 2, 8 => 0x257829cc6e583430ea700257829cc60d2e350bf700257829cc60d3b4b8ea700257829cc60d2e3a837700257799cc60d2e3a82670000095e0a731834b8aa600257829a160d2e3a83770025792a0a7312e3a850700257829cc4b8ea1400b700257829cc60d2e3506b70000095e2c829cc60d2e6002579460a73183484ea7000008c20a731834b80b60000095e0a731835c92e600257829835892e3a837700257829cc60d2e498ea7
  | 7, 2, 9 => 0x2578c20a731834b80b700257829cc6b5835b0ea700257829e660d2e3a837700257731b360d2e3a82670026995e0a73183430ea700257829cc60d2e3a8ca700257829fe731834b8ea700257829cc60d393a837799657829cc60d2e3a889800257829b368d834b8ea700257829cc60d2e3a814700257829cc60d2e3a826700257801cc60d2e3a826795e0a731834b90c3a837800257829cc60d2e40050795e0a7318357d2e3a8898
  | 7, 2, 10 => 0x257829cc60d1c430ea700257829cc4b90c3a850700257829b360d2e3a837700257829cc60d2e3a8c770000095e0a7312e3a850600257829db731834b8ea795e0a731834b8ea2248480000095e0a731834b88460027595e0a731833a86b70025f95e0a731834b8897000009c657829cc4b8ae60025782a0060d2e3a837700257829cc60d2e2b85070025792a30829cc60d2e700257829cc60d2e3a8a570000095dcc60d0c3a8266
  | 7, 2, 11 => 0x95e30829cc60d2e3a889800257829cc60d2e0981c70000095e0a731684b8ea60026c95e0a731834b8d470000095e30829cc60d2e60000095e24829cc60d2e695e0a731834b9243a88980020a731834b8ea1ac0b700257829cc60d794b8aa700257829cc60d52430ea700257829cc60d073a86b70026f95e0a731834b8ea700257829cc6e5834b889795e0a731c260d2e3a889895e0a731835012e3a88980000095e0a60d0c3a8376
  | 7, 2, 12 => 0x257829cc6b5834b8ea70000095e20829cc60d2e60000095e0a60d2e22437600257829cc60d2e470897002578f9cc60d2e3a82679c657829cc6e5834b8ea800257829cc60cea2246b700257829cc60d5e4b8ea700257829d6731834b8ea700257829e6731834b8bf700257829cc60d604b8ea70020a731834b8ea2fc0b7002578c20a731834b90c700257829cc675834b8ea70000095dcc60d2e22426600257829cc60d6c3a86b7
  | 7, 2, 13 => 0x27595e0a731834b8d470000095e3e73183470ea60025792e30829cc60d2e70027195dcc60d2e3a8267002578fa0a60d2e3a8377002578e60a731834b8ea700257829cc60d2e3a80c700257829fc731833a86b700257829cc60d2e3a802700257829cc60d2e3a8cc700257945cc60d2e3a826700257829cc6e5834b8ae700257731834c92e3a826700257829cc60d2e3a8bd70027495e0a731834b8ea700257829cc5e52e3a8507
  | 7, 2, 14 => 0x26c829cc60d2e3a80b700257829cc60cea1ac62700257829cc60cea1ac67700257829cc60cea2b86b700257731834b8ea0981c70027195e0a60d2e3a8377002578f60a731834b8ea700257829cc60d2e3a8247002578c20a731835e52e700257829cc60d0c3a8d470020a731834b8ea02c09700257829cc60d2e40cea700257829cc60d2e3a8327002579460a60d2e3a83770000095dcc60d2e2b826600257829cc60d2e3508f7
  | 7, 2, 15 => 0x257829cc60d6c4b8d470026195e0a731834b8ea700257829cc4b8ea14026700257829cc60d2e3a8bf70025793e0a731834b8ea700257829cc60d2e2b8a8700257829cc4ed2e3a850700257829cc4b8ea14037700257829cc60d2e41cd4700257829834b8ea0dc3670020a731834b8f33a80b70027795e0a731834b8ea700257829cc60d2e3a86b70000095e0a60d2e2b837600257829cc60d5f4b8a5700257829cc60d2e470ae7
  | 7, 3, 0 => 0x27995e0a731834b8e6700257829cc68583430ea7002578c20a731834b837700257829cc60cea1ac50700257829cc60d2e3508979e657829cc60d2e3a88980020a731834b8ea02c0a700257829e660d2e3a8bf700257829cc60d2e3a87d700257829cc4b8ea29450700257829cc60d2e22480700257829cc60d62430ea700257829cc64d834b8ea700257829cc715834b8ea700257829cc4b8ea32850700257829cc641834b8897
  | 7, 3, 1 => 0x257829cc60d2e3a809700257829e673183430ea7002578c20a731834b8a570000095e0a73183458ea600257731834b8ea09820700257829cc60d5c4b8ea70025785e0a731834b8ea700257829fc731834b8d470026595dcc60d2e3a8267002578c20a731834b8ca7002577318357d2e3a826700275829cc60d2e3a80b700257829cc60d2e3a8717002578c20a731834b8147002578c20a731834b82670025793e0a801834b8ea7
  | 7, 3, 2 => 0x257731c260d2e3a826700257829cc685834b889795e0a7c1cc60d2e3a889800257829cc60d2e3a810700257829cc60d2e3ccea700257829cc6cd83430ea70027295e0a731834b8ea700257829cc60d2e350ae70026c95e0a731834b8ea70020a731834b9073a80b700257829cc60d624b88970026595e0a60d2e3a83770000095e30829cc4b85060025782a0073183430ea700257829cc67d834b8ea7002578298357d2e3a8377
  | 7, 3, 3 => 0x257829e6731834b8897002578c1cc60d2e3a82679c65782a04731834b8ea800257829cc6e5833a86b700257829c260d2e3a83770020a731834b8ea2240b700257829cc60d2e3a8347002578960a801cc60d2e700257731834b9243a826700257829cc60d2e3a8dd70000095e0a731b341cea600257829cc60cea1ac5f700257829cc60d2e3a84b70020a731835b12e3a80b70025792a0a731624b8ea700257829834b8f83a8377
  | 7, 3, 4 => 0x257829cc725834b8ea700257829cc60d2e3505070020a7f1cc60d2e3a80b700257829cc60d2e22478700257829834b9243a837700257829cc60d2e3a894700257829cc60d624b8ae700257829cc60d2e3a80370025782a03731834b8ea70025782a00731834b889700257829cc60d0c42cea700265829cc60d2e3a8d4700257829834b8ea0dc31700257829df731b960d2e7002578c1cc60d2e3a8ca700257829cc60d2e3a80a7
  | 7, 3, 5 => 0x25792a0a731b34b8ea700257829cc60d2e3a82c795e4a829cc60d2e3a889895e0a731834b8ea2240b80000095e47829cc4b8ea600257829cc60d4c4b8ae70000095e0a7318343089600257829cc685834b8ae700257829cc6cd834b889700257829cc60d2e3a88f7002578c20a60d2e3a837700257829cc60d544b8ea70027595e0a731834b8ea70000095dcc60cea1ac26600257829e5731834b8d4700257829da731834b8ae7
  | 7, 3, 6 => 0x2578960a731834b8ea700257829cc60d6c4b8ea70025782a00731834b8ae700257829cc60d774b8ea7002579460a73183430ea700257829cc6bd834b8ea700257829cc4b8ea2fc50700257829e6731834b8ae700257829cc60d2e41cea700257829cc60d2e3a83e7002578fa0a73183430ea70020a731834b8ea2b80b70000095e0a60cea1ac37600257829cc60d1c3a86b700257829cc4b8ea1ac5070020a7318560d2e3a80b7
  | 7, 3, 7 => 0x257829cc5e5624b8ea7002578c20a731834b8bf700257829fc60d624b8ea700257829cc60d2e3a889700257829f060d2e430ea700257829cc60d584b91c700257829cc60d2e414ea70000095e0a73183430ae600257829cc6cd834b8ae7002578c20a731834b86b70000095e0a7317d4b8ea60000095e3a829cc60cea60027195e0a73183430ea700257829cc6c1834b8ea7000009d65782983430ea60025783a0a731834b8ea7
  | 7, 3, 8 => 0x257829cc60d2e47cea70000095dcc60d2e3502660025a95e0a60d2e3a83770027995dcc60d2e3a826700257829cc625834b8ea700257829cc60d2e400ea7002579460a731834b8897002579160a731834b8ea700257829cc60d2e2247a700257829fc731834b8ea7002578fa0a731834b889700257829cc6e5834b8d470020a731834b8ea1400b700257829cc60d7c4b8ea795e0a731834b90c3a88980000095e0a731834b8e66
  | 7, 3, 9 => 0x257829cc60d2e470d4700257829cc60d2e3a867700257829cc4b8ea1404b70027995e0a60d2e3a83770027195e4a829cc4b8ea700257829cc60d2e3a8ae70027895e0a731834b8ea700257829cc60cea3506b70026295e0a731834b8ae700257829cc615834b8ea700257829cc619834b8ea700257829cc60d2e3a8d070026c95e0a7312e3a850700257829cc60d2e3a89d70027195e0a731834b889700257829cc66d835b12e7
  | 7, 3, 10 => 0x2579460a731834b8ae700257829cc679834b8ea70026595e0a73183430ea70000095e0a73183484ea600257731834b8ea0982270026c95e30829cc60d2e700257829cc60d394b8ea700257829cc60d5f430ea7002578fa0a731834b8ae70027595e51829834b8ea70000095e4a7316c4b8ea695e0a731835e52e3a889800257829cc60d2e3a8e379c6578fa0a731834b8ea800257829cc60d2e3a86270000095e0a60d2e350376
  | 7, 3, 11 => 0x257829d3731833a86b700257829cc62d833a86b700257829e5731834b8ea700257829cc60d2e3a85070027595e0a7312e3a850700257829f3731834b8ea700257829cc60d623a86b7002577c1cc60d2e3a826700257829cc659834b8ea70027195e0a731834b8ae70020a731b960d2e3a80b700257829cc60d2e3a8e070000095e06731834b8ea600257829cc60d2e3a84970027b95e0a731834b8ea700257829d7731834b8ea7
  | 7, 3, 12 => 0x95e0a731834b81460027195e0a731834b8e0700257829cc4b9073a850700257829cc60d5f4b8897000009c60a731794b8ea695e0a731834b8ea22437800257829cc60d2e2b8a1700257829cc70983430ea700257829f060d2e3a837700000731834b8ea0980b60000095e0a731834a0ea600257829cc685833a86b700257829cc60d2e3a80e700257829cc6a583430ea7
  | 8, 0, 0 => 0x257829cc60d2e2b9a7195e0a731834b8ea795e51829cc60d2e3a9e578fa0a731834b8ea700257829cc60d2e22580095e0a73183430ea695e0a731b360d2e3a9e5782a00731834b8ea795e0a799cc60d2e3a9e57829cc685834b8ea795e0a731835892e3a9e57829cc60d2e3a8d4700257829834b8ea0dda57829cc60d2e470ea700257731834b8ea099a57829cc6e5834b8ea7
  | 8, 0, 1 => 0x95e0a731834b8ea0dde57829cc60d794b8ea795e0a731834b90c3a9c0095e0a731834b8ea695e4a829cc60d2e3a9e57829cc60d2e3a80b70020a731834b8ea02da57829f0731834b8ea700257829cc60d2e351a7995e0a731834b8ea700257829cc60cea1ada578c20a731834b8ea795e0a731834b9243a9e57829cc709834b8ea799657829cc60d2e3a9e57829cc60d5f4b8ea7
  | 8, 0, 2 => 0x257829cc60d2e3a850795e0a731834b8ea2b9e57829fc731834b8ea795e0a731834b8ea225e57829cc60d6c4b8ea795e0a731834b9073a9e7595e0a731834b8ea79b257829cc60d2e3a9e57829cc60d2e3a8bf795e0a731834b8ea1adc0095e30829cc60d2e600257829cc4b8ea141a57829cc60d2e3a8a5795e0a731834b8ea329e57829cc60d2e3a8267
  | 9, 0, 0 => 0x95e0a731834b8ea6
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
  | 0, 0 => 0x1e1e03fe0000071999738d000000e6668c72000000e0000c70000007e1e1fc01000007e01f83f00000001fff800f00000000007fff
  | 0, 1 => 0x1f07ffe01f83f01f07f8000003f000fff81fff800f00fff80000000f000007ffffffff000007ffff8000000007e0007ff00000001fe07c0f
  | 0, 2 => 0xe3f8cfffffffffe3f8c8e6668c72e3f8c800007fffe3f8c800000c72e3f8c800000000e0f80000000c02ff183fe1e1fc01ff183800007c01
  | 0, 3 => 0xe7c01e1e03fe00e7c0000003fe1c07371999738d1c07300000738d1c0730000000000000000000700dfffff800007ffffffff800000ff2
  | 0, 4 => 0xfffff81ffffffffffff800007ffffffff800007ff0fffff800000000ff0007e0007ff0ff000000007ff0e0f8001fe07c0fe0f80000007c0f
  | 0, 5 => 0x7301999000de3f8c806668c7200f8c8e6668c7200f8c80666800200183801e180010007f8001f8000ffffffffffffffffffffffff8000
  | 0, 6 => 0xfff81fff800f00fff80000000000e7c01fff800e0000001fff800000ffc01ffe000f00f8001fe0000f00e7c01e1e000e1c07301999738d
  | 0, 7 => 0x1f07ffe00183f01f003fe0018000fffff81fffffffff00001ffffff0e3fff81fff8c7ffffff81ffffc0f00ffffffffffff00ffffe0007ff0
  | 0, 8 => 0x1c07370019038003f8c8e6668072e3f8c8e0068c720300c8e6668c720300c8e0068070fffffffffffc0f1fffffffff800fff183fe001fc01
  | 0, 9 => 0x1f07ffe00003f01f07f800000000000007e01f80001f0737e01903f01f0007e00003f000e7c0001e03fe0007c0001e03f01c07370019738d
  | 0, 10 => 0x1fffffe67f83f2ffffffe01fffffe0f807e01ffc0fffffffe01f8ff21f07ffffffffff1f07f81fe07c0f1f07ffffff83ff1f07ffe01f83f0
  | 0, 11 => 0x1c003701817001e318c8e0668c70e3f8c8e6668c02e3f8c8e0608c72e31808e6668c72e31808e0608c001fffffffff83ff1ff807ffe003ff
  | 0, 12 => 0x7e1e18000ff1807e1e07c01ff0037e1817c01ff0007e0007c00e0f80001e07c0fe0180001e07c011c07371999700d1c07370181738d
  | 0, 13 => 0xffffffe1e1fc0fff183fffffffffff18381e1e03feff183ffffffc0fff183fe1e1fc01ff183fe0007c00ff183800000000ff0007e1e1fc00
  | 0, 14 => 0xff1fffe1fffff1e01fc001fe7ff1fffffffffffc0fffe7c7fe1e7c0efff8ffe7e7fc03ff1fffe1fffc01ffffffe1e1ffff00e7c7e1e183fe
  | 0, 15 => 0xe3f800e6600c72e3e0c0e6060c72e30000e0000c70e0f8c006660c72e0f8001fe07c0fe0f80006600c02e0f8000000000000e0c006060072
  | 1, 0 => 0xe3f8c8e0000c70e3f8c806600c02e3f8c806060072e3f8c800000000e30000e6668c70e0f800e6668c0200e0c0e6668072000000e6668000
  | 1, 1 => 0xe3f8cfffffffffe3f8cf1999738de3f8cfe7e7fc73e3f8cfe67f8ff2e3f8c8ffff8c7fe3f8c8e666ffffe3f8c8e6668c72e3f8c8e6668000
  | 1, 2 => 0xe30730f9990c7de3f8f8e7e78c73e3fff8e67f8c72fffff8e666ffff1c0730e666f38dfff8f8e666fc73fffff8e6668ff2e3fff8e6668c7f
  | 1, 3 => 0x1ce0f707877073ffffffffffffffffffffe67f8ff2ffffffe01f83f0fffff800000000fcff3706790f82fff8ffe6678c72e3fff8ffff8c7f
  | 1, 4 => 0xe31f08f8788f8c1c07301818738d0007001818038c0007000000000000000018180000000000000003800000001800000cfff8ffe7e7fc73
  | 1, 5 => 0x71999738d0000001980700d00000019800000000000000070000000001800000c000000000000000000001980000000000000007000
  | 1, 6 => 0x1980738d0300c8f986f07d1c00371981700d0007301999700d1c07301980738d000007ffffffff0000001fe07c0f00000019807c0d
  | 1, 7 => 0x1c0007000073801c000000000000000007000000000007001998738d0007001980700d0007001818038c000700000000000000001998700d
  | 1, 8 => 0x1c00071980738d1c0007000073801c00001980700d1c0000000000000000071980700d1c07071818738c1cf8cf0666f3821c07370000738d
  | 1, 9 => 0x7199900000000001980700d000000000000000007071999038ce3f8cf19990c7200000719990000000000000000001c07071998738d
  | 1, 10 => 0x1c0737001903801c07301999000d1c07300000738d1c0730000000001c00071999738d1c0007199973800007071999738d0000071999700d
  | 1, 11 => 0x1c0730198000001c0730000070001c07301818038c1c0730181800001c0730000003801c07301800000c1c0730e6668c721c073701817001
  | 1, 12 => 0x1c07371999038c1c0737199900001c07371980738d1c07371818738c1c0737000073801c0737000000001c07301998738d1c07301980700d
  | 1, 13 => 0x1c07371f9f73ff1c0737f9f9ff8d1c0737f99ff3fd1c07371ffff38f1c073719997fff1c07371999738d1c0737199973801c07371999700d
  | 1, 14 => 0x1c07371ffff38d1c07ff199ff38dffffff19997fff1f07ff199973fd1c0737ffffffff1c0737fffff38d1c0737f9997ffd1c07371ff97f8f
  | 1, 15 => 0x1f07ff1999738d1f07ffe01f83f01f07f8000000001c0737f99ff38d1f0737f99973fd1c07f7199f73fd1f073ff999f38d1cffff1ffff38f
  | 2, 0 => 0xe0001e00000e00e000000000000000001e00000000000000000000ff1f3ff9f9ff8d1c0737f9f9f38d1f07ffffffffff1f07fff99ff3fd
  | 2, 1 => 0xe7c0000003fe000007e0007ff00000001e1e03fe000000000003f0000000000000000000000000000000e7001e18038e1fe03ffe01800e
  | 2, 2 => 0x1e0003f0000700181803fc000700000003f0000000181803f0000000180003fc00e0c0060603f200183801e183f10007c0001e03f0
  | 2, 3 => 0xe0001e1e000e0007001e1e038cff18381e1e7c010000001e1e00000000000000000000e7001e1803fe00e0001e0003fe00e000000003f0
  | 2, 4 => 0xe7c01e00000e00e7c01818038c00e7c7e1e1fc0100e7c00000000000e0001e1e03fe0007001e1e03fc0000001e1e03f0000000000003f0
  | 2, 5 => 0xe7c01fff83ff00e7c01e1e03fe00e7c01e1e03f000e7c01e1e000e00e7c01e1e000000e7c01e0003fe00e7c0181803fc00e7c0000003f0
  | 2, 6 => 0xe7c01fff83fe00ffc01ffe03ff00e7f01f9f03ff00ffc81e7e83fe00e7f81e1f83fefffff81e1e7fff00fff81e1e03ff00e7c7ffffffff
  | 2, 7 => 0xe3ffc8e6668c72e3f8c8fe7e8c72e3f8c8e6668ff2e3f8c8fe668c7e1fe7fffe1f83fe1f07fffe1f83f000fff81fff83ff00fff81e1e03fe
  | 2, 8 => 0x3f01ce7371f99738f1c07371f99738d1c07371999738d00e0001f80700f0000001f80700d0000001980700de3ffc8fe7e8ffe
  | 2, 9 => 0x1c0730000000001c07371999738d1c0007000073f000e7c01f9e73ff00e7c01e1e03fe00e7c01f9e03fe0000001f9e700d000000198073fd
  | 2, 10 => 0x1c07301e1e00001c07371999738d1c0730000000000000071f9f00001ce7c71e1e73fe1c0737199973fd1c0730000003f01c07371999738d
  | 2, 11 => 0x1ce7f71f9f73ff1ce7f01e1e03fe1ce7f71999738d1ce7f0000000001c07371f9f73fd00e7c71f9f03fe00e7c01e1e03fe1c07371f9f738d
  | 2, 12 => 0xe0000000007c000000001980700d0000001980700de007f8001ffc00e0f80000007c0fe0000000007c00e000000000000000000000000000
  | 2, 13 => 0xe0f8001fe00c021f07f81fe003f00000001fe0000000000000000000e0e0001f807c0fe0e0001e007c0ee0000019807c0d
  | 2, 14 => 0xe000001fe07c0000e0001fe0700f0000001fe0700d00e0001fe0000e0000001fe07c0f0000001fe0700d0000001fe000000000001980700d
  | 2, 15 => 0xe0f8001e007c0ee0f80019807c0de0f80000007c00e0f8001e00000ee0f8001980700de0f807e01f83f0e0f80000000000e000001fe07c0d
  | 3, 0 => 0xe0f8c81fe6fc0ffffff81fe07fffe0f807ffffffffe0f8001ffffc0fe0f8001fe07c0fe0f8001fe07c00e0f8001fe0000ee0f8001fe00000
  | 3, 1 => 0xe3f8c81fe07c0fe3f8c8e6668c72e3f8c8ffe68c72e3f8c8e666fc72fff83fffe1fc0fff183fffe1fc01e0fff81ffffc0fe0f8001ffffc0f
  | 3, 2 => 0x71ff90000fcf8071fe07f8ffc073719997f8d1c07371999738dfc000700007f80e0ff001ff87f8fe0f8001ff87c0fe3f8c8ffe6fc7f
  | 3, 3 => 0xfcff371999738dfcff3000000000e0f8071ff97c0fe0f8001fe07c0f1c07371ff9738d1c07301fe000001c07371999738d1c073000000000
  | 3, 4 => 0xe0f8001fe07c0f0000001fe003f0e0e7c01e1e7ffe00e7c01e1e03fee0000000007ff0000000000003f0fcff371ff97f8ffcff301fe07c0f
  | 3, 5 => 0xe0f8001ffe7c0fe0f8001fe07c0f00e7c01ffe03fe00e7c01e1e03fe0007001ffe738d0000001ffe0000e0f8001fe07fffe0f8001fe07c0f
  | 3, 6 => 0xfcfff71fff7fff1c07371fff738d1c0737199973fdfc000700007ff0e0ffc01ffe7fffe0ffc01fe07c0fe0ffc01e1e03fee0ffc000000000
  | 3, 7 => 0x1c0007e00073f0000007e00003f0000000000003f0000000000003f01c0007e000738000ffffe000000f000007e000000000000000000000
  | 3, 8 => 0xff000000007c00ff0000000003f0ff000700007380ff0000e0000c70ff00001fff800fff000000000000e00007e0007ff0e00007e0007c00
  | 3, 9 => 0xffffffe0007fffff183fe0007ff1ff0007ffffffffff0007e0007ff0ff0007e0007c00ff0007e00003f0ff0007e0000000ff000000007ff0
  | 3, 10 => 0xff0707f8187ffcfff8cfe666fff2fff8c8e6668c72e3f8cfe6668c72ff183fe1e1fff1ff183fe0007ff0ff07ffe01ffff0ff003fe001fff0
  | 3, 11 => 0x1c0737f999738d1c0737e00000001c07371999738d1c073000000000000007f9990000ff0007f9807ffdff0007e0007ff0000007f980700d
  | 3, 12 => 0xffe007fe007ffeff0737f9997ffdff0737e0007ff0ff07371999738dff073000000000ff0007f9997ff0ff0007e0007ff01c0737f99973fd
  | 3, 13 => 0xffe7c7e0007ff0ffe7c01e1e03feffe7c000000000ff0007fe1e7ff0ff0007e0007ff000e7c7fe1e03fe00e7c01e1e03fe000007fe1e0000
  | 3, 14 => 0xff0007e0007ff0e0f807ffe07c0fe0f8001fe07c0f1c0007ffe0738d000007ffe00000ffe7f7ff9f7fff1c0737ff9f738dffe7c7fe1e7ffe
  | 3, 15 => 0xffffc7fffe7fffffff37fff97fff1c0737fff9738dfff807ffe07ffffff807e0007ff0fff8001fe07c0ffff80000000000ff0007ffe07ff0
  | 4, 0 => 0x7f9990000000007e00000000000001ffe00000000001fe000000000001e1e00000000071999000000000000007fff00000000000000
  | 4, 1 => 0x1f07ffe01f83f000ffffffff800f00fff81fff800f000007ffffffff000007ffff800f000007ffff8000000007ffe00000000007fe1e0000
  | 4, 2 => 0xe3f8cfffff8c72e3f8cfffff8000e3f8c8e6668c72e3f8c800000000e0f807ffff8c02ff183ffffffc01ff183fe1e1fc011f07ffffff83f0
  | 4, 3 => 0x7ffff800c000007ffff80000000001980700d00000000000000000707ffff838c000007ffff800cffffffffff8ff2e3f8cfffffffff
  | 4, 4 => 0x1c07371f9f738d1c07301e1e038c1c07371999738d1c0730000000001c0007fffff38d1c0007fffff380000707fffff38d000007fffff00d
  | 4, 5 => 0x1c0737fffff3801c0737fffff00d1c0737ffff838c1c0737ffff80001c0737f999738d1c0737e00073801c07371ff9738d1c07301fe0700d
  | 4, 6 => 0x7ffff8000000000000003f000e007ffff800e000007ffff80001f07fffffff3fd1f07f8000000001c0737ffffffff1c0737fffff38d
  | 4, 7 => 0x7fffff00d00e7c7ffff83fe00e7c7ffff800000e7c01ffe03fe00e7c01fe0000e00e7c01e1e03fe00e7c000000000000007ffff83f0
  | 4, 8 => 0xe0f8001fe07c0fe0f80000000000e00007fffffc001ce7f7fffff3ff1ce7f0000000001c0737fffff3fd1c0730000003f01c073000000000
  | 4, 9 => 0xff0007e0007ff0ff000000000000e0ffc7ffffffffe0ffc000000000fcff37ffffff8fe0f807fffffc0fe0f807ffff8000e0f8001ffe7c0f
  | 4, 10 => 0xfffff800000000fff807fffffffffff80000000000ffe7c7fffffffeff0737fffffffdff073000000000ff0007fffffff0ff0007ffff8000
  | 4, 11 => 0xfffff8e6668c72fffff8e0000c70fffff806060072ffffffe1e1fc01ffffffe01f83f0fffff81fff800ffffff800007ffffffff800000c72
  | 4, 12 => 0xfffff81e00000efffff800000000ffffff1999738dffffff19990000ffffff00007380fffff81980700dfffff81818038cfffff8ffff8c7f
  | 4, 13 => 0xfffff800007c00fffff800000000ffffff1f9f73fffffff81e1e03fefffff81e1e000efffff81e1e0000fffff8000003f0fffff800000000
  | 4, 14 => 0xfffffffe1e7ffefffffff9997ffdffffffe0007ff0ffffffe0000000fffff81ffe7fffffffff1ff97f8ffffff81fe07c0ffffff81fe00000
  | 4, 15 => 0xfffffffffffff0fffffffffffc0fffffffffff83fefffffffffff38dffffffffff8000ffffffffe07fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x12a0a15b60000030888318400000062220c3200000062220c3200000240a02800000001200a01200000000000000000000000001496
  | 0, 1 => 0x50241200a03600502400000024000291000000009002910000000090000036aaa3db60000036aaa29200000036aaa3db60000024aa03c96
  | 0, 2 => 0x4140436aaa3df641404062220c72414040000014d641404000000452414040000000404040000000041228081240a0680128081000004001
  | 0, 3 => 0x4563412a0a17fe456340000016de2c2b130888738d2c2b100000528d2c2b10000042092829100000508d454240000016d645424000000652
  | 0, 4 => 0x6d6b50000056df6d6b50000056df6d6b50000056df6d6b50000042496d42436aaa7ff66d4240000056d66869124aa07c9f6869100000549f
  | 0, 5 => 0x2d301111000941d0c80444845200908866668c3200908804448000001838014180010004a8001580006d6b536aaa7fff6d6b536aaa6b69
  | 0, 6 => 0xbdb81555800900bdb81555800900b5a8155580080094a81555800000bd901554000900b9101540000900a580141400082c2f301111528d
  | 0, 7 => 0x17026c8001824012002c800180006dfff81555d6df6dd6e81555d6d641fdf81555845b28bdb81555c00900bdbb7fffbdbf00bdbb7fffbdbf
  | 0, 8 => 0x140625001903000390c8a44680604340c8a00684720300c8e2268c720300c8a00680603abdbc9555c00912bdbc955580093a083c8001c001
  | 0, 9 => 0x1706eda01f83601706ec801582401204ada01f8120170665a01b0360170245a00a03604567c1201e17fe0506c1201e03603c2f350019538d
  | 0, 10 => 0x1796eda45f83607f6ffda01fd7ff7a6dbda01fd5bf5746eda01f87721706efeabfbff61706eecab5bed61706eda01f83601706eda01f8360
  | 0, 11 => 0x380836018160018310c8e0668860829088c4648800c35048c0608c52821008e2628c32821008c060880017bffdb55f836917bb55b54a0369
  | 0, 12 => 0x92102ec1e1a800ba1816c1e06801ba0836c1a16801ba0006c0a06800e8791241e07c9fa8181241e06801382d36119160093c2b360181728d
  | 0, 13 => 0xba393ec1e1e809ba183febebfdb7ba183dab4bd5b7ba183ec1e1e801ba183ec1e1e801ba183ec1e1e801ba183c8141c001ba102ec1e1e800
  | 0, 14 => 0xbf1effe1ffeb61ad1ed361fe6b61babdbed5f5e809baa586d4b46808ba98bec5e5e801ba1cbec1f5e801ff7b7ec1e1fedfd7736ec1e1bede
  | 0, 15 => 0xc3d040e6620c72c3c0c0e6260c72c34040e2220c72c1d0c066660c72c0d0024ee03c96c0d00046600c12c0d0000440000041c0c026060472
  | 1, 0 => 0xc3d0c8e6668c72c3d0c8c6648c52c3d0c8a6468472c3d0c884448040c3d0c8e6668c72c2d088e6668c32c3d0c8e6668c72829088e6668820
  | 1, 1 => 0xc3d0cbeeeebdf6c3d0cb8cccb1c4c3d0cae6e6ac72c3d0c9e66e8d72c3d0c8e6668c72c3d0c8e6669cf6c3d0c8e6668c72c3d0c8e6668860
  | 1, 2 => 0xc36d70f3330c7bc3d8f8e7678c73c3d4e8e6778c72effbd8e666deffaebb98e666daadebd8d8e666cc73c7d2c8e6668e72c3f9d8e6668c7b
  | 1, 3 => 0x79c8f627876473d7d6efeeffbff6d7d6ede67f8f72d7d6eda45f8360d7d6ec84558240d4d62546790f12d3d0ece6678c72c3fdf8f7778c7b
  | 1, 4 => 0x863709d8789b8c2c2f111818538d0427011818138c0427001010020800040118180100040201080813840021001800108cfbd8fee7e7ec73
  | 1, 5 => 0x2829131988718d2829121980708d282912198060092829121980708d2829101900508d282910110040090000021980200028000208807084
  | 1, 6 => 0x2c2b131988738d2b29dab986f0ed3829361981708d282d321991708d2c2b121980728d2829137baa7dbf2829125ba07c9f2829125ba07c9f
  | 1, 7 => 0x3c0207088873843c020400004200100007088821002c2f131998738d2c2f121990728d2c2f111918538d2c2f1011104209282d131998718d
  | 1, 8 => 0x3c2b171988738d3c2b171988738d3c2b161980728d3c2b14110042093829171988718d3c27071898738c3c928f0cccf3843c2b170888738d
  | 1, 9 => 0x382d3719996109382d361991708d382d34111140091427271999338c5144671999255210042719992100100424111100003c2f171998738d
  | 1, 10 => 0x3c2f35111943093c2f34111142093c2f341111528d3c2f34111142093c2f371999738d3c0627199973843c2f371999738d382d371999718d
  | 1, 11 => 0x3c2f36199162093c2f361991728d3c2f351919538d3c2f35191943093c2f351919538d3c2f341911528d3c2f3473334e3b3c2f3611916209
  | 1, 12 => 0x3c2f371999738d3c2f37199963093c2f371999738d3c2f371999738d3c2f371999738d3c2f37199963093c2f371999738d3c2f361991728d
  | 1, 13 => 0x3c2f373b9b77bf3c2f3759b97b8d3c2f37399b73ad3c2f371999738d3c2f371999779f3c2f371999738d3c2f371999738d3c2f371999738d
  | 1, 14 => 0x3cbfbf1dddf38d3c2fbf199df38d7d6f77199977df3d2f77199973cd3c2f377bbb7fbf3c2f377bbb7bad3c2f377bbb7fbf3c2f375bb97f9f
  | 1, 15 => 0x3f2fff999df3cd3f2ffdb11fc3693f2ffc9115c2493e2fbfb99ff3ad3f2f77b99b73ed3d2ff7399f73ed3e2f3f9999f38d3cbfbf1dddf38d
  | 2, 0 => 0x40e1001e00149e40e100140000080080001e0000004040000a001496be3f3fd9f9fb8dbe3f3fd9f9fb8d3f2ffffbbfffff3f2fffb99ff3ed
  | 2, 1 => 0x4563412a0a17fe4542436aaa3ff64542412a0a17f64542412a0a17f6454240000002400000012a0a012044e7011e18179e52e12c9e01949e
  | 2, 2 => 0x45c2413e0a17f64567413a1a17fe4567413a1a17fe4546413a1a17f64563413a0a17fe45c2c12e0e17f6455a792b4b97f74546c12a1e17f6
  | 2, 3 => 0x40e5813e1e15be04a7813e1e13ac288c913e1e41210084813e1e01200084801414000045e7413e1a17fe45e3413e0a17fe45e3413e0a17fe
  | 2, 4 => 0x45e7c01e1416de45e7c11c1c13cc45e7c254b42a4845e7c01414024845e7c13e1e17fe45e7c13e1e17fe45c6c13e1e17f645c6c13e1e17f6
  | 2, 5 => 0x45e7c13e1e17fe45e7c13e1e17fe45e7c13e1e17fe45e7c13e1e17fe45e7c13e1e036845e7c13e1e17fe45e7c13e1e17fe45e7c13e1e17fe
  | 2, 6 => 0x45f7e93f5f97fe45ffd13f5e17ff45eff13f1f17ff45f7c93e5e97fe45e7e93e1f97fe6defd13e1e57ff45efd13e1e17ff45e7c37ebe3ffe
  | 2, 7 => 0xc7f7c8f6768e7ac3d4c9fe7e8d72c7d2c9ee6e9ff6c3f1c8fe669cfe57e7edbe1f97fe1786edbe1f836045fff93f5f97ff45fff93f5f97ff
  | 2, 8 => 0x6d6b513b0a57ff7cef371f99779f3caf371f99738d7c6f371b99779f68e9121f80749f28a9121f80708d6869121b80749fc7f7c9fe7e9ffe
  | 2, 9 => 0x7d6f74111142493c2f373b9b73ad7d42472a8a77f66defd33f9e77ff6defd13f1e57ff45e7c33f9e37fe28ad933f9e71ad6d6b533b8a77ff
  | 2, 10 => 0x3cafb53f1f43293cafb71d9d738d3cafb4151542091084a73f9f21207de7c73e9e77fe7d6f773b9b77ff7d6f753b1b57ff7d6f77199973cd
  | 2, 11 => 0x7deff73f9f77ff7deff53f1f57ff7deff71d9d73cd7deff4151542497deff73f9f77ff55e7e73f9f37fe55e7e53f1f17fe3cafb73f9f73ad
  | 2, 12 => 0xe869125ba07c9fe869125ba07c9fa829125ba0788de844aa4ab5fc96e869124aa07c9fe840024aa07c96e84000000040008000024aa02800
  | 2, 13 => 0xa8b91015404009c0d0025fe02c128592425fe02a408090025fe0280080900015400000e8e9125fa07c9fe8e1025ea07c9ee869125ba07c9f
  | 2, 14 => 0xe8d0025fe07c96e8f9125fe07c9fe8f9125fe07c9fc0f1025fe03c9ea8b9125fe07c9fa8b9125fe0788da8b9125fe06809a8b9121dc0708d
  | 2, 15 => 0xe8f9125fe07c9fe8f9125fe07c9fe8f9125fe07c9fe8f9101f40549fe8f9121dc0708de8f911354a4129e8f91015404009e8f9125fe07c9f
  | 3, 0 => 0xe8f99a5fe4fc9fedfb525fe07edfe8f9137fea7dbfe8f9125fe07c9fe8f9125fe07c9fe8f9125fe07c9fe8f9125fe07c9fe8f9125fe06809
  | 3, 1 => 0xebf9dadfe4fcdfebf9d8f766cc7bc3d0caffe6ac72ebd0caeee6fcf6faf93edfe1fc9fba983edfe1e801e8fdba5ff5fc9fe8fdba5ff5fc9f
  | 3, 2 => 0x9094275ff92900fcfb175fe87f9ffc6f375bb97f9fbc2f375bb97b8dfc42074aa87f96ecff135ff87f9fe8fd135ff87d9febf9daffe6fcff
  | 3, 3 => 0xfcff371dd9738dfcff3415514209f8fd375ff97d9ff8fd365ff17c9fbcbf375ff97b8dbcbf365ff16a09bcbf371dd9738dbcbf3415514209
  | 3, 4 => 0xe8f9137fea7dbfc5d2437fea3ff6ede7c37ebe7ffec5e7c37ebe3ffeed42436aaa7ff6c542436aaa3ff6fcff375ff97f9ffcff365ff17e9f
  | 3, 5 => 0xe8fd937ffe7dbfe8fd925ff47c9fc5f7c37ffe3ffec5f7c13f5e17feacbf937ffe7bad8094837ffe2920edfb537fea7fffedfb525fe07edf
  | 3, 6 => 0xfdfff77fff7fffbcbfb77fff7badfd6f777bbb7ffffd42476aaa7ff6edffd37ffe7fffedffd25ff47edfedffd13f5e57ffedffd015544249
  | 3, 7 => 0xff4247eaaa7ff6d74247eaaa3ff6d74247eaaa3ff6d74245aa0a17f6be0207eaaa7ba4922917eaaa2929920007eaaa292092000480000000
  | 3, 8 => 0xff4246caa07ed6ff4245aa0a57f6ff4247888873c4ff4244e2224e72ff424480004240ff424480004240ff4247eaaa7ff6fa4007eaaa7db6
  | 3, 9 => 0xff6b57eaaa7fffff4a57eaaa7ff7ff4247eaaa7ff6ff4247eaaa7ff6ff4247eaaa7ff6ff4247eaaa7ff6ff4247eaaa6b60ff4247eaaa7ff6
  | 3, 10 => 0xff6747faba7ffeffd2cfeeeefff6ffd2cce666ce72d3d0cfeeeead72ff5a7febebfff7ff5a7febebfff7ff46efeabffff6ff426feaabfff6
  | 3, 11 => 0xbe2f37fbbb7badbe2f37fbbb6b29be2f379999738dbe2f3491114209920427fbbb2920ff6b57fbaa7fffff6b57fbaa7fffba2917fbaa79ad
  | 3, 12 => 0xffe347feaa7ffeff6f77fbbb7fffff6f77fbbb7fffff6f77999973cdff6f7491114249ff4667fbbb7ff6ff4667fbbb7ff6ff6f77fbbb7fff
  | 3, 13 => 0xffe7c7febe7ffeffe7c5be1e57feffe7c494144248ffc6c7febe7ff6ffc6c7febe7ff6d7e7c7febe3ffed7e7c5be1e17fe928487febe2920
  | 3, 14 => 0xffd247ffea7ff6faf917ffea7dbffaf916dfe07c9fbebb17ffea7bad929007ffea2920ffeff7ffbf7fffbeafb7ffbf7badffe7c7febe7ffe
  | 3, 15 => 0xffffd7fffe7fffffff77fffb7fffbebf37fffb7badfffb57ffea7ffffffb57ffea7ffffffb56dfe07edffffb5495404249ffd247ffea7ff6
  | 4, 0 => 0x9294afffffa9209294afffffa9209294afffffa9209294aedff5a8009294adbf5f81209294af9ddda1009294ac955594969294ac95558000
  | 4, 1 => 0x9796edb55f836092bdbfffffa92992bdbc955580099294afffffbdb69294afffffa9209294afffffa9209294afffffa9209294afffffa920
  | 4, 2 => 0xd3d4efffffad72d3d4efffffa960d3d4ecf7778c72d3d4ec95558040d2d4afffffad32ba9cbfffffe921ba9cbed5f5e8019796efffffab60
  | 4, 3 => 0xbabdbffffff9adbabdbfffffe929babdbe9dd5f08dbabdbc9555c00996b7afffffbbac92b5afffffb9acd7d6efffffaf72d3d4efffffbdf6
  | 4, 4 => 0xbebfbfbfdff3adbebfbdbf5fd3adbebfbf9dddf38dbebfbc9555c209bebfbffffffbadbe96affffffba4bebfbffffffbadbabdbffffff9ad
  | 4, 5 => 0xbebfbffffffbadbebfbffffffbadbebfbffffffbadbebfbfffffeb29bebfbffffffbadbebfbffffffbadbebfbfdffdfb8dbebfbedff5fa8d
  | 4, 6 => 0xd7d6efffffab60d7d6edbf5f97f6d2f5afffffbdbed2d4afffffbdb6bfbffffffffbedbfbffc9555c249bebfbfffffffbfbebfbffffffbad
  | 4, 7 => 0xfafdbffffffdbfd7f7efffffbffed7f7efffffab68d7f7efffffbffed7f7eedff5beded7f7edbf5f97fed7f7ec95558248d7d6efffffbff6
  | 4, 8 => 0xfafdbedff5fc9ffafdbc9555c009fad4affffffdb6fffffffffffffffffffc9555c249fffffffffffffffffffdbf5fd7fffffffc9555c249
  | 4, 9 => 0xffd6effffffff6ffd6ec9555c240fffffffffffffffffffc9555c249feffbfffffffbffafdbffffffdbffafdbfffffe929fafdbffffffdbf
  | 4, 10 => 0xfffffc9555c249fffffffffffffffffffc9555c249fff7effffffffefffffffffffffffffffc9555c249ffd6effffffff6ffd6efffffeb60
  | 4, 11 => 0xfffffcf777ce7bfffffcf777ce7bfffffcb757c67bfffffed5f5ea49fffffdb55fc369fffffc9555c249fffffc9555d6dffffffc9555c65b
  | 4, 12 => 0xfffffc9f55d6dffffffc9f55d6dfffffff9dddf3cdffffff9ddde349ffffff9dddf3cdfffffe9dd5f2cdfffffd9d5dd3cdfffffcf777ce7b
  | 4, 13 => 0xfffffedff5fedffffffedff5ea49ffffffbfdff7fffffffdbf5fd7fffffffdbf5fd7fffffffdbf5fc369fffffdbf5fd7fffffffdbf5fc369
  | 4, 14 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffeb69ffffffffffffffffffffdffdffdffffffedff5fedffffffedff5ea49
  | 4, 15 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffbedffffffffffeb69ffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 56 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 56 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 638 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_624 : ∀ i, 624 ≤ i → i < 638 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 14 624 = true)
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
private theorem wjoin_576_638 : ∀ i, 576 ≤ i → i < 638 → wireDOK i = true := range_split wjoin_576_624 wcheck_624
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_576 : ∀ i, 384 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_576
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_384_638 : ∀ i, 384 ≤ i → i < 638 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_638
private theorem wjoin_0_638 : ∀ i, 0 ≤ i → i < 638 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_638
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 638 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_638 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 638 then wireAt i else 0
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
private theorem z5_c6 : span (Z 5) 25 192 = true := by decide +kernel
private theorem z5_b6 : ∀ i, 192 ≤ i → i < 217 → Z 5 i = true := span_ok z5_c6
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 5 i = true := range_split z5_b4 z5_b5
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 217 → Z 5 i = true := range_split z5_m0_2 z5_b6
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 217 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5 : ∀ i, 0 ≤ i → i < 217 → Z 5 i = true := z5_m2_0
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
private theorem z6_c47 : span (Z 6) 8 1504 = true := by decide +kernel
private theorem z6_b47 : ∀ i, 1504 ≤ i → i < 1512 → Z 6 i = true := span_ok z6_c47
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
private theorem z6_m0_23 : ∀ i, 1472 ≤ i → i < 1512 → Z 6 i = true := range_split z6_b46 z6_b47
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
private theorem z6_m1_11 : ∀ i, 1408 ≤ i → i < 1512 → Z 6 i = true := range_split z6_m0_22 z6_m0_23
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 6 i = true := range_split z6_m1_8 z6_m1_9
private theorem z6_m2_5 : ∀ i, 1280 ≤ i → i < 1512 → Z 6 i = true := range_split z6_m1_10 z6_m1_11
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m3_2 : ∀ i, 1024 ≤ i → i < 1512 → Z 6 i = true := range_split z6_m2_4 z6_m2_5
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 1512 → Z 6 i = true := range_split z6_m4_0 z6_m3_2
private theorem z6 : ∀ i, 0 ≤ i → i < 1512 → Z 6 i = true := z6_m5_0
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
private theorem z7_c30 : span (Z 7) 14 960 = true := by decide +kernel
private theorem z7_b30 : ∀ i, 960 ≤ i → i < 974 → Z 7 i = true := span_ok z7_c30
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
private theorem z7_m1_7 : ∀ i, 896 ≤ i → i < 974 → Z 7 i = true := range_split z7_m0_14 z7_b30
private theorem z7_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 7 i = true := range_split z7_m1_0 z7_m1_1
private theorem z7_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 7 i = true := range_split z7_m1_2 z7_m1_3
private theorem z7_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 7 i = true := range_split z7_m1_4 z7_m1_5
private theorem z7_m2_3 : ∀ i, 768 ≤ i → i < 974 → Z 7 i = true := range_split z7_m1_6 z7_m1_7
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 974 → Z 7 i = true := range_split z7_m2_2 z7_m2_3
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 974 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7 : ∀ i, 0 ≤ i → i < 974 → Z 7 i = true := z7_m4_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446722774899671040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446722774899671040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446722774899671040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [3, 11]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [4, 13]⟩, ⟨.and, [5, 14]⟩, ⟨.or, [12, 15]⟩, ⟨.and, [6, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281974027243521881603811744300400640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340281974027243521881603811744300400640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281974027243521881603811744300400640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281974027243521881603811744300400640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_112640__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340281974027243521881603811744300400640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (14 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y true) ≠ renamed (Fin.snoc y' true) :=
    ⟨fun i => (14 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_112640__k11.GateElim.gate_elim 6 renamed true u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18446722774899671040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18446722774899671040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_112640__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_112640__k11

theorem PEqualNP.Outside.V_meta_112640__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281974027243521881603811744300400640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281974027243521881603811744300400640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_112640__k11.Seven.upper, PEqualNP.Outside.V_meta_112640__k11.Seven.lower⟩
