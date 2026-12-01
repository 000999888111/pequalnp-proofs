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

namespace PEqualNP.Outside.V_meta_112909__k11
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
def goal_63 : Nat := 0xffffffeefff0c000ffffffeefff0c000ffffffeefff0c000ffffffeefff0c000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(1, 33), (2, 34), (3, 35), (4, 20), (5, 21), (5, 37), (6, 14), (6, 22), (6, 38), (7, 15), (7, 23), (7, 39), (8, 24), (8, 40), (9, 25), (9, 41), (10, 14), (10, 26), (10, 42), (11, 15), (11, 27), (11, 43), (12, 14), (12, 28), (12, 44), (13, 15), (13, 29), (13, 45), (16, 20), (16, 24), (16, 48), (17, 21), (17, 25), (17, 49), (18, 22), (18, 26), (18, 50), (19, 23), (19, 27), (19, 51), (32, 33), (32, 34), (32, 40), (32, 48), (36, 37), (36, 38), (36, 44), (36, 52)]
def r1sG : List Nat := [1, 2, 3, 4, 5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 9, 9, 10, 10, 10, 11, 11, 11, 12, 12, 12, 13, 13, 13, 16, 16, 16, 17, 17, 17, 18, 18, 18, 19, 19, 19, 32, 32, 32, 32, 36, 36, 36, 36]
def r2sG : List Nat := [33, 34, 35, 20, 21, 37, 14, 22, 38, 15, 23, 39, 24, 40, 25, 41, 14, 26, 42, 15, 27, 43, 14, 28, 44, 15, 29, 45, 20, 24, 48, 21, 25, 49, 22, 26, 50, 23, 27, 51, 33, 34, 40, 48, 37, 38, 44, 52]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [7744146118670, 7851420487202, 20947162116120, 20946741628436, 12249366400552, 20946674257432, 39629882269986, 21045525882928, 14324322150414, 14448590332200, 20972930602017, 14448388350248, 20920972480020, 21045559173680, 21045560479266, 14350091949076, 7778371903764, 39629985159208, 14375441012769, 39664242663728, 12249366336560, 20938570868760, 21045525881377, 39629983592481, 39613089523745, 7851520303394, 39612703641108, 12249467457057, 14375442323504, 12151068692002, 14341216736270, 39664142652449, 14349705160718, 7753022575630, 12249365094696, 21045458511920, 7752736905230, 39664243708961, 20938083934488, 39664209761328]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 8
  | 4 => 101
  | 5 => 955
  | 6 => 2717
  | 7 => 1154
  | 8 => 49
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfe3ad7c5abfbafffa840653083e7da7462f93d725fdfa55d31c7ce7200d99bde
  | 4, 0 => 0x94875c7191fc9fc991e640dd911eb8618ff2bcc38f7cbf408f6b1a828f1ce3678c05831a8b696fc08b5bbd9c8a8a998b8921cbd7867d6fe881f8a6568072dae77d5d5fb37d3926a0782d4c0b76bbe2ca769f9a2775de3c18757ece166415d84f63eeea9063478bb1611d906a607f754f5f556d435c0d04055bbc3b2e59f73364553bc1b75535f06752175f47499cdba1495b3b6c4766a5c3460fd64045bae14344c137bf424e33b440ff92d8408a2dda3c40cc82384d843738419c26367dd1bd31d031f83080738a3011c7342f93dd7a2838f2f2260972b82408536b1dfc3b0c1b8f7c1619e443b9186c6ce917cb2b320d851ea30af3508c095afaae07a3dde2
  | 4, 1 => 0xff13782df93eba18f91e2282f90d80c0f71a7a33f4d803b8efe0c3d6de6a4e33dd9805e9da66e144d9ad9b35cec22e15ce27bea0cc93a409cc633185c7ec604ec50657dac4e38b23c14b0d0bbc487186ba256a2ab814b38cb8040c38b4d4ac64b2c5f203b0b6329db0ad03cbaeaa7211ad5bd135abc1bab5a9a38310a4957ada9cd710da970eee7a9608ddb2950beee994e62ed7
  | 5, 0 => 0x11f0e3c01144972611282bf110dbedb610906915105a28f1103fa5c010306bae1027a05f0fdbf8460fd612160f53cff70f5214480f24a69d0e72c5050e2edeff0d851ea30d3b0df90cf90f3d0cdc0a360cad10e70bb96cbc0b5d775e0b5b6d9b0b4f8bc00af2b6a30ae691c30a498ed109fccdda09edfcb808ad806d080bf3ac07d16d0507bfb57106c027080695474d0641f6a6063797b20621cea2058467eb056fec080563b2c6052b0b760524cb0404741525044b9c4f04440e3d041ed5b40352f1cd0300865902fcfb730267984d02664e290208b0e301fae5b801d1df3601acecbb01a50b2401a053e100ed846300ea5d8100da57b7009f89b8004af456
  | 5, 1 => 0x2259520622227fd5221eaec0221e56832211656621f830d521d296a0213a7f59211a2fbc210111c120f0f26b1fcacef91fc31d6c1f60b1281f44884e1f3946891f36166f1f2306091f139f521f0e6f301ecc70741ea87b601e8a5ee11e1b0f021dbfce541d22fba61cd20e8e1c4310941c38fe671c2b873e1bf9464c1beb2e0f1bc41d2a1b88fa791b7aef801b6edf471b1b13771ac7e66b1a8a69231a2d7b811a0d4ae919aa57f61943d8a41936d265185bdf58181e471417b0280517a841ed15f236eb15e68d47157b2601154423af14acb50a144518e3140eeee813b2ffdd13a1438613a00de4137abb8d134f885112e7a25c12e45e6012b6d5f212700d30
  | 5, 2 => 0x33d2fb3f337118dc3365aa76334d50f633234fe9330f842032c9f11431eea4433117db2530f51e9230f0dc9230b31fd630ab91a43032c26c2ff0682a2f6089592f2d895d2ee984af2ec936022e4964322e34c3e22e0a480b2de673a62dd593d52d4171812ce26dbe2c99501e2c8944e92c3644192c1f189e2be931352bb3e5852b4df9d22b3f87b52b2d623c2ad994f12a6242f92a194e1029e41a3f28a501d728524eb42838f2f227fcff4527d8e64d27d7402127c4b3a527a3ab8a272a00ac26a1ee7d267ef4ae2657c0f72605bf00258aab0025764f902535c53a2519064f24f982ec24ab8dd1247b3ec22425393c240c91f923a6a16823616fe42265a289
  | 5, 3 => 0x4436e40f4413d2304404a6b543f98936439b30ad4370cf9a424f71364222db4e41ddcf3140f713e140b9934f4096a9aa407b74e5406d94f940495be64042327e4041aaf63fc814ec3f7dd1b93f3c657e3f37c04f3f14d2b83f10cd213e7e6ac03e60136d3e400e993dfc4e3a3df279d53da3ed8c3d4d62083d2ed5913cea32a33cdcb5233cae9b063c951f0c3c5cbf843c3c27ee3beb05fc3b82aa353b2872a13b1f769f3b0adc883ac0fb0b3aab951d3a1f29503a0d14d73902564738ee715e38e13ba0389811ca3793018d367091b636522a8335f89a73359a496b3562327b354e914434f5ce2434e1035c34d957bd348e1f0e346b268a34556d2833df84e4
  | 5, 4 => 0x5302f20952e9f1f2528cf486520755b651d53a4c515079bc50c16c7350b110a5505c82725032483a4fd929374f29cdb14f15b8604ebdd1934e8e3c2a4e79a5064e4fa5914e1f5bf64dd499e84db29d914d9aced14d7d635f4d33d6714d260d7b4d0801414ce1b44e4c8d8e094c68743c4c3240504c0a7d254bcfc8a64bba490d4b91f2e44b3d496e4ae6cda14abd08af4a879aa749bfcf99498da52e49874d2948ea7d8248bcf58048a490d04853f8944841e674483c2a524828d31f480d04fd47c0ce9147a80890479281c24766a5c346ca934446c025d146982a5a4689c26f46699a4d46365c7745eb0e3b45c4308044b7f8aa44612b1a4444aae64439c566
  | 5, 5 => 0x62d4735162a88d3c6283efaf62531cc861fd64ee61efdf9f61ef5f4761becb416113493960ca04fb603b633d6036ad825fd9e9c25fb595b95faeea695e96ccc45e60aff15e56b7345e4f239e5e1deb845ddeba6d5dd1ed2e5da329dd5d8508695ce551e85cc528ee5c7e9d965bc96f4e5b93b51d5aea0b065ae0571f5aa037a85a8cbb735a4832ac5a3eb9b659e02e1e59cffc5859ba5ad9596204c7592e4c865900895658f58a185891f574581441c757c2a8b957bccbeb57adccb657a30493579791b756dabce756b8c27b5652c993564602d156243986561eef825600de7155fd3b7955b88eda5526ebc85510068b54f6762353b4286f539b2a715315a1cb
  | 5, 6 => 0x74451508735c88e872db0e6071fd0d47718ad1027139ceda703c6d3c70101ca8700d18096ff14cbb6fd6c2ee6fa1dcb86f89d93f6eeffb206eb5be896ea9b97d6e9ce5a26e7a439b6e1751616e0d97276dc3a5786d865c0c6d5940516d4cf3226d4a6f2f6d0e64c96cb954366cb3b8566c90d85b6c2b55fe6bdb9eb46b7a5ac66b769e476b62a2026b56f85e6b14fbe86adadffa6ab7f2396aabfdc76a96724e69f2b7b869991599697e41196931616368f782ed68bb288f68209bc067c58e3b67bc78746711ff6866d3fc1a66cf10b265ca9408655e0b56654c635d652cd59d6527f66e64f1cc7364e9030264bdc936648189b06473a3e8642fbcf362fa739b
  | 5, 7 => 0x8893332787f8907287df3d2b87d90bee869a8cae861bfcbb85b2fb5585621d658560d341855edb5085436d5c85384ab383fc862e83a52ef9837e3e92826695ce81da2d2681d4a82a81c977087fcc7d947fba8d6d7fae0fa07f844db07e9a67b87e4d06a67e363e567e2b1ab87dd1f09a7d6c22747d4e5cca7d3cb3b97c8197697c30580c7c2195a57bda0d087bd1ac707bcf98257b24e8d27b14417e7aec8c037ac6aec77aaab19c797e6f6e79352c3f7915cacf78b2222678a79130780cde3777abfcaf779df53f773781e077231dba7722117676ef2ccb76e32b3076cfb2647659f05b7648b058762a9d0e75f85c1c75c332fa74e5471574897ef3747eda47
  | 5, 8 => 0x9d06ae819cb17de39be408099a71ba109a5a3567994d4f179945eb2c98e292949847e3309838eae09819360b97ef5df297a3035c976ef202976c9ffa97629c90974c77d896db756696a0bd16969387219656ab89964a0d699649d9f6962419e4957890309534132095318be19471d3c99414073592f7b1d392b94ea092aaab00927be1c9923a57319137f3e690ae72f890a9058f904416dc903116d2902304668f61484b8f4c948f8f2182f68f1cb29b8ead5c0d8de3a0ef8dbf3d218d77fc978d5fa3d98d4d30c88d47b4108d2e71338cf752f28c5d79288bcc6c4d8b9fa5978b9f027f8b2d1a2d8afc95948aeff2628ad778fc898e72bb88d06a0888c18c17
  | 5, 9 => 0xacd449bbac7692a8ac035a76abcce891abc334aaab94a49dab8ad4cfab732be0ab5f55afab3f1031ab2bf5a6aaf475c3aad71aa5aa978fcfaa87f783a9f67021a9d60d54a98be660a905a175a8e734cca8d96c9fa8d6cd90a86dd56ea8548472a84ebb61a84ab352a81003a9a7ed7bd2a7da75f8a7ce04eda7719b53a7071711a5c2d25ca558aed5a4de6135a4c17f07a41d5243a3f32028a3c982aca38cbafea3355288a2786c58a24bc2e4a23b4022a17b578aa14b09dfa1407397a10eab4da0e5058fa0adb485a0a83b2fa0855c15a07e908ba0328c8e9ef3cb649e7dc63d9e536a2e9e504b659e14fbe79dd854229d303f7a9d257de49d132ce19d07d001
  | 5, 10 => 0xc0584e7abfb188b1bf7e278ebf774b66bf72262fbf5d2126bf580e15befa2eecbe72e73fbe6f36bdbe3ba0edbe2b93a6bd9695e1bcc6d318bc66ab47bc4f8156bc4eef5ebc0002f3bbd2d941bb8392bdbb7c1031bb68ee9ebb635537bb2112ebbaf7f4bdbaf1aeb4badef6bfba7bf324ba7b8286ba2aaf79b9a0f814b99014ceb8fc4184b7f4dcf3b7d063b9b7caa2e2b788a426b67db366b62a6f14b552fe78b34ff0b9b314a24ab30c1f4fb2f1ac83b2f0f91cb286d6e2b28115bcb278ffbcb1f41daab17c0a25b0b68054b02938d5afe85d1eafb89dc3af500badaf47845faeb3bf95aeae6a9dae99bc42ae15097dadddb74cadcc52bdadb10c8cada80679
  | 5, 11 => 0xd01a3840d0110a60cffef4ddcfdc3966cfc10520cf94641ccf4eb536cf2cc568cf2a7251cebb7106ceb4ce25ce9bf037ce73c672ce4c1dfcce228d3dcdfde975cd019381cce28939ccdea41fcc902fabcc5543a3cc242c38cb8b9530cb36af6acb24d6deca3d1a8bca388df3ca0d7c29c9f8a85ac956fb7dc842c456c81ce121c8166731c7ce1594c77a9d9cc76524b5c70e5748c70ab1fbc6f40e4ec63ea91ec6364c3bc6327cf1c561b7d2c50eb80fc4984876c45106bcc3f828f4c3a228f6c397bacbc3819160c3158424c2e4b4a8c260121ec223ad73c1e7b20ac1cf0c80c1c6d95ec17de911c131cca6c10e0635c0e5194bc0e147c6c0dab4b0c05aec34
  | 5, 12 => 0xe10c7052e0ca4087e0992630e012cc1cdfffee83df7daeeedf303d6adf1b67afdf034077dec2f615de9fb15cde53bc1ede4aabd2ddfb9bfedd93ebbddcb0cd0edbf18ceddb8e88ffdad3ba59dad13e58da9df9f5da3218ebd9eb4a23d9b34793d972030cd9367085d8f5823fd8c458cbd853367fd80b27c4d7d1066ad7a09b3dd7996a11d78f07aed769ce4bd75620f5d74dad94d729e574d71a21bad6d96decd6aead87d67ffbbfd6619bd6d6140525d5d5760ed59e1844d56a08b5d5531961d52e738dd4be30cdd452e7afd410e8f3d358447bd3425bb1d3246a6ad319c920d2d7a65cd2bad0b0d29ac4acd21538e2d10eb413d0efad07d09553e9d0672b3b
  | 5, 13 => 0xf2783b18f2477bf1f1ea8038f1dc9dd6f1377f62f0e7b7d1f0a981def08884d7f053c569f0143656f004e79cef732c08ef2399beeef13263eebddfb0ee131d05ed433ec3ed1970afecf6c7a3ec56cb0bec558534ec40886febe5cc09ebb50a35ebaa07f0eb9a2cbbeb492838eb3d12f2eb3bf27aeaad1927ea875915ea3ef17bea3aaf96ea28c8b7e824d825e81f78bce7be52f1e727e803e71888b1e7142148e6b02402e6a4be56e5d4fa1ee5cda93ee5c0a377e5a812dee56c5befe524a7eee515bce8e50c44c0e4560c34e44698f0e412f099e3d5d57be29673b9e29248f7e267be09e2337382e231fdcde22fe0ffe1fd4f8ae1e5a43fe1528627e1312348
  | 5, 14 => 0xffcf17a1ffce331aff80c455ff6d2dcaff4f6aafff3a8b08ff047324fede38f7fec094d7fe1212b4fdeca9befddaf408fdcadb2ffda536b4fda3eec3fd2dd977fd0543ecfcf1bc5dfcbe428afc778228fc5c3e8ffbb5a017fba00547fb7a6d5afb5db97dfb27d5f8fa6855d8fa446047fa03f016f9d8ca7af9a4bd1cf8f2e134f87a18f0f8599a07f7da17f5f760ba06f6fc6c4af65f5d8ff63b8c60f5ec972cf5b79d0ef5b54ccff5a671b1f53e6d23f4bebbc3f4ac6037f4594b37f390a8d0f371891ff3665cabf3469b09f336f254f321fc7af2f2f485f2f2dc26f2d14806f2b84310f2a412c0f29c61d0
  | 6, 0 => 0x4828fb1045dd3cc045a31c5043ae6800431f85c0425e619041fddb2041ed5b40413f7350413870c040f9ee504031eb703b9e4ca03b633bb038203d6035219890351e03c033d4fa70337e1d2032c26c1031c72af030777190300d05102e750dd02d84a3202a19a7b029909dc028e06ff0276de4e0270f0a70268e32c0267b9c802620266025e5084025da04a0243a4f0023a8346021bc78501fd356401dbd5b801d1a7a201cfc98501b369de01b052b501a116e3019454f0015e878b01339fc101050fb400e586bc00d2cec200bd3fd8009da5a00093ebd80090db7b008473600083fc0b0081e951007f68e700668cc100581e200044de7a001a779b00094a57
  | 6, 1 => 0xb0e6bfb0ad103d70aaa7d3a0aa36c230a857b820a642bcd0a1f10470a01bf0109faf7ec09ef4643095cae8a094735c209447f5109308a8508fec1b208df58de08d010fd08c24c0a08ad806d0892d6c1088fc13e0885999c087600ac08567b68084de90c0846951a0838a80e08087ee207e8fdfb07e2bed007adc87707ad452907a27fec07a0428d07777566076544d30758be920742397b073d06f2072c6d1f07192a680712e10a06fc084b06ac1f1606aa83e806a0f18c06859ddc066cedf806598973060fc5cf05d132ca05bb55000591e87b0589875c056fec0805562639052908da050a1fca04e74cd204d91b3504cccd1b04b3954304acf97404a2b7d3
  | 6, 2 => 0x11821213117c6c9f116e9b1b11647fb0114ef429112cf0ca10db8f9d10ca00bc10c2d2d710b445041094c6c3108d6dfb107ccc2b1065cf83105df8b2105be58b105a28f110583fa81045747f103642c11012bd590fd3a0d30f78671a0f7157fb0f40c0270f3e842d0f25e6780f1d4f220eecf1720e7a64700e7799c10e62efad0e38b01a0e35ce700dff27980df702e70ddc65850dd920b80dbb73ee0d9dc8b90d8980780d5989820d4d0ee80d3b0df90d2b58b30d024bcf0cfb57fe0ce0e7820cb26ec30ca154640ca006b50c8aade10c80e6530c1b642b0bf5a1cd0bed97cd0be3ffc30bca147b0b9658c30b8506bb0b845d9d0b3908650b3716a10b1d022d
  | 6, 3 => 0x169a44a5169999f61696b941168926e316827204167eee72167e16f316764e001669472d1642b0ca1631d049160dc9d8160ce56915f978b815f236eb15e7266115ca650815c7d8c515c5d28e159fa24f1589fe211584d33a15745438156585c3150fef9b15056b7a1501900414d9ca7014b67c2e1492531c147ca2171478c2a5146d490c1456a98c144353ac143d2eea1438da831438b5ce13ef796e13d56c2a13c0c3be139bfebd137f9474137b0452135cfbc6135ab4b51357029e133c75d613299aa31318cc4c12f1aae212ef76b612a3ef3a12a2e18d128f11a5128e153d128d22c3128c73671257206612529928123aa32011e323be119239ac11912a05
  | 6, 4 => 0x1cf063641cb981321cabdc391c7200081c67ad571c378d041c1b380d1c1389a81c0b28a71bc500281b4b35f61b3c56f91b24770d1b17d4d31afc83201ae79fb71ade1e521ad222e91ac90d1a1ab036231a92d3ad1a7543dd1a6cedbe1a6b01df1a3bbaf119df2ad019acaa811980755219801457195fc4ba195ba19d1939724f1903006a18f94c8318f7901a18cdf4fa18c8c42018c129ba18a57000187fb8e41853cbba184038d5183054c517f3474717dddf4a17db0aa217c72afb17bf4d4c17b577ad17a4fc3a178dd16617879146177036be1768039c1766b2a61756038a17442904173cd59b173201d6172c9edc1720da6816d2f6e416c82cb916b44192
  | 6, 5 => 0x227d7602226868472260cf322251ff68224712a0223159e92226ea7e221dc49d221d328f22094a8b220256a921f09a2a21d9f9f721ad412121a7020a217c9061217840c0215bed4a213cb14c20f75b5a20ee334f20ccd70c20bed2b1209e212c209c3c3d20422997203b1ed72038b5822028733520232cb22012dee12001fb171ffca32d1ff5872e1ff3d2c91fe3546a1fddb2491fc1d7dc1fa9db7a1f92d0461f84781b1f64287e1f596a511f5043851f1208151f0e6f301f01a0ae1ef4fbe41ee2fa5f1ee20ad31eac8e6b1ea40c521e85cffa1e61c7a21e5f21ae1e19118e1dc4d07f1d7f3d131d6f3fd21d5b138f1d5867f21d2f53de1d285a801d25ea6d
  | 6, 6 => 0x2944d2ec293ab3902938c7a72907d33d28f4befc28df5ed828b2c6c8289db7bc287de69a28752437286fd645282c00da27df745227d8e64d27b20afd279666152747b56f273d8d5f2710a2c326e2198d26b7adad269c47762695f22126866330266c06c0265b3ab1264d853d262c23dc25be15cd25b8c282259424f525826ef325449d5a2535c53a252af4cc250324b124ca8ed4247d35e9243361de242390d3241148c523c5ab5523c3623923b8b18123b3cb3f2392f8542391042423844d182375690e23714564236fe3412366896d23657fba235f77532335a38b233463e32332c8b5232a4e31230b0c4822ff1e5d22ed074d22e474b722a8c3ab22a1a2a3
  | 6, 7 => 0x306914e63058c0653022c05f2f7c77152f53ef9a2f40bbe82f3f17542f08af502ef354fa2ef30acf2eedf6b22ed712c62e82d8542e672da42e61a2d32e5d7cbc2e5ce8c32e4ecb8a2e34c3e22e1e3c662e19b17d2e15aeb62df5eb342dd3b0c72da6a7942d80fbe62d7c113b2d5acd8c2d2b7e292d1d0b902d15b2c82d0007422ce1e39a2c9338ff2c6fcbe02c51f9f32c4d99d02c4ad57d2c3046c52c224c902c1706cb2bce28e12bc607db2bb3e5852ba593ef2b8e800e2b8acdb12b75363f2b31ab5e2b2d316e2b0586a02affde8e2ae09e972accadba2abb43152aa7d91c2a5e4fbe2a278cf72a25a1182a10d2a929e98c4a29b13d062988b0dc29789fa1
  | 6, 8 => 0x36a75b3736a6617a369da750369cb8c63658045a3626a5f935c9ccf035bdf35535bd60913571c985355c5a49355a3f8f354c7f0a353ea5f834c87da234bcb3e034a705f6349cce1f349b06483460a2d1345da9233459a9a4344a042034477e9434439272343038db33e45b1233b14036338db16c337434283334e2be333277b333292e0733201ef3331d4d4f331a168c3314b06032b211fe329f65ea3297cfab3293e08832931cd83282cf7e32631be532387bf4321213ce31fe0d0531f93b9e31f24ee231f109a731edca9031e189b73198182a3146f4573144511730fbee6230f51e9230d3dabe30cf848730cbe07c30beefb930ab91a4309c702a3093d183
  | 6, 9 => 0x3ce31c9c3cde31853cc863823cb35d1c3c9b23ae3c998df33c87552c3c56390a3c144d0b3beae5fe3bc7d2223b97efe33b819cd73b63a42e3b55d38f3b53c7a33b4da7f03b0d862d3ae911df3ae7d0a73adb22ed3ad0183e3a947d8d3a3ec4f93a3e870d3a0e5f753a0d2d5f39ff621139f1ce6839efcfc439e56b5339d9a1ff39d94ba63976ffb93963151438ca7f2e38ca476838c792da38b6694e38b1bbdf3882791f387ed2f33878d7be38570d993842c449381b1671380a297437f3088337f06d1137d8292037bdf5e537866f11377ad4573768b0a43751054e37334e0e372ec033372947ae370d76eb36fb740936f346ac36ed345c36c3ffbe36b918a3
  | 6, 10 => 0x44bc1bd7447fdc734478554b443bb0dd4428c14844011c5c43f7ab1843dce3b743ce69ec43a0fb97439e8cbd4398e7904397fdec42decf6042cf4f9942b5e2d442afd54342a671fb42a2eb3c42976a31429342244250872e4209a8fe41f6af7241e3038341cce22741ca8402415e26f64158260c41570b544152d3a1412f844f411f391140e4399240e243d540bc2a0240bba6ab40afac2a40998d92408e5c54407f8b3240313f6d3fc95b313fbde8583f8917d63f72ef1b3f6dc2573f658c073f4d2ac13f2cff073f1598ec3ecf576d3e5889e93e56970f3e3495853e2197f13e1787fc3d9d43143d39efc83d36f8e03d192f863d0964093d07449d3cee7531
  | 6, 11 => 0x4b31b3d74b1d9a554b0e66dc4affe19c4aef72714aeb92464ae52d904ad83fdc4a9d18b04a5bf5944a3793cc4a1d127b49d4a19249c1438749b6fa1649b2ce5d49aa6efd497b2539496c533b490a157348ee458948ee2f9648dc2ce348d7016f48c1a7a948becf0948aa915d48a490d048a13a19488c79da48710887486f10964864be7f48554a58481f670d47faf9c947e8a62f47d145eb47abf32c479bd6974768e364476781d1476695b3475fb523475281cd472f1f1d46e95f6c46c276fb46ade5e5469df156469a7725466710ac4661748a4656d15945e940e345b4eab545846c294572d42b455665ca450ccd3d45071e4344fc023744ea626c44d3bb31
  | 6, 12 => 0x5076c93b5055be17503c2a78502fe964500d02ee4fe6b6ea4fcc27374fc110ab4fb23f894fa8ae874fa863c04fa780704fa25b594f9c67dc4f98c6144f845e224f73099e4f6cd6a04f5a5bb44f4d4ca74f4337e44f3fb9f84f2ad7144f11bffa4f05ade74ef65b8d4ef52f784eebbbf74ed1996f4e93893b4e7817e84e42eec64e2f67324def34be4de972574de7ae424dd7c0d44dd43a164d9404604d8f04614d8e467d4d6d785c4d5425494d4ed8184d20dc184d093abf4d0801414cf91bfc4cf454444ce105324ccff76b4cc1e3d64c9ea8014c55b9164c303a074c18075c4be611734bc75c214b86fea84b6a24814b61e6314b3d496e4b3cfb964b35336e
  | 6, 13 => 0x55bae04655b48776558c170f557ba261555596c05545d1d3550abdec54f46aca54d6aa0e54d31b0054ba759954b5fefb54a15171549a0f155485cacc546fa0ed546e32485451683c5448f6175439d29a54373690542a1e7a5415a57f53da739953d9e84553d94a1b53bea83e53b4286f539b2a71536a6b1b5346aa805331882d5326827b5324fd93530a89f452f0d9d752e5fe1d52e012ef52d83cd952c6bb2f52c2bfe952aeeac652a66e2a529fba645295d8ff5247eb045229070d5205b3f851e7ed3f51d9883e51c8501851b4e80b518c98525170c534515c790d5147d57b50f3d63550f19bae50ef708950d2440450c3a06450a658f4509ce30e50924c3e
  | 6, 14 => 0x5bf149865be77e025b8cab0a5b4934de5b419de15b1c856a5b0f21b05b0b15e75b04dd045ae49c8c5abdb0d15a9fccc95a7fbe6f5a7a76f25a73293c5a57b7e95a4832ac5a454fdb5a2cdf7c59ddaddf598f40cb5979cd845963140c595284615948ee2a5948d5da592e0344592bda1e592a4fe15918e547591381dd5890fe3358732acb585a52f15841c127581293d2581235c857d2d9175799dad357981f09578abe425782090f57701574576df88e5766447b575ee090574635625722f9d856d28a0656bf066156b8adc2569dbf215694a49256934c7f5672e7af5652c9935651e0445628344f56243986561c13c3560edccf560e10b755dec67755d024dc
  | 6, 15 => 0x6371a439636fae2e6361f6766354f8426344cb666343286f62de265e62d7517862ab791062aab4a06269df1162697a5462345cb86216db6261e2781061acde476194c294618f6310616fc91361660ce4615ffae861313ef860fe384b60e511ce60dfba3a60815a0f605f4d416023d3335ff654bb5ff46bb55fce5da45fc9a70c5fbd69ea5fba2c345fb4ab965f9c3d365f83559f5f686caa5f634dc05f5397a85f3efd5b5f13fdbd5ef43d4f5ebaf0fb5ea14a4e5e4e28745e32b7215e23e5ff5e1deb845df0df425de3bd895de3b7625dc0b3195d513a285d0ada5e5d06d9565ce914c55c923a985c6940c95c4305a55c22b63d5c1ce2e75c1c8a2d5c1890c6
  | 6, 16 => 0x68b08533684f997568169b106814ae6b6814245668134ca468104b056806c50167e171ee67e1041767bd829367b50d9167ab0e37679aee0e6796aba9674c24b8672d8789671e27a76704624e66efc2f466d0fe6c66bf5f40669194e7664c1a9c6632b3ca662d86e86628f90d65e581fb65d63a9a65c3b99765ae72dd65acf12965ab14d865a6801c6584949b658328706581a161657d22846564cbee655bf82a654c635d65489c24654896c865342028652973c36518378f650d81cb64e4416864dfbe9564db10e764cf1649649790ec648dba396486675a64678459645d5c89645c31c9643bdc2a643b9bd864271f21641b4c3b6403955063a95cdc63767e4c
  | 6, 17 => 0x6defeb646dee67e16dc875d86dc4ff846db828076d69410b6d4c658e6d327b946d07e3fc6cff0e086cfd091c6cdfbea06cba84516cb350c06c74f7aa6c73f9c46c6352d66c4d68bd6c138ede6bf6acb06bec80e66be9a1e56be2a0816bdd55766bda00cd6b748c796b56f85e6b564fc86b536b336b3c3e996b324e146b31090a6b00f3086afdb1186aed17256addc8c76aa59c146a9ec9ab6a96e4656a937e0a6a81d0996a7be9356a7784b66a77798b6a35162b6a2cb86969e439ed69c853e669af61e969ad9a01699eb8cf699d92546960d00a695fe4d2695f93d3692d3cc6692ce4c46903275168ffa66568f336c768d60ea468d3848068bc4c5e68bb288f
  | 6, 18 => 0x756a9f57755bad64750a9f4875033b5d74f16fde74d3254174b5ebe974a71ac7749da26373f63b11737be103736e90817362fa857358a8ea734368da73396e1b72e4e7ad72c8d30972a45890729c434e7298c597727e8ec5726fd7fa7261234f726053e4722597be7206a3bd71d8ab0471c4d2a971b691eb71b01bae715b5fcd71571922713604d370daecb170be493a7098afc67094df4c707d2cc370778bd6705b80cb704b9525701b844b701275936ffbabf06ff14cbb6fde726c6fc4e85e6fbb97076fac26086f8047b06f772fdc6f4b82346f1821116f104bad6f0136706f0038e16eab58dc6ea524106e75901b6e6c5dd66e67fb316e3fd4996e3690cf
  | 6, 19 => 0x7ae098ff7ad66d417ace48c97abafbee7ab508717a9cfeb77a52c6e97a3af9eb7a33a75f7a3223ef7a2ddffc7a0d9b9679fd4a7279dcfad579da817f79c8215079baccb27995a4537981b3dc79715e36792eadd8791436eb78ed8fab78eaae9c78c8c11178b22226788e6d497875334a7848c61c781c712677e3398a77d54c2a77d13a4977caea3e77c9e2ae77c6b1fc77c3aa1377c33c6177b8fdbf77b77db777a4ca3777a45029776215b8775fc391773177ad7730f7cf7713dfa776ed538b76dffcb676bfe6e576921639766634a876611b70765f32717630bdc076178598760d33a87601fb9d75f1962675e3984675d6bc9675c5bc7375bb660f758349f8
  | 6, 20 => 0x80dfe25880d625bd80c5681980bf5fb280b08e90809fa5f5808bda1d8088678d8082700e8050d530804b21bb802683fb7fd69ac67fb94ed37fb6138e7f960c2f7f86d2dd7f8405237f4ff6f17f33bddd7f26fb997eff31c87ec66b487ec0d3d37e8958137e7923e47e7129a27e5c28fa7e4c1a387e42c1317e26fd0f7e1498327dfe098b7de4a6ad7dd1f09a7dd0ce477dce46727dc4c1257d92c6597d9040ca7d36d36a7d24f7ed7d2293997d08a3037cef36237ce4607a7c882c217c696c817c52b4d77c499e3b7c34eebd7c2482037c1be95c7c0c76ca7c0231e97beb928d7bd557067bb4f0b37b968ad77b78f9ed7b77141a7b4643357b2961077b10ef01
  | 6, 21 => 0x861b183485f987dc85e4d3c685d58be585c92b7c85b2fb5585add12885a6dfa285a0a7a9859c4fc985972e5d8589e3818587a68e8560d341855bc94d853821a185266f5f85201d7d85164c9d84f622e584eb2ff984d4a58184bd147584a4658f84941dc1848e1e57847c4d188474fd3c846abfbb844201ec842b52f38427d922841c41da83f54e9183ea810e83da7b5d83d798bb83cd53da83cbef1f83afcc39839bcb6a83441bde833ea17782e5648582c4b65282b5cbb582b1dc9882b13dda828324928268435b8256b78f81f8d22381f7e2f181e036f781b0b02f81aece2d8193a21c818f83b581831c85817f873f815322e281211dc38115ff0681029ce3
  | 6, 22 => 0x8bbcd1228bbae0788b8670258b7d14a98b772e2c8b68fce28b5515138b0dc3298b0d9f6e8af03ffe8acaaaa68a90f3578a796fd98a71e7b58a579df08a480fa58a2c9e528a271f018a0d662289e2b31789bed45189b7e9ab899b077d898adeee89867d52893d39098921a23c891bfa5f88fb1cb588ec4b9388d06a0888a54dd5888d19cd8884cad288659a43884b63138847cad288176d2287bb583487b2772887a82b5187a215718799548b878245b7876c3f838764f81d87613c028760bb5d875c9fc48759805b8756ab2f8751f4ce87516d7e87406f7b871a62ca87085e3a86ee53f286bd123586b25e3c867edf058654e000863c4b938638c832862f5c95
  | 6, 23 => 0x912be68e90f4a3c290ea187990dff35d90cb81ea90a79bbb90a217fc90583bbe90571a8c90539ba6902881f29008da1490057e1c8f70c4738f646af98f5b1dec8f5a75df8f561fcd8f2c0d788f124cd18f0b83e88ef934e88ef4e0b88eee96fb8ee7445a8ebfe1518e8b1bd58e74c8688e57bab28e546f118e24b6c48e03bf888dfb79fb8db529bc8d97146f8d827fa68d80a59a8d7d9de38d6ff02a8d67aa9a8d38df1c8d1838418d09671f8d01e21b8cf752f28ce7b9ed8cc170658c8869a88c7da8028c6e553a8c6bdf208c6730c38c66b7398c522fb68c4b73028c46f0ff8c23fb828c22ca0a8c0e5b228c0d23dd8bf354c18bf26c5a8be34d9f8bcca44d
  | 6, 24 => 0x974135d997393e35973574c89728d2d0971f9756970ee74596f89760969ade589682e3a2967d50c8962ced2c9629fe6695f5585f95f2c4f695e9fbce95c4b03395aaf9f295a0b511958a8d7f9569885d956870619562b9fe9545b3bd954033c79533171e952d84f89526b55495256e2895177d1594e8850394e29013949861fc945f04c8945ed843944c28d993957d8f938889679387f31393733b59936636a1936618de93566aa39339a2d7932fb4ad92f17c7d92e3794a92d7263192cfdff092c0c2d992ac676992aa261492a39b09926bdd13923b4d439211fbaf91e3f23191d02bb99193c3f3918b802a916aa19a91696d66915b51159142a9d2913376dd
  | 6, 25 => 0x9d96a4529d7d37fe9d704a089d6fc8f59d6a72479d5ddd8e9d4932ce9d204a039d07d0019d03f6a79ce8810a9cd814c89ccb56669c64f7779c63a1369c4fe18a9c3e1d799bfdc6b89bb415229b947de49b7a383c9b74acb79b718e509b5960639b47ae3f9b349b979b0babae9b0878569aafbc649a91fdfd9a77895a9a6f9d909a63eb419a6137be9a5de2da9a5088a29a2c86ee9a11fa2699ee509c99e7ba2f99e1cf8c999031059979738a9970388c996f2f4d9941429c993d5a91992f0a049890db6c98636bbf98594b84983fbab09838bfd6982d01cf980facca97eb23e5979dde0e979c8cb3979933ce97972465978fe3ee97707cc7974fb823974f65e9
  | 6, 26 => 0xa22be5fda22b9cf5a209da88a2035ab6a1d009bca1c8336ca1c2be33a1ba02d0a19e916aa188d53da163f164a14033bda138dcc6a137312ea1226c62a1216c85a116c3ada10fb441a109bfc6a0ebf3a6a0c89a53a0c0e1c5a0b35caaa0a730b5a07ed1f3a060c86ba055e729a05598a7a055767aa03b1e73a01e3c459fec45a09fcba0f19fc6456d9fa71d8b9f90bdbe9f8abb5c9f5d440c9f550afc9f4c8d889f325f7c9f28829d9f1ada149f15bd259ef3cb649eccec0a9eb9419e9eb5cfe19eaceaa39e94d19c9e7a808a9e687bc49e5296ee9e45bb0e9e3795649e1c12619e14409d9e1259eb9df50a849de4668c9de1739e9de085149ddbf9879dae2f3b
  | 6, 27 => 0xa791a954a7876473a76714d6a742aeaba7402b2ea72b1c00a720c412a7071711a6fe2c77a6f02346a6d91a4fa6cf7934a6c7076da6b33699a6a66fd7a69dbdd1a695aaefa6855d90a6821a40a659fc6ba6402e78a6386e20a61b61cba60e9a5ba5f45598a5f1f7dda5e78c65a5e73452a5cab584a5c4e61ca5a348c3a5894032a57861d3a55b544aa54cc840a52d92a2a51cb025a4d755d0a4c91966a49d2f4ca490e4fca46cdf88a417552aa405b46ea3e8bc7da3d3b762a3cb217aa3a2a797a35f9fd5a3501cc8a34e9104a34c049aa343322fa32eb24ca2f7c798a2eb1af9a2d337a6a2a14d37a2845312a2822732a25fbebfa25f8e54a24a1842a23b4720
  | 6, 28 => 0xae2d2bbaae208999ae064349ade5756fadde4373add15b64add09876adbea456ada9b0a7ada1eb12ad84b975ad5e3b4dad468816ad0a27c7ad0896e6acf202e9acef0ba0ac9ed1a0ac7be725ac7324b9ac4aea91ac4a9aa3ac44923cac3dd80eac27b00eabf3719aaba6a522ab96558dab78ae7eab6263abab32ee62ab326613ab31f666ab2d3a89ab0c0567aad9f96aaad92bafaabbbd70aaa89683aa9e0b5faa86f9c9aa4d5ccaaa0b27dba9f65c2ca9f38682a9e6b78aa9c271cda9a1f8a8a95b7d2da93f0c6fa9348e2ea927c778a90b9588a8f5715da8e2691aa8e18891a8c1ce90a8bb79a0a8860ce2a84515efa81003a9a7e9ae40a7af5e17a7a350b2
  | 6, 29 => 0xb51561aeb5058be7b4fdb552b4f3c0b6b4d3b8d7b4a5707ab47a33c7b4568036b4124c57b3fbcdbdb3f2af44b3d2d00eb3ce4233b38e569bb382f045b32c20e1b3057632b2f9fbd7b2e55436b2d771ebb2b2d4fab272409bb252332ab24e74b2b1acf4cfb19242abb18b9d34b184f7d2b17d5d6cb16fdd3fb13bb3ffb11cdeb2b1143695b1072594b0ee3b4bb0b208f8b0afbbb6b08cf081b08a62bfb0819fafb07b80feb075012cb0651da6b050c236b04949e8b043c4f8b03a8612b02599dbb01037e0b00776ebaff03073afdeaf70afc73476afa195d5af5121a9af455a95af379a10af35fc04aeffabe2aee7049faeae6a9daeaa6201ae95b96eae5fdf1d
  | 6, 30 => 0xbb3aff1fbb1e73e5bb1d02e4bb0ab1c1baf6df54baed8d9bbae1668cbacdffdbbaa25242ba9c55cfba9a9eb8ba806fdfba731674ba6e333cba6335bcba5e10acba419902ba07fc03b9f80dc2b9e99bd0b9e5d7d3b9cd3d68b9cb3344b9ae9075b9829e9cb9740067b91a9c7eb90c68b8b90ac49ab8f060e6b8db4a5eb8d98466b8b723fbb8b6a6f7b8a0601eb8749894b84ea269b8391510b81ce57ab81be427b7ed4b8fb7d870d8b7caa2e2b7c36885b7bdb280b7ba9589b788a426b773b5b2b74203acb7061930b6d8cd6fb6915068b678cda6b635868cb6149ba4b6043ba0b601b857b5f30d59b5ac9716b587f407b579ca5cb56b2277b533010cb51e363c
  | 6, 31 => 0xc2856a2fc26fd132c26d7433c26051b8c25d03a1c215c942c20278d9c19b8437c183ea12c14dc08dc1212a29c10baab8c107c997c107291bc0f2d3edc0d30d19c0cf7cf1c0a29196c075be13c059f9f1c03e0ebdc013db1cc009e08fc0059d0ac003e921bfd4ca81bfd040cabfaf4699bf17dff2bf176e63bf0941aabef7e71bbec5d55dbe934fb4be5058a7be4b8b82be4b7f02be43ef97be3199f3bde7287ebdd718cdbd9f050dbd83bb92bd686013bd5fe011bd522f4bbd50df20bd336f56bd1e8435bcbad3a3bcb92f7fbc42098bbc3cdc1ebc16e74ebc0d4457bc094b10bbfe41e7bbf9cb49bbf3e96cbbe8817ebb9e01f2bb9df1ffbb51b41dbb46a5b1
  | 6, 32 => 0xc861adecc857506ec83b68bac813e1c4c7f3b449c7f0881dc7af3e81c7a76919c7838ac0c74f99d1c7491233c71c2625c719b06ec709aed7c6feb5c6c6f8458ac6e0ea3bc6c34accc6afe9e5c6a71a0ec6936ca8c692d8d1c61cadcac60715a0c606effbc5ebaa19c5de9c79c5de68a4c5cdcdd5c5cbebe2c59c8622c5938cacc591f4c2c576836fc567b24dc54edd83c525c1b0c52444d2c51487c6c4f8b4ddc4d91c6cc4cb4fdac4bce472c4600bdec4573584c444b9b7c438e28cc405a571c3eeda54c3dcc8edc3d57869c396df4cc396b020c38a6b81c388e16cc386462ec34afc7cc341454ac33b7b66c300f68ac2e24138c2d4eaadc2a6c748c290f99b
  | 6, 33 => 0xcefad4becef4e31acedeba5cceb4ce25cea0ddaece9abd74ce7d85b8ce496112ce2d2e4bce05a239cdfd96b0cdbf8c0bcd7c4423cd715336cd6cc55bcd5739facd4d26edcd380d04cd1ac15ccd19dcd5cd03c5cbccd6a789cc9b146acc77ec76cc679555cc5fb16fcc3a7a0ecbd6fda2cbd18687cbd0e412cbcd9f62cb76f57ecb6d6a53cb54035dcb521ba7cb47619ecb386321cb36af6acb31c3ebcb269dc3cb112c55caf4afa6cae4ca38cac03323cabdc185cabd5f0acaae8294caadec29ca4e11cdca4b97b1ca3d6618ca118b63c9ef455ec9dda500c9d7e03fc9a144ebc9723bc0c90bced1c8ff8727c8ff4eb1c8f9af64c8f46d55c8e55ee7c8d6c0e0
  | 6, 34 => 0xd3c3ff33d3988779d3976826d3218eabd32121c4d308298fd301a9bdd3011eefd2ed4bbbd2ce36d3d2bb95c3d2b9bc7bd2a19f05d29e8be5d29ce071d295d5b1d28779c3d25e0e47d2534c70d234dbe3d229e40ed227e44cd201972cd1d895e8d1d09c19d1c2bfe3d1a5d412d1a36cc6d1926dd6d18fb7f8d18e0e53d17c0583d179b597d1729d00d170c263d1678902d1348cf6d123383dd0fec72ed0ef8261d0c47455d09553e9d08b30cbd0747275d069b8bfd046bf35d01750ced0169b68d0147dcfcfeff665cfdba4b7cfd43243cf8a0909cf85801dcf79dc92cf57f0a4cf56a7e6cf503e2ecf468f73cf412155cf333b43cf2cc568cf257720cf14380c
  | 6, 35 => 0xda447ca2d9b34793d99b76ead9984439d957c808d9392a2ed907e69cd8f6c28dd8f0a8fbd8c36488d8af0c8ed8997d34d88dc970d84718c9d833f3e3d8323b7ed8220052d801cf71d7efd9ecd7ecf578d7d1066ad7b1e63cd7b0afd5d7a547b1d794942dd7867616d7806947d778a424d775e161d775d268d75d32d1d75cce08d750a20ed75043d5d74050a3d7223ebad703061dd6f7dcf9d6eb7a89d6e942bbd6c33523d6aead87d694bbb3d6871de9d62dfe99d61aff2cd5c70b38d5c14047d5becfc7d5b2fa9ed5abc77fd59a6537d592f6fdd581b7a4d5620d4dd5377d0bd4cd5e99d46c1991d452e7afd447011ad40bd0c3d3fd5b99d3fa2926d3ca4879
  | 6, 36 => 0xe1091038e0fbb3c9e077b685e047c9dbe0315bf9e025fc97e017178ce0112639e0055f76e0015e6edff2b898dfb2d70adf7dd139df7d60e7df63f66cdf580298df5374bddf332520df0a453fdef4973ade852e0fde711e67de4c9931de2b48bdde279771de15b8ecde10776fde0a3a45ddf8d860ddb835e9dd7c1569dd7a362cdd2e1100dd276494dcde9eaedcc343c3dcb2ea35dc9f79b2dc94a494dc8c2deedc711ea0dc68c8a8dc509933dc4707abdc404a56dc3b3906dc331ca6dc078996dbd5f4c0db8c67d2db8b834bdb4f75d6db0cbae0db0ba4e8db087b98dad89d74daa2021eda86b7b4da85435ada7cb18ada7b5f73da5ffdb5da5e0d86da45ffc3
  | 6, 37 => 0xe68f825fe689cb6ce6742d63e66d6b0ae66b4418e669717ee65b3ebbe64a2fcde632b7aee5dda909e5d8ff68e5d24af5e5c42ea4e5c296c6e5bf5f27e59f5a16e59f57d4e598f35be5976cd4e56fa7d1e546899ce542f610e524a7eee513c088e50bb6ebe507d126e4fa1cc4e4c5bc9de4aa6efee45f1a38e458294fe4273571e3ac060ce38f44f4e360b4e7e3337c46e33301d0e32e73f5e3120e08e2f94ad3e29091b2e28233c5e27d7739e2732dc8e25fbd7fe257233ae254bb4fe21c3aa4e2044deee1fe0030e1f565bfe1e09a37e1dc4a37e1bf96cce1ab8acce1933521e190c29ee16d968be150b729e148ad8ce131b75ce12d3c39e12b4448e11ef245
  | 6, 38 => 0xec5a18ebec48cb62ec44750fec1fc9b0ebedbbdfebeb0434ebc54422ebc34147ebb7a311eb91e2ffeb735b7feb70c905eb6d7619eb60b92eeb5a66e5eb492838eb44d4bdeb418217eb15121beb112028eb0b780feaead4afead1dc8ceacc4eb5eaca97baeaa23a4dea87845bea715d8cea58f01aea1a9ceeea18acbfea0a409dea04092de9ffccc4e9fbbe01e9eff5dce95de10ae958e648e957ad7ee945fffbe942ff9ae93baf3fe9240345e90ef0dde908ee1ce907c449e8f85e2ae8ee5800e8e2d05ee8d1228fe8ac5fd4e83b3bdfe7f5d1c8e7dc16d3e7d1d014e7ae69cce7ad1222e747521de718e391e6dc491ce6d02c2ee6b34bcce6ae5d5de6a3e1f4
  | 6, 39 => 0xf18fefa8f16f0b5cf16c68b5f1513270f1385405f123be55f118a607f0fdf4d9f0fbb5f9f0f24b23f0e87b55f0e5c91bf0e30667f0defd91f0ded3cbf0c74a18f0bf849cf0878f2af07cd72df053c569f02f1c02f01b7901f0026914efeea7d8efeca372efe91a23efd04255efcc3f19efbc91e9ef9e407fef9cf205ef94a6a2ef924ed6ef8cbbaeef492c0bef43da90ef324156ef0e13f6eeef2fb9eee9dea1eee96a41eed05fdfeeb5bc8fee862914ee65d977ee5e2f18ee484ac1ee2db70dee086729edfae1cdedb37799ed98ac4eed7399e7ed5ee482ed3b2b25ed35d9c7ed1ce0b4ecfd8e95ecf0a546ece57c22ece3ed54ecbb064bec993de7ec604ec8
  | 6, 40 => 0xf74518e8f719df12f7142d35f6f17fddf6d32e34f6849336f680b3c4f65f5d8ff6561caff633852ff629cceaf62410b7f61e1f9cf61a6ac5f609a54af5d240b5f5d055faf5bdb49af59df86ff582fd0ff573c287f55a79e4f542b245f5392904f5170febf50128d5f496cb4af48d1ed8f486283cf4587fbff43b6ab1f428106bf4170662f3ff4591f3e1d4aaf3dafe7ff3d6d62ef3cf0c1ef3b62625f3b1c22ef38dfe05f38cd58bf38566fef382c502f347386df32330cff3009d70f2ef1263f2ecd598f2e9132ef2e0340cf2d60a2cf29c61d0f296c63cf26e628cf261284cf22bff2af20eb813f208b645f1ea8038f1d70920f1ba14d8f1a0e09df1963a35
  | 6, 41 => 0xfdc28486fdb58106fda536b4fd996371fd47ac96fd369144fd34b6c1fd2dc81cfd2716bcfcf7cf8afceaa3bbfce9afccfcd77fedfccb5bb4fc976024fc606629fc3b0294fc3451c9fc24eccafc23a1b0fc194883fc0b271dfbee2455fb872f22fb7326b3fb57f77cfb3bb51ffb2b683efb0411dcfaff73f6facbbf61fac1ce00faba0736fab7042cfab00132fa9a36f1fa407ab6fa2bfcc5f9c3f837f9ba6bfdf97d1e85f971c79ef945d08bf945cee0f9276cabf923d1ecf900ac01f8f2e134f8e35ce1f8e0fd1ff8ce71c0f88a61d5f86fda8ff84de8d8f83a78a0f8260a3bf81669e9f813c818f80b67fef7e8d76ff7b07101f7a79a63f794ffadf786a4aa
  | 6, 42 => 0xffef6679ffe9bb3bffbed04cff995fd2ff7b92f2ff6cf4caff63f199ff62afe9ff325239ff22a692fee8feb7fed977edfebcfa88fe94fe9dfe7c009ffe7a96ddfe5b3d21fe5a9936fe40c84dfe3526a8fe2fabe5fe2cbfc3fe26e8d5fe1b79eefe182bdcfe08e54afdff2131fdf889b6fdd0f259
  | 7, 0 => 0xe239eb20df434990d8bff020cfc97570cb26ec30c6db15d0c5108db0c1f0e000bf5a1cd0bbdcae60b8506bb0b657f9e0b1211600ad3837a0ac395b80ab417a50a4423ee0a37662809e0f9a1092efea2090f95ba08ad806d08a9cc26089f33cb086460ee084bb7c307fa652907ca88f7072cc77206fc084b06edc88306ac1f16068b880005fd5b9805c16e280580a2f7050d062a04d5ab2904b5c5ac04971f27048961b6041f65f1040f9ee503ce0a4503b9e4ca032f5274030a85b50298d1d7027df79d024753ff021bc78501fc841c01f2afb10143c5010142391700fce9f100d2cec200bf5a2e00ab104000a9b6ee009da5a000472e260028900600276699
  | 7, 1 => 0x1d5867f21d2c03951cbeb3591ca116c71c4d369a1babc2941b75ba961abf489a1ab8ea191a8c5d501a6b01df1a44c5b71a3cac251a3bbaf118fbccf418723762184038d516be2ba416a993be1660a9ab162b893615ca65081502b3ab14d5f4d614ba503714b33fef148099ea14791392145da40e143d2eea13d3d5aa13b45aae137a88fd1318f67213159a4e12718a341252c7fe12518a1a11fbf13d11f189ee11cf33d111bc967a1162bb26114ef42911228fcc110e5d161109cf3b10ba07d310a735d61095f667108d6dfb107e9cd9107d60a21073d4a3106456271012bd590f1d4f220f13f97e0eecf1720ee46b7e0ec8db060eaedc2b0e7799c10e6bec11
  | 7, 2 => 0x29999734293ab3902939234628f9ea3a28d748e828b66c2d28a752cd2844556e27f476ae27bd9fd727b687b82783a8672710a2c326e9630d26e78aef269d98d625f1c52f25d677f72597ea11255e3d8d25449d5a2527789824fc49b024de895924ca8ed42484a323246bb5092458c7552452cdc4243361de2427675d241d4e53241544ca241148c523c76841233e2fb22335a38b23068a0122e70b582284770822641004224712a021bdd8fa21bd913e21929846216e0155216351582151742e20c46e742061d50f2050636b20426ff6203d2ca4203c839220349f49201eedab2012dee11fe5ed231fd30aa21face0891f2268931e268b4a1dc4750a1d96888e
  | 7, 3 => 0x369cb8c63635668a3626a5f935ee7aef35a0434c35847f2a3542839335092c4e34ee3c5033efb1fa33cfe40333c0338b33ab47e9337bd49d33645858332af0ac33201ef3331a168c32fa1c9832f0feb8328c7aad3237c45431fb38f831e189b731d4a15631b123d5317830773155c7bc30da0ebd30cbe07c30ad9865305e65283058c065302f7f702ff722cb2f7ab1342f3f17542e7477fe2e672da42e5ce8c32dd3b0c72da2f9af2d6758192d15b2c82cec9af42c7a8afd2c224c902c100d5c2be3a8ff2b832bec2b60b1d12b5fcebb2b5a38e42b3059cf2b2bdc5c2addca162ada44522ac462452aac4f872a9081922a7002102a25a1182a0b016e29a703d0
  | 7, 4 => 0x44fe51e3445a49b8443626984421c37643839dd5437ad2c4435117054318d0d442fdbfc542d7453842cf4f99425fb3334203767241f7bc0441d1bbf641b38e97416bc30e40cf7f4240cad1fc405b27603fcbe0843faa0f863f904bf93f594dd23f3fdaf63f39a0f53f1629953f08f0b43ef8d7bc3e3740d13e325e973e1787fc3e0563833df6bcbe3d96b8da3d4cb3413c87552c3beae5fe3be403123bca0a203bb48dc83b4b41b53b2f7a493b2b78583b0c847d3ae7d0a73aca590b3ab4eac63a90ed8d3a8189a33a2c9a133907abd038f8099238ed936338a530ae3882791f3800e7bd37f376e33751054e3747a33c3728610b3726a6e336e93c0f369da750
  | 7, 5 => 0x50ce331750c8629350b4682e507949fc5076c93b505828d05040efe9503c2a78500fc61b5004196a4fed32064f161cee4eaf84f14e81372a4e2b8c134e0075444def34be4dbd02604d02db804cf333df4ce293504cd677234c7f67984c2c42b44c06b8254bc5b85b4baae61a4b4314be4b0e66dc4a7891e54a5318cb4a4c2d884a3abaf44a1f669f49f6935349f314bd49d7509b49aa6efd49a63be64926913c490ff18948f330194871088748509f2348476cbe4844a42a47fb653f47cd49bb47b89e9c479702754769b00847262b3a470a126f46e95f6c46e268c946aad186468a39f0467a579345dd3277455ae285453eb0fa45315ed0453133a945071e43
  | 7, 6 => 0x5ea5d7675e6e6bde5e4e28745e32b7215e23e5ff5e0f9ee25e099f4d5df407db5d1606c25cf912485c9d32895c64ad2c5c5f41475c5e339a5c49674a5bfab1675bde174d5b419de15b1c856a5acdc93c5ac0007d5aa1e07d5a9fccc95a57b7e95a2630c359fe078c598f40cb598009fc596a63ac595c1ae858f343c758c48c98584e7c465800af9357eef7d65795b1c456e5014556d2657456b6aa0b56a42bcf566162e9565c8c9456447cf15637f07a561c13c355e5e1475597d1b05547b9d854ebfe0954d31b0054ba75995404d90853d9c15753cb1d3b53c9293d53a382e3539eb8de52d4c1bf5283cb5c51f3fa1b51940cc75153fc53513ad29951362ac9
  | 7, 7 => 0x6efccbdb6e69b79a6e67fb316e1475e36dba8b396d508f746d2c97716c72d7106c3428a26c1b06786bdd55766bd916aa6b528ff76b51130e6b50e7f46a7a24be6a56156d6a154a566a108697698ccbd569312ed568d3848067e78b16673363ea672bcafc6645b3a5662d86e86628f90d66077b5565fdd91265ea6b2765d4c13e65cf800f65b1cc9d65440bea64de2bae648dba396424cfef6403955063f86b9f63e804d862ec02f962c48a1a62ab791062a9da606222d9da61e3275261ae995461959945613ba4616104fc9760f571d2608d6d446059882c6058469f60507374603a407f6013d73a600317915fa7d13f5f7664e15f634dc05ee98ae25ecc520e
  | 7, 8 => 0x7c4e6ee57c30160c7c12c6ab7bbdec157ba446cd7b3afd9f7b301d977b10ef017ae1cc027a3f5b7a7a3e34e079a3ccf5793b92217925775678ed8fab78e5caf778d5a2f57838102878247a4177d13a4977c869c377a8227577a4d5ec7778a69a7733446677255e1c77161f9976e6d036765bb5537634d98b762b060775e3984675a50a60758f9198755bad64753e177d751d4ba075033b5d73f63b1173c9d6b4734110bf7333f1ae732067517306f3a572b011097298c5977220167d720dae277202970771dc8eb771c04099717442d67147ddb0709395f47051442e704d82d870300dc96fe300196fde726c6fbc80dc6fb69bbc6f5bd5f76f2c12466f1dcb1d
  | 7, 9 => 0x8ad89c058a0d662289b7e9ab899b077d898ed1d7896d46be89404f1a88a54dd5884a1a7e88083ac287d0b47b87a82f6b879233e5871cce66871a62ca86e89b8e868fea9e865812738654e00086304c0485a4aeb38583242f856bdd2585678de28533794e851cbea085164c9d850f19b084b43a9184a986b684941f588402cd1183cd53da83b40fc9831d3b79831a15d582c5682982859975823479d081e036f781c9af7b81a360e581752d298115ff0680a0c4e6804e352d800c08e37fb4639d7f29db1a7f1d799d7ed86a567ec4ae837e584d187e26d7447df19bd27d9c6bf17d7db69f7d76abdf7d483bb77ced3f907ce1ccf97cd795267c8343cb7c70acdb
  | 7, 10 => 0x99330d2b98eb3ddb98c0fff498bbfcc59847b04f983672d69831b2f1978f8c23973aef199716e5d696dc2e2596d76d9f96d169f596a2744c95fd810195e9fbce95267c5e94f982ed94f7acee94f0857b94c9b8e9945f04c893dd017f93d864889387f31393566aa39327a5489306df0193002bab9274261d926bdd13922d4f2d9224dfdb91201bea90ec1f3a90d6153c904ea41b901a8c90900c538b8ffa387b8fcdd41e8f8d75078f8d1c798f8821bc8f68ffbf8f2ae6e28ee8e5178e2d73338dc45a808d69d10f8d5e72bd8d13ca228ca504ad8c60d3658c2ce74c8c2983ba8c283f288bbdd7668bbcd1228b9e55908b9539878b5ee6068b5e8acf8af4ea41
  | 7, 11 => 0xa6b33699a659fc6ba5e78c65a5bbe715a55b544aa547fd17a52eefeda50cd2f3a4ce7f55a49b422ba45ad57fa33d1ad6a33b3f73a30dd66ea2f85a16a2daddbea2c412e4a291472fa264a4c8a2421a9da228bd1ea1e21acea1e0e7dda19e916aa1781f09a1537116a13c7f5ea137a000a08bd44aa05598a79fa82ea49f58456f9f4d40e79f47bbb29f15bd259e7a808a9e45bb0e9e1259eb9e0905099e0448249dcdfd5f9dc9e95c9d6fc8f59d60278a9d3c54cf9cd679fa9cc9eb919cb62c479c467e799c296cd39c172ec79b13b0519afd85b69acb4d9c9ac7edde9ab8b7ce9a5088a29a2c86ee99eeea2499cf20bc99a208f7997ef51b9979738a9949cbf9
  | 7, 12 => 0xb74203acb6d677fbb6c4d658b665dce9b65a9a98b645ef01b6245d62b6149ba4b5caf07ab5ac9716b533010cb5183c56b511a1d5b4f3c0b6b43a8cbdb4368c92b38e569bb34a8473b32ec8b4b20d9da0b1ce9eb1b1928328b17d5d6cb151fdb6b0d55eebb07b80feb01eb719b01037e0afa94676af969bdaaf455a95aec04cbbaeae6a9dae9f33ceae9abaf8ae7dab5fadeb8e97adbee75dad8192d2ad78ba00ad4d1a65acfc9db3acfa5fb3ac724a76abd1ce00abadfb45ab4cedb1ab083cc7aaca9169aabe9f12aab824efaaa2ac27aa5c6920aa427bafaa0b27dba98c50e3a9578f43a9399454a9219e7ba8af8f5ca835d4b7a7e72ad3a77d2f0ea727e641
  | 7, 13 => 0xc40e18f6c3f5a761c3e0fed7c3dcc8edc3c4d2fec388e16cc34a5386c32c5e84c3210f03c26d7433c2605d6dc25502c8c216fef1c200fca8c1d46443c18aba8dc13b59b7c11f18b5c0913df2c0804dacc05c9a54c0162ac8c003e921bfd79ce2bfbcc91cbf8b44f0bf70b8b3bf569422bf1e0518be855e35be713df6be626cd4be5058a7bdc03678bdb3e450bd8d1813bd27e8bbbd1e4c92bcdb9dfebca54e74bc434c84bc2fca57bc2d8309bc1b571dbbd0007fbb8024b6bb1d02e4baf3eb10baed8d9bba963ebeba6335bcba07fc03b9fe2550b9cdc7a0b9586fefb917a88ab8bf053ab8b91c13b8b0067bb7f033fdb7caa2e2b7760c77b756617ab74b3e38
  | 7, 14 => 0xd3c8b82fd3976826d37a265ed3460116d2d8c274d2cbfd42d2bb95c3d29d4c98d29ce071d295d5b1d1fce127d1f178f1d1729d00d14559c6d04b8feecfcea77fcfab6502cf48df1fcf14380ccee2f620cec24d60ce5e7691ce1679b9cdffe65ccdf37e53cd974070cd5739facd44cd80cc576b08cc35c40ccbd18687cbc63ce5cba5222acb54035dcb157577cb045f54cafd6bbdcaf3b50fcaae8294ca472c2aca3c7572c927175ac9202378c85a12cdc8393e20c8261d77c81ab465c74e1866c74069bcc730abb0c71353fdc6eb9d8dc6936ca8c60e06e4c5dfd410c5c1d921c5906acac55711b9c551dce4c54ce7a6c54bd80dc5475b0fc4cc410ec4421c25
  | 7, 15 => 0xe15485dbe148ad8ce1470e65e12d3c39e1077c27e0cf511de0655558e0015e6edeee27ecde5f78ecde15aa77de00f521ddfaecbadde2ecacddba8595ddb835e9ddb3e078ddb3449cdd53a166dd276494dcfb0037dce8d6aedcccb1b4dcc7593ddcad4c27dcaa4c93dc657821dc2d1153dc07c560dbacb6aadbab524fdb8b834bdb4f75d6db44c7a0db399693db0cbae0dab80af6da86b7b4da1fed82d9a4faf1d9a2ad71d9984439d93dbef1d9042f2cd8e0665fd8d80e0bd8d24cefd8b486f5d8af0c8ed89a3367d74d68bcd70322bed62ae13dd6046ff9d5ca0780d5c7ae39d5c14047d5bfeeb8d5bea044d541c232d5067746d4c31f21d4a036c4d4823c91
  | 7, 16 => 0xf1ca359af1a5004df15ea2bff101ad9ef0e60ae7f0cdc61bf050fcfcf03126f1f002dfd9f0026914efea776eefe7f471efa6e514ef860791ef0e13f6ef0811efeecf8610ee4d150fee2bd2d8ee0a67aded80b709ed66da21eced04d8ec993de7ec8750edec5a18ebec2db48eebfb57f7ebedbbdfeb734685eb112028eafad8feeae4bbcbeaddbe6feadcbe92ea4becf7ea3a2400ea18acbfe9bd5441e909a3aee8f85e2ae8e3d4aae8b9b88ae8937318e792017be758e99fe6cbbc2ce6a3e1f4e64adac5e62e99cae5e68811e5c8a6d5e5bf0f32e4bbaa12e4716d0fe3b8f07de3b4f0e8e334c597e27d7739e26f020fe26bf825e1933521e17d8ef4e16a1d4d
  | 7, 17 => 0xffbd0a64ff9b4bc7ff7b92f2ff63f199fea9ff6bfe40c84dfdb58106fd53b015fcf7cf8afcd77fedfc4243fafc3620f5fc0d8537fbdf5e92fbb216adfb75c936fb643083fb579f69facbbf61fa9f5b04fa42ca62fa2d8d55fa2bfcc5fa0265aef9bc3353f9ba6bfdf9b7fa5ff978b0ddf9771726f91bc0fbf8e49492f8d00aecf85d6e15f7d55f41f7b07101f78bea83f76d0a1af6fa4ecdf6dedd7af6a2d07af672b767f65560c0f62e76c6f5ef3d0af56575e5f5013eedf50128d5f4b826c9f48b452bf4662174f43dba5df36c26d6f2efe03bf2e9132ef2bffb5af2bf0bd8f2b3260af2aa8548f2a2b254f2764df7f24db3b8f238b68ff226975ef2184e9a
  | 7, 18 => 0xffe9bb3bffc22430
  | 8, 0 => 0xfacbbf61fa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597e12d3c39ddba8595d3c8b82fc730abb0c4cc410eb6149ba4b01037e0adbee75dabd1ce00aab824efaa0b27dba93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4185164c9d83cd53da804e352d75e3984675a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5555555500000000550055000000000033333333000000000f0fffff000000000f0f0f0f0000000000ffffff0000000000ff00ff000000000000ffff
  | 0, 1 => 0x550000ffff000000550000005500000000ffffffff00000000ffff000000000000ff00ff0000000000f0f0f0f000000000cccccccc00000000aaaaaaaa
  | 0, 2 => 0x11110000111100000f0f0f0f0f0f00000f0f00000f0f000000ff00ff00ff000000ff0000ffff000000ff000000ff000000aa000000aa0000005500ff00ff
  | 0, 3 => 0x333333333333000033330f0f3f3f000033330000ffff000033330000333300002222000022220000111133333333000011110000ffff0000111100003333
  | 0, 4 => 0xaaaa0000000000005555ffffffff0000555555555555000055550000ffff000055550000555500005555000000000000550000005500000044440000cccc
  | 0, 5 => 0xf0f0f0f0f0f00000f0f00000f0f00000eeee0000eeee0000eeee0000cccc0000cccccccccccc0000cccc0000cccc0000aaaaaaaaaaaa0000aaaa0000aaaa
  | 0, 6 => 0xf000f000f000f0000ffffffffffff0000ffffffff00000000ffff0000ffff0000ffff000000000000ffaa0000ffaa0000ff00ff00ff000000ff000000ff00
  | 0, 7 => 0x33003300330033002200220022002200110011333333330011001100ff00ff0011001100110011000f0f0f000f0f0f000f00ff000f00ff000f000f0f0f0f0f
  | 0, 8 => 0x550055ffffffff00550055555555550055005500ff00ff00550055005500550055005500000000003333330033333300330033333333330033003300ff00ff
  | 0, 9 => 0xcccccc00cccccc00cc00cccccccccc00cc00cc00cc00cc00aaaaaa00aaaaaa00aa00aaaaaaaaaa00aa00aa00aa00aa00aa00aa000000000055555500555555
  | 0, 10 => 0xff00ff0000000000ff00aa00ff00aa00ff0000ffff000000ff000000ff000000f0f0f000f0f0f000f000f0f0f0f0f000f000f000f000f000ee00ee00ee00ee
  | 0, 11 => 0x101010103030303010101010101010100ffffff00ffffff00ffffff0000000000ffff0000ffff0000ff00ffffffffff00ff00ffff00ff0000ff00ff00ff00ff
  | 0, 12 => 0x55505550555055505055555050555550505050555555555050505050f0f0f0f05050505050505050303333303033333030303030f0f0f0f0303030303030303
  | 0, 13 => 0xf00ff000f00ff000f000f000f000f000c0ccccc0c0ccccc0c0c0c0c0c0c0c0c0aaa0aaa0aaa0aaa0a0aaaaa0a0aaaaa0a0a0a0a0a0a0a0a0707070707070707
  | 0, 14 => 0xf0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0f5f5f5f5f0f0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f000f0f0f000f0f0c0c0f0f0c0c0f0f00000f0f0000
  | 0, 15 => 0x11001100110011000fff0fff0fff0fff0ff00ff00ff00ff00f0fffff0f0fffff0f0fffff000000000f0ff0f00f0ff0f00f0f3f3f0f0f3f3f0f0f0fff0f0f0fff
  | 1, 0 => 0x1111555511115555111133331111333311111111ffffffff11111111555555551111111133333333111111111111333311111111111111111111111100000000
  | 1, 1 => 0x2a2a2a2a2a2a2a2a22aa22aa22aa22aa2222aaaa2222aaaa22222222aaaaaaaa2222222222222222222222220000000015151515151515151155115511551155
  | 1, 2 => 0x33330000ffff000033330000333300003322332233223322331133113311331133003300ff00ff00330033003300330030303030f0f0f0f03030303030303030
  | 1, 3 => 0x33333333cccccccc333333333f3f3f3f3333333333ff33ff33333333333333333333333333003300333333333030303033333333000000003333222233332222
  | 1, 4 => 0x3c3c3c3c3c3c3c3c33ff33ff33ff33ff33cc33cc33cc33cc33773377337733773333ffff3333ffff3333cccc3333cccc333377773333777733333333ffffffff
  | 1, 5 => 0x55005500ff00ff00550055005500550050505050f0f0f0f050505050505050504444cccc4444cccc44444444cccccccc44444444444444443f3f3f3f3f3f3f3f
  | 1, 6 => 0x555555550000000055555500555555005555505055555050555544445555444455550000ffff0000555500005555000055505550555055505544554455445544
  | 1, 7 => 0x555555555f5f5f5f5555555555ff55ff555555555555ffff55555555555555555555555555550000555555555500550055555555505050505555555544444444
  | 1, 8 => 0x5555aaaa5555aaaa555577775555777755555f5f55555f5f555555ff555555ff55555555ffffffff55555555f0f0f0f055555555aaaaaaaa5555555577777777
  | 1, 9 => 0x5f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a575757575757575755ff55ff55ff55ff55aa55aa55aa55aa5577557755775577555f555f555f555f5555ffff5555ffff
  | 1, 10 => 0x8888aaaa8888aaaa8888888888888888888888880000000088880000888800008800880088008800808080808080808077777777777777776666666666666666
  | 1, 11 => 0xa0a0a0a0f0f0f0f0a0a0a0a0a0a0a0a0a0a0a0a000000000a0a00000a0a00000a000a000a000a000999999999999999988aa88aa88aa88aa8888cccc8888cccc
  | 1, 12 => 0xaa00aa00aa00aa00aa00aa0000000000aa000000aa000000a8a8a8a8a8a8a8a8a5a5a5a5a5a5a5a5a2a2a2a2a2a2a2a2a0aaa0aaa0aaa0aaa0a0aaaaa0a0aaaa
  | 1, 13 => 0xaaaa00aaaaaa00aaaaaa0000aaaa0000aaaa000000000000aaa0aaa0aaa0aaa0aa88aa88aa88aa88aa55aa55aa55aa55aa22aa22aa22aa22aa00aaaaaa00aaaa
  | 1, 14 => 0xaaaaaaaa00aa00aaaaaaaaaa0000aaaaaaaaaaaa00000000aaaaaa00aaaaaa00aaaaa0a0aaaaa0a0aaaa8888aaaa8888aaaa5555aaaa5555aaaa2222aaaa2222
  | 1, 15 => 0xaaaaaaaa88888888aaaaaaaa88880000aaaaaaaa88008800aaaaaaaa80808080aaaaaaaa55555555aaaaaaaa22222222aaaaaaaa0f0f0f0faaaaaaaa0a0a0a0a
  | 2, 0 => 0xaaaaaaaaaaa0aaa0aaaaaaaaaa88aa88aaaaaaaaaa00aa00aaaaaaaaaa000000aaaaaaaaa8a8a8a8aaaaaaaaa0a0a0a0aaaaaaaaa0a00000aaaaaaaaa000a000
  | 2, 1 => 0xaaaaaaaaafafafafaaaaaaaaaaffaaffaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0aaaaaaaaaaaa8888aaaaaaaaaaaa0000
  | 2, 2 => 0xaaaaeeee0000ccccaaaaaaaaffffffffaaaaaaaaffffaaaaaaaaaaaaffaaffaaaaaaaaaafafafafaaaaaaaaaf0f0f0f0aaaaaaaaeeeeeeeeaaaaaaaabbbbbbbb
  | 2, 3 => 0xaaffaaffaaffaaffaaffaaff00ff00ffaaffaaaaaaffaaaaaaeeaaeeaaeeaaeeaaaaffffaaaaffffaaaaffff0000ffffaaaaffaaaaaaffaaaaaaeeeeaaaaeeee
  | 2, 4 => 0xbbbbaaaabbbbaaaabbbb3333bbbb3333bbaabbaabbaabbaaafafafafafafafafafafafaf0f0f0f0fafafaaaaafafaaaaafaaafaaafaaafaaaeaeaeaeaeaeaeae
  | 2, 5 => 0xc0c0ccccc0c0ccccc0c0c0c0f0f0f0f0c0c0c0c0c0c0c0c0c0c0c0c000000000c0c00000c0c00000c000c000c000c000bbbbbbbbbbbbbbbbbbbbbbbb33333333
  | 2, 6 => 0xcc00cc00cc00cc00cc00cc0000000000cc000000cc000000c8c8c8c8c8c8c8c8c4c4c4c4c4c4c4c4c3c3c3c3c3c3c3c3c0f0c0f0c0f0c0f0c0ccc0ccc0ccc0cc
  | 2, 7 => 0xcccc0000cccc0000cccc000000000000ccc0ccc0ccc0ccc0cc88cc88cc88cc88cc88cc88cc00cc00cc44cc44cc44cc44cc33cc33cc33cc33cc00cccccc00cccc
  | 2, 8 => 0xcccccccc33333333cccccccc0000cccccccccccc00000000cccccc00cccccc00ccccc0c0ccccc0c0cccc8888cccc8888cccc8888cccc0000cccc3333cccc3333
  | 2, 9 => 0xcccccccccccc0000ccccccccccc0ccc0cccccccccc88cc88cccccccccc00cc00ccccccccc8c8c8c8ccccccccc0c0c0c0ccccccccc000c000cccccccc88888888
  | 2, 10 => 0xcccccceecccccceeccccccccffffffffccccccccffffcccccccccccccfcfcfcfccccccccccffccffcccccccccccccccccccccccccccccc00ccccccccccccc0c0
  | 2, 11 => 0xcceecceecceecceecceecceeccccccccccddccddccddccddccccffffccccffffccccffff0000ffffcccceeeecccceeeecccceeeeccccccccccccddddccccdddd
  | 2, 12 => 0xcfcfcccccfcfcccccfcccfcccfcccfccceeeceeeceeeceeecececececececececcffccffccffccffccffccff00ff00ffccffcceeccffcceeccffccccccffcccc
  | 2, 13 => 0xddddccccddddccccdddd5555dddd5555dd55dd55dd55dd55dd11dd11dd11dd11d5d5d5d5d5d5d5d5d1d1d1d1d1d1d1d1cfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0f
  | 2, 14 => 0xeaaaeaaaeaaaeaaae0e0e0e0e0e0e0e0e0e0e0e0c0c0c0c0ddddddddffffffffddddddddddddddddddddddddccccccccdddddddd55555555dddddddd00000000
  | 2, 15 => 0xececececececececececececccccccccececccccececcccceaeaeaeaeaeaeaeaeaeaeaeac0c0c0c0eaeaeaeaaaaaaaaaeaeaeaea00000000eaeaaaaaeaeaaaaa
  | 3, 0 => 0xeecccccceecccccceeaaeeaaeeaaeeaaeeaaeeaacc00cc00eeaaeeaaaaaaaaaaeeaaeeaa00000000eeaaaaaaeeaaaaaaee00ee00ee00ee00ee00ee00cc00cc00
  | 3, 1 => 0xeeeeaaaacccc0000eeeeaaaaaaaaaaaaeeeeaaaa00000000eeee0000eeee0000eeee0000cccc0000eeeaeeeaeeeaeeeaeecceecceecceecceecceecccccccccc
  | 3, 2 => 0xeeeeeeeeaaaaaaaaeeeeeeee00000000eeeeeeaaeeeeeeaaeeeeeaeaeeeeeaeaeeeecceeeeeecceeeeeecccceeeecccceeeecccccccccccceeeeaaaaeeeeaaaa
  | 3, 3 => 0xeeeeeeeeececcccceeeeeeeeeaeaeaeaeeeeeeeee0e0e0e0eeeeeeeececececeeeeeeeeecceecceeeeeeeeeecccccccceeeeeeeecc00cc00eeeeeeeec0c0c0c0
  | 3, 4 => 0xeeeeeeeeeeeeaaaaeeeeeeeeeeee0000eeeeeeeeeecceecceeeeeeeeeecccccceeeeeeeeeeaaeeaaeeeeeeeeee00ee00eeeeeeeeee000000eeeeeeeeecececec
  | 3, 5 => 0xf00ff00ff00ff00ff000f000f0f0f0f0f000f000f000f000f000f00000000000f0000000f0000000eeeeeeeeffffffffeeeeeeeeeeeeeeeeeeeeeeeeeeeecccc
  | 3, 6 => 0xf0f00f0ff0f00f0ff0f00000fffffffff0f00000f0f0f0f0f0f00000f0f00000f0f0000000000000f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f0a0f0a0f000f000
  | 3, 7 => 0xf0f0f0a0f0f0f000f0f0f000f0f0f000f0f0e0e0f0f0e0e0f0f0e0e0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c000f0f0c000f0f0a0a0f0f0a0a0f0f0a0a0f0f00000
  | 3, 8 => 0xf0f0f0f0f0f00000f0f0f0f0f000f000f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f00f0f0f0ff0f0f0f000000000f0f0f0c0f0f0f0c0f0f0f0a0f0f0f0a0
  | 3, 9 => 0xf0f0fffff0f0fffff0f0fffff0f0f0f0f0f0f3f3f0f0f3f3f0f0f0fff0f0f0fff0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f0f0f0f0c0c0
  | 3, 10 => 0xf555f555f555f555f3f3f3f3f3f3f3f3f3f3f3f3f0f0f0f0f3f33333f3f33333f3f0f3f0f3f0f3f0f0fff0fff0fff0fff0fff0fff0f0f0f0f0ff00fff0ff00ff
  | 3, 11 => 0xfaaaaaaafaaaaaaafa00fa00fa00fa00f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0f5f5f5f5f5f5f5f5f5f5f5f5f0f0f0f0f5f5f5f555555555f5f55555f5f55555
  | 3, 12 => 0xfaf0faf0faf0faf0faf0faf0f0f0f0f0faf0f0f0faf0f0f0faeafaeafaeafaeafaaafaaafaaafaaafaaafaaaf000f000faaafaaaaaaaaaaafaaafaaa00000000
  | 3, 13 => 0xfafaf0f0f0f0f0f0fafaeaeafafaeaeafafaeaeaf0f0c0c0fafaaaaafafaaaaafafaaaaaf0f00000fafaaaaaaaaaaaaafafaaaaa00000000fafa0000fafa0000
  | 3, 14 => 0xfc00fc00fc00fc00fafafafafafafafafafafafaf0f0f0f0fafafafaaaaaaaaafafafafa00000000fafafaaafafafaaafafafaaaf0f0f000fafaf0f0fafaf0f0
  | 3, 15 => 0xfcfcccccccccccccfcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0fcf0f0f0fcf0f0f0fcccfcccfcccfcccfcccfcccccccccccfcccccccfccccccc
  | 4, 0 => 0xfcfcfcfcf0f0f0f0fcfcfcfcccccccccfcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0fcfcececfcfcccccfcfcccccfcfcccccfcfcccccf0f0c0c0
  | 4, 1 => 0xfefeeeeef0f0c0c0fefeeeeeccccccccfefeccccfefeccccfefeaaaafefeaaaafeeefeeefeeefeeefeeefeeeccccccccfeaafeaafeaafeaafcfcfcfcfcfcfcfc
  | 4, 2 => 0xff000000ffffffffff000000ff000000ff00000000000000fefefefefefefefefefefefefcfcfcfcfefefefef0f0f0f0fefeeeeefefeeeeefefeeeeefcfccccc
  | 4, 3 => 0xff00ee00ff00ee00ff00ee00ff00cc00ff00cc00ff00cc00ff00c000ff00c000ff00aa00ff00aa00ff00aa00ff000000ff005500ff005500ff0000ffff0000ff
  | 4, 4 => 0xff00ff00ff000000ff00ff00f000f000ff00ff00cc00cc00ff00ff00aa00aa00ff00ff0055005500ff00ff0000ff00ffff00ff0000000000ff00f000ff00f000
  | 4, 5 => 0xff00ffaaff00ff00ff00ff55ff00ff55ff00ff22ff00ff22ff00ff00ffffffffff00ff00ff00ff00ff00ff00ff00f000ff00ff00ff00cc00ff00ff00ff00c000
  | 4, 6 => 0xff22ff22ff00ff00ff11ff11ff11ff11ff0fff0fff0fff0fff0fff0f0f0f0f0fff0f0f0fff0f0f0fff00ffffff00ffffff00ffff0000ffffff00ffaaff00ffaa
  | 4, 7 => 0xff55ff55ff00ff00ff55ff5555555555ff55ff5500000000ff555555ff555555ff33ff33ff33ff33ff33ff3333333333ff333333ff333333ff22ff22ff22ff22
  | 4, 8 => 0xffaa0000ff000000ffa0ffa0ffa0ffa0ffa0ffa0ff00ff00ffa0ff00ffa0ff00ff88ff88ff88ff88ff88ff88ff00ff00ff55ff55ffffffffff55ff55ff55ff55
  | 4, 9 => 0xffaaeeaaffaaeeaaffaaeeaaff00cc00ffaacc88ff00cc00ffaaaaaaffaaaaaaffaaaaaaff000000ffaaaaaaaaaaaaaaffaaaaaa00000000ffaa0000ffaa0000
  | 4, 10 => 0xffaaffaaeeaaeeaaffaaffaacc88cc88ffaaffaaaaaaaaaaffaaffaa55005500ffaaffaa00000000ffaaff00ffaaff00ffaaff00ff00ff00ffaafaaaffaafaaa
  | 4, 11 => 0xffaaffaaffa0ffa0ffaaffaaffa0ff00ffaaffaaff88ff88ffaaffaaff00ff00ffaaffaaff000000ffaaffaafaaafaaaffaaffaaf0a0f0a0ffaaffaaf0a00000
  | 4, 12 => 0xffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ffc0ff00ffc0ff00ffaaffaaffffffffffaaffaaffaaffaaffaaffaaffaaff00ffaaffaaffaaaaaaffaaffaaffaa0000
  | 4, 13 => 0xffccffccccccccccffccffcc00000000ffccff00ffccff00ffccff00ff00ff00ffcceeccffccccccffccccccffccccccffccccccccccccccffcc0000ffcc0000
  | 4, 14 => 0xffee0000ff000000ffeaffeaffeaffeaffeaffeaff00ff00ffddffddffddffddffccffccffccffccffccffccffccccccffccffccffc0ffc0ffccffccff00ff00
  | 4, 15 => 0xffeeffaaff00ff00ffeeeeeeffeeeeeeffeeeeeeffccccccffeeeeeeff000000ffeeeeeeccccccccffeeccccffeeccccffeeccccffccccccffeeaaaaffeeaaaa
  | 5, 0 => 0xffeeffeeffccccccffeeffeeffaaffaaffeeffeeff00ff00ffeeffeeeeeeeeeeffeeffeeccccccccffeeffeeaaaaaaaaffeeffee00000000ffeeffaaffeeffaa
  | 5, 1 => 0xfff0ff00ff00ff00fff0faf0fff0f0f0fff0f0f0fff0f0f0fff0f0f0f0f0f0f0fff00000fff00000ffeeffeeffeeffeeffeeffeeffeeccccffeeffeeffccffcc
  | 5, 2 => 0xfff0fff0fff0fff0fff0fff0fff0f0f0fff0fff0ff00ff00fff0fff0f0f0f0f0fff0fff000000000fff0ffc0fff0ffc0fff0ffa0fff0ff00fff0ff00fff0ff00
  | 5, 3 => 0xfffafffaf0f0f0f0fffaffaafffaffaafffaffaafff0ff00fffaffaaff00ff00fffaffaaf0f00000fffaffaa00000000fffaf0f0fff0f0f0fffaaaaafffaaaaa
  | 5, 4 => 0xffff0000aaaa0000ffff00000000ffffffff000000000000fffcfffcfffcfffcfffcfffcf0f0f0f0fffcccccfffcccccfffafffafffafffafffafffafff0fff0
  | 5, 5 => 0xffff00aaffff0000ffff0055ffff0055ffff0000ffffffffffff0000ffff0000ffff0000fff00000ffff0000ff000000ffff0000f0f00000ffff0000cccc0000
  | 5, 6 => 0xffff2222ffff0000ffff1111ffff3333ffff1111ffff1111ffff0f0fffff0f0fffff0f0f0f0f0f0fffff00ffffff00ffffff00ff00ff00ffffff00aaffff00aa
  | 5, 7 => 0xffff5555ffff5555ffff5555ffff0000ffff555555555555ffff555500000000ffff5500ffff5500ffff3333ffff3333ffff333333333333ffff2222ffff2222
  | 5, 8 => 0xffffaa00ffffaa00ffffaa00ffff0000ffffa0a0ffffa0a0ffffa0a0ffff0000ffff8888ffff8888ffff8888ffff0000ffff55ffffff55ffffff5555ffffffff
  | 5, 9 => 0xffffaaaaffaaaaaaffffaaaaff00aa00ffffaaaafafaaaaaffffaaaaf0f0a0a0ffffaaaaeeeeaaaaffffaaaacccc8888ffffaaaaaaaaaaaaffffaaaa00000000
  | 5, 10 => 0xffffc000ffffc000ffffbbbbffff3333ffffaaaaffffffffffffaaaaffffaaaaffffaaaaffffaa00ffffaaaaffffa0a0ffffaaaaffff8888ffffaaaaffff0000
  | 5, 11 => 0xffffccccf0f0c0c0ffffcccceeeeccccffffccccccccccccffffcccc00000000ffffcc00ffffcc00ffffcc00ffff0000ffffc0c0ffffc0c0ffffc0c0ffff0000
  | 5, 12 => 0xffffccccffffccccffffccccffffcc00ffffccccffffc0c0ffffccccffffc000ffffccccffff0000ffffccccffccccccffffccccff00cc00ffffccccfcfccccc
  | 5, 13 => 0xffffeeeeaaaaaaaaffffeeee00000000ffffeeaaffffeeaaffffeeaaffff0000ffffeaeaffffeaeaffffeaeaffff0000ffffddddffffddddffffcceeffffccee
  | 5, 14 => 0xffffeeeeffffaaaaffffeeeeffff0000ffffeeeeff00ee00ffffeeeefafaeaeaffffeeeef0f0e0e0ffffeeeef0f0c0c0ffffeeeeeeeeeeeeffffeeeecccccccc
  | 5, 15 => 0xfffff0f0ffff0000fffff0f0fff0f0f0fffff0f0f0f0f0f0fffff0f000000000fffff000fffff000fffff000ffff0000ffffeeeeffffeeeeffffeeeeffffcccc
  | 6, 0 => 0xfffffcfcfffffcfcfffffcfcf0f0f0f0fffffafafffffafafffffafafffff0f0fffffafaf0f0f0f0fffffaaafffffaaafffffaaaffff0000fffff0f0fffff0f0
  | 6, 1 => 0xffffff00ffffff00ffffff00ffffcc00ffffff00ffff0000ffffff00fff0ff00ffffff00fff0f000ffffff00ff00ff00ffffff00f0f0f000ffffff0000000000
  | 6, 2 => 0xffffffaaffffaaaaffffffaaffff0000ffffffaaffaaffaaffffffaaff00ff00ffffffaaf0f0f0a0ffffffaaaaaaaaaaffffffaa00000000ffffff55ffffff55
  | 6, 3 => 0xffffffccffffffccffffffccffffccccffffffccffff0000ffffffccfff0ffc0ffffffccff00ff00ffffffccccccccccffffffaaffffffaaffffffaaffffff00
  | 6, 4 => 0xfffffff0f0f0f0f0ffffffeeffffffeeffffffeeffffccccffffffeeffff0000ffffffeeff00ff00ffffffeeff00cc00ffffffeeccccccccffffffee00000000
  | 6, 5 => 0xffffffff11111111ffffffff0f0f0f0fffffffff00ff00ffffffffff00550055ffffffff0000ffffffffffff00005555ffffffff00000000fffffff0fffffff0
  | 6, 6 => 0xffffffffa0a0a0a0ffffffffa0a00000ffffffff88888888ffffffff77777777ffffffff55ff55ffffffffff55555555ffffffff55005500ffffffff33333333
  | 6, 7 => 0xffffffffcc000000ffffffffc0c0c0c0ffffffffc0c00000ffffffffc000c000ffffffffaaaaaaaaffffffffaaaa0000ffffffffaa00aa00ffffffffaa000000
  | 6, 8 => 0xfffffffff0f0c000fffffffff0f00000fffffffff000f000fffffffff0000000ffffffffeeeeeeeeffffffffccccccccffffffffcccc0000ffffffffcc00cc00
  | 6, 9 => 0xffffffffff00cc00ffffffffff00c000ffffffffff000000fffffffffcfcfcfcfffffffffafafafafffffffff0f0f0f0fffffffff0f0f000fffffffff0f0c0c0
  | 6, 10 => 0xffffffffffff0000fffffffffff0fff0fffffffffff0f0f0fffffffffff00000ffffffffffccffccffffffffffaaffaaffffffffff00ff00ffffffffff00f000
  | 6, 11 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffc0c0ffffffffffffaaaaffffffffffff5555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xd5f236ecf48ab2853d2323ab0f22c59ca3d5ef28acf16b85ca3d5edf970f48bda2b3
  | 4, 0, 0 => 0x342bda85729000d5e2b4301e400357b7ed48ad000d5f2372952400357c51ca549000ca6f2ab22b400357b7e2b6a5000d5ef4b7e2b400357b322b529000ca6f68adbb400351c59ca27134dab28572952500357b7e2b431000d2b248ad52400348bbaac8ad000d0af68ae124
  | 4, 0, 1 => 0x34dc2552431000d4724729524d36aca0e2b729400d5f03bc22b40034dc3dca669000d471672952400329bcad08ad000ca6dfb422b400357c51521d1000d474aab283400351ab29fa0d000d5f0a729a840033eab285729000d5ef9b7e2b4d36aca1e2b729400d2b42ab2854
  | 4, 0, 2 => 0x357c5303549000d5f23b9dca400348c6eac431329ab28da0e2b500347ab22b6a5000d5f14b9dca400329b9690431000d5edf8ad08400351c59521d1000d5f138ad524002e1ab253729000ca6ac8ae0f400357bba2b6ed000d02f68adca400357d2af08ad329c8eac8adbb5
  | 4, 0, 3 => 0x357d2af88ad000d371872952400357c314a431000cfaf68adca400357bce2b549000d5f4ac5152400351c5a83729000d1ae58ad0c400357b8663729000d5dca5481040034ad0af68ad000d5edf43058400351c9716729000d5f0a7299a400320ab21d729000d470d7299a4
  | 4, 0, 4 => 0x357b7e2b2f1000d5f48be62b4ca6f5ab22b6ed400d0aaca1612400351c59ca531000d1ad98ada9400351d2b16549000d4716a7d5240034dc65be549000d5f4ab9e5c40034dc2d52431351c59ca548bc500329b66906a5000d45ca5480f400351c5ae7729351c59ca548445
  | 4, 0, 5 => 0x329b7eac971000d5edf8acf54002df8ad0c001000d5ef3b9e2b400348ab22b659000d22e38ad0c4002eeab229729000d5f1b6ed0c400320ab22b6ed000ca70cb950c400357b7e2b409000ca6aca15bb400329bda2b6f1000ca723ab1bb400348ab270431000c59ca548014
  | 4, 0, 6 => 0xd5edf98e2b400357c51ca271000c51ca5480040034dc3dca691000d5f14bc1ca4
  | 5, 0, 0 => 0x329b428e8ad52500329ab22b548ce500329c5a9f8ad52500329ab1ca66c58500357d2ae7430585002ac889ca5490c500329971ca27034500329ab23772952500329ab1521d045500351d2aac9bd0c500346ab25e729525ca6ac96e2b729526ca6ac9522b7295260034dc3e4c729525002f8b422b7280d500329ab275729525
  | 5, 0, 1 => 0x329c52ac54874500329ab22b81d9a5ca6ac971ca548606ca6d9ab28a8adca6002ac8adca6580550034aab22b6680d500329be62b6ec345cfb29ab2978ada9600329b9eac971ca500351ab28172952500329b41ca54845500329ab22b548e35ca6ac8adca6a56b60034aca7168ad52500329bf6ac971525ca6ac8adca668bc6
  | 5, 0, 2 => 0xd5edf8ad0c4ca6ac971ca548bc6ca6f0ab22b728bc600329be2ac8ac74500329c0ef0ab22b500329ab29778952500342ab285729965ca6aca425372952600329c52d072952500329ab22b668ad500329b76ac971ca500329c062b72952500329be6ac6ec585ca6f9ab22b875bb600329b422b729525003298adca668b35
  | 5, 0, 3 => 0x329b422b72883500329bda2b7299a500329971ca548b3500329ab25c81d5250034dc3dca548f5500329be2d08adca5ca71cb7eac8ad0c600329ab26a971ca500329c022b6d19a500351c35ca548bc5ca6f9ab2928adbb60034aab25c5480d500329b422b6f952500357b222b54874500329ab22b20c74500329adaac8adca5
  | 5, 0, 4 => 0x34aca6ac8ad9a500357c29ca548bc5002d08ad521d00d500348ab22b5150c500357ca6df8ad0c500329ab26f971ca500329ab25c548ad5d5f45b522b72952600329ab2898adca500329b42976b552500329b122b7d552500329ab1a94c458500329ab28554874500329beee7a5d0c500357c2ac97295250034dc3dca549045
  | 5, 0, 5 => 0x329ab2907299a5d1729ab29798d52600329ab22b72882500351c35ca549055003578adca548265d4729b7eac8ad0c60034aab22b7099a500342ab22b65874500329c59ca54858500351ab2537289c500329c025c6d152500357d2a2b4301c500354b9e2b7290c50022b7299a0d00d500346ab22b5290c5003298bdca548345
  | 5, 0, 6 => 0xccb29ab22b7299a6d5f29b9a2b7290c600329ab22b728da50034aca6ac9715250034aca6f0ab22b500329ab22b669235ca6ac8adca6685f600357b322b72952500329ab29f971525d2b29ab22b8999a600329b9e2b72824500329bda2b7289c500329c9aac875ca500329ab25c7d59a5002ac7299a1600d50033cab22b729a95
  | 5, 0, 7 => 0xd36ac96e2b72952600351ab2217299a50034ad02ac8ada9500329ab28a875ca500329ab22b6ec17500329b9eac97074500329ab2707299a50025c729520d00d500329ab25c7294c5003298adca548f15002aca0e2b7280d500329ab22b728d050034dc3e63729525ca6aca2a3672952600329ab1af5490c500329be2ac8adbb5
  | 5, 0, 8 => 0x329ab2457d552500329bb22b72952500329c4eac8ad525ca6dfab22b430bc600329b41ca5491e500329b9ed0971ca500329b422b548745ca6e1ab22b6ed0c6d1aac94e2b72952600329ab22b7299f5ca70fb662b729a96ca6d08adca668bc600329b41f55485850034aab25c709525ca6ac8adbb6a481600329bbaac8adbb5
  | 5, 0, 9 => 0x357d2ad48ac9c500342ca6f68adca50034ab522b5480050034aceed08ad52500329c96ac8adca50034db422b729525ca71bab22b6ed0c6ca70fab22b6eda96ccb29ab25c72952600000d5f1472952400329b422b771525003298adca66834500329ab1ca430a5500329ab25c549235ca6aca15ca5489c600329ab25c7d49c5
  | 5, 0, 10 => 0x329b42948ad525d0aac8adca6589c600329bda2b8495250034abfed48ad5250034dc3dca5490c500329ab22b6ed97500355d370f5490c5d5f51b422b729526ca6d0971ca548bc600329be2d08ac74500342bbaac8adca500329ab25c72928500329ab229729a95ca6ac8adca57cbc6d5f29b9e2b6f90c600329ab1ca668585
  | 5, 0, 11 => 0xca6f5b9eac8adca600329b41ca548af500346c022b7b152500329ab22b6a479500357b862b7290c500329b429172952500329b9eac72845500329b1a2b7299a500357c570a72952500329971ca5483450032eca6ac8ad9a500329bc22b72834500329ab2838adca500329ab29c72952500357d2ae78acbc500357ca714729525
  | 5, 0, 12 => 0x329b9eac8aded500342ab27081d0c500329b422b6ed5250034aca62b54824500351c35ca4309c50034aca6d08ad9a500340ab22b72996500346ab22b7299a50032eca6ac8ad9c500329b422b728aa500340b8e2b7290c50034dc3dbe5490c500329bc2ac72858500357ca6f88adca500329b9eac971bb500342ab2818adca5
  | 5, 0, 13 => 0xd1aac9622b729526003577295243014500329ab25c6fd52500357c29ca4309c50030a7295243000500329b9eb88adca5002f68adca5480d500329b122b7299a500357d22e78ad0c500329b1a5c729525ca6ac8adca6a56d600329bda2b7292d5d473eab22b729a960032eca6ac971525002d08ad520340a500329c52e7ab1ca5
  | 5, 0, 14 => 0x357b9ec88adca500357d2ae78ad02500357bf6d48ad525ca6dbab28a8adca600329b8e2b7299a50034aca6d0971525d5f4aab22b5310c600346ab25c72952500329ab22b841ca5003298adca548c7500329b422b7297e50034aca6ac8ad5f500329ab22b7999a5002ac8adf56680d500329ab299971525ca70fbe6ac8adbb6
  | 5, 0, 15 => 0x329aae2b5290c500329abdca54858500329b9eaca15ca5002ac7295f1600d500357a962b729a85ca6ac8adca6a56a6d2b29b9aac8ad0c600329bbeac8adbb500342ab22b7288550034aca6d08ac9c5ca714ab1ca548bc600329ab22b72998500329be6ac8a5ca500329c5303ab152500329c8ee7ab1ca5d5f4aab22b5450c6
  | 5, 1, 0 => 0x357c0ec88ad52500351c35ca548f5500329be6ac8ac79500000d47167295240034ad0aac9c10c500329ab25c799525002e7b422b7280d500329ab25c729925002ac971f55480d5d36ac8adca65952600329ade2b7289c5ca6f8ab22b728bc60034dc3dca6a5525003298ad9a1d034500329b125c729525ca6d0afe2b729526
  | 5, 1, 1 => 0x320b9eac8adca500329bda2b72952500357d2ad08ad5250034dc3d5243074500329b422b7bd52500329b7e2b43034500329c2aac7299a500357ca6e7971ca500329ab1524307d500329b422b5480a500351ab25372952500329b8e5c729525d5f49ab22b5490c600329ab19a1d058500357c0ed48ad52500351c46ac729525
  | 5, 1, 2 => 0x329ab2457299a500329ab22b72894500329b422b8212d500357c29ca548f5500329b7eac43058500329971521d034500329ab2838ac74500357c6ee77290c500329ab22b7d59a500329ab1ca64c5850033eab2707290c50034aca6ac548455003297295216024500346c02d48ad525ca6aca15ca548bc600329b41ca668585
  | 5, 1, 3 => 0x329bceac8ad52500329be2f68adca50034aca714ab1525ca6ac8a1ca5490c600329b422b809ca500329861ca5490c50034dc3ed472952500329b422b7294a50035bbbaac8adca500329b42ba8adca5003298adca57c345003298adca430a2500329b86ac98dca500329b428d8ad52500351ca71672952500329ab1ca548105
  | 5, 1, 4 => 0x34aca6f8ab22b500351c366372952500329b41ca27058500329b9ed08adca50034ab9e2b43000500329ab25c7d552500329ab22b7295e5ca6e7ab24e8adca600342b8e2b81d0c500357d2acd8ad52500329bf6d08ad5250034dc670f72952500329c32ac5290c500329ab1ca57c585ca6d4afe2b729526d0aac8adca658bc6
  | 5, 1, 5 => 0xd4729be2d08adca600357d2ad48ad52500329ab29d72952500357d2ac88ad525d6329b422b72952600329c621a7295250034abfee78ad0c50034aca6ac8ac835002ac8adca6a00d500329bda8572952500329ab28872980500357b7e2b7290c5ca6aca167772952600329729524305b5ca6ac8adca668cc6ca6d08adca548606
  | 5, 1, 6 => 0x329ab22b729a450022b729524303550032972952114345ca6d08adca548bc60034acead48ad52500329c0ed08ad5250034aca6aca1552500329c02e7a410c500357c2a6372952500342ab25c72945500329ab2427299a500329b76d08adca500329ab25c7282a500329ab25c729915ca6e7ab25c728bc600329b962b6d10c5
  | 5, 1, 7 => 0x329baa2b72952500357aa62b5290c500357d2af98ad525003298adb75490c500329ab22b6ec815ca6aca0e2b7289c60033bb422b7d552500329b422b81d52500329b426a8adca5ca6ac971ca548cc600342bda2b7299650034ab422b5480d5002ac8adca4309f50034ad02ac9cd0c500329ab2857294c500357d2b198ad525
  | 5, 1, 8 => 0x357d2ae78acf550034aca6ac9714a500329c9aac8adbb500348ca6ac8ada95ca6f8b422b728bc600329ab22b66864500351c35ca5490c500351ab25354874500329b426f8adca500329b422b548ad50034ad0aac8ad965d5f29b9e2b7250c600329ab22b72957500329c51ca5483450034ad0ae38ad0c500329ab22b729615
  | 5, 1, 9 => 0xca6aca1616729526d2b29ab22b668bc600357c29ca5490c5003298adca20c345ca6aca362b65952600329aae265490c50033eab22b72996500357bf6e78ad0c50033eb8e2b7290c500329ab25c72988500329be22b728345d6329b522b729526002ac8adbb6a40d500329ab22b729a8500329ab27d8adca500329bda2b548745
  | 5, 1, 10 => 0x329ab22b7c552500329ab25c548645002ac971ca6680d500329c5a2b7289c500357b7e2b5490c5003298adf554824500329be2ac72858500329ab273729855ca6f8ab22b875ca600329b422b7d59a500329ab28a8adbb50034aca6e7ab25c5003298adca45c34500329c5a5c729525ca6ac8adca6a56c6d3aac8adca5490c6
  | 5, 1, 11 => 0x34dc3e8d5490c500348b72ac8ad0c500329b9ed08ac74500329b422b7294c5d5f4ab522b54823600357b3a2b72952500329ab15f1d058500342b8e707290c500357bf6dd8ad0c50034aca6d08ad52500329ba2ac72858500357b21ca54858500329a15ca54834500329ab1ca20c58500329ab22b72965500329ab22d7281c5
  | 5, 1, 12 => 0x351c36557295250034aca6f8b422b5d6b29ab22b729a9600346c02e78ad0c5d2b29b422b89952600357d2ae798e2b500329ab22b548c25003428adca658345002ac8adca548c1500329ab22b7282c500329b425c7d5525002d0729521600d500329b429072952500329ade2b7295250034ab422b709525d2b29ab25c548bc6
  | 5, 1, 13 => 0x329b662b6d1a9500351b42217295250034dc3ee77290c500329b427072952500351c35ca6a552500329b7eac8acbc500348ca6f9ab22b500329ab25e72952500329b5ad08adca500342ab1ca658585d2b29ab263901526ccb29b422b729526002ac971ca2700d500329ab22b6eda9500329b422b54923500329b422b7d49c5
  | 5, 1, 14 => 0x357c29ca6a552500351c35524307450034ad06e78ad0c50034dab22b729a4500339b422b729525ca6ac8adca57ccc600329ab25c805ca500329b9e5c72834500329ab22b72818500329ab22b729595ca6aca0e2b72844600329ab25c7299a500329b422b72928500329b5e2b729a95002f9ab22b6ec0d5ca6f68adca5489c6
  | 5, 1, 15 => 0x329ab22b6f19a5ca6aca6e2b72952600357c295243074500351c36d47295250034dc3e6a7290c5ca6aca0e2b728bc600329b41ca54858500329ab22b7299b500357d2ae78ad0c500357d2acc8ad52500329ab22b6a074500329b9ed08adbb500329ab2517299a5d370f72952430bc600329ab1f5548455ca6e7ab25c875ca6
  | 5, 2, 0 => 0x329be2d0728585003168adca5480d5d5f4aab22b6a537600329ab22d72952500329be6ac8adbb500329ab1ca58c50500351c36945490c500346bee2b5490c5ca6ac8adca548cb600329ab2887293b500329b7eac8ad0250032eca6d08ad52500357d2add8ad0c500357a962b7299a500329ab25c7289c500329b422b729a85
  | 5, 2, 1 => 0x357d2ad28ad52500329ab22b8499a500329c6eac6ed0c500357bba2b72952500351ab28394dca500329ab22b7d483500329b0a2b7299a500351ab26072952500346b422b729525d5f29b6e2b729a9600329ab22b839ca50034aca62b66834500329be2ac8adf5500357c2ad472952500329ab22b66803500329b422b6fd525
  | 5, 2, 2 => 0x2d08adf55480d500329ab25c54803500329ab29fa0e2b500346c02905490c50033aab25c72952500329ab22b6a531500351b9eac94dca5d46ac94dca5484460034dd2b0f5490c5003298adca66824500357d2ae58ad0c500357c31ca5490c5ca6ac8adca6686360034aca6ac6685850033bb425c72952500357a965c729525
  | 5, 2, 3 => 0x329c3e167299a500329ab22b8010c500357d2ae78ada9500329c624772952500329ab25c66874500329b0a5c72952500329ab25c7281c500329bdae78adca5ca6aca0e2b7283d60034aca65c54834500329ab22b845bb50034aca6aca0e2b500329b422b799525003298adca09020500329b422b72992500329ab285729375
  | 5, 2, 4 => 0xca6f9ab22b87dbb6ca6f68adca548bc600329bcee7ab22b5d4729b9ed08adca600329c3ee7a350c5003298adca270245002ac8adca6680d500329ab22f72952500329b422b72818500329971ca548245d46ac94dca548bc600329b425c7299a5ca6ac971ca54863600329b96a98ad0c500329b9ebe8adca500329c5a2b729525
  | 5, 2, 5 => 0xca6aca0e2b859ca600329ab25c270745003297299a160345ca6ac8adca66807600357d2a2b54823500329b426b8adca500329b9eac971f5500329c2ad072952500329ab22b729995ca6ac8adf5668bc600357d2ad48ad4a500329b41521d0585ca6ac8adca668d1600329ab27b8adca5ca6e7b52bf8adca6ca6aca15ca548816
  | 5, 2, 6 => 0x329a0e2b728345ca70eab22b729a9600329ab1ca4e50c500329c26165490c500357d471972952500329b425c7289c50034d72952430125d0aac8adca65881600329b424572952500329ab22b4c90c5002ac971ca5480d500357d2ae7b522b50034aca6ac8ad985002f0ab22b7280d500357c262b5490c500329b422b7d5525
  | 5, 2, 7 => 0x329b9e2b7282d500329b422b7282a500337b422b72952500329b422b729915ca6e7b422b728bc6ca6ac971f5548bc600357b7eac8ad0c5002a68adca5490c500346ab22b7299f500329c3e8d9a90c500329ab1ca66845500357d2aac8ada8500329c922b729525ca6ac971ca548d1600329c3e4b729525ca6ac8adbb6a49c6
  | 5, 2, 8 => 0x351ab2537294c500329be22b7298b5002ac7295243059500357d2af9b9e2b500351d2aac94d525d5f4ab522b548bc6002ac8adca51d0c500329ab22b8217b500329be2d08adf5500329ab22b7299a500351ab29f94d52500351c7b0d7290c5ca6ac971ca54807600329b9e2b729a6500329ab28372858500342b422b729455
  | 5, 2, 9 => 0x357c2ae77290c50034aca6d08ad4a500357c2afd5490c500329ab25c72952500329bc2ac8adca500329b424272952500329ab1ca27045500329ab22b6f99a500329be22b729415ca6aca6a9072952600329ab22b7299c500351c36e77290c500329b7eac8acf55ca6ac8ae27729a860034aca6f68ad525d2b29b6eac8ada96
  | 5, 2, 10 => 0x329c52ac7289c500329ab2906a52d500329ab279971ca500329b9e2b7298f5002ac8ad9a1d00d500357b9edf8ad0c5002ac94dca5480150034aab2818ad5250034aca6ac57c585d2729b9eac8ad0c6d2b29b52bf8ad52600329b422b729885003298adca6691a500329c52f0ab1ca500329ab2976b59a500329c5a2b548745
  | 5, 2, 11 => 0x351c75ca5490c5d36ac94e2b729526d36aca2a2b72952600329be2ac971ca50022b729520900d500329b422b54864500357d2adf8ad0c5002d08adca6680d500357c2add7290c500329ab25c6f9525ca6f9ab22b6ec9c6ca6ac8adca6a0bc60034aca6e7b422b500329c022b7ad52500329ab2857299a500329ab22b7d57e5
  | 5, 2, 12 => 0x329971ca5491a5002c88adca548005002ac8adca548fb5d4729ab22b6eda9600329ab22b6e9a9500329b7eac98e2b500357c29ca5490850035194dca54834500351c366f7290c500357bc2c88adca500357d46e798dca500329ab25c72883500357c522b72952500351ab2949bd0c5002dfab22b4300d500347ab22b5490c5
  | 5, 2, 13 => 0x2d0971ca5480d500351c5f0d729525d5f29b9e628adca600329ab2857289c500329abe2b72952500351ab1ca548475002ac8adca57c0d500357c52ac72952500329b9eb58adca5003298adf5668345d2b29b422b548bc600329ab22b430a75002ac971521d00d500357bf6c98ad52500357c1ae78ad0c500357b222b7289c5
  | 5, 2, 14 => 0xca6e7ab25c8adbb6ca6e7ab25c935ca6003297295f16034500351d2b0d5490c500329ab22b548f9500329aa62a5490c500329ab1ca6691e500329ab22b66874500329ab1ca250585ca6ac8adca548fb600329be2ac8adbc500329ab1f5668585002d08adca2700d500357b722b6ed0c500329bd9ca54858500329ab22b829ca5
  | 5, 2, 15 => 0x34dab22b7299a5ca6ac9725b7295260034aca6ac8ada8500329ab22b72993500329ae22b7281c500329ab22b67074500329971f5548345003298adca54824500329be22b7293f500329c122b6e152500329b422b7299a500351c35ca5310c500329ab288729375ca7168adca5489c6ca6ac8adbb6a4bc600329ab22b7719a5
  | 5, 3, 0 => 0x329ab2948ad9a500329971ca0d02a500329ab25c54874500329bc2ac8ac74500329b9ed0728585ca6ac971ca668bc600329ab1ca57858500357c51ca5490c500329ab2377289c50030f7295243002500357d2b0a5490c500357b522b54803500357ca6f98adbb500329b422b72820500329b7eac8ad0c500329b422b805ca5
  | 5, 3, 1 => 0x329c02908050c500329bc2d08adca5003298ad524307a500329ab22b7281a500357d2ad4548585d4729be6ac8adbb600329ab25c77152500329be22b72824500329ab22b7295f5d5f2ab522b72952600342ca6aca15ca500329c362b7299a5003298adca54819500346ab22b6a52d5002ac729521140d500329ab2706ed0c5
  | 5, 3, 2 => 0x357d2ae78ad08500314ab1ca5480d500329b9eac8b5ca5d5f4ab9e2b430bc600357c462b72952500329ab22b84d75500329ab28584952500329b422b7289c500329ab1ca668af50034dab25c729525ca723b9eac8adca60034dc3dca548bc5ca6f8ab22b879ca60030d7295243001500329b425c72952500329ab22b721a95
  | 5, 3, 3 => 0x329bd2dfab22b500329b66905490c5002f8ab22b7280d500351c5a2b72952500329ab1ca58458500329be2d0971ca500329c365c72952500357d2ac98ad525002ac8ad9a0340a500329c97168adca500329b32ac8ad4a500357bbae78adca500329ab29497152500329b425172952500329ab22b6ed9a5ca6e7ab2858adca6
  | 5, 3, 4 => 0x34aca6ac9719a500329c5a838adca5ca6aca36538ad52600329b9e5c7293f500329ab25c728aa500351c5a63729525ca6ac8adbb430b4600329b422b6f1525ca6f9ab22b6ecbc6d5f29b9e5c8adca600351ca6aca0dca5002ac8adca20c0d500354c3dca5490c5003298adca6a034500329ab1ca548ea500342ab22b849965
  | 5, 3, 5 => 0xca6bfab22b7299a600329b422b7281c5ca6ac72952414ae6002ac971520340a500329b422b548035003298adca5010c500329b7eac8ada9500329ab27f72952500329ab25c6ed525002aca15ca5480d5ca6ac8adca668ae600329ab2857292d500329ab1ca6a058500329c621672952500351c5aac72952500329ab1ca548455
  | 5, 3, 6 => 0x354b522b72952500329ab25c7297e50034aca6d054858500329ab1ca5483c5003517295243013500329bda2b72937500329be6ac8adc85003298ad521d0245003298adca5480f500357d2ae08ad0c500329c52ac72952500329b422b66874500329ab22b7b552500329c5ae78adca5ca7168adca54844600329be2d08adbc5
  | 5, 3, 7 => 0xca7168adca548bc600351c59ca5490c500329ab22b728835003298adbb6a434500346c022b8050c500357d2aac8ad9a500329c86ac8adca500329ab22b7bd9a500329be2ac8adca50034aca6ac9709c500329ab22b7283d5003298adca0d02c5002ac8ad524480d5ca6ac971ca548ae600329ab22b6680a5ca6d08adca548636
  | 5, 3, 8 => 0x357c52c872952500329ab28d8ad9a500329b9ed08adf5500329b425c54874500329ab22b4301e500329ab22b6ed96500329ab22b729175d36ac8adca68552600329ab22b57c74500329b7ed4ab22b5002ac8ad5243076500329ab1ca548cb500329ba2ac8adca500329b8e2b6ed0c500329c8eac72952500357b222b729525
  | 5, 3, 9 => 0x329ab2a06c152500357d2aac971525ca6ac9f22b72952600329ab25c7bd525002d08adca5480d5ca6ac8ae277299a6ca6f8b422b879ca600329ab25c5480a5003298adca56434500329971ca66834500329ab28572952500329b422b270745ca6f68adca54881600329ab1bb6a4585002e7ab25c7280d500357c52d4729525
  | 5, 3, 10 => 0x329ab28d97152500329b427372937500342ab22b729965ca6ac8adca66860600357b9e2b43003500351c5a5372952500329ab25c8212d5002ac8adc35490c5ca6d08adf5548bc6ca6d4aee2b72952600357d2b0c5490c500357ca6f08adca5ca6d08adca548d1600329be6dfab22b500329bf6ac8ad9a500346b662b5490c5
  | 5, 3, 11 => 0x329ab283971ca500329ab25c7294a500357c6dca5490c500329c66166f952500329aeaac971ca50034dc3dca4309c500329b922b7290c500329ab22b549125ca6d08adca54807600329ab2905290c500320ab22b729525
  | 6, 0, 0 => 0x329ab25c7d552431800ca6ac8adca6d19a6002ac7295243058035800d2b29ab22b6a52d600329ab29072952431b29b52ac8adca548217ca6ac8adca6a52d1d1c00ca700b422b729526003298adca4e10c0d1800ca6ac8ad52430df600329ab22b729a9349800ca6ac8adca65d376002e7ab22b6ed0c035800ca6d48adca27034600329b422b72952035800ca6ac8adca549016
  | 6, 0, 1 => 0x329ab26f9562b729800d2afcab22b5490c600329b122b729523d5800ca6ac971ca548c36ca6ac8adca549052f9c00ca6ac98dca54858600351ca6ac971ca549b45ca6e7ab22b7290c70033bab22b728f5271800ca673729374303460034aca6ac8ad9e549800ca6ac8ade972952600329b9eac98e2b6ed800d2aac8ada95480d600329b522b728ee271800ca6e7b422b7290c6
  | 6, 0, 2 => 0x329b9ec8ab22b729800ca6ac9ca2b7290c600342ca62b729a90d1800ca6ddab22b43074600329ab22b81da9549b4aca6ac9c62b5290c700343ab22b72996549800ca6ac8adf54309c60034aca6e7ab22b409800ca6ac8da2b7295260034db9eac8adca431800ca6fdb52ac8ad52600329ab22b821bb431800ca6ac9aa2b729a9600329ab22b729523f9800d5f29be62b729526
  | 6, 0, 3 => 0x2ac8adf5548f5035800d0aac8adca65d45600329ab273875ca431800ca6aca7e538ad526ca6ac8adca5490c2c1c00ca6ac8adca30c9c600329b52ac7289c161800ca6ac8adca668bc600329ab22b5490f00d800d0b29b8e2b7290c6ccb29ab22b72952431c00d5f0a8adca5490c600329b9ed4ab22b729800ca71ec362b7290c600329ab22b54923431800d470dab1ca5490c6
  | 6, 0, 4 => 0x34aca6ac8ad520a1800cbaac8ad524300d600329ab22b805ca2f1800ca6aca41524b50c6ca6aca5dad5490c1d1c00d2b29ab2538ad52600000ca6e7ab25c729400d2b29ab28a8ad52600357d2ad48ad52431b29b52ac8adca54860700329b9e2b728bc0d1800ca6ac8ade6548f5600342ca6ac8adca659800d2b29ab22b7b152600329ab29778dad549800ca6ac8adca648f56
  | 6, 0, 5 => 0x351ca6ac98dca271800d5f29b9e2b728f5600329ab25c729524b5800ca6ac8adca5491c60032eca6ac98e2b549800ca6aca41be5490c600329ab22b72994549800ca6ac8adca270446ca6ac9022b72952129c00d0b29ab1ca6a458600351ab22172952431800ca6ac9c1ca5490c600329ab22b72952481800ca6ac8ad5242074600329ab26f8adca6a5800ca6e38adca548f56
  | 6, 0, 6 => 0x329ab22b72952475800ca6e7ab1ca2f058600000ca6d08adca549400ca70db9e2b7290c600329ab22b7e5ca4318008adca548340a00d600329ab26a8ad0c1d1800ca6ac8ae1265952600329c6aac8adca431800ca6ac8adca4a10c6002ac8adca6a40d025800ca719b9eac8adca600329ab22b549211d1b29c66ac8adca54844700329ab2978adca669800ca6e7ab2948ad0c6
  | 6, 0, 7 => 0x329ab25c7299a3d5800ca703b22ac8ad526ca6ac8adca5490c199f4aca6ac8ad52408bc700329ab2907b1ca549b4dab22b72952430bc700329b422b72952421800ca6ac971ca6d1526ca6ac8adca5490c019c00ca6d08adca54937600357c2aac72952431800d5f0aa95ca5490c600329c028b8ad52431800ca6ddb52ac8adca6ca6d08adca5490c2f1c00ca6ac8adca548f76
  | 6, 0, 8 => 0x3298adca5490c0d1800ca6f68adca6a5526d4729ab22b6ed52431c00ca6ac9be2b430746003298adca548810d1800ca6ac8adba5490c600329be6e7ab22b729800ca6c9ab22b7289c600329ab22b7298f549800d1aac98e2b729526003298ad523d4740d1b29b52ac8adca548bc700329c022b6d1a9549800ca703b52ac8ad52600329ab22b72952089b29b22ac8adca548bc7
  | 6, 0, 9 => 0x329c3dca5490c175b29ab22b7296e5490c700329ab22b72952225800d2b29b42ac8ad52600329ab22b7299a62d800ca6ac7295247c4a6d4729b9eac8adca3d5c00d2ad4ab22b5480d6003298adf6548de0d1800d36ac9aa2b7290c600329ab22b7299a379800ca6ac971ca548bc60034aca6ac9562b549800ca6ac8adae5490c600329ab22b729a9511800ca6ac8adca639526
  | 6, 0, 10 => 0xca6f8b422b729400ab2637295239c0d600329b46ac8adca549800ca71bb9eac7290c600329b9eac8adbb431b29c66ac8adca548bc7ca6aca522b5490c2f1c00ca6ac548f51d0586d5f51ab22b72952421c00ca70faa9ca5490c600329b52ac8ae07549800ca6ac8adca2f09c600329ab22b7299a549800ca6d4ab26a8adca600329ab2408adca549800ca6aca322b5490c6
  | 6, 0, 11 => 0x2e7ab22b4300d029800ca6ac8adca548e26d5f29b522b7295208dc00ca6ac7d9523785860034aca6ac8ada9549b29ab22b72952430c0700342ab26e8adca431800ca6aca5e5c72952600329c2aac729523d5800ca6ac8adca5e152600329ab22b72964431800ca6ac7295243058600329ab29789952431800ca6ac8adda548bc6ca70d8adca5490c2f1c00ca6ac72952204586
  | 6, 0, 12 => 0xca6aca2a2b859ca549c00ca6308adca548346d1b29ab2638adca549c00ca6d0729523d4586003298adca6a52d0d1800ca6ac8adca6a573600329b52ac9be2b729800ca6d9ab22b729a9600329ab2968ad52431800ab22b729924300d600329ab22b72953431800ca6bf8adca548b2600329ab263901ca549800ca6ac8adca54919600357d46ac98dca549800ca6ac9262b729526
  | 6, 0, 13 => 0x329b422b729c2549800b8e2b729524300d600336ab22b72952431800ca6ac8adf5548f5600329ab22b729964b5800ca6e7ab22b6a4746ca6ac8adca5490c2d1c00ca6ac98e2b729926ca6f9ab22b729522f1c00ca6ac8adca6a10c600329b8e2b7292d4318008adca6a5520d00d6ca6ac94e2b859ca549c00ca6ac8adca6a54c6003298adbe5490c0d1800ca62b7292f430346
  | 6, 0, 14 => 0x32eca6ac8ad52431800d5ec9a962b72952600329ab22b7299a1d1800ca6e398e2b72952600357b9e2b7290c035800ca6ac915ca548f56ca6e78adca4fd0c2f1c00ca6ac8adca59d0c6002ac8adca65952035800ca6ac8adca5481b600329ab23a8adca431800ca6ac8ade472952600329ad22b5490c1c1b29ab22b7b1ca54866700329ab22b729521a9800afeac8adca5480d6
  | 6, 0, 15 => 0x3298adec729520d1800ca6f8ab22b7299a600329ad6ac8adca549800d2b29ab22b548b7600329ab2949be2b431800ca6ac729a94b458600329ab25c8adca669b29ab22b72952430cd700329ab25c72952379800ca6ac8ade3548746ca6ac8adca5490c195c00d5b29ab2265490c600329ab25c728f5271800ca71d8adca5490c600000d2b29ab22b669400d2aac8adc26a5526
  | 6, 1, 0 => 0x329ab22b72952381800ca6976b55243034600329c02d48adb4549800d2b29ab22b5390c60032994e2b729520d1800ca70d9be2b7290c600329ab1ca548e1161800ab1ca6a5521600d6ca6bdab22b72952431c00ca68a8adca54834600329ab1be5490c161800ca6ac8adca548d7600329ab290729a9549800d5f29b9e638adca600329b1a2b72952431800d5f29b522b548746
  | 6, 1, 1 => 0x329ab22b729913d5b29b9eac8adca3d4bc700357a962b729522f1800ca6ac971ca5490560034aca6cdab22b549800d2b29ab22b5cd52600332ab22b729522ddb4aca6ac8ae266a5527ca6e7ab22b7290c2b9c00ca62b729520d028600329ab22b7299a20d800ca6ac8adca6a4096ca6ac8adbb5490c2f1f57ca6ac98a2b72952700329bc2ac8adca549800d2b298ad0c0d02a6
  | 6, 1, 2 => 0x342ab22b729453d5800d2b29b422b5490c60032998e2b548740d1800ca6ac8adca4149c6ccb29ab22b729a9549c00ca6ac7b1ca548586002ac98dca5480d02d800ab22b729524580d600346ab22b72952431b29b9eac93e2b875ca700329ab22b728f50a9800ca6d48adca5490860022b5490c1d034035800ca6ac8ad4c43074600351ab255885ca549800cdeac8adca548f56
  | 6, 1, 3 => 0x34aca6c8ab22b549b29b9ebfab22b7290c700329ab22b7295211d800ca6ac8ad521d0236002ac8adca2708b035800d374aab22b5490c600329ab1ca548580a1800ab22b729524500d6d36ac8adca5490c1d1f57cfaac8adca5490c700329ab25372952161b29ab22b7296f430bc700329b7eac8adca431800ca6aca29ca548586ca6e7b52ac8adca08dc00ca6aca122b729526
  | 6, 1, 4 => 0xca6ac8adca548f5331c00ca6ac971ca5487460030aab1ca5490c035800ca6ac98d521d05860034aca62b548bc0d1800ca702ab22b72952600329b422b72952161800ab22b729523fc0d600357d2aac8ad4a431800d46ac885ca6a552600329c5f0d8adca549800ab152430741600d60034aca6d4ab22b549800ca6ac9c1ca6a552600329ab22b548bc00d800ca6aca4152430746
  | 6, 1, 5 => 0x329ab22a72952431800ca70aab263729526d5f51d2aac8ad52431f29be6e7ab22b87dca700329b422b729520d1800b56ac8adca5480d600329ab22b729522e1800ca6ac8adca2f01c6002d48adca54834035800ca6d4ab22b7294c600346ab22b5492d431800ca6318adca5490c6003299562b729520d18000034aca6ac97152500329b622b72952431800ca6ac8adca4089c6
  | 6, 1, 6 => 0xca6dbab2738adca431c00ca6ac8adc85490c600329b9eac8ad0c029800ca6d08adca548ee600329ab22b72987431800ca6ac971ca6c152600329ab22b729a92a1800b522b729523b80d6d2b29ab2408ad52431c00ca6e7b52ac8ac746ca6e7ab2638adca111f29ab22b7295245807700329ab25f8adca549800ca6ac8adbd5490c600329ab2637295239d800ca6c48adca5490c6
  | 6, 1, 7 => 0x329ab22b79952431b29b9eac98e2b7292d70034aca6ac548bc161800ca6ac8ad5243052600329ab22b72992431800d2b29c362b5490c6002ac8adf55490c035800ca6ac8adca6a4a660034aab22b5490c0cd800ca6ac98dde72952600329ab263891ca549800d2ad4ab22b70952600329c7eac875ca431800d0729b9e2b7290c60034aca719ab22b549800ca6ac9722b7289c6
  | 6, 1, 8 => 0x329ab2a18adb1549800cc329ab22b729a9600329ab2638adf5549800d5f4ab9eac8ad0c6002ac8adca548c3035800b52ac729521600d6003298adca6a5520d1800ca6ac9c15243074600329ab22b549201d1800ca6d4ab2907295260032eca6ac8ad523e1800ca6ac8adca548fc600329ab25572952161800ca6d08adca548d6600329ab1d15490c161800ca6ac8adca548506
  | 6, 1, 9 => 0x357ca6e78adca43180000329b422b5487450034aca6ac8ad4a3d5800ca6ac8adca5490f600329ab22b72996549800ca6ac8adca54927600329afeac8adca549800d1aac8adec72952600329b8e2b72952431800ca6ac8ae167299a600329ab22b7290c105800ca6d0ab1ca54858600329ab242729523d5800ca6ac8adbb6a50c600329ab22b72952495800d46ac88552430746
  | 6, 1, 10 => 0x34aca6e78ad3f431800ca6e7ab28d8ad0c600329ab1ca6a552161800d46ac98dca5480d600329ab22b729522e5b32ca6d4ab22b72952700329b9eac8adbb6a5b57ca6e78adca4dd0c7002ac8adca54844035800d2b29ab22b675526002ac8adca54916021800ca6ac8adca549076d4729ab22b7294a431c00ca6acaa62b5290c60034aca6f9ab22b549800ca6ac8adca548f66
  | 6, 1, 11 => 0xca6ac8adca6415221dc00ca62b5490c1d034600329b52ac9c1ca549b29ab22b5490c2f00a7ca6e7ab22b729a9271c00ca6ac98e2b7282a600329ab25c7299a431800ca6ac8adca4602a600329be6e7ab22b1d1800ca6ac8adca4a48b6003298adca548b70d1b29b9eac98e2b728bc700329ab1ca54858159800003298adca66834500329ab22b729883d5800ab22b7290c0a80d6
  | 6, 1, 12 => 0xd5f4aab22b5490c2f1c00b26ac8adca5480d600329ab22b831ca549800ca6ac9022b54874600329ab22b72952489800d2b29b9eac8acf5600357ca6dd8adca431800ca62b7297354834600329b2eac8adca549800ca6ac98dca5480b600329ab22b72952459800d0aac98e2b729456002ac8adcb5490c029800ca6ac8adca548f0600351b52ac885ca549800ca6ac729a958c586
  | 6, 1, 13 => 0x329ab25c859ca549800ca6ac8ad523d464600329c3e16729522f1800d5f4aab22b5490860032eca6ac8ada9549800ca6ac729522dc586002ac8adca668f5035800ca6ac8adca2708b600329ab22b72952211800ca6ac8adca54914600329ab2657295243180000329ab1ca66858500329ab22b2f09c1d1800ca6ac8adca69552600329ab22b7299a4fd800ca6ac8ad9a548746
  | 6, 1, 14 => 0x2ac8adca548bc035800ca6ac8adbb5150c600000d370f72952431400d362b7295243034600329ac2ac72952161b29ab2638adca548cc70033dab22b72952431800ca6ac8adca548ff600329bf6e7ab22b431800ca5ca430580d02a600351ab29488552431800ca6ac8adca6a52a6d5f29ab22b729a94ddc00ca6ac8ad6443074600329ab15243074161800ca6ac8ad52408036
  | 6, 1, 15 => 0x329ab22b72997271800ca6d48adca548ee6ca6e7ab22b7290c181c00ca6d5ab22b72952600329ab1ca27058129800ca6ac8ad5443003600329b522b729520d1b29ab28d8ad52430bc700329b422b7299a549800d2b29ab22b5490a600329b9eac8adca129800ca6c88adca54834600329ab1ca5cd52161800ca70aab1ca5490c600351c362172952431800d2b298ad52408346
  | 6, 2, 0 => 0xd2b29ab22b5490c2b9c00d5f51c3dca5490c600329ab22b59d0c1d1800ca6ac8adf55490c6d5f29bee2b72952431c00ca6ac92e2b72952600329ab22b8214a431b29ab22b7294a430bc700000ca65c729520d1400ca6dfab22b5490c600329ab22b79552431800ceeac8adca548f5600346ab22b729a954980000329ab2838adca500329ab22b729523bd800ca6d072952430586
  | 6, 2, 1 => 0x329ab24572952431800ca6ac8adca548c3600329bf6ddab22b431800ca6d4ab1ca5485860034aab22b5290c035800ca6c8ab1ca54858600329b9ed4ab22b6edb4aca6ac8ad523d4bc7d5f29ab25c8adca549c00ca6ac8adca6a4d3600329ab28572996549b29ab22b72952430ba70034aca6ac54902161800ca6ac8edca43092600329ab28d9aa2b431800d36ac72952430586
  | 6, 2, 2 => 0x329ab25c729524fd800ca6ac8ae075290c6d2b29b52ac8ad5208dc00ca6ac8adca6295260034aca6ac98e2b529800ca6ac8adca4dc81600329b3aac8adca549800ca5ca548bc16034600329b422b7d5523d5800ca6d49222b729526ca6ac8ae2772952421c00ca6ac971ca4309c600329c662b729520d1b29ab2538adca6b552700329ab273729372f1800ca6948ad52430346
  | 6, 2, 3 => 0x329ab22b72991431800ca6ac8adbd6a5526ca6e7ab22b7290c2f1c00d4729ab263729526d2b29afeac8ad52431c00ca6ac8adca548446002ac8ad524b90c035800ca6ac98a2b72952600351ab1ca5490c169b29bf6ac8ad52430bc70034dca70f72952431800ab22b729523d4b76002ac971ca548f5035800ca6b3ab22b5490c6003298ad521d0340a1b42ca6ac8adca6a4817
  | 6, 2, 4 => 0xca6ac9c1ca5490c271c00ca6f9ab22b6ed0c600329b9eac8adca421800ca700aa62b5490c600329be62b729520d1800ca719ab1ca54858600329ab22b7290c0a9800ca6ac9322b7289c6002ac8adca3d49c035800ab62b729524300c600329ab2945490c161800ca6ac8adca4ccbc6002ac8ad5245874035800ca6ac8adca57d52600346ab22b5490c1d1b29ab22b729522f04a7
  | 6, 2, 5 => 0x329ab22b72986271800ca71698e2b72952600329c1aac8ad52431b29b26ac8adca54825700329ab22b729a9649b4fca6e7ab22b7290c70034ab9eac8ad0c035b57ca70f89dca5490c700342ab22b72945431800ca7199222b72952600329abaac8adca549800cbb29b52ac8ad5260032eab22b5490c00d800ca6ac7495243051600329ab22b74d0c271800ca70d72952430586
  | 6, 2, 6 => 0x329bdeac8adca549800ca716ab22b72952600329ab24a8adca549800ca6c9ab22b72952600329be6e7ab22b6ed800d66c8ab22b72952600329b8e2b729a9549800ca6ac8adca5488d600329b9eac8ae07431800ca6ac8adca66980600329ab22b825ca549800d2b29b9eac98e2b600329b422b72952271800ab22b729524140d60034aca6ac8ad5240db4aca6ac98e2b548447
  | 6, 2, 7 => 0x329ab22b72990271800d2b29ab2598ad52600346b52ac8adca549800ca6e78adca3d434600329ab263548e71d1800ca6ac8adca6a4d16ca6ac8adca5490c331c00ca6d08adca548e76ca6ddab22b7290c2f1c00ca6ac8adca668f5600357ca6e78adca6a5800ca62b6ed5243034600329ab2a48ad2d431800ca6ac8adca668e6600329be6ac72952161800ab22b729a94dc0d6
  | 6, 2, 8 => 0x2a58adca5490c001b29ab22b761ca5490c700329ab28a8adca4dd800ca6ac8ad9243074600329ab22b7290c1b5800ca6ac8adca575526002ac8adca54902035800ca6ac8adca4301f600329ab22b729522f1800ca6ac8ae01728f56ca6f9b9eac8adca271c00d5f51b522b72952600329ab1ca5490c24d800ca6e77293f4305860022b5490c0d00d029800ca6e7ab22b7350c6
  | 6, 2, 9 => 0x2ac8adca5150c015800ca6ac8adca5f09c6002ac5490c1600d029800ab25c8adca5480d600329afeac8ad521d1b29ab28d8ad5243074700329b8e2b5490c1d1800ca6e7ab1ca3d4586ca6e7ab22b875ca3d5f29ab22b7299a5489c7ca6ac8adca4e90c2f1c00ca62b6a5521d0346ca6ac8adca549082f1c00ca6ac6ed5243058600357a962b7290c271800d0b29ab22b729976
  | 6, 2, 10 => 0x329b52ac8adbd549800ca700b9e2b6d10c6ca6ac8adca5290c1d1c00ca6aca7a90729526d2b29ab22b6a552271c00d2b29aeaac8ad0c6ca6ac8ae075490c2f1c00ca62b72952430136d4729b9eac8adca6a5c00d5f29b9e2b430746d2b29ab2638ad522f1f29ab26a8adca430bc700329ab24272952431b29b9eac8adbb4309c700329ab22b659521d1b29ab23b8adca6a5527
  | 6, 2, 11 => 0x329ab22b6f9522f1800ca6ac971ca548e660034bca6ac8ad52409800ca6ac8adca669756ca6ac8adca6a52d205c00d5f298adca548236d5f29b522b89dca549c00ca6ac8adca6b59a600329ab22b5a152431800ca6aca825c72952600329ab22b4309c00d800ca6ac6a5521d058600329ab27e8adca549800ca6ac8adca0a82860034aca6ac8ad4a431800ca6ac8adca270956
  | 6, 2, 12 => 0x329ab22b549161d1800ca6e3b522b72952600329ab22b7290c269800d2aac8ae055490c6002ac98e2b7289c035800ca6ac8adf67299a6ca6ac89dca54937431c00d2b29ab22b68152600329ab22b5492e431b29ab26f8adca430bc700329ab22b72988431800ca6d0ab22b7d552600329ab25c729523d5800d2b298ad0c27034600329c2aac729a9549800ca6d4ab22b729926
  | 6, 2, 13 => 0x329ab22b7d5a9549800d5ee7b722b7290c600329ba6ac8adca549800ca6aca022b72952600329c5a2b72952431800d5f29b9ed48adca600329ab2828adca549800ca6edab22b72952600329ab22b549221d1800d2aac8adc25290c600329b82ac8adca431800ca6e7ab22b78dca600329ab22b7d552375800ca6e78adca4302a600329ab22b728f5271800ca6ab8adca5490c6
  | 6, 2, 14 => 0x329ab22b72952415800d3329ab22b5290c6ca70fab22b729a94b5c00ca6aca5dad548bc600342ca6d08adca549800ca6f1b76ac8adca6003298adca5710c0a9800d2b29ab10c270586ca6aca2a2b72952205f48ca6e7ab22b7290c700329ab22b2708b1d180000351ab253729525ca6ac8adca5490c1d5c00d2b29ab22b5484a60034aca6e7ab22b431800d2b29b32ac8ad526
  | 6, 2, 15 => 0x329ab251729523d5800ca6ac98e2b7299a600329ab22b729a94dd800d4aac94e2b72952600329c2aac5490c1d1800ca6f9ab22b6f5526002ac8ad522f074035800d5f29ab22b729a86002e78adca43034035800ca6ac8ad523fc74600329ab22b5490c191800ca6ac8adca6a4926002ac8adca6690c035b4aca6ac8ad524306070034aca6ac8ad9e529b4aca6e7ab22b4dd0c7
  | 6, 3, 0 => 0x329ab25c72952115800ca6d48ad523b874600329ab2638ae01729800ca62b5490c0d00a600329ab2a58adca669800ca6ac7295f1604a6ca6e7ab2638adca6edf29ab22b72952430be700329b9e638adca0d1800ca6d48ad521d0346002ac8ae017290c035800ca62b72952430976002ac8adca5488b03580000329bda2b72952500329ab2906b552431800ca6dbab22b729a96
  | 6, 3, 1 => 0xca6ac8adca5ad52431c00ca6ac8adca549026ca6ac8adca548d122dc00d2b29b76ac8ad0c6ca6d9ab2638adca549c00ca6ac8adca6a42a600329ab22b729521ad800ca6e7ab22b72823600357ab22b5490c00d800ca6ac98dca5490560033bab22b548f51d1800ca6ac8adca358816ca6e7ab22b729a92f1c00d2ae7ab22b7090c600000ca6ac8adf5669400ca6ac971ca6b5526
  | 6, 3, 2 => 0x329ab25c7d9ca549800ca6ac8adca54906600329ab22b72966431800ca6feab22b5490c600329ab24f8adca549b3eca6aca5e2b5490c7ca6ac8ade3729522f1c00ca6ac8ba2b72952600342ab22b729a9515800ca6ac8ae087299a600329ab2738adbb431800d5f4a8ad5243034600329ab22b729974b5800ab1ca548581280d6002e7ab1ca43058035800ca6e7ab2907290c6
  | 6, 3, 3 => 0x329ab25c8adca549800ca6ac8e22b7289c6d2b29ab22b5490c2f1c00ca6ac8adca5510c600357ca6f9b9e2b729800ca6ac8ae25729a9600351ca6ac94dca549800ca6e7ab263728586ca6e7ab2638ae1d729c00ab22b729975480d600329ab22b548c31d1800ca62b729524301d600329b52ac54874161b57ca6d48adca548bc700351ca6aca29ca549800b522b729520340c6
  | 6, 3, 4 => 0x329b422b7d552431800ca62b8212d43034600329b9e688adca431b32ca6e7ab22b7290c700329ab22b7295223d800ca6aca1a707295260034aca6ac8ad52421800d2b29ab25a8ad52600329c2ad4ab1ca549800ca6ac9cdca5310c6ca6ac8adca5490c21dc00ceed08adca548f5600357a962b729523d5800ca6ac8add772952600329ab15243058029800ca6f8ab22b729526
  | 6, 3, 5 => 0x329b422b7295230d800d4729ab263548746ca6ac8adca6a552331c00ab25c729524300d600329c3e167290c271800d4729b422b72952600344ab22b72952431800d5f4aab15243058600329a362b5490c0d1800ca6ac8ad521d044600329c5a538adca549800ca6ac8adca65552600329ab22b7290c13db29ab22b7294c430bc700329ab22b7295220d800ca6ac8adca548fd6
  | 6, 3, 6 => 0x329b52ac8adf5549800ca6e7ab2707290c6002ac8adca6a4d6035800ca6ac98e5c72952600329aea2b7290c0d1800d5f29b9e2b6ed0c600342ab22b7290c281800ca707ab22b6ed0c6003298adca4fd0c071800ca6ac8ad0c1d02a600329bbaac8adca54980000329ab1ca57c58500329b52bf8adca549800ca6ac8adca54817600329ab22b70552431800d2b29ab26a8ad0c6
  | 6, 3, 7 => 0x329ab2a5971ca549800ca6ac8212d4305860034aca6d2ab22b549800ca6ac8adca5484c6ca6e38adca5490c271c00ca6ac8adee72952600342ab22b5150c1d1800ca6ac8ad523d403600329ab2618adca549800ab22b7290c2700d6ca6ac8adca6a552205c00ca62b7294a43034600351b9eac885ca431800ca6ac7293043058600329c3e4c859ca549800ceaac8adca548f56
  | 6, 3, 8 => 0x329ab22b729a7549800d2aac8adf35490c600329ab22b751ca431800ca6aca355243058600329c3e2772952431800ca6ac8adca4309e6002ac9322b7295203580000329b9ed08adca50034aca62b548f50d1b51ca6f9b9eac8adca700000ca6ac971f5549400ca6ac98e2b7289c6ca6ac8adca65952271f29ab29072952430bc7ca6ac98e2b72952291c00ca6ac8adca430426
  | 6, 3, 9 => 0x329ab22b668f51d1800ca6d08adca5492d60034aca6e5ab22b431800ca6ac9720872952600329aeaac7290c161b29ab24072952430ae7ca6ac8adca5490c2d9c00ca6ac8adca6a53d600329ab1ca548d9161800ca70cab1ca5490c600329b26ac8ad521d1800d4729ab25572952600329b0a2b729523d5800ca6ac8adca3d41c60034aca6ac9be2b431800ca6fb8adb45490c6
  | 6, 3, 10 => 0xd5f4ab522b549751ca6e7ab22b6ed0c70034aca6ac548f5161800ca6d4ab22b7282a600329ab22b7299a431800ab22b72952430026d0329b9eac8adca431c00d2b29ab22b6a54a600338ab22b72952431800ca715ab22b7295260033bab2538adca549800ca6fd8ad52430346ca6e7b52ac8adca2f1c00ab22b729865480d60033fab22b72952431800ca6ac7294a430586
  | 6, 3, 11 => 0x329b422b7299a3d5800ab22b7295243004600329ab22b729a9521b29ab22b729523d463700329ab22b805ca431800ca6ac8adca5488b600342b52ac8adca515800ca62b728bc0d02a600329ab2818adca549800ca6d08adca6d1526003297290c270580d1800ca6ac8ad522f074600329ab2976f952431800ab22b549160340a6003298adca5484a0d1800ca6e78adca430346
  | 6, 3, 12 => 0x329b422b729522f1800ca6ac9cdca61937600342ab22b72996549800ca6ac7295230caf600329ab22b77dca549800ca6b8ab22b7289c600329ab1524c50c161800ca6fdab15243058600329ab22b7289c261800ca6e7ab22b7299a6003298adca548f5091b29b9eac8ae297290c7002ac8adca64152035800ca6e7ab2408adca6ca6ac9c1ca5490c2f1f29c022b6d152430747
  | 6, 3, 13 => 0x329ab27081d52431b29ab263901ca54844700329ab2737290c299800ca6ac8adca6a56960034dab22b729522f1800ca6ac8adca30caa600329ab22b72997549800ca6f9ab22b72937600329b522b72952031b29b52ac8adca548cc70034aca6e7ab22b6a5b30ca6ac98e2b72952700329c3eac8adca669800ca6ac729521604a600329b9eac7290c161b29b9eac8ae1d7290c7
  | 6, 3, 14 => 0xca6e7ab22b7290c2d1c00ca6ac971523d474600357d2b29b522b549b29be6e7ab22b728bc70034aab22b5490c1dd800ca6d48adca548c860034aca6ac8ade3549b29ab23c8adca5490c7cc729ab22b72952431c00d2b29ab22b7299a600329ab22b8052d431800ab22b7297c5480d600357a96638adca549800ca6ac8ae08430a8600329b762b7290c0d1800ca6ac8adca548666
  | 6, 3, 15 => 0x329ab22b3d49c1d1800cbb29b9eac8ad0c600329c4aac8adca549800ca6ac8adca5b952600329beeaca5d52431800ca62b72952420346002ac8ad524300d00d800ca6ac8ad694306c600329ab25c72952431800ca6e7ab22b7281b600329b522b7298c549800ca6f0ab22b7290c6ca6ac8adca6a552179c00ca700a41b45490c600329b9eac8adf53d5800ca6d0a5e2b729526
  | 6, 4, 0 => 0x329ab22b7295209d800d1aac8adad5490c6002ac8adca548f501d800ca6aca522b548bc600329ab22b7290c271800ca705ab22b6e552600329b3eac8adca549b29ab22b7299a548bc700329ab22b7289c205800ca70f859ca548f560034a8ad5243034035800ca6ac98e2b5480360034aca6ac8ad4c431800ca6ac8adca6a4d6600329b76ac7290c161800d46ac9be217290c6
  | 6, 4, 1 => 0xca6ac72952430e72b9c00cf2ac8adca5490c60034aca6638ad520d1b29b9eac8adbb430bc7003298adb45490c055800ca70d8adca548bc600329ab22b7d8de271800d2b29b52ac8ad4a600000d470d72952431400ab22b7290c0700d600329ab2408adca4e9800d5ea98adca5490c600329ab22b805ec729800ca66a8adca43034600329b425c729523d5800d5f088adca5490c6
  | 6, 4, 2 => 0x34aca6ac8ad5208d800ca6ac7295242058600329ab22b74d52431800ca6d08adca3d49c600329ab22b7298d549b4aca6ac8ada9548bc700329ab2638adca071800ca6ac8adca548c0600329ab22b549051d1800ca6ac9322b729526002ac8adca548f5035800ca6e78adca0d028600329ab22b76952431800ca62b81d5243034600329b9eac971ca549800ca6ac8adca4309b6
  | 6, 4, 3 => 0xca6ac8adca548f5345c00d5f51b9e2b7290c60034aab15243058035800ca6ac8adca3e89c600329ab22b7294b431b29ab22b729a95ccbc7002e7ab22b72916035800ca6ac8adf27295260034aca6aca4152431800d1ae7ab22b7290c600329c3eac971ca549b29ab29072952430747ca6ac98e40729522f1c00ca6ac8adca5410c600329ab22b6a5371d1800ca6d08adca548de6
  | 6, 4, 4 => 0x329b422b72952505b29ab22b7d5523d4bc700329ab2075490c161800d2b29ab25c72952600329ab263875ca549800ca6ac8adca548bb60034aca6ac98d52161800ca6ac8adca5810c6003299be2b7290c0d1800ca6ac8adca548856ca6f9ab22b72952205c00ca6ac9a9ca43058600329ab25172952431800ca6ac8adca61952600354ab22b7295243180000329ab22b729a85
  | 6, 4, 5 => 0x329ab273729373d5800d2b29b9ed4ab22b600329ab22b5490c185b29b52bf8adca54823700329be62b7298c549800ce729ab263729526003298adca569520d1800ca6e78adca4fcbc600329c26ac8ad52431b29ab2638adca548637002ac8adca54913035800ca6ac8ad5240874600329ab22b54916029800ca6ac8adca6a108600329ab1ca5490c101800ca6ac8adca5c9526
  | 6, 4, 6 => 0x329af6ac8adca549b34ca6ac8adca5490c700329729523d4580d1b29ab22b729523d4077ca6ac8adca5490c119c00d4729c66ac72952600329ab22b5990c1d1800ca6ac8adca6415260034ad02ac8ad52431800ca6ac8ad5243072600000d5f0a72952431400ab22b729a92700d6d2b32ca6ac8ad52431c00ca6ac9762b72952600329ab22b6f90c271800ca704b422b729526
  | 6, 4, 7 => 0x34aca6ac9c152431800ca6ac8adca54832600329b9eac8adbd431800ca6ac7295216049600329b9eac98dca39d800ca6ac9725372952600349ca6ac8ad52431800ca6ac8adca54824600329ab26f7290c161800ca6ac9722b54874600329ab22b6ed522f1b29ab28d8ad524303a700329b42ac8adca669800ca6ac8adca54843600329c7eac8adbb431800d4729c35ca5490c6
  | 6, 4, 8 => 0x329ab22b728e9271b46ab22b72952430bc700329ab2976b50c271b57d4729b9e2b7290c700329ab2538adca271800ca6aca2a2b7289c6d5f29b9e2b89dca431c00ca6e7ab22b7210c600329ab22b7299a375800ca6ac8adf26f952600329ab2788adca549800ca6ac8adec7289c6002ac8ad522f00d029800d5ea58adca5490c600351d2aac88552431b29c3ed98adca5490c7
  | 6, 4, 9 => 0x329ab22b835ca431800ca6baab22b728f0600329b9e2b729a90d1800cef29ab22b7299a600329be2d08adca549800ceec8ab22b72952600329b425c8adca549800d02ac8adca5150c600329ab22b7296f2f1800d46ac885ca5310c600329ab22b7289c0a1800ca6ac8adca6a59a600329ab2707294c4318000034aca6d08ad52500329ab22b7297c549800ca6d08adca548746
  | 6, 4, 10 => 0x3298ade3729520d1b4aca6d4ab22b548bc700329ab2638ac9c1d1800ca62b7395243034600329ab22b5490c00d800d5f29c29ca5490c600329b9eac8adca659800ca6ac729523d4456ca70fab22b6ed52431c00c3e16729524300d600329c01b45490c161800ca6e7afeac8adca600329ab22b805ca6a5800ca6e7b8e2b7290c600329ab22b72952255800ab22b4309c1d00d6
  | 6, 4, 11 => 0xca70fb9eac875ca431c00ab2638adca5480d600329b0a2b72952431800ca6ac8adca4301c6d5f29b9e2b7292d431c00ca6d08adca6e152600329b9eac729a9161b29b9eac8ae1d729a97003298adca548e80d1800d2b298ad5243034600329bbeac8adca549800ca70f98e1672952600329ab22b729a93c9800d0b29ab22b72881600329c3e8b72952431800d2b29be6e7ab22b6
  | 6, 4, 12 => 0x329b9e2b430740d1800ca6ac78dca54858600329ab22b7290c361800ca718ab25c7295260034aca6ac8acbc271800ca62b729520d02d60034aca6ac8ad9a549800ca6ac8ad9a43074600329ab22b7290c189800ca62b7294c43034600329ab22972952431800ca6ac8adca548f5600329b42ac971ca549800ca6ac971ca5493b60034aca6ac9022b549b29ab2637295239cbc7
  | 6, 4, 13 => 0x34aca6ac5490c161800ca6e7ab22b72916600329ab22b8050c1d1b2cca6ac98e2b72952700329ab22b885ca669800ca6ac8adca54904600329b42ac8adca271b29ab22b72992430bc700329ab22b5488b1d1b48ca6e7ab22b6ed0c700329ab2849be2b729800b52ac8adca2700d600357ca6d472952161800ab22b7095243003600329ab22b84952431800ca6ac9562b7289c6
  | 6, 4, 14 => 0x2ac885ca5490c005800ca6d08adca6690c6ca6e38adca5490c2f1c00ca6ac8adca61552600329ab25c729a9549800ca62b729520d0236ca6ac8adca5490c18dc00ab273729374300d600329ab2988adca54980000329ab22b6eda950034a8adc25490c0d1800ca6ac8ad5243091600329be6ac8adca359800ca6ac971ca548dd6ca6ac98e2b72952345f29aeeac8adca5490c7
  | 6, 4, 15 => 0x329c2afdab152431800ca6ac548741604a600329ab22b7299a515800ca6e7ab10c1d0586d5f29b9e2b7290c2f1c00b9e2b7290c0340c600342ab22b729a9035b29ab22b72996548bc700329ab27398dca4dd800ca6ac8adca549136003298adca548ee08d800ca62b72952430246001ca5490c16034035800ca6ac7294c4305860033bca6ac971ca549800ca69072952430346
  | 6, 5, 0 => 0xca6ac8adca6a537271f57ca6ac8adbe5490c7d4729ab1ca5490c2b9c00ca6ac8ada95a474600329b52ac8adca669800ca70ab9eac7290c6002e7ab22b728bc035800ca6ac8ad9754874600357ca6e78adca421800d1b008adb45490c6d5f29ab22b729a94b5c00ca6e7ab22b728ff600329ab22b781ca549800ca66372952160346ca6ac98e2b7295201dc00ca6ac8adca6a49c6
  | 6, 5, 1 => 0x329b9ed48adca3b9800ca6ac8adca54848600000ca6ac971ca669400ca6ac8adca54845600329b52ac8ae01729800ca6d08ae1672952600335ca6ac8adca6a5800ca6f8ab22b728f5600329b9e2b7290c28db29ab22b72952430c4700329b8e2b81d52431800ca6ac8ad5243079600329ab1ca5485808d800ca6e7b522b72834600329ab22b6f9523d5800d2aac70952430586
  | 6, 5, 2 => 0x329b9eac8adf5431800d2b298ad520d028600329ab2388adca549800ca6ac9715243074600329ab22b728f520d800d5f29b262b729526ca6ac9ce3b72952431c00ca6ba8adca4301c600329b528b8adca549800ca6e7b7eac8ad0c60033bb9eac8adca3d5800ca6ac8adca5190c6ca6ac9562b72952119c00d2aac8ad524300a600329ab22b548bc029800d0b29ab28a8adca6
  | 6, 5, 3 => 0x329ab25c885ca549800ca6aca5dad548f5600329b9eac8adca30d800ca6e7b52ac728586ca6e7b52ac8ae1d729f29ab23e8adca5490c700329ab22b6a4d61d1800ca6ac95a2b72952600329ab2398adca431800d5f4aab22b548bc600329ab22b728b7271800d462172952430346003299c1ca5490c0d1b29ab28a8adca5483b700329ab2508adca549b29ab22b72952458bc7
  | 6, 5, 4 => 0x329ab22b72973271800d2b29b7eac8ad0c6ca6ac8addb5490c2b1c00ca6ac8adca60952600329ab22b729522fd800ca70f859ca5490c6003298adca5491a3d5800d2aac8ad524580d600329ab22b769522dd800ca6ac8adca57d0c600329c2addab1ca431800d2b46ab22b5490c6d1aac8adca5490c1d1f29b9eac8d62b7290c700329ab22b4309c1d1800ca62b7295246c286
  | 6, 5, 5 => 0xd4729ab26372952111c00ca714ab22b72952600329ab25c72952515b51cfaac8adca5490c7ca70aab1ca5490c2f1c00ab22b729524300d600329b9eac8adca111b30ca6ac8adca6a5527002ac8adca54881035b29ab22b729523fcbc700329ab22b8212d2f1800cbaac8ad5243073600329ab22b7292d205800ca6ac9322b54874600329b425c72952431800ab22b548f51d00d6
  | 6, 5, 6 => 0x329ab22b7290c2ad800ca6f9b9e2b72834600329ab2638adca549800ca6f0b52ac8adca600357a962b729a9549800ca6ac8adca549186003578adca5490c0d9800ab22b7d9523780d600329b422b7290c271800ca6f0b22ac8adca6ca6ac8adca5b552431c00d2aac8adc75490c600329ab1ca5491c161800d4729b9eac98dca600329ab22b7b9bb549800ca6aca362b548bc6
  | 6, 5, 7 => 0x329ab22b7294a2f1800d36ac8adca4309c600329ab1ca548f7161800ca6ac72952474586ca6d48adca548ee2f1c0000329b41ca548585002ac8adca54915035800ca6ac8adea729526002ac8ae1772952431800ca6baab22b728bc600329ab22b72984549800ca6d08adca5493f600329ab22b7fdca43180000357d2ae78ad0c500329ab22b619521d1800ca6d4ab25c729526
  | 6, 5, 8 => 0x329ab22b4b50c181800ca6ac8adca4e10c60034aca6ac98d5239db29ab22b7d552430bc700346ab29072952431800d2b29ab22a5490c600329b52ac8adca271800ca706b9eac8ad0c60032dab1ca5490c15d800d1aac8adca54901600329b22ac8adca271b29b6eac98e2b729527ca6ac8adca5490c345f3bab22b729523d4bc70034aca6ac8ad02271800b422b729523d40d6
  | 6, 5, 9 => 0x329b9ec9ab22b729800ca70f859be5490c600329ab22b641521d1800ca6ac8adca689526003298adca2f09c0d1800ca62b7299a54834600329ab22b72952239800d46ac89dca5490c600329be6ac8adca3c9800ca6408adca5483460034dab24c8adca549800ca6ac8adca548ba60034aca6ac97e2b549800ab22b5491637c0d600329bf6c9ab22b549800ca6f68adca659526
  | 6, 5, 10 => 0xca6e7ab22b7290c331c00ca6ac8ae016ed0c600342ca6ac8adca6a5800ca6ac999ca5490c6002ac8adca6a52d035800ca5ca5490c160346ca6ac8adca5490c01dc00d2b29ab22b6490c600329ab22b729a3549800ca6e78adbb43034600329ab22b72952439800ca6ac8ada954803600329be6e7ab1ca161b29be6e7ab22b875ca700000ca6ac971ca271400ca6ac9cdca4dd0c6
  | 6, 5, 11 => 0x329b9eac8adca2f1800ca6ac98e2b6f952600329ab22b729a9071800ca6ac901ca5485860034aca6bfab22b549800ca719ab22b7289c60034aca6e38ad52431800ca6aca522b4309c6003298adca549190d1800d5ea58ad52430746ab22b729523d4bc2ddc00ca6fdab22b548bc60034aca62b6a5520d1800ab22b6f9524300d600329b9e2b7290c031b29ab22b729523304a7
  | 6, 5, 12 => 0x3298adca548c32cd800ca6ac8adca668d5600329ab22b72933431800ca6dcab22b6ed0c600329ab22b5f1521d1800ca6ac8adca5d152600329ae2ac8adca549800d2b29ab22b5490f600329ab2888adca669800ca6ac728bc2705860034aca6ac8ad96549b51ca6ac98dca548bc700329c362b7290c271800ca6ac7299a54858600329ab22b72952261800ca6e7aa22b7290c6
  | 6, 5, 13 => 0x34aca6ac8ad522e5800ab22b7b1ca5480d600329ab22b849a9549800ca6e78adca6310c600329ab28a8adca4b5800ca6ac9ce257290c60034aca6ac8ad5241d800ca62b7d5523d434600329b422b72952091800ca6e7ab1bb430586ca6e7ab22b875bb431f51d2b29ab22b5290c700000ca6f9ab22b6ed400ca6ac9ea638adca6ca6ac8adca430bc0a9c00d5f4aca6e78ad0c6
  | 6, 5, 14 => 0xd5f29b522b729ad549c00ca6f9ab22b7289c6d5f45ab22b72952431c00ab22b729554300d600329ab2858adca549800ca6ac8adca6a4ff60032eca62b5490c0d1800ab22b729b65490c600329bea2b72952431800ab2976b5524300d6002ac94e2b72952035b3eca6e7ab22b7290c7002aca2a2b72952035800d2b29ab1a954858600329ab26372981549800ca6ddb26ac8adca6
  | 6, 5, 15 => 0x329ab22b84601729800d5ed4a962b72952600329ab2838adca549800ca62b7295238034600357ca6ac8adca669b29ab22b729975489c700357b22ac8adca549b29b26ac8adca548bc7003298adca548d70d1b29ab22b72952430ca700357d2aac8ad52409800ca6aca5e636b552600329ab1ca5490c115b29ab22b729a954863700329ab22b548c32b5800ab22b729520a00d6
  | 6, 6, 0 => 0x329ab1ca5491e3d5800ca6e7ab25c728f5600329ab22b729a9015b51d2b29b9eac8ad0c700329ab22b548f51d1800ca6ac8adf6548cf600329af2ac8adca549800ab2638ad521d00d600329ab1ca5490c0c5800d0aac8ae075150c600329ab22b43074071b29ab22b729524302570034aca6ac8ad52459b29ab22b7299a3d4bc700329ab1f5548f5161800ca6ddab22b728bc6
  | 6, 6, 1 => 0x329ab22b7d952379800ca7008ad524307c600329ab22b761ca5498008adca549160d00d600329ab2975490c1f9800ca6ac8adca5490c600329ab22b6ed0c271800d1a2b729524303460034aca6ac8ac9c22d800ca6ac8adca54881600355ca6ac8ad52431800ca6aca2a73729376ca6e7ab2928adbb431c00ca6ac8d5524306e6003298adca3d4340a9800cbb29ab152430586
  | 6, 6, 2 => 0x34aca70aab152431800d2aac8ad522f00d600329ab25c72952355800ca6ac98dca548cc600329ab22b72952455800ca6d08adca548e660032972952160340a1800ca6aca225c72952600329ab22b771523d5800ca6ac8ade1729526002ac8adca5490c1ed800ca6d4ab22b5480360034aca6ac8ad523fd800ca6ac8adca4e8bc6002ac8ad0c2700d029800ca6ac9a62b7290c6
  | 6, 6, 3 => 0x346ab1ca5490c161800ca6ac8adca668ed600329b8e7072952431800ca6ac8ae07548bc600329ab22b5491637d800ca6ac8adca548fa6002d0ab22b72952035800d0adcab22b7290c60034aca6d48ad520d1800ca6ac9aa2b728bc6002ac9562b72952035800ca714ab1ca5490c600329ab22b789ca549800ca6ac8adca52902600329b422b729523d5800ca6e9b9eac8adca6
  | 6, 6, 4 => 0x329be6e7ab22b6f5800ca70f859ca6a552600329b9e2b729904fdb4aca6ac8ad4a430bc700329ab22b5490c059800ca726ab22b7295260034aceeac8ad523d5800ca6ac98e1b72952600329ab2578adca549800d2b29b522b548ee600329ab22b6a49c1d1800ca6ac8adf57299a600329b52ac8adca071800ab1ca549161600d600329b9eac8adca415800d36ac8adca548f56
  | 6, 6, 5 => 0x34aca6ac8ad5230d800ca6ac8adca548e160034aca6d4ab152161800ab22b729a95480d600329ab22b6f952431800ca6ac8adca4bd0c600329ab2308adca549800d5f29ab25c729526ca6ac8ae1672996549f2aca6d4ab22b72952700329ab22b729a94b5800ca6ac8adca5484b600329ab22b7297d431800ca6d4a9e2b7295260032998dca548e70d1800d36ac8adca549046
  | 6, 6, 6 => 0x329aea2b7290c259800ca6ac9fa6a8adca6ca6ac9022b729523d5c00ca6e7ab22b729026ca6d4ab22b7295218dc00ca6ac9ce2b7299a6003298adca6490c0d1800ca6ac9ea2b7290c60034a8ad52430340cd800ca6f8ab22b7290c6d5f51ab22b729523d5c00ca6ac8adf654902600329ab2a28adca431800ca6ac9be2b728bc6ca6ac971ca548f52f1c00ca6ac8adca679526
  | 6, 6, 7 => 0x329be2d08adca3d5800d5ec88adca5490c600329afe2b7295208d800ca6ac8adec7295260034aca6ac8ad52111800ca6bf8adca54834600329c362b729523d5800ca6fbb9e2b7290c600000ca7168adca549400ca6ac98e2072952600329b9eac93e2b729b29ab22b729a9548d1700329ab22b7290c20d800ca6ac8adca54909600329ab2948ad523d5b29ab22b729715490c7
  | 6, 6, 8 => 0x3298adca548f60d1800d2b29ab22b4302a600329ab2976b552431800ca70f8595243074600342ca6f9ab22b729800ca6ac94e2b72952600329be2e7ab22b729800ca6e7ab25c8adca6ca6ac8ae2372952431c00ca6aca2a2b729526003298adca659520d1800ca6ebab22b729526d2b29b9eac8ad0c2f1c00d474aca6ac98d52600329b422b729ad549800ca711ab22b729526
  | 6, 6, 9 => 0x329be6ac8adca071800d2b42ab22b5150c600329ab1ca54858141800ca7008adb4548bc6002ac8adca548b7035800ca6ac9b1ca5490c6003298adca5491a431800ca6ac72992430586d7757d2aac8ad52431c00ca6ac9cdca6a5376ca6ac8adca549052f1c00ca6ac8adca54828600000ab22b7299a035400ca6ac8adca5550c6d5f29b9e2b729bb431c00ca6ac8adca548e96
  | 6, 6, 10 => 0x329b8dca5490c161800ca6e7ab22b72817600329ab22b7290c219800ca6e7ab22b7050c600329ab22b729523e18008adca430340a80d600329ab25c7d5ca549800ca6ac729523d4af6ca6ac8adca6a5372f1f57ca6d98adca5490c700329b422b7d9ca549800ab22b5490c1d00d600329ab25c729523b5800ca5ca6a552160346ca6ac8adca6a55201dc00d4729ab2637294c6
  | 6, 6, 11 => 0x329ab22b728f52a9800d2b29b26ac8ad5260032998e2b728340a9800ca6ac98e2b70152600329ab1ca65952161800ca62b729180d02a6002ac8adca5cd52035b4dab2738adca5490c700329ab2638ad521d1800d4729ab26f7290c600329bbae7ab22b729800ca6aca15ca5490c600329afeac72952161800ca6ac8adca548be600329ab22b729c56a5800ca6ac8adb46a52d6
  | 6, 6, 12 => 0xca6ac8adca549022f1c00ca62b7295245834600329ab22b7296b549800d370f859ca5490c600329ab22b5490c1c5800d2b29ab22b668f5600329ab22b7d9b1549800ca6e7ab22b7b9ca6ca6ac8adca65d52211c00ca6baab22b7288b600329ab22b7290c139800cd6ac8adca548f56ca6e7ab22b729a9205c00ca6e78adca4fcf5600357ca6e77290c161b57ca6e78ae1d7290c7
  | 6, 6, 13 => 0x34aab22b54902035800d2b29ab22b548bc6003298adca2708b0d1800ca6ac9cd3743074600329b42638adca549800d5f4ab522b72952600329ab22b6ed523d5800ca6ac8ad0c2700a600329ab273971ca549800ca70fb5216729526ca6e7b86ac8adca431c00ca6e78adca6a58c600329ab22b6ed0c071800b422b729524300d6d2b29ab22b5490c331c00ca6d4ab22b270746
  | 6, 6, 14 => 0x342ca6ac8ada91d1800ca700ab22b7299a60034dab2638adca549800b52ac8adca5480d6003295490c1d0580d1800ab22b548f50340a600329ab22b7299a035800ca6ac8adca54887600329ab23d8adca549800b22ac8adca5480d600329ab2558adca549b29ab25c8adca548bc700329ab22b729a950db45ca6ac98e2b72952700329ab22b74552431800cfaac8adca5150c6
  | 6, 6, 15 => 0x329c29ca5490c0d18008adca548bc0d00d600329ab22b7294c2f1800ca718ab22b72952600329ab22b80d52431800ca6ac7295245858600329ab28a7298154980000329b422b7d5525003298adca548ff0d1800ca6ac8d22b5490c600329ab22b7297a549800ca6ac8adca5250c600357d2aac8ad0c271800ca6d0ab22b7295260034aab22b5490c001800ca6d0a962b729526
  | 6, 7, 0 => 0x329ab26372952005800ca6ac8adca548bd600329ab22b729a9241800ca6ac7289c22c586ca6d4afe2b729522f1c00ca6d08ae08729526ca71bb9eac8adca431f29b52ac8adca548d1700329b9eac8adca22d800ca719c3e1672952600342ab22b72996431800ca6e7ab22b2f074600000ab25c72952035400ca6aca5e2b6a52d600329ab27072937431b29c3ee7ab22b729a97
  | 6, 7, 1 => 0x329b52ac9cdca4dd800ca6aca41ca548bc6003298adf55490c0d1800ca6ac8adca54856600329ab1ca548ff161800ca6ac729374303f600319ab22b72952035800ca6aca362b4309c6002ac8ad5244c0d029800ab2948ad524300d600329ab22b729a9549800cee2b729523d43460034aab22b709522f1b4aca6ac8ad4a4307470034abfeac8ad52431800ca6e7a2e2b7290c6
  | 6, 7, 2 => 0xca6aca2a2b729520fdc00ca6ac8adca54888600329c36638adca549800ca6ac8adca6a56360034aca6ac971523d5800ca62b7295230c34600329b51ca548580d1800ca6aca364c8ad526ca6d4ab22b7295201dc00ca6e7ab1ca1604a600342ab27072945431800ca6aca52638ad526ca6ac8adca548ff301c00ab1ca548bc1600d60030d8adca5490c035800ca6ac8adca5f8f56
  | 6, 7, 3 => 0x34aca6ac8acf5271800caf29b522b7295260034aca6ab8ad52431800ca700ab2905490c60034aca6ac8ad0c269800ceeac729523d45860035bca6ac8adca6a5800ca6f9ab22b7292d6d3729ab2638adca549c00ca6ac729523bc58600329ab22b7adca549800ca6d4729523b858600329ab22b7d59a549b29ab22b729523d4ae700329b9eac8adca65d800ca6ac901ca548ae6
  | 6, 7, 4 => 0x329ab22b5490c1d1800ca6ac729524306f600329ab22b7299a4dd800ca6ac8ad5220474600351ca663729520d1800ca700ab25c729526003298adca548440d1800ca6ac8adca548b7600329ab25c72952035800ca6ac8ae0b729526ca6ac8adca6690c2f1c00ca6ac7d55243058600000ca6ac8adca669400d2b29b82ac8ad0c6002f9ab22b72952035800ca6f8b42ac8adca6
  | 6, 7, 5 => 0x329ac2ac8adca549800ca6fdab22b4309c60034aca6ac8ad52415b29ab22b805ca430bc700329ab22b6f9a9549b29ab22b729522f08b700348ca6ac8ad52431b29ab22b72952430c67003298adca430340a9800ca6ac8adc05490c600329ab1ca5491e431800ca6e7ab25c7290c6002e78adca4fd0c035800ca6ac8adca5390c6002ac8adca549163d5800ca6ac7295230c586
  | 6, 7, 6 => 0x329ab23f8adca549800ca6ac8adca5310560032b8adca5490c0cd800ca6ac8addc5490c6002ac8adbb5490c035800ca6d08ad523d47460034aca6ac8ada94dd800ca6ac8adca2704a6003428adca5150c0d1800ca6e798e2b7293f600351ab221729522f1800ca6cdab22b72952600329ab22b72973549b29afeac8adca548f5700329ab270729522f1800ca6ac8adca2708a6
  | 6, 7, 7 => 0x3298adca668f50d1800ca6ac8ae085f12d600329ab2976b5a9549800d36ac8adca5490c6ca6ac8adca65d522f1c00d574dab22b5490c600329ab22b73152431800ca6ac7290c1602a600329b262b729520d1800ca6ac98e2b6ed52600329ab1ca57d52161800ca6e7ab24c8adca6002e7ab22b728f5035800ca6d08adca5490c6d474aca6ac89952431c00ca6ac72952160446
  | 6, 7, 8 => 0x3298adca548bc0d1800ca6e7ab263875ca6002ac8ada954874035800ca6e7b422b72952600329b9eac8adca619b4dab22b729524dd0c700329b52ac8adca549800ca6ac8f22b72952600329ab22b6a52d1d1800ca6ac8ad523d40a600329b22ac8adca549800d0aac7294543058600329ab22b84dca669800ab2638ad520340a60034aca6ac8ad52409b57ca6ac8adc95490c7
  | 6, 7, 9 => 0x3298adca5490c155800ca714b52ac72952600329c3ed08adca549800ca6ac8ae0765d52600329c52c8ab1ca549800ab22b729524440d600357d2aac8ad523d5b29ab25c72952430bc700329b26ac72952161800ca6b1ab1ca5490c600000ca6ac971ca549400ca6aca15ca6a552600329ab22b7bd523d5800d2b29ab25c8ad52600000ca6f0ab22b729400d2b29ab22b5510c6
  | 6, 7, 10 => 0x329ab22b54913029800ca6aca522b5490c600329ab22b7b1521d1b29ab273729374309c700329ab29788152431800ca6ac8adca5ed5260034aab22b70952409b29ab22b72952430a1700329b9eac8adca641b29ab22b729a9358bc700357ca62b7290c071800ca6ac971ca549376ca6ac8adca6a5521fdc00ca6ac7299a3d4586ca6ac8ae1c72952431c00ca6ac8adca4302b6
  | 6, 7, 11 => 0x329be2d08adca431800ca6ac8adca4209c600329ab1ca548bc161800ca6ac8ae084b4f5600357bf6ac8ad52431800ca70d8adca5490c600357bf6a58ad52431800ca6ac94e2b54874600329b9eac8adbb2f1800ca6ac8ad4a43003600329ab28a8ad521d1800d2b29b422b729526d5f29b9e2b729ad431c00ca6ac8adca7099a600329c66ac8adca549800d6edcab22b7290c6
  | 6, 7, 12 => 0x351ab22172952415800ca7008ae016d10c600329b52ac8adbe549800ca6ac8adca6a48b6ca6ac98e2b729522b9c00d2aac8ad0c2700d600357b9ea58adca431800ca62b728340a8286d2b29ab22b6a552205c00d2b298ad4a43034600329ab28d8ad523d5b29c3ef9b9eac8adca700329ab22b548740a1b29ab24c8adca548bc7d0b29ab22b729a9271f29ab22b76952430bc7
  | 6, 7, 13 => 0x34aca70cab152431800ca6ac9aa4c8adca600329be6ac8adca549800ca6ac72952430af6002ac8b1ca5490c02db29ab22b72986548bc700329971ca548f50d1800ca6ac8adca528f560034aca6ac8ad0c279800ca6ac8ae074309c600329b9eac8adca5f1800ca6baab22b728f560034aca6ac98e2b271b29ab22b729a95cc81700329ab22b548f81d1b29afe2b72952430b27
  | 6, 7, 14 => 0x329c42ac8adca549b29afeac98e2b7295270034acbaac8ad52431800cbb29ab22b548bc600329b9eac8ad0c00d800ca62b728f527034600357b52c88adca549b29c3ee7ab22b6ed0c700329b9e2b7293f431800d2b29ab14a43058600329ab22b7290c2a9b29ab22b89dca548f5700329b522b729923b9800ca6ac8adca67552600342ab22b729a9659b3bccaac8adca5490c7
  | 6, 7, 15 => 0x34aca6ac8ae01431800ca6ac9562b54874600329ab22b6ed52431800d2b29ab22b5488b600329bf6ac8ad523d5800d6f29be6ac8adca600340ca6ac8adca6a5800d2b29b9e2b43034600357b76a58adca431b29ab22b72990548bc700329bbee7ab22b729800ca6ac8adca54846600329c66ac8adbe549800ca6d4ab2976b5526d6b29ab22b72952431c00d2b29ab22b6690c6
  | 6, 8, 0 => 0x329ab1ca3d49c161800ab22b5490c0340a600329b4eac8adca549800ca6e7ab2297290c600329ab1ca58952431800ca6ac971ca70952600329b9eac8adca3d5b32ab22b72952430b7700329ab24072952111800ca6ac8adca6eda9600329b42ac8ad521d1800b9eac98e2b7280d6002d4ab22b54874035800ca62b72952414346d1729ab2978ad52431c00ca71bab1ca5490c6
  | 6, 8, 1 => 0x34aca6ac54858129800d2b29b9eac430586d2b29b9eac8ae1d431f29ab22b7297c548bc700329ab2638ad52029800ca6c0ab22b72952600329b8e2b72937431800d5ea58adca549086ca6ac8adca548f5181c00d1aac8adca548bc600329ab22b7d976549800ca6ac8adca66858600329ab22b7295242d800ca6ac6b552430376003298adca6a5370d1b29ab2368adca6a5527
  | 6, 8, 2 => 0x34dc3e2b72952431800ca6ac8ae1d729a9600329ab1ca54905161800d2b29ab22b65d52600329ab22b6a5521d1b29b9eac8adca43063700329ab2888adca549800ca6ac8ae145d952600329c022b6d10c271800ca6d98adb45490c600329ab22b7299a0d1800ca6ac8ad5243078600329ab22b729964dd800ca6ac8adca5bd0c600329ab22b72952401800ca6ac8adca548296
  | 6, 8, 3 => 0x329ab1ca58d0c135800ca6aca42017290c600329ab22b72979549800ca6ac729a94dc58600329ab22b72952445800ca70fa36165490c600329ab22b72952429800ca6c3ab22b729a9600346c02ac8ad52431800d5f4aab2638ad52600329c62d08adca549800ca6ac8adf87290c6003298adca549020d1800ca6d78adca5490c6003298adca6a4340a9800ca6ac8adca668ee6
  | 6, 8, 4 => 0x329ab22b729520ed800ca6ac8add54309c600329ab2638ae084b5800ca6d08adca6a55260034aca6ac97152431800ab28d8ad524300d6003298adca56d52431800ca65c8adca54834600329ab22b845ca549800d0ae38adca5150c600329b76ac8adca3d5800ca6d08adca548dd600329ab22b729a8549800ab22b8212d4300d600329ab22b7299a359800ca6ac8adca5f90c6
  | 6, 8, 5 => 0x3298adcf5490c0b9b29ab22b729523d4bc7002baab22b7290c035800d2b29ab22b6a4d6600329b2aac8adca54980000329ab22b66874500357ca6d48adca271800ca6aca36638ad52600329b522b72952001800ca6ac729524085860032dca6ac98dca549800ca6ac8ade37289c6ca6ac8adca6a52d271c00cef29b422b729526ca6ac8adca5490c2b9c00ca6e7ab22b430796
  | 6, 8, 6 => 0x329c36558adca549800ca719ab21b72952600329ab28398e2b729800ca6ac98e2b7294a6003298ad0c1d0340a9800ca6ac8adca648bc600329aeaac98e2b729800d5f4aaa62b5490c600329ab2949562b549800ca6ac8ad524906960034dc3eac72952431800ca6f7b8e2b7295260034aca6ac8ad0c271800ab22b7294a4300d600329ab22b548b71d1800d36ac8adca6a5526
  | 6, 8, 7 => 0x329ab25c729520d1800ca6ac8ae07548f560034aca6ac8ad5043180000329b422b7299a500329b8e2b729522f1800ca6deab22b7290c600329b522b729520a1800ca6ac9aa2b728f5600329bfed48adca549800ca6ac8ad735487460022b7290c27034035800ca6ac8ce2b5490c600329ab25c72952161800d2b29ab24c8ad5260034aab22b548f5035b29b52ac8adca548237
  | 6, 8, 8 => 0x329ab25c729523b9800d5f4ab9e2b7290c6ca6ac9022b729a9549c00d5f29b9e2b728bc6ca6ac94e2b72952271c00ca70fb9e167290c6ca6ac8adca65952205c00d2b29ab22b52d0c6ca6aca2a2b72952271c00ca6ac8adca57c4a60032998e2b7289c0d1800ca62b729523d4b36d5f51ab22b729a9549c00003298adca5482450033bab22b7d5523d5b29afeac8adca5490c7
  | 6, 8, 9 => 0x329ab22b7d55230d800b9eac8adca4300d600329c362b729a9549b29ab22b72952430b1700329b8aac8adca431800ca6ac7295239c44600329ab22b7ed52431800ca6ac8adca27023600329ab22b7350c07180000329b7eac8ad0c500329ab2948ada9549b29ab22b72952430b570034aab22b7090c271800bf6ac8ad524300d60034aca6ac8ad86549800ca6d08ad52430746
  | 6, 8, 10 => 0x329ab27072997549800ca6ac9be2b728f5600351c22ac72952431800ca6c8ab22b5487460034ad06ac8ad52431800ca6ac8ad523d4ad600329ab25c72952359800ab1ca4309c1600d600329b9eac8adee6ed800ca6d08ae21729526ca719ab22b7295208dc00ca6aca41ca4309c6d4329ab22b72952431c00ca6fdab2638ad526002ac8adca5484a035800d36ac8ad52430746
  | 6, 8, 11 => 0x329ab29598dca549800ca6ac8adfc5490c600329ab22b5490c029800ca6ac98dca2705860034aca6ac8ad90549800ca6d48adca0d02a600329b52ac8adc0549800ca6ac8adc95490c600357aaa2b72952431800d0aac8adca514ff600329b9eac98e2b729800ca62b7299a43034600329ab22b7295240db4dca6ac8adca6a552700329b52ac8ad521d1b29ab2638adca548447
  | 6, 8, 12 => 0x329ab23e8adca549800ca6d0b222b72952600357d2aa58ad52431800ca6ac9662b729526ca6f9ab22b7295208dc00ca6aca7a2b72952600329ab22b7bd52431b57ca70fb9e2b7290c700329b422b72952515800ca62b805ca43034600000ca6ac971521d1400ca62b7295222c346ca6ac98e2b72952181f29b9eac98e2b729377ca6e7ab22b7290c345c00ca62b548bc1d0346
  | 6, 8, 13 => 0xca70f859ca5490c2f1c00ca719ab22b701526ca6e7ab22b7290c01dc00d2b29ab22b5f1526d5f4aab22b54937431f29ab22b7295243084700329c66ac8ad521d1800b76ac8adca4300d6d1729b52ac8adca549c0000329ab22b7295f500329ab1ca6690c161800ca6e78adca6a53f600329ab22b72952231800ca6d4b422b72952600329c2ac9ab1ca549800d5f4aab22b5490c6
  | 6, 8, 14 => 0x329ab1ca5488b161800d46ac885ca4309c600329ab22b729520f9800ca6327295243030600000ca6d0971ca549400ca6ac9c1ca4309c600329ab22b72952441800ca6ac548bc1d058600329ab22b72930431800ca6f9ab22b729bb60034db52ac8adca549800ca5ca5485812834600329ab22b76d522b1800ca70d8ad5243074600329b9dca430580d1800ca7008adb4548f56
  | 6, 8, 15 => 0x329ab22b7d59a3d580000329b422b7289c500329ab22b7296d549800ca6aca362b5490c60034aceaac8ad52431800caf29b9e2b7290c6d5f29b6e2b72952431c00ca70aab1ca548bc600329ab22b6eda9549800ca6ac8adca5480e600329ab22b8212d431800ca6e78adfe7290c6003298adca65d520d1800ca6ac805ca43058600329c9eac8ad52431800ca6ddab2638adca6
  | 6, 9, 0 => 0x329971ca5490c0d1800ca6aca0e2b7290c600329ab22b7294a431b29ab22b729a95489c700329aeaac8adca431800ca6e6ab22b7290c600329be6ac8ae1d729800ca6f9ab22b548746ca6bfab22b729520a1f29ab2638adca548bc700329ab22b72952365800ca6ac98e2b7294d600329ab28a8adca4f1800ab22b6a5520340a6002ac8adca54908035800ca70f9aa167290c6
  | 6, 9, 1 => 0x3298adca6a4d60d1800d2b29ab22b548f56002ac8ae075490c035800ca6ac8adca5c1526ca6ac8adca5490c1a1c00d2aac98e2b5480d600329b52aca522b549800ca6e78ad3f43074600329ab22b7d5522f1800ca6ac7299754858600329c7aac8adca431800d2b29ab22b4301c600329ab22b5490c0e9b29b52ac8adca548a17002ac9aa2b7290c035800ca6ac8ae074b50c6
  | 6, 9, 2 => 0x22b729523d434035800ca6ac8adca530f5600329ab22b7590c241b57ca6ac8adca5310c7ccf29ab22b72952431c00ca6ac8adca68152600329ab2868adca549800ca6ac8adca54826600329ab2638ae07549b29ab27372937430bc700329ab25c7299a549800ca62b729520d0276002ac9922b72952035800ca62b7290c27034600329ab26a98e2b729800ca70db522b729526
  | 6, 9, 3 => 0x329ab1ca6a4d6161800ca6e7ab22b72881600329ab2a38ad52431800ab26f8adca4300d6d2b29ab22b5490c18df57ca6ac8adca5450c700329ab22b72952229800ca6e7ab22b3d474600329ab22b54931431800ca6fdab22b5490c600329ab22b7299a271800ceeac8adca659526d0b29ab22b729a92f1c00ca6ac9022b7289c600329ab2748adca549800ca64c8adca548346
  | 6, 9, 4 => 0x329b9eac8adf6379800ca62b7298654834600346ab22b805ca431800ca6ac8adca2f02a6ca6ac8adca4cd0c2f1c00d2aac8adc2548f5600329ab25c91dca549800ca6ac7290c27058600329ab26f98e2b729800ca70da522b5490c600351ab2538adca549800ca6ac8adca5484a6ca6ac8adca6a5522b9c00ca6e7ab22b7290c600329b32ac8adca549800ca6ac8adca6a5346
  | 6, 9, 5 => 0xd4729ab22b729a94b5c00ca6e7b422b728f5600329ab25c7d5523d5800ca6ac8adb45290c600329ab24c72952161800ab1ca548f51600d600342ab22b729452f1800ca6aca41ca548f5600329b9ed48adca4fd800ca6ac8adca3889c6ca6ac8adca5490c181c00ca6ac8adca6794a600351ab26e72952431800ca6ac8adca668e760034aca6ac8ada9271800ca6ac8ad52378636
  | 6, 9, 6 => 0x329ab22b7d552379800ab22b72956430096ca6bfab22b729a9549f29ab22b865ca5490c7003008adb45490c035800ca6ac8adf53d49c600000ca6ac72952115400d46ac98e5372952600329ab26372952129800ca62b7299054834600329b52ac8adbb549800d2aaca4e2b5490c6d6329ab22b72952431c00ca6ac8adca548806d2b29ab22b899523d5c00ab22b729aa5480d6
  | 6, 9, 7 => 0x329c02638adb4549800ca6ac8adca54825600329ab22b729a94f1800ca6d08adca548d56ccb29ab22b729523d5c00b52ac8ad520340a600329ab22b72926431800ca6aca0e538adca600329ab1ca5810c161800ca6ac8ad5248cf5600329ab1ca61952161800ca726b9eac8adca600329ab2608adca549800ca6d48ade872952600329ab22b819ca6a5800d5f4ab9e2b5490c6
  | 6, 9, 8 => 0x329ab1ca64152161b29b66ac9ce2b7290c700329c0eac8ad52431800ca6ac8adca60d526002e7ab22b729a9035800d7329aa62b5490c600329b9eac8adbe431800d5f4ac3e2b5490c600351ca6ac72952111b29b9eac8ae257290c7003298adca548340c9800ca6ac911ca5490c60032eca6ac8ad0c271b57d02ac8adca5490c700342ca6ac9c1ca431800ca6ddab22b7290c6
  | 6, 9, 9 => 0x329ab25a8adca549800ab22b78dca5480d600329ab2978ad4a431800ca6ac8adca6a5426cbf29ab22b729a9549c00ca6ac9062b72952600351ab221729523d5800ca62b7289c0d028600329bdaac8adca549800d2b29ab22b548bf60034aca70f85952431800ca6ac971ca5489c6003298adca5f1520d1800ca6ac9c1ca548f56ca6ac8adca5490c2f1c00ca6ac8adca5350c6
  | 6, 9, 10 => 0x2ac8adb55490c035800d1aac8adca4309c600329b9eac8adec729800d2aac8ad524300d600329ab29f98e2b549800ca6e7aea2b7290c600329ab22b7299a659800ca6f9b9e2b7293f600357ca6d08adca549800ca6ac8adca4a0f56ca6ac8add972952431c00d5ed48adca5480d600329ab22b7293a431800ca6ac8ada95480a600329ab22b72952421800ca6e7ab22b729096
  | 6, 9, 11 => 0x34aca6ac98e2b549800ca6ac8adf554902600357d2aac8ada9549800ca6e7ab2976b50c600329ab26a8adca431800ca6e7ab2538adca6ca6ac94e2b72952111c00ca62b5490c0d003600329b9eaca2a2b729b29ab28a8adca54844700329ab25c7295239d800ab22b729162700d600357a95ca5490c161800ca6ac8adca549216ca6d08adca548f52f1c0000329c52ac729525
  | 6, 9, 12 => 0x33bab22b7295230d800b9eac8ad0c1d00d600329ab2648adca549b4aca6ac8ad52430d1700329afaac8adca549800d2b29ab22b528bc6ca6d4ab22b729522b9c00ca6f9ab22b6ed526002ac8adca5310c035b29b9eac9c22b7290c700339ab22b729523d5800ca62b72952430b3600329ab1ca5f152161800ca6e7ab22b72828600329ab22b81d52431800ca6ac8adca57c586
  | 6, 9, 13 => 0x329ab22b72977549800d5b29ab22b5290c600329ab22b73552431800ca6e7ab2638ac74600329ab22b821a94b5800ca62b729523d434600342ca6ac8adca669b29ab22b729a94b4bc700329b9e2b6ed3f431800ca6ac9722b7d5526d7757ca6e78adca431c0098e2b729520d00d600329ab2638adca531800d2b29b52ac8ac9c600329b4aac8adca549800ca62b7290c0d01c6
  | 6, 9, 14 => 0x329ab22b72952125b29b06ac8adca5490c7ca6ac94e2b729b4549c0000329be2ac8adca5002ac8adca54823035800ca6aca362b6a552600329ab26f8adca431800ca6ac8adca5cca9600329b8e2b72997549800d2b29ab2734dd0c600329ab22b7290c275800ca6ac8ad52430ad6003298adca430d80d1800ca6ac5490c160036ca6ac8adbe5490c2f1f29be6ac8adca5489c7
  | 6, 9, 15 => 0x329aeaac8adca6a5800ca6ac8adca5c552600329ab22b7295a549800d2b42ca6ac8ada9600329b422b729523b5800ca6ac7295243039600329ab263728e7271800ca6e5ab22b7290c60034aca552430580d1800d2aac98e2b70952600329b9eac8ad0c1c5b51ca6d0ab22b729527002aca41ca5490c035800ca70fab28d5490c6d2b29ab22b5490c01dc00ab22b5490c37c0d6
  | 6, 10, 0 => 0x329ab22b7d9b9549800ca6ac729523d4586ca6ac8adec729522f1c00ca6ac8adca68d4c600000d5ec88adca549400ab22b7295230cb7600329b9eac8adbb3d5800ab263729521600d600329ab29098dca549800ca6ac8adca6a54a600329ab1ca4305807180000329ab22b72883500329b422b869ca549b29ab22b72952430c57ca6d4afeac8adca549c00ca6d08adf5729526
  | 6, 10, 1 => 0xca6ac8adca5490c325c00b9ed4ab22b7280d600329ab22b729aa549800ca6ac8adca668ff6ca6ac8ae27729a9549f29ab2978d5ca5490c7ca6ac94e2b729522f1f29ab22b6ed524309c7002ac8adca5490c171800ca6e7ab2558adca600351ab25372952431b29ab28a8adca548bc7ca70eab22b72952431c00ca6e78adca53d0c60034aca6e7ab22b2f1800ca6aca3dca5490c6
  | 6, 10, 2 => 0x329ab22b72996271b29ab22b729a94dc817ccb29ab2638adca549c00ca6ac8adca49c9c600329b42738adca549800ca6da8adca5490c60034aab6ac8ad52431800ca6bfab22b7289c600329b8e2b7290c271800ca7008adb45490c600329ab22b72925271800ca6b272952430546ca6ac8adca548bc0a1c00ca6e7b42ac8adca6003298adca6a49c0d1800ca715c2aac729526
  | 6, 10, 3 => 0xca6aca5e538adca549c00ca6b9ab22b7290c60033eca6ac8adca6a5800ab270729524300d60033bab22b7299a3d5800ca6fdab22b6a552600329ab22b7281c06d80000329ab28572952500329ab22b5490c0bd800ca6e1ab22b7290c600329b9e2b7290c001800ca6d4ab22b5480a600329bda2b72952431800ca6ac9c1ca4b50c600329c5eac8adca549800ca6f1ab22b729526
  | 6, 10, 4 => 0x329ab22b5490c0e1800d4729ab22b7299a600330ab22b7290c265800d46ac98e21729526ca6e7ab22b7290c08dc00d5f4ab52ac8ad52600329ab27098dca549800cbb29ab22b548f5600329ab1ca6a49c161800ca6ac8ad4a43074600342ca6ac971ca549800ca6ac8adf56690c600329b9eac8adca6a5800ca6ac8adca54811600329aeaac8ad0c1d1800ca62b72946430346
  | 6, 10, 5 => 0x329ab22b72958549800ca6ac8adca3c09c600357b722b72952431800d2b29ab22b548816003298ad0c270740d1800d5f29b522b72952600357ca6c88adca549800ca6ac8ade372952600329ab29f8ad52431800ca6ac8adce5490c600329ab22b75552431800ca6ffb9e2b7290c600329ab22b7299a30d800ca6c68adca548f56ca6ac8adca6a552181c00002d08adca5480d5
  | 6, 10, 6 => 0x2f9b9eac8adca035b4aca6dbab22b5490c700329b52aca362b549b29b42ac8adca548bc700329859ca5490c049800ca6ac9da2b72952600329ab22b72973205b29ab22b75dca5490c700329ab22b729523a1b29ab2558adca548bc700329b52ac8ae084b5800ca6ac8adca4589c60034dab28d8ad52431800ca6ac8adb55490c60034aca6ac8ad52431800ca6ac8adca5490d6
  | 6, 10, 7 => 0x33aca6d48adca549800ca6e7ab22b43074600000d0aac8adca659400ca6d4aeaac8adca6002ac8adae5490c035800d2b29ab22b52902600329ab22b729520b5800d2b29b422b548f5600329b76ac8adca6a58008adca5490c0d00d600329b9eac8adca2dd800ca6ac741ca5490c600329ab22b7294c431800ca6ac8ad5243053600346ab22b729523d5800ca6ac8adca548676
  | 6, 10, 8 => 0x329ab1ca57d0c161b29b52bf8adca5490c700357ca7198adca549800ca6ac8adca6692d6ca6e7ab25c8adca549c00ca6638adca54834600329be6ac8adca509800d2329b9eac8ad0c600329ab22b729a6549b29b9eac8adca430c6700329ab10c27074161800ca6d4ab22b7294a600329ab22b72951431800ca62b7295246034600351c362b72952431800ca6ac8ad521d04a6
  | 6, 10, 9 => 0xceeac971ca548f5600329ab22b7295208d800ca6ac7295243014600340ca6ac9cdca431b29ab22b729a9548bc700329c2aac7290c271800d2aac8adc25490c6002ac8adca2f09c035800ab22b7299a5480d600329b9eac8adca5cd800ca7008adec6d152600329ab22b728ff271800ab2408adca5480d6
  | 7, 0, 0 => 0x329ab2a58adca4309c700329ab22b6d15243074700000ca6ac98dca5485860034aca6ac8ae265490c700329ab2638adca5493f700329ab22b72952430777ca6ac8adca5490c3b8bc800329ab2638adca4309c700000ab1ca5490c1600d600329ab22b729b15490c700329ab22b729454dd0c7002ac8adca5493f4300d700000ca6aca41ca5490c600351ca6d4ab22b729527ca6ac8adca5490c2f03480033bca6ac8adca548bc7
  | 7, 0, 1 => 0x34aca6ac8adc25490c700329ab22b729524308b700329b52ac8adca5492d700329ab22b5490c2f0747d0b29ab22b729524309c800329ab22b821ca4309c700329ab22b729522f0b7700329ab2948adca5490c700329c022b72952430347003298adca5490c0d00d700332ca6ac8adca5490c700329c3eaca5dca5490c700000ca6e7b52ac8adca6ca6ac8adca5490c358bc800329ab2978adca6a552700329ab22b729523d4e67
  | 7, 0, 2 => 0x329ab22b729975490c700329ab22b72952514bc7ca6ac8ae16729524dd0c800329ab1ca5490c1604a700329ab2978ad524307470000000329b422b72952500329ab22b729a9548de700329ab22b859ca5490c700329c02ac7295243058700329b52ac8adca6d152700329ab1ca5490c1600d700329ab22b7295243073700329ab22b885ca548bc700000d46ac885ca5490c600329ab22b72973548bc700000ca6ac9c1ca5490c6
  | 7, 0, 3 => 0x351ca6ac885ca5490c7003298adca5493743034700329ab22b7d9ca548f5700329ab22b729bb5490c700000ca62b7295243034600357ab2a58adca5490c700329aeaac8adca4309c700329ab22b7295243070700000ca6f9b9eac8adca600340ca6ac8adca5490c700329b52ac8adca548bc700329b9edcab22b7290c700329ab22b729ad548f57d5f29ab22b729ad5490c800329b9eac8adca430f2700329ab22b54924430747
  | 7, 0, 4 => 0x2ac8b22b729524300d7ca6ac8adf67295243063800000ca6ac7295243058600329ab22b875ca5490c70034aca6ac8ad5243058700329ab22b729c45490c700329ab22b729524fd0c700000ca6e7ab22b6ed0c600000ca6ac8adca2f09c600329b52aca5e2b72952700000ca6ac8adca66952600329ab22b729a9430d67ca6ac9022b72952430bc800329ab22b5490c37874700000ca6ac9022b729526002ac8adca5490c0340a7
  | 7, 0, 5 => 0x329ab22b7295246d0c700329ab22b72952430db70034aca6ac8ad52430ee700329b9eac8adca4309c700329ab2638adca548f5700329ab22b729524303770034aca6ac8ad5243034700329ab22b72952430e4700329ab1ca5493743058700339ca6ac8adca5490c700329b0eac8adca5490c700000d2b29ab22b6a552600329ab22b729a954874700329ab24c8adca5490c7002ac8adca5490c3d40d7003298adca5490c0d02a7
  | 7, 0, 6 => 0xca62b729520d028600329ab22b729905490c700329ab22b729524f90c70034aca6ac8adca4309c700329ab22b821ca548f5700000cbb29ab22b5490c60034aca6ac8ad52430d6700329b9eac8adca430e7700329ab2a78adca5490c700329b52ac8adca548de700329c3eac8adca4309c7ca6ac8adca5492d4309c800329ab22b5490c1d06c700000ca6ac8adf5548f5600329ab2a58adca548f5700329ab22b729865490c7
  | 7, 0, 7 => 0xd2b29b52ac8ad52600329b52ac8adca54874700329ab2638adf6729527ca6ac8adca5490c39cbc800329ab1ca7095243058700329ab22b72952430f47002ac8adf6729524300d700329ab22b7297c5490c700329ab22b855ca5490c700329c3e2b859ca5490c700000ab22b729524580d600329ab2638adca6b5527ca6ac8adca5490c2f09c800000d1aac8adca5490c6002ac8adca6b5524300d7003298adca70952430347
  | 7, 0, 8 => 0x329ab22b72952430f5700329ab22c8adca5490c700357d2aac8adca5490c700329b9e2b729524fd0c700329ab22b72952430e67002ac98e2b729524300d700357ca6ac8adca548bc7ca6ac8adca5490c2f0ae800000ca6ac98dca548e7600329c3eac859ca5490c700359ca6ac8adca5490c700329ab22b72952430b2700329ab22b859ca6a552700329ab22b729524300a700329ab22b729524307e700329ab22b76dca5490c7
  | 7, 0, 9 => 0x2ac8ae08729524300d700000ca6e38adca5490c600329b9eac8adca548f5700329ab22b821ca4b50c700000ca62b729a954834600329ab2a598e2b72952700329b9eac8adca4301c700329ab22b729765490c7003298adca5490c16034700000ca6ac8adca6490c600329ab2638adca5493c7002aca962b729524300d700329ab22b729524580d700342ca6e7ab22b7290c700346ca6ac8adca5490c700329ab2738adca4dd0c7
  | 7, 0, 10 => 0x329ab22b729a94309c700329c3eac8adca548f57d5f29c3eac8adca5490c800329ab2638ae0872952700000d5f29b9e2b7290c600329ab22b85952430747003298adca5490c3b834700329ab2328adca5490c700000ca6ac8adca659526ca6bfab22b72952430bc80034aca6ac8ad5243003700329ab22b729c75490c700329ab22b5490c1d073700000ca6bfab22b72952600329ab28d8adca5490c700329ab2528adca5490c7
  | 7, 0, 11 => 0x32bca6ac8adca5490c700000ca62b5490c1d0346d0b29ab22b72952430bc800329ab22b7f9ca5490c700329ab1ca5490c3b858700329ab22b729ad5490c700329ab22b5490c1d070700329ab2a98adca5490c700329c22ac8adca5490c700329ab1ca5490c1603470034aca6ac8adca548f5700329ca2ac8adca5490c700000ca6ac729a9548586003298adca5490c35834700329ab22b729a95493f70033bca6ac8adca4309c7
  | 7, 0, 12 => 0xca6ac8adca5490c27074800329ab22b7299754945700329ab22b7297f5490c700351ca6e7ab22b7290c700329ab22b72952430d4700329ab22b7d9ca5490c700329b52ac8ae1672952700329ab2738adca548bc700329ab22b729524d10c700329ab1ca5490c35858700329ab23b8adca5490c700329bf6ac8adca5490c700329ab22b759ca5490c700000ca6ac8adca5491660034dab22b859ca5490c700329ab2468adca5490c7
  | 7, 0, 13 => 0xca6d48adca548ee600329ab22b729524f10c700329ab2638adca5490c700329ab22b819ca5490c700000ca6d48adca5483460034aca6ac8ad52430e7700000ca70aab1ca5490c600000ab22b729522f00d600000ca6ac8adca548ff600329ab22b885ca4309c7d4729ab22b729524b50c800000ca6ac5490c1d058600329ab22b5493f43074700329ab22b851ca5490c700000ca6ac8adca2708b60034aca6ac8ad524309c7
  | 7, 0, 14 => 0xca6ac8adca548c3600000ca6d4ab1ca54858600329b9eac98e2b72952700329b52ac8adca5493f700329ab2678adca5490c700329ab22b72952430a9700329b52ac8adca4309c700000ca6ac8adf55490c600351ca6ac9cdca5490c7002e7ab22b729524300d700329ab2a58adca5490c700329ab22b729c65490c700329b9eac8adca4b50c700000ceeac8adca548f5600329ab22b729454309c700329ab22b6d1ad5490c7
  | 7, 0, 15 => 0xd4729ab26372952600329ab22b729523d4dd700000ca6ac8adca54844600329c02ac8adca548bc70034aab22b729524300d700329ab22b729522f00d700329ab22b729815490c700329c3eac98e2b72952700342ca6ac8adca6a50c700329b42ac8adca548f5700329ab22b821ca5490c70030fab22b729524300d700329ab22b729525090c700329ab2358adca5490c700329b9eac8adca6d10c7d4729ab22b72952430bc8
  | 7, 1, 0 => 0x329ab22b72992430ee700329ab28a98e2b72952700329b9eaca5e2b7290c700329ab22b729a95d952700352ca6ac98e2b72952700329ab22b821524b50c7ca6ac8adca5492d430bc800000d0aac8adca5150c600329ab26e8adca5490c70033bca6ac8adca548f5700000ca6ac8adca4302a600329ab22b729a9548f5700329ab22b81dca5490c700329ab2978adad5490c70034aca6ac98e2b72952700329b9eac8adca430bc7
  | 7, 1, 1 => 0x337ca6ac8adca5490c7003298adca5490c27034700329ab1ca5490c16051700329ab22b5490c3d474700329ab22b72952430cc700000ca6ac8adca668f560034bd2b29ab22b5490c700329ab22b729525290c70035cca6ac8adca5490c700329aeaac8adca5490c7ca6ac8adca6d152430bc8003298adca5490c0d03370034ad0b29ab22b5490c700000ca6c9ab22b72952600329ab22b729524d90c700329ab26394e2b729527
  | 7, 1, 2 => 0x329b9eac8adca5490c70033eca6ac8adca5490c700329b422b72952430f57003298adca5490c39c34700329b9eac8adca430de700342ca6ac8adca5150c700329c022b729b45490c700329ab22b729524dcbc700329ab22b7d952430de700329ab22b729ad6a5527d7757ca6ac8adca5490c800329ab22b86dca5490c700329ab22b885ca548f5700329ab22b7295243081700330ca6ac8adca4309c700000ca6ac8adca548bc6
  | 7, 1, 3 => 0x351d2b29ab22b5490c700329ab22b729a94b50c700329ab1ca5490c39c58700329ab22b881ca5490c700329ab22b7295253d0c700329c3eac8adca5490c700329b52ac8adca548f5700329ab22b7295c5490c700329ab22b851ca6a552700329ab22b72952430ac700000d2b29ab22b5290c600359ca6d4ab22b72952700329ab22b72952514f57ca6aca5e2b72952430bc800329ab1ca5490c27058700329ab22b7d9ca6a5527
  | 7, 1, 4 => 0x329ab22b7d952430747ca6ac8adca5490c378bc800352ca6ac8adca5490c70033bca6ac98e2b72952700351ca6ac8adca5310c700000ca6ac8adca3d49c600329b76ac8adca5490c700357ca6ac8adca4309c700329ab22b7295243000700329ab2638adca6a55270033bab22b729524300d70034aca6ac8adca5490c700329ab22b6b552430747002ac8adca6a5524300d70035bca6e7ab22b7290c700000ca6ac971ca548f56
  | 7, 1, 5 => 0x329ab22b72952430d2700329c3eac8adbe5490c700329ab22b729524302870034aab22b729c25490c700329ab22b729c2548bc700000ca6ac8adca54905600329bfeac8adca5490c700329ab2538adca5490c700329ab22b775ca5490c700329ab28a8adca5490c700000d2b29b9eac8ad0c600329ab22b7b1ca5490c700329ab22b7295243057700329b9eac8adca43074700329ab2a58adca6a552700329ab22b72952430367
  | 7, 1, 6 => 0xca6ac8adca54902600329b52ac8adf67295270034aca6ac8adb45490c700342ca62b72952430347002ac8ae21729524300d7ca6ac8adca6d15243074800329ab2638ad5243074700329ab26a8adca5490c70034cca6ac8adca5490c700329ab22b729a9605527cef29ab22b7295243007800329b52ac8adca6b552700000ca6ac8adca6a53760034aca6ac8ad524b50c700329ab22b821ca6a5527ca6ac8adca5492d430748
  | 7, 1, 7 => 0x342ca6ac7295243058700329ab2558adca5490c700329ab22b729b95490c700329ab22b7295243001700000ca6ac9722b72952600329ab22b8215243074700329ab26f8adca5490c70034aca6ac8ad52430bc7ca6ac8adca5490c2f074800329ab2358ad52430747002ac8adca549454300d700329ab22b729454b50c700329ab28d8ae165490c700329ab22b7290c0d02a700329ab2638ae2172952700329ab2a58ad52430747
  | 7, 1, 8 => 0x329ab22b729a95490c700000ab22b7290c2700d600329ab22b729a954881700329b52aca962b72952700329ab22b72952430dd70034aca6aca5e2b5490c700329ab22b729522f058700329ab22b729523d4d57ca6aca5e2b7295243074800329ab290729b45490c700329b52ac98e2b729527002ac8adca5490c03409700329b42ac8adca5490c700329ab2738adca4309c7002d4ab22b729524300d700329ab2638adca549457
  | 7, 1, 9 => 0x329ab22b72952358bc700357ca6ac8adca548f5700329b9eac8adca6a552700329ab22b7290c27099700351ca62b7295243034700329c66ac98e2b72952700329ab22b729525110c700329ab22b729524302e700329ab22b729523b8bc700329b52ac8ae0872952700329b9eac8ae167290c700329b52ac8adca54942700000ca6ac98e2b7289c600329ab1ca5490c1605470033bca6ac8adca5490c700329ab22b729522f0347
  | 7, 1, 10 => 0x34aca6ac8adca6a552700000ca6ac8ae017290c600000ca6ac8adca5488b600329ab22b7f5ca5490c700351ca6ac7295243058700329b9eac8adca6ed0c700000ca6ac8ad522f074600000ca6e78adca43034600329ab22b72952430b7700329c3eac8adca6a552700000ca6ac8adca6690c6ccb29ab22b72952430bc80034aca6ac8ad52430de700356d2b29ab22b5490c700329c36ac8adca5490c700329ab22b7295247d0c7
  | 7, 1, 11 => 0x329ab22b729524304d700329ab22b729523d4ed700000ca6ac729521604a600000ca6e7ab1ca43058600329b9eac8ae1d7290c7ca6ac8ae1672952430bc800329b9eac8adca4fd0c700329b9eac8ad5243074700329ab22b729525310c70035dca6ac8adca5490c700329ab22b885ca5490c700329c02ac8adca4309c7003298adca5492d43034700329ab22b729735490c700329b66ac8adca5490c700329ab22b7290c2700d7
  | 7, 1, 12 => 0x329b52ac8ae1b72952700329ab22b7a1ca5490c700329ab26a8ae167290c700329b52ac8adca5490c700329b22ac8adca5490c70032eca6ac8adca5490c700329b1eac8adca5490c700342ca6ac9ce2b7290c700329ab1ca5492d4305870034aca6ac8ad5243102700329c3eac8ad5243074700329ab22b729525150c700329ab28a8adca6a552700000ca6ac8adca65d526003298adca6d15243034700329ab22b7d5ca548f57
  | 7, 1, 13 => 0x329ab22b729374309c700329a5e2b7295243034700329c66ac8adca5490c700329ab22b7290c27092700000ca6ac8adca4309c600329ab22b729b25490c700000ca6ac8adca6a4d6600329b9ed4ab22b72952700329ab2408adca548bc700329acaac7295243058700329ab1ca6d15243058700000ca6ac971ca5490c600329ab2738adca548f57003298adca5490c2f03470034aca6ac8ad5243074700329ab22b72952430097
  | 7, 1, 14 => 0x329c670fab22b72952700329ab22b72986549377003298adcf7295243034700329ab2977295243058700329be6ac8adca5490c700000ca6ac8adca6195260034aca6d4ab22b72952700357ca6ac98e2b72952700329ab22b7295243069700329b16ac8adca5490c700000ca6ac9322b72952600000ab22b729523d40d600329c3ed4ab22b72952700329ab1ca5490c2f058700357ab22b729524300d7ca6ac8adca5493f430bc8
  | 7, 1, 15 => 0x329ab2558ae2172952700329b9eac8adca430f5700000d5ea58adca5490c600342ca6ac8adca548ff700329c02ac8adca548f5700329ab22b729523d40d700330ca6ac8adca5490c700346ab22b729b45490c700329be6e7ab22b7295270033bca6ac8adca6a552700000ca6ac8adca64152600329ab22b72952430a6700329ab1d272952430587003298adca5490c378347ca6aca5e2b7295243037800329ab22b72952430a87
  | 7, 2, 0 => 0x32dca6ac8adca5490c700329ab27398e2b72952700329ab22b7295239cbc700329ab22b6a55243074700329ab22b72952430d57002ac9ce2b729524300d700329b9eac8adbb5490c700329ab22b729c24309c7ca6ac8adca5490c39ccc80034aca6ac8ae165490c700000ca6ac8adca5f152600329ab2738adca4b50c7ca6ac8ae167295243074800329ab22b729522f09c700329ab1ca5490c378587002ac8adca559524300d7
  | 7, 2, 1 => 0x357ca6ac8adca5490c700357ca6a58adca5490c700000ab2638adca5480d600329ab22b729522f0ae7ca6ac8adca5490c2f0b2800000ca6ac8adca4301c600000d2b298ad52430346003298adca5490c1d034700329b52ac8adca6e552700329ab1ca58d5243058700329ab22b885ca6a5527ca6ac8addb72952430bc8ca6e7ab22b729524309c800000ca6ac8ad524300360033bca6ac8ad5243074700341ca6ac8adca5490c7
  | 7, 2, 2 => 0x329b9eac8adf67290c7ca6d4ab22b729524302380033bca6d4ab22b72952700000d2b29ab15243058600329ab22b729524d50c70034aca6ac8ad524fd0c700329ab1ca5490c1d058700329b52ac8adca6a552700329ab22b729895490c700329ab22b729524dcf5700329ab22b729524a90c7d5f29ab22b729524dd0c800329b9eac8adca6b50c7ca6ac8adca5490c3d4bc800329ab22b729a954945700000ca6ac8adca548f56
  | 7, 2, 3 => 0x329ab22b72952430d3700329ab22b5494543074700329ab22b72952430ed700329ab22b7290c27034700300ab22b729524300d700329ab22b72952430a0700329ab22b72952430eb700000ca6ac8adca6a49c600329ab2958adca5490c700329ab22b7290c27058700329ab22b7e9ca5490c700329afeac8adca548bc70033aca6ac8adca5490c700329ab22b8855243074700329ab22b7295243063700343ca6ac8adca5490c7
  | 7, 2, 4 => 0x329b52ac8ae2172952700329b9eaca962b7290c700329ab22b729565490c700329ab22b7290c3589c700342ca6ac8adca548bc7ca6ac8adca6b552430bc800329bf6aca962b5490c700329b9eac98e2b7290c700329b52ac8ad52430747ca6ac98e2b7295243044800329ab22b7295243030700329c02ac98e2b7295270032eca6ac8ad5243074700329ab22b7290c3b89c700329ab2638adca5480d700329ab22b7d5ca5490c7
  | 7, 2, 5 => 0xab22b729524300d600329ab22b5490c1d069700329ab2948ae215490c700329b52c8ab22b729527ca6ac8ae087295243060800329ab22b729925490c700329b52ac8adca54945700000ca70f859ca5490c6003298ae167295243034700329ab22b729c2548f5700329b9eac8ae087290c700000ca6ac8ad0c270746ca6ac8adf672952430bc800329ab2738adca5490c700329ab22b72952430dc700329be6ac8adca6a5527
  | 7, 2, 6 => 0x329ab22b7295243099700329ab2638adca54937700329ab22b72952430d17ca6ac8adca6a5524309c800329ab2167295243058700357ca6e78adca5490c7002adab22b729524300d7ca6ac98e2b72952430bc800329c1eac8adca5490c700329ab22b729524307c700000ca6ac98e2b729526002ac8adca549374300d700329ad2ac8adca5490c700329ab2938adca5490c700329b76aca962b7290c700329c362b885ca5490c7
  | 7, 2, 7 => 0x329ab28a9ce2b72952700000d0b29ab22b729a9600000ca5ca5490c16034600329ab22b72952430077003298adca5493f43034700329ab26d8adca5490c7ca6ac8ae0872952430bc800000ca6ac9cdca4dd0c600351ca6ac8adca548bc70034aca6ac8ad52430f5700329c66d4ab22b729527ca6ac8adca5490c2f0a9800357ca70f8adca5490c7002ac8adca5490c03408700000ca6d4ab22b7289c6ca6aca962b72952430bc8
  | 7, 2, 8 => 0x329ab22b729524b4bc700329ab1ca5493f4305870034aca6ac8adca5290c700329ab22b729523d4347003298adca5491b43034700329ab22b729522708b700329ab22b729ac5490c700329ab22b729524304a700357ca6ac8adca6a552700329be6d4ab22b72952700000ca6e7ab22b728bc6d4729b9eac8adca5490c800329ab22b729523d458700329c02ac8adca5490c700329ab22b729524305a700329ab22b729524300d7
  | 7, 2, 9 => 0x329ab22b729294309c700329c3ee7ab22b7290c7ca6ac8adca549454309c800329ab2638adca70952700329ab22b729b4548bc700329ab22b729523d4d6700329ab22b729b35490c70034aca6ac8adad5490c7ca6ac8adca6b552430748d474aca6ac8adca5490c8002ac8adca709524300d70034aca6acaa62b5490c700343ca6ac8adca6a5527ca6ac9ce2b729524303f800329ab22b78dca6b552700329ab22b729523d4ee7
  | 7, 2, 10 => 0x329ab6ac8adca5490c700329ab22b7295243108700329ab22b729524305d700329b6eac8adca5490c700329ab22b729524dd0c700000ca6ac8adf6548de600351ca6ac8adca54905700329ab22b7295243092700000ca6ac8adca5490c600000ca6ac8adca548816ca70fab22b729524b50c800329c02ac8adb45490c70034aca6e7ab22b7290c70034aca6ac8adf65490c700000ca6ac8ad523d474600357ca6ac8ad52430747
  | 7, 2, 11 => 0x329ab22b729524b10c7ca70fab22b72952430bc800342ab22b729525150c70034aca6aca962b5490c7ca6ac8adca5490c2f0ac800329ab22b7290c39c9c700357ca6d4ab22b72952700329ab22b729524302a70034aca6ac98e2b5490c700329ab2978adca548bc7ca6e7ab22b72952430bc800329ab22b7295243008700329ab2738adca6a552700329ab2a48adca5490c700329ab2aa8adca5490c700000ca6d08adca548f56
  | 7, 2, 12 => 0x329ab2638adca54834700329ab22b7299a548f57002ac8adca5490c3b80d70034aca6ac8ae085490c7002ac8adca5490c0d00d7d2b29ab22b72952430bc800329ab2638adca54858700329ab22b899ca5490c700000ab22b729a95480d600000ca6ac8adbe5490c6003298adca5490c3d434700329c02aca5e2b5490c700329ab22b895ca5490c7002ac8adca5490c1600d700000ca6ac8adca6a52d600329ab2908adca5490c7
  | 7, 2, 13 => 0x329ab2638adca548d6700329ab22b729c25490c700000ca6ac8adca54828600000ca6aca5dad5490c600000ca6ac94e2b72952600000ca6aca2a2b729526003298ca2b72952430347002ac8adca5490c3580d700329c7eac8adca5490c700329ab1ca5490c3d458700000ca6ac8adec72952600329ab2638adca548ee700329ab2a198e2b72952700329ab2738ad5243074700329c16ac8adca5490c700329ab22b72952378bc7
  | 7, 2, 14 => 0x32bca62b7295243034700329b9eac8adca6a50c700329ab22b729524303f700329bf2ac8adca5490c700329ab2688adca5490c700329c02ac8adca6a5527003298adca6b55243034700000ca6ac98e2b54874600329ab22b729a95480d700329ab22b729524f50c700329ad2ac8ad5243074700329ab2639222b729527ca6ac8adca5490c358d1800000ab22b5490c1d00d600351ab22b885ca5490c700329ab2708adca5490c7
  | 7, 2, 15 => 0xca6d0ab22b72952600000b52ac8adca5480d600000ca6ac9562b72952600329ab1ca6b55243058700000d2b29ab22b548bc600329ab22b729525210c700329ab22b729522f074700357ca6d48adca5490c700342ca6ac8adca4309c700329ab22b78dca5490c7003298adf6729524303470033bca6e7ab22b7290c700329ab22b7ddca5490c70034aca6ac8ad525290c70035cd2b29ab22b5490c700329b52ac9ce2b729527
  | 7, 3, 0 => 0x329ab22b729524302370034aca70fab22b5490c700329ab22b7295243034700329a962b72952430347ca6ac8adca6a552430bc800329b9eac8ae217290c700000ca6ac8adca6a552600329ab22b729523d4e7700329ab22b729695490c700329ab22b729524305870032998e2b729524303470034aca6e7ab22b5490c700329ab1f67295243058700329c02ac8ad5243074700329ab22b5490c1d00d700329ab22b729523d49c7
  | 7, 3, 1 => 0x329ab22b7299a500332ca6ac8adca548bc700329b9ed4ab22b7290c700329ab2a57295243058700329c02d4ab22b72952700329ab22b72952430d6700329b52ac8adca5480d700329ab22b805ca6d10c700329b9eac8adca5150c700329ab26372952430587003298ae0872952430347d2b29ab22b7295243074800329ab22b72952430ee700329ab2a18adca5490c700329ab22b729a9549377cef29ab22b72952430bc8
  | 7, 3, 2 => 0xca6d08adca5490c60034cd2b29ab22b5490c700329ab22b859ca548bc7ca6ac8ae2172952430bc8ca6ac8adca5cd52430bc8ca6ac9ce2b729524309c800000ca6ac8adca5cd52600329ab22b5493743074700329ab2087295243058700000ca62b7290c0d02a600329ab22b72952430ec700000ca6ac8ad5243074600329ab2488adca5490c7ca6ac8adca5490c2f0b7800000ca6ac8adca548b7600351ca6ac8adca4309c7
  | 7, 3, 3 => 0xca62b729522f034600329be6e7ab22b7290c700329ab22b729b44309c7ca6d4ab22b72952430bc800329ab2638adca5489c700329ab22b729520d028700342ca6ac8adca548f5700000ca6d4ab22b72952600329ab22b729c26a552700000ca6c8ab22b72952600000d2b29ab22b549026ca6ac8adca54945430bc8002ac8adca5490c2700d700000d36ac8adca5490c600329ab22b7292d4309c700345ca6ac8adca5490c7
  | 7, 3, 4 => 0xca70d8adca5490c600329b9e2b7295243034700000ca719ab22b72952600000ca6aca522b5490c600329ab22b7290c2f09c700329ab22b7299a5490c700329ab2408adca5490c700329ab26f8ae217290c700329ab2638adca548e7700329ab22b81d525150c700357d46ac8adca5490c700329ab22b729ab5490c70000000329ab25c729525002ac8adca5490c39c0d700329b52ac8adca54937700329ab22b7c1ca5490c7
  | 7, 3, 5 => 0xca6f9ab22b72952600329b72ac8adca5490c700329ab22b7295243012700329ab2978adca4309c700329ab22b7295243003700329ab22b72952430f270034acef29ab22b5490c700329c3e2b72952430347003298adca571524303470034aca6ac8ada95490c700329ab22b72952430e570034dca6ac8adca5490c700329ab22b7095243074700329ab22b805ca5490c700000ca6ac729522f058600329ab22b729524fcbc7
  | 7, 3, 6 => 0x329ab22b729a954834700329ab22b729524a50c700329ab22b7295243051700329c3eac7295243058700329ab22b729523d4c3700351ca6ac8adca548f5700000ca6e78adca4fd0c6d5f51ca6ac8adca5490c800329ab22b729a954858700329ab22b7297c5492d7d5f29ab22b89dca5490c800329c16d4ab22b72952700329ab22b7d552430f570034aca62b7295243034700329b9eac72952430587ca6e7ab22b875ca5490c8
  | 7, 3, 7 => 0x342ab22b729524300d700329ab22b7290c2709070034aca6ac8ae215490c700000ab22b5490c0340a600329ab22b7290c27096700000ca6e7ab22b728f5600357ca6e7ab22b7290c700329ab22b7290c3789c7003298adca5490c0d028700000ca6ac8adbb5490c60034aca6ac7295243058700329ab22b729a9548ee700329b8eac8adca5490c700329ab22b7295243033700329b52ac8adca709527002ac8adca5490c0340b7
  | 7, 3, 8 => 0x329ab22b5490c1d034700329ab22b72952430e7700329c2aac8adca5490c70034aca6ac8ad525150c700000ca6ac8ada9548746ca6ac8adca549374309c800329ab22b5a55243074700329ab22b5490c1d058700329ab22b729524b4f5700342ca6ac98e2b729527d5f29ab22b729524b50c800329ab1ca5490c160577002ac8adca549164300d700353ca6ac8adca5490c700329ab22b729524309c700329ab22b729a9548d67
  | 7, 3, 9 => 0x329ab22b7290c27074700329ab22b729523d4bc7d5f29ab22b72952430bc800329ab22b5490c0340a7002ac8adca5490c0340c700329ab26372952430e7700329ab22b72952430ae700329ab22b5490c35874700329ab22b729522f0b2700329ab22b779ca5490c700329ab22b891ca5490c700329ab22b5490c3b87470034aca6d4ab22b5490c700329ab22b76dca548bc700329ab22b729b4548f5700335ca6ac8adca5490c7
  | 7, 3, 10 => 0x329ab22b729965490c700351ca6ac98e2b72952700329afeac8adca5490c700329ab2978adca548f570033bca62b7295243034700329b52ac8adca548ee7003298adca6a55243034700351ab22b729524300d700329b9eac9ce2b7290c700329ab22b72952430a3700329b52ac8adca54823700329b52ac8adca54834700329c2aaca95ca5490c700357ca6ac8adca54908700000d2b29ab22b4309c600329b52ac8adca548587
  | 7, 3, 11 => 0x342ca6ac8adca5490c700000ca6ac8ad524300a6002ac8adca5492d4300d700329ab22b729ad548bc700329c1ee7ab22b7290c700329ab270729525150c700000ca6e7ab2638adca60033bca6ac7295243058700000ca6d4ab22b54874600329ab2638adca54844700329ab22b7d1ca5490c700329ab1ca6a55243058700000b9eac8adca4300d600329ab22b729524300b700329b52ac8adca548d67003298adca5490c0d02e7
  | 7, 3, 12 => 0xca6ac8ae084b50c600329b9eac8adca4300d700329ab2638adca6d152700329ab22b7290c2708b700329ab22b729524306e7002ac8adca6d1524300d700329ab1ca5491f430587003298ae217295243034700000d5f4aab22b5490c600329ab22b7d9ca548bc7ca6ac9ce2b72952430bc800329ab22b729524301c700329ab22b729524590c700329ab2638adca5492d70034bca6ac8adca5490c700329ab22b729523d4de7
  | 7, 3, 13 => 0x329ab22b729a95489c700329ab24c8ae1672952700329b522b72952430ee700000ca6baab22b7290c600329ab22b729524300c700329ab2638adca548bc700329b522b7295243034700329ab22b859ca4309c700329ab2217295243058700000ca6aca362b5490c6002ac8adca5490c2f00d700329c02e7ab22b7290c700329ab22b7295243054700329b26aca962b729527003298adca5494543034700329ab22b72952430ff7
  | 7, 3, 14 => 0x329ab22b729a9548e7700329ab25c8adca548f5700329ab22b89dca5490c700000d2b29ab22b548f5600329ab22b729523d474700357d2b29ab22b5490c7002aca5e2b729524300d700329ab22b729522f0a9700329ab1ca5494543058700329ab22b72952430c8700329ab22b7295243005700329ab2a88adca5490c700329ab2a58adca548bc70033bab22b72952430f5700329ab1ca5490c1604d700000ca6ac8adca5290c6
  | 7, 3, 15 => 0x329ab22b5490c27074700000ca6ac8adca5484a6002ac8adcb729524300d700000ca6e7ab22b7290c600329ab22b72952430447ca700ab22b72952430bc8ca6ac8adca5490c2f00d800000ca6fdab22b5490c600329ab22b7d9ca548de700329ab22b821ca548bc700329ab29798e2b72952700329ab22b72952430c3700329b52ac7295243058700329ab22b7298c5490c700351ca6ac8adca5490c700000ca62b7290c270346
  | 7, 4, 0 => 0x329ab22b815ca5490c700329ab22b729a965952700329acaac8adca5490c700329b26ac8adca5490c700329ab22b729b45490c700329ab22b729be5490c700329ab22b811ca5490c700329ab22b5490c39c74700329ab2638adca548de700329ab22b729524b50c700329ab22b7295243060700329b9eac8adca4dd0c7002ac8adca5490c3780d700000ca6ac7290c27058600351ca6ac98dca5490c700329ab22b7293f4309c7
  | 7, 4, 1 => 0x2ac8adca5490c1d00d700329ab22b729c55490c700329ab22b6d1524b50c700342ca6ac8adca6a5527ca6ac8adca54937430bc800000ca6ac8adca54908600329b52ac8adca548e7700329ab297729ad5490c700329ab22b72952430bc700329ab273729524dd0c700329ab22b729905493f700329ab22b729524ad0c70034aca6ac9ce2b5490c700329b52ac8adca5489c700329ab22b7299a430f5700000ca6ddab22b7290c6
  | 7, 4, 2 => 0x357ca62b7295243034700329ab22b749ca5490c700329ab22b729524910c700329c3eac8adca548bc700329beeac8adca5490c700329ab22b729522f0ac700329b9eac8adca7090c700000ca6ac8ae075490c600329ab2978adca5490c700000d2b29ab2638ad52600329ab2638adca54874700329b9eac8adca548bc700000ca6ac9aa2b7290c600329c7ee7ab22b7290c700000d2aac8ad524300d600329ab22b859ca548f57
  | 7, 4, 3 => 0x329ab22b7290c3d49c700329ab2978ad524b50c7ca70fb9eac8adca5490c800329ab22b72dca5490c700329ab22b73dca5490c700329ab22b72952430f3700342ca6ac8ad5243074700329b8e2b729525150c700329ab22b72952430cf700000ca6ac9be2b7290c60034aca6ac8adca548bc700329ab25c72952430f5700329ab22b7b1ca6d152700329ab22b7295250d0c700000ca62b729523d43460032dca6ac72952430587
  | 7, 4, 4 => 0x329ab22b7295243105700329ab22b729a963152700351ca6ac8adca6a5527d4729ab22b7295243058800329ab22b7295243090700000ca6ac729523d458600329ab22b729524fcf5700329ab22b7295243096700329ab22b5490c1d06e700357ca6ac729524305870034aca700ab22b5490c7ca700ab22b7295243074800329ab2638adca6c55270034aca6ac8ad524300d700329ab22b72952430de700356ca6ac8adca5490c7
  | 7, 4, 5 => 0x329b9eac8adca43034700329ab22b729524306c700000ca6e7ab22b729a960035bca6ac8adca5490c700329ab2438adca5490c700329ab22b729521604a700329b9eac8adca43058700329ab22b7cdca5490c7003298adca5490c0d030700342ca6d4ab22b72952700329ab22b729635490c700329ab22b729a94dd0c7ca6ac9ce2b859ca5490c800351ca70fab1ca5490c700000ca7008adb45490c6ca6ac8adca70952430bc8
  | 7, 4, 6 => 0x329b9eac8adca430d6700329ab25c8adca5490c700000d2b29ab22b5490c600329ab22b7295243074700351ca6ac8ad5243074700329ab2638ae1672952700000d5f29b522b72952600329ab28b8adca5490c700329ab22b729ad4309c700000ca6ac8ade372952600329ab22b729a95492d7003299ce2b7295243034700329b9eac8adca430ee700329ab22b79dca5490c7002ac8ae16729524300d700329ab22b72952431027
  | 7, 4, 7 => 0x329ab22b5492d430747ca6ac8adca6a55243081800329ab22b729a9548bc700000d2aac8adc25490c6ca6ac8adca5490c2f058800000ca6638adca54834600000ca6e7ab22b43074600329ab27372952430587000008adca5490c0d00d600000ca6ac8adca5310c600329ab22b729b46a552700329ab22b7d9ca4309c70034aca6ac8ad524dd0c700329ab22b7295243015700329ab23b8adca4309c700329ab22b759ca4309c7
  | 7, 4, 8 => 0xca6ac8adca5482360034aca6ac8adca549027
  | 8, 0, 0 => 0xcef29ab22b72952431f29ab22b729a95490c7d2b29ab22b72952431f29c3eac8adca5490c7ca6e7ab22b72952431c00ca6ac8adca548bc6ca6ac8ae0872952431f29ab2a58adca5490c7ca6ac98e2b72952431f29ab22b7d9ca5490c7ca6ac8adca6b552431f29ab22b72952430f5700329ab1ca5490c161b29ab22b729524fd0c7003298adca5490c0d1b29ab22b859ca5490c7
  | 8, 0, 1 => 0x329ab22b729a9549b29ab22b72952430587ca6ac8adca70952431f29ab22b729524dd0c700329ab22b72952431b29c02ac8adca5490c7ca6ac8adca5490c035c00ca6ac98e2b729526002ac8adca5490c035b29ab2738adca5490c700329ab22b729523d5b57ca6ac8adca5490c700329ab22b7290c271b29b52ac8adca5490c7ca6ac8adca54945431f29ab22b885ca5490c7
  | 8, 0, 2 => 0xca6ac8adca5490c1d1f29ab22b72952430de7ca6aca5e2b72952431f29ab22b72952430bc7ca6ac8adca6d152431f29ab22b729524b50c700329b9eac8adca431b51ca6ac8adca5490c7d0b29ab22b72952431f29ab22b72952430e77ca6ac8adca5490c271c00ca6d4ab22b72952600329ab22b5490c1d1b29ab22b72952430d67ca6ac8adca5490c3b9f29ab22b72952430347
  | 8, 0, 3 => 0xd2b29ab22b5490c6
  | 9, 0, 0 => 0xca6ac8adca5490c6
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
  | 0, 0 => 0x1c71c731ca000001c730000003ffc0f03900ffffffffff00fff03ff00700ffffffffff00fff0000fff00000fffffff
  | 0, 1 => 0xff000fffffffff00000001ca00ffffffffff00fff000000000000ffff00000000fc00ff800fc003f0fc600e38e38ce35
  | 0, 2 => 0xff0001c030080ffff03ff0070f00003ff007fffff0000fffff000fffffffff0000000fff000000000e35fffff0000fff
  | 0, 3 => 0xff03ffc0f039fffffffff03fff000fffffffff000fc0f03900000e00c031ff03ffc0f039ff000fffffffff000fc0f039
  | 0, 4 => 0xffffffffffffff1c71c731caff000fffffffff0001c731caff0000000000000001c730000000003f0fc6
  | 0, 5 => 0xf0000fc00ff8f0000fc00ff800000e3fcff70000003f0fc600fc003f0fc60000003f0fc600e38e38ce3500000e38ce35
  | 0, 6 => 0xffff0000007fffffffffffffffff0000000ff000fffffffff000000000000000ffffe3500000ffff00000000ffff000
  | 0, 7 => 0xff03f0000039000380000031ff03ffc0f039fffff0000fffff00700000080ffff03ff007fffff0000fff0ffff03ff007
  | 0, 8 => 0xffffffffffffff1c71c731cafffff0000fffff1c700001caff0000000000ff03ffc0f039ff03ffc0f039fffff0000fff
  | 0, 9 => 0xfc003f0fc600fc003f0fc600fc00000fc600e38e38ce3500e38e38ce3500e380000e35000000000000ff1c71c731ca
  | 0, 10 => 0xff000000000000fff0000e3500fff000000000fff0000000f0000fc00ff8f0000fc00ff8f00000000ff800ff80000ff7
  | 0, 11 => 0xf03f000f0010f0070003000ffffffffffffff000000000000fffffff000ffffffffffffff000ffff000fffff0000fff
  | 0, 12 => 0xff1c700731caff1c71c731ca0f1c71c731ca0ffff03ff0070f1c70073002ff03ffc0f0390ffff03ff0070f03f000f001
  | 0, 13 => 0xffff0000000003ff00000fc003f0fc600fc003f000600e38038ce3500e38e38ce3500e38038c0050f1ff007f003
  | 0, 14 => 0xfffffffffff0f000fc00ff80ffff1fff1cf0ffff03ff0070f000000000000fff03ff00000fff03f000600fff0000000
  | 0, 15 => 0x1c03000fffff03ffffff000003ffff8ffffffffffffff0000000000f0ffffc00ff8fffffffff03ffffff03fffff
  | 1, 0 => 0xff0071c731caff007fc0f039ffffffffffffff1c71c731caff03ffc0f039ff007fc0f039ff0071c03008ff0000000000
  | 1, 1 => 0xe38e38c03500e38e00ce3500038e38ce3500e38e38ce3500038e00c031000000000000ff1c71c7300aff1c71c031ca
  | 1, 2 => 0xfff00000000003f000000000038fc0f031ff007fc0f00800000ffff00000000fc0f000f0000fc00ff8f0000fc00038
  | 1, 3 => 0xfffc003f0fc6fffffffff03fffffffc0ffffff03ffc0f039ff000fc0f000ff000fc00038ff00000000000003fe00c031
  | 1, 4 => 0xf0fc0fff003effffffc0ffff00fc0fc0ffc6ff1fffc0f1fbff03ffffffff0003f03f0fc6ff03ffc7f1fbffffffffffff
  | 1, 5 => 0xffff000000001c73000f0000fc00ff8f00001c001c8001c003f0fc600fc003f0fc6001c000701c2fffffffff03f
  | 1, 6 => 0xff0000000000001c71c73000f01c71c001c8001c700701c200fff0000000001c70000000f00001c731c8001c01c731c2
  | 1, 7 => 0xfffff1fff1cffffff1c73fffff1c7fffffffff1c71c731caff1c70000000ff0001c73000ff0001c001c8ff1c000701c2
  | 1, 8 => 0x1c7e38ce35ff1c7fc7f1fbff1c71fff1cfff1c71c73fffffffffffffffff000fc00ff8ffe38e38ce35ff1fffc7f1fb
  | 1, 9 => 0xfffff1fff1cff0e381f8c1cdff1ff1c7f1cbfffff1c73fff00e381c73e35ff1ff1c731fbfffff1c731cfff1c7fffffff
  | 1, 10 => 0xe00e38ce3500e000380e0400000000000000e000000000000000380000000000000e00ff1fffc7f1fb001f8e07c1f3
  | 1, 11 => 0xfc00ff800000e000e3000000000000000000000000000000e000000ffe071f83e0c00e380380e3500e0003f0fc6
  | 1, 12 => 0xe38c00000000000000000000000000000e00e380e340f1c7e073e3200038e00ce3100e38e000e3500000e38ce35
  | 1, 13 => 0xe380000e3500e38000000000000000000000000e38ce3000e00e38ce04ff1c7e38c1ca00038e38c03100000e38ce35
  | 1, 14 => 0xe380000e3500000e38ce3500000000000000e38e38c00000e38e000e3000e380380e04ffe381c731ca00e38e00c031
  | 1, 15 => 0xe000380e0400e000000000000000380000000000000e00001c71c731ca00038e00c03100fff03ff00700e38038c005
  | 2, 0 => 0xe38ce3000e00e38ce0400000e38c00000000000000000e00e380e3400000e000e3000000000000000000e000000
  | 2, 1 => 0xfffe3ffe3700fffe38cfff00e38fffffff00e38e38ce3500e38e38c00000e38e000e3000e380380e0400e380000000
  | 2, 2 => 0x3f0fc600ffffffffff00fffe38ce3500e38ffffe3500e38ff8cffd00000fc00ff800ff8e3fcff700e3fff8fe3d
  | 2, 3 => 0xfffffe38cffffffff0000fff00fffe38ce3500ff8e38cff7ffe38fffffffff000fffffff00e38ffffe3500e38e3fcff7
  | 2, 4 => 0xe3fe38ce35ffe3ffc0f03900e38ff8fe350ffffe3ffe370ffff03ff00700fffe38ce3500e38e3ffe3500ff8e3fce37
  | 2, 5 => 0x3f0fc600000fc00ff8000000000fc0000000000000000000000000000000000000ffe3fff8fe3dff03ffc0f039
  | 2, 6 => 0x3f000000000000000000000000000000e000380fc4001c00070fc20f03f000ffc1f00000000ff800fc00000fc6
  | 2, 7 => 0xfc000000000000000000000000003f0fc000e0003f0e040000003f0000001c003f01c2ff03f03f00390000003f0fc6
  | 2, 8 => 0x3ffc0f0390000003f0fc600000000000000fc003f000000fc00000fc000fc00380e0400fc00000000fffc0fc0f039
  | 2, 9 => 0xfc000000000000003f0fc000e0003f0e040000003f000000e000380fc4000000000fc000000000000000e000380e04
  | 2, 10 => 0xfc003f0ff700ffffffffff00fff03f0fc600fff03fffc700fff03f0fff00fc003f0fc600fc003f000000fc00000fc0
  | 2, 11 => 0xff803f0ff700fc003f0fc6fffc703f0fcefffc0fffffffff000fffffff00fc0e3fcff700fc003f0fc6fffc01ff3fce
  | 2, 12 => 0xfff03f0fc600fc003fffc600ff803fcff700ff803fcfc7fffff03f0ffffffff0000fff00fff03f0ff700fff03f0fc6
  | 2, 13 => 0xfc703f0fc6fffc71c731caff1c71ff31caff0071ff3008ff1c71c73fcaff0071c03fc80ffff03fffc70ffff03ff007
  | 2, 14 => 0xe38e38ce3500000e000ff0000000000fc0fffffffffffffffc71ff3fcefffc003f0fc6ff1c71c731caff0000000000
  | 2, 15 => 0xfc0e3f0ff600fc003f0fc600fc003f0fc600e38e38cff5000000000fc000e38e38ce3500000000000000e38e38ce35
  | 3, 0 => 0xfc003f0fc600e38e3fce350000003f000000e38e38ce3500000000000000e38e38ce3500000e3fc0000000003f0000
  | 3, 1 => 0xfc0000000000e38e38ce3500000000000000ff8000000000fc0000000000e38e3fcff500fc0e3fcfc600fc003f0fc6
  | 3, 2 => 0xe38e38ce3500000000000000ff8e3fce3500ff8e38cff500ff803f0ff700ff803f0fc600fc003f0fc600ff8e38ce35
  | 3, 3 => 0xfc003f0fc600e38e38cff500000e000ff000ff803fcfc700ff803f0ff700fc003f0fc60000003f0000000000000fc0
  | 3, 4 => 0xff8e38ce3500ff8000000000fc0e3fcfc600fc003f0fc600e38e3fce3500000e3fc00000000000000000fc0e3f0ff6
  | 3, 5 => 0xfffffc0000700000fc00ff800000fc0000000000000000000000000000000ffffffffff00ff8e3fcff700ff803f0fc6
  | 3, 6 => 0xf00003ff00700ffffffffff00000fc00ff800000000000000000000000000000fc00fc000000fc00e3000000fc00000
  | 3, 7 => 0xfc0000000000fc0000000000e000ff0000000000fc0000000000fc000000000000000000e000e30000000000000
  | 3, 8 => 0xf00000000000f0000fc00000f00000000fc0f0000e000e30f0fff03ff007f0000000000000000fc00fc000000fc00e30
  | 3, 9 => 0xff000fffffffff000fc00ff8ff000fc0fff9ff000fc00ffff0fffffffffff0000fc00ff8f0000fc00000f00000000fc0
  | 3, 10 => 0xff1c7fc731caff03ffc0fff9ff000fc00ff8ff03ffc0f039f0000fc0fff8ffffffc00fffff000fc00ff8fffff0000fff
  | 3, 11 => 0xe38e38ce3500000ff8c000f0e00ff80ffcf0000fc00ff8ff1c7fc73ffaff000fc00ff8ff1c71c731caff1c71c731ca
  | 3, 12 => 0xf0000ff8cff8f0000fc00ff8f0000fc00ff800e38ff8cff500e38ff8ce3500000fc0000000e38e38ce35000000000000
  | 3, 13 => 0xf0000fc00ff800e38e38cff5000000000fc000e38e38ce3500000000000000e38e38ce3500000000000000e380000000
  | 3, 14 => 0xfff0000f0e38ff8cffdf0000fc00ff8f0e38e38ce35f0000000000000e38ff8ce3500000fc00000f0e38fc00ff8
  | 3, 15 => 0xfc003f0fc600fc00000000f0000fff0ff8f0000fc00ff8f0000fc00ff800fc0fff0fc600fc003f0fc600fc003f0fc6
  | 4, 0 => 0xf0000fc00ff8f0fc003f0fc6f00000000000f0fc0fc00ff8f0000fc00ff800fc003f0fc600fc003f0fc6000000000fc0
  | 4, 1 => 0xfc000fc003f0fc600ff803f0fc600ff8e38ce3500ff8fffcff700fc003f0fc600e38fffce35f0fc0fff0ffe
  | 4, 2 => 0xffffffffff000000000000000000000000f0ff8fffcffff0fc0fff0ffef0000fc00ff800ff8e3fcff700fc003f0fc6
  | 4, 3 => 0xe3fc0000000003f00000000003f000000000000000000000e38c000000000000000000001c73000ff0000000fff
  | 4, 4 => 0xfc000000000003f000000000e38c000000001c7300000fff0000fff00000000000000000fc00000
  | 4, 5 => 0xffff000ff000ffff1ca00000ffff03100ffffffffff00000ffff00000000fc000000000003f0000000000000000
  | 4, 6 => 0xffff000ff007ffff0080ffffffff0070ffff03ff0070ffff03ff007ff000fffffffff000fffffff00000ffffe35
  | 4, 7 => 0xff000ffff000ff1c71c731caff0000000000ff1c71c731caff03fffff039ff03ffc0f039ff03ffc0f03900038ffff031
  | 4, 8 => 0xffffe3000000ffff00000000ffff00000e00ffffe0400000ffff000ffffffffffffff1c7ffff1ca
  | 4, 9 => 0xe38e3fce350000003f00000000003f000000e38e38ce3500000000000000e38e38ce3500000000000000e380000000
  | 4, 10 => 0xe38e3fce3500e0003f0e0400e38e38ce35000001c7300000000000000000e38ffff00000000ffff00000e38ff8ce35
  | 4, 11 => 0xffffe3000000ffff00000e00ffffe0400000ffff00000000000000000e38ff8ce3500000fc00e30000000000000
  | 4, 12 => 0xfffffc000000ffff00000000ffff00000ffffffffff00e38ffffe3500e38ffff00000e38e38ce3500e380000000
  | 4, 13 => 0xfc003f0fc600000000000000fc0ffff00000000ffff00000fc003f0fc600fc003f0fc600fc003f0fc600fc00000000
  | 4, 14 => 0xe38ffffff500000ffff000fffc7fffffce00fc0fffffc600fc003f0fc600000fffffc000000ffff000
  | 4, 15 => 0xffff00000ff8e3fcff700fc003f0fc600000000000000fc003f0fc600ff803f0fc600fc003f0fc600ff8e38ce35
  | 5, 0 => 0xfc003f0fc600e38ffffe3500000ffff00000ff8e3fcff700fc003f0fc600e38e38ce3500000000000000ff8ffffe35
  | 5, 1 => 0xffff000f0000fc00ff8f0000fc00ff8f0000fc00ff800000000000000ff8ffffff700ff803f0fc600fc0fffffc6
  | 5, 2 => 0xf0000ffffff8f0000fc00ff8f0000ffff000f0000fc00ff8f0000000000000000fffffc000000ffff00000000ffff000
  | 5, 3 => 0xf0000fc00ff800e38ffffe3500000ffff00000000ffff000000000000000000000000000f0000fc00ff800e38e38ce35
  | 5, 4 => 0xe38000000000000fffffff000000000000f0fc0ffffffef0000fc00ff800fc003f0fc6f0e38ffffffdf0000ffffff8
  | 5, 5 => 0xfff0000000fffff00001ca00ffffffffff00fff000000000000000000000000000000000000000000000fc00000000
  | 5, 6 => 0xfff0000000ffffffc0f039fffff1c030080ffff03ff0070ffff03ff007fffff0000ffffffff0000fff00fff0000e35
  | 5, 7 => 0xfffff1c731cafffff0000000ff1c71c731caff000000000000fff1c73000ffffffc0f039ff03ffc0f03900fffe00c031
  | 5, 8 => 0xfffe38c00000fff000000000fffe000e3000fff000000000fff0380e0400fff0000000fffff1c73fffffffffffffff
  | 5, 9 => 0xe38e38ce3500000e38c00000e38e38ce3500000e000e3000ff8e38ce3500fc00380e0400e38e38ce35000000000000
  | 5, 10 => 0xfff0000000ffffffc0f03900ffffffffff00fffe38ce3500fffe38c00000fffe000e3000fff0380e0400fff0000000
  | 5, 11 => 0xfc000ff803f0fc600fc003f0fc600000000000000fff03f000000fff000000000fff0000fc000fff0000000
  | 5, 12 => 0xfff03f0fc600fff03f000000fff0000fc000fff000000000fff000000000fc003f0fc60000003f000000fc003f0fc6
  | 5, 13 => 0xe38e38ce3500000000000000fffe3fce3500fff000000000fffe38cff500fff0000000fffff1ff3fce00fff03f0ff7
  | 5, 14 => 0xfffe38ce3500fff000000000000e3fc00000e38e38cff500000e000ff0000000000fc000ff8e3fcff700fc003f0fc6
  | 5, 15 => 0xf0fff0000000f0000fc00ff8f0000fc00ff8f0000000000000ffffc0000000fff000000000fffe3fcff700fff03f0fc6
  | 6, 0 => 0xf0ffffff0ffef0000fc00ff8f0fffff8cffdf0ffffc00ff8f0000fc00ff800fffff8ce3500fff0000000f0ffffc00ff8
  | 6, 1 => 0xfffffff00000fff03f000000fff000000000000ffff00000000fc0000000000ffff00000000fc00000000000000000
  | 6, 2 => 0xfffe38ce3500fff000000000e38ffffe3500000ffff00000000fc00e3000e38e38ce35000000000000fffffffff1ca
  | 6, 3 => 0xffffffffc600fff03f0fc600fff000000000000fffffc000000ffff00000fc003f0fc600fffffffe3500fffffff000
  | 6, 4 => 0xf0000fc00ff800fffffffff700fff03f0fc600fff000000000000ffff0000000003f000000fc003f0fc6000000000000
  | 6, 5 => 0xff0071c03008fffff03ff007fffff0000fffff1c700001caff000fffffffff0001c731caff0000000000f0fffffffff8
  | 6, 6 => 0xff000e000e30ff0000000000ffe000380e04ff1fffc7f1fbfffff1c73fffff1c71c731caff0001c73000ff03ffc0f039
  | 6, 7 => 0xff0000000000ff0000000fc0ff0000000000ff0000000000ffe38e38ce35ffe380000000ff000e38c000ff0000000000
  | 6, 8 => 0xff0000000000ff0000000000ff000fc00000ff0000000000ffff8e3fcff7fffc003f0fc6fffc00000000ff00003f0000
  | 6, 9 => 0xff00003f0000ff0000000000ff0000000000fffc0fff0ffeffe38ff8cffdff000fc00ff8ff000fc00000ff0000000fc0
  | 6, 10 => 0xfffff0000000ff000ffffff8ff000fc00ff8ff0000000000fffc0fffffc6ffe38ffffe35ff000ffff000ff000fc00000
  | 6, 11 => 0xfffffffff000ffffffc00ff8fffff03f0fc6fffff0000fc0fffffe38ce35fffff1c731ca
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc30c310c8000820c310400001b48050180049225b52400049201250000024924906d8002490000498000002490240
  | 0, 1 => 0x220002490342220000000102006db6db56d8006db4925498004926db5240002496c906d8006c025b06c0006186184610
  | 0, 2 => 0x44000100200007492036f00707000024a007332490000dbf330002490b6733000000092711000000082522249000059a
  | 0, 3 => 0x5501bd80f03955492912f02155000b49a26155000900a0211100080080214401b5807018440003492240440001002000
  | 0, 4 => 0x110008208825666db7df77da660c31c731ca6600034d23426600014521426600010421024400014520402200024d0342
  | 0, 5 => 0x70249fc90ff870000b490b6033000a6d8b6733000a6d8b67226c027f0fc62200026d0b4611618e38ce3511000a288a25
  | 0, 6 => 0xb9240000007776dbfffffff776dbdb6fdbf77000b6dab6777000924a92755000b6daa6544492ffff24044000b6da240
  | 0, 7 => 0x9902d00000391102800000318801f48050188824d00004988800500000080f924024a0073b92400009270bdb60125007
  | 0, 8 => 0xaa7df6db57daaa1c70c311caaa34d000059aaa145000018aaa1040000102dd02d900a0399903f48050399926d00004b9
  | 0, 9 => 0x22b4026d0fc622fc025b0fc622b400000d8611a28a288e3511e386184e3511a280000c35118200000825ee14514521ca
  | 0, 10 => 0xbb924000092799b6d0000cbd88fff492549888b6d0000498f0249b490ff8b02496c90ff8b02490000db833b680000db7
  | 0, 11 => 0xc01600070000c0060003000ffb6db6dafffff924924a927ccb6db6da6d8bbfff6db5fffbbdb66db5b67bbb6d0000dbf
  | 0, 12 => 0xae1c7006318a6e18614731420e1c70c730ca0e59601670020e18600630025d036900f0210d4b6012f0010d036000f001
  | 0, 13 => 0x44492b7ff24004492036f00022d8027f0b4602d80036000611e38030cc3511c30a38ca2501c30030c0050f1b6006f003
  | 0, 14 => 0xffff6fff6df0fb6d6eda6df0fdf70f7f0cf0fdb6036f0070f924024a0070cdb6036f0000adb6036500608db60125000
  | 0, 15 => 0x440021803000bffff036fdbfb46db036fdb87fdb6b7ffb677f924924a92778db6b5b5b605fdb6936f0273fdb6036f927
  | 1, 0 => 0xee0071c5314add007980b029cc6df7db76d8cc0c71c330c8cc01f5807018cc0071803008cc0071803008cc0041002000
  | 1, 1 => 0x11c38c30c03511a38c00cc3511038e28ca3511638e18c63111038c00c031110208008021ce187186300aee147180318a
  | 1, 2 => 0x886ff49254988803f48050185503ad80f031cc017d80f00844492fdbf24044012d80f000d0249fc906f8d0009d800038
  | 1, 3 => 0xdd6e4b5ba6e1dd4bfd92f039dd27fd80f4b9dd03fd80f039dd036d80f021dd02dd80a039dd024900a0219903fc80d039
  | 1, 4 => 0xd2d89db6003effb7fd80fdbf66b52d80fd86ff17fd80f1bbff03ffedfb7faa03f6ed5b5eff03fdc5f17bdd6fffdbf6f9
  | 1, 5 => 0x444927df7240440821c73040e02497c907d8e00411c101c8221c026f0bc6227c025f07c2221c004701c2dfdbfdb6f03f
  | 1, 6 => 0xee1041042102cc1c71c730c8e81c71c311c8aa1c70c711ca887df4925498881c70821088e40c31c731c8661c21c731c2
  | 1, 7 => 0xee5d71d771caee3cf1c735daee1c73cf33caee1c71c731caee1c7186318aee1861c73142ee1451c521caee1c414721c2
  | 1, 8 => 0x991c7aaa9aadff1c79c7b1ebef1c71e7b1cfff1c71c739efee7df7df77daee34d7cd27daee71c71c6712ee1df5c771da
  | 1, 9 => 0xefdf71f7f1cfe1c711f1c1cdef1f71c7f1cbffbef1c73dff55aaa1c73c75ff1ef1c731fbef9e71c731cfff1c7befbbef
  | 1, 10 => 0x11e00a388e2500e002380e0400800020080400e000100400004002380200002002080e00ff1ffdc7f1fb331f8c47c1f3
  | 1, 11 => 0x10249ec90ef810208e080e3010000800082000208400041000000e080200cce073b83e0c11e282380e3522e0027d0f46
  | 1, 12 => 0x410e38c20000000820800000410410400010e08e380e341e38ee0e3e3211238e08ce3111a28e080e3511208e288e35
  | 1, 13 => 0x11e384104c3500e38410441000820000000010618e38ce3000e10e38ce04aa555e38c38a11438e38c23111410e38ca25
  | 1, 14 => 0x11a288208c3511820a288a2511820820882500e38e38c61010e38e184e3000e386384e1466e38555655211e38c10c431
  | 1, 15 => 0x11e20a388e2511e208308c2511c20a388a2511a20a288e25118e38e398ed11838c20c83511cb2832d82511c30830c825
  | 2, 0 => 0x11e38e38ce3511e30e38ce2511c30e38ca2511c30c30c82511e28e388e3511a28e288e3511a28c208c3511820e288a25
  | 2, 1 => 0x11ebae3ade3511e79e38cebd11e38e79ce7511e38e38ce3511e38e38ce3511e38e38ce3511e38e38ce3511e38c30cc35
  | 2, 2 => 0x33820a6d8b6711efbefbdefd11efbebadebd11ebaefbde7511e79ef9cefd11a69ee98efd11ef8e7bcef511e3beb8de3d
  | 2, 3 => 0xbbf7de38cfbfbbb6d8208dbf99f7de38cebd33f78e38cfb777e38f7def7777820b6dab6755e38f7dee7533e38e7dcf77
  | 2, 4 => 0x99e3feb8de3ddde3fd90f43955e3afb8fe351ffbee3efe371fdb6836f82719fbee3ade3515ebae3efe3513fb8e3ece37
  | 2, 5 => 0x2224026d0fc6202496c90fd8202402490fc0200000000900002400000480000002490240dde3ffb8fe3ddd83fda0f83d
  | 2, 6 => 0x48027f024000000024000000480012000020e402790fc4223c024f0fc22d276249ffc1b02492490ff822b402490fc6
  | 2, 7 => 0xfc00120480009000000000206c027f0fc000e8027f0e4400c8027f0a44225c027f03c2994ad27f02792248027f0b46
  | 2, 8 => 0x2291b4a4591e2290026d0b4622900024090600fc027f06c020fc025b0fc000fc023a0e8400fc00320c8455fc0912a4a1
  | 2, 9 => 0x22fc00360d8622fc027f0fc622f8027f0f4622d8027f0b4622f4027d0fc622b4026d0fc62290026d0b4622f0023c0f06
  | 2, 10 => 0x33fc027f0fe722fdb6ff5fde22fdb6ff5fde22fd227f5fc622fc927f0fde22fc027f0fc622fc027f0fc622fc027f0fc6
  | 2, 11 => 0x33fe827f0ff733fe027f0fe7aafc527f0fce77fc0b7fafe777900b6dab6733fc0a7f8fe733fc0a7f8fe766fc037f2fc6
  | 2, 12 => 0x2aff627f5fc626fd227fffc633ff827fcff723ff027fcfc7bbfed27f0fffbbb6d0240dbfbbfed27f0fffaafed27f0fde
  | 2, 13 => 0xaafc72ff1fceeefc71d735caee5c73ff33cacc4873ff3248ee3c73cf3fcaec2473c93fc82fff627fffc72fdb6036f907
  | 2, 14 => 0x11e38e79ce7530248e490ff030240a490fe0eefdf7ff7fdeeefc73ff3fceeefc437f2fc6ee9c71e739ceee9041242906
  | 2, 15 => 0x32fc8e7f0ff632fc0a7f0fe622fc867f0fd631e78e79cff531a60a698fe531e38e38cf3531820820892511e78e38ceb5
  | 3, 0 => 0x22fd067f4fc611eb8e7fce7511ca0a7f8a6511e38e3cce3511820824882511eb8e3ace3500490e7fc24000480a7f8240
  | 3, 1 => 0x11fe08328ca511f38e38ce3511920820882500ff8412449000fe0012048031ef8e7fcff522fd0e7fcfc622fc0a7f8fc6
  | 3, 2 => 0x33f38e3ccf3733920824892711ff8e7fcef531ff8e7bcff533ff867f4ff722ff867f4fd622fe027f0fc611ff8e3aceb5
  | 3, 3 => 0x33fe8e7f8ff733f78e7dcff733b68e6d8ff733ff0a7fcfe733fe8a7f8ff733fe0a7f8fe733da0a7f8b6733b60a6d8fe7
  | 3, 4 => 0x33ff8e3ecfb733ff8c36cdb733ff0e7fcfe733ff0e7fcfe733fb8e7fcf7733db0e7fcb6733db0c36c92733fe8e7f8ff7
  | 3, 5 => 0x4b924fc9024740249fc906d840000fc9024040000900000000000480000033ffbeffdfff33ff8e7fcff733ff8e7fcff7
  | 3, 6 => 0x872494a4a49f806db6db56d8802496c906d880249480049880000000000060240fc90fc050208fc90e7050000fc90a60
  | 3, 7 => 0xd0249fc90ef8c0249fc906d8b0249ec90ff8b0249ec90ff8a02496c90fd8802496c906d890249e880eb890249c800cb8
  | 3, 8 => 0xf0249d800db8f0000fc90b60f0240b490fe0f0208f080f30f04929125920f00009000920e0249fc90fd8d0249fc90ef8
  | 3, 9 => 0xf7249fedaffff7249fedaffff5249fc9aff9f3249fc90ffff06dbfdb5ff8f0249fc90ff8f0249fc90ff8f0249fc90ff8
  | 3, 10 => 0xee1c7fcf33cafd27ffc9fff9fd26dfc9aff9dd27fd80f4b9f425bfc9fff8fbb6dfc90ffffbb6dfc90fffbbb6d4800dbf
  | 3, 11 => 0x11e38eb8ce3540410ff9c240f0e49ff90ffcf0a49fe90ffcfe3cffcf3ffafe34dfcd2ffafe1c79c739eaee3cf5c735da
  | 3, 12 => 0xf0659ff9cff8f0249fe98ff8f0659fd94ff871e78ff9cff551e38ff9ce7551820fe98a6551e38f38ce35518209208825
  | 3, 13 => 0xf0a69fc90ff8b1e79ef9cffdb1a69ee98ffd91e79eb8cebd91a69ca08cbd91e38e38ce3591820820882580e794904498
  | 3, 14 => 0x40480fff0240f1e79ff9cffdf1a69fe98ffdf1e38f38cf35f18209208925d1e79ff9cefdd1a69fe98efdf0e79fd94ff8
  | 3, 15 => 0xa2fc027f0fc680fc94920498f06c9fff0ff8f0249fed0ff8f06c9fdb0ff862fc0fff0fc662fc0b7f0fc622fc06ff0fc6
  | 4, 0 => 0xf2b49fed0ffef2fc0b7f0fe6f29009240926f0fc9fdb0ff8f0b49fc90ff8b2fc9eff0ffea2fc96ff0fdea2b496ed0fde
  | 4, 1 => 0xb3b69eed8fffb3fe0a7f8fe7a2ff96ff4fde91ff9ebacebd73ff8fffcff773fe0b7f8fe751eb8fffce75f2fc9fff0ffe
  | 4, 2 => 0x6db6db56d8004924925000000000000000f3ff9fffcffff3fe9fff8ffff3b69fed8fffb3ff9effcfffb3fe9eff8fff
  | 4, 3 => 0x492effd24000492effd240004926ff5240004926db524000492ebad20000492cb2d000444925d77040334924925927
  | 4, 4 => 0x44492db6f00044000feda24044480b7fa24044410f3ce200440829e7b04044249924a49844000924a00040492fdb5240
  | 4, 5 => 0x55492ffffa6566492ffff34255492ffff261446dbffff6d844492ffff24044492ffff24044492ffff24044492ffff240
  | 4, 6 => 0x554b2ffff261cc497ffff2484fdb6ffff2474fdb6936f0070fdb64b6f00777492ffffb6777000b6dab6755492ffffa65
  | 4, 7 => 0xee596ffff342ee1c79e7b1caee104924a102ee5d75d771cadd4bfffff279dd03fda4f039dd4bfd92f039554baffff271
  | 4, 8 => 0xcb249250005469affffe7054492ffffa604469affff65044e92ffffe4444c92ffffa44ee7dfffff7daee5d7ffff3ca
  | 4, 9 => 0x11ebaeffde7511cb2effda6500cb26ff5a4411ebaebade3511cb2cb2d82511e38e38ce3511820820882500eba4925410
  | 4, 10 => 0x55eb8f7fee7555ea0b7fae6555e38f3cee35558a29e7b86555820924a82544ebaffff65044cb2ffff24051ebaffbde75
  | 4, 11 => 0x55ebaffffe7555ebaffffe7555eb2ffffe6555cb2ffffa6555cb2db6f82555e38ffdee7555a28fedae7555a28da4ac35
  | 4, 12 => 0x646d2fffffc064492ffffb40446d2ffff6c055efbffffefd55ebaffffe7555ebaffffe7555ebafbefe3555ebadb6fc35
  | 4, 13 => 0x66fc0b7fafc666900924a90644fd2ffff6c044d92ffff24022fd2effdfc622fd26ff5fc622fc027f0fc600fd24925480
  | 4, 14 => 0xdb2492500075efaffffff575cb2ffffb65eefd7fffffce66fd2fffffc666fd2fffffc666fd2fffffc666d92ffffb46
  | 4, 15 => 0x55db2ffffa6533ffaeffdff733ff2effdfe733db2cb6d92733fe0a7f8fe722ffa6ff5fd622ff26ff5fc611ffaebadeb5
  | 5, 0 => 0x77ff2fffffe777fbafffff7777db2ffffb6777ff8f7feff777fe0b7fafe777f38f3cef3777920924a92755ffaffffef5
  | 5, 1 => 0xc4492ffff240f06dbffbdff8f06dbfdb5ff8f0249fc90ff8806db492549877ffaffffff777ffaffffff777ff2fffffe7
  | 5, 2 => 0xf46dbffffff8f46dbffffff8f4492ffffb60f4249fedaff8f4000924a920e46dbfffffd8d46dbffffef8c46dbffff6d8
  | 5, 3 => 0xf5a69fedaffdd5efbffffefdd5efbffffefdd5cb2ffffa65d5a69da4acbdd5820924a825f0efbfdb5ff891efbebadebd
  | 5, 4 => 0x88f3c4104410889242490240889240000000f6fdbffffffef6b49fedaffea2fdb6ff5fdef5efbffffffdf5efbffffffd
  | 5, 5 => 0x99fff4925cbdaafff492559a88fff6db56d888fff492549888fff492549888db6492500088b6d480049888fe40120480
  | 5, 6 => 0x99fffc92d4b9ccfff5927498ccfff59274988ffff4b6f49f8fdb6036f007bbfff4925dbfbbb6d0000dbf99fff4925cbd
  | 5, 7 => 0xeefff5d775daeefff596759aee9e71c731caee9241042102ccfff5d774d8ddfffd92f4b9dd93fd80f03999fffc92d4b9
  | 5, 8 => 0x88fffebad69888fffcb2d49898fffe9a5eb898fffc925cb888fff6ba5e9c88fff4b25c9cfffff5d77dffeefff7df77da
  | 5, 9 => 0x99fbeebade3599db6ebada2599f7deb8cebd99b6dea88ebd99ffce3aceb599fe4a3a8ea599f3ce38ce35999248208825
  | 5, 10 => 0x88fff6db56d8ddfffdb2fcbd99fffefbdefd99fffebadebd99fffebadebd99fffebadebd99fffebadebd99fffcb2dcbd
  | 5, 11 => 0xaab6d6ed0fdeaaffc67f4fd6aafe427f0fc6aa924024090688fff6ff56d888fff4b65498a8fff6db5fd8a8fff4925d98
  | 5, 12 => 0xaafff6ff5fdeaafff6ff5fdeaafff6ff5fdeaafff6ff5fdeaafff4b65d9eaaff66ff5fc6aadb66ff5b46aafed6ff0fde
  | 5, 13 => 0xbbf3ce3ccf37bb924824892799fffeffdefd99fffcb6dcbdb9fffefbdffdb9fffcb2ddbdeefff7ff7fdebbfff6ff5fff
  | 5, 14 => 0xbbfffebedfbfbbfffcb6ddbfbbdb6effdb67bbf7defdcfffbbb6deed8fffbbb6deed8fffbbffce7fcff7bbfe4a7f8fe7
  | 5, 15 => 0xf8fffd925db8f8ffffdb5ff8f8b6dfc90ff8f89249000920c8ffffdb56d8c8fffd925498bbfffeffdfffbbfffeffdfff
  | 6, 0 => 0xfaffffff5ffefab6dfed0ffef9fffffbdffdf9fffffbdffdf9b6dfe98ffdd9fffffbdefdd9fffdb2dcbdf8ffffdb5ff8
  | 6, 1 => 0xccfffffff6d8ccfffffff6d8ccfffdb6f498ccfffffff6d8ccfffffff6d8ccdb6ffff240ccb6dfeda6d8cc924924a000
  | 6, 2 => 0xddffffbefebdddfffdb6fcbdddfbeffffe75dddb6ffffa65ddb6dfedaefdddf3cf3cee35dd924924a825eefffffff7da
  | 6, 3 => 0xeeffffffffdeeeffffffffdeeefffdb6fd9eeeffffffffdeeedb6ffffb46eefe4b7fafc6ddfffffffefdddfffffffefd
  | 6, 4 => 0xfcb6dfedaff8fffffffffffffffffffffffffffffdb6fdbfffdb6ffffb67ffdb6ffffb67fffe4b7fafe7ff924924a927
  | 6, 5 => 0xff9279a4b92fffdb6936f927ffb6d924adbfff965924a9afff924b6dab67ff924965a967ff924924a927fcfffffffff8
  | 6, 6 => 0xffb2cf2caf37ffb2cd24ad37fff24b3caf27ff9ffde7f9ffffbef9e7bdffff9e79e7b9efff9a69e7b967ff93fda4f93f
  | 6, 7 => 0xffda4936a927ffb64b6dafe7ffb64924ada7ff924b6dab67fff3cf3cef37fff3cd34ed37ffd34f3ceb27ffd34d34e927
  | 6, 8 => 0xffb6dfedafffffb6dda4adbfff924fedab67ff924da4a927ffffcf7feff7fffe4b7fafe7fffe4936ada7ffda4b7fab67
  | 6, 9 => 0xffdb6ffffb67ffdb6ffffb67ffdb6db6f927fffedfffaffffff7dffdefffffb6dfedafffffb6dfedafffffb6dfedafff
  | 6, 10 => 0xfffffdb6fdbffffffffffffffffffffffffffffffdb6fdbfffff6fffffe7fffbefffff77ffdb6ffffb67ffdb6ffffb67
  | 6, 11 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffbeffbffffffdf7fdff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_c0 : span (Z 3) 8 0 = true := by decide +kernel
private theorem z3_b0 : ∀ i, 0 ≤ i → i < 8 → Z 3 i = true := span_ok z3_c0
private theorem z3 : ∀ i, 0 ≤ i → i < 8 → Z 3 i = true := z3_b0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c0 : span (Z 4) 32 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 32 → Z 4 i = true := span_ok z4_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c1 : span (Z 4) 32 32 = true := by decide +kernel
private theorem z4_b1 : ∀ i, 32 ≤ i → i < 64 → Z 4 i = true := span_ok z4_c1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c2 : span (Z 4) 32 64 = true := by decide +kernel
private theorem z4_b2 : ∀ i, 64 ≤ i → i < 96 → Z 4 i = true := span_ok z4_c2
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c3 : span (Z 4) 5 96 = true := by decide +kernel
private theorem z4_b3 : ∀ i, 96 ≤ i → i < 101 → Z 4 i = true := span_ok z4_c3
private theorem z4_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 4 i = true := range_split z4_b0 z4_b1
private theorem z4_m0_1 : ∀ i, 64 ≤ i → i < 101 → Z 4 i = true := range_split z4_b2 z4_b3
private theorem z4_m1_0 : ∀ i, 0 ≤ i → i < 101 → Z 4 i = true := range_split z4_m0_0 z4_m0_1
private theorem z4 : ∀ i, 0 ≤ i → i < 101 → Z 4 i = true := z4_m1_0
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
private theorem z5_c16 : span (Z 5) 32 512 = true := by decide +kernel
private theorem z5_b16 : ∀ i, 512 ≤ i → i < 544 → Z 5 i = true := span_ok z5_c16
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c17 : span (Z 5) 32 544 = true := by decide +kernel
private theorem z5_b17 : ∀ i, 544 ≤ i → i < 576 → Z 5 i = true := span_ok z5_c17
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c18 : span (Z 5) 32 576 = true := by decide +kernel
private theorem z5_b18 : ∀ i, 576 ≤ i → i < 608 → Z 5 i = true := span_ok z5_c18
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c19 : span (Z 5) 32 608 = true := by decide +kernel
private theorem z5_b19 : ∀ i, 608 ≤ i → i < 640 → Z 5 i = true := span_ok z5_c19
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c20 : span (Z 5) 32 640 = true := by decide +kernel
private theorem z5_b20 : ∀ i, 640 ≤ i → i < 672 → Z 5 i = true := span_ok z5_c20
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c21 : span (Z 5) 32 672 = true := by decide +kernel
private theorem z5_b21 : ∀ i, 672 ≤ i → i < 704 → Z 5 i = true := span_ok z5_c21
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c22 : span (Z 5) 32 704 = true := by decide +kernel
private theorem z5_b22 : ∀ i, 704 ≤ i → i < 736 → Z 5 i = true := span_ok z5_c22
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c23 : span (Z 5) 32 736 = true := by decide +kernel
private theorem z5_b23 : ∀ i, 736 ≤ i → i < 768 → Z 5 i = true := span_ok z5_c23
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c24 : span (Z 5) 32 768 = true := by decide +kernel
private theorem z5_b24 : ∀ i, 768 ≤ i → i < 800 → Z 5 i = true := span_ok z5_c24
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c25 : span (Z 5) 32 800 = true := by decide +kernel
private theorem z5_b25 : ∀ i, 800 ≤ i → i < 832 → Z 5 i = true := span_ok z5_c25
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c26 : span (Z 5) 32 832 = true := by decide +kernel
private theorem z5_b26 : ∀ i, 832 ≤ i → i < 864 → Z 5 i = true := span_ok z5_c26
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c27 : span (Z 5) 32 864 = true := by decide +kernel
private theorem z5_b27 : ∀ i, 864 ≤ i → i < 896 → Z 5 i = true := span_ok z5_c27
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c28 : span (Z 5) 32 896 = true := by decide +kernel
private theorem z5_b28 : ∀ i, 896 ≤ i → i < 928 → Z 5 i = true := span_ok z5_c28
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c29 : span (Z 5) 27 928 = true := by decide +kernel
private theorem z5_b29 : ∀ i, 928 ≤ i → i < 955 → Z 5 i = true := span_ok z5_c29
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 5 i = true := range_split z5_b4 z5_b5
private theorem z5_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 5 i = true := range_split z5_b6 z5_b7
private theorem z5_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 5 i = true := range_split z5_b8 z5_b9
private theorem z5_m0_5 : ∀ i, 320 ≤ i → i < 384 → Z 5 i = true := range_split z5_b10 z5_b11
private theorem z5_m0_6 : ∀ i, 384 ≤ i → i < 448 → Z 5 i = true := range_split z5_b12 z5_b13
private theorem z5_m0_7 : ∀ i, 448 ≤ i → i < 512 → Z 5 i = true := range_split z5_b14 z5_b15
private theorem z5_m0_8 : ∀ i, 512 ≤ i → i < 576 → Z 5 i = true := range_split z5_b16 z5_b17
private theorem z5_m0_9 : ∀ i, 576 ≤ i → i < 640 → Z 5 i = true := range_split z5_b18 z5_b19
private theorem z5_m0_10 : ∀ i, 640 ≤ i → i < 704 → Z 5 i = true := range_split z5_b20 z5_b21
private theorem z5_m0_11 : ∀ i, 704 ≤ i → i < 768 → Z 5 i = true := range_split z5_b22 z5_b23
private theorem z5_m0_12 : ∀ i, 768 ≤ i → i < 832 → Z 5 i = true := range_split z5_b24 z5_b25
private theorem z5_m0_13 : ∀ i, 832 ≤ i → i < 896 → Z 5 i = true := range_split z5_b26 z5_b27
private theorem z5_m0_14 : ∀ i, 896 ≤ i → i < 955 → Z 5 i = true := range_split z5_b28 z5_b29
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 5 i = true := range_split z5_m0_2 z5_m0_3
private theorem z5_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 5 i = true := range_split z5_m0_4 z5_m0_5
private theorem z5_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 5 i = true := range_split z5_m0_6 z5_m0_7
private theorem z5_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 5 i = true := range_split z5_m0_8 z5_m0_9
private theorem z5_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 5 i = true := range_split z5_m0_10 z5_m0_11
private theorem z5_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 5 i = true := range_split z5_m0_12 z5_m0_13
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 5 i = true := range_split z5_m1_2 z5_m1_3
private theorem z5_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 5 i = true := range_split z5_m1_4 z5_m1_5
private theorem z5_m2_3 : ∀ i, 768 ≤ i → i < 955 → Z 5 i = true := range_split z5_m1_6 z5_m0_14
private theorem z5_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 5 i = true := range_split z5_m2_0 z5_m2_1
private theorem z5_m3_1 : ∀ i, 512 ≤ i → i < 955 → Z 5 i = true := range_split z5_m2_2 z5_m2_3
private theorem z5_m4_0 : ∀ i, 0 ≤ i → i < 955 → Z 5 i = true := range_split z5_m3_0 z5_m3_1
private theorem z5 : ∀ i, 0 ≤ i → i < 955 → Z 5 i = true := z5_m4_0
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
private theorem z6_c69 : span (Z 6) 32 2208 = true := by decide +kernel
private theorem z6_b69 : ∀ i, 2208 ≤ i → i < 2240 → Z 6 i = true := span_ok z6_c69
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c70 : span (Z 6) 32 2240 = true := by decide +kernel
private theorem z6_b70 : ∀ i, 2240 ≤ i → i < 2272 → Z 6 i = true := span_ok z6_c70
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c71 : span (Z 6) 32 2272 = true := by decide +kernel
private theorem z6_b71 : ∀ i, 2272 ≤ i → i < 2304 → Z 6 i = true := span_ok z6_c71
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c72 : span (Z 6) 32 2304 = true := by decide +kernel
private theorem z6_b72 : ∀ i, 2304 ≤ i → i < 2336 → Z 6 i = true := span_ok z6_c72
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c73 : span (Z 6) 32 2336 = true := by decide +kernel
private theorem z6_b73 : ∀ i, 2336 ≤ i → i < 2368 → Z 6 i = true := span_ok z6_c73
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c74 : span (Z 6) 32 2368 = true := by decide +kernel
private theorem z6_b74 : ∀ i, 2368 ≤ i → i < 2400 → Z 6 i = true := span_ok z6_c74
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c75 : span (Z 6) 32 2400 = true := by decide +kernel
private theorem z6_b75 : ∀ i, 2400 ≤ i → i < 2432 → Z 6 i = true := span_ok z6_c75
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c76 : span (Z 6) 32 2432 = true := by decide +kernel
private theorem z6_b76 : ∀ i, 2432 ≤ i → i < 2464 → Z 6 i = true := span_ok z6_c76
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c77 : span (Z 6) 32 2464 = true := by decide +kernel
private theorem z6_b77 : ∀ i, 2464 ≤ i → i < 2496 → Z 6 i = true := span_ok z6_c77
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c78 : span (Z 6) 32 2496 = true := by decide +kernel
private theorem z6_b78 : ∀ i, 2496 ≤ i → i < 2528 → Z 6 i = true := span_ok z6_c78
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c79 : span (Z 6) 32 2528 = true := by decide +kernel
private theorem z6_b79 : ∀ i, 2528 ≤ i → i < 2560 → Z 6 i = true := span_ok z6_c79
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c80 : span (Z 6) 32 2560 = true := by decide +kernel
private theorem z6_b80 : ∀ i, 2560 ≤ i → i < 2592 → Z 6 i = true := span_ok z6_c80
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c81 : span (Z 6) 32 2592 = true := by decide +kernel
private theorem z6_b81 : ∀ i, 2592 ≤ i → i < 2624 → Z 6 i = true := span_ok z6_c81
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c82 : span (Z 6) 32 2624 = true := by decide +kernel
private theorem z6_b82 : ∀ i, 2624 ≤ i → i < 2656 → Z 6 i = true := span_ok z6_c82
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c83 : span (Z 6) 32 2656 = true := by decide +kernel
private theorem z6_b83 : ∀ i, 2656 ≤ i → i < 2688 → Z 6 i = true := span_ok z6_c83
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c84 : span (Z 6) 29 2688 = true := by decide +kernel
private theorem z6_b84 : ∀ i, 2688 ≤ i → i < 2717 → Z 6 i = true := span_ok z6_c84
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
private theorem z6_m0_34 : ∀ i, 2176 ≤ i → i < 2240 → Z 6 i = true := range_split z6_b68 z6_b69
private theorem z6_m0_35 : ∀ i, 2240 ≤ i → i < 2304 → Z 6 i = true := range_split z6_b70 z6_b71
private theorem z6_m0_36 : ∀ i, 2304 ≤ i → i < 2368 → Z 6 i = true := range_split z6_b72 z6_b73
private theorem z6_m0_37 : ∀ i, 2368 ≤ i → i < 2432 → Z 6 i = true := range_split z6_b74 z6_b75
private theorem z6_m0_38 : ∀ i, 2432 ≤ i → i < 2496 → Z 6 i = true := range_split z6_b76 z6_b77
private theorem z6_m0_39 : ∀ i, 2496 ≤ i → i < 2560 → Z 6 i = true := range_split z6_b78 z6_b79
private theorem z6_m0_40 : ∀ i, 2560 ≤ i → i < 2624 → Z 6 i = true := range_split z6_b80 z6_b81
private theorem z6_m0_41 : ∀ i, 2624 ≤ i → i < 2688 → Z 6 i = true := range_split z6_b82 z6_b83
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
private theorem z6_m1_17 : ∀ i, 2176 ≤ i → i < 2304 → Z 6 i = true := range_split z6_m0_34 z6_m0_35
private theorem z6_m1_18 : ∀ i, 2304 ≤ i → i < 2432 → Z 6 i = true := range_split z6_m0_36 z6_m0_37
private theorem z6_m1_19 : ∀ i, 2432 ≤ i → i < 2560 → Z 6 i = true := range_split z6_m0_38 z6_m0_39
private theorem z6_m1_20 : ∀ i, 2560 ≤ i → i < 2688 → Z 6 i = true := range_split z6_m0_40 z6_m0_41
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 6 i = true := range_split z6_m1_8 z6_m1_9
private theorem z6_m2_5 : ∀ i, 1280 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m1_10 z6_m1_11
private theorem z6_m2_6 : ∀ i, 1536 ≤ i → i < 1792 → Z 6 i = true := range_split z6_m1_12 z6_m1_13
private theorem z6_m2_7 : ∀ i, 1792 ≤ i → i < 2048 → Z 6 i = true := range_split z6_m1_14 z6_m1_15
private theorem z6_m2_8 : ∀ i, 2048 ≤ i → i < 2304 → Z 6 i = true := range_split z6_m1_16 z6_m1_17
private theorem z6_m2_9 : ∀ i, 2304 ≤ i → i < 2560 → Z 6 i = true := range_split z6_m1_18 z6_m1_19
private theorem z6_m2_10 : ∀ i, 2560 ≤ i → i < 2717 → Z 6 i = true := range_split z6_m1_20 z6_b84
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m3_2 : ∀ i, 1024 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m2_4 z6_m2_5
private theorem z6_m3_3 : ∀ i, 1536 ≤ i → i < 2048 → Z 6 i = true := range_split z6_m2_6 z6_m2_7
private theorem z6_m3_4 : ∀ i, 2048 ≤ i → i < 2560 → Z 6 i = true := range_split z6_m2_8 z6_m2_9
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m4_1 : ∀ i, 1024 ≤ i → i < 2048 → Z 6 i = true := range_split z6_m3_2 z6_m3_3
private theorem z6_m4_2 : ∀ i, 2048 ≤ i → i < 2717 → Z 6 i = true := range_split z6_m3_4 z6_m2_10
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 2048 → Z 6 i = true := range_split z6_m4_0 z6_m4_1
private theorem z6_m6_0 : ∀ i, 0 ≤ i → i < 2717 → Z 6 i = true := range_split z6_m5_0 z6_m4_2
private theorem z6 : ∀ i, 0 ≤ i → i < 2717 → Z 6 i = true := z6_m6_0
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
private theorem z7_c34 : span (Z 7) 32 1088 = true := by decide +kernel
private theorem z7_b34 : ∀ i, 1088 ≤ i → i < 1120 → Z 7 i = true := span_ok z7_c34
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c35 : span (Z 7) 32 1120 = true := by decide +kernel
private theorem z7_b35 : ∀ i, 1120 ≤ i → i < 1152 → Z 7 i = true := span_ok z7_c35
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c36 : span (Z 7) 2 1152 = true := by decide +kernel
private theorem z7_b36 : ∀ i, 1152 ≤ i → i < 1154 → Z 7 i = true := span_ok z7_c36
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
private theorem z7_m0_17 : ∀ i, 1088 ≤ i → i < 1152 → Z 7 i = true := range_split z7_b34 z7_b35
private theorem z7_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 7 i = true := range_split z7_m0_0 z7_m0_1
private theorem z7_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 7 i = true := range_split z7_m0_2 z7_m0_3
private theorem z7_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 7 i = true := range_split z7_m0_4 z7_m0_5
private theorem z7_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 7 i = true := range_split z7_m0_6 z7_m0_7
private theorem z7_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 7 i = true := range_split z7_m0_8 z7_m0_9
private theorem z7_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 7 i = true := range_split z7_m0_10 z7_m0_11
private theorem z7_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 7 i = true := range_split z7_m0_12 z7_m0_13
private theorem z7_m1_7 : ∀ i, 896 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m0_14 z7_m0_15
private theorem z7_m1_8 : ∀ i, 1024 ≤ i → i < 1152 → Z 7 i = true := range_split z7_m0_16 z7_m0_17
private theorem z7_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 7 i = true := range_split z7_m1_0 z7_m1_1
private theorem z7_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 7 i = true := range_split z7_m1_2 z7_m1_3
private theorem z7_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 7 i = true := range_split z7_m1_4 z7_m1_5
private theorem z7_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m1_6 z7_m1_7
private theorem z7_m2_4 : ∀ i, 1024 ≤ i → i < 1154 → Z 7 i = true := range_split z7_m1_8 z7_b36
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m2_2 z7_m2_3
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7_m5_0 : ∀ i, 0 ≤ i → i < 1154 → Z 7 i = true := range_split z7_m4_0 z7_m2_4
private theorem z7 : ∀ i, 0 ≤ i → i < 1154 → Z 7 i = true := z7_m5_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446744000694108160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744000694108160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446744000694108160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [1, 12]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [3, 14]⟩, ⟨.and, [6, 15]⟩, ⟨.and, [10, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365574041264602131745246606786560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340282365574041264602131745246606786560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365574041264602131745246606786560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365574041264602131745246606786560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_112909__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340282365574041264602131745246606786560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (14 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y true) ≠ renamed (Fin.snoc y' true) :=
    ⟨fun i => (14 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_112909__k11.GateElim.gate_elim 6 renamed true u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18446744000694108160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18446744000694108160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_112909__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_112909__k11

theorem PEqualNP.Outside.V_meta_112909__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365574041264602131745246606786560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365574041264602131745246606786560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_112909__k11.Seven.upper, PEqualNP.Outside.V_meta_112909__k11.Seven.lower⟩
