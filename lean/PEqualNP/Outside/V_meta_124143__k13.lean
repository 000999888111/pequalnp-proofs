import PEqualNP.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Sublists

namespace PEqualNP.Outside.V_meta_124143__k13_aux.Helpers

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

end PEqualNP.Outside.V_meta_124143__k13_aux.Helpers

namespace PEqualNP.Outside.V_meta_124143__k13_aux.RepReads

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.V_meta_124143__k13_aux.Helpers
open PEqualNP.Represents

theorem wiresFrom_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    wiresFrom (gs ++ [g]) x = wiresFrom gs x ++
      [g.op.eval (g.inputs.map fun i => (wiresFrom gs x).getD i false)] := by
  rw [wiresFrom_append]; rfl

theorem getD_snoc (V : List Bool) (e : Bool) (i : ℕ) :
    (V ++ [e]).getD i false = if i = V.length then e else V.getD i false := by
  split_ifs with h
  · subst h; simp
  · rcases Nat.lt_or_gt_of_ne h with h | h
    · exact List.getD_append _ _ _ _ h
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem needed (n : ℕ) (gs : List Gate) (hg : ∀ g ∈ gs, g.inputs.length ≤ 2) :
    ∀ N : Finset ℕ, ∃ N' : Finset ℕ, N'.card ≤ N.card + gs.length ∧
      ∀ x y : List Bool, x.length = n → y.length = n →
        (∀ i ∈ N', x.getD i false = y.getD i false) →
        ∀ i ∈ N, (wiresFrom gs x).getD i false = (wiresFrom gs y).getD i false := by
  induction gs using List.reverseRecOn with
  | nil => intro N; exact ⟨N, by simp, fun x y _ _ h => h⟩
  | append_singleton gs g ih =>
    intro N
    have hgs : ∀ g ∈ gs, g.inputs.length ≤ 2 := fun g' h => hg g' (List.mem_append_left _ h)
    have hg2 : g.inputs.length ≤ 2 := hg g (by simp)
    by_cases hm : n + gs.length ∈ N
    · obtain ⟨N', hc, hN⟩ := ih hgs (N.erase (n + gs.length) ∪ g.inputs.toFinset)
      refine ⟨N', ?_, fun x y hx hy h i hi => ?_⟩
      · have h1 := Finset.card_union_le (N.erase (n + gs.length)) g.inputs.toFinset
        have h2 := Finset.card_erase_of_mem hm
        have h3 := List.toFinset_card_le g.inputs
        have h4 : 0 < N.card := Finset.card_pos.2 ⟨_, hm⟩
        rw [List.length_append, List.length_singleton]
        omega
      · have H := hN x y hx hy h
        rw [wiresFrom_snoc, wiresFrom_snoc, getD_snoc, getD_snoc, length_wiresFrom,
          length_wiresFrom, hx, hy]
        split_ifs with hk
        · congr 1
          apply List.map_congr_left
          intro a ha
          exact H a (Finset.mem_union_right _ (List.mem_toFinset.2 ha))
        · exact H i (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hk, hi⟩))
    · obtain ⟨N', hc, hN⟩ := ih hgs N
      refine ⟨N', ?_, fun x y hx hy h i hi => ?_⟩
      · rw [List.length_append, List.length_singleton]; omega
      · rw [wiresFrom_snoc, wiresFrom_snoc, getD_snoc, getD_snoc, length_wiresFrom,
          length_wiresFrom, hx, hy]
        have hk : i ≠ n + gs.length := fun h => hm (h ▸ hi)
        rw [if_neg hk, if_neg hk]
        exact hN x y hx hy h i hi

theorem op_mono (g : Gate) (hop : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (S T : ℕ → Bool) (h : ∀ i, S i = true → T i = true)
    (he : g.op.eval (g.inputs.map S) = true) : g.op.eval (g.inputs.map T) = true := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop <;> rw [hop] at he ⊢
  · simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id] at he ⊢
    exact fun i hi => h i (he i hi)
  · simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id] at he ⊢
    obtain ⟨i, hi, hv⟩ := he
    exact ⟨i, hi, h i hv⟩

theorem mono (gs : List Gate) (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (x y : List Bool) (hl : x.length = y.length)
    (h : ∀ i, x.getD i false = true → y.getD i false = true) :
    ∀ i, (wiresFrom gs x).getD i false = true → (wiresFrom gs y).getD i false = true := by
  induction gs using List.reverseRecOn with
  | nil => exact h
  | append_singleton gs g ih =>
    have H := ih fun g' h' => hg g' (List.mem_append_left _ h')
    intro i
    rw [wiresFrom_snoc, wiresFrom_snoc, getD_snoc, getD_snoc, length_wiresFrom, length_wiresFrom,
      hl]
    split_ifs with hk
    · exact op_mono g (hg g (by simp)) _ _ H
    · exact H i

def inp (N : ℕ) (P : Finset ℕ) : List Bool := List.ofFn fun i : Fin N => decide ((i : ℕ) ∈ P)

theorem inp_getD (N : ℕ) (P : Finset ℕ) (i : ℕ) :
    (inp N P).getD i false = decide (i < N ∧ i ∈ P) := by
  unfold inp
  by_cases h : i < N <;> simp [List.getD_eq_getElem?_getD, h]

theorem oneEach_eq {n m : ℕ} (u : Fin n) (v : Fin m) :
    oneEach u v = inp (n + m) {(u : ℕ), n + (v : ℕ)} := by
  have hu := u.2
  have hv := v.2
  apply List.ext_getElem
  · simp [oneEach, inp]
  · intro i h1 h2
    simp only [oneEach, inp, List.length_append, List.length_ofFn] at h1 h2 ⊢
    by_cases hi : i < n
    · rw [List.getElem_append_left (by simpa using hi)]
      simp only [List.getElem_ofFn, Fin.ext_iff, Finset.mem_insert, Finset.mem_singleton,
        decide_eq_decide]
      omega
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.getElem_ofFn, List.length_ofFn, Fin.ext_iff, Finset.mem_insert,
        Finset.mem_singleton, decide_eq_decide]
      omega

def forcedL {n m : ℕ} (A : Fin n → Fin m → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun u => ∃ v, A u v = true ∧ ∃ u', A u' v = false

def forcedR {n m : ℕ} (A : Fin n → Fin m → Bool) : Finset (Fin m) :=
  Finset.univ.filter fun v => ∃ u, A u v = true ∧ ∃ w, A u w = false

theorem reads_le {n m s : ℕ} (A : Fin n → Fin m → Bool) (h : RepSizeAtMost A s) :
    (forcedL A).card + (forcedR A).card ≤ s + 1 := by
  obtain ⟨C, hC, hs, hR⟩ := h
  obtain ⟨S, hcard, hS⟩ := needed (n + m) C.gates (fun g hg => (hC g hg).2) {C.output}
  have hop : ∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) :=
    fun g hg => (hC g hg).1
  have hev : ∀ P, C.eval (inp (n + m) P) =
      (wiresFrom C.gates (inp (n + m) P)).getD C.output false := fun P => rfl

  have hoff : ∀ P w, w ∉ S → C.eval (inp (n + m) P) = C.eval (inp (n + m) (P.erase w)) := by
    intro P w hw
    rw [hev, hev]
    refine hS _ _ (by simp [inp]) (by simp [inp]) (fun i hi => ?_) _ (Finset.mem_singleton_self _)
    rw [inp_getD, inp_getD, decide_eq_decide, Finset.mem_erase]
    have : i ≠ w := fun e => hw (e ▸ hi)
    tauto
  have hmono : ∀ P Q : Finset ℕ, P ⊆ Q → C.eval (inp (n + m) P) = true →
      C.eval (inp (n + m) Q) = true := by
    intro P Q hPQ
    rw [hev, hev]
    refine mono C.gates hop _ _ (by simp [inp]) (fun i => ?_) _
    rw [inp_getD, inp_getD, decide_eq_true_eq, decide_eq_true_eq]
    exact fun ⟨a, b⟩ => ⟨a, hPQ b⟩
  have hA : ∀ (u : Fin n) (v : Fin m), C.eval (inp (n + m) {(u : ℕ), n + (v : ℕ)}) = A u v := by
    intro u v
    rw [← oneEach_eq]; exact hR u v
  have hL : ∀ u ∈ forcedL A, (u : ℕ) ∈ S := by
    intro u hu
    obtain ⟨v, h1, u', h2⟩ := (Finset.mem_filter.1 hu).2
    by_contra hw
    have e := hoff {(u : ℕ), n + (v : ℕ)} u hw
    rw [hA, h1] at e
    have := hmono _ {(u' : ℕ), n + (v : ℕ)} (fun i hi => by
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      tauto) e.symm
    rw [hA, h2] at this
    exact Bool.noConfusion this
  have hRr : ∀ v ∈ forcedR A, n + (v : ℕ) ∈ S := by
    intro v hv
    obtain ⟨u, h1, w, h2⟩ := (Finset.mem_filter.1 hv).2
    by_contra hw
    have e := hoff {(u : ℕ), n + (v : ℕ)} (n + v) hw
    rw [hA, h1] at e
    have := hmono _ {(u : ℕ), n + (w : ℕ)} (fun i hi => by
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      tauto) e.symm
    rw [hA, h2] at this
    exact Bool.noConfusion this
  have hsub : (forcedL A).image (fun u : Fin n => (u : ℕ)) ∪
      (forcedR A).image (fun v : Fin m => n + (v : ℕ)) ⊆ S := by
    intro i hi
    rcases Finset.mem_union.1 hi with hi | hi
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hi; exact hL u hu
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hi; exact hRr v hv
  have hdis : Disjoint ((forcedL A).image (fun u : Fin n => (u : ℕ)))
      ((forcedR A).image (fun v : Fin m => n + (v : ℕ))) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨v, _, hv⟩ := Finset.mem_image.1 h2
    have := u.2
    omega
  have hcc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis,
    Finset.card_image_of_injective _ (fun a b h => Fin.ext h),
    Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using h))] at hcc
  rw [Finset.card_singleton] at hcard
  have : C.gates.length ≤ s := hs
  omega

end PEqualNP.Outside.V_meta_124143__k13_aux.RepReads

namespace PEqualNP.Outside.V_meta_124143__k13_aux.RepInduced

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.V_meta_124143__k13_aux.Helpers
open PEqualNP.Represents RepReads

open scoped Classical

section kill
variable (N : ℕ) (Z : Finset ℕ) (gs : List Gate)

def gat (j : ℕ) : Gate := gs.getD j ⟨.and, []⟩

noncomputable def st : ℕ → List Gate × (ℕ → Option ℕ)
  | 0 => ([], fun w => if w < N ∧ w ∉ Z then some w else none)
  | j + 1 =>
    let p := st j
    let g := gat gs j
    if ∃ i ∈ g.inputs, p.2 i = none then
      (p.1, Function.update p.2 (N + j)
        (if g.op = GateOp.and then none else (g.inputs.filterMap p.2).head?))
    else (p.1 ++ [⟨g.op, g.inputs.map fun i => (p.2 i).getD 0⟩],
      Function.update p.2 (N + j) (some (N + p.1.length)))

def Dead (j : ℕ) : Prop := ∃ i ∈ (gat gs j).inputs, (st N Z gs j).2 i = none

theorem st_dead {j : ℕ} (h : Dead N Z gs j) : st N Z gs (j + 1) =
    ((st N Z gs j).1, Function.update (st N Z gs j).2 (N + j)
      (if (gat gs j).op = GateOp.and then none
        else ((gat gs j).inputs.filterMap (st N Z gs j).2).head?)) := by
  rw [st]; exact if_pos h

theorem st_keep {j : ℕ} (h : ¬ Dead N Z gs j) : st N Z gs (j + 1) =
    ((st N Z gs j).1 ++ [⟨(gat gs j).op, (gat gs j).inputs.map fun i =>
      ((st N Z gs j).2 i).getD 0⟩],
      Function.update (st N Z gs j).2 (N + j) (some (N + (st N Z gs j).1.length))) := by
  rw [st]; exact if_neg h

theorem st_ne {j w : ℕ} (h : w ≠ N + j) : (st N Z gs (j + 1)).2 w = (st N Z gs j).2 w := by
  by_cases hd : Dead N Z gs j
  · rw [st_dead N Z gs hd]; exact Function.update_of_ne h _ _
  · rw [st_keep N Z gs hd]; exact Function.update_of_ne h _ _

theorem st_late (j : ℕ) : ∀ w, N + j ≤ w → (st N Z gs j).2 w = none := by
  induction j with
  | zero => intro w h; simp [st, show ¬ w < N by omega]
  | succ j ih => intro w h; rw [st_ne N Z gs (by omega)]; exact ih w (by omega)

theorem st_final {j k w : ℕ} (hjk : j ≤ k) (h : w < N + j) :
    (st N Z gs k).2 w = (st N Z gs j).2 w := by
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [st_ne N Z gs (by omega)]; exact ih

theorem st_off {j k w : ℕ} (hjk : j ≤ k) (h : (st N Z gs k).2 w = none) :
    (st N Z gs j).2 w = none := by
  by_cases hw : w < N + j
  · rw [← st_final N Z gs hjk hw]; exact h
  · exact st_late N Z gs j w (by omega)

theorem st_len (j : ℕ) : (st N Z gs j).1.length +
    ((Finset.range j).filter fun i => Dead N Z gs i).card = j := by
  induction j with
  | zero => simp [st]
  | succ j ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hd : Dead N Z gs j
    · rw [if_pos hd, Finset.card_insert_of_notMem (by simp), st_dead N Z gs hd]
      show (st N Z gs j).1.length + _ = _
      omega
    · rw [if_neg hd, st_keep N Z gs hd]
      simp only [List.length_append, List.length_singleton]
      omega

theorem st_lt (j : ℕ) : ∀ w a, (st N Z gs j).2 w = some a → a < N + (st N Z gs j).1.length := by
  induction j with
  | zero =>
    intro w a h
    simp only [st] at h
    split_ifs at h with hw
    · simp only [Option.some.injEq] at h
      simp [st]; omega
  | succ j ih =>
    intro w a h
    by_cases hd : Dead N Z gs j
    · rw [st_dead N Z gs hd] at h ⊢
      by_cases hw : w = N + j
      · subst hw
        simp only [Function.update_self] at h
        split_ifs at h
        have hm := List.mem_of_mem_head? (Option.mem_def.2 h)
        obtain ⟨i, _, hi⟩ := List.mem_filterMap.1 hm
        exact ih i a hi
      · simp only [Function.update_of_ne hw] at h
        exact ih w a h
    · rw [st_keep N Z gs hd] at h ⊢
      simp only [List.length_append, List.length_singleton]
      by_cases hw : w = N + j
      · subst hw
        simp only [Function.update_self, Option.some.injEq] at h
        omega
      · simp only [Function.update_of_ne hw] at h
        have := ih w a h
        omega

variable (hgs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)

include hgs in
theorem gat_ok (j : ℕ) : ((gat gs j).op = GateOp.and ∨ (gat gs j).op = GateOp.or) ∧
    (gat gs j).inputs.length ≤ 2 := by
  by_cases h : j < gs.length
  · have := hgs (gat gs j) (by rw [gat, List.getD_eq_getElem _ _ h]; exact List.getElem_mem h)
    simpa using this
  · rw [gat, List.getD_eq_default _ _ (by omega)]; simp

include hgs in
theorem st_ok (j : ℕ) : ∀ g ∈ (st N Z gs j).1,
    g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  induction j with
  | zero => simp [st]
  | succ j ih =>
    by_cases hd : Dead N Z gs j
    · rw [st_dead N Z gs hd]; exact ih
    · rw [st_keep N Z gs hd]
      intro g hg
      rcases List.mem_append.1 hg with hg | hg
      · exact ih g hg
      · rw [List.mem_singleton.1 hg]
        have := gat_ok gs hgs j
        simpa using this

theorem take_succ (j : ℕ) (hj : j < gs.length) : gs.take (j + 1) = gs.take j ++ [gat gs j] := by
  rw [List.take_succ_eq_append_getElem hj, gat, List.getD_eq_getElem _ _ hj]

include hgs in

theorem st_val (P : Finset ℕ) (j : ℕ) (hj : j ≤ gs.length) : ∀ w,
    ((st N Z gs j).2 w = none → (wiresFrom (gs.take j) (inp N (P \ Z))).getD w false = false) ∧
    ∀ a, (st N Z gs j).2 w = some a → (wiresFrom (st N Z gs j).1 (inp N P)).getD a false =
      (wiresFrom (gs.take j) (inp N (P \ Z))).getD w false := by
  induction j with
  | zero =>
    intro w
    simp only [st, List.take_zero, wiresFrom, List.foldl_nil, inp_getD, Finset.mem_sdiff]
    constructor
    · intro h
      split_ifs at h with hw
      simp only [decide_eq_false_iff_not]; tauto
    · intro a h
      split_ifs at h with hw
      simp only [Option.some.injEq] at h
      subst h
      rw [decide_eq_decide]; tauto
  | succ j ih =>
    have H := ih (by omega)
    have hl1 : (wiresFrom (gs.take j) (inp N (P \ Z))).length = N + j := by
      rw [length_wiresFrom, List.length_take]; simp [inp]; omega
    have hl2 : (wiresFrom (st N Z gs j).1 (inp N P)).length = N + (st N Z gs j).1.length := by
      rw [length_wiresFrom]; simp [inp]
    have hok := gat_ok gs hgs j
    rw [take_succ gs j (by omega), wiresFrom_snoc]
    set V := wiresFrom (gs.take j) (inp N (P \ Z)) with hV
    intro w
    rw [getD_snoc, hl1]
    by_cases hd : Dead N Z gs j
    · rw [st_dead N Z gs hd]
      by_cases hw : w = N + j
      · subst hw
        simp only [Function.update_self, if_true]
        obtain ⟨i, hi, hoff⟩ := hd
        have hi0 := (H i).1 hoff
        rcases hok.1 with hop | hop
        · simp only [hop, if_true]
          refine ⟨fun _ => ?_, fun a h => by simp at h⟩
          rw [← Bool.not_eq_true, GateOp.eval, List.all_eq_true]
          intro h
          have := h _ (List.mem_map.2 ⟨i, hi, rfl⟩)
          rw [hi0] at this; simp at this
        · simp only [hop, reduceCtorEq, if_false]

          have hlen := hok.2
          constructor
          · intro h
            rw [List.head?_eq_none_iff, List.filterMap_eq_nil_iff] at h
            rw [← Bool.not_eq_true, GateOp.eval, List.any_eq_true]
            rintro ⟨b, hb, hb1⟩
            obtain ⟨i', hi', rfl⟩ := List.mem_map.1 hb
            have := (H i').1 (h i' hi')
            rw [this] at hb1; simp at hb1
          · intro a h
            obtain ⟨i', hi', hia⟩ := List.mem_filterMap.1 (List.mem_of_mem_head? (Option.mem_def.2 h))
            rw [(H i').2 a hia, GateOp.eval]
            have hne : i ≠ i' := by rintro rfl; rw [hoff] at hia; simp at hia

            have hall : ∀ b ∈ (gat gs j).inputs, b = i ∨ b = i' := by
              intro b hb
              by_contra hn
              push Not at hn
              have h3 : ({i, i', b} : Finset ℕ) ⊆ (gat gs j).inputs.toFinset := by
                intro c hc
                simp only [Finset.mem_insert, Finset.mem_singleton] at hc
                rcases hc with rfl | rfl | rfl <;> simpa
              have := Finset.card_le_card h3
              rw [Finset.card_eq_three.2 ⟨i, i', b, hne, fun e => hn.1 e.symm, fun e => hn.2 e.symm,
                rfl⟩] at this
              have := List.toFinset_card_le (gat gs j).inputs
              omega
            apply Bool.eq_iff_iff.2
            rw [List.any_eq_true]
            constructor
            · intro hv; exact ⟨_, List.mem_map.2 ⟨i', hi', rfl⟩, hv⟩
            · rintro ⟨b, hb, hb1⟩
              obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
              rcases hall c hc with rfl | rfl
              · rw [hi0] at hb1; simp at hb1
              · exact hb1
      · simp only [Function.update_of_ne hw, if_neg hw]
        exact H w
    · rw [st_keep N Z gs hd]
      by_cases hw : w = N + j
      · subst hw
        simp only [Function.update_self, if_true]
        refine ⟨fun h => by simp at h, fun a h => ?_⟩
        simp only [Option.some.injEq] at h
        subst h
        rw [wiresFrom_snoc, getD_snoc, hl2, if_pos rfl]
        simp only [List.map_map]
        congr 1
        apply List.map_congr_left
        intro i hi
        obtain ⟨b, hb⟩ : ∃ b, (st N Z gs j).2 i = some b := by
          cases h : (st N Z gs j).2 i with
          | none => exact absurd ⟨i, hi, h⟩ hd
          | some b => exact ⟨b, rfl⟩
        simp only [Function.comp_apply, hb, Option.getD_some]
        exact (H i).2 b hb
      · simp only [Function.update_of_ne hw, if_neg hw]
        refine ⟨(H w).1, fun a h => ?_⟩
        have hlt := st_lt N Z gs j w a h
        rw [wiresFrom_snoc, getD_snoc, hl2, if_neg (by omega)]
        exact (H w).2 a h

def Live (o : ℕ) : ℕ → Prop :=
  Relation.ReflTransGen (fun g w => ∃ j < gs.length, g = N + j ∧ w ∈ (gat gs j).inputs) o

theorem live_dep (o : ℕ) (x y : List Bool) (hx : x.length = N) (hy : y.length = N)
    (h : ∀ i, Live N gs o i → x.getD i false = y.getD i false) (j : ℕ) (hj : j ≤ gs.length) :
    ∀ w, Live N gs o w →
      (wiresFrom (gs.take j) x).getD w false = (wiresFrom (gs.take j) y).getD w false := by
  induction j with
  | zero => intro w hw; simpa [wiresFrom] using h w hw
  | succ j ih =>
    intro w hw
    have H := ih (by omega)
    rw [take_succ gs j (by omega), wiresFrom_snoc, wiresFrom_snoc, getD_snoc, getD_snoc,
      length_wiresFrom, length_wiresFrom, hx, hy, List.length_take, Nat.min_eq_left (by omega)]
    split_ifs with hwj
    · congr 1
      apply List.map_congr_left
      intro a ha
      exact H a (hw.tail ⟨j, by omega, hwj, ha⟩)
    · exact H w hw

include hgs in

theorem kill_count (o : ℕ) (Z0 : Finset ℕ) (hZ0 : ∀ i ∈ Z0, i < N ∧ i ∈ Z ∧ Live N gs o i)
    (ho : (st N Z gs gs.length).2 o ≠ none) :
    Z0.card ≤ ((Finset.range gs.length).filter fun i => Dead N Z gs i).card := by
  set k := gs.length with hk
  let K := (Finset.range k).filter fun j => Dead N Z gs j ∧ Live N gs o (N + j)
  let Y := (Finset.range k).filter fun j => (st N Z gs k).2 (N + j) = none ∧ Live N gs o (N + j)
  let Q : Finset (Σ _ : ℕ, ℕ) := K.sigma fun j =>
    (gat gs j).inputs.toFinset.filter fun i => (st N Z gs j).2 i = none
  let W := Z0 ∪ Y.image fun j => N + j
  have hYK : Y ⊆ K := by
    intro j hj
    obtain ⟨hjk, hz, hl⟩ := Finset.mem_filter.1 hj
    refine Finset.mem_filter.2 ⟨hjk, ?_, hl⟩
    by_contra hd
    have hjk' := Finset.mem_range.1 hjk
    rw [st_final N Z gs (show j + 1 ≤ k by omega) (by omega), st_keep N Z gs hd] at hz
    simp at hz
  have hW : W ⊆ Q.image fun q => q.2 := by
    intro w hw
    have hw2 : (st N Z gs k).2 w = none ∧ Live N gs o w := by
      rcases Finset.mem_union.1 hw with h | h
      · obtain ⟨h1, h2, h3⟩ := hZ0 w h
        refine ⟨?_, h3⟩
        rw [st_final N Z gs (Nat.zero_le k) (by omega)]
        simp [st, h2]
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h
        exact (Finset.mem_filter.1 hj).2
    have hne : w ≠ o := fun e => ho (e ▸ hw2.1)
    rcases Relation.ReflTransGen.cases_tail hw2.2 with e | ⟨g, hg, j, hj, rfl, hi⟩
    · exact absurd e hne
    · have hoff := st_off N Z gs (show j ≤ k by omega) hw2.1
      refine Finset.mem_image.2 ⟨⟨j, w⟩, Finset.mem_sigma.2 ⟨?_, ?_⟩, rfl⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, ⟨w, hi, hoff⟩, hg⟩
      · exact Finset.mem_filter.2 ⟨List.mem_toFinset.2 hi, hoff⟩
  have hWc : W.card = Z0.card + Y.card := by
    have : Disjoint Z0 (Y.image fun j => N + j) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 h2
      have := (hZ0 _ h1).1
      omega
    show (Z0 ∪ Y.image fun j => N + j).card = _
    rw [Finset.card_union_of_disjoint this,
      Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
  have hQ : Q.card ≤ K.card + Y.card := by
    show (K.sigma _).card ≤ _
    rw [Finset.card_sigma]
    calc ∑ j ∈ K, ((gat gs j).inputs.toFinset.filter fun i => (st N Z gs j).2 i = none).card
        ≤ ∑ j ∈ K, (1 + if j ∈ Y then 1 else 0) := by
          apply Finset.sum_le_sum
          intro j hj
          obtain ⟨hjk, hd, hl⟩ := Finset.mem_filter.1 hj
          have hjk' := Finset.mem_range.1 hjk
          have hok := gat_ok gs hgs j
          have hc := List.toFinset_card_le (gat gs j).inputs
          have hf := Finset.card_filter_le (gat gs j).inputs.toFinset
            fun i => (st N Z gs j).2 i = none
          split_ifs with hY
          · omega
          ·
            have hsome : (st N Z gs k).2 (N + j) ≠ none := fun e =>
              hY (Finset.mem_filter.2 ⟨hjk, e, hl⟩)
            rw [st_final N Z gs (show j + 1 ≤ k by omega) (by omega), st_dead N Z gs hd] at hsome
            simp only [Function.update_self] at hsome
            obtain ⟨i, hi, hia⟩ : ∃ i ∈ (gat gs j).inputs, (st N Z gs j).2 i ≠ none := by
              by_contra hn
              push Not at hn
              apply hsome
              split_ifs
              · rfl
              · rw [List.head?_eq_none_iff, List.filterMap_eq_nil_iff]; exact hn
            have hlt : ((gat gs j).inputs.toFinset.filter fun i => (st N Z gs j).2 i = none).card <
                (gat gs j).inputs.toFinset.card :=
              Finset.card_lt_card (Finset.filter_ssubset.2 ⟨i, List.mem_toFinset.2 hi, hia⟩)
            omega
      _ = K.card + Y.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_ite_mem,
            Finset.inter_eq_right.2 hYK, Finset.sum_const, smul_eq_mul, mul_one]
  have h1 := Finset.card_le_card hW
  have h2 := Finset.card_image_le (s := Q) (f := fun q => q.2)
  have h3 : K.card ≤ ((Finset.range k).filter fun i => Dead N Z gs i).card :=
    Finset.card_le_card fun j hj => by
      obtain ⟨a, b, _⟩ := Finset.mem_filter.1 hj
      exact Finset.mem_filter.2 ⟨a, b⟩
  omega

include hgs in

theorem kill (o : ℕ) (Z0 : Finset ℕ) (hZ0 : ∀ i ∈ Z0, i < N ∧ i ∈ Z ∧ Live N gs o i)
    (P0 : Finset ℕ) (hP0 : Circuit.eval ⟨gs, o⟩ (inp N (P0 \ Z)) = true) :
    ∃ D : Circuit, Monotone2 D ∧ D.size + Z0.card ≤ gs.length ∧
      ∀ P, D.eval (inp N P) = Circuit.eval ⟨gs, o⟩ (inp N (P \ Z)) := by
  have hv : ∀ P, _ := fun P => st_val N Z gs hgs P gs.length le_rfl o
  simp only [List.take_length] at hv
  have ho : (st N Z gs gs.length).2 o ≠ none := by
    intro e
    have := (hv P0).1 e
    rw [show Circuit.eval ⟨gs, o⟩ (inp N (P0 \ Z)) =
      (wiresFrom gs (inp N (P0 \ Z))).getD o false from rfl, this] at hP0
    exact Bool.noConfusion hP0
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 ho
  refine ⟨⟨(st N Z gs gs.length).1, a⟩, st_ok N Z gs hgs _, ?_, fun P => (hv P).2 a ha⟩
  have h1 := kill_count N Z gs hgs o Z0 hZ0 ho
  have h2 := st_len N Z gs gs.length
  show (st N Z gs gs.length).1.length + Z0.card ≤ gs.length
  omega

end kill

theorem induced : ∀ (n m s : ℕ) (A : Fin n → Fin m → Bool) (R : Finset (Fin n)) (K : Finset (Fin m)), (∀ u ∈ R, ∃ v ∈ K, A u v = false) → (∀ v ∈ K, ∃ u ∈ R, A u v = false) → (∃ u ∈ R, ∃ v ∈ K, A u v = true) → PEqualNP.Represents.RepSizeAtMost A s → ∃ s' : ℕ, PEqualNP.Represents.RepSizeAtMost (fun u v => A u v && decide (u ∈ R) && decide (v ∈ K)) s' ∧ s' + ((Finset.univ.filter (fun a : Fin n => ∃ b : Fin m, A a b = true ∧ ∃ a' : Fin n, A a' b = false)).card + (Finset.univ.filter (fun b : Fin m => ∃ a : Fin n, A a b = true ∧ ∃ b' : Fin m, A a b' = false)).card) ≤ s + ((R.filter (fun a => ∃ b ∈ K, A a b = true)).card + (K.filter (fun b => ∃ a ∈ R, A a b = true)).card) := by
  intro n m s A R K hR hK ⟨u0, hu0, v0, hv0, h0⟩ ⟨⟨gs, o⟩, hC, hs, hrep⟩
  let BL := R.filter fun a => ∃ b ∈ K, A a b = true
  let BR := K.filter fun b => ∃ a ∈ R, A a b = true
  let Z : Finset ℕ := (Finset.univ.filter fun a : Fin n => a ∉ BL).image (fun a : Fin n => (a : ℕ)) ∪
    (Finset.univ.filter fun b : Fin m => b ∉ BR).image (fun b : Fin m => n + (b : ℕ))
  have hgs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := hC
  have hop : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) := fun g hg => (hC g hg).1
  have hZl : ∀ a : Fin n, (a : ℕ) ∈ Z ↔ a ∉ BL := by
    intro a
    simp only [Z, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨x, hx, e⟩ | ⟨x, _, e⟩)
      · rwa [← Fin.ext e]
      · have := a.2; omega
    · exact fun h => Or.inl ⟨a, h, rfl⟩
  have hZr : ∀ b : Fin m, n + (b : ℕ) ∈ Z ↔ b ∉ BR := by
    intro b
    simp only [Z, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨x, _, e⟩ | ⟨x, hx, e⟩)
      · have := x.2; omega
      · rwa [← Fin.ext (show (x : ℕ) = b by omega)]
    · exact fun h => Or.inr ⟨b, h, rfl⟩
  have hmono : ∀ P Q : Finset ℕ, P ⊆ Q → Circuit.eval ⟨gs, o⟩ (inp (n + m) P) = true →
      Circuit.eval ⟨gs, o⟩ (inp (n + m) Q) = true := by
    intro P Q hPQ
    refine mono gs hop _ _ (by simp [inp]) (fun i => ?_) _
    rw [inp_getD, inp_getD, decide_eq_true_eq, decide_eq_true_eq]
    exact fun ⟨a, b⟩ => ⟨a, hPQ b⟩
  have hA : ∀ (u : Fin n) (v : Fin m),
      Circuit.eval ⟨gs, o⟩ (inp (n + m) {(u : ℕ), n + (v : ℕ)}) = A u v := by
    intro u v; rw [← oneEach_eq]; exact hrep u v
  have hoff : ∀ P w, ¬ Live (n + m) gs o w →
      Circuit.eval ⟨gs, o⟩ (inp (n + m) P) = Circuit.eval ⟨gs, o⟩ (inp (n + m) (P.erase w)) := by
    intro P w hw
    have := live_dep (n + m) gs o (inp (n + m) P) (inp (n + m) (P.erase w)) (by simp [inp])
      (by simp [inp]) (fun i hi => by
        rw [inp_getD, inp_getD, decide_eq_decide, Finset.mem_erase]
        have : i ≠ w := fun e => hw (e ▸ hi)
        tauto) gs.length le_rfl o Relation.ReflTransGen.refl
    rw [List.take_length] at this
    exact this
  have hL : ∀ u ∈ forcedL A, Live (n + m) gs o (u : ℕ) := by
    intro u hu
    obtain ⟨v, h1, u', h2⟩ := (Finset.mem_filter.1 hu).2
    by_contra hw
    have e := hoff {(u : ℕ), n + (v : ℕ)} u hw
    rw [hA, h1] at e
    have := hmono _ {(u' : ℕ), n + (v : ℕ)} (fun i hi => by
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      tauto) e.symm
    rw [hA, h2] at this
    exact Bool.noConfusion this
  have hRr : ∀ v ∈ forcedR A, Live (n + m) gs o (n + (v : ℕ)) := by
    intro v hv
    obtain ⟨u, h1, w, h2⟩ := (Finset.mem_filter.1 hv).2
    by_contra hw
    have e := hoff {(u : ℕ), n + (v : ℕ)} (n + v) hw
    rw [hA, h1] at e
    have := hmono _ {(u : ℕ), n + (w : ℕ)} (fun i hi => by
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      tauto) e.symm
    rw [hA, h2] at this
    exact Bool.noConfusion this
  have hBL : BL ⊆ forcedL A := by
    intro a ha
    obtain ⟨_, b, hb, hab⟩ := Finset.mem_filter.1 ha
    obtain ⟨a', _, ha'⟩ := hK b hb
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, b, hab, a', ha'⟩
  have hBR : BR ⊆ forcedR A := by
    intro b hb
    obtain ⟨_, a, ha, hab⟩ := Finset.mem_filter.1 hb
    obtain ⟨b', _, hb'⟩ := hR a ha
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, a, hab, b', hb'⟩
  let Z0 : Finset ℕ := (forcedL A \ BL).image (fun a : Fin n => (a : ℕ)) ∪
    (forcedR A \ BR).image (fun b : Fin m => n + (b : ℕ))
  have hZ0 : ∀ i ∈ Z0, i < n + m ∧ i ∈ Z ∧ Live (n + m) gs o i := by
    intro i hi
    rcases Finset.mem_union.1 hi with hi | hi
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 ha
      exact ⟨by have := a.2; omega, (hZl a).2 h2, hL a h1⟩
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hi
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hb
      exact ⟨by have := b.2; omega, (hZr b).2 h2, hRr b h1⟩
  have hZ0c : Z0.card = (forcedL A \ BL).card + (forcedR A \ BR).card := by
    have hdis : Disjoint ((forcedL A \ BL).image (fun a : Fin n => (a : ℕ)))
        ((forcedR A \ BR).image (fun b : Fin m => n + (b : ℕ))) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨v, _, hv⟩ := Finset.mem_image.1 h2
      have := u.2
      omega
    show (_ ∪ _ : Finset ℕ).card = _
    rw [Finset.card_union_of_disjoint hdis,
      Finset.card_image_of_injective _ (fun a b h => Fin.ext h),
      Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using h))]

  have hval : ∀ (u : Fin n) (v : Fin m),
      Circuit.eval ⟨gs, o⟩ (inp (n + m) (({(u : ℕ), n + (v : ℕ)} : Finset ℕ) \ Z)) =
        (A u v && decide (u ∈ R) && decide (v ∈ K)) := by
    intro u v
    by_cases hu : u ∈ BL
    · by_cases hv : v ∈ BR
      · have hu' := (Finset.mem_filter.1 hu).1
        have hv' := (Finset.mem_filter.1 hv).1
        rw [show ({(u : ℕ), n + (v : ℕ)} : Finset ℕ) \ Z = {(u : ℕ), n + (v : ℕ)} from by
          rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_left]
          intro i hi
          rcases Finset.mem_insert.1 hi with rfl | hi
          · rw [hZl]; exact fun h => h hu
          · rw [Finset.mem_singleton.1 hi, hZr]; exact fun h => h hv, hA]
        simp [hu', hv']
      ·
        have hu' := (Finset.mem_filter.1 hu).1
        obtain ⟨b, hb, hab⟩ := hR u hu'
        have e1 : (A u v && decide (u ∈ R) && decide (v ∈ K)) = false := by
          by_contra hne
          simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hne
          exact hv (Finset.mem_filter.2 ⟨hne.2, u, hne.1.2, hne.1.1⟩)
        rw [e1]
        by_contra hne
        rw [Bool.not_eq_false] at hne
        have := hmono _ {(u : ℕ), n + (b : ℕ)} (fun i hi => by
          obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hi
          rcases Finset.mem_insert.1 h1 with rfl | h1
          · simp
          · rw [Finset.mem_singleton.1 h1] at h2; exact absurd ((hZr v).2 hv) h2) hne
        rw [hA, hab] at this
        exact Bool.noConfusion this
    ·
      have e1 : (A u v && decide (u ∈ R) && decide (v ∈ K)) = false := by
        by_contra hne
        simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hne
        exact hu (Finset.mem_filter.2 ⟨hne.1.2, v, hne.2, hne.1.1⟩)
      rw [e1]
      by_contra hne
      rw [Bool.not_eq_false] at hne
      obtain ⟨b, hb, a, hab⟩ : ∃ b : Fin m, (n + (v : ℕ) ∉ Z → b = v) ∧ ∃ a : Fin n, A a b = false := by
        by_cases hv : v ∈ BR
        · obtain ⟨a, _, ha⟩ := hK v (Finset.mem_filter.1 hv).1
          exact ⟨v, fun _ => rfl, a, ha⟩
        · obtain ⟨a, _, ha⟩ := hK v0 hv0
          exact ⟨v0, fun h => absurd ((hZr v).2 hv) h, a, ha⟩
      have := hmono _ {(a : ℕ), n + (b : ℕ)} (fun i hi => by
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hi
        rcases Finset.mem_insert.1 h1 with rfl | h1
        · exact absurd ((hZl u).2 hu) h2
        · rw [Finset.mem_singleton.1 h1] at h2 ⊢
          rw [hb h2]; simp) hne
      rw [hA, hab] at this
      exact Bool.noConfusion this
  obtain ⟨D, hD1, hD2, hD3⟩ := kill (n + m) Z gs hgs o Z0 hZ0 {(u0 : ℕ), n + (v0 : ℕ)}
    (by rw [hval]; simp [h0, hu0, hv0])
  refine ⟨D.size, ⟨D, hD1, le_rfl, fun u v => ?_⟩, ?_⟩
  · rw [oneEach_eq, hD3, hval]
  · have c1 := Finset.card_sdiff_add_card_eq_card hBL
    have c2 := Finset.card_sdiff_add_card_eq_card hBR
    have hs' : gs.length ≤ s := hs
    have e1 : (Finset.univ.filter (fun a : Fin n => ∃ b : Fin m, A a b = true ∧
      ∃ a' : Fin n, A a' b = false)).card = (forcedL A).card := by unfold forcedL; congr
    have e2 : (Finset.univ.filter (fun b : Fin m => ∃ a : Fin n, A a b = true ∧
      ∃ b' : Fin m, A a b' = false)).card = (forcedR A).card := by unfold forcedR; congr
    have e3 : (R.filter (fun a => ∃ b ∈ K, A a b = true)).card = BL.card := by congr
    have e4 : (K.filter (fun b => ∃ a ∈ R, A a b = true)).card = BR.card := by congr
    rw [e1, e2]
    try rw [e3, e4]
    omega

end PEqualNP.Outside.V_meta_124143__k13_aux.RepInduced

namespace PEqualNP.Outside.V_meta_124143__k13_aux

section Live

variable {α : Type} [DecidableEq α]

private def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

private def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

private theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

private theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

private theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

private theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

private abbrev W := BitVec 128

private def ops (x y : W) : List W := [x &&& y, x ||| y]

private abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

private def sep (x : W) : BitVec 64 := ((x >>> 64) &&& ~~~x).setWidth 64

private def cuts (ws : List W) : BitVec 64 := ws.foldr (fun w v => sep w ||| v) 0

private def allP : BitVec 64 := BitVec.allOnes 64

private def goal : W := (BitVec.allOnes 64) ++ (0 : BitVec 64)

private def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

private def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

private theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

private theorem pick_two {α : Type} {a b : α} {ws : List α}
    (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

private def differs (i : Fin 64) (w : W) : Prop :=
  w.getLsbD (64 + i.val) = true ∧ w.getLsbD i.val = false

private theorem ops_differs (i : Fin 64) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  rcases hz with rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] <;>
    cases a.getLsbD (64 + i.val) <;> cases a.getLsbD i.val <;>
    cases b.getLsbD (64 + i.val) <;> cases b.getLsbD i.val <;> simp

private theorem goal_differs : ∀ i : Fin 64, differs i goal := by intro i; unfold differs; revert i; decide +kernel

private theorem cuts_spec (ws : List W) (i : Fin 64) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have hi : i.val < 128 := by omega
    simp [sep, i.isLt, differs, hi, Nat.add_comm]

private theorem cuts_full {k : ℕ} {ws : List W} (h : live basicOps goal k ws.toFinset) :
    cuts ws = allP := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (goal_differs ⟨j, hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 64)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

private theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp [basicOps, ops, BitVec.and_comm, BitVec.or_comm]

private def keepChoices {α : Type} (a b : α) (r : List α) : List (List α) :=
  [r, a :: r, b :: r, a :: b :: r]

private theorem recover_kept_map {ids rIds : List ℕ} {aId bId : ℕ} {f : ℕ → W}
    {needed : Finset W}
    (hp : ids.Perm (aId :: bId :: rIds)) (hn : (ids.map f).Nodup)
    (hs : (ids.map f).toFinset = insert (f aId) (insert (f bId) needed)) :
    ∃ kept ∈ keepChoices aId bId rIds, (kept.map f).Nodup ∧ (kept.map f).toFinset = needed := by
  have hpW : (ids.map f).Perm (f aId :: f bId :: rIds.map f) := hp.map f
  have habr := hpW.nodup_iff.mp hn
  have hbase : (ids.map f).toFinset = insert (f aId) (insert (f bId) (rIds.map f).toFinset) := by
    ext v
    simp [hpW.mem_iff]
  have henne : ∀ v, v ∈ rIds.map f ↔ v ∈ needed ∧ v ≠ f aId ∧ v ≠ f bId := by
    intro v
    have he : (v ∈ insert (f aId) (insert (f bId) (rIds.map f).toFinset)) ↔
        v ∈ insert (f aId) (insert (f bId) needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : f aId ∈ needed <;> by_cases hb : f bId ∈ needed
  · refine ⟨aId :: bId :: rIds, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨aId :: rIds, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨bId :: rIds, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨rIds, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

private theorem singleton_list {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) :
    ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def possible (w : List W) (z : W) : Bool :=
  z == 0 || z == BitVec.allOnes 128 || w.any (fun u => z == u ||
    w.any (fun v => z == (u &&& v) || z == (u ||| v)))

private def bit (k : Fin 128) (z : W) : Bool := z[k.val]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 128) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

private theorem read_wire (w : List W) (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ w := by
  by_cases h : i < w.length
  · exact Or.inr (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt h)]

private theorem atom {ws : List W} {x : W} (hx : x = 0 ∨ x ∈ ws) : possible ws x := by
  rcases hx with rfl | hx
  · simp [possible]
  · simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    exact .inr ⟨x, hx, .inl rfl⟩

private theorem pair {ws : List W} {x y : W} (hx : x = 0 ∨ x ∈ ws) (hy : y = 0 ∨ y ∈ ws) :
    possible ws (x &&& y) ∧ possible ws (x ||| y) := by
  rcases hx with rfl | hx
  · simpa [possible] using atom hy
  rcases hy with rfl | hy
  · simpa [possible] using atom (.inr hx)
  · simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    constructor
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inl rfl⟩⟩
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inr rfl⟩⟩

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def legal (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

set_option maxRecDepth 2000 in
private theorem gate_table (w ws : List W) (hw : w ⊆ ws) (g : Gate) (hg : legal g) :
    ∃ z, possible ws z ∧ ∀ k, step (w.map (bit k)) g = (w ++ [z]).map (bit k) := by
  have mem (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ ws :=
    (read_wire w i).imp_right (fun h => hw h)
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at hlen
  cases args with
  | nil =>
    rcases hop with rfl | rfl
    · exact ⟨BitVec.allOnes 128, by simp [possible],
        by intro k; simp only [step, GateOp.eval, List.map_append, List.map_cons, List.map_nil, List.all_nil, bit, BitVec.getElem_allOnes]⟩
    · exact ⟨0, by simp [possible], by simp [step, GateOp.eval, bit]⟩
  | cons i tail =>
    cases tail with
    | nil =>
      rcases hop with rfl | rfl
      · exact ⟨_, atom (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
      · exact ⟨_, atom (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
    | cons j tail =>
      cases tail with
      | cons => simp at hlen
      | nil =>
        rcases hop with rfl | rfl
        · exact ⟨_, (pair (mem i) (mem j)).1,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩
        · exact ⟨_, (pair (mem i) (mem j)).2,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩

private def represents (available : Finset W) (w : List W) : Prop :=
  ∀ u ∈ w, u = 0 ∨ u = BitVec.allOnes 128 ∨ u ∈ available

private theorem classify {available : Finset W} {ws : List W} (hw : represents available ws)
    {z : W} (hz : possible ws z) :
    z = 0 ∨ z = BitVec.allOnes 128 ∨ z ∈ available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ z ∈ basicOps a b := by
  have lift {t : W} (h : t = 0 ∨ t = BitVec.allOnes 128 ∨ t ∈ available) :
      t = 0 ∨ t = BitVec.allOnes 128 ∨ t ∈ available ∨
        ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ t ∈ basicOps a b :=
    h.imp_right (Or.imp_right Or.inl)
  simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hz
  rcases hz with ((h | h) | ⟨x, hx, h | ⟨y, hy, h | h⟩⟩)
  · exact .inl h
  · exact .inr (.inl h)
  · subst z; exact lift (hw _ hx)
  · subst z
    rcases hw _ hx with rfl | rfl | hu
    · left; simp
    · rw [BitVec.allOnes_and]; exact lift (hw _ hy)
    rcases hw _ hy with rfl | rfl | hv
    · left; simp
    · rw [BitVec.and_allOnes]; exact .inr (.inr (.inl hu))
    by_cases h : x = y
    · subst h; rw [BitVec.and_self]; exact .inr (.inr (.inl hu))
    · exact .inr (.inr (.inr ⟨x, hu, y, hv, h, by simp [basicOps, ops]⟩))
  · subst z
    rcases hw _ hx with rfl | rfl | hu
    · rw [show (0 : W) ||| y = y by ext i hi; simp]; exact lift (hw _ hy)
    · right; left; exact BitVec.allOnes_or
    rcases hw _ hy with rfl | rfl | hv
    · rw [show x ||| (0 : W) = x by ext i hi; simp]; exact .inr (.inr (.inl hu))
    · right; left; exact BitVec.or_allOnes
    by_cases h : x = y
    · subst h; rw [BitVec.or_self]; exact .inr (.inr (.inl hu))
    · exact .inr (.inr (.inr ⟨x, hu, y, hv, h, by simp [basicOps, ops]⟩))

private theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : represents av w)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k goal) :
    build basicOps goal gs.length av := by
  induction gs generalizing w av with
  | nil =>
    have hval : w.getD out 0 = goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i, hi⟩
    have hr := read_wire w out
    rw [hval] at hr
    rcases hr with hz | hm
    · exact False.elim ((by decide +kernel : goal ≠ (0 : W)) hz)
    · rcases hw _ hm with h | h | h
      · exact False.elim ((by decide +kernel : goal ≠ (0 : W)) h)
      · exact False.elim ((by decide +kernel : goal ≠ BitVec.allOnes 128) h)
      · exact h
  | cons g gs ih =>
    obtain ⟨z, hz, hstep⟩ := gate_table w w (fun _ h => h) g (hg g (by simp))
    have fn := ih (fun g' h => hg g' (by simp [h])) (w ++ [z])
    have he' : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
      intro k; simpa only [List.foldl_cons, hstep] using he k
    have appendOK (h : z = 0 ∨ z = BitVec.allOnes 128 ∨ z ∈ av) :
        represents av (w ++ [z]) := by
      intro u hu
      rcases List.mem_append.mp hu with old | fresh
      · exact hw _ old
      · have eq : u = z := List.mem_singleton.mp fresh
        exact eq ▸ h
    rcases classify hw hz with h | h | h | ⟨a, ha, b, hb, hab, hop⟩
    · exact Or.inl (fn av (appendOK (.inl h)) he')
    · exact Or.inl (fn av (appendOK (.inr (.inl h))) he')
    · exact Or.inl (fn av (appendOK (.inr (.inr h))) he')
    · refine Or.inr ⟨a, ha, b, hb, hab, z, hop, fn (insert z av) ?_ he'⟩
      intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact (hw _ hu).imp_right (Or.imp_right (Finset.mem_insert_of_mem ·))
      · simp_all

private inductive BST
  | e
  | n (v : ℕ) (l r : BST)

private def bstMem (x : ℕ) : BST → Bool
  | .e => false
  | .n v l r =>
    if x == v then true
    else if x < v then bstMem x l
    else bstMem x r

private def allBST (p : ℕ → Bool) : BST → Bool
  | .e => true
  | .n v l r => p v && allBST p l && allBST p r

private theorem allBST_mem {p : ℕ → Bool} {t : BST} {x : ℕ}
    (ha : allBST p t = true) (hm : bstMem x t = true) : p x = true := by
  induction t with
  | e => simp [bstMem] at hm
  | n v l r ihl ihr =>
    simp only [allBST, Bool.and_eq_true] at ha
    simp only [bstMem] at hm
    split_ifs at hm with h1 h2
    · have : x = v := beq_iff_eq.mp h1
      exact this ▸ ha.1.1
    · exact ihl ha.1.2 hm
    · exact ihr ha.2 hm

private inductive WArr
  | l (w : W)
  | b (lo hi : WArr)

private def wGet : ℕ → ℕ → WArr → W
  | _, _, .l w => w
  | 0, _, .b lo _ => wGet 0 0 lo
  | d + 1, i, .b lo hi =>
    if i % 2 == 0 then wGet d (i / 2) lo else wGet d (i / 2) hi

private inductive IdBST
  | e
  | n (w : W) (id : ℕ) (l r : IdBST)

private def idOf (x : W) : IdBST → Option ℕ
  | .e => none
  | .n w id l r =>
    if x == w then some id
    else if x.toNat < w.toNat then idOf x l
    else idOf x r

private def wireArr : WArr :=
  (.b (.b (.b (.b (.b (.b (.b (.b (.b (.l 0x0) (.l 0xff00ffff00ffff00f4f4f4f4f4f4f4f4)) (.b (.l 0xffff00000000004343434343434343) (.l 0xffffffffffff00ff9e9e9e9e9e9e9e9e))) (.b (.b (.l 0xffff0000ffff2020202020202020) (.l 0xffff00ffff0000ff0606060606060606)) (.b (.l 0xff00000000ff0000f4f4f4f4f4f4f4f4) (.l 0x0)))) (.b (.b (.b (.l 0xffff00009494949494949494) (.l 0xffff000000ff00009494949494949494)) (.b (.l 0xffffff00ffff006363636363636363) (.l 0x0))) (.b (.b (.l 0xff000000ffffff4343434343434343) (.l 0xffffff00ffff00ff9c9c9c9c9c9c9c9c)) (.b (.l 0xff0000ffff0000004646464646464646) (.l 0x0))))) (.b (.b (.b (.b (.l 0xff00008080808080808080) (.l 0xffff0000000000002020202020202020)) (.b (.l 0xffff0000ffffff0101010101010101) (.l 0x0))) (.b (.b (.l 0xff0000000000004747474747474747) (.l 0xffffff0000000000e3e3e3e3e3e3e3e3)) (.b (.l 0xff000000ff0000ff1818181818181818) (.l 0x0)))) (.b (.b (.b (.l 0xffffff00009494949494949494) (.l 0xffff0000ff000000e3e3e3e3e3e3e3e3)) (.b (.l 0xff000000000000008080808080808080) (.l 0x0))) (.b (.b (.l 0xff00ffff0000ff0606060606060606) (.l 0xffffffff00ffff00e3e3e3e3e3e3e3e3)) (.b (.l 0xff0000fffffffffff7f7f7f7f7f7f7f7) (.l 0x0)))))) (.b (.b (.b (.b (.b (.l 0x4444444444444444) (.l 0xff00ffffff00ffff2828282828282828)) (.b (.l 0xffff0000ff00009494949494949494) (.l 0x0))) (.b (.b (.l 0xffffff00ff002626262626262626) (.l 0xffff00ffffff00ff8686868686868686)) (.b (.l 0xff00000000ffffff0101010101010101) (.l 0x0)))) (.b (.b (.b (.l 0xffff0000001616161616161616) (.l 0xffff000000ffffff0303030303030303)) (.b (.l 0xffffffff0000005f5f5f5f5f5f5f5f) (.l 0x0))) (.b (.b (.l 0xff00ff00ffffff4343434343434343) (.l 0xffffffff0000ff00e0e0e0e0e0e0e0e0)) (.b (.l 0xff0000ffffff0000d6d6d6d6d6d6d6d6) (.l 0x0))))) (.b (.b (.b (.b (.l 0xffff000000000000000000) (.l 0xffff000000000000e3e3e3e3e3e3e3e3)) (.b (.l 0xffffff000000001818181818181818) (.l 0x0))) (.b (.b (.l 0xff000000ff00009494949494949494) (.l 0xffffff00ff0000ff0808080808080808)) (.b (.l 0xff000000ffff00ff9c9c9c9c9c9c9c9c) (.l 0x0)))) (.b (.b (.b (.l 0xffffffffff0707070707070707) (.l 0xffff00ff00000000e3e3e3e3e3e3e3e3)) (.b (.l 0xff0000000000ff00e0e0e0e0e0e0e0e0) (.l 0x0))) (.b (.b (.l 0xff00ffffffffff0101010101010101) (.l 0xffffffffff0000ff1818181818181818)) (.b (.l 0xff00ffff0000ff006060606060606060) (.l 0x0))))))) (.b (.b (.b (.b (.b (.b (.l 0x808080808080808) (.l 0xff00ffffff0000000606060606060606)) (.b (.l 0xffff000000ff001818181818181818) (.l 0x0))) (.b (.b (.l 0xffff00ffffff2020202020202020) (.l 0xffff00ffffff00009696969696969696)) (.b (.l 0xff00000000ff00ffe0e0e0e0e0e0e0e0) (.l 0x0)))) (.b (.b (.b (.l 0xff00ffffff0101010101010101) (.l 0xffff000000ff0000f7f7f7f7f7f7f7f7)) (.b (.l 0xffffff00ffffff6363636363636363) (.l 0x0))) (.b (.b (.l 0xff0000ffff00009494949494949494) (.l 0xffffff00ffffffff5b5b5b5b5b5b5b5b)) (.b (.l 0xff0000ffff0000ff0808080808080808) (.l 0x0))))) (.b (.b (.b (.b (.l 0xff0000b4b4b4b4b4b4b4b4) (.l 0xffff000000000000c3c3c3c3c3c3c3c3)) (.b (.l 0xffff0000ffffff9d9d9d9d9d9d9d9d) (.l 0x0))) (.b (.b (.l 0xff0000000000ff4343434343434343) (.l 0xffffff0000ff0000f4f4f4f4f4f4f4f4)) (.b (.l 0xff000000ffff0000f4f4f4f4f4f4f4f4) (.l 0x0)))) (.b (.b (.b (.l 0xffffff00ff9696969696969696) (.l 0xffff0000ffff00ff0808080808080808)) (.b (.l 0xff00000000000000e4e4e4e4e4e4e4e4) (.l 0x0))) (.b (.b (.l 0xff00ffffff00004747474747474747) (.l 0xffffffff00ffffffe0e0e0e0e0e0e0e0)) (.b (.l 0xff00ff0000ff0000f4f4f4f4f4f4f4f4) (.l 0x0)))))) (.b (.b (.b (.b (.b (.l 0xff000000000000000000) (.l 0xff00fffffffffffffcfcfcfcfcfcfcfc)) (.b (.l 0xffff0000ff00ff1818181818181818) (.l 0x0))) (.b (.b (.l 0xff0000000000000101010101010101) (.l 0xffffff00000000000000000000000000)) (.b (.l 0xff000000ff0000000000000000000000) (.l 0x0)))) (.b (.b (.b (.l 0xffff00ff000606060606060606) (.l 0xffff000000fffffff7f7f7f7f7f7f7f7)) (.b (.l 0xffffffffff00009e9e9e9e9e9e9e9e) (.l 0x0))) (.b (.b (.l 0xff00ffff0000004343434343434343) (.l 0xffffffff0000ffffe0e0e0e0e0e0e0e0)) (.b (.l 0xff0000ffffff00ff9696969696969696) (.l 0x0))))) (.b (.b (.b (.b (.l 0xffffff0303030303030303) (.l 0xffff0000000000ffe0e0e0e0e0e0e0e0)) (.b (.l 0xffffff0000ff006363636363636363) (.l 0x0))) (.b (.b (.l 0xff000000ffffff0000000000000000) (.l 0xffffff00ff0000fffbfbfbfbfbfbfbfb)) (.b (.l 0xff000000ffffffff0909090909090909) (.l 0x0)))) (.b (.b (.b (.l 0xff0000ffffff0101010101010101) (.l 0xffff00ffff0000008686868686868686)) (.b (.l 0xff00000000ff0000d4d4d4d4d4d4d4d4) (.l 0x0))) (.b (.b (.l 0xff00ffffffffffd7d7d7d7d7d7d7d7) (.l 0xffffffffff00ff00e0e0e0e0e0e0e0e0)) (.b (.l 0xff00ffff0000ffffe0e0e0e0e0e0e0e0) (.l 0x0)))))))) (.b (.b (.b (.b (.b (.b (.b (.l 0x202020202020202) (.l 0xff00ffff00ffffffe0e0e0e0e0e0e0e0)) (.b (.l 0xffff00000000009898989898989898) (.l 0xfffffffffffffffffcfcfcfcfcfcfcfc))) (.b (.b (.l 0xffff00ffff00a0a0a0a0a0a0a0a0) (.l 0xffff00ffff0000ff4f4f4f4f4f4f4f4f)) (.b (.l 0xff00000000ff00ff8080808080808080) (.l 0x0)))) (.b (.b (.b (.l 0xff000000000000000000000000) (.l 0xffff000000ff0000e3e3e3e3e3e3e3e3)) (.b (.l 0xffffff00ffff00bcbcbcbcbcbcbcbc) (.l 0x0))) (.b (.b (.l 0xff0000ff0000000000000000000000) (.l 0xffffff00ffffffff1818181818181818)) (.b (.l 0xff0000ffff000000e6e6e6e6e6e6e6e6) (.l 0x0))))) (.b (.b (.b (.b (.l 0xff00009696969696969696) (.l 0xffff0000000000006363636363636363)) (.b (.l 0xffff0000ffffff4343434343434343) (.l 0x0))) (.b (.b (.l 0xff000000000000c3c3c3c3c3c3c3c3) (.l 0xffffff0000000000fbfbfbfbfbfbfbfb)) (.b (.l 0xff000000ff00ffff0808080808080808) (.l 0x0)))) (.b (.b (.b (.l 0xffffff0000d6d6d6d6d6d6d6d6) (.l 0xffff0000ff0000ff4b4b4b4b4b4b4b4b)) (.b (.l 0xff00000000000000e1e1e1e1e1e1e1e1) (.l 0x0))) (.b (.b (.l 0xff00ffff00ff004747474747474747) (.l 0xffffffff00ffff00fcfcfcfcfcfcfcfc)) (.b (.l 0xff00ff0000000000e0e0e0e0e0e0e0e0) (.l 0x0)))))) (.b (.b (.b (.b (.b (.l 0x8282828282828282) (.l 0xff00ffffffffff00f6f6f6f6f6f6f6f6)) (.b (.l 0xffff0000ff00009c9c9c9c9c9c9c9c) (.l 0x0))) (.b (.b (.l 0xffffffffff00b6b6b6b6b6b6b6b6) (.l 0xffff00ffffffffff4747474747474747)) (.b (.l 0xff00000000ffffffe1e1e1e1e1e1e1e1) (.l 0x0)))) (.b (.b (.b (.l 0xffff0000008686868686868686) (.l 0xffff000000ffffffe1e1e1e1e1e1e1e1)) (.b (.l 0xffffffff00ff006767676767676767) (.l 0x0))) (.b (.b (.l 0xff00ffff0000000606060606060606) (.l 0xffffffff0000ff00f8f8f8f8f8f8f8f8)) (.b (.l 0xff0000ffffff0000f6f6f6f6f6f6f6f6) (.l 0x0))))) (.b (.b (.b (.b (.l 0xffffff0000000000000000) (.l 0xffff0000000000ff0000000000000000)) (.b (.l 0xffffff0000ff003838383838383838) (.l 0x0))) (.b (.b (.l 0xff000000ff00ff0000000000000000) (.l 0xffffff00ff0000ff5b5b5b5b5b5b5b5b)) (.b (.l 0xff000000ffffffff0101010101010101) (.l 0x0)))) (.b (.b (.b (.l 0xff00000000000000000000000000) (.l 0xffff00ffff0000000707070707070707)) (.b (.l 0xff00000000ff00009494949494949494) (.l 0x0))) (.b (.b (.l 0xff00ffffffffff4343434343434343) (.l 0xffffffffff0000ff5f5f5f5f5f5f5f5f)) (.b (.l 0xff00ffff0000ff00e0e0e0e0e0e0e0e0) (.l 0x0))))))) (.b (.b (.b (.b (.b (.b (.l 0x2020202020202020) (.l 0xff00ffffff00ff00e0e0e0e0e0e0e0e0)) (.b (.l 0xffff0000ff00001818181818181818) (.l 0x0))) (.b (.b (.l 0xffffff0000000606060606060606) (.l 0xffff00ffffff0000f6f6f6f6f6f6f6f6)) (.b (.l 0xff00000000ffff00e0e0e0e0e0e0e0e0) (.l 0x0)))) (.b (.b (.b (.l 0xffff0000000606060606060606) (.l 0xffff000000ff00ffe0e0e0e0e0e0e0e0)) (.b (.l 0xffffffff0000001e1e1e1e1e1e1e1e) (.l 0x0))) (.b (.b (.l 0xff0000ffffffff4343434343434343) (.l 0xffffffff0000ff006363636363636363)) (.b (.l 0xff0000ffffff00000606060606060606) (.l 0x0))))) (.b (.b (.b (.b (.l 0xff00ff0000000000000000) (.l 0xffff000000000000e1e1e1e1e1e1e1e1)) (.b (.l 0xffff00ff0000001818181818181818) (.l 0x0))) (.b (.b (.l 0xff000000ff00000000000000000000) (.l 0xffffff0000ffffff0101010101010101)) (.b (.l 0xff000000ffff00ff0808080808080808) (.l 0x0)))) (.b (.b (.b (.l 0xffffffff009696969696969696) (.l 0xffff0000ffffffff4343434343434343)) (.b (.l 0xff000000000000ff0000000000000000) (.l 0x0))) (.b (.b (.l 0xff00ffffff0000d7d7d7d7d7d7d7d7) (.l 0xffffffffff0000000606060606060606)) (.b (.l 0xff00ff00ff0000ff0808080808080808) (.l 0x0)))))) (.b (.b (.b (.b (.b (.l 0xff00000404040404040404) (.l 0xffff0000000000000101010101010101)) (.b (.l 0xffff0000ffff001818181818181818) (.l 0x0))) (.b (.b (.l 0xff0000000000004040404040404040) (.l 0xffffff00000000004343434343434343)) (.b (.l 0xff000000ff0000ff0000000000000000) (.l 0x0)))) (.b (.b (.b (.l 0xffffff00001616161616161616) (.l 0xffff0000ff0000004343434343434343)) (.b (.l 0xff000000000000002020202020202020) (.l 0x0))) (.b (.b (.l 0xff00ffff0000004747474747474747) (.l 0xffffffff00ffff00b4b4b4b4b4b4b4b4)) (.b (.l 0xff0000ffffffffff0707070707070707) (.l 0x0))))) (.b (.b (.b (.b (.l 0xffffff9595959595959595) (.l 0xffff00000000ff00e3e3e3e3e3e3e3e3)) (.b (.l 0xffffff00ff00009c9c9c9c9c9c9c9c) (.l 0x0))) (.b (.b (.l 0xff000000ffffff0303030303030303) (.l 0xffffff00ffff00ff0808080808080808)) (.b (.l 0xff0000ff00ff0000f4f4f4f4f4f4f4f4) (.l 0x0)))) (.b (.b (.b (.l 0xffff0000ff006060606060606060) (.l 0xffff00ffff000000e6e6e6e6e6e6e6e6)) (.b (.l 0xff00000000ff0000e4e4e4e4e4e4e4e4) (.l 0x0))) (.b (.b (.l 0xffff00000000001818181818181818) (.l 0xffffffffff00ffff3838383838383838)) (.b (.l 0xff00ffff00ffff00b4b4b4b4b4b4b4b4) (.l 0x0))))))))) (.b (.b (.b (.b (.b (.b (.b (.b (.l 0x101010101010101) (.l 0xff00ffff00ffffffa0a0a0a0a0a0a0a0)) (.b (.l 0xffff00000000005b5b5b5b5b5b5b5b) (.l 0xffffffffffffffffbcbcbcbcbcbcbcbc))) (.b (.b (.l 0xffff00ffff002020202020202020) (.l 0xffff00ffff0000ff4747474747474747)) (.b (.l 0xff00000000ff0000f6f6f6f6f6f6f6f6) (.l 0x0)))) (.b (.b (.b (.l 0xffffffff0101010101010101) (.l 0xffff000000ff0000e0e0e0e0e0e0e0e0)) (.b (.l 0xffffff00ffff00b4b4b4b4b4b4b4b4) (.l 0x0))) (.b (.b (.l 0xff000000ffffffd7d7d7d7d7d7d7d7) (.l 0xffffff00ffff00fffcfcfcfcfcfcfcfc)) (.b (.l 0xff0000ffff0000008686868686868686) (.l 0x0))))) (.b (.b (.b (.b (.l 0xff00009494949494949494) (.l 0xffff0000000000004343434343434343)) (.b (.l 0xffff0000ffffff1919191919191919) (.l 0x0))) (.b (.b (.l 0xff0000000000006363636363636363) (.l 0xffffff0000000000f8f8f8f8f8f8f8f8)) (.b (.l 0xff000000ff0000ffe8e8e8e8e8e8e8e8) (.l 0x0)))) (.b (.b (.b (.l 0xffffff00009696969696969696) (.l 0xffff0000ff0000ff0808080808080808)) (.b (.l 0xff00000000000000e0e0e0e0e0e0e0e0) (.l 0x0))) (.b (.b (.l 0xff00ffff0000ff4747474747474747) (.l 0xffffffff00ffff00f4f4f4f4f4f4f4f4)) (.b (.l 0xff00ff00000000000000000000000000) (.l 0x0)))))) (.b (.b (.b (.b (.b (.l 0x8080808080808080) (.l 0xff00ffffff00ffffe8e8e8e8e8e8e8e8)) (.b (.l 0xffff0000ff00009898989898989898) (.l 0x0))) (.b (.b (.l 0xffffffff00009696969696969696) (.l 0xffff00ffffffffff0707070707070707)) (.b (.l 0xff00000000ffffff4141414141414141) (.l 0x0)))) (.b (.b (.b (.l 0xffff0000004646464646464646) (.l 0xffff000000ffffff4343434343434343)) (.b (.l 0xffffffff00ff002020202020202020) (.l 0x0))) (.b (.b (.l 0xff00ffff0000000000000000000000) (.l 0xffffffff0000ff00e3e3e3e3e3e3e3e3)) (.b (.l 0xff0000ffffff0000e6e6e6e6e6e6e6e6) (.l 0x0))))) (.b (.b (.b (.b (.l 0xffff009494949494949494) (.l 0xffff000000000000e7e7e7e7e7e7e7e7)) (.b (.l 0xffffff0000ff002020202020202020) (.l 0x0))) (.b (.b (.l 0xff000000ff0000d7d7d7d7d7d7d7d7) (.l 0xffffff00ff0000ff1818181818181818)) (.b (.l 0xff000000ffff00fffcfcfcfcfcfcfcfc) (.l 0x0)))) (.b (.b (.b (.l 0xffffffffff9797979797979797) (.l 0xffff00ffff0000000606060606060606)) (.b (.l 0xff00000000ff00000000000000000000) (.l 0x0))) (.b (.b (.l 0xff00ffffffffff0707070707070707) (.l 0xffffffffff0000ff1e1e1e1e1e1e1e1e)) (.b (.l 0xff00ffff0000ff00a0a0a0a0a0a0a0a0) (.l 0x0))))))) (.b (.b (.b (.b (.b (.b (.l 0x1010101010101010) (.l 0xff00ffffff00ff002020202020202020)) (.b (.l 0xffff0000ff00000000000000000000) (.l 0x0))) (.b (.b (.l 0xffff00ffffff2121212121212121) (.l 0xffff00ffffff0000e7e7e7e7e7e7e7e7)) (.b (.l 0xff00000000ff00fff4f4f4f4f4f4f4f4) (.l 0x0)))) (.b (.b (.b (.l 0xffff0000000000000000000000) (.l 0xffff000000ff00ff8080808080808080)) (.b (.l 0xffffffff0000000606060606060606) (.l 0x0))) (.b (.b (.l 0xff0000ffffffff0101010101010101) (.l 0xffffffff0000ff002020202020202020)) (.b (.l 0xff0000ffff0000ff0e0e0e0e0e0e0e0e) (.l 0x0))))) (.b (.b (.b (.b (.l 0xff0000d4d4d4d4d4d4d4d4) (.l 0xffff000000000000e0e0e0e0e0e0e0e0)) (.b (.l 0xffff0000ffffffdfdfdfdfdfdfdfdf) (.l 0x0))) (.b (.b (.l 0xff00000000ff004343434343434343) (.l 0xffffff0000ff0000fcfcfcfcfcfcfcfc)) (.b (.l 0xff000000ffff00ff0000000000000000) (.l 0x0)))) (.b (.b (.b (.l 0xffffffff000606060606060606) (.l 0xffff0000ffffffff0101010101010101)) (.b (.l 0xff00000000000000f0f0f0f0f0f0f0f0) (.l 0x0))) (.b (.b (.l 0xff00ffffff00009696969696969696) (.l 0xffffffff00ffffffe3e3e3e3e3e3e3e3)) (.b (.l 0xff00ff0000ffffff0101010101010101) (.l 0x0)))))) (.b (.b (.b (.b (.b (.l 0xff00000000000000000000) (.l 0xffff0000000000000000000000000000)) (.b (.l 0xffff0000ff00ff9c9c9c9c9c9c9c9c) (.l 0x0))) (.b (.b (.l 0xff0000000000000202020202020202) (.l 0xffffff00000000001818181818181818)) (.b (.l 0xff000000ff000000e0e0e0e0e0e0e0e0) (.l 0x0)))) (.b (.b (.b (.l 0xffffff00000606060606060606) (.l 0xffff0000ff0000000000000000000000)) (.b (.l 0xff000000000000000000000000000000) (.l 0x0))) (.b (.b (.l 0xff00ffff0000004646464646464646) (.l 0xffffffff00ffff002020202020202020)) (.b (.l 0xff0000ffffff00ff9e9e9e9e9e9e9e9e) (.l 0x0))))) (.b (.b (.b (.b (.l 0xffffff4141414141414141) (.l 0xffff0000000000ffe3e3e3e3e3e3e3e3)) (.b (.l 0xffffff0000ffff2020202020202020) (.l 0x0))) (.b (.b (.l 0xff000000ffffff0101010101010101) (.l 0xffffff00ff00ffff1818181818181818)) (.b (.l 0xff0000ff00000000e0e0e0e0e0e0e0e0) (.l 0x0)))) (.b (.b (.b (.l 0xffff0000ff002020202020202020) (.l 0xffff00ffff000000c7c7c7c7c7c7c7c7)) (.b (.l 0xff00000000ff0000e0e0e0e0e0e0e0e0) (.l 0x0))) (.b (.b (.l 0xffff00000000000000000000000000) (.l 0xffffffffff00ff00e7e7e7e7e7e7e7e7)) (.b (.l 0xff00ffff00ffff002020202020202020) (.l 0x0)))))))) (.b (.b (.b (.b (.b (.b (.b (.l 0x404040404040404) (.l 0xff00ffff00ffffffe1e1e1e1e1e1e1e1)) (.b (.l 0xffff00000000ff1818181818181818) (.l 0x0))) (.b (.b (.l 0xffff00ffff00b4b4b4b4b4b4b4b4) (.l 0xffff00ffffff00000606060606060606)) (.b (.l 0xff00000000ff00ff9494949494949494) (.l 0x0)))) (.b (.b (.b (.l 0xff00ff00009494949494949494) (.l 0xffff000000ff0000f4f4f4f4f4f4f4f4)) (.b (.l 0xffffff00ffffff2020202020202020) (.l 0x0))) (.b (.b (.l 0xff0000ff0000004343434343434343) (.l 0xffffff00ffffffff1919191919191919)) (.b (.l 0xff0000ffff0000ff0606060606060606) (.l 0x0))))) (.b (.b (.b (.b (.l 0xff00009c9c9c9c9c9c9c9c) (.l 0xffff0000000000008080808080808080)) (.b (.l 0xffff0000ffffff5b5b5b5b5b5b5b5b) (.l 0x0))) (.b (.b (.l 0xff0000000000ff0000000000000000) (.l 0xffffff0000ff00009c9c9c9c9c9c9c9c)) (.b (.l 0xff000000ffff00009494949494949494) (.l 0x0)))) (.b (.b (.b (.l 0xffffff00ff0606060606060606) (.l 0xffff0000ff0000ffebebebebebebebeb)) (.b (.l 0xff00000000000000e2e2e2e2e2e2e2e2) (.l 0x0))) (.b (.b (.l 0xff00ffffff00000606060606060606) (.l 0xffffffff00ffffffa0a0a0a0a0a0a0a0)) (.b (.l 0xff00ff0000ff00009494949494949494) (.l 0x0)))))) (.b (.b (.b (.b (.b (.l 0xff0000000000000000) (.l 0xff00ffffffffffffbcbcbcbcbcbcbcbc)) (.b (.l 0xffff0000ff0000dfdfdfdfdfdfdfdf) (.l 0x0))) (.b (.b (.l 0xff0000000000000000000000000000) (.l 0xffff00ffffffffffe7e7e7e7e7e7e7e7)) (.b (.l 0xff00000000fffffff5f5f5f5f5f5f5f5) (.l 0x0)))) (.b (.b (.b (.l 0xffff0000ff0606060606060606) (.l 0xffff000000ffffffe3e3e3e3e3e3e3e3)) (.b (.l 0xffffffffff00009696969696969696) (.l 0x0))) (.b (.b (.l 0xff00ffff0000000707070707070707) (.l 0xffffffff0000ffff2020202020202020)) (.b (.l 0xff0000ffffff00ff8686868686868686) (.l 0x0))))) (.b (.b (.b (.b (.l 0xffffff0101010101010101) (.l 0xffff0000000000ff4343434343434343)) (.b (.l 0xffffff0000ff006060606060606060) (.l 0x0))) (.b (.b (.l 0xff000000ff00ff9494949494949494) (.l 0xffffff00ff0000fff8f8f8f8f8f8f8f8)) (.b (.l 0xff000000ffffffff0808080808080808) (.l 0x0)))) (.b (.b (.b (.l 0xff0000ff00009494949494949494) (.l 0xffff00ffff0000004747474747474747)) (.b (.l 0xff00000000ff0000b4b4b4b4b4b4b4b4) (.l 0x0))) (.b (.b (.l 0xff00ffffffffff4747474747474747) (.l 0xffffffffff00ff002020202020202020)) (.b (.l 0xff00ffff0000ffff2020202020202020) (.l 0x0))))))) (.b (.b (.b (.b (.b (.b (.l 0x4040404040404040) (.l 0xff00ffffff00ff00e6e6e6e6e6e6e6e6)) (.b (.l 0xffff0000ff00001c1c1c1c1c1c1c1c) (.l 0x0))) (.b (.b (.l 0xffffff00ff002020202020202020) (.l 0xffff00ffffff0000f7f7f7f7f7f7f7f7)) (.b (.l 0xff00000000ffff00f4f4f4f4f4f4f4f4) (.l 0x0)))) (.b (.b (.b (.l 0xffff0000000707070707070707) (.l 0xffff000000ffffff0101010101010101)) (.b (.l 0xffffffff0000004747474747474747) (.l 0x0))) (.b (.b (.l 0xff00ff000000004343434343434343) (.l 0xffffffff0000ff00a0a0a0a0a0a0a0a0)) (.b (.l 0xff0000ffffff00009696969696969696) (.l 0x0))))) (.b (.b (.b (.b (.l 0xff00ff9494949494949494) (.l 0xffff000000000000e2e2e2e2e2e2e2e2)) (.b (.l 0xffff00ffff00009c9c9c9c9c9c9c9c) (.l 0x0))) (.b (.b (.l 0xff000000ff00004343434343434343) (.l 0xffffff0000ffffff4343434343434343)) (.b (.l 0xff000000ffff00ff1818181818181818) (.l 0x0)))) (.b (.b (.b (.l 0xffffffffff0101010101010101) (.l 0xffff0000ffffffff4b4b4b4b4b4b4b4b)) (.b (.l 0xff000000000000ffe0e0e0e0e0e0e0e0) (.l 0x0))) (.b (.b (.l 0xff00ffffff00ff0606060606060606) (.l 0xffffffffff0000004747474747474747)) (.b (.l 0xff00ffff0000ff002020202020202020) (.l 0x0)))))) (.b (.b (.b (.b (.b (.l 0xff00001010101010101010) (.l 0xffff0000000000000202020202020202)) (.b (.l 0xffff0000ffff009c9c9c9c9c9c9c9c) (.l 0x0))) (.b (.b (.l 0xff0000000000004343434343434343) (.l 0xffffff0000000000e0e0e0e0e0e0e0e0)) (.b (.l 0xff000000ff0000ff0808080808080808) (.l 0x0)))) (.b (.b (.b (.l 0xffffff00008686868686868686) (.l 0xffff0000ff000000e0e0e0e0e0e0e0e0)) (.b (.l 0xff000000000000004040404040404040) (.l 0x0))) (.b (.b (.l 0xff00ffff000000c7c7c7c7c7c7c7c7) (.l 0xffffffff00ffff00e0e0e0e0e0e0e0e0)) (.b (.l 0xff0000ffffffffffe7e7e7e7e7e7e7e7) (.l 0x0))))) (.b (.b (.b (.b (.l 0xff0000000000000000000000) (.l 0xffff000000ff00000000000000000000)) (.b (.l 0xffffff00ffff002020202020202020) (.l 0x0))) (.b (.b (.l 0xff000000ffffff4141414141414141) (.l 0xffffff00ffff00ff1818181818181818)) (.b (.l 0xff0000ffff0000000606060606060606) (.l 0x0)))) (.b (.b (.b (.l 0xffff0000ff00a0a0a0a0a0a0a0a0) (.l 0xffff00ffff000000e7e7e7e7e7e7e7e7)) (.b (.l 0xff00000000ff0000f0f0f0f0f0f0f0f0) (.l 0x0))) (.b (.b (.l 0xffff00000000001c1c1c1c1c1c1c1c) (.l 0xffffffffff00fffff8f8f8f8f8f8f8f8)) (.b (.l 0xff00ffff00ffff00e0e0e0e0e0e0e0e0) (.l 0x0))))))))))

private def wireW (i : ℕ) : W := wGet 9 i wireArr

private def wireIdTree : IdBST :=
  (.n 0xff00000000ff0000f6f6f6f6f6f6f6f6 193 (.n 0xff000000ffffff4343434343434343 96 (.n 0xffffff00009494949494949494 48 (.n 0xffff000000000000000000 24 (.n 0xff000000000000000000 12 (.n 0x2020202020202020 6 (.n 0x404040404040404 3 (.n 0x101010101010101 1 (.n 0x0 0 .e .e) (.n 0x202020202020202 2 .e .e)) (.n 0x1010101010101010 5 (.n 0x808080808080808 4 .e .e) .e)) (.n 0x8080808080808080 9 (.n 0x4444444444444444 8 (.n 0x4040404040404040 7 .e .e) .e) (.n 0xff0000000000000000 11 (.n 0x8282828282828282 10 .e .e) .e))) (.n 0xff00009696969696969696 18 (.n 0xff00001010101010101010 15 (.n 0xff00000404040404040404 14 (.n 0xff00000000000000000000 13 .e .e) .e) (.n 0xff00009494949494949494 17 (.n 0xff00008080808080808080 16 .e .e) .e)) (.n 0xff0000d4d4d4d4d4d4d4d4 21 (.n 0xff0000b4b4b4b4b4b4b4b4 20 (.n 0xff00009c9c9c9c9c9c9c9c 19 .e .e) .e) (.n 0xff00ff9494949494949494 23 (.n 0xff00ff0000000000000000 22 .e .e) .e)))) (.n 0xff00ffffff0101010101010101 36 (.n 0xffffff9595959595959595 30 (.n 0xffffff0101010101010101 27 (.n 0xffffff0000000000000000 26 (.n 0xffff009494949494949494 25 .e .e) .e) (.n 0xffffff4141414141414141 29 (.n 0xffffff0303030303030303 28 .e .e) .e)) (.n 0xffffffff0101010101010101 33 (.n 0xffff00009494949494949494 32 (.n 0xff0000000000000000000000 31 .e .e) .e) (.n 0xff00ff00009494949494949494 35 (.n 0xff000000000000000000000000 34 .e .e) .e))) (.n 0xffff0000008686868686868686 42 (.n 0xffff0000000707070707070707 39 (.n 0xffff0000000606060606060606 38 (.n 0xffff0000000000000000000000 37 .e .e) .e) (.n 0xffff0000004646464646464646 41 (.n 0xffff0000001616161616161616 40 .e .e) .e)) (.n 0xffffff00000606060606060606 45 (.n 0xffff00ff000606060606060606 44 (.n 0xffff0000ff0606060606060606 43 .e .e) .e) (.n 0xffffff00008686868686868686 47 (.n 0xffffff00001616161616161616 46 .e .e) .e))))) (.n 0xffffff00ff002626262626262626 72 (.n 0xff0000ffffff0101010101010101 60 (.n 0xffffffff009696969696969696 54 (.n 0xffffff00ff0606060606060606 51 (.n 0xffffff0000d6d6d6d6d6d6d6d6 50 (.n 0xffffff00009696969696969696 49 .e .e) .e) (.n 0xffffffff000606060606060606 53 (.n 0xffffff00ff9696969696969696 52 .e .e) .e)) (.n 0xffffffffff9797979797979797 57 (.n 0xffffffffff0707070707070707 56 (.n 0xffffffffff0101010101010101 55 .e .e) .e) (.n 0xff0000ff00009494949494949494 59 (.n 0xff00000000000000000000000000 58 .e .e) .e))) (.n 0xffff00ffff00a0a0a0a0a0a0a0a0 66 (.n 0xffff0000ff00a0a0a0a0a0a0a0a0 63 (.n 0xffff0000ff006060606060606060 62 (.n 0xffff0000ff002020202020202020 61 .e .e) .e) (.n 0xffff00ffff002020202020202020 65 (.n 0xffff0000ffff2020202020202020 64 .e .e) .e)) (.n 0xffff00ffffff2121212121212121 69 (.n 0xffff00ffffff2020202020202020 68 (.n 0xffff00ffff00b4b4b4b4b4b4b4b4 67 .e .e) .e) (.n 0xffffff00ff002020202020202020 71 (.n 0xffffff0000000606060606060606 70 .e .e) .e)))) (.n 0xff0000000000ff4343434343434343 84 (.n 0xff0000000000004040404040404040 78 (.n 0xff0000000000000000000000000000 75 (.n 0xffffffffff00b6b6b6b6b6b6b6b6 74 (.n 0xffffffff00009696969696969696 73 .e .e) .e) (.n 0xff0000000000000202020202020202 77 (.n 0xff0000000000000101010101010101 76 .e .e) .e)) (.n 0xff0000000000006363636363636363 81 (.n 0xff0000000000004747474747474747 80 (.n 0xff0000000000004343434343434343 79 .e .e) .e) (.n 0xff0000000000ff0000000000000000 83 (.n 0xff000000000000c3c3c3c3c3c3c3c3 82 .e .e) .e))) (.n 0xff000000ff00ff0000000000000000 90 (.n 0xff000000ff00004343434343434343 87 (.n 0xff000000ff00000000000000000000 86 (.n 0xff00000000ff004343434343434343 85 .e .e) .e) (.n 0xff000000ff0000d7d7d7d7d7d7d7d7 89 (.n 0xff000000ff00009494949494949494 88 .e .e) .e)) (.n 0xff000000ffffff0101010101010101 93 (.n 0xff000000ffffff0000000000000000 92 (.n 0xff000000ff00ff9494949494949494 91 .e .e) .e) (.n 0xff000000ffffff4141414141414141 95 (.n 0xff000000ffffff0303030303030303 94 .e .e) .e)))))) (.n 0xffff0000ffffff1919191919191919 145 (.n 0xff00ffffffffff0707070707070707 121 (.n 0xff00ffff0000004646464646464646 109 (.n 0xff00ff000000004343434343434343 103 (.n 0xff0000ffff00009494949494949494 100 (.n 0xff0000ff0000000000000000000000 98 (.n 0xff000000ffffffd7d7d7d7d7d7d7d7 97 .e .e) (.n 0xff0000ff0000004343434343434343 99 .e .e)) (.n 0xff0000ffffffff4343434343434343 102 (.n 0xff0000ffffffff0101010101010101 101 .e .e) .e)) (.n 0xff00ffff0000000606060606060606 106 (.n 0xff00ffff0000000000000000000000 105 (.n 0xff00ff00ffffff4343434343434343 104 .e .e) .e) (.n 0xff00ffff0000004343434343434343 108 (.n 0xff00ffff0000000707070707070707 107 .e .e) .e))) (.n 0xff00ffffff00000606060606060606 115 (.n 0xff00ffff0000ff0606060606060606 112 (.n 0xff00ffff000000c7c7c7c7c7c7c7c7 111 (.n 0xff00ffff0000004747474747474747 110 .e .e) .e) (.n 0xff00ffff00ff004747474747474747 114 (.n 0xff00ffff0000ff4747474747474747 113 .e .e) .e)) (.n 0xff00ffffff0000d7d7d7d7d7d7d7d7 118 (.n 0xff00ffffff00009696969696969696 117 (.n 0xff00ffffff00004747474747474747 116 .e .e) .e) (.n 0xff00ffffffffff0101010101010101 120 (.n 0xff00ffffff00ff0606060606060606 119 .e .e) .e)))) (.n 0xffff0000ff00000000000000000000 133 (.n 0xffff00000000001c1c1c1c1c1c1c1c 127 (.n 0xff00ffffffffffd7d7d7d7d7d7d7d7 124 (.n 0xff00ffffffffff4747474747474747 123 (.n 0xff00ffffffffff4343434343434343 122 .e .e) .e) (.n 0xffff00000000001818181818181818 126 (.n 0xffff00000000000000000000000000 125 .e .e) .e)) (.n 0xffff00000000009898989898989898 130 (.n 0xffff00000000005b5b5b5b5b5b5b5b 129 (.n 0xffff00000000004343434343434343 128 .e .e) .e) (.n 0xffff000000ff001818181818181818 132 (.n 0xffff00000000ff1818181818181818 131 .e .e) .e))) (.n 0xffff0000ff0000dfdfdfdfdfdfdfdf 139 (.n 0xffff0000ff00009494949494949494 136 (.n 0xffff0000ff00001c1c1c1c1c1c1c1c 135 (.n 0xffff0000ff00001818181818181818 134 .e .e) .e) (.n 0xffff0000ff00009c9c9c9c9c9c9c9c 138 (.n 0xffff0000ff00009898989898989898 137 .e .e) .e)) (.n 0xffff0000ffff001818181818181818 142 (.n 0xffff0000ff00ff9c9c9c9c9c9c9c9c 141 (.n 0xffff0000ff00ff1818181818181818 140 .e .e) .e) (.n 0xffff0000ffffff0101010101010101 144 (.n 0xffff0000ffff009c9c9c9c9c9c9c9c 143 .e .e) .e))))) (.n 0xffffffff00ff002020202020202020 169 (.n 0xffffff0000ffff2020202020202020 157 (.n 0xffff00ffff00009c9c9c9c9c9c9c9c 151 (.n 0xffff0000ffffff9d9d9d9d9d9d9d9d 148 (.n 0xffff0000ffffff5b5b5b5b5b5b5b5b 147 (.n 0xffff0000ffffff4343434343434343 146 .e .e) .e) (.n 0xffff00ff0000001818181818181818 150 (.n 0xffff0000ffffffdfdfdfdfdfdfdfdf 149 .e .e) .e)) (.n 0xffffff0000ff003838383838383838 154 (.n 0xffffff0000ff002020202020202020 153 (.n 0xffffff000000001818181818181818 152 .e .e) .e) (.n 0xffffff0000ff006363636363636363 156 (.n 0xffffff0000ff006060606060606060 155 .e .e) .e))) (.n 0xffffff00ffffff2020202020202020 163 (.n 0xffffff00ffff006363636363636363 160 (.n 0xffffff00ffff002020202020202020 159 (.n 0xffffff00ff00009c9c9c9c9c9c9c9c 158 .e .e) .e) (.n 0xffffff00ffff00bcbcbcbcbcbcbcbc 162 (.n 0xffffff00ffff00b4b4b4b4b4b4b4b4 161 .e .e) .e)) (.n 0xffffffff0000001e1e1e1e1e1e1e1e 166 (.n 0xffffffff0000000606060606060606 165 (.n 0xffffff00ffffff6363636363636363 164 .e .e) .e) (.n 0xffffffff0000005f5f5f5f5f5f5f5f 168 (.n 0xffffffff0000004747474747474747 167 .e .e) .e)))) (.n 0xff00000000000000f0f0f0f0f0f0f0f0 181 (.n 0xff000000000000004040404040404040 175 (.n 0xffffffffff00009e9e9e9e9e9e9e9e 172 (.n 0xffffffffff00009696969696969696 171 (.n 0xffffffff00ff006767676767676767 170 .e .e) .e) (.n 0xff000000000000002020202020202020 174 (.n 0xff000000000000000000000000000000 173 .e .e) .e)) (.n 0xff00000000000000e1e1e1e1e1e1e1e1 178 (.n 0xff00000000000000e0e0e0e0e0e0e0e0 177 (.n 0xff000000000000008080808080808080 176 .e .e) .e) (.n 0xff00000000000000e4e4e4e4e4e4e4e4 180 (.n 0xff00000000000000e2e2e2e2e2e2e2e2 179 .e .e) .e))) (.n 0xff00000000ff0000b4b4b4b4b4b4b4b4 187 (.n 0xff0000000000ff00e0e0e0e0e0e0e0e0 184 (.n 0xff000000000000ffe0e0e0e0e0e0e0e0 183 (.n 0xff000000000000ff0000000000000000 182 .e .e) .e) (.n 0xff00000000ff00009494949494949494 186 (.n 0xff00000000ff00000000000000000000 185 .e .e) .e)) (.n 0xff00000000ff0000e4e4e4e4e4e4e4e4 190 (.n 0xff00000000ff0000e0e0e0e0e0e0e0e0 189 (.n 0xff00000000ff0000d4d4d4d4d4d4d4d4 188 .e .e) .e) (.n 0xff00000000ff0000f4f4f4f4f4f4f4f4 192 (.n 0xff00000000ff0000f0f0f0f0f0f0f0f0 191 .e .e) .e))))))) (.n 0xffff000000ff0000e3e3e3e3e3e3e3e3 290 (.n 0xff00ff0000000000e0e0e0e0e0e0e0e0 242 (.n 0xff000000ffffffff0101010101010101 218 (.n 0xff000000ff0000ff0000000000000000 206 (.n 0xff00000000ffffff0101010101010101 200 (.n 0xff00000000ff00fff4f4f4f4f4f4f4f4 197 (.n 0xff00000000ff00ff9494949494949494 195 (.n 0xff00000000ff00ff8080808080808080 194 .e .e) (.n 0xff00000000ff00ffe0e0e0e0e0e0e0e0 196 .e .e)) (.n 0xff00000000ffff00f4f4f4f4f4f4f4f4 199 (.n 0xff00000000ffff00e0e0e0e0e0e0e0e0 198 .e .e) .e)) (.n 0xff00000000fffffff5f5f5f5f5f5f5f5 203 (.n 0xff00000000ffffffe1e1e1e1e1e1e1e1 202 (.n 0xff00000000ffffff4141414141414141 201 .e .e) .e) (.n 0xff000000ff000000e0e0e0e0e0e0e0e0 205 (.n 0xff000000ff0000000000000000000000 204 .e .e) .e))) (.n 0xff000000ffff0000f4f4f4f4f4f4f4f4 212 (.n 0xff000000ff0000ffe8e8e8e8e8e8e8e8 209 (.n 0xff000000ff0000ff1818181818181818 208 (.n 0xff000000ff0000ff0808080808080808 207 .e .e) .e) (.n 0xff000000ffff00009494949494949494 211 (.n 0xff000000ff00ffff0808080808080808 210 .e .e) .e)) (.n 0xff000000ffff00ff1818181818181818 215 (.n 0xff000000ffff00ff0808080808080808 214 (.n 0xff000000ffff00ff0000000000000000 213 .e .e) .e) (.n 0xff000000ffff00fffcfcfcfcfcfcfcfc 217 (.n 0xff000000ffff00ff9c9c9c9c9c9c9c9c 216 .e .e) .e)))) (.n 0xff0000ffffff00000606060606060606 230 (.n 0xff0000ffff0000004646464646464646 224 (.n 0xff0000ff00000000e0e0e0e0e0e0e0e0 221 (.n 0xff000000ffffffff0909090909090909 220 (.n 0xff000000ffffffff0808080808080808 219 .e .e) .e) (.n 0xff0000ffff0000000606060606060606 223 (.n 0xff0000ff00ff0000f4f4f4f4f4f4f4f4 222 .e .e) .e)) (.n 0xff0000ffff0000ff0606060606060606 227 (.n 0xff0000ffff000000e6e6e6e6e6e6e6e6 226 (.n 0xff0000ffff0000008686868686868686 225 .e .e) .e) (.n 0xff0000ffff0000ff0e0e0e0e0e0e0e0e 229 (.n 0xff0000ffff0000ff0808080808080808 228 .e .e) .e))) (.n 0xff0000ffffff00ff9696969696969696 236 (.n 0xff0000ffffff0000e6e6e6e6e6e6e6e6 233 (.n 0xff0000ffffff0000d6d6d6d6d6d6d6d6 232 (.n 0xff0000ffffff00009696969696969696 231 .e .e) .e) (.n 0xff0000ffffff00ff8686868686868686 235 (.n 0xff0000ffffff0000f6f6f6f6f6f6f6f6 234 .e .e) .e)) (.n 0xff0000ffffffffffe7e7e7e7e7e7e7e7 239 (.n 0xff0000ffffffffff0707070707070707 238 (.n 0xff0000ffffff00ff9e9e9e9e9e9e9e9e 237 .e .e) .e) (.n 0xff00ff00000000000000000000000000 241 (.n 0xff0000fffffffffff7f7f7f7f7f7f7f7 240 .e .e) .e))))) (.n 0xff00ffffffffff00f6f6f6f6f6f6f6f6 266 (.n 0xff00ffff00ffff00b4b4b4b4b4b4b4b4 254 (.n 0xff00ffff0000ff006060606060606060 248 (.n 0xff00ff0000ffffff0101010101010101 245 (.n 0xff00ff0000ff0000f4f4f4f4f4f4f4f4 244 (.n 0xff00ff0000ff00009494949494949494 243 .e .e) .e) (.n 0xff00ffff0000ff002020202020202020 247 (.n 0xff00ff00ff0000ff0808080808080808 246 .e .e) .e)) (.n 0xff00ffff0000ffff2020202020202020 251 (.n 0xff00ffff0000ff00e0e0e0e0e0e0e0e0 250 (.n 0xff00ffff0000ff00a0a0a0a0a0a0a0a0 249 .e .e) .e) (.n 0xff00ffff00ffff002020202020202020 253 (.n 0xff00ffff0000ffffe0e0e0e0e0e0e0e0 252 .e .e) .e))) (.n 0xff00ffffff0000000606060606060606 260 (.n 0xff00ffff00ffffffa0a0a0a0a0a0a0a0 257 (.n 0xff00ffff00ffff00f4f4f4f4f4f4f4f4 256 (.n 0xff00ffff00ffff00e0e0e0e0e0e0e0e0 255 .e .e) .e) (.n 0xff00ffff00ffffffe1e1e1e1e1e1e1e1 259 (.n 0xff00ffff00ffffffe0e0e0e0e0e0e0e0 258 .e .e) .e)) (.n 0xff00ffffff00ff00e6e6e6e6e6e6e6e6 263 (.n 0xff00ffffff00ff00e0e0e0e0e0e0e0e0 262 (.n 0xff00ffffff00ff002020202020202020 261 .e .e) .e) (.n 0xff00ffffff00ffffe8e8e8e8e8e8e8e8 265 (.n 0xff00ffffff00ffff2828282828282828 264 .e .e) .e)))) (.n 0xffff000000000000e1e1e1e1e1e1e1e1 278 (.n 0xffff0000000000002020202020202020 272 (.n 0xffff0000000000000000000000000000 269 (.n 0xff00fffffffffffffcfcfcfcfcfcfcfc 268 (.n 0xff00ffffffffffffbcbcbcbcbcbcbcbc 267 .e .e) .e) (.n 0xffff0000000000000202020202020202 271 (.n 0xffff0000000000000101010101010101 270 .e .e) .e)) (.n 0xffff0000000000008080808080808080 275 (.n 0xffff0000000000006363636363636363 274 (.n 0xffff0000000000004343434343434343 273 .e .e) .e) (.n 0xffff000000000000e0e0e0e0e0e0e0e0 277 (.n 0xffff000000000000c3c3c3c3c3c3c3c3 276 .e .e) .e))) (.n 0xffff0000000000ffe0e0e0e0e0e0e0e0 284 (.n 0xffff000000000000e7e7e7e7e7e7e7e7 281 (.n 0xffff000000000000e3e3e3e3e3e3e3e3 280 (.n 0xffff000000000000e2e2e2e2e2e2e2e2 279 .e .e) .e) (.n 0xffff0000000000ff4343434343434343 283 (.n 0xffff0000000000ff0000000000000000 282 .e .e) .e)) (.n 0xffff000000ff00000000000000000000 287 (.n 0xffff00000000ff00e3e3e3e3e3e3e3e3 286 (.n 0xffff0000000000ffe3e3e3e3e3e3e3e3 285 .e .e) .e) (.n 0xffff000000ff0000e0e0e0e0e0e0e0e0 289 (.n 0xffff000000ff00009494949494949494 288 .e .e) .e)))))) (.n 0xffffff0000ff00009c9c9c9c9c9c9c9c 339 (.n 0xffff00ffff0000004747474747474747 315 (.n 0xffff0000ff000000e0e0e0e0e0e0e0e0 303 (.n 0xffff000000ffffff4343434343434343 297 (.n 0xffff000000ff00ffe0e0e0e0e0e0e0e0 294 (.n 0xffff000000ff0000f7f7f7f7f7f7f7f7 292 (.n 0xffff000000ff0000f4f4f4f4f4f4f4f4 291 .e .e) (.n 0xffff000000ff00ff8080808080808080 293 .e .e)) (.n 0xffff000000ffffff0303030303030303 296 (.n 0xffff000000ffffff0101010101010101 295 .e .e) .e)) (.n 0xffff000000fffffff7f7f7f7f7f7f7f7 300 (.n 0xffff000000ffffffe3e3e3e3e3e3e3e3 299 (.n 0xffff000000ffffffe1e1e1e1e1e1e1e1 298 .e .e) .e) (.n 0xffff0000ff0000004343434343434343 302 (.n 0xffff0000ff0000000000000000000000 301 .e .e) .e))) (.n 0xffff0000ffffffff0101010101010101 309 (.n 0xffff0000ff0000ff4b4b4b4b4b4b4b4b 306 (.n 0xffff0000ff0000ff0808080808080808 305 (.n 0xffff0000ff000000e3e3e3e3e3e3e3e3 304 .e .e) .e) (.n 0xffff0000ffff00ff0808080808080808 308 (.n 0xffff0000ff0000ffebebebebebebebeb 307 .e .e) .e)) (.n 0xffff00ff00000000e3e3e3e3e3e3e3e3 312 (.n 0xffff0000ffffffff4b4b4b4b4b4b4b4b 311 (.n 0xffff0000ffffffff4343434343434343 310 .e .e) .e) (.n 0xffff00ffff0000000707070707070707 314 (.n 0xffff00ffff0000000606060606060606 313 .e .e) .e)))) (.n 0xffff00ffffff0000f7f7f7f7f7f7f7f7 327 (.n 0xffff00ffff0000ff4747474747474747 321 (.n 0xffff00ffff000000e6e6e6e6e6e6e6e6 318 (.n 0xffff00ffff000000c7c7c7c7c7c7c7c7 317 (.n 0xffff00ffff0000008686868686868686 316 .e .e) .e) (.n 0xffff00ffff0000ff0606060606060606 320 (.n 0xffff00ffff000000e7e7e7e7e7e7e7e7 319 .e .e) .e)) (.n 0xffff00ffffff00009696969696969696 324 (.n 0xffff00ffffff00000606060606060606 323 (.n 0xffff00ffff0000ff4f4f4f4f4f4f4f4f 322 .e .e) .e) (.n 0xffff00ffffff0000f6f6f6f6f6f6f6f6 326 (.n 0xffff00ffffff0000e7e7e7e7e7e7e7e7 325 .e .e) .e))) (.n 0xffffff00000000001818181818181818 333 (.n 0xffff00ffffffffff4747474747474747 330 (.n 0xffff00ffffffffff0707070707070707 329 (.n 0xffff00ffffff00ff8686868686868686 328 .e .e) .e) (.n 0xffffff00000000000000000000000000 332 (.n 0xffff00ffffffffffe7e7e7e7e7e7e7e7 331 .e .e) .e)) (.n 0xffffff0000000000e3e3e3e3e3e3e3e3 336 (.n 0xffffff0000000000e0e0e0e0e0e0e0e0 335 (.n 0xffffff00000000004343434343434343 334 .e .e) .e) (.n 0xffffff0000000000fbfbfbfbfbfbfbfb 338 (.n 0xffffff0000000000f8f8f8f8f8f8f8f8 337 .e .e) .e))))) (.n 0xffffffff0000ffff2020202020202020 363 (.n 0xffffff00ffff00ff1818181818181818 351 (.n 0xffffff00ff0000ff1818181818181818 345 (.n 0xffffff0000ffffff0101010101010101 342 (.n 0xffffff0000ff0000fcfcfcfcfcfcfcfc 341 (.n 0xffffff0000ff0000f4f4f4f4f4f4f4f4 340 .e .e) .e) (.n 0xffffff00ff0000ff0808080808080808 344 (.n 0xffffff0000ffffff4343434343434343 343 .e .e) .e)) (.n 0xffffff00ff0000fffbfbfbfbfbfbfbfb 348 (.n 0xffffff00ff0000fff8f8f8f8f8f8f8f8 347 (.n 0xffffff00ff0000ff5b5b5b5b5b5b5b5b 346 .e .e) .e) (.n 0xffffff00ffff00ff0808080808080808 350 (.n 0xffffff00ff00ffff1818181818181818 349 .e .e) .e))) (.n 0xffffffff0000ff002020202020202020 357 (.n 0xffffff00ffffffff1818181818181818 354 (.n 0xffffff00ffff00fffcfcfcfcfcfcfcfc 353 (.n 0xffffff00ffff00ff9c9c9c9c9c9c9c9c 352 .e .e) .e) (.n 0xffffff00ffffffff5b5b5b5b5b5b5b5b 356 (.n 0xffffff00ffffffff1919191919191919 355 .e .e) .e)) (.n 0xffffffff0000ff00e0e0e0e0e0e0e0e0 360 (.n 0xffffffff0000ff00a0a0a0a0a0a0a0a0 359 (.n 0xffffffff0000ff006363636363636363 358 .e .e) .e) (.n 0xffffffff0000ff00f8f8f8f8f8f8f8f8 362 (.n 0xffffffff0000ff00e3e3e3e3e3e3e3e3 361 .e .e) .e)))) (.n 0xffffffffff0000004747474747474747 375 (.n 0xffffffff00ffff00f4f4f4f4f4f4f4f4 369 (.n 0xffffffff00ffff00b4b4b4b4b4b4b4b4 366 (.n 0xffffffff00ffff002020202020202020 365 (.n 0xffffffff0000ffffe0e0e0e0e0e0e0e0 364 .e .e) .e) (.n 0xffffffff00ffff00e3e3e3e3e3e3e3e3 368 (.n 0xffffffff00ffff00e0e0e0e0e0e0e0e0 367 .e .e) .e)) (.n 0xffffffff00ffffffe0e0e0e0e0e0e0e0 372 (.n 0xffffffff00ffffffa0a0a0a0a0a0a0a0 371 (.n 0xffffffff00ffff00fcfcfcfcfcfcfcfc 370 .e .e) .e) (.n 0xffffffffff0000000606060606060606 374 (.n 0xffffffff00ffffffe3e3e3e3e3e3e3e3 373 .e .e) .e))) (.n 0xffffffffff00ff00e7e7e7e7e7e7e7e7 381 (.n 0xffffffffff0000ff5f5f5f5f5f5f5f5f 378 (.n 0xffffffffff0000ff1e1e1e1e1e1e1e1e 377 (.n 0xffffffffff0000ff1818181818181818 376 .e .e) .e) (.n 0xffffffffff00ff00e0e0e0e0e0e0e0e0 380 (.n 0xffffffffff00ff002020202020202020 379 .e .e) .e)) (.n 0xffffffffffff00ff9e9e9e9e9e9e9e9e 384 (.n 0xffffffffff00fffff8f8f8f8f8f8f8f8 383 (.n 0xffffffffff00ffff3838383838383838 382 .e .e) .e) (.n 0xfffffffffffffffffcfcfcfcfcfcfcfc 386 (.n 0xffffffffffffffffbcbcbcbcbcbcbcbc 385 .e .e) .e))))))))

private def encode : List ℕ → ℕ
  | [] => 0
  | x :: xs => (x + 1) + 512 * encode xs

private def decode : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, c =>
    if c == 0 then []
    else ((c % 512) - 1) :: decode fuel (c / 512)

private theorem decode_encode : ∀ (fuel : ℕ) (xs : List ℕ),
    xs.length ≤ fuel → (∀ x ∈ xs, x + 1 < 512) → decode fuel (encode xs) = xs := by
  intro fuel
  induction fuel with
  | zero =>
    intro xs hl _
    cases xs with
    | nil => rfl
    | cons => simp at hl
  | succ fuel ih =>
    intro xs hl hb
    cases xs with
    | nil => simp [encode, decode]
    | cons x xs =>
      have hx : x + 1 < 512 := hb x (by simp)
      have hne : (x + 1) + 512 * encode xs ≠ 0 := by omega
      have hmod : ((x + 1) + 512 * encode xs) % 512 = x + 1 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
      have hdiv : ((x + 1) + 512 * encode xs) / 512 = encode xs := by
        rw [Nat.add_mul_div_left _ _ (by decide : 0 < 512), Nat.div_eq_of_lt hx, Nat.zero_add]
      simp only [encode, decode, beq_iff_eq, hne, ite_false, hmod, Nat.add_sub_cancel, hdiv]
      congr 1
      exact ih xs (by simp at hl; omega) (fun y hy => hb y (by simp [hy]))

private def insertNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNat x ys

private theorem insertNat_length (x : ℕ) (xs : List ℕ) :
    (insertNat x xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [insertNat]
    split_ifs <;> simp [ih]

private theorem mem_insertNat (x y : ℕ) (xs : List ℕ) :
    y ∈ insertNat x xs ↔ y = x ∨ y ∈ xs := by
  induction xs with
  | nil => simp [insertNat]
  | cons z zs ih =>
    simp only [insertNat]
    split_ifs with h
    · simp
    · simp only [List.mem_cons, ih]; tauto

private def sortNat : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertNat x (sortNat xs)

private theorem sortNat_length (xs : List ℕ) : (sortNat xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sortNat, insertNat_length, ih]

private theorem mem_sortNat (y : ℕ) (xs : List ℕ) : y ∈ sortNat xs ↔ y ∈ xs := by
  induction xs with
  | nil => simp [sortNat]
  | cons x xs ih => simp [sortNat, mem_insertNat, ih]

private def strictSorted : List W → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => decide (x.toNat < y.toNat) && strictSorted (y :: rest)

private theorem strictSorted_lt {x : W} {xs : List W}
    (h : strictSorted (x :: xs) = true) : ∀ y ∈ xs, x.toNat < y.toNat := by
  induction xs generalizing x with
  | nil => intro y hy; simp at hy
  | cons z zs ih =>
    simp only [strictSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h.1
    · exact Nat.lt_trans h.1 (ih h.2 y hy)

private theorem strictSorted_nodup {ws : List W} (h : strictSorted ws = true) : ws.Nodup := by
  induction ws with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      have hlt := strictSorted_lt h
      simp only [strictSorted, Bool.and_eq_true] at h
      exact List.nodup_cons.mpr ⟨fun hm => Nat.lt_irrefl _ (hlt x hm), ih h.2⟩

private def inDead (tbl : BST) (w : W) (keptIds : List ℕ) : Bool :=
  match idOf w wireIdTree with
  | none => false
  | some wid =>
    wireW wid == w &&
    decide (wid + 1 < 512) &&
    let nxt := sortNat (wid :: keptIds)
    decide (nxt.length ≤ 11) &&
    bstMem (encode nxt) tbl

private def checkPair (tbl : BST) (rem : ℕ) (aId bId : ℕ) (rIds : List ℕ) : Bool :=
  let a := wireW aId
  let b := wireW bId
  let r := rIds.map wireW
  let base := cuts r
  let sa := sep a
  let sb := sep b
  let lenR := rIds.length
  (ops a b).all fun w =>
    if w == a || w == b || r.elem w then true
    else
      let v := sep w ||| base
      (!(decide (lenR ≤ rem) && v == allP) || inDead tbl w rIds) &&
      (!(decide (lenR + 1 ≤ rem) && (v ||| sa) == allP) || inDead tbl w (aId :: rIds)) &&
      (!(decide (lenR + 1 ≤ rem) && (v ||| sb) == allP) || inDead tbl w (bId :: rIds)) &&
      (!(decide (lenR + 2 ≤ rem) && (v ||| sa ||| sb) == allP) || inDead tbl w (aId :: bId :: rIds))

private def checkState (tbl : BST) (rem : ℕ) (code : ℕ) : Bool :=
  let ids := decode 11 code
  let ws := ids.map wireW
  strictSorted ws &&
  !(ws == [goal]) &&
  ids.all (fun i => decide (i + 1 < 512)) &&
  (pairs ids).all (fun (aId, bId, rIds) => checkPair tbl rem aId bId rIds)

private def dead_0 : BST :=
  .e

private def dead_1 : BST :=
  .e

private def dead_2 : BST :=
  (.n 0x59ac039 (.n 0x581f07c (.n 0x56a047c (.n 0x56a007a (.n 0x569fc7c .e .e) .e) (.n 0x56a9642 (.n 0x56a9442 .e .e) .e)) (.n 0x582963e (.n 0x582943e (.n 0x581f67a .e .e) .e) (.n 0x592923e (.n 0x591f678 .e .e) .e))) (.n 0x5d2c827 (.n 0x5c2b439 (.n 0x5bab439 (.n 0x5a6c039 .e .e) .e) (.n 0x5d2b47c (.n 0x5d2b439 .e .e) .e)) (.n 0x6066c3e (.n 0x5d6c827 (.n 0x5d6b439 .e .e) .e) (.n 0x606f81c .e .e))))

private def dead_3_c0 : BST :=
  (.n 0xad2c9407c (.n 0x81340fe7c (.n 0x7db410e7a (.n 0x7c3410e7c (.n 0x67a1cf83e (.n 0x679fcf842 .e .e) (.n 0x6b1fcf83e .e .e)) (.n 0x7db410c39 (.n 0x7c35cfe7c .e .e) .e)) (.n 0x7f340fe7c (.n 0x7db5cfe7a (.n 0x7db5cfc39 .e .e) .e) (.n 0x80340fe7a (.n 0x80340fc39 .e .e) .e))) (.n 0xad2b8f842 (.n 0xa5b410e3e (.n 0x84ba0fc1c (.n 0x84b24fc32 .e .e) (.n 0xa5b40fe42 .e .e)) (.n 0xa6c24641c (.n 0xa5b5cfe3e .e .e) .e)) (.n 0xad2c8f843 (.n 0xad2c8f842 (.n 0xad2c8f442 .e .e) .e) (.n 0xad2c94039 (.n 0xad2c8f845 .e .e) .e)))) (.n 0xad3bca042 (.n 0xad30cf83e (.n 0xad2f8f43e (.n 0xad2c9487c (.n 0xad2c94839 .e .e) (.n 0xad2e8f83e .e .e)) (.n 0xad2f93439 (.n 0xad2f8f842 .e .e) .e)) (.n 0xad32cf843 (.n 0xad32cf842 (.n 0xad324de42 .e .e) .e) (.n 0xad38cf842 (.n 0xad380c242 .e .e) .e))) (.n 0xad3ece81c (.n 0xad3ecb639 (.n 0xad3e0f80e (.n 0xad3c0f842 .e .e) (.n 0xad3ecae39 .e .e)) (.n 0xad3ecbc2e (.n 0xad3ecba27 .e .e) .e)) (.n 0xad3ecf40e (.n 0xad3ecf212 (.n 0xad3ecf01c .e .e) .e) (.n 0xad3f8a039 (.n 0xad3ecf842 .e .e) .e)))))

private def dead_3_c1 : BST :=
  (.n 0xad464f842 (.n 0xad408a039 (.n 0xad400d61c (.n 0xad400b039 (.n 0xad4009839 (.n 0xad3f8de1c .e .e) (.n 0xad400a039 .e .e)) (.n 0xad400c239 (.n 0xad400bc27 .e .e) .e)) (.n 0xad400f842 (.n 0xad400f839 (.n 0xad400de39 .e .e) .e) (.n 0xad4014239 (.n 0xad4013a39 .e .e) .e))) (.n 0xad4488439 (.n 0xad410a036 (.n 0xad408de1c (.n 0xad408c227 .e .e) (.n 0xad40ca039 .e .e)) (.n 0xad4388439 (.n 0xad410f844 .e .e) .e)) (.n 0xad4648639 (.n 0xad4648439 (.n 0xad4588439 .e .e) .e) (.n 0xad4648c36 (.n 0xad4648a39 .e .e) .e)))) (.n 0xad4b08639 (.n 0xad498f83e (.n 0xad48c8439 (.n 0xad4807c39 (.n 0xad4660039 .e .e) (.n 0xad4887c39 .e .e)) (.n 0xad4987c39 (.n 0xad48e0039 .e .e) .e)) (.n 0xad4a08427 (.n 0xad4a07c2e (.n 0xad49c7c39 .e .e) .e) (.n 0xad4b08439 (.n 0xad4a88427 .e .e) .e))) (.n 0xad5008439 (.n 0xad4d87c32 (.n 0xad4b0f843 (.n 0xad4b0f842 .e .e) .e) (.n 0xad4f0841c (.n 0xad4e8841c .e .e) .e)) (.n 0xad5247c1c (.n 0xad5107c1c (.n 0xad500f842 .e .e) .e) (.n 0xad52c7c0e (.n 0xad5287c0e .e .e) .e)))))

private def dead_3_c2 : BST :=
  (.n 0xb03ecf83e (.n 0xb03bca03e (.n 0xb02c93439 (.n 0xb02c8f43e (.n 0xafac8f83e (.n 0xad530f842 .e .e) (.n 0xb02b8f83e .e .e)) (.n 0xb02c8f842 (.n 0xb02c8f83e .e .e) .e)) (.n 0xb032cf83e (.n 0xb0324de3e (.n 0xb02f8f83e .e .e) .e) (.n 0xb038cf83e (.n 0xb0380c23e .e .e) .e))) (.n 0xb03ecb039 (.n 0xb03e0de1c (.n 0xb03e0a039 (.n 0xb03c0f83e .e .e) (.n 0xb03e0c227 .e .e)) (.n 0xb03eca039 (.n 0xb03ec9839 .e .e) .e)) (.n 0xb03ecd61c (.n 0xb03ecc239 (.n 0xb03ecbc27 .e .e) .e) (.n 0xb03ecf839 (.n 0xb03ecde39 .e .e) .e)))) (.n 0xb04b07c39 (.n 0xb04648439 (.n 0xb04487c39 (.n 0xb0400a039 (.n 0xb03ed3a39 .e .e) (.n 0xb04387c39 .e .e)) (.n 0xb04647c39 (.n 0xb04587c39 .e .e) .e)) (.n 0xb048c7c39 (.n 0xb0465f639 (.n 0xb0464f83e .e .e) .e) (.n 0xb04a87c27 (.n 0xb04a07c27 .e .e) .e))) (.n 0xb0530f83e (.n 0xb05007c39 (.n 0xb04e87c1c (.n 0xb04b0f83e .e .e) (.n 0xb04f07c1c .e .e)) (.n 0xb05307c39 (.n 0xb0500f83e .e .e) .e)) (.n 0xb0cd8de3e (.n 0xb0cd87c27 (.n 0xb0c18c227 .e .e) .e) (.n 0xb1ac8f83e (.n 0xb0cdc7c27 .e .e) .e)))))

private def dead_3_c3 : BST :=
  (.n 0xb85684e1c (.n 0xb3568720e (.n 0xb22c8f03e (.n 0xb1c647c39 (.n 0xb1becc227 (.n 0xb1beca039 .e .e) (.n 0xb1c10a027 .e .e)) (.n 0xb1cb07c27 (.n 0xb1c648c27 .e .e) .e)) (.n 0xb24987c27 (.n 0xb23ecb627 (.n 0xb22c94827 .e .e) .e) (.n 0xb35685c1c (.n 0xb249c7c27 .e .e) .e))) (.n 0xb55688439 (.n 0xb4d685c1c (.n 0xb4b410e39 (.n 0xb35804e1c .e .e) (.n 0xb4b5cfe39 .e .e)) (.n 0xb4d804e1c (.n 0xb4d68720e .e .e) .e)) (.n 0xb5581f639 (.n 0xb55807c39 (.n 0xb556a0039 .e .e) .e) (.n 0xb8340fe39 (.n 0xb75684e1c .e .e) .e)))) (.n 0xbe584de1c (.n 0xbb568f844 (.n 0xba568c227 (.n 0xb8d6a0039 (.n 0xb8d688439 .e .e) (.n 0xba5684e1c .e .e)) (.n 0xbb5688839 (.n 0xbad684e1c .e .e) .e)) (.n 0xbd4d87c12 (.n 0xbd3eccc12 (.n 0xbb56a0239 .e .e) .e) (.n 0xbe5844e1c (.n 0xbe568641c .e .e) .e))) (.n 0xbfd604e12 (.n 0xbfbd8de12 (.n 0xbede83812 (.n 0xbe5e83812 .e .e) .e) (.n 0xbfd5c4e12 (.n 0xbfc14c212 .e .e) .e)) (.n 0xc055c4e12 (.n 0xbfde03812 (.n 0xbfddc3812 .e .e) .e) (.n 0xc0cb87c1c (.n 0xc05dc3812 .e .e) .e)))))

private def dead_3 : BST :=
  (.n 0xad5308439 (.n 0xad3f8c227 dead_3_c0 dead_3_c1) (.n 0xb1b2cde3e dead_3_c2 dead_3_c3))

private def dead_4_c0 : BST :=
  (.n 0xd0592b1223e (.n 0xd0591fcf843 (.n 0xcf439407c39 (.n 0xb03eca039 (.n 0xad4648439 (.n 0xad400a039 (.n 0xad2c8f842 .e .e) .e) (.n 0xb02c8f83e .e .e)) (.n 0xcf3f9408439 (.n 0xb04647c39 .e .e) (.n 0xcf3f9f07c0e .e .e))) (.n 0xd05721cf83e (.n 0xcf459f0c23e (.n 0xcf459847c39 (.n 0xcf459847c27 .e .e) .e) (.n 0xd0571fcf842 .e .e)) (.n 0xd0591fcf442 (.n 0xd0591f88439 .e .e) (.n 0xd0591fcf842 .e .e)))) (.n 0xd059234f83e (.n 0xd05921cf83e (.n 0xd059218f83e (.n 0xd0592187c39 (.n 0xd0591fcf845 .e .e) .e) (.n 0xd05921cf43e .e .e)) (.n 0xd059228f83e (.n 0xd05921cf842 .e .e) (.n 0xd05922cf63e .e .e))) (.n 0xd059280fe39 (.n 0xd0592690e39 (.n 0xd05923cf83e .e .e) (.n 0xd0592692232 .e .e)) (.n 0xd0592811639 (.n 0xd059280fe7c .e .e) (.n 0xd059281167c .e .e))))) (.n 0xd0619fcf83e (.n 0xd060a1cf83e (.n 0xd05f1fcf842 (.n 0xd05f1f87c39 (.n 0xd05d1fcf83e (.n 0xd0592b1341c .e .e) .e) (.n 0xd05f1fcf43e .e .e)) (.n 0xd05f268fe39 (.n 0xd05f21cf83e .e .e) (.n 0xd0609fcf842 .e .e))) (.n 0xd060a99223e (.n 0xd060a6cde3d (.n 0xd060a692439 (.n 0xd060a692227 .e .e) .e) (.n 0xd060a6d2227 .e .e)) (.n 0xd060a99361c (.n 0xd060a99341c .e .e) (.n 0xd060aa1361c .e .e)))) (.n 0xd065a28f83e (.n 0xd064a691627 (.n 0xd064a1cde3e (.n 0xd0649fcde42 (.n 0xd0649f87c32 .e .e) .e) (.n 0xd064a68fe32 .e .e)) (.n 0xd0659fcf843 (.n 0xd0659fcf842 .e .e) (.n 0xd065a1cf83e .e .e))) (.n 0xd63f9407c39 (.n 0xd065a691639 (.n 0xd065a3cde3e .e .e) (.n 0xd065a692432 .e .e)) (.n 0xd7591f87c39 (.n 0xd7571fcf83e .e .e) (.n 0xd7591fcf43e .e .e))))))

private def dead_4_c1 : BST :=
  (.n 0xeb6829d341c (.n 0xe16822cc23e (.n 0xdb6c9fcde3e (.n 0xd7609fcf83e (.n 0xd759268fe39 (.n 0xd75921cf83e (.n 0xd7591fcf842 .e .e) .e) (.n 0xd75f1fcf83e .e .e)) (.n 0xd7659fcf83e (.n 0xd7649fcde3e .e .e) (.n 0xd8591fcf83e .e .e))) (.n 0xe06822cbc3e (.n 0xe0681fcc242 (.n 0xdc659fcde3e (.n 0xdc591fcf83e .e .e) .e) (.n 0xe06821cc23e .e .e)) (.n 0xe068269161c (.n 0xe06822cc23e .e .e) (.n 0xe06b9fcc23e .e .e)))) (.n 0xe46822cc23e (.n 0xe36827cc23e (.n 0xe36821cf83e (.n 0xe3681fcf842 (.n 0xe26822cc23e .e .e) .e) (.n 0xe36822cd23e .e .e)) (.n 0xe3682b5341c (.n 0xe3682b4bc3e .e .e) (.n 0xe36b9fcf83e .e .e))) (.n 0xe8681fcbc3e (.n 0xe66da2ca03e (.n 0xe571a2cc23e .e .e) (.n 0xe8681f87c1c .e .e)) (.n 0xe868268fe1c (.n 0xe86822cc23e .e .e) (.n 0xeb6829cbc3e .e .e))))) (.n 0xf86821cde1c (.n 0xef6b9fca03e (.n 0xee6d9fca03e (.n 0xec6e9fca03e (.n 0xeb682b5341c (.n 0xeb682b4bc3e .e .e) .e) (.n 0xed6e9fca03e .e .e)) (.n 0xef6821ca03e (.n 0xef681fca042 .e .e) (.n 0xef6822cc23e .e .e))) (.n 0xf8681fcbc32 (.n 0xf06b9fcf83e (.n 0xf06821cf83e (.n 0xf0681fcf842 .e .e) .e) (.n 0xf8681f8641c .e .e)) (.n 0xf86821ca039 (.n 0xf8681fcf80e .e .e) (.n 0xf86821cc227 .e .e)))) (.n 0xf86b9fcde1c (.n 0xf86822cde61 (.n 0xf86822cc232 (.n 0xf86822cc227 (.n 0xf86822cbc27 .e .e) .e) (.n 0xf86822cc239 .e .e)) (.n 0xf86b9fca039 (.n 0xf86822cf861 .e .e) (.n 0xf86b9fcc227 .e .e))) (.n 0xfb681fcae39 (.n 0xfb681f85c1c (.n 0xf8703411661 .e .e) (.n 0xfb681f8720e .e .e)) (.n 0xfb681fce81c (.n 0xfb681fcbc2e .e .e) (.n 0xfb681fcf40e .e .e))))))

private def dead_4_c2 : BST :=
  (.n 0xfb6e1fcc227 (.n 0xfb682951639 (.n 0xfb6821cf839 (.n 0xfb6821cbc27 (.n 0xfb6821ca039 (.n 0xfb6821c9839 (.n 0xfb682184e1c .e .e) .e) (.n 0xfb6821cb039 .e .e)) (.n 0xfb6821cd61c (.n 0xfb6821cc239 .e .e) (.n 0xfb6821cde39 .e .e))) (.n 0xfb6823cc227 (.n 0xfb68234a039 (.n 0xfb68220c239 (.n 0xfb6821cf83e .e .e) .e) (.n 0xfb6823ca039 .e .e)) (.n 0xfb682451627 (.n 0xfb682451227 .e .e) (.n 0xfb682750e39 .e .e)))) (.n 0xfb6b9fcd61c (.n 0xfb6b9fca039 (.n 0xfb6b9f84e1c (.n 0xfb6829cbc32 (.n 0xfb682992212 .e .e) .e) (.n 0xfb6b9fc9839 .e .e)) (.n 0xfb6b9fcbc27 (.n 0xfb6b9fcb039 .e .e) (.n 0xfb6b9fcc239 .e .e))) (.n 0xfb6ba1ca039 (.n 0xfb6b9fcf839 (.n 0xfb6b9fcde39 .e .e) (.n 0xfb6b9fcf83e .e .e)) (.n 0xfb6c1fca039 (.n 0xfb6ba74fe39 .e .e) (.n 0xfb6e1fca039 .e .e))))) (.n 0x10068274fe39 (.n 0x100681fca039 (.n 0xfe681fcc227 (.n 0xfc6e9fca032 (.n 0xfc6822cc227 (.n 0xfb6e9fca034 .e .e) .e) (.n 0xfe681fca039 .e .e)) (.n 0x100681f84e1c (.n 0xfe681fcde1c .e .e) (.n 0x100681fc9839 .e .e))) (.n 0x100681fcde39 (.n 0x100681fcc239 (.n 0x100681fcbc27 (.n 0x100681fcb039 .e .e) .e) (.n 0x100681fcd61c .e .e)) (.n 0x100681fcf842 (.n 0x100681fcf839 .e .e) (.n 0x1006821ca039 .e .e)))) (.n 0x103681fca039 (.n 0x102681fca039 (.n 0x101681fcf846 (.n 0x1006b9fca039 (.n 0x10068284fe39 .e .e) .e) (.n 0x10168294fe39 .e .e)) (.n 0x102681fcde1c (.n 0x102681fcc227 .e .e) (.n 0x1026e9fca027 .e .e))) (.n 0x1046823ca027 (.n 0x104681fca036 (.n 0x1036e9fca027 .e .e) (.n 0x104681fcf844 .e .e)) (.n 0x1066822cc227 (.n 0x1046e1fca027 .e .e) (.n 0x1066c9fcc227 .e .e))))))

private def dead_4_c3 : BST :=
  (.n 0x1196b9fc7c39 (.n 0x1166821c7c39 (.n 0x109701f83812 (.n 0x109649f84e12 (.n 0x109571f8641c (.n 0x106771fca01c (.n 0x1067322ca01c .e .e) .e) (.n 0x1095d9f84e1c .e .e)) (.n 0x10964a74fe32 (.n 0x109649fcde44 .e .e) (.n 0x10964a751627 .e .e))) (.n 0x112681fc8439 (.n 0x10970275161c (.n 0x1097022cc23e (.n 0x109701fcc244 .e .e) .e) (.n 0x10974274fe1c .e .e)) (.n 0x1126b9fc7c39 (.n 0x1126821c7c39 .e .e) (.n 0x116681fc8439 .e .e)))) (.n 0x119682148c32 (.n 0x119681fc8a39 (.n 0x119681fc843a (.n 0x119681fc8439 (.n 0x1166b9fc7c39 .e .e) .e) (.n 0x119681fc8639 .e .e)) (.n 0x119681fc8c37 (.n 0x119681fc8c36 .e .e) (.n 0x119681fcf842 .e .e))) (.n 0x119682347c39 (.n 0x1196821c8439 (.n 0x1196821c7c39 .e .e) (.n 0x1196821cf83e .e .e)) (.n 0x1196823c8c27 (.n 0x1196823c7c39 .e .e) (.n 0x119699fc8c32 .e .e))))) (.n 0x1286822c7c27 (.n 0x1197db5cfe39 (.n 0x1196c1fc7c39 (.n 0x1196b9fcf83e (.n 0x1196b9fc8439 (.n 0x1196b9fc7c3a .e .e) .e) (.n 0x1196ba1c7c39 .e .e)) (.n 0x1196e1fc8c27 (.n 0x1196e1fc7c39 .e .e) (.n 0x1197db410e39 .e .e))) (.n 0x1236821c7c39 (.n 0x1226822cf83e (.n 0x122681fc7c39 (.n 0x11980340fe39 .e .e) .e) (.n 0x123681fc8439 .e .e)) (.n 0x12380340fe39 (.n 0x1236b9fc7c39 .e .e) (.n 0x128681fc7c32 .e .e)))) (.n 0x12a70341163e (.n 0x12a6822c7c39 (.n 0x12a6822c7c27 (.n 0x12a6821c7c27 (.n 0x12a681fc8427 .e .e) .e) (.n 0x12a6822c7c32 .e .e)) (.n 0x12a6822cf83e (.n 0x12a6822cde3e .e .e) (.n 0x12a6b9fc7c27 .e .e))) (.n 0x12a84a2c7c27 (.n 0x12a7c3411627 (.n 0x12a77b41163e .e .e) (.n 0x12a849fc8827 .e .e)) (.n 0x12c681fc8439 (.n 0x12b6822cf43e .e .e) (.n 0x12c681fc8639 .e .e))))))

private def dead_4_c4 : BST :=
  (.n 0x14c6b9fc7c39 (.n 0x13c6822cc23e (.n 0x12c6b9fc7c39 (.n 0x12c68220f83e (.n 0x12c6821cf83e (.n 0x12c6821c7c39 (.n 0x12c681fcf843 .e .e) .e) (.n 0x12c682207c39 .e .e)) (.n 0x12c6822cf83e (.n 0x12c68228f83e .e .e) (.n 0x12c6823c7c27 .e .e))) (.n 0x1376822c7c27 (.n 0x135591fcf83e (.n 0x12c6e1fc7c27 (.n 0x12c6b9fcf83e .e .e) .e) (.n 0x1355922cf83e .e .e)) (.n 0x13c681fc841c (.n 0x1376c9fc7c27 .e .e) (.n 0x13c6821c7c1c .e .e)))) (.n 0x1406b9fcf83e (.n 0x140681fcf842 (.n 0x13c95341163e (.n 0x13c849fc881c (.n 0x13c6b9fc7c1c .e .e) .e) (.n 0x140681fc8439 .e .e)) (.n 0x1406821cf83e (.n 0x1406821c7c39 .e .e) (.n 0x1406b9fc7c39 .e .e))) (.n 0x14c681fc8439 (.n 0x14b6822cc23e (.n 0x14b681fc7c0e .e .e) (.n 0x14b95341163e .e .e)) (.n 0x14c6821c7c39 (.n 0x14c681fcf842 .e .e) (.n 0x14c6821cf83e .e .e))))) (.n 0x1597da244e1c (.n 0x154953407c27 (.n 0x150682447c32 (.n 0x14d8489c3812 (.n 0x14d680f8641c (.n 0x14c6b9fcf83e .e .e) .e) (.n 0x14d8509c3812 .e .e)) (.n 0x15474340c23e (.n 0x15470340c23e .e .e) (.n 0x1547c340c227 .e .e))) (.n 0x159609bc7c1c (.n 0x15959268641c (.n 0x159592447c32 (.n 0x155682447c27 .e .e) .e) (.n 0x159592b07c1c .e .e)) (.n 0x15960a684e1c (.n 0x15960a447c27 .e .e) (.n 0x15960a987c1c .e .e)))) (.n 0x15a571848427 (.n 0x1598c8f8641c (.n 0x1597da983812 (.n 0x1597da74641c (.n 0x1597da444e12 .e .e) .e) (.n 0x15980a744e1c .e .e)) (.n 0x159aa8f84e1c (.n 0x159a80f8641c .e .e) (.n 0x15a571408439 .e .e))) (.n 0x15a591408439 (.n 0x15a571f07c0e (.n 0x15a571bc841c .e .e) (.n 0x15a591308439 .e .e)) (.n 0x15a591408a39 (.n 0x15a591408639 .e .e) (.n 0x15a591408c36 .e .e))))))

private def dead_4_c5 : BST :=
  (.n 0x15a591f08439 (.n 0x15a591bcc242 (.n 0x15a591848627 (.n 0x15a591788427 (.n 0x15a591747c27 (.n 0x15a5916c7c39 (.n 0x15a591608439 .e .e) .e) (.n 0x15a591787c2e .e .e)) (.n 0x15a59184842e (.n 0x15a591848427 .e .e) (.n 0x15a591848439 .e .e))) (.n 0x15a591bc841c (.n 0x15a591ac841c (.n 0x15a591987c32 (.n 0x15a591848a27 .e .e) .e) (.n 0x15a591bc7c1b .e .e)) (.n 0x15a591bc861c (.n 0x15a591bc8439 .e .e) (.n 0x15a591bc8a1c .e .e)))) (.n 0x15a591f07c11 (.n 0x15a591e87c0e (.n 0x15a591e07c1c (.n 0x15a591d4841c (.n 0x15a591d07c1c .e .e) .e) (.n 0x15a591e47c12 .e .e)) (.n 0x15a591f07c0e (.n 0x15a591ec7c12 .e .e) (.n 0x15a591f07c10 .e .e))) (.n 0x15a591f0840e (.n 0x15a591f07c19 (.n 0x15a591f07c17 .e .e) (.n 0x15a591f08401 .e .e)) (.n 0x15a591f0841c (.n 0x15a591f08412 .e .e) (.n 0x15a591f08427 .e .e))))) (.n 0x15a592948839 (.n 0x15a5921cf83e (.n 0x15a591f0b63e (.n 0x15a591f0a042 (.n 0x15a591f08c44 (.n 0x15a591f0843e .e .e) .e) (.n 0x15a591f0ae3e .e .e)) (.n 0x15a591f0de42 (.n 0x15a591f0c242 .e .e) (.n 0x15a591fcf842 .e .e))) (.n 0x15a59280c227 (.n 0x15a592748439 (.n 0x15a59268720e (.n 0x15a592685c1c .e .e) .e) (.n 0x15a592804e1c .e .e)) (.n 0x15a592904e1c (.n 0x15a592848439 .e .e) (.n 0x15a59290c227 .e .e)))) (.n 0x15a5f1607c39 (.n 0x15a5d1bc7c1c (.n 0x15a5d1407c39 (.n 0x15a592a8641c (.n 0x15a59294f844 .e .e) .e) (.n 0x15a5d1847c27 .e .e)) (.n 0x15a5f1407c39 (.n 0x15a5f1307c39 .e .e) (.n 0x15a5f1408439 .e .e))) (.n 0x15a5f1848427 (.n 0x15a5f1847c2e (.n 0x15a5f1787c27 .e .e) (.n 0x15a5f1847c39 .e .e)) (.n 0x15a5f1bc7c1c (.n 0x15a5f1ac7c1c .e .e) (.n 0x15a5f1bc7c39 .e .e))))))

private def dead_4_c6 : BST :=
  (.n 0x15a659847c2e (.n 0x15a649407c2e (.n 0x15a5f9bc7c1c (.n 0x15a5f1f07c39 (.n 0x15a5f1f07c12 (.n 0x15a5f1f07c0e (.n 0x15a5f1d47c1c .e .e) .e) (.n 0x15a5f1f07c1c .e .e)) (.n 0x15a5f2747c39 (.n 0x15a5f2684e1c .e .e) (.n 0x15a5f9847c39 .e .e))) (.n 0x15a629407c39 (.n 0x15a619847c27 (.n 0x15a619407c39 (.n 0x15a5f9f07c1c .e .e) .e) (.n 0x15a619bc7c1c .e .e)) (.n 0x15a639407c39 (.n 0x15a629bc7c1c .e .e) (.n 0x15a639bc7c1c .e .e)))) (.n 0x15a64a684e12 (.n 0x15a649bc7c32 (.n 0x15a649bc7c0e (.n 0x15a649ac7c12 (.n 0x15a649408427 .e .e) .e) (.n 0x15a649bc7c12 .e .e)) (.n 0x15a649f07c12 (.n 0x15a649bc883e .e .e) (.n 0x15a64a2cde3e .e .e))) (.n 0x15a651bc7c12 (.n 0x15a64aecde3e (.n 0x15a64a748827 .e .e) (.n 0x15a64b04de3e .e .e)) (.n 0x15a659408439 (.n 0x15a659407c36 .e .e) (.n 0x15a659408639 .e .e))))) (.n 0x15a6bac8f83e (.n 0x15a659f07c0f (.n 0x15a659bc841c (.n 0x15a659848627 (.n 0x15a659848427 (.n 0x15a659847c30 .e .e) .e) (.n 0x15a659bc7c19 .e .e)) (.n 0x15a659e87c12 (.n 0x15a659bc861c .e .e) (.n 0x15a659f07c0e .e .e))) (.n 0x15a65a2cf83e (.n 0x15a659f07c32 (.n 0x15a659f07c12 (.n 0x15a659f07c11 .e .e) .e) (.n 0x15a659f0883e .e .e)) (.n 0x15a65a748839 (.n 0x15a65a687212 .e .e) (.n 0x15a682c8f842 .e .e)))) (.n 0x15a701847c12 (.n 0x15a6eb04f83e (.n 0x15a6d9407c32 (.n 0x15a6cb2cf83e (.n 0x15a6cb24de3e .e .e) .e) (.n 0x15a6d9bc7c12 .e .e)) (.n 0x15a701787c12 (.n 0x15a70140841c .e .e) (.n 0x15a701847c0e .e .e))) (.n 0x15a70274881c (.n 0x15a7022cc23e (.n 0x15a70184883e .e .e) (.n 0x15a702683812 .e .e)) (.n 0x15a70364c23e (.n 0x15a702ecc23e .e .e) (.n 0x15a709847c12 .e .e))))))

private def dead_4_c7 : BST :=
  (.n 0x15a7c22cc227 (.n 0x15a781f07c0e (.n 0x15a71a68641c (.n 0x15a719848427 (.n 0x15a719787c32 (.n 0x15a719408439 (.n 0x15a71364c23e .e .e) .e) (.n 0x15a719847c24 .e .e)) (.n 0x15a719bc841c (.n 0x15a719a47c12 .e .e) (.n 0x15a719f07c0e .e .e))) (.n 0x15a761407c1c (.n 0x15a751bc7c1c (.n 0x15a739407c1c (.n 0x15a721847c12 .e .e) .e) (.n 0x15a751d47c1c .e .e)) (.n 0x15a779847c12 (.n 0x15a779407c0e .e .e) (.n 0x15a781408439 .e .e)))) (.n 0x15a7c1ac3812 (.n 0x15a7c1844e0e (.n 0x15a7c140720e (.n 0x15a7c1405c1c (.n 0x15a7b1bc7c12 .e .e) .e) (.n 0x15a7c1784e12 .e .e)) (.n 0x15a7c1847212 (.n 0x15a7c1844e12 .e .e) (.n 0x15a7c1848827 .e .e))) (.n 0x15a7c1bc881c (.n 0x15a7c1bc3812 (.n 0x15a7c1bc380e .e .e) (.n 0x15a7c1bc641c .e .e)) (.n 0x15a7c1f03812 (.n 0x15a7c1bcc212 .e .e) (.n 0x15a7c1f0c212 .e .e))))) (.n 0x15a7d940681c (.n 0x15a7d1844e12 (.n 0x15a7c324de12 (.n 0x15a7c2ecde1c (.n 0x15a7c2ecc227 (.n 0x15a7c22cde1c .e .e) .e) (.n 0x15a7c304de1c .e .e)) (.n 0x15a7c364de1c (.n 0x15a7c364c227 .e .e) (.n 0x15a7c380c212 .e .e))) (.n 0x15a7d9305c1c (.n 0x15a7d364c227 (.n 0x15a7d1bc3812 .e .e) (.n 0x15a7d364de1c .e .e)) (.n 0x15a7d9404e1b (.n 0x15a7d930720e .e .e) (.n 0x15a7d9405c1c .e .e)))) (.n 0x15a7d95c4e1c (.n 0x15a7d9407211 (.n 0x15a7d940720e (.n 0x15a7d9407012 (.n 0x15a7d9406c1c .e .e) .e) (.n 0x15a7d9407210 .e .e)) (.n 0x15a7d9407219 (.n 0x15a7d9407217 .e .e) (.n 0x15a7d9408439 .e .e))) (.n 0x15a7d96c4e1c (.n 0x15a7d960720e (.n 0x15a7d9605c1c .e .e) (.n 0x15a7d9607212 .e .e)) (.n 0x15a7d9784e12 (.n 0x15a7d9784e0e .e .e) (.n 0x15a7d9786427 .e .e))))))

private def dead_4_c8 : BST :=
  (.n 0x15a7d9f07c0e (.n 0x15a7d9acb21c (.n 0x15a7d984720f (.n 0x15a7d9844e1a (.n 0x15a7d97c4e12 (.n 0x15a7d978b227 (.n 0x15a7d9788827 .e .e) .e) (.n 0x15a7d9844e19 .e .e)) (.n 0x15a7d9845c1c (.n 0x15a7d9845a12 .e .e) (.n 0x15a7d984720e .e .e))) (.n 0x15a7d9ac380e (.n 0x15a7d9984e12 (.n 0x15a7d9848839 (.n 0x15a7d9848427 .e .e) .e) (.n 0x15a7d9a83812 .e .e)) (.n 0x15a7d9ac641c (.n 0x15a7d9ac3812 .e .e) (.n 0x15a7d9ac881c .e .e)))) (.n 0x15a7d9bcc244 (.n 0x15a7d9bc5c1c (.n 0x15a7d9bc481c (.n 0x15a7d9b03812 (.n 0x15a7d9acbc12 .e .e) .e) (.n 0x15a7d9bc4a12 .e .e)) (.n 0x15a7d9bc841c (.n 0x15a7d9bc720e .e .e) (.n 0x15a7d9bc961c .e .e))) (.n 0x15a7d9e83812 (.n 0x15a7d9d45c1c (.n 0x15a7d9c43812 .e .e) (.n 0x15a7d9d8d61c .e .e)) (.n 0x15a7d9f0641c (.n 0x15a7d9e8bc12 .e .e) (.n 0x15a7d9f0720e .e .e))))) (.n 0x15a7db04bc27 (.n 0x15a7da745c1c (.n 0x15a7da2cbc27 (.n 0x15a7d9f0c244 (.n 0x15a7d9f08c12 (.n 0x15a7d9f0881c .e .e) .e) (.n 0x15a7da1ca039 .e .e)) (.n 0x15a7da2cd61c (.n 0x15a7da2cc239 .e .e) (.n 0x15a7da444e12 .e .e))) (.n 0x15a7da983812 (.n 0x15a7da8cde1c (.n 0x15a7da8cc227 (.n 0x15a7da74720e .e .e) .e) (.n 0x15a7da947212 .e .e)) (.n 0x15a7dab4de1c (.n 0x15a7daac641c .e .e) (.n 0x15a7daf8a039 .e .e)))) (.n 0x15a7e1bc3812 (.n 0x15a7db64c239 (.n 0x15a7db5ca039 (.n 0x15a7db04d61c (.n 0x15a7db04c239 .e .e) .e) (.n 0x15a7db64bc27 .e .e)) (.n 0x15a7dbb8de1c (.n 0x15a7db64d61c .e .e) (.n 0x15a7e1844e12 .e .e))) (.n 0x15a801304e1c (.n 0x15a7fbe0c227 (.n 0x15a7f1404e1c .e .e) (.n 0x15a7fbe0de1c .e .e)) (.n 0x15a801405c1c (.n 0x15a801404e1c .e .e) (.n 0x15a801407201 .e .e))))))

private def dead_4_c9 : BST :=
  (.n 0x15a84c04de1c (.n 0x15a803eca039 (.n 0x15a801bc4e1c (.n 0x15a801408439 (.n 0x15a801407227 (.n 0x15a80140721c (.n 0x15a801407212 .e .e) .e) (.n 0x15a801407c39 .e .e)) (.n 0x15a801844e1c (.n 0x15a801604e1c .e .e) (.n 0x15a801848427 .e .e))) (.n 0x15a802844e1c (.n 0x15a801fca039 (.n 0x15a801bc841c (.n 0x15a801bc7c1c .e .e) .e) (.n 0x15a802744e1c .e .e)) (.n 0x15a802f8a039 (.n 0x15a802c8a039 .e .e) (.n 0x15a80340a039 .e .e)))) (.n 0x15a821bc881c (.n 0x15a819404e1c (.n 0x15a80becd61c (.n 0x15a80becc239 (.n 0x15a80becbc27 .e .e) .e) (.n 0x15a811404e1c .e .e)) (.n 0x15a821408839 (.n 0x15a821404e19 .e .e) (.n 0x15a821848827 .e .e))) (.n 0x15a83140641c (.n 0x15a82404a039 (.n 0x15a821f07c12 .e .e) (.n 0x15a829847c12 .e .e)) (.n 0x15a831bc3812 (.n 0x15a831844e12 .e .e) (.n 0x15a841404a12 .e .e))))) (.n 0x15a8c8f87012 (.n 0x15a8b0f85c1c (.n 0x15a871084e1c (.n 0x15a870f85c1c (.n 0x15a863ecde1c (.n 0x15a863ecc227 .e .e) .e) (.n 0x15a870f8720e .e .e)) (.n 0x15a890f8720e (.n 0x15a890f85c1c .e .e) (.n 0x15a891084e1c .e .e))) (.n 0x15a8c8f8601c (.n 0x15a8c8f84e1b (.n 0x15a8b1084e1c (.n 0x15a8b0f8720e .e .e) .e) (.n 0x15a8c8f85c1c .e .e)) (.n 0x15a8c8f8681c (.n 0x15a8c8f86422 .e .e) (.n 0x15a8c8f86c1c .e .e)))) (.n 0x15a8c908720e (.n 0x15a8c8f87219 (.n 0x15a8c8f87211 (.n 0x15a8c8f87210 (.n 0x15a8c8f8720e .e .e) .e) (.n 0x15a8c8f87217 .e .e)) (.n 0x15a8c9085c1c (.n 0x15a8c9084e1c .e .e) (.n 0x15a8c9087201 .e .e))) (.n 0x15a8c9087c39 (.n 0x15a8c908721c (.n 0x15a8c9087212 .e .e) (.n 0x15a8c9087227 .e .e)) (.n 0x15a8c9144e1c (.n 0x15a8c90c4e1c .e .e) (.n 0x15a8c9184e19 .e .e))))))

private def dead_4_c10 : BST :=
  (.n 0x15a9422c7c27 (.n 0x15a900f84e1c (.n 0x15a8c9fc8439 (.n 0x15a8c9408439 (.n 0x15a8c920641c (.n 0x15a8c9188839 (.n 0x15a8c9185a12 .e .e) .e) (.n 0x15a8c9244a12 .e .e)) (.n 0x15a8c9bc841c (.n 0x15a8c9848427 .e .e) (.n 0x15a8c9f07c0e .e .e))) (.n 0x15a8cb5c7c39 (.n 0x15a8caf87c39 (.n 0x15a8cac88439 (.n 0x15a8ca1c7c39 .e .e) .e) (.n 0x15a8cb408439 .e .e)) (.n 0x15a8cbec720e (.n 0x15a8cbec5c1c .e .e) (.n 0x15a8cc004e1c .e .e)))) (.n 0x15a931847c27 (.n 0x15a919084e1c (.n 0x15a918f8720e (.n 0x15a918f85c1c (.n 0x15a910f84e1c .e .e) .e) (.n 0x15a918f87212 .e .e)) (.n 0x15a91c004e1c (.n 0x15a91af87c39 .e .e) (.n 0x15a930f84e1c .e .e))) (.n 0x15a940f86427 (.n 0x15a940f84e0e (.n 0x15a938f84e1c .e .e) (.n 0x15a940f84e12 .e .e)) (.n 0x15a941107c27 (.n 0x15a940f87212 .e .e) (.n 0x15a941bc7c12 .e .e))))) (.n 0x15a953e04e12 (.n 0x15a950f87212 (.n 0x15a944847c27 (.n 0x15a943647c27 (.n 0x15a943407c32 (.n 0x15a943047c27 .e .e) .e) (.n 0x15a943ec4e12 .e .e)) (.n 0x15a950f84e0e (.n 0x15a948f84e12 .e .e) (.n 0x15a950f84e12 .e .e))) (.n 0x15a952ec7c27 (.n 0x15a951f07c12 (.n 0x15a951bc7c12 (.n 0x15a951107c27 .e .e) .e) (.n 0x15a9522c7c27 .e .e)) (.n 0x15a953807c12 (.n 0x15a953647c27 .e .e) (.n 0x15a953bc7c12 .e .e)))) (.n 0x15a960f87212 (.n 0x15a960f8601c (.n 0x15a960f84e19 (.n 0x15a959e87c12 (.n 0x15a958f87212 .e .e) .e) (.n 0x15a960f85c1c .e .e)) (.n 0x15a960f8720f (.n 0x15a960f8720e .e .e) (.n 0x15a960f87211 .e .e))) (.n 0x15a961848427 (.n 0x15a9610c4e1c (.n 0x15a961084e1c .e .e) (.n 0x15a961107c39 .e .e)) (.n 0x15a961f07c0e (.n 0x15a961848627 .e .e) (.n 0x15a961f07c0f .e .e))))))

private def dead_4_c11 : BST :=
  (.n 0x15a9e2ec7c1c (.n 0x15a9d0f83812 (.n 0x15a963ec7212 (.n 0x15a963047c39 (.n 0x15a9622c7c39 (.n 0x15a961f0883e (.n 0x15a961f07c12 .e .e) .e) (.n 0x15a9622cf83e .e .e)) (.n 0x15a96364f83e (.n 0x15a963647c39 .e .e) (.n 0x15a963747c32 .e .e))) (.n 0x15a9b0f84e12 (.n 0x15a980f8641c (.n 0x15a978f8641c (.n 0x15a970f8641c .e .e) .e) (.n 0x15a988f8641c .e .e)) (.n 0x15a9b8f84e12 (.n 0x15a9b1bc7c12 .e .e) (.n 0x15a9d0f8380e .e .e)))) (.n 0x15a9d4a07c12 (.n 0x15a9d3047c1c (.n 0x15a9d1847c12 (.n 0x15a9d1107c1c (.n 0x15a9d0f8641c .e .e) .e) (.n 0x15a9d22c7c1c .e .e)) (.n 0x15a9d3ec3812 (.n 0x15a9d3647c1c .e .e) (.n 0x15a9d4847c1c .e .e))) (.n 0x15a9e0f8641c (.n 0x15a9e0f8380e (.n 0x15a9d8f83812 .e .e) (.n 0x15a9e0f83812 .e .e)) (.n 0x15a9e1847c12 (.n 0x15a9e1107c1c .e .e) (.n 0x15a9e22c7c1c .e .e))))) (.n 0x15aa01bc841c (.n 0x15a9f3647c1c (.n 0x15a9e3e03812 (.n 0x15a9e3647c1c (.n 0x15a9e3247c12 (.n 0x15a9e3047c1c .e .e) .e) (.n 0x15a9e3a07c1c .e .e)) (.n 0x15a9e8f83812 (.n 0x15a9e4a87c12 .e .e) (.n 0x15a9f0f83812 .e .e))) (.n 0x15aa00f85c1c (.n 0x15aa00f8481c (.n 0x15a9f9d87c1c (.n 0x15a9f8f8641c .e .e) .e) (.n 0x15aa00f84a12 .e .e)) (.n 0x15aa00f8720e (.n 0x15aa00f8641c .e .e) (.n 0x15aa01084e1c .e .e)))) (.n 0x15aa50f83812 (.n 0x15aa09847c12 (.n 0x15aa03b87c1c (.n 0x15aa02b47c1c (.n 0x15aa01f07c0e .e .e) .e) (.n 0x15aa08f83812 .e .e)) (.n 0x15aa2ce87c1c (.n 0x15aa10f83812 .e .e) (.n 0x15aa30f85c1c .e .e))) (.n 0x15aa5b247c12 (.n 0x15aa58f83812 (.n 0x15aa54a07c12 .e .e) (.n 0x15aa59847c12 .e .e)) (.n 0x15aa60f8641c (.n 0x15aa5ca87c12 .e .e) (.n 0x15aa60f8720e .e .e))))))

private def dead_4_c12 : BST :=
  (.n 0x1605921cf83e (.n 0x160591848427 (.n 0x160571bc7c1c (.n 0x15e8c9184e12 (.n 0x15aac0f84e12 (.n 0x15aabbec4e12 (.n 0x15aab8f84e12 .e .e) .e) (.n 0x15e7d9844e12 .e .e)) (.n 0x160571407c39 (.n 0x15f591847c27 .e .e) (.n 0x160571847c27 .e .e))) (.n 0x160591787c27 (.n 0x160591408439 (.n 0x160591407c39 (.n 0x160591307c39 .e .e) .e) (.n 0x160591607c39 .e .e)) (.n 0x160591847c2e (.n 0x160591847c27 .e .e) (.n 0x160591847c39 .e .e)))) (.n 0x160591f07c12 (.n 0x160591bcc23e (.n 0x160591bc7c39 (.n 0x160591bc7c1c (.n 0x160591ac7c1c .e .e) .e) (.n 0x160591bc841c .e .e)) (.n 0x160591f07c01 (.n 0x160591d47c1c .e .e) (.n 0x160591f07c0e .e .e))) (.n 0x160591f0a03e (.n 0x160591f07c27 (.n 0x160591f07c1c .e .e) (.n 0x160591f07c39 .e .e)) (.n 0x160591f0de3e (.n 0x160591f0c23e .e .e) (.n 0x160591fcf83e .e .e))))) (.n 0x1607d9304e1c (.n 0x160659bc7c1c (.n 0x1605f1bc7c1c (.n 0x1605f1407c39 (.n 0x160592747c39 (.n 0x160592684e1c .e .e) .e) (.n 0x1605f1847c27 .e .e)) (.n 0x160659407c39 (.n 0x160649407c27 .e .e) (.n 0x160659847c27 .e .e))) (.n 0x160719847c27 (.n 0x160701407c1c (.n 0x1606bac8f83e (.n 0x160682c8f83e .e .e) .e) (.n 0x160719407c39 .e .e)) (.n 0x160781407c39 (.n 0x160719bc7c1c .e .e) (.n 0x1607c1404e1c .e .e)))) (.n 0x1607d9604e1c (.n 0x1607d9407212 (.n 0x1607d9407201 (.n 0x1607d9405c1c (.n 0x1607d9404e1c .e .e) .e) (.n 0x1607d940720e .e .e)) (.n 0x1607d9407227 (.n 0x1607d940721c .e .e) (.n 0x1607d9407c39 .e .e))) (.n 0x1607d9bc7c1c (.n 0x1607d9847c27 (.n 0x1607d9844e1c .e .e) (.n 0x1607d9bc4e1c .e .e)) (.n 0x1607da1ca039 (.n 0x1607d9fca039 .e .e) (.n 0x1607da744e1c .e .e))))))

private def dead_4_c13 : BST :=
  (.n 0x16171340c23e (.n 0x1608c9fc7c39 (.n 0x1608c8f87201 (.n 0x160890f84e1c (.n 0x160801404e1c (.n 0x1607db5ca039 (.n 0x1607db40a039 .e .e) .e) (.n 0x160870f84e1c .e .e)) (.n 0x1608c8f84e1c (.n 0x1608b0f84e1c .e .e) (.n 0x1608c8f85c1c .e .e))) (.n 0x1608c9084e1c (.n 0x1608c8f8721c (.n 0x1608c8f87212 (.n 0x1608c8f8720e .e .e) .e) (.n 0x1608c8f87227 .e .e)) (.n 0x1608c9847c27 (.n 0x1608c9407c39 .e .e) (.n 0x1608c9bc7c1c .e .e)))) (.n 0x160a00f84e1c (.n 0x1608cbec4e1c (.n 0x1608cb407c39 (.n 0x1608cac87c39 (.n 0x1608ca1c7c39 .e .e) .e) (.n 0x1608cb5c7c39 .e .e)) (.n 0x160960f84e1c (.n 0x160918f84e1c .e .e) (.n 0x160961847c27 .e .e))) (.n 0x160ad4647c39 (.n 0x160ad2c8f83e (.n 0x160a01bc7c1c .e .e) (.n 0x160ad3eca039 .e .e)) (.n 0x1616d9407c27 (.n 0x161669847c27 .e .e) (.n 0x16170340c23e .e .e))))) (.n 0x161ad3e8c227 (.n 0x161978f84e1c (.n 0x161953407c27 (.n 0x16184becc227 (.n 0x161831404e1c (.n 0x1617c340c227 .e .e) .e) (.n 0x161943407c27 .e .e)) (.n 0x161970f84e1c (.n 0x16196340f83e .e .e) (.n 0x161971bc7c1c .e .e))) (.n 0x161ad380c23e (.n 0x161ad324de3e (.n 0x1619c4b07c27 (.n 0x1619c2c8f83e .e .e) .e) (.n 0x161ad32cf83e .e .e)) (.n 0x161ad3e0c227 (.n 0x161ad388c23e .e .e) (.n 0x161ad3e0de1c .e .e)))) (.n 0x161ad4e87c1c (.n 0x161ad4a07c27 (.n 0x161ad3ecc239 (.n 0x161ad3ecbc27 (.n 0x161ad3e8de1c .e .e) .e) (.n 0x161ad3ecd61c .e .e)) (.n 0x161ad4b07c39 (.n 0x161ad4a87c27 .e .e) (.n 0x161ad4b0f83e .e .e))) (.n 0x163591407c39 (.n 0x161ad4f47c1c (.n 0x161ad4f07c1c .e .e) (.n 0x161ad4f87c1c .e .e)) (.n 0x163591847c27 (.n 0x163591408c27 .e .e) (.n 0x163591bc7c1c .e .e))))))

private def dead_4_c14 : BST :=
  (.n 0x169681fc720e (.n 0x166ad1104e1c (.n 0x164b0cb07c27 (.n 0x164b0b2cde3e (.n 0x1645916c7c27 (.n 0x1638c8f84e1c (.n 0x1637d9404e1c .e .e) .e) (.n 0x164b0ac8f83e .e .e)) (.n 0x164b0becc227 (.n 0x164b0beca039 .e .e) (.n 0x164b0c647c39 .e .e))) (.n 0x166ad09c380e (.n 0x166681fc641c (.n 0x165b0cb07c27 (.n 0x165b0ac8f83e .e .e) .e) (.n 0x1666822c4e1c .e .e)) (.n 0x166ad0c84e1c (.n 0x166ad09c3812 .e .e) (.n 0x166ad0e43812 .e .e)))) (.n 0x166ad4e83812 (.n 0x166ad340641c (.n 0x166ad22c4e1c (.n 0x166ad1bc3812 (.n 0x166ad1844e12 .e .e) .e) (.n 0x166ad3044e1c .e .e)) (.n 0x166ad4844e1c (.n 0x166ad3644e1c .e .e) (.n 0x166ad4a04e12 .e .e))) (.n 0x167ad3fc4e1c (.n 0x166b0d684e1c (.n 0x166b0b404e1c .e .e) (.n 0x167ad1104e1c .e .e)) (.n 0x168b0d684e1c (.n 0x168ad09c3812 .e .e) (.n 0x169681fc5c1c .e .e))))) (.n 0x169ad3044e1c (.n 0x169ad09c3812 (.n 0x1696829c641c (.n 0x169682487212 (.n 0x169682444e12 (.n 0x1696821c4e1c .e .e) .e) (.n 0x169682983812 .e .e)) (.n 0x169ac89c3812 (.n 0x1696b9fc4e1c .e .e) (.n 0x169ad09c380e .e .e))) (.n 0x169ad1784e12 (.n 0x169ad1104e1c (.n 0x169ad0e43812 (.n 0x169ad0c84e1c .e .e) .e) (.n 0x169ad1644e1c .e .e)) (.n 0x169ad22c4e1c (.n 0x169ad1ac3812 .e .e) (.n 0x169ad2884e1c .e .e)))) (.n 0x16a7db5cfe39 (.n 0x16a681fc8439 (.n 0x169ad4904e1c (.n 0x169ad4044e1c (.n 0x169ad3644e1c .e .e) .e) (.n 0x169b0d684e1c .e .e)) (.n 0x16a6b9fc7c39 (.n 0x16a6821c7c39 .e .e) (.n 0x16a7db410e39 .e .e))) (.n 0x16aacc044e1c (.n 0x16aac8f8641c (.n 0x16a80340fe39 .e .e) (.n 0x16aac9104e1c .e .e)) (.n 0x16aad0f8720e (.n 0x16aad0f85c1c .e .e) (.n 0x16aad1084e1c .e .e))))))

private def dead_4_c15 : BST :=
  (.n 0x176ad4044e1c (.n 0x16fb35684e1c (.n 0x16aad404721c (.n 0x16aad3ec5c1c (.n 0x16aad1bc881c (.n 0x16aad1848827 (.n 0x16aad110721c .e .e) .e) (.n 0x16aad28c4e1c .e .e)) (.n 0x16aad4004e1c (.n 0x16aad3ec720e .e .e) (.n 0x16aad4044e1c .e .e))) (.n 0x16ab03ec4e1c (.n 0x16aad4344e1c (.n 0x16aad4304e1c (.n 0x16aad424641c .e .e) .e) (.n 0x16ab00f84e1c .e .e)) (.n 0x16cad1844e12 (.n 0x16cad09c3812 .e .e) (.n 0x16dad09c3812 .e .e)))) (.n 0x176681fcf844 (.n 0x171ad4004e1c (.n 0x17180340fe39 (.n 0x171681fc8439 (.n 0x170681fc4e1c .e .e) .e) (.n 0x171ad1084e1c .e .e)) (.n 0x173b55684e1c (.n 0x172b4d684e1c .e .e) (.n 0x176681fc8839 .e .e))) (.n 0x176ad1104e1c (.n 0x17680b40fe39 (.n 0x1766822cf83e .e .e) (.n 0x176ad0f87212 .e .e)) (.n 0x176ad1f07c12 (.n 0x176ad1848827 .e .e) (.n 0x176ad3ec7212 .e .e))))) (.n 0x17ead0f8641c (.n 0x17a591987c12 (.n 0x1797d9bc3812 (.n 0x178ad0f83812 (.n 0x177ad3ec3812 (.n 0x177ad0f83812 .e .e) .e) (.n 0x179719847c12 .e .e)) (.n 0x1798c9243812 (.n 0x179841403812 .e .e) (.n 0x179a00f83812 .e .e))) (.n 0x17a980f83812 (.n 0x17a7d98c3812 (.n 0x17a592a83812 .e .e) (.n 0x17a970f83812 .e .e)) (.n 0x17cad1bc3812 (.n 0x17cad09c3812 .e .e) (.n 0x17dad09c3812 .e .e)))) (.n 0x17fb55844e1c (.n 0x17fa689c3812 (.n 0x17f7b1404e12 (.n 0x17f791bc3812 (.n 0x17f791844e12 .e .e) .e) (.n 0x17f829403812 .e .e)) (.n 0x17fb0becc227 (.n 0x17fa789c3812 .e .e) (.n 0x17fb0becde1c .e .e))) (.n 0x182ad3ecc227 (.n 0x181ad3ecde1c (.n 0x180a689c3812 .e .e) (.n 0x181ad5007c1c .e .e)) (.n 0x182b55684e1c (.n 0x182ad3ecde1c .e .e) (.n 0x183b55684e1c .e .e))))))

private def dead_4 : BST :=
  (.n 0x15a7d9787212 (.n 0x12c681fcf842 (.n 0xfb681fcf842 (.n 0xd7591fcf83e dead_4_c0 dead_4_c1) (.n 0x1066c9fcde1c dead_4_c2 dead_4_c3)) (.n 0x15a5f1bc841c (.n 0x15a5915c7c39 dead_4_c4 dead_4_c5) (.n 0x15a711847c12 dead_4_c6 dead_4_c7))) (.n 0x15aa61f07c0e (.n 0x15a8c9184e1a (.n 0x15a80140720e dead_4_c8 dead_4_c9) (.n 0x15a961f07c11 dead_4_c10 dead_4_c11)) (.n 0x163659407c27 (.n 0x1607dac8a039 dead_4_c12 dead_4_c13) (.n 0x16aad1104e1c dead_4_c14 dead_4_c15))))

private def dead_5_c0 : BST :=
  (.n 0x15a7c1844e12 (.n 0x12a6822c7c27 (.n 0xfb6821ca039 (.n 0xd7591fcf83e (.n 0xd05921cf83e (.n 0xd0591fcf842 .e .e) .e) (.n 0xf86822cc227 (.n 0xe06822cc23e .e .e) .e)) (.n 0x119681fc8439 (.n 0x100681fca039 (.n 0xfb6b9fca039 .e .e) .e) (.n 0x1196b9fc7c39 (.n 0x1196821c7c39 .e .e) .e))) (.n 0x15a5f1407c39 (.n 0x15a591848427 (.n 0x15a591408439 (.n 0x12c6822cf83e .e .e) .e) (.n 0x15a591f07c0e (.n 0x15a591bc841c .e .e) .e)) (.n 0x15a659f07c12 (.n 0x15a649bc7c12 (.n 0x15a5f1bc7c1c .e .e) .e) (.n 0x15a701847c12 .e .e)))) (.n 0x15a8c8f8720e (.n 0x15a7d9848827 (.n 0x15a7d940720e (.n 0x15a7d9405c1c (.n 0x15a7c1bc3812 .e .e) .e) (.n 0x15a7d9847212 (.n 0x15a7d9784e12 .e .e) .e)) (.n 0x15a7d9bc881c (.n 0x15a7d9bc641c (.n 0x15a7d9ac3812 .e .e) .e) (.n 0x15a8c8f85c1c (.n 0x15a801404e1c .e .e) .e))) (.n 0x15a9d0f83812 (.n 0x15a950f84e12 (.n 0x15a940f84e12 (.n 0x15a8c9084e1c .e .e) .e) (.n 0x15a961f07c12 (.n 0x15a960f87212 .e .e) .e)) (.n 0x160591407c39 (.n 0x15aa00f8641c (.n 0x15a9e0f83812 .e .e) .e) (.n 0x160591847c27 .e .e)))))

private def dead_5_c1 : BST :=
  (.n 0x1a0ae439847c27 (.n 0x19e7f3e0f83812 (.n 0x16aad4044e1c (.n 0x166ad09c3812 (.n 0x1608c8f84e1c (.n 0x1607d9404e1c .e .e) .e) (.n 0x16aad1104e1c (.n 0x169ad09c3812 .e .e) .e)) (.n 0x19e7f308f84e12 (.n 0x19e7f280f8720e (.n 0x19e7f280f8641c .e .e) .e) (.n 0x19e7f378f83812 (.n 0x19e7f308f87212 .e .e) .e))) (.n 0x1a0ae3f9787c32 (.n 0x19e8b280f8721c (.n 0x19e8b280f84e1c (.n 0x19e7f3e1847c12 .e .e) .e) (.n 0x1a0ae3f9408439 (.n 0x1a0ae3f0f8641c .e .e) .e)) (.n 0x1a0ae3f9f07c0e (.n 0x1a0ae3f9bc841c (.n 0x1a0ae3f9848427 .e .e) .e) (.n 0x1a0ae439407c39 .e .e)))) (.n 0x1a0b0459847c27 (.n 0x1a0ae459bcc23e (.n 0x1a0ae459847c27 (.n 0x1a0ae459787c27 (.n 0x1a0ae439bc7c1c .e .e) .e) (.n 0x1a0ae459847c39 (.n 0x1a0ae459847c32 .e .e) .e)) (.n 0x1a0ae4d22c4e1c (.n 0x1a0ae4d1fc641c (.n 0x1a0ae459f0c23e .e .e) .e) (.n 0x1a0af459847c27 .e .e))) (.n 0x1a0b23f0f8720e (.n 0x1a0b2261287c1c (.n 0x1a0b2260f87a32 (.n 0x1a0b1459847c27 .e .e) .e) (.n 0x1a0b23f0f8641c (.n 0x1a0b23f0f85c1c .e .e) .e)) (.n 0x1a0b23f9408439 (.n 0x1a0b23f9308439 (.n 0x1a0b23f1084e1c .e .e) .e) (.n 0x1a0b23f940843a .e .e)))))

private def dead_5_c2 : BST :=
  (.n 0x1a0b23f9bc8a1c (.n 0x1a0b23f984842e (.n 0x1a0b23f9787c2e (.n 0x1a0b23f9408c37 (.n 0x1a0b23f9408c36 (.n 0x1a0b23f9408a39 .e .e) .e) (.n 0x1a0b23f9608439 (.n 0x1a0b23f95c7c39 .e .e) .e)) (.n 0x1a0b23f9807c32 (.n 0x1a0b23f9788427 (.n 0x1a0b23f9787c32 .e .e) .e) (.n 0x1a0b23f9848427 (.n 0x1a0b23f9847c31 .e .e) .e))) (.n 0x1a0b23f9bc7c1b (.n 0x1a0b23f9848627 (.n 0x1a0b23f9848439 (.n 0x1a0b23f9848432 .e .e) .e) (.n 0x1a0b23f9ac841c (.n 0x1a0b23f9848a27 .e .e) .e)) (.n 0x1a0b23f9bc8439 (.n 0x1a0b23f9bc841f (.n 0x1a0b23f9bc841c .e .e) .e) (.n 0x1a0b23f9bc861c .e .e)))) (.n 0x1a0b23f9f07c19 (.n 0x1a0b23f9ec7c12 (.n 0x1a0b23f9d4841c (.n 0x1a0b23f9d07c1c (.n 0x1a0b23f9bcc242 .e .e) .e) (.n 0x1a0b23f9e87c0e (.n 0x1a0b23f9d8bc3e .e .e) .e)) (.n 0x1a0b23f9f07c11 (.n 0x1a0b23f9f07c10 (.n 0x1a0b23f9f07c0e .e .e) .e) (.n 0x1a0b23f9f07c17 .e .e))) (.n 0x1a0b23f9f08439 (.n 0x1a0b23f9f08412 (.n 0x1a0b23f9f0840e (.n 0x1a0b23f9f08401 .e .e) .e) (.n 0x1a0b23f9f08427 (.n 0x1a0b23f9f0841c .e .e) .e)) (.n 0x1a0b23f9f0a042 (.n 0x1a0b23f9f08c44 (.n 0x1a0b23f9f0843e .e .e) .e) (.n 0x1a0b23f9f0ae3e .e .e)))))

private def dead_5_c3 : BST :=
  (.n 0x1a0b2439f07c12 (.n 0x1a0b2439847c32 (.n 0x1a0b2439407c39 (.n 0x1a0b2430f84e1c (.n 0x1a0b2429408c32 (.n 0x1a0b23f9f0de42 .e .e) .e) (.n 0x1a0b2439307c39 (.n 0x1a0b2431847c27 .e .e) .e)) (.n 0x1a0b2439787c27 (.n 0x1a0b2439607c39 (.n 0x1a0b2439408439 .e .e) .e) (.n 0x1a0b2439847c2e (.n 0x1a0b2439847c27 .e .e) .e))) (.n 0x1a0b2439bc841c (.n 0x1a0b2439ac7c1c (.n 0x1a0b2439848427 (.n 0x1a0b2439847c39 .e .e) .e) (.n 0x1a0b2439bc7c39 (.n 0x1a0b2439bc7c1c .e .e) .e)) (.n 0x1a0b2439f07c01 (.n 0x1a0b2439d47c1c (.n 0x1a0b2439bcc23e .e .e) .e) (.n 0x1a0b2439f07c0e .e .e)))) (.n 0x1a0b2449847c27 (.n 0x1a0b2439f0de3e (.n 0x1a0b2439f07c39 (.n 0x1a0b2439f07c27 (.n 0x1a0b2439f07c1c .e .e) .e) (.n 0x1a0b2439f0c23e (.n 0x1a0b2439f0a03e .e .e) .e)) (.n 0x1a0b2441847c39 (.n 0x1a0b2441847c27 (.n 0x1a0b2439fcf83e .e .e) .e) (.n 0x1a0b2441f0c23e .e .e))) (.n 0x1a0b2459408c2d (.n 0x1a0b2451bc7c1c (.n 0x1a0b2451847c27 (.n 0x1a0b2451407c39 .e .e) .e) (.n 0x1a0b2459408439 (.n 0x1a0b2459407c38 .e .e) .e)) (.n 0x1a0b2459787c27 (.n 0x1a0b2459607c39 (.n 0x1a0b24595c7c39 .e .e) .e) (.n 0x1a0b2459787c32 .e .e)))))

private def dead_5_c4 : BST :=
  (.n 0x1a0b2459d0c23e (.n 0x1a0b2459847c3a (.n 0x1a0b2459847c29 (.n 0x1a0b2459847c26 (.n 0x1a0b2459807c27 (.n 0x1a0b24597c7c27 .e .e) .e) (.n 0x1a0b2459847c28 (.n 0x1a0b2459847c27 .e .e) .e)) (.n 0x1a0b2459847c2c (.n 0x1a0b2459847c2b (.n 0x1a0b2459847c2a .e .e) .e) (.n 0x1a0b2459847c2e (.n 0x1a0b2459847c2d .e .e) .e))) (.n 0x1a0b2459a47c27 (.n 0x1a0b2459848e3e (.n 0x1a0b2459848427 (.n 0x1a0b2459848227 .e .e) .e) (.n 0x1a0b24599c7c27 (.n 0x1a0b2459849027 .e .e) .e)) (.n 0x1a0b2459b47c1c (.n 0x1a0b2459acc23e (.n 0x1a0b2459acbc3e .e .e) .e) (.n 0x1a0b2459bcbc3e .e .e)))) (.n 0x1a0b2479847c27 (.n 0x1a0b2469407c39 (.n 0x1a0b2459f0ae3e (.n 0x1a0b2459e8bc3e (.n 0x1a0b2459dcc23e .e .e) .e) (.n 0x1a0b2459f4c23e (.n 0x1a0b2459f0c23e .e .e) .e)) (.n 0x1a0b2471847c27 (.n 0x1a0b2469bc7c1c (.n 0x1a0b2469847c27 .e .e) .e) (.n 0x1a0b2479408c27 (.n 0x1a0b2479407c39 .e .e) .e))) (.n 0x1a0b248a247c27 (.n 0x1a0b2481847c27 (.n 0x1a0b2481408c27 (.n 0x1a0b2479bc7c1c .e .e) .e) (.n 0x1a0b2489fc7c32 (.n 0x1a0b2489f87c32 .e .e) .e)) (.n 0x1a0b249a2c7c27 (.n 0x1a0b24922cf83e (.n 0x1a0b248a2c7c27 .e .e) .e) (.n 0x1a0b24a22cf83e .e .e)))))

private def dead_5_c5 : BST :=
  (.n 0x1a0b24da4c4e12 (.n 0x1a0b24d22c721c (.n 0x1a0b24d1fcec1c (.n 0x1a0b24d1fc641c (.n 0x1a0b24d1fc5c1c (.n 0x1a0b24d1f8641c .e .e) .e) (.n 0x1a0b24d1fcbc32 (.n 0x1a0b24d1fc720e .e .e) .e)) (.n 0x1a0b24d2244e1c (.n 0x1a0b24d21c4e1c (.n 0x1a0b24d208641c .e .e) .e) (.n 0x1a0b24d22c641c (.n 0x1a0b24d22c4e1c .e .e) .e))) (.n 0x1a0b24d248641c (.n 0x1a0b24d22cd61c (.n 0x1a0b24d22cc227 (.n 0x1a0b24d22cbc27 .e .e) .e) (.n 0x1a0b24d2444e12 (.n 0x1a0b24d22cde1c .e .e) .e)) (.n 0x1a0b24d9bc7a12 (.n 0x1a0b24d9848e12 (.n 0x1a0b24d2487212 .e .e) .e) (.n 0x1a0b24da444e12 .e .e)))) (.n 0x1a0b2529fc8839 (.n 0x1a0b2501fc4e1c (.n 0x1a0b24e9fc8439 (.n 0x1a0b24e22c4e1c (.n 0x1a0b24e1fc641c .e .e) .e) (.n 0x1a0b24f9847c27 (.n 0x1a0b24ea1c7c39 .e .e) .e)) (.n 0x1a0b25022cc227 (.n 0x1a0b25022c4e1c (.n 0x1a0b2501fcc227 .e .e) .e) (.n 0x1a0b2509fc8439 .e .e))) (.n 0x1a0b25326c3812 (.n 0x1a0b252a2cf83e (.n 0x1a0b252a2c7c39 (.n 0x1a0b2529fcf844 .e .e) .e) (.n 0x1a0b2532683812 (.n 0x1a0b2532447c12 .e .e) .e)) (.n 0x1a0b25426c3812 (.n 0x1a0b253a68641c (.n 0x1a0b2539787c32 .e .e) .e) (.n 0x1a0b2561f87c1c .e .e)))))

private def dead_5_c6 : BST :=
  (.n 0x1a0bb3f9f0c23e (.n 0x1a0ba3f9847c27 (.n 0x1a0b5459847c27 (.n 0x1a0b256a68641c (.n 0x1a0b256a684e1c (.n 0x1a0b2569787c32 .e .e) .e) (.n 0x1a0b4459847c27 (.n 0x1a0b3459847c27 .e .e) .e)) (.n 0x1a0b8459847c27 (.n 0x1a0b7459847c27 (.n 0x1a0b6459847c27 .e .e) .e) (.n 0x1a0ba3f9407c39 (.n 0x1a0b9459847c27 .e .e) .e))) (.n 0x1a0bb3f9847c39 (.n 0x1a0bb3f9787c27 (.n 0x1a0bb3f0f84e1c (.n 0x1a0ba3f9bc7c1c .e .e) .e) (.n 0x1a0bb3f9847c32 (.n 0x1a0bb3f9847c27 .e .e) .e)) (.n 0x1a0bb3f9bcc23e (.n 0x1a0bb3f9bc7c1c (.n 0x1a0bb3f9ac7c1c .e .e) .e) (.n 0x1a0bb3f9f07c1c .e .e)))) (.n 0x1a0be3f9787c27 (.n 0x1a0be3f0f84e1c (.n 0x1a0bc3f9847c27 (.n 0x1a0bb4d1fc4e1c (.n 0x1a0bb459847c27 .e .e) .e) (.n 0x1a0bd3f9bc7c1c (.n 0x1a0bc3f9bc7c1c .e .e) .e)) (.n 0x1a0be3f9408439 (.n 0x1a0be3f9407c39 (.n 0x1a0be3f9307c39 .e .e) .e) (.n 0x1a0be3f9607c39 .e .e))) (.n 0x1a0be3f9bc7c1c (.n 0x1a0be3f9847c39 (.n 0x1a0be3f9847c32 (.n 0x1a0be3f9847c2e .e .e) .e) (.n 0x1a0be3f9ac7c1c (.n 0x1a0be3f9848427 .e .e) .e)) (.n 0x1a0be3f9d47c1c (.n 0x1a0be3f9bc841c (.n 0x1a0be3f9bc7c39 .e .e) .e) (.n 0x1a0be3f9f07c0e .e .e)))))

private def dead_5_c7 : BST :=
  (.n 0x1a0c13f9409225 (.n 0x1a0bf3f9f07c1c (.n 0x1a0be459407c39 (.n 0x1a0be439407c39 (.n 0x1a0be3f9f07c39 (.n 0x1a0be3f9f07c1c .e .e) .e) (.n 0x1a0be439bc7c1c (.n 0x1a0be439847c27 .e .e) .e)) (.n 0x1a0be4e9fc7c39 (.n 0x1a0be4d1fc4e1c (.n 0x1a0be459847c27 .e .e) .e) (.n 0x1a0bf3f9bc7c1c (.n 0x1a0bf3f9847c39 .e .e) .e))) (.n 0x1a0c13f0f8641c (.n 0x1a0c1260f87a27 (.n 0x1a0c03f9bc7c1c (.n 0x1a0c03f9407c39 .e .e) .e) (.n 0x1a0c13f0f84e1c (.n 0x1a0c12611c7c1c .e .e) .e)) (.n 0x1a0c13f9407c38 (.n 0x1a0c13f1bc7c1c (.n 0x1a0c13f0f8721c .e .e) .e) (.n 0x1a0c13f9408439 .e .e)))) (.n 0x1a0c13f9b07c1c (.n 0x1a0c13f9847c2e (.n 0x1a0c13f9787c32 (.n 0x1a0c13f9787c27 (.n 0x1a0c13f9607c39 .e .e) .e) (.n 0x1a0c13f97c7c27 (.n 0x1a0c13f9787c39 .e .e) .e)) (.n 0x1a0c13f9ac7c1c (.n 0x1a0c13f9848427 (.n 0x1a0c13f9847c3a .e .e) .e) (.n 0x1a0c13f9acbc3e .e .e))) (.n 0x1a0c13f9bc7c25 (.n 0x1a0c13f9bc7c1c (.n 0x1a0c13f9b87c1c (.n 0x1a0c13f9b47c1c .e .e) .e) (.n 0x1a0c13f9bc7c22 (.n 0x1a0c13f9bc7c1d .e .e) .e)) (.n 0x1a0c13f9bc821c (.n 0x1a0c13f9bc801c (.n 0x1a0c13f9bc7c3d .e .e) .e) (.n 0x1a0c13f9bc841c .e .e)))))

private def dead_5_c8 : BST :=
  (.n 0x1a0c1489fc7c27 (.n 0x1a0c1421bc7c1c (.n 0x1a0c13f9e87c1c (.n 0x1a0c13f9c87c1c (.n 0x1a0c13f9c07c1c (.n 0x1a0c13f9bcbc3e .e .e) .e) (.n 0x1a0c13f9d47c1c (.n 0x1a0c13f9cc7c1c .e .e) .e)) (.n 0x1a0c13f9f07c1c (.n 0x1a0c13f9f07c0e (.n 0x1a0c13f9e8bc3e .e .e) .e) (.n 0x1a0c1419bc7c1c (.n 0x1a0c13f9f08c3e .e .e) .e))) (.n 0x1a0c1459847c32 (.n 0x1a0c1439847c27 (.n 0x1a0c1439407c39 (.n 0x1a0c1429bc7c1c .e .e) .e) (.n 0x1a0c1459787c27 (.n 0x1a0c1439bc7c1c .e .e) .e)) (.n 0x1a0c1459f0c23e (.n 0x1a0c1459bcc23e (.n 0x1a0c1459847c39 .e .e) .e) (.n 0x1a0c1489f87c27 .e .e)))) (.n 0x1a0c14d1fcd61c (.n 0x1a0c14c9bc7c1c (.n 0x1a0c1491fcf83e (.n 0x1a0c1491ac7c1c (.n 0x1a0c1491307c39 .e .e) .e) (.n 0x1a0c14c940921c (.n 0x1a0c14b9bc7c1c .e .e) .e)) (.n 0x1a0c14d1fc641c (.n 0x1a0c14d1fc4e1c (.n 0x1a0c14d1f84e1c .e .e) .e) (.n 0x1a0c14d1fcbc27 (.n 0x1a0c14d1fc721c .e .e) .e))) (.n 0x1a0c14d9408e1c (.n 0x1a0c14d22c4e1c (.n 0x1a0c14d2084e1c (.n 0x1a0c14d1fcde1c .e .e) .e) (.n 0x1a0c14d9407a27 (.n 0x1a0c14d2484e1c .e .e) .e)) (.n 0x1a0c14da044e1c (.n 0x1a0c14d9f84e1c (.n 0x1a0c14d9bc761c .e .e) .e) (.n 0x1a0c14e1fc4e1c .e .e)))))

private def dead_5_c9 : BST :=
  (.n 0x1a0c93f9847c32 (.n 0x1a0c53f9407c39 (.n 0x1a0c23f9bc7c1c (.n 0x1a0c1539787c27 (.n 0x1a0c1531fc7c1c (.n 0x1a0c1531f87c1c .e .e) .e) (.n 0x1a0c1541fc7c1c (.n 0x1a0c153a684e1c .e .e) .e)) (.n 0x1a0c33f9bc7c1c (.n 0x1a0c33f9847c27 (.n 0x1a0c33f9407c39 .e .e) .e) (.n 0x1a0c43f9bc7c1c (.n 0x1a0c43f9847c27 .e .e) .e))) (.n 0x1a0c93f0f84e12 (.n 0x1a0c73f9407c39 (.n 0x1a0c63f9bc7c1c (.n 0x1a0c53f9bc7c1c .e .e) .e) (.n 0x1a0c83f9bc7c1c (.n 0x1a0c73f9bc7c1c .e .e) .e)) (.n 0x1a0c93f9407c32 (.n 0x1a0c93f9407c2e (.n 0x1a0c93f9307c32 .e .e) .e) (.n 0x1a0c93f9408427 .e .e)))) (.n 0x1a0c9459407c39 (.n 0x1a0c93f9f07c12 (.n 0x1a0c93f9bc7c12 (.n 0x1a0c93f9bc7c0e (.n 0x1a0c93f9ac7c12 .e .e) .e) (.n 0x1a0c93f9bc883e (.n 0x1a0c93f9bc7c32 .e .e) .e)) (.n 0x1a0c9459407c27 (.n 0x1a0c9459307c27 (.n 0x1a0c9439407c27 .e .e) .e) (.n 0x1a0c9459407c32 .e .e))) (.n 0x1a0c94e9fc8827 (.n 0x1a0c9459fcde3e (.n 0x1a0c9459bca03e (.n 0x1a0c9459847c27 .e .e) .e) (.n 0x1a0c94e9fc7c32 (.n 0x1a0c94d1fc4e12 .e .e) .e)) (.n 0x1a0c9609fcde3e (.n 0x1a0c95d9fcde3e (.n 0x1a0c94ea2c7c27 .e .e) .e) (.n 0x1a0ca3f9407c32 .e .e)))))

private def dead_5_c10 : BST :=
  (.n 0x1a0cb439847c27 (.n 0x1a0cb3f9bc7c19 (.n 0x1a0cb3f9408639 (.n 0x1a0cb3f0f87212 (.n 0x1a0cb3f0f8641c (.n 0x1a0ca459407c27 .e .e) .e) (.n 0x1a0cb3f9408439 (.n 0x1a0cb3f9407c36 .e .e) .e)) (.n 0x1a0cb3f9847c30 (.n 0x1a0cb3f9847c2e (.n 0x1a0cb3f9787c32 .e .e) .e) (.n 0x1a0cb3f9848627 (.n 0x1a0cb3f9848427 .e .e) .e))) (.n 0x1a0cb3f9f07c11 (.n 0x1a0cb3f9e87c12 (.n 0x1a0cb3f9bc861c (.n 0x1a0cb3f9bc841c .e .e) .e) (.n 0x1a0cb3f9f07c0f (.n 0x1a0cb3f9f07c0e .e .e) .e)) (.n 0x1a0cb3f9f0883e (.n 0x1a0cb3f9f07c32 (.n 0x1a0cb3f9f07c12 .e .e) .e) (.n 0x1a0cb439407c39 .e .e)))) (.n 0x1a0cb459f0a03e (.n 0x1a0cb459307c39 (.n 0x1a0cb451407c39 (.n 0x1a0cb441407c39 (.n 0x1a0cb439bc7c1c .e .e) .e) (.n 0x1a0cb451bc7c1c (.n 0x1a0cb451847c27 .e .e) .e)) (.n 0x1a0cb459847c39 (.n 0x1a0cb459847c32 (.n 0x1a0cb459787c27 .e .e) .e) (.n 0x1a0cb459bcc23e .e .e))) (.n 0x1a0cb4922cde3e (.n 0x1a0cb479407c27 (.n 0x1a0cb459fcf83e (.n 0x1a0cb459f0c23e .e .e) .e) (.n 0x1a0cb491ac7c12 (.n 0x1a0cb491307c32 .e .e) .e)) (.n 0x1a0cb4d22c4e1c (.n 0x1a0cb4d1fc7212 (.n 0x1a0cb4d1fc641c .e .e) .e) (.n 0x1a0cb4d2484e12 .e .e)))))

private def dead_5_c11 : BST :=
  (.n 0x1aeb23f9607c39 (.n 0x1a8d03f9847c27 (.n 0x1a2b2459847c27 (.n 0x1a0cc459847c27 (.n 0x1a0cc3f9847c32 (.n 0x1a0cb4ea2c7c39 .e .e) .e) (.n 0x1a0ce459847c27 (.n 0x1a0cd459847c27 .e .e) .e)) (.n 0x1a6b2459408c27 (.n 0x1a6b23f9408c32 (.n 0x1a4c9459407c27 .e .e) .e) (.n 0x1a6c13f9bc7c1c (.n 0x1a6b2459847c27 .e .e) .e))) (.n 0x1aeb23f0f84e1c (.n 0x1aeae3f9407c39 (.n 0x1aad03f9bc7c1c (.n 0x1a8d03f9bc7c1c .e .e) .e) (.n 0x1aeae3f9bc7c1c (.n 0x1aeae3f9847c27 .e .e) .e)) (.n 0x1aeb23f9407c3a (.n 0x1aeb23f9407c39 (.n 0x1aeb23f9307c39 .e .e) .e) (.n 0x1aeb23f9408439 .e .e)))) (.n 0x1aeb23f9bc841c (.n 0x1aeb23f9848427 (.n 0x1aeb23f9847c2e (.n 0x1aeb23f9847c27 (.n 0x1aeb23f9787c27 .e .e) .e) (.n 0x1aeb23f9847c39 (.n 0x1aeb23f9847c32 .e .e) .e)) (.n 0x1aeb23f9bc7c1f (.n 0x1aeb23f9bc7c1c (.n 0x1aeb23f9ac7c1c .e .e) .e) (.n 0x1aeb23f9bc7c39 .e .e))) (.n 0x1aeb23f9f07c1c (.n 0x1aeb23f9f07c01 (.n 0x1aeb23f9d47c1c (.n 0x1aeb23f9bcc23e .e .e) .e) (.n 0x1aeb23f9f07c12 (.n 0x1aeb23f9f07c0e .e .e) .e)) (.n 0x1aeb23f9f0a03e (.n 0x1aeb23f9f07c39 (.n 0x1aeb23f9f07c27 .e .e) .e) (.n 0x1aeb23f9f0c23e .e .e)))))

private def dead_5_c12 : BST :=
  (.n 0x1b2cd3f9bc7c1c (.n 0x1aec13f9847c27 (.n 0x1aeb24d1fc4e1c (.n 0x1aeb2439bc7c1c (.n 0x1aeb2439847c27 (.n 0x1aeb2439407c39 .e .e) .e) (.n 0x1aeb2459847c27 (.n 0x1aeb2459407c39 .e .e) .e)) (.n 0x1aebe3f9847c27 (.n 0x1aebe3f9407c39 (.n 0x1aeb24e9fc7c39 .e .e) .e) (.n 0x1aec13f9407c39 (.n 0x1aebe3f9bc7c1c .e .e) .e))) (.n 0x1aed0591fcf83e (.n 0x1aecb3f9407c39 (.n 0x1aec93f9407c27 (.n 0x1aec13f9bc7c1c .e .e) .e) (.n 0x1aecb3f9bc7c1c (.n 0x1aecb3f9847c27 .e .e) .e)) (.n 0x1b0b23f9bc7c1c (.n 0x1b0b23f9847c27 (.n 0x1b0b23f9407c39 .e .e) .e) (.n 0x1b2cd3f9847c27 .e .e)))) (.n 0x1b8cb3f9407c27 (.n 0x1b6d93f9407c27 (.n 0x1b6d03f9407c32 (.n 0x1b2d0659fcf83e (.n 0x1b2d0649fcde3e .e .e) .e) (.n 0x1b6d0459407c27 (.n 0x1b6d03f9bc7c12 .e .e) .e)) (.n 0x1b8b23f9847c27 (.n 0x1b8b23f9408c27 (.n 0x1b8b23f9407c39 .e .e) .e) (.n 0x1b8b23f9bc7c1c .e .e))) (.n 0x1bab83f9407c32 (.n 0x1bab23f9408232 (.n 0x1bab23f9407c35 (.n 0x1bab23f9407c34 .e .e) .e) (.n 0x1bab73f9407c32 (.n 0x1bab23f9408a27 .e .e) .e)) (.n 0x1bac33f9407c27 (.n 0x1bac13f9408227 (.n 0x1bac13f9407c2c .e .e) .e) (.n 0x1bac43f9407c27 .e .e)))))

private def dead_5_c13 : BST :=
  (.n 0x1c0d04e9fc881c (.n 0x1c0d03f984883e (.n 0x1bed03f9bc7c1c (.n 0x1bad9591fcf83e (.n 0x1bad0609fcf83e (.n 0x1bac63f9407c27 .e .e) .e) (.n 0x1bcd0459847c27 (.n 0x1bad9659fcde3e .e .e) .e)) (.n 0x1c0d03f9787c12 (.n 0x1c0d03f940841c (.n 0x1c0d03f0f83812 .e .e) .e) (.n 0x1c0d03f9847c12 (.n 0x1c0d03f9847c0e .e .e) .e))) (.n 0x1c0d0459847c1c (.n 0x1c0d0459407c1c (.n 0x1c0d0459307c1c (.n 0x1c0d0439407c1c .e .e) .e) (.n 0x1c0d0459847c12 (.n 0x1c0d0459847c01 .e .e) .e)) (.n 0x1c0d0459fcc23e (.n 0x1c0d045984a03e (.n 0x1c0d0459847c27 .e .e) .e) (.n 0x1c0d04d1fc3812 .e .e)))) (.n 0x1c4d03f9847c12 (.n 0x1c0d2459407c1c (.n 0x1c0d05922cc23e (.n 0x1c0d05722cc23e (.n 0x1c0d04ea2c7c1c .e .e) .e) (.n 0x1c0d064a2ca03e (.n 0x1c0d05d9fcc23e .e .e) .e)) (.n 0x1c2d03f9847c12 (.n 0x1c0d9681fcc23e (.n 0x1c0d73f9407c1c .e .e) .e) (.n 0x1c2d0459407c1c .e .e))) (.n 0x1c6d03f9847c24 (.n 0x1c6d03f0f8641c (.n 0x1c4d9681fcc23e (.n 0x1c4d0459407c1c .e .e) .e) (.n 0x1c6d03f9787c32 (.n 0x1c6d03f9408439 .e .e) .e)) (.n 0x1c6d03f9bc841c (.n 0x1c6d03f9a47c12 (.n 0x1c6d03f9848427 .e .e) .e) (.n 0x1c6d03f9f07c0e .e .e)))))

private def dead_5_c14 : BST :=
  (.n 0x1c8d03f9847c12 (.n 0x1c6d04d1fc641c (.n 0x1c6d0459847c32 (.n 0x1c6d0459407c25 (.n 0x1c6d0439bc7c1c (.n 0x1c6d0439847c27 .e .e) .e) (.n 0x1c6d0459847c23 (.n 0x1c6d0459787c27 .e .e) .e)) (.n 0x1c6d0459bcc23e (.n 0x1c6d0459a07c1c (.n 0x1c6d0459847c39 .e .e) .e) (.n 0x1c6d04c9847c12 (.n 0x1c6d0459f0c23e .e .e) .e))) (.n 0x1c6d0569307c1c (.n 0x1c6d0539787c12 (.n 0x1c6d04f9407c1c (.n 0x1c6d04d22c4e1c .e .e) .e) (.n 0x1c6d053a683812 (.n 0x1c6d053a2cc23e .e .e) .e)) (.n 0x1c6d73f9847c27 (.n 0x1c6d73f9407c39 (.n 0x1c6d056a2cc23e .e .e) .e) (.n 0x1c6d73f9bc7c1c .e .e)))) (.n 0x1ccce459407c1c (.n 0x1cae33f9847c12 (.n 0x1cab2459847c27 (.n 0x1c8dd3f9407c12 (.n 0x1c8d0459407c1c .e .e) .e) (.n 0x1cac13f9bc7c1c (.n 0x1cac13f940921c .e .e) .e)) (.n 0x1ccb245940901c (.n 0x1ccb2459407c22 (.n 0x1cae3459407c1c .e .e) .e) (.n 0x1cccd459407c1c .e .e))) (.n 0x1d0d03f9847c12 (.n 0x1ced03f9407c1c (.n 0x1cce36822cc23e (.n 0x1ccdb3f9407c12 .e .e) .e) (.n 0x1d0d03f9407c1c (.n 0x1d0d03f9307c1c .e .e) .e)) (.n 0x1d0d0459407c1c (.n 0x1d0d03f9bc7c1c (.n 0x1d0d03f9847c1c .e .e) .e) (.n 0x1d0d04e9fc7c1c .e .e)))))

private def dead_5_c15 : BST :=
  (.n 0x1dad03f9407c1c (.n 0x1d6d03f9bc7c1c (.n 0x1d6d03f0f8641c (.n 0x1d4d03f9bc7c1c (.n 0x1d2d03f9407c1c (.n 0x1d0d0649fca03e .e .e) .e) (.n 0x1d6d03f0f84e1c (.n 0x1d4d03f9d47c1c .e .e) .e)) (.n 0x1d6d03f9787c32 (.n 0x1d6d03f9787c27 (.n 0x1d6d03f9407c25 .e .e) .e) (.n 0x1d6d03f9ac7c1c (.n 0x1d6d03f9a07c1c .e .e) .e))) (.n 0x1d6d04d1fc641c (.n 0x1d6d0459847c32 (.n 0x1d6d0459847c27 (.n 0x1d6d03f9f07c1c .e .e) .e) (.n 0x1d6d04d1fc4e1c (.n 0x1d6d04c9407c1c .e .e) .e)) (.n 0x1d6e53f9407c1c (.n 0x1d6d0569307c1c (.n 0x1d6d0539307c1c .e .e) .e) (.n 0x1d8d03f9407c1c .e .e)))) (.n 0x1e0d73f9407c39 (.n 0x1e0d03f9408439 (.n 0x1ded03f9847c12 (.n 0x1ded03f9407c0e (.n 0x1dccd3f9407c1c .e .e) .e) (.n 0x1ded064a2ca03e (.n 0x1ded0459407c1c .e .e) .e)) (.n 0x1e0d0459847c27 (.n 0x1e0d0439407c39 (.n 0x1e0d03f9f07c0e .e .e) .e) (.n 0x1e0d0459847c39 .e .e))) (.n 0x1eec13f9bc7c1c (.n 0x1eeb2260f8641c (.n 0x1ead03f9bc7c1c (.n 0x1e6d0459847c27 .e .e) .e) (.n 0x1eec1260f84e1c (.n 0x1eeb2459847c27 .e .e) .e)) (.n 0x1f0d03f9405c1c (.n 0x1f0d03f930641c (.n 0x1f0d03f09c3812 .e .e) .e) (.n 0x1f0d03f940641c .e .e)))))

private def dead_5_c16 : BST :=
  (.n 0x1f0d0459844e1c (.n 0x1f0d03f9bc881c (.n 0x1f0d03f9847212 (.n 0x1f0d03f9844e12 (.n 0x1f0d03f9844e0e (.n 0x1f0d03f9784e12 .e .e) .e) (.n 0x1f0d03f984641c (.n 0x1f0d03f9846412 .e .e) .e)) (.n 0x1f0d03f9bc380e (.n 0x1f0d03f9ac3812 (.n 0x1f0d03f9848827 .e .e) .e) (.n 0x1f0d03f9bc641c (.n 0x1f0d03f9bc3812 .e .e) .e))) (.n 0x1f0d0459404e1c (.n 0x1f0d03f9f0c212 (.n 0x1f0d03f9f03812 (.n 0x1f0d03f9bcc212 .e .e) .e) (.n 0x1f0d0459304e1c (.n 0x1f0d0439404e1c .e .e) .e)) (.n 0x1f0d0459844e01 (.n 0x1f0d045940721c (.n 0x1f0d045940641c .e .e) .e) (.n 0x1f0d0459844e12 .e .e)))) (.n 0x1f0d0609fcde1c (.n 0x1f0d04e9fc641c (.n 0x1f0d0459bca01c (.n 0x1f0d045984a027 (.n 0x1f0d0459847c27 .e .e) .e) (.n 0x1f0d0459fcde1c (.n 0x1f0d0459fcc227 .e .e) .e)) (.n 0x1f0d05922cc227 (.n 0x1f0d05722cc227 (.n 0x1f0d04ea2c4e1c .e .e) .e) (.n 0x1f0d05d9fcde1c (.n 0x1f0d05d9fcc227 .e .e) .e))) (.n 0x1f0d9681fcde1c (.n 0x1f0d064a2ca027 (.n 0x1f0d0649fcde12 (.n 0x1f0d0649fca032 .e .e) .e) (.n 0x1f0d9681fcc227 (.n 0x1f0d73f9404e1c .e .e) .e)) (.n 0x1f0e8681fca01c (.n 0x1f0e06822ca01c (.n 0x1f0e0681fcc212 .e .e) .e) (.n 0x1f2d03f940641c .e .e)))))

private def dead_5_c17 : BST :=
  (.n 0x1f6d03f9407210 (.n 0x1f6d03f1104e1c (.n 0x1f6d02611c3812 (.n 0x1f4d9681fcc227 (.n 0x1f4d03f9bc3812 (.n 0x1f4d03f9844e12 .e .e) .e) (.n 0x1f6d0260f44e12 (.n 0x1f4d9681fcde1c .e .e) .e)) (.n 0x1f6d03f0c84e1c (.n 0x1f6d03f09c3812 (.n 0x1f6d03f09c380e .e .e) .e) (.n 0x1f6d03f0f8641c (.n 0x1f6d03f0e43812 .e .e) .e))) (.n 0x1f6d03f9406425 (.n 0x1f6d03f9404e1b (.n 0x1f6d03f930720e (.n 0x1f6d03f9305c1c .e .e) .e) (.n 0x1f6d03f9405e1c (.n 0x1f6d03f9405c1c .e .e) .e)) (.n 0x1f6d03f9407012 (.n 0x1f6d03f9406c1c (.n 0x1f6d03f940681c .e .e) .e) (.n 0x1f6d03f940720e .e .e)))) (.n 0x1f6d03f9786427 (.n 0x1f6d03f9605c1c (.n 0x1f6d03f9407219 (.n 0x1f6d03f9407217 (.n 0x1f6d03f9407211 .e .e) .e) (.n 0x1f6d03f95c4e1c (.n 0x1f6d03f9408439 .e .e) .e)) (.n 0x1f6d03f9784e0e (.n 0x1f6d03f9607212 (.n 0x1f6d03f960720e .e .e) .e) (.n 0x1f6d03f9784e12 .e .e))) (.n 0x1f6d03f9844e19 (.n 0x1f6d03f9788827 (.n 0x1f6d03f9787c32 (.n 0x1f6d03f9787212 .e .e) .e) (.n 0x1f6d03f97c4e12 (.n 0x1f6d03f978b227 .e .e) .e)) (.n 0x1f6d03f9845c1c (.n 0x1f6d03f9845a12 (.n 0x1f6d03f9844e1a .e .e) .e) (.n 0x1f6d03f984720e .e .e)))))

private def dead_5_c18 : BST :=
  (.n 0x1f6d03f9f0641c (.n 0x1f6d03f9bc481c (.n 0x1f6d03f9ac3812 (.n 0x1f6d03f9848c32 (.n 0x1f6d03f9848839 (.n 0x1f6d03f9848427 .e .e) .e) (.n 0x1f6d03f9ac380e (.n 0x1f6d03f9a0641c .e .e) .e)) (.n 0x1f6d03f9acb21c (.n 0x1f6d03f9ac881c (.n 0x1f6d03f9ac641c .e .e) .e) (.n 0x1f6d03f9b03812 (.n 0x1f6d03f9acbc12 .e .e) .e))) (.n 0x1f6d03f9bcc244 (.n 0x1f6d03f9bc720e (.n 0x1f6d03f9bc5c1c (.n 0x1f6d03f9bc4a12 .e .e) .e) (.n 0x1f6d03f9bc961c (.n 0x1f6d03f9bc841c .e .e) .e)) (.n 0x1f6d03f9e83812 (.n 0x1f6d03f9d8d61c (.n 0x1f6d03f9d45c1c .e .e) .e) (.n 0x1f6d03f9e8bc12 .e .e)))) (.n 0x1f6d043940720e (.n 0x1f6d0429844e12 (.n 0x1f6d03f9f0881c (.n 0x1f6d03f9f07c0e (.n 0x1f6d03f9f0720e .e .e) .e) (.n 0x1f6d03f9f0c244 (.n 0x1f6d03f9f08c12 .e .e) .e)) (.n 0x1f6d0439405c1c (.n 0x1f6d0439404e1c (.n 0x1f6d0439304e1c .e .e) .e) (.n 0x1f6d0439407201 .e .e))) (.n 0x1f6d0439844e1c (.n 0x1f6d0439407227 (.n 0x1f6d043940721c (.n 0x1f6d0439407212 .e .e) .e) (.n 0x1f6d0439604e1c (.n 0x1f6d0439407c39 .e .e) .e)) (.n 0x1f6d0439bc7c1c (.n 0x1f6d0439bc4e1c (.n 0x1f6d0439847c27 .e .e) .e) (.n 0x1f6d0439fca039 .e .e)))))

private def dead_5_c19 : BST :=
  (.n 0x1f6d0491ac3812 (.n 0x1f6d0459f0c23e (.n 0x1f6d0459787c27 (.n 0x1f6d0459407a27 (.n 0x1f6d0449f84e1c (.n 0x1f6d044140721c .e .e) .e) (.n 0x1f6d0459408e1c (.n 0x1f6d0459408c39 .e .e) .e)) (.n 0x1f6d0459848c27 (.n 0x1f6d0459847c39 (.n 0x1f6d0459847c32 .e .e) .e) (.n 0x1f6d0459bcc23e (.n 0x1f6d0459849227 .e .e) .e))) (.n 0x1f6d0469404e1c (.n 0x1f6d0459fcc239 (.n 0x1f6d0459fcbc27 (.n 0x1f6d0459f84e1c .e .e) .e) (.n 0x1f6d045a044e1c (.n 0x1f6d0459fcd61c .e .e) .e)) (.n 0x1f6d0489fc4e12 (.n 0x1f6d0489f84e12 (.n 0x1f6d0479404e1c .e .e) .e) (.n 0x1f6d0491307212 .e .e)))) (.n 0x1f6d04e9fc720e (.n 0x1f6d04d22c4e1c (.n 0x1f6d04c940641c (.n 0x1f6d04922cc227 (.n 0x1f6d04922ca039 .e .e) .e) (.n 0x1f6d04d1fc641c (.n 0x1f6d04c9bc3812 .e .e) .e)) (.n 0x1f6d04e9f8641c (.n 0x1f6d04da2cde1c (.n 0x1f6d04da2cc227 .e .e) .e) (.n 0x1f6d04e9fc5c1c .e .e))) (.n 0x1f6d0519fcde1c (.n 0x1f6d04ea2c641c (.n 0x1f6d04ea244e1c (.n 0x1f6d04ea1c4e1c .e .e) .e) (.n 0x1f6d0519fcc227 (.n 0x1f6d04ea2c721c .e .e) .e)) (.n 0x1f6d052a2c4e1c (.n 0x1f6d0529fc7212 (.n 0x1f6d0529fc641c .e .e) .e) (.n 0x1f6d0531f83812 .e .e)))))

private def dead_5_c20 : BST :=
  (.n 0x1f6d73f9847c27 (.n 0x1f6d73f9304e1c (.n 0x1f6d05f1fca039 (.n 0x1f6d0559fc641c (.n 0x1f6d0539784e12 (.n 0x1f6d053930641c .e .e) .e) (.n 0x1f6d05921ca039 (.n 0x1f6d0569fcde1c .e .e) .e)) (.n 0x1f6d0609fcc239 (.n 0x1f6d0609fcbc27 (.n 0x1f6d0609f84e1c .e .e) .e) (.n 0x1f6d33f9844e12 (.n 0x1f6d0609fcd61c .e .e) .e))) (.n 0x1f6d73f940721c (.n 0x1f6d73f9407201 (.n 0x1f6d73f9405c1c (.n 0x1f6d73f9404e1c .e .e) .e) (.n 0x1f6d73f9407212 (.n 0x1f6d73f940720e .e .e) .e)) (.n 0x1f6d73f9604e1c (.n 0x1f6d73f9407c39 (.n 0x1f6d73f9407227 .e .e) .e) (.n 0x1f6d73f9844e1c .e .e)))) (.n 0x1f6dc3f9404e1c (.n 0x1f6d7681fca039 (.n 0x1f6d7439404e1c (.n 0x1f6d73f9bc7c1c (.n 0x1f6d73f9bc4e1c .e .e) .e) (.n 0x1f6d7591fca039 (.n 0x1f6d74e9fc4e1c .e .e) .e)) (.n 0x1f6d9681fcbc27 (.n 0x1f6d9681f84e1c (.n 0x1f6d83f9404e1c .e .e) .e) (.n 0x1f6d9681fcd61c (.n 0x1f6d9681fcc239 .e .e) .e))) (.n 0x1f6e53f940641c (.n 0x1f6dd3f9405812 (.n 0x1f6dd3f9404e18 (.n 0x1f6dd3f9404e17 .e .e) .e) (.n 0x1f6dd6c9fcc227 (.n 0x1f6dd6c9fca039 .e .e) .e)) (.n 0x1f6ee681fcde1c (.n 0x1f6e63f9404412 (.n 0x1f6e53f9bc3812 .e .e) .e) (.n 0x1f6f72609c3812 .e .e)))))

private def dead_5_c21 : BST :=
  (.n 0x200d03f9604e1c (.n 0x1fef8681fcde1c (.n 0x1fadd3f9404e12 (.n 0x1f8d03f9bc3812 (.n 0x1f8d03f9844e12 (.n 0x1f8d03f940641c .e .e) .e) (.n 0x1f8dd3f9404e12 (.n 0x1f8d0459404e1c .e .e) .e)) (.n 0x1fed03f9bc7c1c (.n 0x1fed03f9847c27 (.n 0x1fcd03f9404e1c .e .e) .e) (.n 0x1fef8681fcc227 (.n 0x1fed04e9fc4e1c .e .e) .e))) (.n 0x200d03f9407212 (.n 0x200d03f9405c1c (.n 0x200d03f9404e1c (.n 0x200d03f9304e1c .e .e) .e) (.n 0x200d03f940720e (.n 0x200d03f9407201 .e .e) .e)) (.n 0x200d03f9407c39 (.n 0x200d03f9407227 (.n 0x200d03f940721c .e .e) .e) (.n 0x200d03f9408439 .e .e)))) (.n 0x200d73f9404e1c (.n 0x200d0439404e1c (.n 0x200d03f9bc4e1c (.n 0x200d03f9848427 (.n 0x200d03f9844e1c .e .e) .e) (.n 0x200d03f9bc841c (.n 0x200d03f9bc7c1c .e .e) .e)) (.n 0x200d0591fca039 (.n 0x200d0509fc4e1c (.n 0x200d04e9fc4e1c .e .e) .e) (.n 0x200d05f1fca039 .e .e))) (.n 0x202d03f9847c39 (.n 0x202d03f9408c39 (.n 0x202d03f0f84e1c (.n 0x200fb681fca039 .e .e) .e) (.n 0x202d03f9847c32 (.n 0x202d03f9787c27 .e .e) .e)) (.n 0x202d03f9bc7c1c (.n 0x202d03f9ac7c1c (.n 0x202d03f9848c27 .e .e) .e) (.n 0x202d03f9bc8c1c .e .e)))))

private def dead_5_c22 : BST :=
  (.n 0x20901681fca039 (.n 0x202fb681fcd61c (.n 0x202d04e9fc721c (.n 0x202d04e9f84e1c (.n 0x202d04d1fc4e1c (.n 0x202d0459847c27 .e .e) .e) (.n 0x202d04e9fc641c (.n 0x202d04e9fc4e1c .e .e) .e)) (.n 0x202fb681f84e1c (.n 0x202d0529fc4e1c (.n 0x202d04ea2c4e1c .e .e) .e) (.n 0x202fb681fcc239 (.n 0x202fb681fcbc27 .e .e) .e))) (.n 0x208d03f9848827 (.n 0x208d03f9404e19 (.n 0x206d03f9404e1c (.n 0x204d03f9404e1c .e .e) .e) (.n 0x208d03f9847c32 (.n 0x208d03f9408839 .e .e) .e)) (.n 0x208d0459407c39 (.n 0x208d03f9f07c12 (.n 0x208d03f9bc881c .e .e) .e) (.n 0x208d0459847c27 .e .e)))) (.n 0x210e53f9403812 (.n 0x20ce63f9403812 (.n 0x20cd03f9bc3812 (.n 0x20cd03f9844e12 (.n 0x20cd03f940641c .e .e) .e) (.n 0x20cd93f9404e1c (.n 0x20cd0459404e1c .e .e) .e)) (.n 0x210d0459847c27 (.n 0x210d03f9404a12 (.n 0x20ee63f9403812 .e .e) .e) (.n 0x210d04c9403812 .e .e))) (.n 0x212ae4ea2c4e1c (.n 0x212ae3f9bc881c (.n 0x212ae3f9848827 (.n 0x212ae3f09c3812 .e .e) .e) (.n 0x212ae4e9fc641c (.n 0x212ae459847c27 .e .e) .e)) (.n 0x212bb4e9fc4e1c (.n 0x212bb3f9bc7c1c (.n 0x212bb3f9847c27 .e .e) .e) (.n 0x212c93f9407c32 .e .e)))))

private def dead_5_c23 : BST :=
  (.n 0x224d03f8f8720e (.n 0x212fb6822cc227 (.n 0x212d9591f84e1c (.n 0x212c94e9fc4e12 (.n 0x212c9459407c27 (.n 0x212c93f9bc7c12 .e .e) .e) (.n 0x212d0609f84e1c (.n 0x212d0591f8641c .e .e) .e)) (.n 0x212e0459407c1c (.n 0x212e03f9847c12 (.n 0x212e03f940881c .e .e) .e) (.n 0x212e83f9407c1c (.n 0x212e04e9fc3812 .e .e) .e))) (.n 0x218fb681fcde1c (.n 0x21301681fcde1c (.n 0x212fb6c9fcde1c (.n 0x212fb6c9fcc227 .e .e) .e) (.n 0x218fb681fcc227 (.n 0x216d03f9bc7c1c .e .e) .e)) (.n 0x224d03f8f85c1c (.n 0x21cd0458f84e1c (.n 0x21cd03f8f8641c .e .e) .e) (.n 0x224d03f8f8641c .e .e)))) (.n 0x224e06822c7c1c (.n 0x224d0459847c27 (.n 0x224d0458f84e1c (.n 0x224d0438f84e1c (.n 0x224d03f9084e1c .e .e) .e) (.n 0x224d0458f8721c (.n 0x224d0458f8641c .e .e) .e)) (.n 0x224d064a2c7c27 (.n 0x224d0649fc7c32 (.n 0x224d0459bc7c1c .e .e) .e) (.n 0x224d73f8f84e1c .e .e))) (.n 0x22509458f84e1c (.n 0x224f86822c4e1c (.n 0x224f8681fc641c (.n 0x224e8681fc7c1c .e .e) .e) (.n 0x225093f9104e1c (.n 0x225093f8f8641c .e .e) .e)) (.n 0x22ad03f8f8641c (.n 0x226d0458f84e1c (.n 0x226d03f8f8641c .e .e) .e) (.n 0x22cd03f8f85c1c .e .e)))))

private def dead_5_c24 : BST :=
  (.n 0x232d03f8f8621c (.n 0x22cd04d1fc641c (.n 0x22cd0459787c27 (.n 0x22cd03f9787c32 (.n 0x22cd03f9084e1c (.n 0x22cd03f8f8720e .e .e) .e) (.n 0x22cd0438f84e1c (.n 0x22cd03f9d87c1c .e .e) .e)) (.n 0x22cd0459bc7c1c (.n 0x22cd0459ac7c1c (.n 0x22cd0459847c27 .e .e) .e) (.n 0x22cd0490f87212 (.n 0x22cd0490f8641c .e .e) .e))) (.n 0x232d03f0f8641c (.n 0x22cd73f8f84e1c (.n 0x22cd0538f8641c (.n 0x22cd04d22c4e1c .e .e) .e) (.n 0x230d03f8f8641c (.n 0x22ed03f8f8641c .e .e) .e)) (.n 0x232d03f8f85e1c (.n 0x232d03f8f85c1c (.n 0x232d03f8f84e1b .e .e) .e) (.n 0x232d03f8f8601c .e .e)))) (.n 0x232d03f8f87210 (.n 0x232d03f8f8681c (.n 0x232d03f8f86422 (.n 0x232d03f8f8641e (.n 0x232d03f8f8641c .e .e) .e) (.n 0x232d03f8f8661c (.n 0x232d03f8f86425 .e .e) .e)) (.n 0x232d03f8f86e1c (.n 0x232d03f8f86c1c (.n 0x232d03f8f86a1c .e .e) .e) (.n 0x232d03f8f8720e (.n 0x232d03f8f87012 .e .e) .e))) (.n 0x232d03f8fc641c (.n 0x232d03f8f87219 (.n 0x232d03f8f87217 (.n 0x232d03f8f87211 .e .e) .e) (.n 0x232d03f8f87a32 (.n 0x232d03f8f8740e .e .e) .e)) (.n 0x232d03f9084e1f (.n 0x232d03f9084e1c (.n 0x232d03f904641c .e .e) .e) (.n 0x232d03f9085c1c .e .e)))))

private def dead_5_c25 : BST :=
  (.n 0x232d0400f8641c (.n 0x232d03f918640d (.n 0x232d03f9087c39 (.n 0x232d03f9087212 (.n 0x232d03f908720e (.n 0x232d03f9087201 .e .e) .e) (.n 0x232d03f9087227 (.n 0x232d03f908721c .e .e) .e)) (.n 0x232d03f9184e19 (.n 0x232d03f9144e1c (.n 0x232d03f90c4e1c .e .e) .e) (.n 0x232d03f9185a12 (.n 0x232d03f9184e1a .e .e) .e))) (.n 0x232d03f9787c32 (.n 0x232d03f9244a12 (.n 0x232d03f920641c (.n 0x232d03f9188839 .e .e) .e) (.n 0x232d03f9408439 (.n 0x232d03f9287c1c .e .e) .e)) (.n 0x232d03f9d87c1c (.n 0x232d03f9bc841c (.n 0x232d03f9848427 .e .e) .e) (.n 0x232d03f9f07c0e .e .e)))) (.n 0x232d0438f87227 (.n 0x232d0438f8641c (.n 0x232d0429184e12 (.n 0x232d0428f8641c (.n 0x232d0420f8641c .e .e) .e) (.n 0x232d0438f85c1c (.n 0x232d0438f84e1c .e .e) .e)) (.n 0x232d0438f87212 (.n 0x232d0438f8720e (.n 0x232d0438f87201 .e .e) .e) (.n 0x232d0438f8721c .e .e))) (.n 0x232d0440f84e1c (.n 0x232d0439847c27 (.n 0x232d0439407c39 (.n 0x232d0439084e1c .e .e) .e) (.n 0x232d0439fc7c39 (.n 0x232d0439bc7c1c .e .e) .e)) (.n 0x232d0459847c32 (.n 0x232d0459787c27 (.n 0x232d0440f8721c .e .e) .e) (.n 0x232d0459847c39 .e .e)))))

private def dead_5_c26 : BST :=
  (.n 0x232d73f8f8720e (.n 0x232d0591fc8439 (.n 0x232d04922c7c39 (.n 0x232d0459f0c23e (.n 0x232d0459f07c1c (.n 0x232d0459bcc23e .e .e) .e) (.n 0x232d0478f84e1c (.n 0x232d0468f84e1c .e .e) .e)) (.n 0x232d04c9243812 (.n 0x232d04c8f8641c (.n 0x232d04b8f8641c .e .e) .e) (.n 0x232d04d22c4e1c (.n 0x232d04d1fc641c .e .e) .e))) (.n 0x232d73f8f84e1c (.n 0x232d0649fc7c32 (.n 0x232d05f1fc7c39 (.n 0x232d05921c7c39 .e .e) .e) (.n 0x232d33f9184e12 (.n 0x232d33f8f8641c .e .e) .e)) (.n 0x232d73f8f8641c (.n 0x232d73f8f85c1c (.n 0x232d73f8f84e1f .e .e) .e) (.n 0x232d73f8f87201 .e .e)))) (.n 0x232d83f8f84e1c (.n 0x232d73f9847c27 (.n 0x232d73f8f87227 (.n 0x232d73f8f8721c (.n 0x232d73f8f87212 .e .e) .e) (.n 0x232d73f9407c39 (.n 0x232d73f9084e1c .e .e) .e)) (.n 0x232d7591fc7c39 (.n 0x232d7438f84e1c (.n 0x232d73f9bc7c1c .e .e) .e) (.n 0x232d7681fc7c39 .e .e))) (.n 0x232f73f8f8641c (.n 0x232e53f8f8641c (.n 0x232dd6c9fc7c39 (.n 0x232dc3f8f84e1c .e .e) .e) (.n 0x232e8681fc7c1c (.n 0x232e53f9243812 .e .e) .e)) (.n 0x232fb681fc720e (.n 0x232fb681fc5c1c (.n 0x232f8681fc641c .e .e) .e) (.n 0x232fb6821c4e1c .e .e)))))

private def dead_5_c27 : BST :=
  (.n 0x250d03f8f84e12 (.n 0x246d03f8f87212 (.n 0x23ed03f8f8641c (.n 0x238d03f8f8641c (.n 0x234d03f8f8641c (.n 0x23300681fc4e1c .e .e) .e) (.n 0x23cd03f8f8641c (.n 0x238d0458f84e1c .e .e) .e)) (.n 0x246d03f8f85c1c (.n 0x244d0459847c27 (.n 0x244d03f8f84e1c .e .e) .e) (.n 0x246d03f8f8720e (.n 0x246d03f8f8641c .e .e) .e))) (.n 0x248d03f9787c27 (.n 0x246d05f1fc7c39 (.n 0x246d0438f84e1c (.n 0x246d03f9084e1c .e .e) .e) (.n 0x24700681fc4e1c (.n 0x246d73f8f84e1c .e .e) .e)) (.n 0x248d04d1fc4e1c (.n 0x248d03f9bc7c1c (.n 0x248d03f9ac7c1c .e .e) .e) (.n 0x24ad0459847c27 .e .e)))) (.n 0x254d0458f84e1c (.n 0x254d03f9107c27 (.n 0x254d03f8f86412 (.n 0x254d03f8f84e12 (.n 0x254d03f8f84e0e .e .e) .e) (.n 0x254d03f8f87212 (.n 0x254d03f8f8641c .e .e) .e)) (.n 0x254d0458f84e01 (.n 0x254d03f9f07c12 (.n 0x254d03f9bc7c12 .e .e) .e) (.n 0x254d0458f84e12 .e .e))) (.n 0x254d05d9fc7c27 (.n 0x254d0459fc7c27 (.n 0x254d0459847c27 (.n 0x254d0459407c27 .e .e) .e) (.n 0x254d05922c7c27 (.n 0x254d05722c7c27 .e .e) .e)) (.n 0x254d9681fc7c27 (.n 0x254d064a2c7c27 (.n 0x254d0649fc7c32 .e .e) .e) (.n 0x254e0681fc7c12 .e .e)))))

private def dead_5_c28 : BST :=
  (.n 0x258d03f9f07c0f (.n 0x258d03f8f8641c (.n 0x256d03f9787c32 (.n 0x255126822c7c27 (.n 0x255093f8f84e12 (.n 0x254f8681fc4e12 .e .e) .e) (.n 0x256d03f8f87212 (.n 0x256d03f8f8641c .e .e) .e)) (.n 0x258d03f8f84e19 (.n 0x256d0459787c27 (.n 0x256d03f9e87c12 .e .e) .e) (.n 0x258d03f8f8601c (.n 0x258d03f8f85c1c .e .e) .e))) (.n 0x258d03f90c4e1c (.n 0x258d03f8f87211 (.n 0x258d03f8f8720f (.n 0x258d03f8f8720e .e .e) .e) (.n 0x258d03f9084e1c (.n 0x258d03f8f87212 .e .e) .e)) (.n 0x258d03f9848627 (.n 0x258d03f9848427 (.n 0x258d03f9107c39 .e .e) .e) (.n 0x258d03f9f07c0e .e .e)))) (.n 0x258d0459bc7c1c (.n 0x258d0451847c27 (.n 0x258d03f9f0883e (.n 0x258d03f9f07c12 (.n 0x258d03f9f07c11 .e .e) .e) (.n 0x258d0439847c27 (.n 0x258d0438f84e1c .e .e) .e)) (.n 0x258d0459847c32 (.n 0x258d0459847c27 (.n 0x258d0459407c39 .e .e) .e) (.n 0x258d0459847c39 .e .e))) (.n 0x258d0459f0a03e (.n 0x258d0459f07c12 (.n 0x258d0459f07c01 (.n 0x258d0459bcc23e .e .e) .e) (.n 0x258d0459f07c27 (.n 0x258d0459f07c1c .e .e) .e)) (.n 0x258d0459fcf83e (.n 0x258d0459fc7c39 (.n 0x258d0459f0c23e .e .e) .e) (.n 0x258d0491fc7c32 .e .e)))))

private def dead_5_c29 : BST :=
  (.n 0x264b24d22c4e1c (.n 0x25ed03f8f8641c (.n 0x258d9681fc7c39 (.n 0x258d0609fc7c39 (.n 0x258d05922cf83e (.n 0x258d04a22c7c27 .e .e) .e) (.n 0x258d73f9847c27 (.n 0x258d73f8f84e1c .e .e) .e)) (.n 0x258dd6c9fc7c27 (.n 0x258dd681fc7c32 (.n 0x258d9681fcf83e .e .e) .e) (.n 0x25ad0459847c27 (.n 0x258fb681fc7212 .e .e) .e))) (.n 0x264b2459787c27 (.n 0x262d03f8f8641c (.n 0x25ed93f8f84e1c (.n 0x25ed0458f84e1c .e .e) .e) (.n 0x264b23f9d87c1c (.n 0x264b23f9787c32 .e .e) .e)) (.n 0x264b2459bc7c1c (.n 0x264b2459ac7c1c (.n 0x264b2459847c27 .e .e) .e) (.n 0x264b24d1fc641c .e .e)))) (.n 0x26519458f84e1c (.n 0x264fb3f9784e12 (.n 0x264c13f9bc7c1c (.n 0x264c13f9ac7c1c (.n 0x264c13f9787c27 .e .e) .e) (.n 0x264fb3f9644e1c (.n 0x264c14d1fc4e1c .e .e) .e)) (.n 0x26516458f84e1c (.n 0x265163f8f8641c (.n 0x264fb3f9ac3812 .e .e) .e) (.n 0x265193f8f8641c .e .e))) (.n 0x270d9591fcf83e (.n 0x26ab2459847c27 (.n 0x26ab23f9847c27 (.n 0x265243f8f84e1c .e .e) .e) (.n 0x270d05922cf83e (.n 0x26ed03f8f84e12 .e .e) .e)) (.n 0x272d03f8f8641c (.n 0x2712c6c9fc7c27 (.n 0x2712c6822c7c27 .e .e) .e) (.n 0x274d03f8f83812 .e .e)))))

private def dead_5_c30 : BST :=
  (.n 0x280d03f8f8641c (.n 0x278f8681fc3812 (.n 0x278d0459fc7c1c (.n 0x278d03f9107c1c (.n 0x278d03f8f8641c (.n 0x278d03f8f83812 .e .e) .e) (.n 0x278d0459407c1c (.n 0x278d03f9847c12 .e .e) .e)) (.n 0x278d0649fc7c12 (.n 0x278d0609fc7c1c (.n 0x278d05d9fc7c1c .e .e) .e) (.n 0x278e8681fc7c1c (.n 0x278d9681fc7c1c .e .e) .e))) (.n 0x27ed03f8f8641c (.n 0x2792a681fc7c12 (.n 0x279126822c7c1c (.n 0x279093f8f83812 .e .e) .e) (.n 0x27cd9681fc7c1c (.n 0x27cd03f8f83812 .e .e) .e)) (.n 0x280d03f8f84a12 (.n 0x280d03f8f8481c (.n 0x27ed03f9d87c1c .e .e) .e) (.n 0x280d03f8f85c1c .e .e)))) (.n 0x280d73f8f84e1c (.n 0x280d0439bc7c1c (.n 0x280d03f9bc841c (.n 0x280d03f9084e1c (.n 0x280d03f8f8720e .e .e) .e) (.n 0x280d0438f84e1c (.n 0x280d03f9f07c0e .e .e) .e)) (.n 0x280d04c8f83812 (.n 0x280d0459bcc23e (.n 0x280d0459847c27 .e .e) .e) (.n 0x280d0569fc7c1c .e .e))) (.n 0x28ed03f9ac7c1c (.n 0x280ee681fc7c1c (.n 0x280e53f8f83812 (.n 0x280d73f9bc7c1c .e .e) .e) (.n 0x28cd03f8f85c1c (.n 0x284d03f8f83812 .e .e) .e)) (.n 0x296d0649fc7c12 (.n 0x296d03f9847c12 (.n 0x296d03f8f83812 .e .e) .e) (.n 0x2972a681fc7c12 .e .e)))))

private def dead_5_c31 : BST :=
  (.n 0x2a0d0488f84e12 (.n 0x29ce0681847c12 (.n 0x29afb6809c3812 (.n 0x298d0459847c27 (.n 0x298d03f9f07c0e (.n 0x298d03f8f8720e .e .e) .e) (.n 0x29ad01f09c3812 (.n 0x298d0459f0c23e .e .e) .e)) (.n 0x29cd0609bc7c1c (.n 0x29cd05d9bc7c1c (.n 0x29cd05d9847c27 .e .e) .e) (.n 0x29cd0649bc7c12 (.n 0x29cd0649407c32 .e .e) .e))) (.n 0x29d19680f8641c (.n 0x29cf8681844e12 (.n 0x29cf868140641c (.n 0x29ce8681407c1c .e .e) .e) (.n 0x29d12680f8641c (.n 0x29cf8681bc3812 .e .e) .e)) (.n 0x2a0d03f0f8641c (.n 0x29d3c680f83812 (.n 0x29d2a680f84e12 .e .e) .e) (.n 0x2a0d03f8f8641c .e .e)))) (.n 0x2aad03f0f84e1c (.n 0x2a8d0649407c27 (.n 0x2a8d0571847c27 (.n 0x2a2d03f8f8641c (.n 0x2a0d0530f83812 .e .e) .e) (.n 0x2a8d05d9847c27 (.n 0x2a8d0591847c27 .e .e) .e)) (.n 0x2a8f8681404e1c (.n 0x2a8e8681407c1c (.n 0x2a8e0681407c1c .e .e) .e) (.n 0x2a912680f84e1c .e .e))) (.n 0x2b2b2488f84e12 (.n 0x2b2b2378f83812 (.n 0x2b2b2308f84e12 (.n 0x2b2b2280f8641c .e .e) .e) (.n 0x2b2b2448f84e1c (.n 0x2b2b23f0f8641c .e .e) .e)) (.n 0x2b2b24e9104e1c (.n 0x2b2b24e8f8641c (.n 0x2b2b24d09c3812 .e .e) .e) (.n 0x2b2b2530f83812 .e .e)))))

private def dead_5_c32 : BST :=
  (.n 0x2b4ae3e1847c12 (.n 0x2b4ae308f84e0e (.n 0x2b3191f09c3812 (.n 0x2b2fb2809c3812 (.n 0x2b2c14e8f84e1c (.n 0x2b2c13f0f84e1c .e .e) .e) (.n 0x2b2fb4e89c3812 (.n 0x2b2fb3f09c3812 .e .e) .e)) (.n 0x2b4ae280f8720e (.n 0x2b4ae280f85c1c (.n 0x2b3501f09c3812 .e .e) .e) (.n 0x2b4ae2f0f84e12 (.n 0x2b4ae281084e1c .e .e) .e))) (.n 0x2b4ae378f83812 (.n 0x2b4ae309107c27 (.n 0x2b4ae308f87212 (.n 0x2b4ae308f84e12 .e .e) .e) (.n 0x2b4ae378f8380e (.n 0x2b4ae358f83812 .e .e) .e)) (.n 0x2b4ae379847c12 (.n 0x2b4ae379107c1c (.n 0x2b4ae378f8641c .e .e) .e) (.n 0x2b4ae3e0f83812 .e .e)))) (.n 0x2b4b2260f8720e (.n 0x2b4af378f83812 (.n 0x2b4ae4d09c3812 (.n 0x2b4ae459bc7c1c (.n 0x2b4ae459847c27 .e .e) .e) (.n 0x2b4af308f84e12 (.n 0x2b4ae4e9104e1c .e .e) .e)) (.n 0x2b4b1308f84e12 (.n 0x2b4b0378f83812 (.n 0x2b4b0308f84e12 .e .e) .e) (.n 0x2b4b2260f85c1c (.n 0x2b4b1378f83812 .e .e) .e))) (.n 0x2b4b2280f8681c (.n 0x2b4b2280f85c1c (.n 0x2b4b2280f84e1b (.n 0x2b4b2261084e1c .e .e) .e) (.n 0x2b4b2280f86422 (.n 0x2b4b2280f8601c .e .e) .e)) (.n 0x2b4b2280f8720e (.n 0x2b4b2280f87012 (.n 0x2b4b2280f86c1c .e .e) .e) (.n 0x2b4b2280f87210 .e .e)))))

private def dead_5_c33 : BST :=
  (.n 0x2b4b22c1084e1c (.n 0x2b4b2281144e1c (.n 0x2b4b228108720e (.n 0x2b4b2281084e1c (.n 0x2b4b2280f87219 (.n 0x2b4b2280f87217 .e .e) .e) (.n 0x2b4b2281087201 (.n 0x2b4b2281085c1c .e .e) .e)) (.n 0x2b4b2281087227 (.n 0x2b4b228108721c (.n 0x2b4b2281087212 .e .e) .e) (.n 0x2b4b22810c4e1c (.n 0x2b4b2281087c39 .e .e) .e))) (.n 0x2b4b2281244a12 (.n 0x2b4b2281185a12 (.n 0x2b4b2281184e1a (.n 0x2b4b2281184e19 .e .e) .e) (.n 0x2b4b228120641c (.n 0x2b4b2281188839 .e .e) .e)) (.n 0x2b4b22c0f8720e (.n 0x2b4b22c0f85c1c (.n 0x2b4b22b8f84e1c .e .e) .e) (.n 0x2b4b22c0f87212 .e .e)))) (.n 0x2b4b2308f84e0e (.n 0x2b4b22f1107c27 (.n 0x2b4b22f0f84e12 (.n 0x2b4b22f0f84e0e (.n 0x2b4b22d8f84e1c .e .e) .e) (.n 0x2b4b22f0f87212 (.n 0x2b4b22f0f86427 .e .e) .e)) (.n 0x2b4b2300f84e12 (.n 0x2b4b22f8f84e12 (.n 0x2b4b22f1647c27 .e .e) .e) (.n 0x2b4b2308f84c12 .e .e))) (.n 0x2b4b2308f84e15 (.n 0x2b4b2308f84e11 (.n 0x2b4b2308f84e10 (.n 0x2b4b2308f84e0f .e .e) .e) (.n 0x2b4b2308f84e14 (.n 0x2b4b2308f84e12 .e .e) .e)) (.n 0x2b4b2308f84e19 (.n 0x2b4b2308f84e18 (.n 0x2b4b2308f84e17 .e .e) .e) (.n 0x2b4b2308f84e1a .e .e)))))

private def dead_5_c34 : BST :=
  (.n 0x2b4b2309204e12 (.n 0x2b4b2308f87827 (.n 0x2b4b2308f85a12 (.n 0x2b4b2308f85412 (.n 0x2b4b2308f85012 (.n 0x2b4b2308f84e24 .e .e) .e) (.n 0x2b4b2308f85812 (.n 0x2b4b2308f85612 .e .e) .e)) (.n 0x2b4b2308f85c1c (.n 0x2b4b2308f85c12 (.n 0x2b4b2308f85c0e .e .e) .e) (.n 0x2b4b2308f8720f (.n 0x2b4b2308f8720e .e .e) .e))) (.n 0x2b4b2309084e1c (.n 0x2b4b2309084e01 (.n 0x2b4b2309044e12 (.n 0x2b4b2309004e12 .e .e) .e) (.n 0x2b4b2309084e12 (.n 0x2b4b2309084e0e .e .e) .e)) (.n 0x2b4b2309188827 (.n 0x2b4b2309107c39 (.n 0x2b4b2309087c27 .e .e) .e) (.n 0x2b4b23091c7c12 .e .e)))) (.n 0x2b4b2350f83812 (.n 0x2b4b2318f8641c (.n 0x2b4b2309647c27 (.n 0x2b4b23095c7c27 (.n 0x2b4b2309408427 .e .e) .e) (.n 0x2b4b2309707c27 (.n 0x2b4b23096c7c27 .e .e) .e)) (.n 0x2b4b2338f84e12 (.n 0x2b4b2330f84e12 (.n 0x2b4b2320f8641c .e .e) .e) (.n 0x2b4b2348f84e12 .e .e))) (.n 0x2b4b2359787c12 (.n 0x2b4b2358f8641c (.n 0x2b4b2358f83812 (.n 0x2b4b2358f8380e .e .e) .e) (.n 0x2b4b2359647c1c (.n 0x2b4b2359107c1c .e .e) .e)) (.n 0x2b4b2368f83812 (.n 0x2b4b2360f83812 (.n 0x2b4b2359847c12 .e .e) .e) (.n 0x2b4b2370f83812 .e .e)))))

private def dead_5_c35 : BST :=
  (.n 0x2b4b2379003812 (.n 0x2b4b2378f8381a (.n 0x2b4b2378f83814 (.n 0x2b4b2378f83811 (.n 0x2b4b2378f83810 (.n 0x2b4b2378f8380f .e .e) .e) (.n 0x2b4b2378f83813 (.n 0x2b4b2378f83812 .e .e) .e)) (.n 0x2b4b2378f83817 (.n 0x2b4b2378f83816 (.n 0x2b4b2378f83815 .e .e) .e) (.n 0x2b4b2378f83819 (.n 0x2b4b2378f83818 .e .e) .e))) (.n 0x2b4b2378f84a12 (.n 0x2b4b2378f8421c (.n 0x2b4b2378f83c12 (.n 0x2b4b2378f83a12 .e .e) .e) (.n 0x2b4b2378f8481c (.n 0x2b4b2378f84412 .e .e) .e)) (.n 0x2b4b2378f8781c (.n 0x2b4b2378f8720e (.n 0x2b4b2378f85c1c .e .e) .e) (.n 0x2b4b2378f87a12 .e .e)))) (.n 0x2b4b2379647c1c (.n 0x2b4b2379087c1c (.n 0x2b4b237908380e (.n 0x2b4b2379083801 (.n 0x2b4b2379043812 .e .e) .e) (.n 0x2b4b2379084e1c (.n 0x2b4b2379083812 .e .e) .e)) (.n 0x2b4b23792c7c1c (.n 0x2b4b2379203812 (.n 0x2b4b237918881c .e .e) .e) (.n 0x2b4b237940841c .e .e))) (.n 0x2b4b2380f83812 (.n 0x2b4b237984883e (.n 0x2b4b2379847c0e (.n 0x2b4b2379787c12 .e .e) .e) (.n 0x2b4b2379987c12 (.n 0x2b4b2379947c1c .e .e) .e)) (.n 0x2b4b2390f83812 (.n 0x2b4b2389847c12 (.n 0x2b4b2388f83812 .e .e) .e) (.n 0x2b4b2398f83812 .e .e)))))

private def dead_5_c36 : BST :=
  (.n 0x2b4b23f9848427 (.n 0x2b4b23e0f8641c (.n 0x2b4b23e0f81c01 (.n 0x2b4b23b1ac7c1c (.n 0x2b4b23a8f85c1c (.n 0x2b4b23a8f83812 .e .e) .e) (.n 0x2b4b23d1787c12 (.n 0x2b4b23d0f83812 .e .e) .e)) (.n 0x2b4b23e0f8380f (.n 0x2b4b23e0f8380e (.n 0x2b4b23e0f8240e .e .e) .e) (.n 0x2b4b23e0f84e0e (.n 0x2b4b23e0f83812 .e .e) .e))) (.n 0x2b4b23e1847c0f (.n 0x2b4b23e1187c12 (.n 0x2b4b23e1107c1c (.n 0x2b4b23e0f8720e .e .e) .e) (.n 0x2b4b23e1847c0e (.n 0x2b4b23e1407c0e .e .e) .e)) (.n 0x2b4b23e1bc7c0e (.n 0x2b4b23e184883e (.n 0x2b4b23e1847c12 .e .e) .e) (.n 0x2b4b23f9408439 .e .e)))) (.n 0x2b4b2488f84e12 (.n 0x2b4b2459787c27 (.n 0x2b4b2439407c39 (.n 0x2b4b23f9f07c0e (.n 0x2b4b23f9bc841c .e .e) .e) (.n 0x2b4b2439bc7c1c (.n 0x2b4b2439847c27 .e .e) .e)) (.n 0x2b4b2459bcc23e (.n 0x2b4b2459ac7c1c (.n 0x2b4b2459847c39 .e .e) .e) (.n 0x2b4b2459f0c23e (.n 0x2b4b2459f07c1c .e .e) .e))) (.n 0x2b4b24d0c84e1c (.n 0x2b4b24a1f07c12 (.n 0x2b4b2498f84e12 (.n 0x2b4b2491f07c12 .e .e) .e) (.n 0x2b4b24d09c3812 (.n 0x2b4b24d09c380e .e .e) .e)) (.n 0x2b4b24d1644e1c (.n 0x2b4b24d1104e1c (.n 0x2b4b24d0e43812 .e .e) .e) (.n 0x2b4b24d1784e12 .e .e)))))

private def dead_5_c37 : BST :=
  (.n 0x2b4b2540f83812 (.n 0x2b4b24f1844e12 (.n 0x2b4b24e8f8720e (.n 0x2b4b24d22c4e1c (.n 0x2b4b24d1bc3812 (.n 0x2b4b24d1ac3812 .e .e) .e) (.n 0x2b4b24e8f85c1c (.n 0x2b4b24e09c3812 .e .e) .e)) (.n 0x2b4b24e9848827 (.n 0x2b4b24e910721c (.n 0x2b4b24e9084e1c .e .e) .e) (.n 0x2b4b24f09c3812 (.n 0x2b4b24e9bc881c .e .e) .e))) (.n 0x2b4b2528f87212 (.n 0x2b4b2519847c27 (.n 0x2b4b2512684e1c (.n 0x2b4b2509084e1c .e .e) .e) (.n 0x2b4b251a744e1c (.n 0x2b4b2519bc7c1c .e .e) .e)) (.n 0x2b4b2529f07c12 (.n 0x2b4b2529848827 (.n 0x2b4b2529104e1c .e .e) .e) (.n 0x2b4b2530f83812 .e .e)))) (.n 0x2b4b7308f84e12 (.n 0x2b4b3378f83812 (.n 0x2b4b2558f8641c (.n 0x2b4b2551bc3812 (.n 0x2b4b25509c3812 .e .e) .e) (.n 0x2b4b3308f84e12 (.n 0x2b4b2569bc7c1c .e .e) .e)) (.n 0x2b4b5308f84e12 (.n 0x2b4b4378f83812 (.n 0x2b4b4308f84e12 .e .e) .e) (.n 0x2b4b5378f83812 .e .e))) (.n 0x2b4ba280f84e1c (.n 0x2b4b8378f83812 (.n 0x2b4b8308f84e12 (.n 0x2b4b7378f83812 .e .e) .e) (.n 0x2b4b9378f83812 (.n 0x2b4b9308f84e12 .e .e) .e)) (.n 0x2b4bb591847c27 (.n 0x2b4bb571bc7c1c (.n 0x2b4bb571847c27 .e .e) .e) (.n 0x2b4bb591bc7c1c .e .e)))))

private def dead_5_c38 : BST :=
  (.n 0x2b4bf280f84e1c (.n 0x2b4be308f84e1c (.n 0x2b4be280f8721c (.n 0x2b4be280f87201 (.n 0x2b4be280f85c1c (.n 0x2b4be280f84e1c .e .e) .e) (.n 0x2b4be280f87212 (.n 0x2b4be280f8720e .e .e) .e)) (.n 0x2b4be2c0f84e1c (.n 0x2b4be281084e1c (.n 0x2b4be280f87227 .e .e) .e) (.n 0x2b4be308f84e12 (.n 0x2b4be308f84e0e .e .e) .e))) (.n 0x2b4be3f9407c39 (.n 0x2b4be378f83812 (.n 0x2b4be378f8380e (.n 0x2b4be378f83801 .e .e) .e) (.n 0x2b4be379407c1c (.n 0x2b4be378f84e1c .e .e) .e)) (.n 0x2b4be591407c39 (.n 0x2b4be4e8f84e1c (.n 0x2b4be3f9bc7c1c .e .e) .e) (.n 0x2b4be591bc7c1c .e .e)))) (.n 0x2b4c9260f84e12 (.n 0x2b4c1591f07c1c (.n 0x2b4c1591787c27 (.n 0x2b4c1571bc7c1c (.n 0x2b4bf280f8721c .e .e) .e) (.n 0x2b4c1591ac7c1c (.n 0x2b4c1591847c39 .e .e) .e)) (.n 0x2b4c5280f84e1c (.n 0x2b4c3280f84e1c (.n 0x2b4c1592684e1c .e .e) .e) (.n 0x2b4c7280f84e1c .e .e))) (.n 0x2b4c9308f84e12 (.n 0x2b4c9280f86427 (.n 0x2b4c9280f84e12 (.n 0x2b4c9280f84e0e .e .e) .e) (.n 0x2b4c9281107c27 (.n 0x2b4c9280f87212 .e .e) .e)) (.n 0x2b4c9378f84e12 (.n 0x2b4c9378f83812 (.n 0x2b4c9378f82401 .e .e) .e) (.n 0x2b4c9379407c12 .e .e)))))

private def dead_5_c39 : BST :=
  (.n 0x2b4cb308f87212 (.n 0x2b4cb280f8720e (.n 0x2b4c9609407c27 (.n 0x2b4c9571bc7c12 (.n 0x2b4c94e8f84e12 (.n 0x2b4c9459407c27 .e .e) .e) (.n 0x2b4c95d9407c27 (.n 0x2b4c9591bc7c12 .e .e) .e)) (.n 0x2b4cb280f84e19 (.n 0x2b4cb260f87212 (.n 0x2b4ca280f84e12 .e .e) .e) (.n 0x2b4cb280f8601c (.n 0x2b4cb280f85c1c .e .e) .e))) (.n 0x2b4cb281107c39 (.n 0x2b4cb280f87232 (.n 0x2b4cb280f87211 (.n 0x2b4cb280f8720f .e .e) .e) (.n 0x2b4cb2810c4e1c (.n 0x2b4cb281084e1c .e .e) .e)) (.n 0x2b4cb308f84e11 (.n 0x2b4cb308f84e0e (.n 0x2b4cb2f0f84e12 .e .e) .e) (.n 0x2b4cb308f86427 .e .e)))) (.n 0x2b4cb3e0f84e12 (.n 0x2b4cb378f87212 (.n 0x2b4cb378f8380e (.n 0x2b4cb358f83812 (.n 0x2b4cb309107c27 .e .e) .e) (.n 0x2b4cb378f8641c (.n 0x2b4cb378f83811 .e .e) .e)) (.n 0x2b4cb3e0f82401 (.n 0x2b4cb379847c12 (.n 0x2b4cb379107c1c .e .e) .e) (.n 0x2b4cb3e0f83812 .e .e))) (.n 0x2b4cb459407c39 (.n 0x2b4cb3e1847c12 (.n 0x2b4cb3e1407c12 (.n 0x2b4cb3e0f87212 .e .e) .e) (.n 0x2b4cb3f9f07c12 (.n 0x2b4cb3e1bc7c12 .e .e) .e)) (.n 0x2b4cb491bc7c12 (.n 0x2b4cb459bc7c1c (.n 0x2b4cb459847c27 .e .e) .e) (.n 0x2b4cb4d09c3812 .e .e)))))

private def dead_5_c40 : BST :=
  (.n 0x2b4d0609847c39 (.n 0x2b4d0591787c32 (.n 0x2b4cd308f84e12 (.n 0x2b4cb609407c39 (.n 0x2b4cb591f07c12 (.n 0x2b4cb4e9104e1c .e .e) .e) (.n 0x2b4cd280f8641c (.n 0x2b4cb609bc7c1c .e .e) .e)) (.n 0x2b4ce308f84e12 (.n 0x2b4ce280f8641c (.n 0x2b4cd378f83812 .e .e) .e) (.n 0x2b4d0591408439 (.n 0x2b4ce378f83812 .e .e) .e))) (.n 0x2b4d05d9bc7c1c (.n 0x2b4d0591f07c0e (.n 0x2b4d0591bc841c (.n 0x2b4d0591848427 .e .e) .e) (.n 0x2b4d05d9847c27 (.n 0x2b4d059268641c .e .e) .e)) (.n 0x2b4d0609787c27 (.n 0x2b4d05f1bc7c1c (.n 0x2b4d05f1407c39 .e .e) .e) (.n 0x2b4d0609847c32 .e .e)))) (.n 0x2b4d9571847c27 (.n 0x2b4d0659847c32 (.n 0x2b4d060a684e1c (.n 0x2b4d0609f07c1c (.n 0x2b4d0609ac7c1c .e .e) .e) (.n 0x2b4d0649bc7c12 (.n 0x2b4d0649407c32 .e .e) .e)) (.n 0x2b4d7591407c39 (.n 0x2b4d2609bc7c1c (.n 0x2b4d0659f07c12 .e .e) .e) (.n 0x2b4d7591bc7c1c (.n 0x2b4d7591847c27 .e .e) .e))) (.n 0x2b4d9591ac7c1c (.n 0x2b4d9589bc7c1c (.n 0x2b4d9589847c27 (.n 0x2b4d9571bc7c1c .e .e) .e) (.n 0x2b4d9591847c39 (.n 0x2b4d9591787c27 .e .e) .e)) (.n 0x2b4d9591f0c23e (.n 0x2b4d9591f07c1c (.n 0x2b4d9591bcc23e .e .e) .e) (.n 0x2b4d9592684e1c .e .e)))))

private def dead_5_c41 : BST :=
  (.n 0x2b4e0309407c12 (.n 0x2b4dd659bc7c12 (.n 0x2b4dd591847c32 (.n 0x2b4d9659bc7c1c (.n 0x2b4d9659847c27 (.n 0x2b4d9659407c39 .e .e) .e) (.n 0x2b4db280f84e12 (.n 0x2b4da591bc7c1c .e .e) .e)) (.n 0x2b4dd609847c27 (.n 0x2b4dd609407c39 (.n 0x2b4dd591f07c12 .e .e) .e) (.n 0x2b4dd659407c32 (.n 0x2b4dd609bc7c1c .e .e) .e))) (.n 0x2b4e0280f8641c (.n 0x2b4e0260f83812 (.n 0x2b4de378f83812 (.n 0x2b4de308f84e12 .e .e) .e) (.n 0x2b4e0280f83812 (.n 0x2b4e0280f8380e .e .e) .e)) (.n 0x2b4e0308f83812 (.n 0x2b4e0308f82401 (.n 0x2b4e0281107c1c .e .e) .e) (.n 0x2b4e0308f84e12 .e .e)))) (.n 0x2b4e06c9407c1c (.n 0x2b4e0591847c12 (.n 0x2b4e0459407c1c (.n 0x2b4e03f9847c12 (.n 0x2b4e0378f83812 .e .e) .e) (.n 0x2b4e0571847c12 (.n 0x2b4e04e8f83812 .e .e) .e)) (.n 0x2b4e0649407c12 (.n 0x2b4e0609407c1c (.n 0x2b4e05d9407c1c .e .e) .e) (.n 0x2b4e0681847c12 .e .e))) (.n 0x2b4e3280f84a12 (.n 0x2b4e26c9407c1c (.n 0x2b4e2280f83812 (.n 0x2b4e1280f83812 .e .e) .e) (.n 0x2b4e3280f8481c (.n 0x2b4e3260f8641c .e .e) .e)) (.n 0x2b4e3281084e1c (.n 0x2b4e3280f8720e (.n 0x2b4e3280f85c1c .e .e) .e) (.n 0x2b4e32f0f84e12 .e .e)))))

private def dead_5_c42 : BST :=
  (.n 0x2b4e36c9bc7c1c (.n 0x2b4e33e0f83812 (.n 0x2b4e3340f83812 (.n 0x2b4e3308f8641c (.n 0x2b4e3308f86412 (.n 0x2b4e3308f84e0e .e .e) .e) (.n 0x2b4e3309107c27 (.n 0x2b4e3308f87212 .e .e) .e)) (.n 0x2b4e3378f8641c (.n 0x2b4e3378f8380e (.n 0x2b4e3358f83812 .e .e) .e) (.n 0x2b4e3379847c12 (.n 0x2b4e3379107c1c .e .e) .e))) (.n 0x2b4e34e9104e1c (.n 0x2b4e3459bc7c1c (.n 0x2b4e3459847c27 (.n 0x2b4e33e1847c12 .e .e) .e) (.n 0x2b4e34e8f8641c (.n 0x2b4e34d09c3812 .e .e) .e)) (.n 0x2b4e3609bc7c1c (.n 0x2b4e3569407c1c (.n 0x2b4e3539847c12 .e .e) .e) (.n 0x2b4e36c9847c27 .e .e)))) (.n 0x2b4eb731407c1c (.n 0x2b4ea280f84e1c (.n 0x2b4e6719847c12 (.n 0x2b4e6609bc7c1c (.n 0x2b4e4280f83812 .e .e) .e) (.n 0x2b4e8701407c1c (.n 0x2b4e8681407c1c .e .e) .e)) (.n 0x2b4eb681bc7c1c (.n 0x2b4eb591bc7c1c (.n 0x2b4ea280f85c1c .e .e) .e) (.n 0x2b4eb719bc7c1c .e .e))) (.n 0x2b4f0280f8720e (.n 0x2b4ef280f83812 (.n 0x2b4ee719407c1c (.n 0x2b4ee591bc7c1c .e .e) .e) (.n 0x2b4f0280f8641c (.n 0x2b4ef649407c12 .e .e) .e)) (.n 0x2b4f0378f83812 (.n 0x2b4f0308f87212 (.n 0x2b4f0308f84e12 .e .e) .e) (.n 0x2b4f03e0f83812 .e .e)))))

private def dead_5_c43 : BST :=
  (.n 0x2b4f8571844e12 (.n 0x2b4f83089c3812 (.n 0x2b4f82809c380e (.n 0x2b4f3378f83812 (.n 0x2b4f3308f84e12 (.n 0x2b4f2378f83812 .e .e) .e) (.n 0x2b4f82609c3812 (.n 0x2b4f6280f84e12 .e .e) .e)) (.n 0x2b4f8280e43812 (.n 0x2b4f8280c84e1c (.n 0x2b4f82809c3812 .e .e) .e) (.n 0x2b4f83089c2401 (.n 0x2b4f8281104e1c .e .e) .e))) (.n 0x2b4f8379403812 (.n 0x2b4f8378702401 (.n 0x2b4f8309404e12 (.n 0x2b4f8308f84e12 .e .e) .e) (.n 0x2b4f8378f83812 (.n 0x2b4f83789c3812 .e .e) .e)) (.n 0x2b4f8459404e1c (.n 0x2b4f83f9bc3812 (.n 0x2b4f83f9844e12 .e .e) .e) (.n 0x2b4f84e89c3812 .e .e)))) (.n 0x2b4f8701403812 (.n 0x2b4f8649404e12 (.n 0x2b4f8591bc3812 (.n 0x2b4f8591844e12 (.n 0x2b4f8571bc3812 .e .e) .e) (.n 0x2b4f8609404e1c (.n 0x2b4f85d9404e1c .e .e) .e)) (.n 0x2b4f8681bc3812 (.n 0x2b4f8681844e12 (.n 0x2b4f868140641c .e .e) .e) (.n 0x2b4f86c9404e1c .e .e))) (.n 0x2b4fb260c84e1c (.n 0x2b4fa6c9404e1c (.n 0x2b4fa2809c3812 (.n 0x2b4f92809c3812 .e .e) .e) (.n 0x2b4fb2609c3812 (.n 0x2b4fb2609c380e .e .e) .e)) (.n 0x2b4fb2689c3812 (.n 0x2b4fb261104e1c (.n 0x2b4fb260e43812 .e .e) .e) (.n 0x2b4fb2709c3812 .e .e)))))

private def dead_5_c44 : BST :=
  (.n 0x2b4fb280b83801 (.n 0x2b4fb2809c3818 (.n 0x2b4fb2809c3812 (.n 0x2b4fb2809c380f (.n 0x2b4fb2809c380e (.n 0x2b4fb280983812 .e .e) .e) (.n 0x2b4fb2809c3811 (.n 0x2b4fb2809c3810 .e .e) .e)) (.n 0x2b4fb2809c3815 (.n 0x2b4fb2809c3814 (.n 0x2b4fb2809c3813 .e .e) .e) (.n 0x2b4fb2809c3817 (.n 0x2b4fb2809c3816 .e .e) .e))) (.n 0x2b4fb2809c481c (.n 0x2b4fb2809c3a12 (.n 0x2b4fb2809c381a (.n 0x2b4fb2809c3819 .e .e) .e) (.n 0x2b4fb2809c4412 (.n 0x2b4fb2809c421c .e .e) .e)) (.n 0x2b4fb280b03812 (.n 0x2b4fb280a03812 (.n 0x2b4fb2809c4a12 .e .e) .e) (.n 0x2b4fb280b43812 .e .e)))) (.n 0x2b4fb280f44e12 (.n 0x2b4fb280e4380e (.n 0x2b4fb280b84e1c (.n 0x2b4fb280b83812 (.n 0x2b4fb280b8380e .e .e) .e) (.n 0x2b4fb280e4240e (.n 0x2b4fb280e41c01 .e .e) .e)) (.n 0x2b4fb280e4641c (.n 0x2b4fb280e44e0e (.n 0x2b4fb280e4380f .e .e) .e) (.n 0x2b4fb280f04e1c .e .e))) (.n 0x2b4fb2811c3812 (.n 0x2b4fb281084e1c (.n 0x2b4fb280f8720e (.n 0x2b4fb280f85c1c .e .e) .e) (.n 0x2b4fb281187212 (.n 0x2b4fb28110721c .e .e) .e)) (.n 0x2b4fb2889c3812 (.n 0x2b4fb2812c4e1c (.n 0x2b4fb28124641c .e .e) .e) (.n 0x2b4fb2909c3812 .e .e)))))

private def dead_5_c45 : BST :=
  (.n 0x2b4fb309104e12 (.n 0x2b4fb2f1404e12 (.n 0x2b4fb2c9304e1c (.n 0x2b4fb2b09c3812 (.n 0x2b4fb2a89c3812 (.n 0x2b4fb2a09c3812 .e .e) .e) (.n 0x2b4fb2c09c3812 (.n 0x2b4fb2c09c380e .e .e) .e)) (.n 0x2b4fb2f09c3812 (.n 0x2b4fb2f09c2401 (.n 0x2b4fb2c9404e1c .e .e) .e) (.n 0x2b4fb2f1304e12 (.n 0x2b4fb2f0f84e12 .e .e) .e))) (.n 0x2b4fb308e43812 (.n 0x2b4fb3089c3e12 (.n 0x2b4fb3089c380e (.n 0x2b4fb3089c240d .e .e) .e) (.n 0x2b4fb308e42401 (.n 0x2b4fb308c84e1c .e .e) .e)) (.n 0x2b4fb308f87212 (.n 0x2b4fb308f84e0e (.n 0x2b4fb308e44e12 .e .e) .e) (.n 0x2b4fb309104e01 .e .e)))) (.n 0x2b4fb3589c3812 (.n 0x2b4fb309408827 (.n 0x2b4fb309184e12 (.n 0x2b4fb309107c27 (.n 0x2b4fb309104e1c .e .e) .e) (.n 0x2b4fb309407212 (.n 0x2b4fb309244e12 .e .e) .e)) (.n 0x2b4fb3409c3812 (.n 0x2b4fb3209c3812 (.n 0x2b4fb3189c3812 .e .e) .e) (.n 0x2b4fb358702401 .e .e))) (.n 0x2b4fb378c83801 (.n 0x2b4fb359403812 (.n 0x2b4fb359303812 (.n 0x2b4fb358f83812 .e .e) .e) (.n 0x2b4fb3789c380e (.n 0x2b4fb3788c3812 .e .e) .e)) (.n 0x2b4fb378e43812 (.n 0x2b4fb378c84e1c (.n 0x2b4fb378c83812 .e .e) .e) (.n 0x2b4fb378f8380e .e .e)))))

private def dead_5_c46 : BST :=
  (.n 0x2b4fb4089c3812 (.n 0x2b4fb3e0f83812 (.n 0x2b4fb379243812 (.n 0x2b4fb379104e1c (.n 0x2b4fb379103812 (.n 0x2b4fb379103801 .e .e) .e) (.n 0x2b4fb379183812 (.n 0x2b4fb379107c1c .e .e) .e)) (.n 0x2b4fb379847c12 (.n 0x2b4fb37940881c (.n 0x2b4fb37940641c .e .e) .e) (.n 0x2b4fb3e0e43812 (.n 0x2b4fb3e09c3812 .e .e) .e))) (.n 0x2b4fb3f9847212 (.n 0x2b4fb3f9405c1c (.n 0x2b4fb3f09c3812 (.n 0x2b4fb3e1847c12 .e .e) .e) (.n 0x2b4fb3f9784e12 (.n 0x2b4fb3f940720e .e .e) .e)) (.n 0x2b4fb3f9bc641c (.n 0x2b4fb3f9ac3812 (.n 0x2b4fb3f9848827 .e .e) .e) (.n 0x2b4fb3f9bc881c .e .e)))) (.n 0x2b4fb4d9844e12 (.n 0x2b4fb459bc4e1c (.n 0x2b4fb45940721c (.n 0x2b4fb459304e1c (.n 0x2b4fb439404e1c .e .e) .e) (.n 0x2b4fb459847c27 (.n 0x2b4fb459844e1c .e .e) .e)) (.n 0x2b4fb491844e12 (.n 0x2b4fb491407212 (.n 0x2b4fb459bc7c1c .e .e) .e) (.n 0x2b4fb4d09c3812 .e .e))) (.n 0x2b4fb4ea2c4e1c (.n 0x2b4fb4e8c84e1c (.n 0x2b4fb4e89c380e (.n 0x2b4fb4d9bc3812 .e .e) .e) (.n 0x2b4fb4e9104e1c (.n 0x2b4fb4e8e43812 .e .e) .e)) (.n 0x2b4fb539bc3812 (.n 0x2b4fb5289c3812 (.n 0x2b4fb519404e1c .e .e) .e) (.n 0x2b4fb5589c3812 .e .e)))))

private def dead_5_c47 : BST :=
  (.n 0x2b4fb681848827 (.n 0x2b4fb60940721c (.n 0x2b4fb591ac3812 (.n 0x2b4fb591784e12 (.n 0x2b4fb59140720e (.n 0x2b4fb591405c1c .e .e) .e) (.n 0x2b4fb591848827 (.n 0x2b4fb591847212 .e .e) .e)) (.n 0x2b4fb5d9404e1c (.n 0x2b4fb591bc881c (.n 0x2b4fb591bc641c .e .e) .e) (.n 0x2b4fb609304e1c (.n 0x2b4fb5f1404e1c .e .e) .e))) (.n 0x2b4fb659407212 (.n 0x2b4fb609bc7c1c (.n 0x2b4fb609bc4e1c (.n 0x2b4fb609844e1c .e .e) .e) (.n 0x2b4fb649404e12 (.n 0x2b4fb60a744e1c .e .e) .e)) (.n 0x2b4fb681784e12 (.n 0x2b4fb68140720e (.n 0x2b4fb681405c1c .e .e) .e) (.n 0x2b4fb681847212 .e .e)))) (.n 0x2b4fb6c9bc7c1c (.n 0x2b4fb6c9304e1c (.n 0x2b4fb681bc881c (.n 0x2b4fb681bc641c (.n 0x2b4fb681ac3812 .e .e) .e) (.n 0x2b4fb6b9404e1c (.n 0x2b4fb68274641c .e .e) .e)) (.n 0x2b4fb6c9847c27 (.n 0x2b4fb6c9844e1c (.n 0x2b4fb6c940721c .e .e) .e) (.n 0x2b4fb6c9bc4e1c .e .e))) (.n 0x2b4fb73140641c (.n 0x2b4fb6e9407212 (.n 0x2b4fb6d1404e1c (.n 0x2b4fb6ca744e1c .e .e) .e) (.n 0x2b4fb701403812 (.n 0x2b4fb6e9844e12 .e .e) .e)) (.n 0x2b4fb771404e1c (.n 0x2b4fb759404e1c (.n 0x2b4fb731bc3812 .e .e) .e) (.n 0x2b4fb7a1404e1c .e .e)))))

private def dead_5_c48 : BST :=
  (.n 0x2b5017d9bc7c1c (.n 0x2b500681404e1c (.n 0x2b5002809c3812 (.n 0x2b4ff7c1404e1c (.n 0x2b4fd2809c3812 (.n 0x2b4fc2809c3812 .e .e) .e) (.n 0x2b5002809c380e (.n 0x2b5002809c3801 .e .e) .e)) (.n 0x2b5003f9404e1c (.n 0x2b500281084e1c (.n 0x2b500280f84e1c .e .e) .e) (.n 0x2b5005f1404e1c (.n 0x2b500591404e1c .e .e) .e))) (.n 0x2b5017d9304e1c (.n 0x2b501592744e1c (.n 0x2b501591bc7c1c (.n 0x2b5007d9404e1c .e .e) .e) (.n 0x2b501682744e1c (.n 0x2b501681bc7c1c .e .e) .e)) (.n 0x2b5017d9844e1c (.n 0x2b5017d940721c (.n 0x2b5017d9404e1c .e .e) .e) (.n 0x2b5017d9bc4e1c .e .e)))) (.n 0x2b5082808c3812 (.n 0x2b5047d9407212 (.n 0x2b504281104e1c (.n 0x2b504280f87212 (.n 0x2b5017da744e1c .e .e) .e) (.n 0x2b504378f83812 (.n 0x2b504308f84e12 .e .e) .e)) (.n 0x2b5057d9403812 (.n 0x2b505280f83812 (.n 0x2b504809404e1c .e .e) .e) (.n 0x2b5072809c3812 (.n 0x2b5062809c3812 .e .e) .e))) (.n 0x2b50959274641c (.n 0x2b508378f83812 (.n 0x2b508308f84e12 (.n 0x2b508280f8641c .e .e) .e) (.n 0x2b509591bc881c (.n 0x2b509591848827 .e .e) .e)) (.n 0x2b5097d940641c (.n 0x2b50960a744e1c (.n 0x2b509609bc7c1c .e .e) .e) (.n 0x2b5097d9844e12 .e .e)))))

private def dead_5_c49 : BST :=
  (.n 0x2b5111f09c3812 (.n 0x2b50e1f0e43812 (.n 0x2b50c592744e1c (.n 0x2b50b7d9404e1c (.n 0x2b50a809404e1c (.n 0x2b509809404e1c .e .e) .e) (.n 0x2b50c591bc7c1c (.n 0x2b50c591847c27 .e .e) .e)) (.n 0x2b50e1f09c380e (.n 0x2b50d7d9404e1c (.n 0x2b50c7d9404e1c .e .e) .e) (.n 0x2b50e1f0c84e1c (.n 0x2b50e1f09c3812 .e .e) .e))) (.n 0x2b50e680f8641c (.n 0x2b50e378f83812 (.n 0x2b50e308f84e12 (.n 0x2b50e220f84e1c .e .e) .e) (.n 0x2b50e608f84e1c (.n 0x2b50e458f84e1c .e .e) .e)) (.n 0x2b50f1f09c3812 (.n 0x2b50e7d89c3812 (.n 0x2b50e6c8f84e1c .e .e) .e) (.n 0x2b5101f09c3812 .e .e)))) (.n 0x2b512648f84e12 (.n 0x2b512308f84e12 (.n 0x2b5121f0c84e1c (.n 0x2b5121f09c3812 (.n 0x2b5121f09c380e .e .e) .e) (.n 0x2b512220f84e1c (.n 0x2b5121f0e43812 .e .e) .e)) (.n 0x2b5125d8f84e1c (.n 0x2b512458f84e1c (.n 0x2b512378f83812 .e .e) .e) (.n 0x2b512608f84e1c .e .e))) (.n 0x2b5131f09c3812 (.n 0x2b512700f83812 (.n 0x2b5126c8f84e1c (.n 0x2b512680f8641c .e .e) .e) (.n 0x2b5127d89c3812 (.n 0x2b5127c09c3812 .e .e) .e)) (.n 0x2b5156c8f84e1c (.n 0x2b5151f09c3812 (.n 0x2b5141f09c3812 .e .e) .e) (.n 0x2b5161f09c380e .e .e)))))

private def dead_5_c50 : BST :=
  (.n 0x2b5191f09c3813 (.n 0x2b516680f8641c (.n 0x2b516308f84e12 (.n 0x2b516220f84e1c (.n 0x2b5161f0e43812 (.n 0x2b5161f0c84e1c .e .e) .e) (.n 0x2b5162f0f84e12 (.n 0x2b5162c8f84e1c .e .e) .e)) (.n 0x2b516458f84e1c (.n 0x2b516378f83812 (.n 0x2b516358f83812 .e .e) .e) (.n 0x2b516608f84e1c (.n 0x2b5164d09c3812 .e .e) .e))) (.n 0x2b5191f09c380e (.n 0x2b5171f09c3812 (.n 0x2b5167d89c3812 (.n 0x2b5166c8f84e1c .e .e) .e) (.n 0x2b5191f0983812 (.n 0x2b5181f09c3812 .e .e) .e)) (.n 0x2b5191f09c3811 (.n 0x2b5191f09c3810 (.n 0x2b5191f09c380f .e .e) .e) (.n 0x2b5191f09c3812 .e .e)))) (.n 0x2b5191f09c4412 (.n 0x2b5191f09c3819 (.n 0x2b5191f09c3816 (.n 0x2b5191f09c3815 (.n 0x2b5191f09c3814 .e .e) .e) (.n 0x2b5191f09c3818 (.n 0x2b5191f09c3817 .e .e) .e)) (.n 0x2b5191f09c3c12 (.n 0x2b5191f09c3a12 (.n 0x2b5191f09c381a .e .e) .e) (.n 0x2b5191f09c421c .e .e))) (.n 0x2b5191f0b03812 (.n 0x2b5191f0a03812 (.n 0x2b5191f09c4a12 (.n 0x2b5191f09c481c .e .e) .e) (.n 0x2b5191f0ac3812 (.n 0x2b5191f0a83812 .e .e) .e)) (.n 0x2b5191f0b8380e (.n 0x2b5191f0b83801 (.n 0x2b5191f0b43812 .e .e) .e) (.n 0x2b5191f0b83812 .e .e)))))

private def dead_5_c51 : BST :=
  (.n 0x2b5192488c3812 (.n 0x2b5192089c3812 (.n 0x2b5191f0e44e0e (.n 0x2b5191f0e4240e (.n 0x2b5191f0e41c01 (.n 0x2b5191f0c8401c .e .e) .e) (.n 0x2b5191f0e4380f (.n 0x2b5191f0e4380e .e .e) .e)) (.n 0x2b5191f0f44e12 (.n 0x2b5191f0f04e1c (.n 0x2b5191f0e4641c .e .e) .e) (.n 0x2b5192009c3812 (.n 0x2b5191f89c3812 .e .e) .e))) (.n 0x2b5192309c240d (.n 0x2b5192109c3812 (.n 0x2b5192109c380e (.n 0x2b5192109c3801 .e .e) .e) (.n 0x2b519220f8721c (.n 0x2b519210f84e1c .e .e) .e)) (.n 0x2b519238f83812 (.n 0x2b519231104e1c (.n 0x2b519230f87212 .e .e) .e) (.n 0x2b5192409c3812 .e .e)))) (.n 0x2b519358f83812 (.n 0x2b5192c8f84e1c (.n 0x2b519280f85c1c (.n 0x2b519258f84e1c (.n 0x2b519248f8641c .e .e) .e) (.n 0x2b519281084e1c (.n 0x2b519280f8720e .e .e) .e)) (.n 0x2b519308f87212 (.n 0x2b519308f84e0e (.n 0x2b5192f0f84e12 .e .e) .e) (.n 0x2b519309107c27 .e .e))) (.n 0x2b5193e1847c12 (.n 0x2b519379107c1c (.n 0x2b519378f8641c (.n 0x2b519378f8380e .e .e) .e) (.n 0x2b5193e0f83812 (.n 0x2b519379847c12 .e .e) .e)) (.n 0x2b5193f9084e1c (.n 0x2b5193f8f8720e (.n 0x2b5193f8f85c1c .e .e) .e) (.n 0x2b519438f84e1c .e .e)))))

private def dead_5_c52 : BST :=
  (.n 0x2b5196c9847c27 (.n 0x2b5195f0f84e1c (.n 0x2b519518f84e1c (.n 0x2b519490f87212 (.n 0x2b519459bc7c1c (.n 0x2b519459847c27 .e .e) .e) (.n 0x2b5194e9104e1c (.n 0x2b5194d09c3812 .e .e) .e)) (.n 0x2b519590f8720e (.n 0x2b519590f85c1c (.n 0x2b519568f84e1c .e .e) .e) (.n 0x2b5195d8f84e1c (.n 0x2b519591084e1c .e .e) .e))) (.n 0x2b519680f8720e (.n 0x2b519648f84e12 (.n 0x2b519609bc7c1c (.n 0x2b519608f8721c .e .e) .e) (.n 0x2b519680f85c1c (.n 0x2b519658f87212 .e .e) .e)) (.n 0x2b5196b8f84e1c (.n 0x2b519690f8641c (.n 0x2b519681084e1c .e .e) .e) (.n 0x2b5196c8f8721c .e .e)))) (.n 0x2b5197d89c380e (.n 0x2b519718f8641c (.n 0x2b5196e8f8641c (.n 0x2b5196d0f84e1c (.n 0x2b5196c9bc7c1c .e .e) .e) (.n 0x2b519700f83812 (.n 0x2b5196e8f87212 .e .e) .e)) (.n 0x2b519770f84e1c (.n 0x2b519758f84e1c (.n 0x2b519730f8641c .e .e) .e) (.n 0x2b5197c09c3812 .e .e))) (.n 0x2b5197db644e1c (.n 0x2b5197d9104e1c (.n 0x2b5197d8e43812 (.n 0x2b5197d8c84e1c .e .e) .e) (.n 0x2b5197db044e1c (.n 0x2b5197da2c4e1c .e .e) .e)) (.n 0x2b519848f8641c (.n 0x2b51980bec4e1c (.n 0x2b519808f84e1c .e .e) .e) (.n 0x2b519849104e1c .e .e)))))

private def dead_5_c53 : BST :=
  (.n 0x2b52a1f09c2401 (.n 0x2b5231f09c3812 (.n 0x2b51d308f84e12 (.n 0x2b51b308f84e12 (.n 0x2b51b1f09c3812 (.n 0x2b51a1f09c3812 .e .e) .e) (.n 0x2b51d1f09c3812 (.n 0x2b51c1f09c3812 .e .e) .e)) (.n 0x2b521870f84e1c (.n 0x2b51f1f09c3812 (.n 0x2b51e1f09c3812 .e .e) .e) (.n 0x2b5231f09c380e (.n 0x2b5218c8f84e1c .e .e) .e))) (.n 0x2b5283f8f84e12 (.n 0x2b5281f09c2401 (.n 0x2b5248b0f84e1c (.n 0x2b5235f0f84e1c .e .e) .e) (.n 0x2b528280f84e12 (.n 0x2b5281f09c3812 .e .e) .e)) (.n 0x2b528870f84e12 (.n 0x2b528680f84e12 (.n 0x2b528590f84e12 .e .e) .e) (.n 0x2b5288c8f84e12 .e .e)))) (.n 0x2b52b2f0f84e12 (.n 0x2b52a590f84e12 (.n 0x2b52a308f84e12 (.n 0x2b52a280f84e12 (.n 0x2b52a1f09c3812 .e .e) .e) (.n 0x2b52a570f84e12 (.n 0x2b52a3f8f84e12 .e .e) .e)) (.n 0x2b52a890f84e12 (.n 0x2b52a680f84e12 (.n 0x2b52a648f84e12 .e .e) .e) (.n 0x2b52b1f09c3812 .e .e))) (.n 0x2b52c1f0e43812 (.n 0x2b52c1f09c3812 (.n 0x2b52c1f09c3811 (.n 0x2b52c1f09c380e .e .e) .e) (.n 0x2b52c1f0e42401 (.n 0x2b52c1f0c84e1c .e .e) .e)) (.n 0x2b52c280f87212 (.n 0x2b52c220f84e1c (.n 0x2b52c1f0e44e12 .e .e) .e) (.n 0x2b52c308f84e0e .e .e)))))

private def dead_5_c54 : BST :=
  (.n 0x2b52c681f07c12 (.n 0x2b52c3f9f07c12 (.n 0x2b52c3e0f82401 (.n 0x2b52c309107c27 (.n 0x2b52c308f87212 (.n 0x2b52c308f84e12 .e .e) .e) (.n 0x2b52c379847c12 (.n 0x2b52c378f83812 .e .e) .e)) (.n 0x2b52c3e1407c12 (.n 0x2b52c3e0f84e12 (.n 0x2b52c3e0f83812 .e .e) .e) (.n 0x2b52c3f8f87212 (.n 0x2b52c3e1847c12 .e .e) .e))) (.n 0x2b52c591f07c12 (.n 0x2b52c490f84e12 (.n 0x2b52c459847c27 (.n 0x2b52c458f84e1c .e .e) .e) (.n 0x2b52c590f87212 (.n 0x2b52c4a0f84e12 .e .e) .e)) (.n 0x2b52c680f8641c (.n 0x2b52c658f87212 (.n 0x2b52c608f84e1c .e .e) .e) (.n 0x2b52c680f87212 .e .e)))) (.n 0x2b5311f09c3812 (.n 0x2b52e1f09c3812 (.n 0x2b52c6e8f84e12 (.n 0x2b52c6c9847c27 (.n 0x2b52c6c8f84e1c .e .e) .e) (.n 0x2b52c8c8f87212 (.n 0x2b52c7d89c3812 .e .e) .e)) (.n 0x2b5301f09c3812 (.n 0x2b52f1f09c3812 (.n 0x2b52e378f83812 .e .e) .e) (.n 0x2b530378f83812 .e .e))) (.n 0x2b5391f09c3812 (.n 0x2b5348c8f8641c (.n 0x2b5338c8f8641c (.n 0x2b533609bc7c1c .e .e) .e) (.n 0x2b538960f84e12 (.n 0x2b538591f07c12 .e .e) .e)) (.n 0x2b53a280f83812 (.n 0x2b53a1f09c3812 (.n 0x2b53a1f0702401 .e .e) .e) (.n 0x2b53a3f8f83812 .e .e)))))

private def dead_5_c55 : BST :=
  (.n 0x2b540220f84e1c (.n 0x2b53c700f83812 (.n 0x2b53c280f83812 (.n 0x2b53a8c8f83812 (.n 0x2b53a870f83812 (.n 0x2b53a680f83812 .e .e) .e) (.n 0x2b53c1f09c3812 (.n 0x2b53c1f0702401 .e .e) .e)) (.n 0x2b53c570f83812 (.n 0x2b53c3f8f83812 (.n 0x2b53c378f83812 .e .e) .e) (.n 0x2b53c680f83812 (.n 0x2b53c590f83812 .e .e) .e))) (.n 0x2b5401f09c3812 (.n 0x2b53f358f83812 (.n 0x2b53f1f09c3812 (.n 0x2b53c890f83812 .e .e) .e) (.n 0x2b5401f09c380e (.n 0x2b5401f08c3812 .e .e) .e)) (.n 0x2b5401f0c84e1c (.n 0x2b5401f0c83812 (.n 0x2b5401f0c83801 .e .e) .e) (.n 0x2b5401f0e43812 .e .e)))) (.n 0x2b540458f84e1c (.n 0x2b540379107c1c (.n 0x2b540378f8380e (.n 0x2b540308f84e12 (.n 0x2b540280f8641c .e .e) .e) (.n 0x2b540378f8641c (.n 0x2b540378f83812 .e .e) .e)) (.n 0x2b5403e0f83812 (.n 0x2b5403b8f83812 (.n 0x2b540379847c12 .e .e) .e) (.n 0x2b5403f8f8641c .e .e))) (.n 0x2b540609bc7c1c (.n 0x2b540548f83812 (.n 0x2b540538f83812 (.n 0x2b540459bc7c1c .e .e) .e) (.n 0x2b540608f84e1c (.n 0x2b540590f8641c .e .e) .e)) (.n 0x2b5406c9bc7c1c (.n 0x2b5406c8f84e1c (.n 0x2b540680f8641c .e .e) .e) (.n 0x2b540718f8641c .e .e)))))

private def dead_5_c56 : BST :=
  (.n 0x2bcb2378f83812 (.n 0x2b54d1f09c3812 (.n 0x2b54c1f09c3812 (.n 0x2b5408c8f8641c (.n 0x2b5407d89c3812 (.n 0x2b540758f84e1c .e .e) .e) (.n 0x2b543a00f83812 (.n 0x2b543609bc7c1c .e .e) .e)) (.n 0x2b54c378f83812 (.n 0x2b54c308f84e12 (.n 0x2b54c1f0e43812 .e .e) .e) (.n 0x2b54c3e1847c12 (.n 0x2b54c3e0f83812 .e .e) .e))) (.n 0x2b556591bc7c1c (.n 0x2b54f7d89c3812 (.n 0x2b54f1f09c3812 (.n 0x2b54d7d89c3812 .e .e) .e) (.n 0x2b5511f09c3812 (.n 0x2b5501f09c3812 .e .e) .e)) (.n 0x2bcb2281184e12 (.n 0x2b5568c8f84e1c (.n 0x2b5567d9404e1c .e .e) .e) (.n 0x2bcb2308f84e12 .e .e)))) (.n 0x2c0b2281084e1c (.n 0x2c0b2280f85c1c (.n 0x2c0ae280f84e1c (.n 0x2bd191f09c3812 (.n 0x2bcfb2809c3812 .e .e) .e) (.n 0x2c0b2280f84e1c (.n 0x2c0b2260f84e1c .e .e) .e)) (.n 0x2c0b2280f87212 (.n 0x2c0b2280f8720e (.n 0x2c0b2280f87201 .e .e) .e) (.n 0x2c0b2280f87227 (.n 0x2c0b2280f8721c .e .e) .e))) (.n 0x2c0b2309407c27 (.n 0x2c0b2308f84e0e (.n 0x2c0b2308f84e01 (.n 0x2c0b22c0f84e1c .e .e) .e) (.n 0x2c0b2308f84e1c (.n 0x2c0b2308f84e12 .e .e) .e)) (.n 0x2c0b2378f83812 (.n 0x2c0b2378f8380e (.n 0x2c0b2378f83801 .e .e) .e) (.n 0x2c0b2378f84e1c .e .e)))))

private def dead_5_c57 : BST :=
  (.n 0x2c0fb591404e1c (.n 0x2c0d0591bc7c1c (.n 0x2c0b2439bc7c1c (.n 0x2c0b23f9bc7c1c (.n 0x2c0b23f9847c27 (.n 0x2c0b23f9407c39 .e .e) .e) (.n 0x2c0b2439847c27 (.n 0x2c0b2439407c39 .e .e) .e)) (.n 0x2c0cb280f84e1c (.n 0x2c0be280f84e1c (.n 0x2c0b24e8f84e1c .e .e) .e) (.n 0x2c0d0591847c27 (.n 0x2c0d0591407c39 .e .e) .e))) (.n 0x2c0fb2809c380e (.n 0x2c0d7591bc7c1c (.n 0x2c0d7591847c27 (.n 0x2c0d7591407c39 .e .e) .e) (.n 0x2c0fb2809c3801 (.n 0x2c0e3280f84e1c .e .e) .e)) (.n 0x2c0fb3f9404e1c (.n 0x2c0fb280f84e1c (.n 0x2c0fb2809c3812 .e .e) .e) (.n 0x2c0fb439404e1c .e .e)))) (.n 0x2c1196b8f84e1c (.n 0x2c119280f84e1c (.n 0x2c1191f09c3801 (.n 0x2c0fb6b9404e1c (.n 0x2c0fb681404e1c .e .e) .e) (.n 0x2c1191f09c3812 (.n 0x2c1191f09c380e .e .e) .e)) (.n 0x2c119590f84e1c (.n 0x2c119438f84e1c (.n 0x2c1193f8f84e1c .e .e) .e) (.n 0x2c119680f84e1c .e .e))) (.n 0x2c2cd280f84e1c (.n 0x2c15a591bc7c1c (.n 0x2c15a591847c27 (.n 0x2c15a591407c39 .e .e) .e) (.n 0x2c15a8c8f84e1c (.n 0x2c15a7d9404e1c .e .e) .e)) (.n 0x2c2d0591787c27 (.n 0x2c2d0589847c27 (.n 0x2c2d0571847c27 .e .e) .e) (.n 0x2c2d0591847c27 .e .e)))))

private def dead_5_c58 : BST :=
  (.n 0x2c319681847c27 (.n 0x2c2e0681407c1c (.n 0x2c2d0649407c27 (.n 0x2c2d0591f0c23e (.n 0x2c2d0591bcc23e (.n 0x2c2d0591847c39 .e .e) .e) (.n 0x2c2d0609847c27 (.n 0x2c2d0592684e1c .e .e) .e)) (.n 0x2c2dd591407c39 (.n 0x2c2d0659847c27 (.n 0x2c2d0659407c39 .e .e) .e) (.n 0x2c2dd659407c27 (.n 0x2c2dd591847c27 .e .e) .e))) (.n 0x2c309591847c27 (.n 0x2c2f8681404e1c (.n 0x2c2e3681847c27 (.n 0x2c2e2681407c1c .e .e) .e) (.n 0x2c2fb682744e1c (.n 0x2c2fb681847c27 .e .e) .e)) (.n 0x2c30e680f84e1c (.n 0x2c3097d9404e1c (.n 0x2c309592744e1c .e .e) .e) (.n 0x2c312680f84e1c .e .e)))) (.n 0x2c35a591787c27 (.n 0x2c338591847c27 (.n 0x2c333591847c27 (.n 0x2c32c681847c27 (.n 0x2c319681bc7c1c .e .e) .e) (.n 0x2c3338c8f84e1c (.n 0x2c333591bc7c1c .e .e) .e)) (.n 0x2c35a589847c27 (.n 0x2c35a571bc7c1c (.n 0x2c35a571847c27 .e .e) .e) (.n 0x2c35a589bc7c1c .e .e))) (.n 0x2c35a591f07c1c (.n 0x2c35a591ac7c1c (.n 0x2c35a591847c39 (.n 0x2c35a591847c27 .e .e) .e) (.n 0x2c35a591bcc23e (.n 0x2c35a591bc7c1c .e .e) .e)) (.n 0x2c35a649407c27 (.n 0x2c35a592684e1c (.n 0x2c35a591f0c23e .e .e) .e) (.n 0x2c35a659407c39 .e .e)))))

private def dead_5_c59 : BST :=
  (.n 0x2c35a8c9847c27 (.n 0x2c35a7d9847c27 (.n 0x2c35a7c1404e1c (.n 0x2c35a711407c1c (.n 0x2c35a701407c1c (.n 0x2c35a659bc7c1c .e .e) .e) (.n 0x2c35a719bc7c1c (.n 0x2c35a719847c27 .e .e) .e)) (.n 0x2c35a7d9404e1c (.n 0x2c35a7d9304e1c (.n 0x2c35a7d1404e1c .e .e) .e) (.n 0x2c35a7d9844e1c (.n 0x2c35a7d940721c .e .e) .e))) (.n 0x2c35a8a0f84e1c (.n 0x2c35a7da744e1c (.n 0x2c35a7d9bc7c1c (.n 0x2c35a7d9bc4e1c .e .e) .e) (.n 0x2c35a890f84e1c (.n 0x2c35a870f84e1c .e .e) .e)) (.n 0x2c35a8c8f84e1c (.n 0x2c35a8b0f84e1c (.n 0x2c35a8a8f84e1c .e .e) .e) (.n 0x2c35a8c8f8721c .e .e)))) (.n 0x2c55a591bc7c1c (.n 0x2c35aa01bc7c1c (.n 0x2c35a960f84e1c (.n 0x2c35a8cbec4e1c (.n 0x2c35a8c9bc7c1c .e .e) .e) (.n 0x2c35aa00f84e1c (.n 0x2c35a961847c27 .e .e) .e)) (.n 0x2c35b7d9404e1c (.n 0x2c35b591bc7c1c (.n 0x2c35b591847c27 .e .e) .e) (.n 0x2c35b8c8f84e1c .e .e))) (.n 0x2c95a7d9407212 (.n 0x2c6b2280f84e1c (.n 0x2c55a8c8f84e1c (.n 0x2c55a7d9404e1c .e .e) .e) (.n 0x2c95a659bc7c12 (.n 0x2c95a591f07c12 .e .e) .e)) (.n 0x2c95a960f84e12 (.n 0x2c95a8c8f87212 (.n 0x2c95a7d9844e12 .e .e) .e) (.n 0x2c961591407c39 .e .e)))))

private def dead_5_c60 : BST :=
  (.n 0x2cf5a1f09c3812 (.n 0x2cd5a3f89c3812 (.n 0x2cb5a960f84e12 (.n 0x2c9617d9404e1c (.n 0x2c961659407c27 (.n 0x2c961591bc7c1c .e .e) .e) (.n 0x2cb5a591f07c12 (.n 0x2c9618c8f84e1c .e .e) .e)) (.n 0x2cd5a138702401 (.n 0x2ccd03f89c3812 (.n 0x2cb61591847c27 .e .e) .e) (.n 0x2cd5a2809c3812 (.n 0x2cd5a1f09c3812 .e .e) .e))) (.n 0x2ced03f9104e1c (.n 0x2cd5a8709c3812 (.n 0x2cd5a6809c3812 (.n 0x2cd5a5909c3812 .e .e) .e) (.n 0x2ced03f8f8641c (.n 0x2cd5a8c89c3812 .e .e) .e)) (.n 0x2cef86822c4e1c (.n 0x2cef8681fc641c (.n 0x2ced0458f84e1c .e .e) .e) (.n 0x2ceff681fc4e1c .e .e)))) (.n 0x2d2d03f9ac3812 (.n 0x2d2d03f8e43812 (.n 0x2d2d03f89c380e (.n 0x2d2d03f09c3812 (.n 0x2cf5a7c09c3812 .e .e) .e) (.n 0x2d2d03f8c84e1c (.n 0x2d2d03f89c3812 .e .e) .e)) (.n 0x2d2d03f9644e1c (.n 0x2d2d03f9104e1c (.n 0x2d2d03f8f8641c .e .e) .e) (.n 0x2d2d03f9784e12 .e .e))) (.n 0x2d2d05389c3812 (.n 0x2d2d04d1fc641c (.n 0x2d2d04909c3812 (.n 0x2d2d0459fc4e1c .e .e) .e) (.n 0x2d2d0511fc4e1c (.n 0x2d2d04d22c4e1c .e .e) .e)) (.n 0x2d301681fc4e1c (.n 0x2d2d9681fc4e1c (.n 0x2d2d0609fc4e1c .e .e) .e) (.n 0x2d324681fc4e1c .e .e)))))

private def dead_5_c61 : BST :=
  (.n 0x2d4d0459bc7c1c (.n 0x2d4d03f1104e1c (.n 0x2d35a4d09c3812 (.n 0x2d35a2609c3812 (.n 0x2d35a1f09c3812 (.n 0x2d35a138702401 .e .e) .e) (.n 0x2d35a3f89c3812 (.n 0x2d35a2809c3812 .e .e) .e)) (.n 0x2d35a7d89c3812 (.n 0x2d35a6809c3812 (.n 0x2d35a5909c3812 .e .e) .e) (.n 0x2d4d03f0f8641c (.n 0x2d35a8b09c3812 .e .e) .e))) (.n 0x2d4d03f910721c (.n 0x2d4d03f8f8720e (.n 0x2d4d03f8f8641c (.n 0x2d4d03f8f85c1c .e .e) .e) (.n 0x2d4d03f9104e1c (.n 0x2d4d03f9084e1c .e .e) .e)) (.n 0x2d4d0438f84e1c (.n 0x2d4d03f9bc881c (.n 0x2d4d03f9848827 .e .e) .e) (.n 0x2d4d0459847c27 .e .e)))) (.n 0x2d501681fc4e1c (.n 0x2d4fb681fc720e (.n 0x2d4d0519fc4e1c (.n 0x2d4d04da2c4e1c (.n 0x2d4d04d9fc641c .e .e) .e) (.n 0x2d4fb681fc5c1c (.n 0x2d4d73f8f84e1c .e .e) .e)) (.n 0x2d500681fc4e1c (.n 0x2d4fb6b9fc4e1c (.n 0x2d4fb6821c4e1c .e .e) .e) (.n 0x2d501681f84e1c .e .e))) (.n 0x2d5591f09c3812 (.n 0x2d5096c9fc4e1c (.n 0x2d509681fc641c (.n 0x2d501681fc721c .e .e) .e) (.n 0x2d50d681fc4e1c (.n 0x2d50c681fc4e1c .e .e) .e)) (.n 0x2d55a1f09c3812 (.n 0x2d55a1f09c380e (.n 0x2d5597d89c3812 .e .e) .e) (.n 0x2d55a1f0c84e1c .e .e)))))

private def dead_5_c62 : BST :=
  (.n 0x2d55a7db644e1c (.n 0x2d55a608f84e1c (.n 0x2d55a378f83812 (.n 0x2d55a220f84e1c (.n 0x2d55a2209c3812 (.n 0x2d55a2209c3801 .e .e) .e) (.n 0x2d55a308f84e12 (.n 0x2d55a281104e1c .e .e) .e)) (.n 0x2d55a4d89c3812 (.n 0x2d55a458f84e1c (.n 0x2d55a3f9104e1c .e .e) .e) (.n 0x2d55a591104e1c (.n 0x2d55a4e9104e1c .e .e) .e))) (.n 0x2d55a7d8c84e1c (.n 0x2d55a6c8f84e1c (.n 0x2d55a681104e1c (.n 0x2d55a680f8641c .e .e) .e) (.n 0x2d55a7d89c3812 (.n 0x2d55a7d89c380e .e .e) .e)) (.n 0x2d55a7da2c4e1c (.n 0x2d55a7d9104e1c (.n 0x2d55a7d8e43812 .e .e) .e) (.n 0x2d55a7db044e1c .e .e)))) (.n 0x2d55a8c9104e1c (.n 0x2d55a80ac84e1c (.n 0x2d55a808f84e1c (.n 0x2d55a8089c3812 (.n 0x2d55a8089c3801 .e .e) .e) (.n 0x2d55a809fc4e1c (.n 0x2d55a809404e1c .e .e) .e)) (.n 0x2d55a8489c3812 (.n 0x2d55a80bec4e1c (.n 0x2d55a80b404e1c .e .e) .e) (.n 0x2d55a8509c3812 .e .e))) (.n 0x2e4d04d1fc4e1c (.n 0x2d76aad09c3812 (.n 0x2d561ad3ec4e1c (.n 0x2d561ad0f84e1c .e .e) .e) (.n 0x2e300681fc4e1c (.n 0x2e2d03f9084e1c .e .e) .e)) (.n 0x2e76a681fc4e1c (.n 0x2e75a7d9404e1c (.n 0x2e569681fc4e1c .e .e) .e) (.n 0x2ecd03f8f8641c .e .e)))))

private def dead_5_c63 : BST :=
  (.n 0x2fd5a378f83812 (.n 0x2f2b2378f83812 (.n 0x2ed01681fc4e1c (.n 0x2ecd03f9f07c12 (.n 0x2ecd03f9848827 (.n 0x2ecd03f9104e1c .e .e) .e) (.n 0x2ecfb681fc7212 (.n 0x2ecd0459847c27 .e .e) .e)) (.n 0x2ed5a7d89c3812 (.n 0x2ed5a308f84e12 (.n 0x2ed5a1f09c3812 .e .e) .e) (.n 0x2f2b2308f84e12 (.n 0x2f2b2281243812 .e .e) .e))) (.n 0x2f55a7d9bc3812 (.n 0x2f3191f09c3812 (.n 0x2f2fb2809c3812 (.n 0x2f2e3280f83812 .e .e) .e) (.n 0x2f55a719847c12 (.n 0x2f4b2318f83812 .e .e) .e)) (.n 0x2fcd03f8f8641c (.n 0x2f75aa00f83812 (.n 0x2f55aa00f83812 .e .e) .e) (.n 0x2fd5a1f09c3812 .e .e)))) (.n 0x3016aad09c3812 (.n 0x2ff61591bc7c1c (.n 0x2ff5a7d9844e12 (.n 0x2fef22809c3812 (.n 0x2fd5a7d89c3812 .e .e) .e) (.n 0x2ff61591847c27 (.n 0x2ff5a7d9bc3812 .e .e) .e)) (.n 0x2ff618c8f84e1c (.n 0x2ff617d9404e1c (.n 0x2ff61592744e1c .e .e) .e) (.n 0x2ff6aad09c3812 .e .e))) (.n 0x3055a591bc7c1c (.n 0x3035a7d9404e1c (.n 0x3035a719407c1c (.n 0x3035a591bc7c1c .e .e) .e) (.n 0x3055a591847c27 (.n 0x3035a8c8f84e1c .e .e) .e)) (.n 0x3055a8c8f84e1c (.n 0x3055a7d9404e1c (.n 0x3055a592744e1c .e .e) .e) (.n 0x3075a7d9404e1c .e .e)))))

private def dead_5 : BST :=
  (.n 0x2b2c1280f84e1c (.n 0x1f0d03f940720e (.n 0x1a0c13f9bc901c (.n 0x1a0b2459787c39 (.n 0x1a0b23f9408639 (.n 0x160591bc7c1c dead_5_c0 dead_5_c1) (.n 0x1a0b23f9f0c242 dead_5_c2 dead_5_c3)) (.n 0x1a0b2569787c27 (.n 0x1a0b24c1847c27 dead_5_c4 dead_5_c5) (.n 0x1a0be3f9f07c12 dead_5_c6 dead_5_c7))) (.n 0x1aeb23f9f0de3e (.n 0x1a0ca3f9bc7c12 (.n 0x1a0c1529fc7c39 dead_5_c8 dead_5_c9) (.n 0x1a0cb4e9fc8839 dead_5_c10 dead_5_c11)) (.n 0x1c6d0439407c39 (.n 0x1bac53f9407c27 dead_5_c12 dead_5_c13) (.n 0x1d0d05d9fcc23e dead_5_c14 dead_5_c15)))) (.n 0x22cd03f8f8641c (.n 0x1f6d0531fc3812 (.n 0x1f6d03f984720f (.n 0x1f2d0459404e1c dead_5_c16 dead_5_c17) (.n 0x1f6d0441404e1c dead_5_c18 dead_5_c19)) (.n 0x202d03f9f07c1c (.n 0x1f6f7459404e1c dead_5_c20 dead_5_c21) (.n 0x212c93f9408827 dead_5_c22 dead_5_c23))) (.n 0x254ef681fc7c12 (.n 0x232d0459ac7c1c (.n 0x232d03f908641c dead_5_c24 dead_5_c25) (.n 0x232fb6b9fc4e1c dead_5_c26 dead_5_c27)) (.n 0x278d03f8f8380e (.n 0x258d04922c7c27 dead_5_c28 dead_5_c29) (.n 0x298d03f8f8641c dead_5_c30 dead_5_c31))))) (.n 0x2b4fb7b1404e12 (.n 0x2b4cb4e8f87212 (.n 0x2b4b23a8f8380e (.n 0x2b4b2308f84e21 (.n 0x2b4b2280f87211 dead_5_c32 dead_5_c33) (.n 0x2b4b2378f8380e dead_5_c34 dead_5_c35)) (.n 0x2b4be260f84e1c (.n 0x2b4b24d1844e12 dead_5_c36 dead_5_c37) (.n 0x2b4c93f9bc7c12 dead_5_c38 dead_5_c39))) (.n 0x2b4fb2789c3812 (.n 0x2b4e3308f84612 (.n 0x2b4d9649407c27 dead_5_c40 dead_5_c41) (.n 0x2b4f2308f84e12 dead_5_c42 dead_5_c43)) (.n 0x2b4fb378f8641c (.n 0x2b4fb2989c3812 dead_5_c44 dead_5_c45) (.n 0x2b4fb569404e1c dead_5_c46 dead_5_c47)))) (.n 0x2b540730f83812 (.n 0x2b519458f8721c (.n 0x2b5161f09c3812 (.n 0x2b5097d9bc3812 dead_5_c48 dead_5_c49) (.n 0x2b5191f0b84e1c dead_5_c50 dead_5_c51)) (.n 0x2b52c308f84e11 (.n 0x2b519860f84e1c dead_5_c52 dead_5_c53) (.n 0x2b53a590f83812 dead_5_c54 dead_5_c55))) (.n 0x2c961591847c27 (.n 0x2c2d0591847c32 (.n 0x2c0b2379407c1c dead_5_c56 dead_5_c57) (.n 0x2c35a659847c27 dead_5_c58 dead_5_c59)) (.n 0x2d55a1f0e43812 (.n 0x2d3323f89c3812 dead_5_c60 dead_5_c61) (.n 0x2ecd03f8f87212 dead_5_c62 dead_5_c63))))))

private def dead_6_c0 : BST :=
  (.n 0x1a0c13f9847c32 (.n 0x1a0b2459847c32 (.n 0x1a0b23f9bc841c (.n 0x1a0b23f9408439 (.n 0x1a0b23f0f8641c (.n 0x1a0ae459847c27 .e .e) .e) (.n 0x1a0b23f9848427 (.n 0x1a0b23f9787c32 .e .e) .e)) (.n 0x1a0b2439847c27 (.n 0x1a0b2439407c39 (.n 0x1a0b23f9f07c0e .e .e) .e) (.n 0x1a0b2459787c27 (.n 0x1a0b2439bc7c1c .e .e) .e))) (.n 0x1a0bb3f9847c27 (.n 0x1a0b2459f0c23e (.n 0x1a0b2459bcc23e (.n 0x1a0b2459847c39 .e .e) .e) (.n 0x1a0b24d22c4e1c (.n 0x1a0b24d1fc641c .e .e) .e)) (.n 0x1a0be3f9bc7c1c (.n 0x1a0be3f9407c39 (.n 0x1a0bb3f9bc7c1c .e .e) .e) (.n 0x1a0c13f9787c27 (.n 0x1a0c13f0f84e1c .e .e) .e)))) (.n 0x1a0cb459847c27 (.n 0x1a0c93f9407c32 (.n 0x1a0c13f9f07c1c (.n 0x1a0c13f9ac7c1c (.n 0x1a0c13f9847c39 .e .e) .e) (.n 0x1a0c14d1fc4e1c (.n 0x1a0c1459847c27 .e .e) .e)) (.n 0x1a0cb3f9847c32 (.n 0x1a0c9459407c27 (.n 0x1a0c93f9bc7c12 .e .e) .e) (.n 0x1a0cb459407c39 (.n 0x1a0cb3f9f07c12 .e .e) .e))) (.n 0x1c6d0459847c27 (.n 0x1aeb23f9bc7c1c (.n 0x1aeb23f9847c27 (.n 0x1aeb23f9407c39 .e .e) .e) (.n 0x1c0d0459407c1c (.n 0x1c0d03f9847c12 .e .e) .e)) (.n 0x1f0d03f940641c (.n 0x1d6d03f9bc7c1c (.n 0x1d0d03f9407c1c .e .e) .e) (.n 0x1f0d03f9844e12 .e .e)))))

private def dead_6_c1 : BST :=
  (.n 0x232d03f9084e1c (.n 0x1f6d0459847c27 (.n 0x1f6d03f9847212 (.n 0x1f6d03f9405c1c (.n 0x1f6d03f09c3812 (.n 0x1f0d0459404e1c .e .e) .e) (.n 0x1f6d03f9784e12 (.n 0x1f6d03f940720e .e .e) .e)) (.n 0x1f6d03f9bc641c (.n 0x1f6d03f9ac3812 (.n 0x1f6d03f9848827 .e .e) .e) (.n 0x1f6d0439404e1c (.n 0x1f6d03f9bc881c .e .e) .e))) (.n 0x202d04e9fc4e1c (.n 0x1f6d73f9404e1c (.n 0x1f6d04ea2c4e1c (.n 0x1f6d04e9fc641c .e .e) .e) (.n 0x202d03f9bc7c1c (.n 0x200d03f9404e1c .e .e) .e)) (.n 0x22cd03f8f8641c (.n 0x224d0458f84e1c (.n 0x224d03f8f8641c .e .e) .e) (.n 0x232d03f8f8720e (.n 0x232d03f8f85c1c .e .e) .e)))) (.n 0x2b4ae308f84e12 (.n 0x258d03f8f8641c (.n 0x232d0459bc7c1c (.n 0x232d0459847c27 (.n 0x232d0438f84e1c .e .e) .e) (.n 0x254d03f8f84e12 (.n 0x232d73f8f84e1c .e .e) .e)) (.n 0x258d0459847c27 (.n 0x258d03f9f07c12 (.n 0x258d03f8f87212 .e .e) .e) (.n 0x280d03f8f8641c (.n 0x278d03f8f83812 .e .e) .e))) (.n 0x2b4b2308f84e0e (.n 0x2b4b2280f8720e (.n 0x2b4b2280f85c1c (.n 0x2b4ae378f83812 .e .e) .e) (.n 0x2b4b22f0f84e12 (.n 0x2b4b2281084e1c .e .e) .e)) (.n 0x2b4b2358f83812 (.n 0x2b4b2309107c27 (.n 0x2b4b2308f87212 .e .e) .e) (.n 0x2b4b2378f8380e .e .e)))))

private def dead_6_c2 : BST :=
  (.n 0x2b4fb2809c380e (.n 0x2b4cb280f87212 (.n 0x2b4b2459bc7c1c (.n 0x2b4b23e0f83812 (.n 0x2b4b2379847c12 (.n 0x2b4b2379107c1c .e .e) .e) (.n 0x2b4b2459847c27 (.n 0x2b4b23e1847c12 .e .e) .e)) (.n 0x2b4be280f84e1c (.n 0x2b4b24e9104e1c (.n 0x2b4b24d09c3812 .e .e) .e) (.n 0x2b4c9280f84e12 (.n 0x2b4c1591bc7c1c .e .e) .e))) (.n 0x2b4e0280f83812 (.n 0x2b4d0609bc7c1c (.n 0x2b4cb378f83812 (.n 0x2b4cb308f84e12 .e .e) .e) (.n 0x2b4d9591bc7c1c (.n 0x2b4d9591847c27 .e .e) .e)) (.n 0x2b4e3378f83812 (.n 0x2b4e3308f84e12 (.n 0x2b4e3280f8641c .e .e) .e) (.n 0x2b4fb2609c3812 (.n 0x2b4f82809c3812 .e .e) .e)))) (.n 0x2b5017d9404e1c (.n 0x2b4fb3789c3812 (.n 0x2b4fb281104e1c (.n 0x2b4fb280e43812 (.n 0x2b4fb280c84e1c .e .e) .e) (.n 0x2b4fb308f84e12 (.n 0x2b4fb3089c3812 .e .e) .e)) (.n 0x2b4fb4e89c3812 (.n 0x2b4fb459404e1c (.n 0x2b4fb378f83812 .e .e) .e) (.n 0x2b4fb6c9404e1c (.n 0x2b4fb609404e1c .e .e) .e))) (.n 0x2b5191f0e43812 (.n 0x2b5161f09c3812 (.n 0x2b5121f09c3812 (.n 0x2b50e1f09c3812 .e .e) .e) (.n 0x2b5191f0c84e1c (.n 0x2b5191f09c380e .e .e) .e)) (.n 0x2b519378f83812 (.n 0x2b519308f84e12 (.n 0x2b519220f84e1c .e .e) .e) (.n 0x2b519458f84e1c .e .e)))))

private def dead_6_c3 : BST :=
  (.n 0x3415c7f260f8641c (.n 0x2c35a7d9404e1c (.n 0x2b5401f09c3812 (.n 0x2b5197d89c3812 (.n 0x2b5196c8f84e1c (.n 0x2b519680f8641c .e .e) .e) (.n 0x2b52c308f84e12 (.n 0x2b52c1f09c3812 .e .e) .e)) (.n 0x2c2d0591847c27 (.n 0x2c0b2280f84e1c (.n 0x2b540378f83812 .e .e) .e) (.n 0x2c35a591bc7c1c (.n 0x2c35a591847c27 .e .e) .e))) (.n 0x2d55a1f09c3812 (.n 0x2d4d03f8f8641c (.n 0x2d2d03f89c3812 (.n 0x2c35a8c8f84e1c .e .e) .e) (.n 0x2d501681fc4e1c (.n 0x2d4d03f9104e1c .e .e) .e)) (.n 0x33cfe501f0e43812 (.n 0x33cfe501f09c3812 (.n 0x2d55a7d89c3812 .e .e) .e) (.n 0x3415c7e1f09c3812 .e .e)))) (.n 0x3415c7f358f83812 (.n 0x3415c7f308f84e0e (.n 0x3415c7f280f8720e (.n 0x3415c7f280f8641c (.n 0x3415c7f280f85c1c .e .e) .e) (.n 0x3415c7f2f0f84e12 (.n 0x3415c7f281084e1c .e .e) .e)) (.n 0x3415c7f308f8641c (.n 0x3415c7f308f86412 (.n 0x3415c7f308f84e12 .e .e) .e) (.n 0x3415c7f309107c27 (.n 0x3415c7f308f87212 .e .e) .e))) (.n 0x3415c7f3e0f83812 (.n 0x3415c7f378f8641c (.n 0x3415c7f378f83812 (.n 0x3415c7f378f8380e .e .e) .e) (.n 0x3415c7f379847c12 (.n 0x3415c7f379107c1c .e .e) .e)) (.n 0x3415c8b260f84e1c (.n 0x3415c87280f84e1c (.n 0x3415c7f3e1847c12 .e .e) .e) (.n 0x3415c8b280f84e1c .e .e)))))

private def dead_6_c4 : BST :=
  (.n 0x341628b280f84e1c (.n 0x3415c9d458f84e1c (.n 0x3415c8b379407c1c (.n 0x3415c8b308f84e12 (.n 0x3415c8b308f84e01 (.n 0x3415c8b280f8721c .e .e) .e) (.n 0x3415c8b309407c27 (.n 0x3415c8b308f84e1c .e .e) .e)) (.n 0x3415c9a3f89c3812 (.n 0x3415c8b3f9bc7c1c (.n 0x3415c8b3f9847c27 .e .e) .e) (.n 0x3415c9d3f9104e1c (.n 0x3415c9d3f8f8641c .e .e) .e))) (.n 0x341607f308f84e12 (.n 0x3415e7f378f83812 (.n 0x3415e7f308f84e12 (.n 0x3415e7f280f8641c .e .e) .e) (.n 0x341607f280f8641c (.n 0x3415e8b280f84e1c .e .e) .e)) (.n 0x341627f280f8641c (.n 0x341608b280f84e1c (.n 0x341607f378f83812 .e .e) .e) (.n 0x341627f378f83812 (.n 0x341627f308f84e12 .e .e) .e)))) (.n 0x341647e280f8641c (.n 0x341647e1f09c3812 (.n 0x341644c1f0f44e12 (.n 0x341644c1f0f04e1c (.n 0x341644c1f0ec641c .e .e) .e) (.n 0x341647e1f09c380e (.n 0x341644c238f83812 .e .e) .e)) (.n 0x341647e1f0c84e1c (.n 0x341647e1f0c83812 (.n 0x341647e1f0c83801 .e .e) .e) (.n 0x341647e220f84e1c (.n 0x341647e1f0e43812 .e .e) .e))) (.n 0x341647f261084e1c (.n 0x341647f260f85c1c (.n 0x341647e378f83812 (.n 0x341647e308f84e12 .e .e) .e) (.n 0x341647f260f8720e (.n 0x341647f260f8641c .e .e) .e)) (.n 0x341647f278f8641c (.n 0x341647f270f8641c (.n 0x341647f268f8641c .e .e) .e) (.n 0x341647f280f84e1b .e .e)))))

private def dead_6_c5 : BST :=
  (.n 0x341647f281084e1c (.n 0x341647f280f86e1c (.n 0x341647f280f86422 (.n 0x341647f280f8621c (.n 0x341647f280f8601c (.n 0x341647f280f85e1c .e .e) .e) (.n 0x341647f280f8641e (.n 0x341647f280f8641c .e .e) .e)) (.n 0x341647f280f8681c (.n 0x341647f280f8661c (.n 0x341647f280f86425 .e .e) .e) (.n 0x341647f280f86c1c (.n 0x341647f280f86a1c .e .e) .e))) (.n 0x341647f280f87219 (.n 0x341647f280f87210 (.n 0x341647f280f8720e (.n 0x341647f280f87012 .e .e) .e) (.n 0x341647f280f87217 (.n 0x341647f280f87211 .e .e) .e)) (.n 0x341647f280fc641c (.n 0x341647f280f87a32 (.n 0x341647f280f8740e .e .e) .e) (.n 0x341647f28104641c .e .e)))) (.n 0x341647f281184e19 (.n 0x341647f281087212 (.n 0x341647f28108641c (.n 0x341647f281085c1c (.n 0x341647f281084e1f .e .e) .e) (.n 0x341647f28108720e (.n 0x341647f281087201 .e .e) .e)) (.n 0x341647f281087c39 (.n 0x341647f281087227 (.n 0x341647f28108721c .e .e) .e) (.n 0x341647f281144e1c (.n 0x341647f2810c4e1c .e .e) .e))) (.n 0x341647f281244a12 (.n 0x341647f28118640d (.n 0x341647f281185a12 (.n 0x341647f281184e1a .e .e) .e) (.n 0x341647f28120641c (.n 0x341647f281188839 .e .e) .e)) (.n 0x341647f290f8641c (.n 0x341647f288f8641c (.n 0x341647f281287c1c .e .e) .e) (.n 0x341647f298f8641c .e .e)))))

private def dead_6_c6 : BST :=
  (.n 0x341647f308f84e10 (.n 0x341647f2f0f8641c (.n 0x341647f2c0f87212 (.n 0x341647f2c0f85c1c (.n 0x341647f2b8f84e1c (.n 0x341647f2b0f8641c .e .e) .e) (.n 0x341647f2c0f8720e (.n 0x341647f2c0f8641c .e .e) .e)) (.n 0x341647f2f0f84e12 (.n 0x341647f2f0f84e0e (.n 0x341647f2c1084e1c .e .e) .e) (.n 0x341647f2f0f86412 (.n 0x341647f2f0f86401 .e .e) .e))) (.n 0x341647f2f1647c27 (.n 0x341647f2f1107c27 (.n 0x341647f2f0f87212 (.n 0x341647f2f0f86427 .e .e) .e) (.n 0x341647f2f1407c32 (.n 0x341647f2f1307c32 .e .e) .e)) (.n 0x341647f308f84c12 (.n 0x341647f300f84e12 (.n 0x341647f2f8f84e12 .e .e) .e) (.n 0x341647f308f84e0f (.n 0x341647f308f84e0e .e .e) .e)))) (.n 0x341647f308f85212 (.n 0x341647f308f84e18 (.n 0x341647f308f84e14 (.n 0x341647f308f84e12 (.n 0x341647f308f84e11 .e .e) .e) (.n 0x341647f308f84e17 (.n 0x341647f308f84e15 .e .e) .e)) (.n 0x341647f308f84e21 (.n 0x341647f308f84e1a (.n 0x341647f308f84e19 .e .e) .e) (.n 0x341647f308f85012 (.n 0x341647f308f84e24 .e .e) .e))) (.n 0x341647f308f85c12 (.n 0x341647f308f85812 (.n 0x341647f308f85612 (.n 0x341647f308f85412 .e .e) .e) (.n 0x341647f308f85c0e (.n 0x341647f308f85a12 .e .e) .e)) (.n 0x341647f308f8641f (.n 0x341647f308f8640e (.n 0x341647f308f85c1c .e .e) .e) (.n 0x341647f308f8720e .e .e)))))

private def dead_6_c7 : BST :=
  (.n 0x341647f358f8380e (.n 0x341647f309187c32 (.n 0x341647f309084e0e (.n 0x341647f309004e12 (.n 0x341647f308f87827 (.n 0x341647f308f87412 .e .e) .e) (.n 0x341647f309084e01 (.n 0x341647f309044e12 .e .e) .e)) (.n 0x341647f309087c27 (.n 0x341647f309084e1c (.n 0x341647f309084e12 .e .e) .e) (.n 0x341647f309107c39 (.n 0x341647f309107c32 .e .e) .e))) (.n 0x341647f309647c27 (.n 0x341647f309204e12 (.n 0x341647f3091c7c12 (.n 0x341647f309188827 .e .e) .e) (.n 0x341647f3095c7c27 (.n 0x341647f309408427 .e .e) .e)) (.n 0x341647f340f8641c (.n 0x341647f338f84e12 (.n 0x341647f320f8641c .e .e) .e) (.n 0x341647f348f84e12 .e .e)))) (.n 0x341647f378f83810 (.n 0x341647f359847c12 (.n 0x341647f359107c1c (.n 0x341647f358f8641c (.n 0x341647f358f83812 .e .e) .e) (.n 0x341647f359787c12 (.n 0x341647f359647c1c .e .e) .e)) (.n 0x341647f370f83812 (.n 0x341647f368f83812 (.n 0x341647f360f83812 .e .e) .e) (.n 0x341647f378f8380f (.n 0x341647f378f8380e .e .e) .e))) (.n 0x341647f378f83816 (.n 0x341647f378f83813 (.n 0x341647f378f83812 (.n 0x341647f378f83811 .e .e) .e) (.n 0x341647f378f83815 (.n 0x341647f378f83814 .e .e) .e)) (.n 0x341647f378f83819 (.n 0x341647f378f83818 (.n 0x341647f378f83817 .e .e) .e) (.n 0x341647f378f8381a .e .e)))))

private def dead_6_c8 : BST :=
  (.n 0x341647f379847c0e (.n 0x341647f379043812 (.n 0x341647f378f84a12 (.n 0x341647f378f8421c (.n 0x341647f378f83e0e (.n 0x341647f378f83c12 .e .e) .e) (.n 0x341647f378f8481c (.n 0x341647f378f84412 .e .e) .e)) (.n 0x341647f378f8781c (.n 0x341647f378f8720e (.n 0x341647f378f85c1c .e .e) .e) (.n 0x341647f379003812 (.n 0x341647f378f87a12 .e .e) .e))) (.n 0x341647f37918881c (.n 0x341647f379083812 (.n 0x341647f37908380e (.n 0x341647f379083801 .e .e) .e) (.n 0x341647f379087c1c (.n 0x341647f379084e1c .e .e) .e)) (.n 0x341647f37940841c (.n 0x341647f3792c7c1c (.n 0x341647f379203812 .e .e) .e) (.n 0x341647f379787c12 (.n 0x341647f379647c1c .e .e) .e)))) (.n 0x341647f3d0f83812 (.n 0x341647f3a8f83812 (.n 0x341647f390f83812 (.n 0x341647f380f83812 (.n 0x341647f37984883e .e .e) .e) (.n 0x341647f3a8f8380e (.n 0x341647f398f83812 .e .e) .e)) (.n 0x341647f3b1407c1c (.n 0x341647f3b1307c1c (.n 0x341647f3a8f85c1c .e .e) .e) (.n 0x341647f3b9847c12 (.n 0x341647f3b1ac7c1c .e .e) .e))) (.n 0x341647f3e0f83812 (.n 0x341647f3e0f8240e (.n 0x341647f3e0f81c01 (.n 0x341647f3d1787c12 .e .e) .e) (.n 0x341647f3e0f8380f (.n 0x341647f3e0f8380e .e .e) .e)) (.n 0x341647f3e0f8720e (.n 0x341647f3e0f8641c (.n 0x341647f3e0f84e0e .e .e) .e) (.n 0x341647f3e1107c1c .e .e)))))

private def dead_6_c9 : BST :=
  (.n 0x3416487280f84e1c (.n 0x3416482260f8641c (.n 0x341647f3e1bc7c0e (.n 0x341647f3e1847c0f (.n 0x341647f3e1847c0e (.n 0x341647f3e1407c0e .e .e) .e) (.n 0x341647f3e184883e (.n 0x341647f3e1847c12 .e .e) .e)) (.n 0x3416480280f8641c (.n 0x341647f3f0f8641c (.n 0x341647f3e9847c12 .e .e) .e) (.n 0x34164813f8f8641c (.n 0x3416480308f84e12 .e .e) .e))) (.n 0x3416484378f83812 (.n 0x3416483378f83812 (.n 0x3416483308f84e12 (.n 0x3416483280f8641c .e .e) .e) (.n 0x3416484308f84e12 (.n 0x3416484280f8641c .e .e) .e)) (.n 0x3416485308f84e12 (.n 0x3416485281184e12 (.n 0x3416485280f8641c .e .e) .e) (.n 0x3416487260f84e1c (.n 0x3416485378f83812 .e .e) .e)))) (.n 0x3416487308f84e12 (.n 0x3416487280f8721c (.n 0x3416487280f87201 (.n 0x3416487280f8641c (.n 0x3416487280f85c1c .e .e) .e) (.n 0x3416487280f87212 (.n 0x3416487280f8720e .e .e) .e)) (.n 0x34164872c0f84e1c (.n 0x3416487281084e1c (.n 0x3416487280f87227 .e .e) .e) (.n 0x3416487308f84e0e (.n 0x3416487308f84e01 .e .e) .e))) (.n 0x3416487378f84e1c (.n 0x3416487378f83801 (.n 0x3416487309407c27 (.n 0x3416487308f84e1c .e .e) .e) (.n 0x3416487378f83812 (.n 0x3416487378f8380e .e .e) .e)) (.n 0x34164873f9847c27 (.n 0x34164873f9407c39 (.n 0x3416487379407c1c .e .e) .e) (.n 0x34164873f9bc7c1c .e .e)))))

private def dead_6_c10 : BST :=
  (.n 0x341648b280f8720e (.n 0x341648b280f84e1c (.n 0x341648b260f8641c (.n 0x34164893f0f84e1c (.n 0x3416489280f84e1c (.n 0x3416488280f8721c .e .e) .e) (.n 0x341648b260f84e1c (.n 0x341648a280f84e1c .e .e) .e)) (.n 0x341648b270f84e1c (.n 0x341648b268f84e1c (.n 0x341648b260f8721c .e .e) .e) (.n 0x341648b280f84c1c (.n 0x341648b278f84e1c .e .e) .e))) (.n 0x341648b280f8521c (.n 0x341648b280f84e22 (.n 0x341648b280f84e1e (.n 0x341648b280f84e1d .e .e) .e) (.n 0x341648b280f8501c (.n 0x341648b280f84e25 .e .e) .e)) (.n 0x341648b280f8581c (.n 0x341648b280f8561c (.n 0x341648b280f8541c .e .e) .e) (.n 0x341648b280f85c1c (.n 0x341648b280f85a1c .e .e) .e)))) (.n 0x341648b2b0f84e1c (.n 0x341648b281184e0d (.n 0x341648b280fc4e1c (.n 0x341648b280f87a27 (.n 0x341648b280f8741c .e .e) .e) (.n 0x341648b281084e1c (.n 0x341648b281044e1c .e .e) .e)) (.n 0x341648b281204e1c (.n 0x341648b2811c7c1c (.n 0x341648b281187c39 .e .e) .e) (.n 0x341648b2a8f84e1c (.n 0x341648b290f84e1c .e .e) .e))) (.n 0x341648b2f1307c27 (.n 0x341648b2f0f84e01 (.n 0x341648b2c0f84e1c (.n 0x341648b2b8f84e1c .e .e) .e) (.n 0x341648b2f0f84e1c (.n 0x341648b2f0f84e12 .e .e) .e)) (.n 0x341648b308f84e02 (.n 0x341648b308f84e01 (.n 0x341648b2f1407c27 .e .e) .e) (.n 0x341648b308f84e03 .e .e)))))

private def dead_6_c11 : BST :=
  (.n 0x341648b309247c27 (.n 0x341648b308f86401 (.n 0x341648b308f84e0c (.n 0x341648b308f84e07 (.n 0x341648b308f84e06 (.n 0x341648b308f84e05 .e .e) .e) (.n 0x341648b308f84e0a (.n 0x341648b308f84e08 .e .e) .e)) (.n 0x341648b308f84e1f (.n 0x341648b308f84e0e (.n 0x341648b308f84e0d .e .e) .e) (.n 0x341648b308f84e23 (.n 0x341648b308f84e20 .e .e) .e))) (.n 0x341648b308f8721c (.n 0x341648b308f86427 (.n 0x341648b308f8641c (.n 0x341648b308f86412 .e .e) .e) (.n 0x341648b308f87212 (.n 0x341648b308f87201 .e .e) .e)) (.n 0x341648b309107c27 (.n 0x341648b308f87627 (.n 0x341648b308f87227 .e .e) .e) (.n 0x341648b309187c27 .e .e)))) (.n 0x341648b379847c01 (.n 0x341648b311847c27 (.n 0x341648b309407c39 (.n 0x341648b309407c32 (.n 0x341648b309307c27 .e .e) .e) (.n 0x341648b309687c27 (.n 0x341648b3095c7c27 .e .e) .e)) (.n 0x341648b359307c1c (.n 0x341648b340f84e1c (.n 0x341648b320f84e1c .e .e) .e) (.n 0x341648b379307c1c (.n 0x341648b359407c1c .e .e) .e))) (.n 0x341648b3e1407c1c (.n 0x341648b379847c27 (.n 0x341648b379847c1c (.n 0x341648b379847c12 .e .e) .e) (.n 0x341648b3b9407c1c (.n 0x341648b37984a03e .e .e) .e)) (.n 0x341648b3e1847c1c (.n 0x341648b3e1847c12 (.n 0x341648b3e1847c01 .e .e) .e) (.n 0x341648b3e1847c27 .e .e)))))

private def dead_6_c12 : BST :=
  (.n 0x3416492459407c39 (.n 0x341648c459847c27 (.n 0x341648b3f9bcc23e (.n 0x341648b3f9847c32 (.n 0x341648b3f9787c27 (.n 0x341648b3f0f84e1c .e .e) .e) (.n 0x341648b3f9ac7c1c (.n 0x341648b3f9847c39 .e .e) .e)) (.n 0x341648b408f84e1c (.n 0x341648b3f9f0c23e (.n 0x341648b3f9f07c1c .e .e) .e) (.n 0x341648b411bc7c1c (.n 0x341648b411847c27 .e .e) .e))) (.n 0x34164913f8f84e12 (.n 0x341648f280f84e1c (.n 0x341648e280f84e1c (.n 0x341648d280f84e1c .e .e) .e) (.n 0x34164913f0f84e12 (.n 0x3416490280f84e1c .e .e) .e)) (.n 0x3416492358f83812 (.n 0x3416492260f87212 (.n 0x3416492260f8641c .e .e) .e) (.n 0x34164923f9f07c12 (.n 0x34164923f9847c32 .e .e) .e)))) (.n 0x3416499280f8641c (.n 0x3416495459847c27 (.n 0x34164933f8f84e12 (.n 0x3416492459bc7c1c (.n 0x3416492459847c27 .e .e) .e) (.n 0x3416494459847c27 (.n 0x34164943f9f07c12 .e .e) .e)) (.n 0x3416497308f84e12 (.n 0x3416497280f8641c (.n 0x3416496459847c27 .e .e) .e) (.n 0x3416498280f84e1c (.n 0x3416497378f83812 .e .e) .e))) (.n 0x341649a3f89c3812 (.n 0x3416499378f83812 (.n 0x3416499308f84e12 (.n 0x3416499281243812 .e .e) .e) (.n 0x341649a3f89c380e (.n 0x341649a3f09c3812 .e .e) .e)) (.n 0x341649a3f8c84e1c (.n 0x341649a3f8c83812 (.n 0x341649a3f8c83801 .e .e) .e) (.n 0x341649a3f8e43812 .e .e)))))

private def dead_6_c13 : BST :=
  (.n 0x341649b459847c27 (.n 0x341649a458f84e1c (.n 0x341649a3f9844e12 (.n 0x341649a3f940641c (.n 0x341649a3f930641c (.n 0x341649a3f9104e1c .e .e) .e) (.n 0x341649a3f9784e12 (.n 0x341649a3f9644e1c .e .e) .e)) (.n 0x341649a4109c3812 (.n 0x341649a3f9bc3812 (.n 0x341649a3f9ac3812 .e .e) .e) (.n 0x341649a4589c3812 (.n 0x341649a4589c3801 .e .e) .e))) (.n 0x341649b2811c3812 (.n 0x341649a459fc4e1c (.n 0x341649a459404e1c (.n 0x341649a459304e1c .e .e) .e) (.n 0x341649b280f44e12 (.n 0x341649a4909c3812 .e .e) .e)) (.n 0x341649b3f09c3812 (.n 0x341649b378ec3812 (.n 0x341649b308ec4e12 .e .e) .e) (.n 0x341649b4089c3812 .e .e)))) (.n 0x341649d438f84e1c (.n 0x341649d3f8f8720e (.n 0x341649d3f0f8641c (.n 0x341649c3f89c3812 (.n 0x341649b459bc7c1c .e .e) .e) (.n 0x341649d3f8f85c1c (.n 0x341649d3f1104e1c .e .e) .e)) (.n 0x341649d3f910721c (.n 0x341649d3f910641c (.n 0x341649d3f9084e1c .e .e) .e) (.n 0x341649d3f9bc881c (.n 0x341649d3f9848827 .e .e) .e))) (.n 0x341649d459bc7c1c (.n 0x341649d458f8721c (.n 0x341649d458f8641c (.n 0x341649d448f84e1c .e .e) .e) (.n 0x341649d459847c27 (.n 0x341649d459104e1c .e .e) .e)) (.n 0x341649f280f84e1c (.n 0x341649d4da2c4e1c (.n 0x341649d4d9fc641c .e .e) .e) (.n 0x34164a13f9084e1c .e .e)))))

private def dead_6_c14 : BST :=
  (.n 0x34164ad459847c27 (.n 0x34164a5459847c27 (.n 0x34164a53f8f8641c (.n 0x34164a3459847c27 (.n 0x34164a33f9bc7c1c (.n 0x34164a33f9847c27 .e .e) .e) (.n 0x34164a34ea2c4e1c (.n 0x34164a34e9fc4e1c .e .e) .e)) (.n 0x34164a53f9848827 (.n 0x34164a53f9104e1c (.n 0x34164a53f8f87212 .e .e) .e) (.n 0x34164a5458f84e1c (.n 0x34164a53f9f07c12 .e .e) .e))) (.n 0x34164a74d09c3812 (.n 0x34164a7260f8641c (.n 0x34164a63f8f83812 (.n 0x34164a63f0f83812 .e .e) .e) (.n 0x34164a7459847c27 (.n 0x34164a72f0f84e12 .e .e) .e)) (.n 0x34164ad260f84e1c (.n 0x34164ab3f8f8641c (.n 0x34164a83f8f83812 .e .e) .e) (.n 0x34164ad3f9bc7c1c (.n 0x34164ad260f8641c .e .e) .e)))) (.n 0x3416a7f378f83812 (.n 0x341687f280f8641c (.n 0x341667f308f84e12 (.n 0x341667f280f8641c (.n 0x34164ae459847c27 .e .e) .e) (.n 0x341668b280f84e1c (.n 0x341667f378f83812 .e .e) .e)) (.n 0x341688b280f84e1c (.n 0x341687f378f83812 (.n 0x341687f308f84e12 .e .e) .e) (.n 0x3416a7f308f84e12 (.n 0x3416a7f280f8641c .e .e) .e))) (.n 0x3416e7f280f8641c (.n 0x3416c7f308f84e12 (.n 0x3416c7f280f8641c (.n 0x3416a8b280f84e1c .e .e) .e) (.n 0x3416c8b280f84e1c (.n 0x3416c7f378f83812 .e .e) .e)) (.n 0x3416e8b280f84e1c (.n 0x3416e7f378f83812 (.n 0x3416e7f308f84e12 .e .e) .e) (.n 0x341707f280f8641c .e .e)))))

private def dead_6_c15 : BST :=
  (.n 0x34176ae3f9bc7c1c (.n 0x341767f308f84e01 (.n 0x341728b280f84e1c (.n 0x341727f280f8641c (.n 0x341708b280f84e1c (.n 0x341707f378f83812 .e .e) .e) (.n 0x341727f378f83812 (.n 0x341727f308f84e12 .e .e) .e)) (.n 0x341767f280f84e1c (.n 0x341767f260f84e1c (.n 0x341747f280f84e1c .e .e) .e) (.n 0x341767f280f8721c (.n 0x341767f280f8641c .e .e) .e))) (.n 0x341767f378f84e1c (.n 0x341767f309407c27 (.n 0x341767f308f84e1c (.n 0x341767f308f84e12 .e .e) .e) (.n 0x341767f378f83812 (.n 0x341767f378f83801 .e .e) .e)) (.n 0x341769d3f8f84e1c (.n 0x341768b280f84e1c (.n 0x341767f379407c1c .e .e) .e) (.n 0x34176ae3f9847c27 .e .e)))) (.n 0x3417c7f280f8721c (.n 0x3417c7f280f84e1c (.n 0x341787f280f84e1c (.n 0x34176b23f9bc7c1c (.n 0x34176b23f9847c27 .e .e) .e) (.n 0x3417c7f260f84e1c (.n 0x3417a7f280f84e1c .e .e) .e)) (.n 0x3417c7f280f87201 (.n 0x3417c7f280f8641c (.n 0x3417c7f280f85c1c .e .e) .e) (.n 0x3417c7f280f87212 (.n 0x3417c7f280f8720e .e .e) .e))) (.n 0x3417c7f308f84e1c (.n 0x3417c7f2c0f84e1c (.n 0x3417c7f281084e1c (.n 0x3417c7f280f87227 .e .e) .e) (.n 0x3417c7f308f84e12 (.n 0x3417c7f308f84e0e .e .e) .e)) (.n 0x3417c7f378f83812 (.n 0x3417c7f378f8380e (.n 0x3417c7f378f83801 .e .e) .e) (.n 0x3417c7f378f84e1c .e .e)))))

private def dead_6_c16 : BST :=
  (.n 0x341827f280f8501c (.n 0x341827e280f84e1c (.n 0x3417e7f280f84e1c (.n 0x3417c9d3f8f84e1c (.n 0x3417c8b280f84e1c (.n 0x3417c87280f84e1c .e .e) .e) (.n 0x3417cb23f9bc7c1c (.n 0x3417cb23f9407c39 .e .e) .e)) (.n 0x341824c1f0ec4e1c (.n 0x341807f280f84e1c (.n 0x3417e7f280f8721c .e .e) .e) (.n 0x341827e1f09c3812 (.n 0x341827e1f09c3801 .e .e) .e))) (.n 0x341827f278f84e1c (.n 0x341827f260f8721c (.n 0x341827f260f8641c (.n 0x341827f260f84e1c .e .e) .e) (.n 0x341827f270f84e1c (.n 0x341827f268f84e1c .e .e) .e)) (.n 0x341827f280f84e1d (.n 0x341827f280f84e1c (.n 0x341827f280f84c1c .e .e) .e) (.n 0x341827f280f84e25 (.n 0x341827f280f84e22 .e .e) .e)))) (.n 0x341827f281044e1c (.n 0x341827f280f85c1c (.n 0x341827f280f8561c (.n 0x341827f280f8541c (.n 0x341827f280f8521c .e .e) .e) (.n 0x341827f280f85a1c (.n 0x341827f280f8581c .e .e) .e)) (.n 0x341827f280f87a27 (.n 0x341827f280f8741c (.n 0x341827f280f8720e .e .e) .e) (.n 0x341827f281004e1c (.n 0x341827f280fc4e1c .e .e) .e))) (.n 0x341827f288f84e1c (.n 0x341827f2811c7c1c (.n 0x341827f281187c39 (.n 0x341827f281084e1c .e .e) .e) (.n 0x341827f28124461c (.n 0x341827f281204e1c .e .e) .e)) (.n 0x341827f2a8f84e1c (.n 0x341827f298f84e1c (.n 0x341827f290f84e1c .e .e) .e) (.n 0x341827f2b0f84e1c .e .e)))))

private def dead_6_c17 : BST :=
  (.n 0x341827f358f84e1c (.n 0x341827f308f87201 (.n 0x341827f308f84e0e (.n 0x341827f2f0f84e1c (.n 0x341827f2f0f84e12 (.n 0x341827f2f0f84e01 .e .e) .e) (.n 0x341827f2f1407c27 (.n 0x341827f2f1307c27 .e .e) .e)) (.n 0x341827f308f86412 (.n 0x341827f308f86401 (.n 0x341827f308f84e1f .e .e) .e) (.n 0x341827f308f86427 (.n 0x341827f308f8641c .e .e) .e))) (.n 0x341827f309407c32 (.n 0x341827f308f87227 (.n 0x341827f308f8721c (.n 0x341827f308f87212 .e .e) .e) (.n 0x341827f309187c27 (.n 0x341827f309107c27 .e .e) .e)) (.n 0x341827f340f84e1c (.n 0x341827f320f84e1c (.n 0x341827f309407c39 .e .e) .e) (.n 0x341827f358f83812 (.n 0x341827f358f83801 .e .e) .e)))) (.n 0x341827f378f8380a (.n 0x341827f378f83804 (.n 0x341827f378f83801 (.n 0x341827f359407c1c (.n 0x341827f359307c1c .e .e) .e) (.n 0x341827f378f83803 (.n 0x341827f378f83802 .e .e) .e)) (.n 0x341827f378f83807 (.n 0x341827f378f83806 (.n 0x341827f378f83805 .e .e) .e) (.n 0x341827f378f83809 (.n 0x341827f378f83808 .e .e) .e))) (.n 0x341827f378f8461c (.n 0x341827f378f8380e (.n 0x341827f378f8380d (.n 0x341827f378f8380c .e .e) .e) (.n 0x341827f378f8401c (.n 0x341827f378f83e1c .e .e) .e)) (.n 0x341827f378f8761c (.n 0x341827f378f8721c (.n 0x341827f378f8641c .e .e) .e) (.n 0x341827f379107c1c .e .e)))))

private def dead_6_c18 : BST :=
  (.n 0x3418287280f84e1c (.n 0x341827f3e1407c1c (.n 0x341827f3b9407c1c (.n 0x341827f379687c1c (.n 0x341827f379307c1c (.n 0x341827f379247c1c .e .e) .e) (.n 0x341827f379847c1c (.n 0x341827f379847c12 .e .e) .e)) (.n 0x341827f3e0f83812 (.n 0x341827f3e0f83801 (.n 0x341827f3b9bc7c1c .e .e) .e) (.n 0x341827f3e0f8721c (.n 0x341827f3e0f84e1c .e .e) .e))) (.n 0x34182813f8f84e1c (.n 0x341827f3e1bc7c1c (.n 0x341827f3e1847c1c (.n 0x341827f3e1847c12 .e .e) .e) (.n 0x3418280280f84e1c (.n 0x341827f3f0f84e1c .e .e) .e)) (.n 0x3418283280f84e1c (.n 0x34182823f9bc7c1c (.n 0x3418282260f84e1c .e .e) .e) (.n 0x3418285280f84e1c (.n 0x3418284280f84e1c .e .e) .e)))) (.n 0x34182923f9407c39 (.n 0x341828b308f84e1c (.n 0x341828b280f8721c (.n 0x341828b280f8641c (.n 0x341828b260f84e1c .e .e) .e) (.n 0x341828b308f84e12 (.n 0x341828b308f84e01 .e .e) .e)) (.n 0x341828b3f9847c27 (.n 0x341828b379407c1c (.n 0x341828b309407c27 .e .e) .e) (.n 0x3418292260f84e1c (.n 0x341828b3f9bc7c1c .e .e) .e))) (.n 0x341829a3f89c3812 (.n 0x3418297280f84e1c (.n 0x34182923f9bc7c1c (.n 0x34182923f9847c27 .e .e) .e) (.n 0x341829a3f89c3801 (.n 0x3418299280f84e1c .e .e) .e)) (.n 0x341829a3f9404e1c (.n 0x341829a3f9304e1c (.n 0x341829a3f8f84e1c .e .e) .e) (.n 0x341829b280ec4e1c .e .e)))))

private def dead_6_c19 : BST :=
  (.n 0x341847f280f84e1c (.n 0x34182ab3f8f84e1c (.n 0x341829d458f84e1c (.n 0x341829d3f8f8721c (.n 0x341829d3f8f8641c (.n 0x341829d3f0f84e1c .e .e) .e) (.n 0x341829d3f9bc7c1c (.n 0x341829d3f9104e1c .e .e) .e)) (.n 0x34182a7260f84e1c (.n 0x34182a53f8f84e1c (.n 0x341829d4d9fc4e1c .e .e) .e) (.n 0x34182a93f9bc7c1c (.n 0x34182a73f9bc7c1c .e .e) .e))) (.n 0x34182b23f9847c39 (.n 0x34182b23f0f84e1c (.n 0x34182ae3f9bc7c1c (.n 0x34182ab3f9bc7c1c .e .e) .e) (.n 0x34182b23f9847c32 (.n 0x34182b23f9787c27 .e .e) .e)) (.n 0x34182b2459847c27 (.n 0x34182b23f9f07c1c (.n 0x34182b23f9ac7c1c .e .e) .e) (.n 0x34182b24d1fc4e1c .e .e)))) (.n 0x341927f280f8641c (.n 0x341907f280f84e1c (.n 0x3418a7f280f84e1c (.n 0x341887f280f84e1c (.n 0x341867f280f84e1c .e .e) .e) (.n 0x3418e7f280f84e1c (.n 0x3418c7f280f84e1c .e .e) .e)) (.n 0x341927f280f84e12 (.n 0x341927f280f84e0e (.n 0x341927f260f84e12 .e .e) .e) (.n 0x341927f280f86412 (.n 0x341927f280f86401 .e .e) .e))) (.n 0x341927f378f83812 (.n 0x341927f281107c27 (.n 0x341927f280f87212 (.n 0x341927f280f86427 .e .e) .e) (.n 0x341927f378f82401 (.n 0x341927f308f84e12 .e .e) .e)) (.n 0x341928b280f84e01 (.n 0x341927f379407c12 (.n 0x341927f378f84e12 .e .e) .e) (.n 0x341928b280f84e12 .e .e)))))

private def dead_6_c20 : BST :=
  (.n 0x341967f281107c39 (.n 0x341967e1f09c3812 (.n 0x34192b23f9407c32 (.n 0x34192ae3f9407c32 (.n 0x341929d3f8f84e12 (.n 0x341928b3f9407c27 .e .e) .e) (.n 0x34192ae459407c27 (.n 0x34192ae3f9bc7c12 .e .e) .e)) (.n 0x34192bb3f9407c27 (.n 0x34192b2459407c27 (.n 0x34192b23f9bc7c12 .e .e) .e) (.n 0x341947f280f84e12 (.n 0x34192c13f9407c27 .e .e) .e))) (.n 0x341967f280f8720e (.n 0x341967f280f84e19 (.n 0x341967f260f87212 (.n 0x341967f260f8641c .e .e) .e) (.n 0x341967f280f8601c (.n 0x341967f280f85c1c .e .e) .e)) (.n 0x341967f280f87232 (.n 0x341967f280f87211 (.n 0x341967f280f8720f .e .e) .e) (.n 0x341967f2810c4e1c (.n 0x341967f281084e1c .e .e) .e)))) (.n 0x341967f378f8380e (.n 0x341967f308f8641c (.n 0x341967f308f84e11 (.n 0x341967f308f84e0e (.n 0x341967f2f0f84e12 .e .e) .e) (.n 0x341967f308f86412 (.n 0x341967f308f86401 .e .e) .e)) (.n 0x341967f309107c27 (.n 0x341967f308f87212 (.n 0x341967f308f86427 .e .e) .e) (.n 0x341967f358f83812 (.n 0x341967f309407c32 .e .e) .e))) (.n 0x341967f3e0f82401 (.n 0x341967f378f87212 (.n 0x341967f378f8641c (.n 0x341967f378f83811 .e .e) .e) (.n 0x341967f379847c12 (.n 0x341967f379107c1c .e .e) .e)) (.n 0x341967f3e0f87212 (.n 0x341967f3e0f84e12 (.n 0x341967f3e0f83812 .e .e) .e) (.n 0x341967f3e1407c12 .e .e)))))

private def dead_6_c21 : BST :=
  (.n 0x341969d3f8f8641c (.n 0x341968b308f84e1c (.n 0x341968b280f87201 (.n 0x341968a280f84e1c (.n 0x3419687280f84e1c (.n 0x341967f3e1bc7c12 .e .e) .e) (.n 0x341968b280f8641c (.n 0x341968b260f84e1c .e .e) .e)) (.n 0x341968b280f87227 (.n 0x341968b280f8721c (.n 0x341968b280f87212 .e .e) .e) (.n 0x341968b308f84e12 (.n 0x341968b308f84e01 .e .e) .e))) (.n 0x3419692260f84e12 (.n 0x341968b3f9407c39 (.n 0x341968b379407c1c (.n 0x341968b309407c27 .e .e) .e) (.n 0x341968b3f9bc7c1c (.n 0x341968b3f9847c27 .e .e) .e)) (.n 0x3419692459407c27 (.n 0x34196923f9bc7c12 (.n 0x34196923f9407c32 .e .e) .e) (.n 0x341969a3f89c3812 .e .e)))) (.n 0x341987f378f83812 (.n 0x34196b2459407c39 (.n 0x341969d458f84e1c (.n 0x341969d3f9104e1c (.n 0x341969d3f8f87212 .e .e) .e) (.n 0x34196b23f9f07c12 (.n 0x34196b23f9847c32 .e .e) .e)) (.n 0x34196c13f9bc7c1c (.n 0x34196c13f9407c39 (.n 0x34196b2459847c27 .e .e) .e) (.n 0x341987f308f84e12 (.n 0x341987f280f8641c .e .e) .e))) (.n 0x3419a8b280f84e1c (.n 0x3419a7f280f8641c (.n 0x34198c13f9bc7c1c (.n 0x341988b280f84e1c .e .e) .e) (.n 0x3419a7f378f83812 (.n 0x3419a7f308f84e12 .e .e) .e)) (.n 0x3419c7f378f83812 (.n 0x3419c7f308f84e12 (.n 0x3419c7f280f8641c .e .e) .e) (.n 0x3419c8b280f84e1c .e .e)))))

private def dead_6_c22 : BST :=
  (.n 0x35d647f280f8721c (.n 0x34d827f280f84e1c (.n 0x349a0c13f9bc7c1c (.n 0x3495c8b280f84e1c (.n 0x345648b280f84e1c (.n 0x345647f378f83812 .e .e) .e) (.n 0x349a0b2459847c27 (.n 0x349927f280f84e12 .e .e) .e)) (.n 0x34d647f308f84e12 (.n 0x34d647f281184e12 (.n 0x34d647f280f8641c .e .e) .e) (.n 0x34d648b280f84e1c (.n 0x34d647f378f83812 .e .e) .e))) (.n 0x35d647f280f84e1f (.n 0x35d5c7f280f84e1c (.n 0x355a07f280f84e1c (.n 0x351a07f280f84e1c .e .e) .e) (.n 0x35d647f280f84e1c (.n 0x35d647f260f84e1c .e .e) .e)) (.n 0x35d647f280f87201 (.n 0x35d647f280f8641c (.n 0x35d647f280f85c1c .e .e) .e) (.n 0x35d647f280f87212 (.n 0x35d647f280f8720e .e .e) .e)))) (.n 0x35d647f378f84e1c (.n 0x35d647f308f84e12 (.n 0x35d647f2c0f84e1c (.n 0x35d647f281084e1c (.n 0x35d647f280f87227 .e .e) .e) (.n 0x35d647f308f84e0e (.n 0x35d647f308f84e01 .e .e) .e)) (.n 0x35d647f378f83801 (.n 0x35d647f309407c27 (.n 0x35d647f308f84e1c .e .e) .e) (.n 0x35d647f378f83812 (.n 0x35d647f378f8380e .e .e) .e))) (.n 0x35d827f280f84e1c (.n 0x35d648b280f84e1c (.n 0x35d6487280f84e1c (.n 0x35d647f379407c1c .e .e) .e) (.n 0x35d7c7f280f84e1c (.n 0x35d649d3f8f84e1c .e .e) .e)) (.n 0x35da0b23f9847c27 (.n 0x35da0b23f9407c39 (.n 0x35d967f280f84e1c .e .e) .e) (.n 0x35da0b23f9bc7c1c .e .e)))))

private def dead_6_c23 : BST :=
  (.n 0x369a0c13f9bc7c1c (.n 0x365a0b23f9f07c1c (.n 0x365a0b23f0f84e1c (.n 0x365a0ae3f9bc7c1c (.n 0x365a0ae3f9847c27 (.n 0x3659a7f280f84e1c .e .e) .e) (.n 0x365a0b13f9bc7c1c (.n 0x365a0b13f9847c27 .e .e) .e)) (.n 0x365a0b23f9847c39 (.n 0x365a0b23f9847c32 (.n 0x365a0b23f9787c27 .e .e) .e) (.n 0x365a0b23f9bcc23e (.n 0x365a0b23f9ac7c1c .e .e) .e))) (.n 0x365a0c93f9407c27 (.n 0x365a0b24d1fc4e1c (.n 0x365a0b2459847c27 (.n 0x365a0b23f9f0c23e .e .e) .e) (.n 0x365a0c13f9bc7c1c (.n 0x365a0c13f9847c27 .e .e) .e)) (.n 0x365a0cb3f9bc7c1c (.n 0x365a0cb3f9847c27 (.n 0x365a0cb3f9407c39 .e .e) .e) (.n 0x369a0b23f9bc7c1c .e .e)))) (.n 0x375a0b23f9f07c12 (.n 0x375647f280f8640c (.n 0x375647f280f84e17 (.n 0x371647f280f84e1c (.n 0x36da07f280f84e12 .e .e) .e) (.n 0x375647f280f85812 (.n 0x375647f280f84e18 .e .e) .e)) (.n 0x375707f280f84e12 (.n 0x3756e7f280f84e12 (.n 0x375647f281044e12 .e .e) .e) (.n 0x375a0b23f9847c32 (.n 0x375827f280f84e0c .e .e) .e))) (.n 0x375a0cb3f9407c32 (.n 0x375a0c13f9407c39 (.n 0x375a0b2459847c27 (.n 0x375a0b2459407c39 .e .e) .e) (.n 0x375a0c13f9bc7c1c (.n 0x375a0c13f9847c27 .e .e) .e)) (.n 0x375b2b23f9407c39 (.n 0x375a0cb459407c27 (.n 0x375a0cb3f9bc7c12 .e .e) .e) (.n 0x375b2b23f9847c27 .e .e)))))

private def dead_6_c24 : BST :=
  (.n 0x381a0b23f9847c12 (.n 0x381a07f308f82401 (.n 0x37da07f280f84e1c (.n 0x379a07f308f84e12 (.n 0x379a07f280f8641c (.n 0x375b2cb3f9407c27 .e .e) .e) (.n 0x379a08b280f84e1c (.n 0x379a07f378f83812 .e .e) .e)) (.n 0x381a07f280f83812 (.n 0x381a07f280f8380e (.n 0x381a07f260f83812 .e .e) .e) (.n 0x381a07f281107c1c (.n 0x381a07f280f8641c .e .e) .e))) (.n 0x381a08b280f83812 (.n 0x381a07f309407c12 (.n 0x381a07f308f84e12 (.n 0x381a07f308f83812 .e .e) .e) (.n 0x381a08b280f83801 (.n 0x381a07f378f83812 .e .e) .e)) (.n 0x381a09d3f8f83812 (.n 0x381a08b3f9407c1c (.n 0x381a08b280f84e1c .e .e) .e) (.n 0x381a0ae459407c1c (.n 0x381a0ae3f9847c12 .e .e) .e)))) (.n 0x38da07f280f8481c (.n 0x381b2d03f9407c1c (.n 0x381a0c13f9407c1c (.n 0x381a0bb3f9407c1c (.n 0x381a0b2459407c1c .e .e) .e) (.n 0x381a47f280f83812 (.n 0x381a0c93f9407c12 .e .e) .e)) (.n 0x389b2d03f9407c1c (.n 0x389a07f280f83812 (.n 0x385a07f280f83812 .e .e) .e) (.n 0x38da07f260f8641c (.n 0x38da07e1f09c3812 .e .e) .e))) (.n 0x38da07f308f84612 (.n 0x38da07f280f8720e (.n 0x38da07f280f85c1c (.n 0x38da07f280f84a12 .e .e) .e) (.n 0x38da07f2f0f84e12 (.n 0x38da07f281084e1c .e .e) .e)) (.n 0x38da07f308f8641c (.n 0x38da07f308f86412 (.n 0x38da07f308f84e0e .e .e) .e) (.n 0x38da07f308f87212 .e .e)))))

private def dead_6_c25 : BST :=
  (.n 0x38da09d3f9104e1c (.n 0x38da08b280f8641c (.n 0x38da07f379847c12 (.n 0x38da07f378f8380e (.n 0x38da07f358f83812 (.n 0x38da07f340f83812 .e .e) .e) (.n 0x38da07f379107c1c (.n 0x38da07f378f8641c .e .e) .e)) (.n 0x38da087280f84e1c (.n 0x38da07f3e1847c12 (.n 0x38da07f3e0f83812 .e .e) .e) (.n 0x38da08b280f8461c (.n 0x38da08b260f84e1c .e .e) .e))) (.n 0x38da08b379407c1c (.n 0x38da08b308f84e12 (.n 0x38da08b308f84e01 (.n 0x38da08b280f8721c .e .e) .e) (.n 0x38da08b309407c27 (.n 0x38da08b308f84e1c .e .e) .e)) (.n 0x38da099280f83812 (.n 0x38da08b3f9bc7c1c (.n 0x38da08b3f9847c27 .e .e) .e) (.n 0x38da09d3f8f8641c (.n 0x38da09a3f89c3812 .e .e) .e)))) (.n 0x391a07f280f83812 (.n 0x38da0ad459407c1c (.n 0x38da0a73f9847c12 (.n 0x38da0a7260f83812 (.n 0x38da09d458f84e1c .e .e) .e) (.n 0x38da0ad3f9407c1c (.n 0x38da0a7459407c1c .e .e) .e)) (.n 0x38dae7f280f84e1c (.n 0x38da0c13f9bc7c1c (.n 0x38da0b2459847c27 .e .e) .e) (.n 0x38db2d03f9bc7c1c (.n 0x38db2d03f9847c27 .e .e) .e))) (.n 0x395827f280f84e1c (.n 0x395647f308f84e12 (.n 0x395647f281243812 (.n 0x395647f280f8641c .e .e) .e) (.n 0x395648b280f84e1c (.n 0x395647f378f83812 .e .e) .e)) (.n 0x399647f281203812 (.n 0x399647f280f84412 (.n 0x395c67f280f83812 .e .e) .e) (.n 0x399648b280f8401c .e .e)))))

private def dead_6_c26 : BST :=
  (.n 0x3ada07f308f84e1c (.n 0x3a1a0bb3f9407c1c (.n 0x3a1a07f280f83801 (.n 0x399a0c13f9bc7c1c (.n 0x399a0b2459847c27 (.n 0x3999c7f280f83812 .e .e) .e) (.n 0x399c6d0459407c1c (.n 0x399c6d03f9847c12 .e .e) .e)) (.n 0x3a1a07f280f8641c (.n 0x3a1a07f280f84e1c (.n 0x3a1a07f280f83812 .e .e) .e) (.n 0x3a1a0b23f9407c1c (.n 0x3a1a0ae3f9407c1c .e .e) .e))) (.n 0x3ada07f280f8461c (.n 0x3a9a07f280f85c1c (.n 0x3a9a07f280f84e1c (.n 0x3a1c0d03f9407c1c .e .e) .e) (.n 0x3ada07f260f8641c (.n 0x3ada07f260f84e1c .e .e) .e)) (.n 0x3ada07f280f8721c (.n 0x3ada07f280f8641c (.n 0x3ada07f280f84e1c .e .e) .e) (.n 0x3ada07f308f84e12 (.n 0x3ada07f280f8741c .e .e) .e)))) (.n 0x3ada09d3f8f8641c (.n 0x3ada07f378f8641c (.n 0x3ada07f378f83801 (.n 0x3ada07f308f8641c (.n 0x3ada07f308f86412 .e .e) .e) (.n 0x3ada07f378f84e1c (.n 0x3ada07f378f83812 .e .e) .e)) (.n 0x3ada08b280f84e1c (.n 0x3ada07f3b9407c1c (.n 0x3ada07f379407c1c .e .e) .e) (.n 0x3ada09d3f8f84e1c (.n 0x3ada08b280f8641c .e .e) .e))) (.n 0x3adccd03f9407c1c (.n 0x3ada0b23f9bc7c1c (.n 0x3ada0ad3f9407c1c (.n 0x3ada0a73f9407c1c .e .e) .e) (.n 0x3adc6d03f9bc7c1c (.n 0x3ada0c13f9bc7c1c .e .e) .e)) (.n 0x3b9d6d03f9407c1c (.n 0x3b9c6d03f9407c1c (.n 0x3b9a0b23f9bc7c1c .e .e) .e) (.n 0x3bda07f280f83812 .e .e)))))

private def dead_6_c27 : BST :=
  (.n 0x3e1a07f2809c3812 (.n 0x3cda07f378f83812 (.n 0x3c1a07f3e0f83812 (.n 0x3c1a07f308f84e12 (.n 0x3c1a07f280f8720e (.n 0x3c1a07f280f8641c .e .e) .e) (.n 0x3c1a07f378f83812 (.n 0x3c1a07f308f87212 .e .e) .e)) (.n 0x3c5a07f280f8641c (.n 0x3c1a08b280f8721c (.n 0x3c1a08b280f84e1c .e .e) .e) (.n 0x3cda07f308f84e12 (.n 0x3cda07f280f8641c .e .e) .e))) (.n 0x3dd647f378f83812 (.n 0x3dd644c1f09c3812 (.n 0x3d5a07f280f84e1c (.n 0x3cda08b280f84e1c .e .e) .e) (.n 0x3dd647f308f84e12 (.n 0x3dd647f280f8641c .e .e) .e)) (.n 0x3e1a07f2609c3812 (.n 0x3dd827f280f84e1c (.n 0x3dd648b280f84e1c .e .e) .e) (.n 0x3e1a07f2809c380e .e .e)))) (.n 0x3e1a07f3789c3812 (.n 0x3e1a07f281104e1c (.n 0x3e1a07f280c84e1c (.n 0x3e1a07f280c83812 (.n 0x3e1a07f280c83801 .e .e) .e) (.n 0x3e1a07f280f8641c (.n 0x3e1a07f280e43812 .e .e) .e)) (.n 0x3e1a07f308f84e12 (.n 0x3e1a07f3089c3812 (.n 0x3e1a07f3089c2401 .e .e) .e) (.n 0x3e1a07f378702401 (.n 0x3e1a07f309404e12 .e .e) .e))) (.n 0x3e1a08b3f9404e1c (.n 0x3e1a08b2809c3801 (.n 0x3e1a07f379403812 (.n 0x3e1a07f378f83812 .e .e) .e) (.n 0x3e1a08b280f84e1c (.n 0x3e1a08b2809c3812 .e .e) .e)) (.n 0x3e1a0ae3f9844e12 (.n 0x3e1a0ae3f940641c (.n 0x3e1a09d3f89c3812 .e .e) .e) (.n 0x3e1a0ae3f9bc3812 .e .e)))))

private def dead_6_c28 : BST :=
  (.n 0x3eda07f2709c3812 (.n 0x3e9b2d03f9404e1c (.n 0x3e1a0c13f9404e1c (.n 0x3e1a0b23f9bc3812 (.n 0x3e1a0b23f9844e12 (.n 0x3e1a0b23f940641c .e .e) .e) (.n 0x3e1a0bb3f9404e1c (.n 0x3e1a0b2459404e1c .e .e) .e)) (.n 0x3e1c0d03f9403812 (.n 0x3e1b2d03f9404e1c (.n 0x3e1a0c93f9404e12 .e .e) .e) (.n 0x3e9a07f2809c3812 (.n 0x3e5a07f2809c3812 .e .e) .e))) (.n 0x3eda07f2609c3812 (.n 0x3eda07e1f09c3812 (.n 0x3eda07e138702401 (.n 0x3eda04c1d89c3812 .e .e) .e) (.n 0x3eda07f2609c380e (.n 0x3eda07e2809c3812 .e .e) .e)) (.n 0x3eda07f260f8641c (.n 0x3eda07f260e43812 (.n 0x3eda07f260c84e1c .e .e) .e) (.n 0x3eda07f2689c3812 (.n 0x3eda07f261104e1c .e .e) .e)))) (.n 0x3eda07f2809c3817 (.n 0x3eda07f2809c3811 (.n 0x3eda07f2809c380e (.n 0x3eda07f280983812 (.n 0x3eda07f2789c3812 .e .e) .e) (.n 0x3eda07f2809c3810 (.n 0x3eda07f2809c380f .e .e) .e)) (.n 0x3eda07f2809c3814 (.n 0x3eda07f2809c3813 (.n 0x3eda07f2809c3812 .e .e) .e) (.n 0x3eda07f2809c3816 (.n 0x3eda07f2809c3815 .e .e) .e))) (.n 0x3eda07f2809c4412 (.n 0x3eda07f2809c381a (.n 0x3eda07f2809c3819 (.n 0x3eda07f2809c3818 .e .e) .e) (.n 0x3eda07f2809c421c (.n 0x3eda07f2809c3a12 .e .e) .e)) (.n 0x3eda07f280a03812 (.n 0x3eda07f2809c4a12 (.n 0x3eda07f2809c481c .e .e) .e) (.n 0x3eda07f280a43812 .e .e)))))

private def dead_6_c29 : BST :=
  (.n 0x3eda07f2812c4e1c (.n 0x3eda07f280e4641c (.n 0x3eda07f280c8461c (.n 0x3eda07f280b8380e (.n 0x3eda07f280b83801 (.n 0x3eda07f280b43812 .e .e) .e) (.n 0x3eda07f280b84e1c (.n 0x3eda07f280b83812 .e .e) .e)) (.n 0x3eda07f280e4380e (.n 0x3eda07f280e4240e (.n 0x3eda07f280e41c01 .e .e) .e) (.n 0x3eda07f280e44e0e (.n 0x3eda07f280e4380f .e .e) .e))) (.n 0x3eda07f28110721c (.n 0x3eda07f280f85c1c (.n 0x3eda07f280f44e12 (.n 0x3eda07f280f04e1c .e .e) .e) (.n 0x3eda07f281084e1c (.n 0x3eda07f280f8720e .e .e) .e)) (.n 0x3eda07f2811c3812 (.n 0x3eda07f281187212 (.n 0x3eda07f28118641c .e .e) .e) (.n 0x3eda07f28124641c .e .e)))) (.n 0x3eda07f2f0f84e12 (.n 0x3eda07f2c09c380e (.n 0x3eda07f2989c3812 (.n 0x3eda07f2909c3812 (.n 0x3eda07f2889c3812 .e .e) .e) (.n 0x3eda07f2b09c3812 (.n 0x3eda07f2a89c3812 .e .e) .e)) (.n 0x3eda07f2c9404e1c (.n 0x3eda07f2c9304e1c (.n 0x3eda07f2c09c3812 .e .e) .e) (.n 0x3eda07f2f09c3812 (.n 0x3eda07f2f09c2401 .e .e) .e))) (.n 0x3eda07f308c84e1c (.n 0x3eda07f3089c240d (.n 0x3eda07f2f1404e12 (.n 0x3eda07f2f1304e12 .e .e) .e) (.n 0x3eda07f3089c3e12 (.n 0x3eda07f3089c380e .e .e) .e)) (.n 0x3eda07f308e44e12 (.n 0x3eda07f308e43812 (.n 0x3eda07f308e42401 .e .e) .e) (.n 0x3eda07f308f84e0e .e .e)))))

private def dead_6_c30 : BST :=
  (.n 0x3eda07f378f8380e (.n 0x3eda07f3409c3812 (.n 0x3eda07f309107c27 (.n 0x3eda07f309104e01 (.n 0x3eda07f308f87212 (.n 0x3eda07f308f8641c .e .e) .e) (.n 0x3eda07f309104e1c (.n 0x3eda07f309104e12 .e .e) .e)) (.n 0x3eda07f309407212 (.n 0x3eda07f309244e12 (.n 0x3eda07f309184e12 .e .e) .e) (.n 0x3eda07f3209c3812 (.n 0x3eda07f309408827 .e .e) .e))) (.n 0x3eda07f3788c3812 (.n 0x3eda07f358f83812 (.n 0x3eda07f3589c3812 (.n 0x3eda07f358702401 .e .e) .e) (.n 0x3eda07f359403812 (.n 0x3eda07f359303812 .e .e) .e)) (.n 0x3eda07f378c83812 (.n 0x3eda07f378c83801 (.n 0x3eda07f3789c380e .e .e) .e) (.n 0x3eda07f378e43812 (.n 0x3eda07f378c84e1c .e .e) .e)))) (.n 0x3eda07f3e0e43812 (.n 0x3eda07f379183812 (.n 0x3eda07f379103812 (.n 0x3eda07f379103801 (.n 0x3eda07f378f8641c .e .e) .e) (.n 0x3eda07f379107c1c (.n 0x3eda07f379104e1c .e .e) .e)) (.n 0x3eda07f37940881c (.n 0x3eda07f37940641c (.n 0x3eda07f379243812 .e .e) .e) (.n 0x3eda07f3e09c3812 (.n 0x3eda07f379847c12 .e .e) .e))) (.n 0x3eda0842809c3812 (.n 0x3eda07f3f09c3812 (.n 0x3eda07f3e1847c12 (.n 0x3eda07f3e0f83812 .e .e) .e) (.n 0x3eda0813f89c3812 (.n 0x3eda0802809c3812 .e .e) .e)) (.n 0x3eda0872809c380e (.n 0x3eda0872809c3801 (.n 0x3eda0852809c3812 .e .e) .e) (.n 0x3eda0872809c3812 .e .e)))))

private def dead_6_c31 : BST :=
  (.n 0x3eda092459404e1c (.n 0x3eda08b379407c1c (.n 0x3eda08b281184e1c (.n 0x3eda08b280ec4e1c (.n 0x3eda08b260f84e1c (.n 0x3eda0873f9404e1c .e .e) .e) (.n 0x3eda08b280f8721c (.n 0x3eda08b280f8641c .e .e) .e)) (.n 0x3eda08b308f84e12 (.n 0x3eda08b308f84e01 (.n 0x3eda08b281244e1c .e .e) .e) (.n 0x3eda08b309407c27 (.n 0x3eda08b308f84e1c .e .e) .e))) (.n 0x3eda08b3f9bc7c1c (.n 0x3eda08b3f9844e1c (.n 0x3eda08b3f940721c (.n 0x3eda08b3f9304e1c .e .e) .e) (.n 0x3eda08b3f9bc4e1c (.n 0x3eda08b3f9847c27 .e .e) .e)) (.n 0x3eda0923f9407212 (.n 0x3eda0922609c3812 (.n 0x3eda08b411404e1c .e .e) .e) (.n 0x3eda0923f9844e12 .e .e)))) (.n 0x3eda09d3f8c84e1c (.n 0x3eda09b3f9bc3812 (.n 0x3eda09a3f89c3812 (.n 0x3eda0992809c3812 (.n 0x3eda0972809c3812 .e .e) .e) (.n 0x3eda09b3f9844e12 (.n 0x3eda09b3f940641c .e .e) .e)) (.n 0x3eda09d3f89c380e (.n 0x3eda09d3f09c3812 (.n 0x3eda09b459404e1c .e .e) .e) (.n 0x3eda09d3f8c83812 (.n 0x3eda09d3f8c83801 .e .e) .e))) (.n 0x3eda09d4589c3812 (.n 0x3eda09d3f9104e1c (.n 0x3eda09d3f8f8641c (.n 0x3eda09d3f8e43812 .e .e) .e) (.n 0x3eda09d4589c3801 (.n 0x3eda09d3f940641c .e .e) .e)) (.n 0x3eda09d459fc4e1c (.n 0x3eda09d459404e1c (.n 0x3eda09d458f84e1c .e .e) .e) (.n 0x3eda0a33f9404e1c .e .e)))))

private def dead_6_c32 : BST :=
  (.n 0x3eda0c13f9844e1c (.n 0x3eda0b23f9848827 (.n 0x3eda0ad3f9404e1c (.n 0x3eda0a73f9bc3812 (.n 0x3eda0a73f940641c (.n 0x3eda0a72609c3812 .e .e) .e) (.n 0x3eda0ab3f89c3812 (.n 0x3eda0a7459404e1c .e .e) .e)) (.n 0x3eda0b23f940720e (.n 0x3eda0b23f9405c1c (.n 0x3eda0b23f09c3812 .e .e) .e) (.n 0x3eda0b23f9847212 (.n 0x3eda0b23f9784e12 .e .e) .e))) (.n 0x3eda0b24e9fc641c (.n 0x3eda0b23f9bc881c (.n 0x3eda0b23f9bc641c (.n 0x3eda0b23f9ac3812 .e .e) .e) (.n 0x3eda0b2459847c27 (.n 0x3eda0b2439404e1c .e .e) .e)) (.n 0x3eda0be3f9404e1c (.n 0x3eda0bb3f9404e1c (.n 0x3eda0b24ea2c4e1c .e .e) .e) (.n 0x3eda0c13f940721c (.n 0x3eda0c13f9304e1c .e .e) .e)))) (.n 0x3edaeb23f9404e1c (.n 0x3eda27f2809c3812 (.n 0x3eda0c14e9fc4e1c (.n 0x3eda0c13f9bc7c1c (.n 0x3eda0c13f9bc4e1c .e .e) .e) (.n 0x3eda0cb3f9407212 (.n 0x3eda0c93f9404e12 .e .e) .e)) (.n 0x3edae7f2809c380e (.n 0x3edae7f2809c3801 (.n 0x3eda67f2809c3812 .e .e) .e) (.n 0x3edae7f280f84e1c (.n 0x3edae7f2809c3812 .e .e) .e))) (.n 0x3edb2d03f9bc4e1c (.n 0x3edb2d03f940721c (.n 0x3edb2d03f9304e1c (.n 0x3edaed03f9404e1c .e .e) .e) (.n 0x3edb2d03f9847c27 (.n 0x3edb2d03f9844e1c .e .e) .e)) (.n 0x3edb4d03f9404e1c (.n 0x3edb2d04e9fc4e1c (.n 0x3edb2d03f9bc7c1c .e .e) .e) (.n 0x3edba7f2809c240c .e .e)))))

private def dead_6_c33 : BST :=
  (.n 0x405a07f280f84e1c (.n 0x3f5a07f2809c3812 (.n 0x3edccd03f940641c (.n 0x3edc0d03f9403812 (.n 0x3edbad93f9404e1c (.n 0x3edbad03f9844e12 .e .e) .e) (.n 0x3edcc7f280803812 (.n 0x3edca7f2809c3812 .e .e) .e)) (.n 0x3eddcd03f9404e1c (.n 0x3edd6d03f9404e1c (.n 0x3edccd03f9bc3812 .e .e) .e) (.n 0x3f1a07f2809c3812 (.n 0x3edee7f2809c3812 .e .e) .e))) (.n 0x401a07f280f84e1c (.n 0x401a07f2809c3801 (.n 0x3fdf0d03f9404e1c (.n 0x3fda07f280f84e1c .e .e) .e) (.n 0x401a07f2809c3812 (.n 0x401a07f2809c380e .e .e) .e)) (.n 0x401a0be3f9404e1c (.n 0x401a0b23f9404e1c (.n 0x401a07f281084e1c .e .e) .e) (.n 0x405a07f260f84e1c (.n 0x401f6d03f9404e1c .e .e) .e)))) (.n 0x405a08b280f84e1c (.n 0x405a07f309107c27 (.n 0x405a07f281184e1c (.n 0x405a07f280f8721c (.n 0x405a07f280f8641c .e .e) .e) (.n 0x405a07f308f84e1c (.n 0x405a07f308f84e12 .e .e) .e)) (.n 0x405a07f378f84e1c (.n 0x405a07f378f83812 (.n 0x405a07f378f83801 .e .e) .e) (.n 0x405a07f379407c1c (.n 0x405a07f379107c1c .e .e) .e))) (.n 0x405a0b23f9bc7c1c (.n 0x405a09d3f8f84e1c (.n 0x405a09d3f89c3812 (.n 0x405a09d3f89c3801 .e .e) .e) (.n 0x405a09d3f9404e1c (.n 0x405a09d3f9104e1c .e .e) .e)) (.n 0x405a0c14e9fc4e1c (.n 0x405a0c13f9bc7c1c (.n 0x405a0b24e9fc4e1c .e .e) .e) (.n 0x405f6d03f9304e1c .e .e)))))

private def dead_6_c34 : BST :=
  (.n 0x4255c7f378f83812 (.n 0x411f6d03f9407212 (.n 0x411a07f280f8641c (.n 0x405f6d03f9bc4e1c (.n 0x405f6d03f9844e1c (.n 0x405f6d03f940721c .e .e) .e) (.n 0x405f6d04e9fc4e1c (.n 0x405f6d03f9bc7c1c .e .e) .e)) (.n 0x411a07f308f84e12 (.n 0x411a07f281104e1c (.n 0x411a07f280f87212 .e .e) .e) (.n 0x411a08b280f84e1c (.n 0x411a07f378f83812 .e .e) .e))) (.n 0x421a07f308f84e12 (.n 0x41da07f2809c3812 (.n 0x419a07f2809c3812 (.n 0x41202d03f9404e1c .e .e) .e) (.n 0x421a07f280f8641c (.n 0x421a07f2808c3812 .e .e) .e)) (.n 0x4255c7f280f8641c (.n 0x421a08b280f84e1c (.n 0x421a07f378f83812 .e .e) .e) (.n 0x4255c7f308f84e12 (.n 0x4255c7f281104e1c .e .e) .e)))) (.n 0x425a0c14e9fc4e1c (.n 0x425a0b23f9848827 (.n 0x425767f280f84e1c (.n 0x4255c9d3f89c3812 (.n 0x4255c8b280f84e1c .e .e) .e) (.n 0x425a0b23f09c3812 (.n 0x425927f280f84e12 .e .e) .e)) (.n 0x425a0b24e9fc641c (.n 0x425a0b2459847c27 (.n 0x425a0b23f9bc881c .e .e) .e) (.n 0x425a0c13f9bc7c1c (.n 0x425a0b24ea2c4e1c .e .e) .e))) (.n 0x425f6d03f9844e12 (.n 0x425b2b24e9fc4e1c (.n 0x425b2b23f9bc7c1c (.n 0x425b2b23f9847c27 .e .e) .e) (.n 0x425f6d03f940641c (.n 0x425c07f280f83812 .e .e) .e)) (.n 0x425f6d93f9404e1c (.n 0x425f6d0459404e1c (.n 0x425f6d03f9bc3812 .e .e) .e) (.n 0x42602d03f9404e1c .e .e)))))

private def dead_6_c35 : BST :=
  (.n 0x449a08b3f8f84e1c (.n 0x449a07f1f0c83801 (.n 0x431a0b24e9fc4e1c (.n 0x42df6d03f9404e1c (.n 0x42da07f280f8641c (.n 0x42da07f280f84e1c .e .e) .e) (.n 0x431a0b23f9bc7c1c (.n 0x431a0b23f9847c27 .e .e) .e)) (.n 0x439a07f1f09c3812 (.n 0x435f6d03f9404e1c (.n 0x431f6d03f9404e1c .e .e) .e) (.n 0x449a07f1f09c3812 (.n 0x449a07f1f09c380e .e .e) .e))) (.n 0x449a07f308f84e12 (.n 0x449a07f1f0e43812 (.n 0x449a07f1f0c84e1c (.n 0x449a07f1f0c83812 .e .e) .e) (.n 0x449a07f280f8641c (.n 0x449a07f220f84e1c .e .e) .e)) (.n 0x449a08b1f09c3812 (.n 0x449a08b1f09c3801 (.n 0x449a07f378f83812 .e .e) .e) (.n 0x449a08b280f84e1c .e .e)))) (.n 0x44a127f1f09c3812 (.n 0x449a0c13f8f84e1c (.n 0x449a0b23f8f8641c (.n 0x449a0ae458f84e1c (.n 0x449a0ae3f8f8641c .e .e) .e) (.n 0x449a0bb3f8f84e1c (.n 0x449a0b2458f84e1c .e .e) .e)) (.n 0x449c0d03f8f83812 (.n 0x449b2d03f8f84e1c (.n 0x449a0c93f8f84e12 .e .e) .e) (.n 0x449f6d03f89c3812 (.n 0x449f0d03f89c3812 .e .e) .e))) (.n 0x459a07f1f0c83801 (.n 0x455b2d03f8f84e1c (.n 0x455a07f1f09c3812 (.n 0x44da07f1f09c3812 .e .e) .e) (.n 0x459a07f1f09c3812 (.n 0x459a07f1f09c380e .e .e) .e)) (.n 0x459a07f1f0e43812 (.n 0x459a07f1f0c84e1c (.n 0x459a07f1f0c83812 .e .e) .e) (.n 0x459a07f220f84e1c .e .e)))))

private def dead_6_c36 : BST :=
  (.n 0x465a07f1f09c3811 (.n 0x459a0a71f09c3812 (.n 0x459a07f378f83812 (.n 0x459a07f2f0f84e12 (.n 0x459a07f2c8f84e1c (.n 0x459a07f280f8641c .e .e) .e) (.n 0x459a07f358f83812 (.n 0x459a07f308f84e12 .e .e) .e)) (.n 0x459a08b3f8f84e1c (.n 0x459a08b280f84e1c (.n 0x459a08b260f84e1c .e .e) .e) (.n 0x459a09a3f89c3812 (.n 0x459a0921f09c3812 .e .e) .e))) (.n 0x461a07f1f09c3812 (.n 0x459b2d03f8f84e1c (.n 0x459a0c13f8f84e1c (.n 0x459a0b23f8f8641c .e .e) .e) (.n 0x45da07f1f09c3812 (.n 0x459f6d03f89c3812 .e .e) .e)) (.n 0x465a07f1f09c380e (.n 0x465a07f1f0983812 (.n 0x465a07e1f09c3812 .e .e) .e) (.n 0x465a07f1f09c3810 (.n 0x465a07f1f09c380f .e .e) .e)))) (.n 0x465a07f1f09c3e0e (.n 0x465a07f1f09c3817 (.n 0x465a07f1f09c3814 (.n 0x465a07f1f09c3813 (.n 0x465a07f1f09c3812 .e .e) .e) (.n 0x465a07f1f09c3816 (.n 0x465a07f1f09c3815 .e .e) .e)) (.n 0x465a07f1f09c381a (.n 0x465a07f1f09c3819 (.n 0x465a07f1f09c3818 .e .e) .e) (.n 0x465a07f1f09c3c12 (.n 0x465a07f1f09c3a12 .e .e) .e))) (.n 0x465a07f1f0a43812 (.n 0x465a07f1f09c481c (.n 0x465a07f1f09c4412 (.n 0x465a07f1f09c421c .e .e) .e) (.n 0x465a07f1f0a03812 (.n 0x465a07f1f09c4a12 .e .e) .e)) (.n 0x465a07f1f0b03812 (.n 0x465a07f1f0ac3812 (.n 0x465a07f1f0a83812 .e .e) .e) (.n 0x465a07f1f0b43812 .e .e)))))

private def dead_6_c37 : BST :=
  (.n 0x465a07f1f0e4380f (.n 0x465a07f1f0c8380a (.n 0x465a07f1f0c83803 (.n 0x465a07f1f0b84e1c (.n 0x465a07f1f0b83812 (.n 0x465a07f1f0b8380e .e .e) .e) (.n 0x465a07f1f0c83802 (.n 0x465a07f1f0c83801 .e .e) .e)) (.n 0x465a07f1f0c83806 (.n 0x465a07f1f0c83805 (.n 0x465a07f1f0c83804 .e .e) .e) (.n 0x465a07f1f0c83808 (.n 0x465a07f1f0c83807 .e .e) .e))) (.n 0x465a07f1f0c8401c (.n 0x465a07f1f0c8380d (.n 0x465a07f1f0c8380c (.n 0x465a07f1f0c8380b .e .e) .e) (.n 0x465a07f1f0c83e1c (.n 0x465a07f1f0c8380e .e .e) .e)) (.n 0x465a07f1f0e4240e (.n 0x465a07f1f0e41c01 (.n 0x465a07f1f0c8461c .e .e) .e) (.n 0x465a07f1f0e4380e .e .e)))) (.n 0x465a07f2109c380e (.n 0x465a07f1f0f04e1c (.n 0x465a07f1f0e83812 (.n 0x465a07f1f0e4641c (.n 0x465a07f1f0e44e0e .e .e) .e) (.n 0x465a07f1f0ec641c (.n 0x465a07f1f0e8641c .e .e) .e)) (.n 0x465a07f2009c3812 (.n 0x465a07f1f89c3812 (.n 0x465a07f1f0f44e12 .e .e) .e) (.n 0x465a07f2109c3801 (.n 0x465a07f2089c3812 .e .e) .e))) (.n 0x465a07f230f8641c (.n 0x465a07f220f8641c (.n 0x465a07f210f84e1c (.n 0x465a07f2109c3812 .e .e) .e) (.n 0x465a07f2309c240d (.n 0x465a07f220f8721c .e .e) .e)) (.n 0x465a07f238f83812 (.n 0x465a07f231104e1c (.n 0x465a07f230f87212 .e .e) .e) (.n 0x465a07f2409c3812 .e .e)))))

private def dead_6_c38 : BST :=
  (.n 0x465a07f3e1847c12 (.n 0x465a07f308f86412 (.n 0x465a07f280f8720e (.n 0x465a07f258f8641c (.n 0x465a07f258f84e1c (.n 0x465a07f248f8641c .e .e) .e) (.n 0x465a07f280f85c1c (.n 0x465a07f260f8641c .e .e) .e)) (.n 0x465a07f2d0f8641c (.n 0x465a07f2c8f84e1c (.n 0x465a07f281084e1c .e .e) .e) (.n 0x465a07f308f84e0e (.n 0x465a07f2f0f84e12 .e .e) .e))) (.n 0x465a07f378f8641c (.n 0x465a07f309107c27 (.n 0x465a07f308f87212 (.n 0x465a07f308f8641c .e .e) .e) (.n 0x465a07f378f8380e (.n 0x465a07f358f83812 .e .e) .e)) (.n 0x465a07f3b8f83812 (.n 0x465a07f379847c12 (.n 0x465a07f379107c1c .e .e) .e) (.n 0x465a07f3e0f83812 (.n 0x465a07f3b8f8641c .e .e) .e)))) (.n 0x465a08b280f8721c (.n 0x465a0871f09c380e (.n 0x465a0841f09c3812 (.n 0x465a0823f8f8641c (.n 0x465a0801f09c3812 .e .e) .e) (.n 0x465a0871f09c3801 (.n 0x465a0851f09c3812 .e .e) .e)) (.n 0x465a0873f8f84e1c (.n 0x465a087280f84e1c (.n 0x465a0871f09c3812 .e .e) .e) (.n 0x465a08b280f8641c (.n 0x465a08b260f84e1c .e .e) .e))) (.n 0x465a08b378f83812 (.n 0x465a08b308f84e1c (.n 0x465a08b308f84e12 (.n 0x465a08b308f84e01 .e .e) .e) (.n 0x465a08b378f83801 (.n 0x465a08b309407c27 .e .e) .e)) (.n 0x465a08b3f8f8641c (.n 0x465a08b379407c1c (.n 0x465a08b378f84e1c .e .e) .e) (.n 0x465a08b3f8f8721c .e .e)))))

private def dead_6_c39 : BST :=
  (.n 0x465a0b2438f84e1c (.n 0x465a09d3f9104e1c (.n 0x465a0971f09c3812 (.n 0x465a0923f8f8641c (.n 0x465a08b410f84e1c (.n 0x465a08b3f9bc7c1c .e .e) .e) (.n 0x465a092458f84e1c (.n 0x465a0923f8f87212 .e .e) .e)) (.n 0x465a09b3f8f8641c (.n 0x465a09a3f89c3812 (.n 0x465a0991f09c3812 .e .e) .e) (.n 0x465a09d3f8f8641c (.n 0x465a09b458f84e1c .e .e) .e))) (.n 0x465a0ad3f8f8641c (.n 0x465a0a73f8f8641c (.n 0x465a0a33f8f84e1c (.n 0x465a09d458f84e1c .e .e) .e) (.n 0x465a0ad3f8f84e1c (.n 0x465a0a7458f84e1c .e .e) .e)) (.n 0x465a0b23f8f8720e (.n 0x465a0b23f8f85c1c (.n 0x465a0ae3f8f8641c .e .e) .e) (.n 0x465a0b23f9084e1c .e .e)))) (.n 0x465a4d03f8f8641c (.n 0x465a0c13f8f8721c (.n 0x465a0bb3f8f84e1c (.n 0x465a0b2459bc7c1c (.n 0x465a0b2459847c27 .e .e) .e) (.n 0x465a0c13f8f8641c (.n 0x465a0be3f8f84e1c .e .e) .e)) (.n 0x465a0cb3f8f8641c (.n 0x465a0c93f8f84e12 (.n 0x465a0c13f9bc7c1c .e .e) .e) (.n 0x465a27f1f09c3812 (.n 0x465a0cb3f8f87212 .e .e) .e))) (.n 0x465aeb23f8f84e1c (.n 0x465ae7f1f09c380e (.n 0x465ae7f1f09c3801 (.n 0x465a67f1f09c3812 .e .e) .e) (.n 0x465ae7f280f84e1c (.n 0x465ae7f1f09c3812 .e .e) .e)) (.n 0x465b2d03f8f8721c (.n 0x465b2d03f8f8641c (.n 0x465aed03f8f84e1c .e .e) .e) (.n 0x465b2d03f9847c27 .e .e)))))

private def dead_6_c40 : BST :=
  (.n 0x46602fb681fc4e1c (.n 0x465dcd03f8f8641c (.n 0x465c6d03f8f8641c (.n 0x465bad03f8f87212 (.n 0x465bad03f8f8641c (.n 0x465b4d03f8f84e1c .e .e) .e) (.n 0x465c0d03f8f83812 (.n 0x465bad93f8f84e1c .e .e) .e)) (.n 0x465d6d03f8f84e1c (.n 0x465ccd03f8f8641c (.n 0x465ca7f1f09c3812 .e .e) .e) (.n 0x465dcd03f8f84e1c (.n 0x465d6d03f8f8641c .e .e) .e))) (.n 0x465f6d03f8f8641c (.n 0x465f6d03f89c380e (.n 0x465f0d03f89c3812 (.n 0x465ee7f1f09c3812 .e .e) .e) (.n 0x465f6d03f8e43812 (.n 0x465f6d03f8c84e1c .e .e) .e)) (.n 0x465f6d0609fc4e1c (.n 0x465f6d0459fc4e1c (.n 0x465f6d03f9104e1c .e .e) .e) (.n 0x46602d03f8f84e1c (.n 0x465f6d9681fc4e1c .e .e) .e)))) (.n 0x491a07f260f84e1c (.n 0x471a07f1f09c3812 (.n 0x46612d93f8f84e1c (.n 0x46612d03f9104e1c (.n 0x46612d03f8f8641c .e .e) .e) (.n 0x469a07f1f09c3812 (.n 0x46618d03f8f84e1c .e .e) .e)) (.n 0x48da07f1f09c380e (.n 0x47da07f1f09c3812 (.n 0x479a07f1f09c3812 .e .e) .e) (.n 0x48da0be3f8f84e1c (.n 0x48da07f1f09c3812 .e .e) .e))) (.n 0x495a08b280f84e1c (.n 0x495a07f280f8641c (.n 0x4922cd03f8f84e1c (.n 0x491a07f280f84e1c .e .e) .e) (.n 0x495a07f378f83812 (.n 0x495a07f308f84e12 .e .e) .e)) (.n 0x4a9a07f1f09c2401 (.n 0x49632d03f8f8641c (.n 0x495a0c13f9bc7c1c .e .e) .e) (.n 0x4a9a07f1f09c3812 .e .e)))))

private def dead_6_c41 : BST :=
  (.n 0x4b1a07f308f8641c (.n 0x4b1a07f1f0c83812 (.n 0x4ada07f1f09c3812 (.n 0x4a9a0b23f8f84e12 (.n 0x4a9a0ae3f8f84e12 (.n 0x4a9a07f308f84e12 .e .e) .e) (.n 0x4aa24d03f8f84e12 (.n 0x4a9a0c93f8f84e12 .e .e) .e)) (.n 0x4b1a07f1f09c3811 (.n 0x4b1a07f1f09c380e (.n 0x4ada07f2f0f84e12 .e .e) .e) (.n 0x4b1a07f1f0c83801 (.n 0x4b1a07f1f09c3812 .e .e) .e))) (.n 0x4b1a07f280f8641c (.n 0x4b1a07f1f0e43812 (.n 0x4b1a07f1f0e42401 (.n 0x4b1a07f1f0c84e1c .e .e) .e) (.n 0x4b1a07f220f84e1c (.n 0x4b1a07f1f0e44e12 .e .e) .e)) (.n 0x4b1a07f308f84e11 (.n 0x4b1a07f308f84e0e (.n 0x4b1a07f280f87212 .e .e) .e) (.n 0x4b1a07f308f86412 (.n 0x4b1a07f308f84e12 .e .e) .e)))) (.n 0x4b1a08b308f84e12 (.n 0x4b1a07f3e0f83812 (.n 0x4b1a07f378f83812 (.n 0x4b1a07f309107c27 (.n 0x4b1a07f308f87212 .e .e) .e) (.n 0x4b1a07f3e0f82401 (.n 0x4b1a07f379847c12 .e .e) .e)) (.n 0x4b1a07f3e1847c12 (.n 0x4b1a07f3e1407c12 (.n 0x4b1a07f3e0f84e12 .e .e) .e) (.n 0x4b1a08b308f84e01 (.n 0x4b1a08b280f84e1c .e .e) .e))) (.n 0x4b1a0943f8f84e12 (.n 0x4b1a08b3f8f84e1c (.n 0x4b1a08b309407c27 (.n 0x4b1a08b308f84e1c .e .e) .e) (.n 0x4b1a0923f8f84e12 (.n 0x4b1a08b3f9847c27 .e .e) .e)) (.n 0x4b1a0b23f9f07c12 (.n 0x4b1a0b23f8f87212 (.n 0x4b1a0b23f8f8641c .e .e) .e) (.n 0x4b1a0b2459847c27 .e .e)))))

private def dead_6_c42 : BST :=
  (.n 0x4c9f67f2609c3812 (.n 0x4c9647f260f8641c (.n 0x4b1f6d03f89c3812 (.n 0x4b1b2d03f8f84e1c (.n 0x4b1a0cb3f8f87212 (.n 0x4b1a0cb3f8f8641c .e .e) .e) (.n 0x4b1bad03f8f84e12 (.n 0x4b1b2d03f9847c27 .e .e) .e)) (.n 0x4b5a07f308f84e12 (.n 0x4b232d03f8f87212 (.n 0x4b232d03f8f8641c .e .e) .e) (.n 0x4c5a07f1f09c3812 (.n 0x4bda07f1f09c3812 .e .e) .e))) (.n 0x4c9647f378f83812 (.n 0x4c9647f2f0f84e12 (.n 0x4c9647f2c8f84e1c (.n 0x4c9647f280f8641c .e .e) .e) (.n 0x4c9647f358f83812 (.n 0x4c9647f308f84e12 .e .e) .e)) (.n 0x4c9649a3f89c3812 (.n 0x4c9648b280f84e1c (.n 0x4c9648b260f84e1c .e .e) .e) (.n 0x4c9827f280f84e1c (.n 0x4c9827f260f84e1c .e .e) .e)))) (.n 0x4ce32d93f8f84e1c (.n 0x4cda0c13f9bc7c1c (.n 0x4ca327f1f09c3812 (.n 0x4ca2c7f1f09c3812 (.n 0x4c9f67f2809c3812 .e .e) .e) (.n 0x4cda0b2459bc7c1c (.n 0x4cda0b2459847c27 .e .e) .e)) (.n 0x4cdf6d93f9404e1c (.n 0x4cdb2b23f9bc7c1c (.n 0x4cdb2b23f9847c27 .e .e) .e) (.n 0x4ce32d0458f84e1c (.n 0x4ce32d03f8f8641c .e .e) .e))) (.n 0x4e5a07f1f09c3812 (.n 0x4e1a0b2459847c27 (.n 0x4e1a0b23f9f07c12 (.n 0x4d232d03f8f8641c .e .e) .e) (.n 0x4e258d03f8f84e12 (.n 0x4e1b2b23f9847c27 .e .e) .e)) (.n 0x4f1a07f280f83812 (.n 0x4f1a07f1f09c3812 (.n 0x4f1a07f1f0702401 .e .e) .e) (.n 0x4f1a07f378f83812 .e .e)))))

private def dead_6_c43 : BST :=
  (.n 0x501a08b280f84e1c (.n 0x501a07f1f0e43812 (.n 0x501a07f1f08c3812 (.n 0x4f224d03f8f83812 (.n 0x4f1c0d03f8f83812 (.n 0x4f1a0b23f8f83812 .e .e) .e) (.n 0x4fda07f358f83812 (.n 0x4fda07f1f09c3812 .e .e) .e)) (.n 0x501a07f1f0c83801 (.n 0x501a07f1f09c3812 (.n 0x501a07f1f09c380e .e .e) .e) (.n 0x501a07f1f0c84e1c (.n 0x501a07f1f0c83812 .e .e) .e))) (.n 0x501a07f378f8641c (.n 0x501a07f308f84e12 (.n 0x501a07f280f8641c (.n 0x501a07f220f84e1c .e .e) .e) (.n 0x501a07f378f83812 (.n 0x501a07f378f8380e .e .e) .e)) (.n 0x501a07f3b8f83812 (.n 0x501a07f379847c12 (.n 0x501a07f379107c1c .e .e) .e) (.n 0x501a07f3e0f83812 .e .e)))) (.n 0x501ccd03f8f83812 (.n 0x501a0b23f8f8641c (.n 0x501a08b3f9bc7c1c (.n 0x501a08b3f8f84e1c (.n 0x501a08b379407c1c .e .e) .e) (.n 0x501a0a93f8f83812 (.n 0x501a0a73f8f83812 .e .e) .e)) (.n 0x501b2d03f8f84e1c (.n 0x501a0c13f9bc7c1c (.n 0x501a0c13f8f84e1c .e .e) .e) (.n 0x501c6d03f8f8641c (.n 0x501b2d03f9bc7c1c .e .e) .e))) (.n 0x521a07f280f8641c (.n 0x50232d03f8f8641c (.n 0x501f6d03f89c3812 (.n 0x501d6d03f8f84e1c .e .e) .e) (.n 0x50e80d03f8f83812 (.n 0x50da0c13f9bc7c1c .e .e) .e)) (.n 0x52232d03f8f8641c (.n 0x521a0c13f9bc7c1c (.n 0x521a07f378f83812 .e .e) .e) (.n 0x531a07f1f09c3812 .e .e)))))

private def dead_6_c44 : BST :=
  (.n 0x549a0c13f9bc7c1c (.n 0x539a0c1280f84e1c (.n 0x539a0ae308f84e12 (.n 0x531a07f3e0f83812 (.n 0x531a07f378f83812 (.n 0x531a07f308f84e12 .e .e) .e) (.n 0x539a0ae280f8641c (.n 0x531a07f3e1847c12 .e .e) .e)) (.n 0x539a0b2308f84e12 (.n 0x539a0b2280f8641c (.n 0x539a0ae378f83812 .e .e) .e) (.n 0x539a0bb280f84e1c (.n 0x539a0b2378f83812 .e .e) .e))) (.n 0x53a32d01f09c3812 (.n 0x539f0d02809c3812 (.n 0x539c0d0280f83812 (.n 0x539a0c9280f84e12 .e .e) .e) (.n 0x53a24d01f09c3812 (.n 0x539f6d02809c3812 .e .e) .e)) (.n 0x545a07f1f09c3812 (.n 0x541a07f1f09c3812 (.n 0x541a07e1f09c3812 .e .e) .e) (.n 0x549a0b2459bc7c1c (.n 0x549a0b2459847c27 .e .e) .e)))) (.n 0x565647e1f09c3812 (.n 0x559a0b23f9bc7c1c (.n 0x551a0ae280f84e1c (.n 0x54e32d03f8f8641c (.n 0x54a32d03f8f8641c .e .e) .e) (.n 0x551a0bb280f84e1c (.n 0x551a0b2280f84e1c .e .e) .e)) (.n 0x559f6d03f9404e1c (.n 0x559a0c13f9bc7c1c (.n 0x559a0b2459847c27 .e .e) .e) (.n 0x56564501f09c3812 (.n 0x55a32d03f8f84e1c .e .e) .e))) (.n 0x5695c501f0e43812 (.n 0x5695c501f09c380e (.n 0x5695c4c1f09c3812 (.n 0x565649d1f09c3812 .e .e) .e) (.n 0x5695c501f0c84e1c (.n 0x5695c501f09c3812 .e .e) .e)) (.n 0x5695c611f09c3812 (.n 0x5695c611f09c2401 (.n 0x5695c50220f84e1c .e .e) .e) (.n 0x5695c61280f84e12 .e .e)))))

private def dead_6_c45 : BST :=
  (.n 0x56964501f09c3812 (.n 0x569644c1f0c84e1c (.n 0x5695c9d1f09c3812 (.n 0x5695c7f308f84e12 (.n 0x5695c6f280f83812 (.n 0x5695c6f1f09c3812 .e .e) .e) (.n 0x5695c8b280f84e1c (.n 0x5695c7f378f83812 .e .e) .e)) (.n 0x56962501f09c3812 (.n 0x56960501f09c3812 (.n 0x5695e501f09c3812 .e .e) .e) (.n 0x569644c1f09c3812 (.n 0x569644c1f09c380e .e .e) .e))) (.n 0x56964501f0983812 (.n 0x569644d1f09c3812 (.n 0x569644c220f84e1c (.n 0x569644c1f0e43812 .e .e) .e) (.n 0x569644f1f09c3812 (.n 0x569644e1f09c3812 .e .e) .e)) (.n 0x56964501f09c3810 (.n 0x56964501f09c380f (.n 0x56964501f09c380e .e .e) .e) (.n 0x56964501f09c3811 .e .e)))) (.n 0x56964501f09c4412 (.n 0x56964501f09c3818 (.n 0x56964501f09c3815 (.n 0x56964501f09c3814 (.n 0x56964501f09c3813 .e .e) .e) (.n 0x56964501f09c3817 (.n 0x56964501f09c3816 .e .e) .e)) (.n 0x56964501f09c3a12 (.n 0x56964501f09c381a (.n 0x56964501f09c3819 .e .e) .e) (.n 0x56964501f09c421c (.n 0x56964501f09c3c12 .e .e) .e))) (.n 0x56964501f0b03812 (.n 0x56964501f0a03812 (.n 0x56964501f09c4a12 (.n 0x56964501f09c481c .e .e) .e) (.n 0x56964501f0ac3812 (.n 0x56964501f0a83812 .e .e) .e)) (.n 0x56964501f0b8380e (.n 0x56964501f0b83801 (.n 0x56964501f0b43812 .e .e) .e) (.n 0x56964501f0b83812 .e .e)))))

private def dead_6_c46 : BST :=
  (.n 0x5696450248f8641c (.n 0x56964502089c3812 (.n 0x56964501f0e44e0e (.n 0x56964501f0e4240e (.n 0x56964501f0e41c01 (.n 0x56964501f0c8401c .e .e) .e) (.n 0x56964501f0e4380f (.n 0x56964501f0e4380e .e .e) .e)) (.n 0x56964501f0f44e12 (.n 0x56964501f0f04e1c (.n 0x56964501f0e4641c .e .e) .e) (.n 0x56964502009c3812 (.n 0x56964501f89c3812 .e .e) .e))) (.n 0x56964502309c240d (.n 0x56964502109c3812 (.n 0x56964502109c380e (.n 0x56964502109c3801 .e .e) .e) (.n 0x5696450220f8721c (.n 0x5696450210f84e1c .e .e) .e)) (.n 0x5696450238f83812 (.n 0x5696450231104e1c (.n 0x5696450230f87212 .e .e) .e) (.n 0x56964502488c3812 (.n 0x56964502409c3812 .e .e) .e)))) (.n 0x569645e1f09c2401 (.n 0x56964551f09c3812 (.n 0x56964521f09c3812 (.n 0x56964511f09c3812 (.n 0x5696450258f84e1c .e .e) .e) (.n 0x56964541f09c3812 (.n 0x56964531f09c3812 .e .e) .e)) (.n 0x56964581f09c3812 (.n 0x56964581f09c380e (.n 0x56964561f09c3812 .e .e) .e) (.n 0x5696459280f84e1c (.n 0x5696459260f84e1c .e .e) .e))) (.n 0x56964611f09c2402 (.n 0x569645e280f84e12 (.n 0x569645e260f84e12 (.n 0x569645e1f09c3812 .e .e) .e) (.n 0x56964611f09c2401 (.n 0x56964611f09c1c01 .e .e) .e)) (.n 0x56964611f09c2405 (.n 0x56964611f09c2404 (.n 0x56964611f09c2403 .e .e) .e) (.n 0x56964611f09c2406 .e .e)))))

private def dead_6_c47 : BST :=
  (.n 0x5696461280f87212 (.n 0x56964611f0e42401 (.n 0x56964611f09c380e (.n 0x56964611f09c240c (.n 0x56964611f09c240a (.n 0x56964611f09c2408 .e .e) .e) (.n 0x56964611f09c240e (.n 0x56964611f09c240d .e .e) .e)) (.n 0x56964611f09c4612 (.n 0x56964611f09c4012 (.n 0x56964611f09c3e12 .e .e) .e) (.n 0x56964611f0c84e1c (.n 0x56964611f0c84e12 .e .e) .e))) (.n 0x5696461220f84e1c (.n 0x56964611f0ec4e12 (.n 0x56964611f0e44e12 (.n 0x56964611f0e43812 .e .e) .e) (.n 0x5696461220f84e12 (.n 0x5696461220f84e01 .e .e) .e)) (.n 0x5696461260f84e12 (.n 0x5696461248f84e12 (.n 0x5696461230f84e12 .e .e) .e) (.n 0x5696461280f84e0e .e .e)))) (.n 0x569646f1f0701c01 (.n 0x56964641f09c3812 (.n 0x56964612d0f84e12 (.n 0x56964612a0f84e12 (.n 0x5696461281107c27 .e .e) .e) (.n 0x56964631f09c3812 (.n 0x5696462308f84e12 .e .e) .e)) (.n 0x569646b1f09c3812 (.n 0x569646b1f0702401 (.n 0x56964681f09c3812 .e .e) .e) (.n 0x569646b280f83812 (.n 0x569646b260f83812 .e .e) .e))) (.n 0x569646f1f0702406 (.n 0x569646f1f0702403 (.n 0x569646f1f0702402 (.n 0x569646f1f0702401 .e .e) .e) (.n 0x569646f1f0702405 (.n 0x569646f1f0702404 .e .e) .e)) (.n 0x569646f1f070240a (.n 0x569646f1f0702408 (.n 0x569646f1f0702407 .e .e) .e) (.n 0x569646f1f070240c .e .e)))))

private def dead_6_c48 : BST :=
  (.n 0x569646f309407c12 (.n 0x569646f220f83812 (.n 0x569646f1f0c83801 (.n 0x569646f1f0803812 (.n 0x569646f1f07c3812 (.n 0x569646f1f070240e .e .e) .e) (.n 0x569646f1f09c380e (.n 0x569646f1f08c3812 .e .e) .e)) (.n 0x569646f1f0e43812 (.n 0x569646f1f0c84e1c (.n 0x569646f1f0c83812 .e .e) .e) (.n 0x569646f220f83801 (.n 0x569646f1f0ec3812 .e .e) .e))) (.n 0x569646f280f8641c (.n 0x569646f248f83812 (.n 0x569646f230f83812 (.n 0x569646f220f84e1c .e .e) .e) (.n 0x569646f280f8380e (.n 0x569646f260f83812 .e .e) .e)) (.n 0x569646f308f82401 (.n 0x569646f2d0f83812 (.n 0x569646f281107c1c .e .e) .e) (.n 0x569646f308f84e12 (.n 0x569646f308f83812 .e .e) .e)))) (.n 0x569647e1f09c3812 (.n 0x569647c280f83812 (.n 0x569647c1f0702401 (.n 0x5696477378f83812 (.n 0x569646f318f83812 .e .e) .e) (.n 0x569647c1f0e43812 (.n 0x569647c1f09c3812 .e .e) .e)) (.n 0x569647c308f84e12 (.n 0x569647c308f83812 (.n 0x569647c308f82401 .e .e) .e) (.n 0x569647c378f83812 (.n 0x569647c309407c12 .e .e) .e))) (.n 0x569647f308f87212 (.n 0x569647f281084e1c (.n 0x569647f280f8720e (.n 0x569647f280f85c1c .e .e) .e) (.n 0x569647f308f84e0e (.n 0x569647f2f0f84e12 .e .e) .e)) (.n 0x569647f378f8380e (.n 0x569647f358f83812 (.n 0x569647f309107c27 .e .e) .e) (.n 0x569647f378f8641c .e .e)))))

private def dead_6_c49 : BST :=
  (.n 0x569649a138702401 (.n 0x569648b308f84e1c (.n 0x5696482378f83812 (.n 0x569647f3e1847c12 (.n 0x569647f3e0f83812 (.n 0x569647f379847c12 .e .e) .e) (.n 0x5696482308f84e12 (.n 0x56964811f09c3812 .e .e) .e)) (.n 0x569648b280f8721c (.n 0x569648b260f84e1c (.n 0x5696487280f84e1c .e .e) .e) (.n 0x569648b308f84e12 (.n 0x569648b308f84e01 .e .e) .e))) (.n 0x569648b3f9847c27 (.n 0x569648b378f83812 (.n 0x569648b378f83801 (.n 0x569648b309407c27 .e .e) .e) (.n 0x569648b379407c1c (.n 0x569648b378f84e1c .e .e) .e)) (.n 0x5696492308f84e12 (.n 0x5696492280f87212 (.n 0x569648b3f9bc7c1c .e .e) .e) (.n 0x5696494308f84e12 (.n 0x5696492378f83812 .e .e) .e)))) (.n 0x569649d220f84e1c (.n 0x569649b378f83812 (.n 0x569649a2809c3812 (.n 0x569649a2609c3812 (.n 0x569649a1f09c3812 .e .e) .e) (.n 0x569649b308f84e12 (.n 0x569649a3f89c3812 .e .e) .e)) (.n 0x569649d1f0e43812 (.n 0x569649d1f0c84e1c (.n 0x569649d1f09c380e .e .e) .e) (.n 0x569649d2209c3812 (.n 0x569649d2209c3801 .e .e) .e))) (.n 0x569649d4d89c3812 (.n 0x569649d378f83812 (.n 0x569649d308f84e12 (.n 0x569649d281104e1c .e .e) .e) (.n 0x569649d458f84e1c (.n 0x569649d3f9104e1c .e .e) .e)) (.n 0x56964a5308f84e12 (.n 0x56964a51f09c3812 (.n 0x56964a3280f84e1c .e .e) .e) (.n 0x56964a7308f84e12 .e .e)))))

private def dead_6_c50 : BST :=
  (.n 0x56982b2308f84e1c (.n 0x56972501f09c3812 (.n 0x56964ae378f83812 (.n 0x56964ab378f83812 (.n 0x56964ab1f09c3812 (.n 0x56964a9378f83812 .e .e) .e) (.n 0x56964ae308f84e12 (.n 0x56964ad280f84e1c .e .e) .e)) (.n 0x5696a501f09c3812 (.n 0x56968501f09c3812 (.n 0x56966501f09c3812 .e .e) .e) (.n 0x56970501f09c3812 (.n 0x5696e501f09c3812 .e .e) .e))) (.n 0x5697c7f280f84e1c (.n 0x5697c501f09c3801 (.n 0x56976b2280f84e1c (.n 0x56976ae280f84e1c .e .e) .e) (.n 0x5697c501f09c3812 (.n 0x5697c501f09c380e .e .e) .e)) (.n 0x56982b2260f84e1c (.n 0x56982ae280f84e1c (.n 0x5697cb2280f84e1c .e .e) .e) (.n 0x56982b2308f84e12 (.n 0x56982b2280f8721c .e .e) .e)))) (.n 0x569964c1f09c3812 (.n 0x56982b24e8f84e1c (.n 0x56982b2378f84e1c (.n 0x56982b2378f83812 (.n 0x56982b2378f83801 .e .e) .e) (.n 0x56982b23f9bc7c1c (.n 0x56982b2379407c1c .e .e) .e)) (.n 0x569927f280f84e12 (.n 0x56992501f09c3812 (.n 0x56992501f09c2401 .e .e) .e) (.n 0x56992b2280f84e12 (.n 0x56992ae280f84e12 .e .e) .e))) (.n 0x56996501f0e44e12 (.n 0x56996501f0c84e1c (.n 0x56996501f09c3811 (.n 0x56996501f09c380e .e .e) .e) (.n 0x56996501f0e43812 (.n 0x56996501f0e42401 .e .e) .e)) (.n 0x56996611f09c3812 (.n 0x56996611f09c2401 (.n 0x5699650220f84e1c .e .e) .e) (.n 0x5699661280f84e12 .e .e)))))

private def dead_6_c51 : BST :=
  (.n 0x569a0b2308f84e0e (.n 0x56996c1280f84e1c (.n 0x569968b280f84e1c (.n 0x569967f280f87212 (.n 0x569966f280f83812 (.n 0x569966f1f09c3812 .e .e) .e) (.n 0x569967f378f83812 (.n 0x569967f308f84e12 .e .e) .e)) (.n 0x56996b2280f87212 (.n 0x569969d1f09c3812 (.n 0x5699692280f84e12 .e .e) .e) (.n 0x56996b2378f83812 (.n 0x56996b2308f84e12 .e .e) .e))) (.n 0x569a0b2260f8641c (.n 0x569a0ae280f8641c (.n 0x5699c501f09c3812 (.n 0x5699a501f09c3812 .e .e) .e) (.n 0x569a0ae378f83812 (.n 0x569a0ae308f84e12 .e .e) .e)) (.n 0x569a0b2281084e1c (.n 0x569a0b2280f8720e (.n 0x569a0b2280f85c1c .e .e) .e) (.n 0x569a0b22f0f84e12 .e .e)))) (.n 0x569a0b2459847c27 (.n 0x569a0b2378f8380e (.n 0x569a0b2308f87212 (.n 0x569a0b2308f8641c (.n 0x569a0b2308f86412 .e .e) .e) (.n 0x569a0b2358f83812 (.n 0x569a0b2309107c27 .e .e) .e)) (.n 0x569a0b2379847c12 (.n 0x569a0b2379107c1c (.n 0x569a0b2378f8641c .e .e) .e) (.n 0x569a0b23e1847c12 (.n 0x569a0b23e0f83812 .e .e) .e))) (.n 0x569a0be280f84e1c (.n 0x569a0b24e8f8641c (.n 0x569a0b24d09c3812 (.n 0x569a0b2459bc7c1c .e .e) .e) (.n 0x569a0bb280f84e1c (.n 0x569a0b24e9104e1c .e .e) .e)) (.n 0x569a0c1280f8721c (.n 0x569a0c1280f8641c (.n 0x569a0c1260f84e1c .e .e) .e) (.n 0x569a0c1308f84e12 .e .e)))))

private def dead_6_c52 : BST :=
  (.n 0x569b2b2308f84e1c (.n 0x569a0cb378f83812 (.n 0x569a0c14e8f84e1c (.n 0x569a0c1378f84e1c (.n 0x569a0c1378f83812 (.n 0x569a0c1378f83801 .e .e) .e) (.n 0x569a0c13f9bc7c1c (.n 0x569a0c1379407c1c .e .e) .e)) (.n 0x569a0cb280f8641c (.n 0x569a0c9280f84e12 (.n 0x569a0c1591bc7c1c .e .e) .e) (.n 0x569a0cb308f84e12 (.n 0x569a0cb280f87212 .e .e) .e))) (.n 0x569b2ae280f84e1c (.n 0x569a4b2378f83812 (.n 0x569a4b2308f84e12 (.n 0x569a4b2280f8641c .e .e) .e) (.n 0x569aeb2280f84e1c (.n 0x569a4c1280f84e1c .e .e) .e)) (.n 0x569b2b2280f8721c (.n 0x569b2b2260f84e1c (.n 0x569b2b1280f84e1c .e .e) .e) (.n 0x569b2b2308f84e12 (.n 0x569b2b2308f84e01 .e .e) .e)))) (.n 0x569b4b2280f84e1c (.n 0x569b2b23f9847c27 (.n 0x569b2b2378f83812 (.n 0x569b2b2378f83801 (.n 0x569b2b2309407c27 .e .e) .e) (.n 0x569b2b2379407c1c (.n 0x569b2b2378f84e1c .e .e) .e)) (.n 0x569b2cb280f84e1c (.n 0x569b2b24e8f84e1c (.n 0x569b2b23f9bc7c1c .e .e) .e) (.n 0x569b2d0591bc7c1c (.n 0x569b2d0591847c27 .e .e) .e))) (.n 0x569bacb280f84e12 (.n 0x569bab2308f84e12 (.n 0x569bab2280f87212 (.n 0x569bab2280f8641c .e .e) .e) (.n 0x569bac1280f84e1c (.n 0x569bab2378f83812 .e .e) .e)) (.n 0x569c0501f09c3812 (.n 0x569c0501f0702401 (.n 0x569bc501f09c3812 .e .e) .e) (.n 0x569c07f280f83812 .e .e)))))

private def dead_6_c53 : BST :=
  (.n 0x569c6b2280f8641c (.n 0x569c6611f09c3812 (.n 0x569c6501f0c83801 (.n 0x569c64c1f09c3812 (.n 0x569c0d0280f83812 (.n 0x569c0b2280f83812 .e .e) .e) (.n 0x569c6501f09c380e (.n 0x569c6501f08c3812 .e .e) .e)) (.n 0x569c6501f0e43812 (.n 0x569c6501f0c84e1c (.n 0x569c6501f0c83812 .e .e) .e) (.n 0x569c6611f09c2401 (.n 0x569c650220f84e1c .e .e) .e))) (.n 0x569c67f308f84e12 (.n 0x569c66f1f09c3812 (.n 0x569c66f1f0702401 (.n 0x569c661280f84e12 .e .e) .e) (.n 0x569c67f280f8641c (.n 0x569c66f280f83812 .e .e) .e)) (.n 0x569c69d1f09c3812 (.n 0x569c68b280f84e1c (.n 0x569c67f378f83812 .e .e) .e) (.n 0x569c6a7280f83812 .e .e)))) (.n 0x569cce3280f83812 (.n 0x569c6d0378f83812 (.n 0x569c6c1280f84e1c (.n 0x569c6b2378f83812 (.n 0x569c6b2308f84e12 .e .e) .e) (.n 0x569c6d0308f84e12 (.n 0x569c6d0280f8641c .e .e) .e)) (.n 0x569ccb2308f84e12 (.n 0x569ccb2280f8641c (.n 0x569c6d9280f84e1c .e .e) .e) (.n 0x569ccc1280f84e1c (.n 0x569ccb2378f83812 .e .e) .e))) (.n 0x569e0501f09c3812 (.n 0x569d6d0280f8641c (.n 0x569d6d0280f84e1c (.n 0x569d6b2280f84e1c .e .e) .e) (.n 0x569dcb2280f84e1c (.n 0x569d6e3280f84e1c .e .e) .e)) (.n 0x569e6501f09c3812 (.n 0x569e4501f09c3812 (.n 0x569e0501f0e43812 .e .e) .e) (.n 0x569f050138702401 .e .e)))))

private def dead_6_c54 : BST :=
  (.n 0x569f6501909c3812 (.n 0x569f650138702405 (.n 0x569f64c1f09c3812 (.n 0x569f0b22809c3812 (.n 0x569f0ae2809c3812 (.n 0x569f07f2809c3812 .e .e) .e) (.n 0x569f64c138702401 (.n 0x569f0d02809c3812 .e .e) .e)) (.n 0x569f650138702402 (.n 0x569f650138702401 (.n 0x569f650138701c01 .e .e) .e) (.n 0x569f650138702404 (.n 0x569f650138702403 .e .e) .e))) (.n 0x569f65013870240d (.n 0x569f650138702408 (.n 0x569f650138702407 (.n 0x569f650138702406 .e .e) .e) (.n 0x569f65013870240c (.n 0x569f65013870240a .e .e) .e)) (.n 0x569f650138803812 (.n 0x569f6501387c3812 (.n 0x569f65013870240e .e .e) .e) (.n 0x569f6501909c3801 (.n 0x569f6501388c3812 .e .e) .e)))) (.n 0x569f6502609c3812 (.n 0x569f6501f0e43812 (.n 0x569f6501d89c3812 (.n 0x569f6501c89c3812 (.n 0x569f6501c8702401 .e .e) .e) (.n 0x569f6501f0c84e1c (.n 0x569f6501f09c380e .e .e) .e)) (.n 0x569f650220f84e1c (.n 0x569f6502209c3812 (.n 0x569f6502209c3801 .e .e) .e) (.n 0x569f6502489c3812 (.n 0x569f6502309c3812 .e .e) .e))) (.n 0x569f661280f84e12 (.n 0x569f6611f09c2401 (.n 0x569f661138702401 (.n 0x569f65a2809c3812 .e .e) .e) (.n 0x569f6612809c3812 (.n 0x569f6611f09c3812 .e .e) .e)) (.n 0x569f66f1f09c3812 (.n 0x569f66f1f0702401 (.n 0x569f66f138702401 .e .e) .e) (.n 0x569f66f2809c3812 .e .e)))))

private def dead_6_c55 : BST :=
  (.n 0x569f6b22609c3812 (.n 0x569f68b2809c3812 (.n 0x569f67f3089c3812 (.n 0x569f67f280c84e1c (.n 0x569f67f2809c380e (.n 0x569f67f2609c3812 .e .e) .e) (.n 0x569f67f281104e1c (.n 0x569f67f280e43812 .e .e) .e)) (.n 0x569f67f378f83812 (.n 0x569f67f3789c3812 (.n 0x569f67f308f84e12 .e .e) .e) (.n 0x569f68b2809c3801 (.n 0x569f6822809c3812 .e .e) .e))) (.n 0x569f69d1f09c3812 (.n 0x569f6922809c3812 (.n 0x569f68b3f9404e1c (.n 0x569f68b280f84e1c .e .e) .e) (.n 0x569f69d138702401 (.n 0x569f69b2809c3812 .e .e) .e)) (.n 0x569f6a72809c3812 (.n 0x569f69d3f89c3812 (.n 0x569f69d2809c3812 .e .e) .e) (.n 0x569f6ae2809c3812 .e .e)))) (.n 0x569f6c12809c3812 (.n 0x569f6b2308f84e12 (.n 0x569f6b2280e43812 (.n 0x569f6b2280c84e1c (.n 0x569f6b22809c380e .e .e) .e) (.n 0x569f6b23089c3812 (.n 0x569f6b2281104e1c .e .e) .e)) (.n 0x569f6b2459404e1c (.n 0x569f6b2378f83812 (.n 0x569f6b23789c3812 .e .e) .e) (.n 0x569f6c12809c3801 (.n 0x569f6b24e89c3812 .e .e) .e))) (.n 0x569f6d02809c380e (.n 0x569f6c1591404e1c (.n 0x569f6c13f9404e1c (.n 0x569f6c1280f84e1c .e .e) .e) (.n 0x569f6d02609c3812 (.n 0x569f6cb2809c3812 .e .e) .e)) (.n 0x569f6d0280f8641c (.n 0x569f6d0280e43812 (.n 0x569f6d0280c84e1c .e .e) .e) (.n 0x569f6d0281104e1c .e .e)))))

private def dead_6_c56 : BST :=
  (.n 0x56a02fb591404e1c (.n 0x569f6d9591404e1c (.n 0x569f6d0609404e1c (.n 0x569f6d0378f83812 (.n 0x569f6d03789c3812 (.n 0x569f6d0308f84e12 .e .e) .e) (.n 0x569f6d04e89c3812 (.n 0x569f6d0459404e1c .e .e) .e)) (.n 0x569f6d92809c3812 (.n 0x569f6d92809c3801 (.n 0x569f6d22809c3812 .e .e) .e) (.n 0x569f6d93f9404e1c (.n 0x569f6d9280f84e1c .e .e) .e))) (.n 0x56a02b2280f84e1c (.n 0x569f6e32809c3812 (.n 0x569f6dd2809c3812 (.n 0x569f6d9681404e1c .e .e) .e) (.n 0x569f6f22809c3812 (.n 0x569f6e62809c3812 .e .e) .e)) (.n 0x56a02fb2809c3812 (.n 0x56a02fb2809c3801 (.n 0x56a02d0280f84e1c .e .e) .e) (.n 0x56a02fb3f9404e1c (.n 0x56a02fb280f84e1c .e .e) .e)))) (.n 0x56a12fb2809c3812 (.n 0x56a12b2280f8641c (.n 0x56a08fb2809c3812 (.n 0x56a08501f09c3812 (.n 0x56a02fb681404e1c .e .e) .e) (.n 0x56a10fb2809c3812 (.n 0x56a10501f09c3812 .e .e) .e)) (.n 0x56a12b2378f83812 (.n 0x56a12b2308f84e12 (.n 0x56a12b2281104e1c .e .e) .e) (.n 0x56a12c1280f84e1c (.n 0x56a12b24e89c3812 .e .e) .e))) (.n 0x56a1cb21f09c3812 (.n 0x56a1c3e138702401 (.n 0x56a18b2280f84e1c (.n 0x56a14fb2809c3812 .e .e) .e) (.n 0x56a1c7f1f09c3812 (.n 0x56a1c501f09c3812 .e .e) .e)) (.n 0x56a24501f09c3812 (.n 0x56a243e138702401 (.n 0x56a1cd01f09c3812 .e .e) .e) (.n 0x56a247f1f09c3812 .e .e)))))

private def dead_6_c57 : BST :=
  (.n 0x56a323e1388c3812 (.n 0x56a323e138702403 (.n 0x56a2c7f1f09c3812 (.n 0x56a2c3e138702401 (.n 0x56a24d01f09c3812 (.n 0x56a24b21f09c3812 .e .e) .e) (.n 0x56a2c501f09c3812 (.n 0x56a2c4c1f09c3812 .e .e) .e)) (.n 0x56a323e138701c01 (.n 0x56a2cd01f09c3812 (.n 0x56a2cb21f09c3812 .e .e) .e) (.n 0x56a323e138702402 (.n 0x56a323e138702401 .e .e) .e))) (.n 0x56a323e13870240a (.n 0x56a323e138702406 (.n 0x56a323e138702405 (.n 0x56a323e138702404 .e .e) .e) (.n 0x56a323e138702408 (.n 0x56a323e138702407 .e .e) .e)) (.n 0x56a323e13870240e (.n 0x56a323e13870240d (.n 0x56a323e13870240c .e .e) .e) (.n 0x56a323e138803812 (.n 0x56a323e1387c3812 .e .e) .e)))) (.n 0x56a32501f0c84e1c (.n 0x56a32441f09c3801 (.n 0x56a323e1c8702401 (.n 0x56a323e1909c3812 (.n 0x56a323e1909c3801 .e .e) .e) (.n 0x56a323e1d89c3812 (.n 0x56a323e1c89c3812 .e .e) .e)) (.n 0x56a32491f09c3812 (.n 0x56a32461f09c3812 (.n 0x56a32441f09c3812 .e .e) .e) (.n 0x56a32501f09c380e (.n 0x56a324c1f09c3812 .e .e) .e))) (.n 0x56a3261280f84e12 (.n 0x56a325a1f09c3812 (.n 0x56a3250220f84e1c (.n 0x56a32501f0e43812 .e .e) .e) (.n 0x56a32611f09c3812 (.n 0x56a32611f09c2401 .e .e) .e)) (.n 0x56a326f280f83812 (.n 0x56a326f1f09c3812 (.n 0x56a326f1f0702401 .e .e) .e) (.n 0x56a327f1f09c380e .e .e)))))

private def dead_6_c58 : BST :=
  (.n 0x56a32c1280f84e1c (.n 0x56a329d1f09c3812 (.n 0x56a328b1f09c3801 (.n 0x56a327f308f84e12 (.n 0x56a327f220f84e1c (.n 0x56a327f1f0e43812 .e .e) .e) (.n 0x56a32821f09c3812 (.n 0x56a327f378f83812 .e .e) .e)) (.n 0x56a328b3f8f84e1c (.n 0x56a328b280f84e1c (.n 0x56a328b1f09c3812 .e .e) .e) (.n 0x56a329b1f09c3812 (.n 0x56a32921f09c3812 .e .e) .e))) (.n 0x56a32b2220f84e1c (.n 0x56a32b21f09c380e (.n 0x56a32ae1f09c3812 (.n 0x56a32a71f09c3812 .e .e) .e) (.n 0x56a32b21f0e43812 (.n 0x56a32b21f0c84e1c .e .e) .e)) (.n 0x56a32b2458f84e1c (.n 0x56a32b2378f83812 (.n 0x56a32b2308f84e12 .e .e) .e) (.n 0x56a32c11f09c3812 (.n 0x56a32c11f09c3801 .e .e) .e)))) (.n 0x56a32d0378f83812 (.n 0x56a32d01f0c83812 (.n 0x56a32cb1f09c3812 (.n 0x56a32c1590f84e1c (.n 0x56a32c13f8f84e1c .e .e) .e) (.n 0x56a32d01f0c83801 (.n 0x56a32d01f09c380e .e .e) .e)) (.n 0x56a32d0220f84e1c (.n 0x56a32d01f0e43812 (.n 0x56a32d01f0c84e1c .e .e) .e) (.n 0x56a32d0308f84e12 (.n 0x56a32d0280f8641c .e .e) .e))) (.n 0x56a32d91f09c3801 (.n 0x56a32d0590f8641c (.n 0x56a32d0458f84e1c (.n 0x56a32d03f8f8641c .e .e) .e) (.n 0x56a32d21f09c3812 (.n 0x56a32d0608f84e1c .e .e) .e)) (.n 0x56a32d93f8f84e1c (.n 0x56a32d9280f84e1c (.n 0x56a32d91f09c3812 .e .e) .e) (.n 0x56a32d9590f84e1c .e .e)))))

private def dead_6_c59 : BST :=
  (.n 0x56a58d01f09c3812 (.n 0x56a4b191f09c3812 (.n 0x56a32fb2809c3812 (.n 0x56a32e61f09c3812 (.n 0x56a32e31f09c3812 (.n 0x56a32dd1f09c3812 .e .e) .e) (.n 0x56a32fb1f09c3812 (.n 0x56a32fb138702401 .e .e) .e)) (.n 0x56a32fb6809c3812 (.n 0x56a32fb5909c3812 (.n 0x56a32fb3f89c3812 .e .e) .e) (.n 0x56a330e1f09c3812 (.n 0x56a33091f09c3812 .e .e) .e))) (.n 0x56a587f1f09c3812 (.n 0x56a58611f09c2401 (.n 0x56a58501f09c3812 (.n 0x56a583e138702401 .e .e) .e) (.n 0x56a5861280f84e12 (.n 0x56a58611f09c3812 .e .e) .e)) (.n 0x56a58b2308f84e12 (.n 0x56a58b21f09c3812 (.n 0x56a587f308f84e12 .e .e) .e) (.n 0x56a58cb1f09c3812 .e .e)))) (.n 0x56a80501f09c3812 (.n 0x56a66c1280f84e1c (.n 0x56a66b2280f8641c (.n 0x56a59191f09c3812 (.n 0x56a58d0308f84e12 .e .e) .e) (.n 0x56a66b2378f83812 (.n 0x56a66b2308f84e12 .e .e) .e)) (.n 0x56a69191f09c3812 (.n 0x56a67191f09c3812 (.n 0x56a66fb2809c3812 .e .e) .e) (.n 0x56a803e138702401 (.n 0x56a70b2308f84e12 .e .e) .e))) (.n 0x56a80b21f09c3812 (.n 0x56a806f280f83812 (.n 0x56a806f1f09c3812 (.n 0x56a806f1f0702401 .e .e) .e) (.n 0x56a807f378f83812 (.n 0x56a807f1f09c3812 .e .e) .e)) (.n 0x56a80d0378f83812 (.n 0x56a80d01f09c3812 (.n 0x56a80b2378f83812 .e .e) .e) (.n 0x56a80e31f09c3812 .e .e)))))

private def dead_6_c60 : BST :=
  (.n 0x581aeb2280f84e1c (.n 0x572b4b2308f84e12 (.n 0x56aa7191f09c3812 (.n 0x56aa4b2378f83812 (.n 0x56aa4b2308f84e12 (.n 0x56a86b2378f83812 .e .e) .e) (.n 0x56aa5191f09c3812 (.n 0x56aa4fb2809c3812 .e .e) .e)) (.n 0x56eb4b2378f83812 (.n 0x56eb4b2308f84e12 (.n 0x56aacb2280f84e1c .e .e) .e) (.n 0x56eb5191f09c3812 (.n 0x56eb4fb2809c3812 .e .e) .e))) (.n 0x58164501f09c3801 (.n 0x572b5191f09c3812 (.n 0x572b4fb2809c3812 (.n 0x572b4b2378f83812 .e .e) .e) (.n 0x57964501f09c3812 (.n 0x576b5191f09c3812 .e .e) .e)) (.n 0x581647f280f84e1c (.n 0x58164501f09c3812 (.n 0x58164501f09c380e .e .e) .e) (.n 0x581a0b2280f84e1c (.n 0x5816487280f84e1c .e .e) .e)))) (.n 0x585a0b2379407c1c (.n 0x585a0b2280f8641c (.n 0x585a0b1280f84e1c (.n 0x585a0ae280f84e1c (.n 0x582b4b2280f84e1c .e .e) .e) (.n 0x585a0b2280f84e1c (.n 0x585a0b2260f84e1c .e .e) .e)) (.n 0x585a0b2308f84e12 (.n 0x585a0b2308f84e01 (.n 0x585a0b2280f8721c .e .e) .e) (.n 0x585a0b2309407c27 (.n 0x585a0b2308f84e1c .e .e) .e))) (.n 0x585a0cb280f84e1c (.n 0x585a0b2459847c27 (.n 0x585a0b23f9bc7c1c (.n 0x585a0b23f9847c27 .e .e) .e) (.n 0x585a0c1280f84e1c (.n 0x585a0b24e8f84e1c .e .e) .e)) (.n 0x585c6d0280f84e1c (.n 0x585bab2280f84e1c (.n 0x585b2d0591847c27 .e .e) .e) (.n 0x585f6d0280f84e1c .e .e)))))

private def dead_6_c61 : BST :=
  (.n 0x586b4d0591bc7c1c (.n 0x586b4b2308f84e1c (.n 0x586b4b1280f84e1c (.n 0x58632d03f8f84e1c (.n 0x58632d0280f84e1c (.n 0x58612b2280f84e1c .e .e) .e) (.n 0x586b4ae280f84e1c (.n 0x58666b2280f84e1c .e .e) .e)) (.n 0x586b4b2280f8721c (.n 0x586b4b2280f84e1c (.n 0x586b4b2260f84e1c .e .e) .e) (.n 0x586b4b2308f84e12 (.n 0x586b4b2308f84e01 .e .e) .e))) (.n 0x586b4b23f9847c27 (.n 0x586b4b2378f83812 (.n 0x586b4b2378f83801 (.n 0x586b4b2309407c27 .e .e) .e) (.n 0x586b4b2379407c1c (.n 0x586b4b2378f84e1c .e .e) .e)) (.n 0x586b4cb280f84e1c (.n 0x586b4b24e8f84e1c (.n 0x586b4b23f9bc7c1c .e .e) .e) (.n 0x586b4d0591847c27 .e .e)))) (.n 0x586b519590f84e1c (.n 0x586b4fb591404e1c (.n 0x586b4fb2809c3812 (.n 0x586b4fb2809c3801 (.n 0x586b4e3280f84e1c .e .e) .e) (.n 0x586b4fb3f9404e1c (.n 0x586b4fb280f84e1c .e .e) .e)) (.n 0x586b5191f09c3812 (.n 0x586b5191f09c3801 (.n 0x586b4fb681404e1c .e .e) .e) (.n 0x586b5193f8f84e1c (.n 0x586b519280f84e1c .e .e) .e))) (.n 0x592b4b2378f83812 (.n 0x58ab4b2280f84e1c (.n 0x586b6b2280f84e1c (.n 0x586b519680f84e1c .e .e) .e) (.n 0x592b4b2308f84e12 (.n 0x592b4b2280f87212 .e .e) .e)) (.n 0x592b5191f09c3812 (.n 0x592b4fb2809c3812 (.n 0x592b4cb280f84e12 .e .e) .e) (.n 0x592c2b2280f84e1c .e .e)))))

private def dead_6_c62 : BST :=
  (.n 0x5a9a07f378f83812 (.n 0x5a9a07f1f09c380e (.n 0x5a5a07f2809c3812 (.n 0x5a5a07f138702401 (.n 0x59df0d03f89c3812 (.n 0x59da07f1f09c3812 .e .e) .e) (.n 0x5a5a07f2609c3812 (.n 0x5a5a07f1f09c3812 .e .e) .e)) (.n 0x5a5f6d03f89c3812 (.n 0x5a5a0b23f89c3812 (.n 0x5a5a09a3f89c3812 .e .e) .e) (.n 0x5a9a07e1f09c3812 (.n 0x5a62cd03f89c3812 .e .e) .e))) (.n 0x5a9a07f2209c3801 (.n 0x5a9a07f1f0c83812 (.n 0x5a9a07f1f0c83801 (.n 0x5a9a07f1f09c3812 .e .e) .e) (.n 0x5a9a07f1f0e43812 (.n 0x5a9a07f1f0c84e1c .e .e) .e)) (.n 0x5a9a07f280f8641c (.n 0x5a9a07f220f84e1c (.n 0x5a9a07f2209c3812 .e .e) .e) (.n 0x5a9a07f308f84e12 (.n 0x5a9a07f281104e1c .e .e) .e)))) (.n 0x5a9f6d03f89c380e (.n 0x5a9a09d458f84e1c (.n 0x5a9a09b3f89c3812 (.n 0x5a9a08b3f8f84e1c (.n 0x5a9a08b280f84e1c .e .e) .e) (.n 0x5a9a09d3f9104e1c (.n 0x5a9a09d3f8f8641c .e .e) .e)) (.n 0x5a9a0c13f8f84e1c (.n 0x5a9a0b23f9104e1c (.n 0x5a9a0b23f8f8641c .e .e) .e) (.n 0x5a9f6d03f09c3812 (.n 0x5a9b2d03f8f84e1c .e .e) .e))) (.n 0x5a9f6d0459fc4e1c (.n 0x5a9f6d03f8e43812 (.n 0x5a9f6d03f8c84e1c (.n 0x5a9f6d03f89c3812 .e .e) .e) (.n 0x5a9f6d03f9104e1c (.n 0x5a9f6d03f8f8641c .e .e) .e)) (.n 0x5aa02d03f89c3801 (.n 0x5a9f6d9681fc4e1c (.n 0x5a9f6d0609fc4e1c .e .e) .e) (.n 0x5aa02d03f89c3812 .e .e)))))

private def dead_6_c63 : BST :=
  (.n 0x5cdf6d03f9404e1c (.n 0x5aab4b21f09c3812 (.n 0x5aa32d03f8f8641c (.n 0x5aa02fb681fc4e1c (.n 0x5aa02d0591fc4e1c (.n 0x5aa02d03f9404e1c .e .e) .e) (.n 0x5aa14d03f89c3812 (.n 0x5aa12d03f89c3812 .e .e) .e)) (.n 0x5aab4501f09c3812 (.n 0x5aab43e138702401 (.n 0x5aa32d03f9104e1c .e .e) .e) (.n 0x5aab49d1f09c3812 (.n 0x5aab47f1f09c3812 .e .e) .e))) (.n 0x5aab4fb5909c3812 (.n 0x5aab4fb1f09c3812 (.n 0x5aab4fb138702401 (.n 0x5aab4d01f09c3812 .e .e) .e) (.n 0x5aab4fb3f89c3812 (.n 0x5aab4fb2809c3812 .e .e) .e)) (.n 0x5aeb4fb2809c3812 (.n 0x5aab5191f09c3812 (.n 0x5aab4fb6809c3812 .e .e) .e) (.n 0x5aed4d03f89c3812 .e .e)))) (.n 0x5f9a07f378f83812 (.n 0x5eab4b2378f83812 (.n 0x5d9f6d03f89c3812 (.n 0x5d9a07f308f84e12 (.n 0x5d9a07f1f09c3812 .e .e) .e) (.n 0x5eab4b2308f84e12 (.n 0x5e564501f09c3812 .e .e) .e)) (.n 0x5eab5191f09c3812 (.n 0x5eab4fb2809c3812 (.n 0x5eab4e3280f83812 .e .e) .e) (.n 0x5f9a07f1f09c3812 (.n 0x5eeb4b2378f83812 .e .e) .e))) (.n 0x5feb5191f09c3812 (.n 0x5feb4b2378f83812 (.n 0x5feb4b2308f84e12 (.n 0x5f9f6d03f89c3812 .e .e) .e) (.n 0x5feb4fb2809c3812 (.n 0x5feb4b24e89c3812 .e .e) .e)) (.n 0x606b4b2280f84e1c (.n 0x602b4fb2809c3812 (.n 0x5fec2b2280f84e1c .e .e) .e) (.n 0x60ab4b2280f84e1c .e .e)))))

private def dead_6 : BST :=
  (.n 0x3eda0a53f89c3812 (.n 0x3417c7f379407c1c (.n 0x341647f378f83a12 (.n 0x3415c8b280f8641c (.n 0x2b4b2378f8641c (.n 0x1f0d03f9bc3812 dead_6_c0 dead_6_c1) (.n 0x2b519608f84e1c dead_6_c2 dead_6_c3)) (.n 0x341647f2a8f8641c (.n 0x341647f280f85c1c dead_6_c4 dead_6_c5) (.n 0x341647f308f8720f dead_6_c6 dead_6_c7))) (.n 0x341648b3e184a03e (.n 0x3416488280f84e1c (.n 0x341647f3e1187c12 dead_6_c8 dead_6_c9) (.n 0x341648b308f84e04 dead_6_c10 dead_6_c11)) (.n 0x34164a24d1fc4e1c (.n 0x341649a3f8f8641c dead_6_c12 dead_6_c13) (.n 0x341707f308f84e12 dead_6_c14 dead_6_c15)))) (.n 0x375b2b23f9bc7c1c (.n 0x341928b280f84e1c (.n 0x341827f379187c1c (.n 0x341827f2c0f84e1c dead_6_c16 dead_6_c17) (.n 0x341829b3f9bc7c1c dead_6_c18 dead_6_c19)) (.n 0x345647f308f84e12 (.n 0x341967f3e1847c12 dead_6_c20 dead_6_c21) (.n 0x361647f280f84e1c dead_6_c22 dead_6_c23))) (.n 0x3e1a0ae459404e1c (.n 0x3999a7f280f83812 (.n 0x38da07f309107c27 dead_6_c24 dead_6_c25) (.n 0x3bda0c93f9407c12 dead_6_c26 dead_6_c27)) (.n 0x3eda07f308f86412 (.n 0x3eda07f280b03812 dead_6_c28 dead_6_c29) (.n 0x3eda087280f84e1c dead_6_c30 dead_6_c31))))) (.n 0x569646f1f070240d (.n 0x465b2d03f9bc7c1c (.n 0x459a07f260f8641c (.n 0x405f6d03f9404e1c (.n 0x3edbad03f9407212 dead_6_c32 dead_6_c33) (.n 0x42a02d03f9404e1c dead_6_c34 dead_6_c35)) (.n 0x465a07f2488c3812 (.n 0x465a07f1f0b83801 dead_6_c36 dead_6_c37) (.n 0x465a08b3f9847c27 dead_6_c38 dead_6_c39))) (.n 0x531a07f1f0e43812 (.n 0x4b1a0c13f8f84e1c (.n 0x4a9a07f280f84e12 dead_6_c40 dead_6_c41) (.n 0x4f1a0ae3f8f83812 dead_6_c42 dead_6_c43)) (.n 0x56964501f0b84e1c (.n 0x5695c6f1f0702401 dead_6_c44 dead_6_c45) (.n 0x56964611f09c2407 dead_6_c46 dead_6_c47)))) (.n 0x569f6d03089c3812 (.n 0x569a0c1308f84e1c (.n 0x56964a7378f83812 (.n 0x569647f379107c1c dead_6_c48 dead_6_c49) (.n 0x569966f1f0702401 dead_6_c50 dead_6_c51)) (.n 0x569f0501f09c3812 (.n 0x569c0ae280f83812 dead_6_c52 dead_6_c53) (.n 0x569f66f280f83812 dead_6_c54 dead_6_c55))) (.n 0x56a81191f09c3812 (.n 0x56a327f1f0c84e1c (.n 0x56a24ae1f09c3812 dead_6_c56 dead_6_c57) (.n 0x56a32d9680f84e1c dead_6_c58 dead_6_c59)) (.n 0x596b4b2308f84e12 (.n 0x585f6d03f9404e1c dead_6_c60 dead_6_c61) (.n 0x5aa02d03f8f84e1c dead_6_c62 dead_6_c63))))))

private def dead_7_c0 : BST :=
  (.n 0x341648b308f84e12 (.n 0x341647f308f84e0e (.n 0x3415c7f308f84e12 (.n 0x2b4b2378f83812 (.n 0x232d03f8f8641c (.n 0x1a0c13f9bc7c1c (.n 0x1a0b2459847c27 .e .e) .e) (.n 0x2b4b2308f84e12 .e .e)) (.n 0x2b5191f09c3812 (.n 0x2b4fb2809c3812 .e .e) (.n 0x3415c7f280f8641c .e .e))) (.n 0x341647f280f85c1c (.n 0x341647e1f09c3812 (.n 0x3415c8b280f84e1c (.n 0x3415c7f378f83812 .e .e) .e) (.n 0x341647f260f8641c .e .e)) (.n 0x341647f281084e1c (.n 0x341647f280f8720e .e .e) (.n 0x341647f2f0f84e12 .e .e)))) (.n 0x341647f379847c12 (.n 0x341647f358f83812 (.n 0x341647f308f87212 (.n 0x341647f308f8641c (.n 0x341647f308f86412 .e .e) .e) (.n 0x341647f309107c27 .e .e)) (.n 0x341647f378f8641c (.n 0x341647f378f8380e .e .e) (.n 0x341647f379107c1c .e .e))) (.n 0x341648b260f84e1c (.n 0x341647f3e1847c12 (.n 0x341647f3e0f83812 .e .e) (.n 0x3416487280f84e1c .e .e)) (.n 0x341648b280f8721c (.n 0x341648b280f8641c .e .e) (.n 0x341648b308f84e01 .e .e))))) (.n 0x341827f378f83801 (.n 0x341649d458f84e1c (.n 0x341648b3f9bc7c1c (.n 0x341648b379407c1c (.n 0x341648b309407c27 (.n 0x341648b308f84e1c .e .e) .e) (.n 0x341648b3f9847c27 .e .e)) (.n 0x341649d3f8f8641c (.n 0x341649a3f89c3812 .e .e) (.n 0x341649d3f9104e1c .e .e))) (.n 0x341827f280f8641c (.n 0x3417c7f280f84e1c (.n 0x341767f280f84e1c .e .e) (.n 0x341827f260f84e1c .e .e)) (.n 0x341827f308f84e12 (.n 0x341827f280f8721c .e .e) (.n 0x341827f308f84e1c .e .e)))) (.n 0x341967f280f87212 (.n 0x341829d3f8f84e1c (.n 0x341827f379407c1c (.n 0x341827f378f84e1c (.n 0x341827f378f83812 .e .e) .e) (.n 0x341828b280f84e1c .e .e)) (.n 0x341927f280f84e12 (.n 0x34182b23f9bc7c1c .e .e) (.n 0x341967f280f8641c .e .e))) (.n 0x35d647f280f84e1c (.n 0x341967f378f83812 (.n 0x341967f308f84e12 .e .e) (.n 0x341968b280f84e1c .e .e)) (.n 0x365a0b23f9bc7c1c (.n 0x365a0b23f9847c27 .e .e) (.n 0x381a07f280f83812 .e .e))))))

private def dead_7_c1 : BST :=
  (.n 0x465a07f378f83812 (.n 0x3eda08b280f84e1c (.n 0x3eda07f280c84e1c (.n 0x3ada07f280f8641c (.n 0x38da08b280f84e1c (.n 0x38da07f378f83812 (.n 0x38da07f308f84e12 .e .e) .e) (.n 0x3ada07f280f84e1c .e .e)) (.n 0x3eda07f2609c3812 (.n 0x3e1a07f2809c3812 .e .e) (.n 0x3eda07f2809c380e .e .e))) (.n 0x3eda07f3089c3812 (.n 0x3eda07f280f8641c (.n 0x3eda07f280e43812 .e .e) (.n 0x3eda07f281104e1c .e .e)) (.n 0x3eda07f3789c3812 (.n 0x3eda07f308f84e12 .e .e) (.n 0x3eda07f378f83812 .e .e)))) (.n 0x465a07f1f09c380e (.n 0x405a07f280f84e1c (.n 0x3eda0c13f9404e1c (.n 0x3eda09d3f89c3812 (.n 0x3eda08b3f9404e1c .e .e) .e) (.n 0x3edb2d03f9404e1c .e .e)) (.n 0x449a07f1f09c3812 (.n 0x405f6d03f9404e1c .e .e) (.n 0x459a07f1f09c3812 .e .e))) (.n 0x465a07f1f0e43812 (.n 0x465a07f1f0c83812 (.n 0x465a07f1f0c83801 .e .e) (.n 0x465a07f1f0c84e1c .e .e)) (.n 0x465a07f280f8641c (.n 0x465a07f220f84e1c .e .e) (.n 0x465a07f308f84e12 .e .e))))) (.n 0x56964611f09c2401 (.n 0x501a07f1f09c3812 (.n 0x465b2d03f8f84e1c (.n 0x465a0b23f8f8641c (.n 0x465a08b3f8f84e1c (.n 0x465a08b280f84e1c .e .e) .e) (.n 0x465a0c13f8f84e1c .e .e)) (.n 0x4b1a07f1f09c3812 (.n 0x465f6d03f89c3812 .e .e) (.n 0x4b1a07f308f84e12 .e .e))) (.n 0x56964501f09c380e (.n 0x5695c501f09c3812 (.n 0x501a07f378f83812 .e .e) (.n 0x569644c1f09c3812 .e .e)) (.n 0x56964501f0e43812 (.n 0x56964501f0c84e1c .e .e) (.n 0x5696450220f84e1c .e .e)))) (.n 0x569649d1f09c3812 (.n 0x569646f280f83812 (.n 0x569646f1f0702401 (.n 0x5696461280f84e12 (.n 0x56964611f09c3812 .e .e) .e) (.n 0x569646f1f09c3812 .e .e)) (.n 0x569647f378f83812 (.n 0x569647f308f84e12 .e .e) (.n 0x569648b280f84e1c .e .e))) (.n 0x569a0b2308f84e12 (.n 0x56996501f09c3812 (.n 0x56982b2280f84e1c .e .e) (.n 0x569a0b2280f8641c .e .e)) (.n 0x569a0c1280f84e1c (.n 0x569a0b2378f83812 .e .e) (.n 0x569b2b2280f84e1c .e .e))))))

private def dead_7_c2 : BST :=
  (.n 0x682c0fe501f09c3812 (.n 0x682b8fe501f09c3812 (.n 0x56a32b21f09c3812 (.n 0x569f6d02809c3812 (.n 0x569f67f2809c3812 (.n 0x569f6501f09c3812 (.n 0x569f650138702401 .e .e) .e) (.n 0x569f6b22809c3812 .e .e)) (.n 0x56a32501f09c3812 (.n 0x56a323e138702401 .e .e) (.n 0x56a327f1f09c3812 .e .e))) (.n 0x5a9a07f1f09c3812 (.n 0x585a0b2280f84e1c (.n 0x56a32d01f09c3812 .e .e) (.n 0x586b4b2280f84e1c .e .e)) (.n 0x682b8fe4c1f09c3812 (.n 0x5a9f6d03f89c3812 .e .e) (.n 0x682b8fe501f09c380e .e .e)))) (.n 0x682b8fe6f1f0702401 (.n 0x682b8fe50220f84e1c (.n 0x682b8fe501f0c84e1c (.n 0x682b8fe501f0c83812 (.n 0x682b8fe501f0c83801 .e .e) .e) (.n 0x682b8fe501f0e43812 .e .e)) (.n 0x682b8fe611f09c3812 (.n 0x682b8fe611f09c2401 .e .e) (.n 0x682b8fe61280f84e12 .e .e))) (.n 0x682b916501f09c3812 (.n 0x682b8fe6f280f83812 (.n 0x682b8fe6f1f09c3812 .e .e) (.n 0x682b916501f09c3801 .e .e)) (.n 0x682b93a7f1f09c3812 (.n 0x682b9167f280f84e1c .e .e) (.n 0x682bcfe501f09c3812 .e .e))))) (.n 0x682c8fe501f09c380f (.n 0x682c8fe4c1f0c84e1c (.n 0x682c8fe4c1f09c380e (.n 0x682c8fc3e138702401 (.n 0x682c8983e1d89c3812 (.n 0x682c4fe501f09c3812 .e .e) .e) (.n 0x682c8fc501f09c3812 .e .e)) (.n 0x682c8fe4c1f0c83801 (.n 0x682c8fe4c1f09c3812 .e .e) (.n 0x682c8fe4c1f0c83812 .e .e))) (.n 0x682c8fe4e1f09c3812 (.n 0x682c8fe4c220f84e1c (.n 0x682c8fe4c1f0e43812 .e .e) (.n 0x682c8fe4d1f09c3812 .e .e)) (.n 0x682c8fe501f0983812 (.n 0x682c8fe4f1f09c3812 .e .e) (.n 0x682c8fe501f09c380e .e .e)))) (.n 0x682c8fe501f09c3819 (.n 0x682c8fe501f09c3815 (.n 0x682c8fe501f09c3813 (.n 0x682c8fe501f09c3811 (.n 0x682c8fe501f09c3810 .e .e) .e) (.n 0x682c8fe501f09c3814 .e .e)) (.n 0x682c8fe501f09c3817 (.n 0x682c8fe501f09c3816 .e .e) (.n 0x682c8fe501f09c3818 .e .e))) (.n 0x682c8fe501f09c3e0e (.n 0x682c8fe501f09c3a12 (.n 0x682c8fe501f09c381a .e .e) (.n 0x682c8fe501f09c3c12 .e .e)) (.n 0x682c8fe501f09c4412 (.n 0x682c8fe501f09c421c .e .e) (.n 0x682c8fe501f09c481c .e .e))))))

private def dead_7_c3 : BST :=
  (.n 0x682c8fe501f0ec641c (.n 0x682c8fe501f0c83807 (.n 0x682c8fe501f0b83812 (.n 0x682c8fe501f0b03812 (.n 0x682c8fe501f0a83812 (.n 0x682c8fe501f0a43812 (.n 0x682c8fe501f0a03812 .e .e) .e) (.n 0x682c8fe501f0ac3812 .e .e)) (.n 0x682c8fe501f0b83801 (.n 0x682c8fe501f0b43812 .e .e) (.n 0x682c8fe501f0b8380e .e .e))) (.n 0x682c8fe501f0c83803 (.n 0x682c8fe501f0c83801 (.n 0x682c8fe501f0b84e1c .e .e) (.n 0x682c8fe501f0c83802 .e .e)) (.n 0x682c8fe501f0c83805 (.n 0x682c8fe501f0c83804 .e .e) (.n 0x682c8fe501f0c83806 .e .e)))) (.n 0x682c8fe501f0e41c01 (.n 0x682c8fe501f0c8380e (.n 0x682c8fe501f0c8380c (.n 0x682c8fe501f0c8380a (.n 0x682c8fe501f0c83808 .e .e) .e) (.n 0x682c8fe501f0c8380d .e .e)) (.n 0x682c8fe501f0c8401c (.n 0x682c8fe501f0c83e1c .e .e) (.n 0x682c8fe501f0c8461c .e .e))) (.n 0x682c8fe501f0e44e0e (.n 0x682c8fe501f0e4380e (.n 0x682c8fe501f0e4240e .e .e) (.n 0x682c8fe501f0e4380f .e .e)) (.n 0x682c8fe501f0e83812 (.n 0x682c8fe501f0e4641c .e .e) (.n 0x682c8fe501f0e8641c .e .e))))) (.n 0x682c8fe502409c3812 (.n 0x682c8fe50210f84e1c (.n 0x682c8fe502089c3812 (.n 0x682c8fe501f89c3812 (.n 0x682c8fe501f0f44e12 (.n 0x682c8fe501f0f04e1c .e .e) .e) (.n 0x682c8fe502009c3812 .e .e)) (.n 0x682c8fe502109c380e (.n 0x682c8fe502109c3801 .e .e) (.n 0x682c8fe502109c3812 .e .e))) (.n 0x682c8fe50230f8641c (.n 0x682c8fe50220f8721c (.n 0x682c8fe50220f8641c .e .e) (.n 0x682c8fe502309c240d .e .e)) (.n 0x682c8fe50231104e1c (.n 0x682c8fe50230f87212 .e .e) (.n 0x682c8fe50238f83812 .e .e)))) (.n 0x682c8fe551f09c3812 (.n 0x682c8fe50260f8641c (.n 0x682c8fe50258f84e1c (.n 0x682c8fe50248f8641c (.n 0x682c8fe502488c3812 .e .e) .e) (.n 0x682c8fe50258f8641c .e .e)) (.n 0x682c8fe521f09c3812 (.n 0x682c8fe511f09c3812 .e .e) (.n 0x682c8fe531f09c3812 .e .e))) (.n 0x682c8fe59260f84e1c (.n 0x682c8fe581f09c380e (.n 0x682c8fe561f09c3812 .e .e) (.n 0x682c8fe581f09c3812 .e .e)) (.n 0x682c8fe5a280f8641c (.n 0x682c8fe59280f84e1c .e .e) (.n 0x682c8fe5e1f09c2401 .e .e))))))

private def dead_7_c4 : BST :=
  (.n 0x682c8fe61260f84e12 (.n 0x682c8fe611f09c3e12 (.n 0x682c8fe611f09c2406 (.n 0x682c8fe611f09c2402 (.n 0x682c8fe611f09c1c01 (.n 0x682c8fe5e280f84e12 (.n 0x682c8fe5e260f84e12 .e .e) .e) (.n 0x682c8fe611f09c2401 .e .e)) (.n 0x682c8fe611f09c2404 (.n 0x682c8fe611f09c2403 .e .e) (.n 0x682c8fe611f09c2405 .e .e))) (.n 0x682c8fe611f09c240c (.n 0x682c8fe611f09c2408 (.n 0x682c8fe611f09c2407 .e .e) (.n 0x682c8fe611f09c240a .e .e)) (.n 0x682c8fe611f09c240e (.n 0x682c8fe611f09c240d .e .e) (.n 0x682c8fe611f09c380e .e .e)))) (.n 0x682c8fe611f0e43812 (.n 0x682c8fe611f0c83812 (.n 0x682c8fe611f0c82401 (.n 0x682c8fe611f09c4612 (.n 0x682c8fe611f09c4012 .e .e) .e) (.n 0x682c8fe611f0c83801 .e .e)) (.n 0x682c8fe611f0c84e1c (.n 0x682c8fe611f0c84e12 .e .e) (.n 0x682c8fe611f0e42401 .e .e))) (.n 0x682c8fe61220f84e12 (.n 0x682c8fe611f0ec4e12 (.n 0x682c8fe611f0e44e12 .e .e) (.n 0x682c8fe61220f84e01 .e .e)) (.n 0x682c8fe61230f84e12 (.n 0x682c8fe61220f84e1c .e .e) (.n 0x682c8fe61248f84e12 .e .e))))) (.n 0x682c8fe6f1f0702403 (.n 0x682c8fe681f09c3812 (.n 0x682c8fe61281107c27 (.n 0x682c8fe61280f8641c (.n 0x682c8fe61280f86412 (.n 0x682c8fe61280f84e0e .e .e) .e) (.n 0x682c8fe61280f87212 .e .e)) (.n 0x682c8fe62308f84e12 (.n 0x682c8fe612d0f84e12 .e .e) (.n 0x682c8fe641f09c3812 .e .e))) (.n 0x682c8fe6b280f83812 (.n 0x682c8fe6b1f09c3812 (.n 0x682c8fe6b1f0702401 .e .e) (.n 0x682c8fe6b260f83812 .e .e)) (.n 0x682c8fe6f1f0702401 (.n 0x682c8fe6f1f0701c01 .e .e) (.n 0x682c8fe6f1f0702402 .e .e)))) (.n 0x682c8fe6f1f070240e (.n 0x682c8fe6f1f0702408 (.n 0x682c8fe6f1f0702406 (.n 0x682c8fe6f1f0702405 (.n 0x682c8fe6f1f0702404 .e .e) .e) (.n 0x682c8fe6f1f0702407 .e .e)) (.n 0x682c8fe6f1f070240c (.n 0x682c8fe6f1f070240a .e .e) (.n 0x682c8fe6f1f070240d .e .e))) (.n 0x682c8fe6f1f09c380e (.n 0x682c8fe6f1f0803812 (.n 0x682c8fe6f1f07c3812 .e .e) (.n 0x682c8fe6f1f08c3812 .e .e)) (.n 0x682c8fe6f1f0c83812 (.n 0x682c8fe6f1f0c83801 .e .e) (.n 0x682c8fe6f1f0c84e1c .e .e))))))

private def dead_7_c5 : BST :=
  (.n 0x682c9047f378f83812 (.n 0x682c8fe77280f8641c (.n 0x682c8fe6f280f8641c (.n 0x682c8fe6f230f83812 (.n 0x682c8fe6f220f83812 (.n 0x682c8fe6f220f83801 (.n 0x682c8fe6f1f0ec3812 .e .e) .e) (.n 0x682c8fe6f220f84e1c .e .e)) (.n 0x682c8fe6f260f83812 (.n 0x682c8fe6f248f83812 .e .e) (.n 0x682c8fe6f280f8380e .e .e))) (.n 0x682c8fe6f308f83812 (.n 0x682c8fe6f2d0f83812 (.n 0x682c8fe6f281107c1c .e .e) (.n 0x682c8fe6f308f82401 .e .e)) (.n 0x682c8fe6f309407c12 (.n 0x682c8fe6f308f84e12 .e .e) (.n 0x682c8fe77280f83812 .e .e)))) (.n 0x682c8fe7c309407c12 (.n 0x682c8fe7c280f83812 (.n 0x682c8fe7c1f09c3812 (.n 0x682c8fe7c1f0702401 (.n 0x682c8fe77378f83812 .e .e) .e) (.n 0x682c8fe7c1f0e43812 .e .e)) (.n 0x682c8fe7c308f83812 (.n 0x682c8fe7c308f82401 .e .e) (.n 0x682c8fe7c308f84e12 .e .e))) (.n 0x682c9027f1f09c3812 (.n 0x682c8fe7e1f09c3812 (.n 0x682c8fe7c378f83812 .e .e) (.n 0x682c900501f09c3812 .e .e)) (.n 0x682c9047f280f8641c (.n 0x682c9044c1f09c3812 .e .e) (.n 0x682c9047f308f84e12 .e .e))))) (.n 0x682c916501f09c3808 (.n 0x682c9164c1f09c3812 (.n 0x682c90e501f09c380e (.n 0x682c90a501f09c3812 (.n 0x682c908501f09c3812 (.n 0x682c906501f09c3812 .e .e) .e) (.n 0x682c90e501f09c3801 .e .e)) (.n 0x682c90e7f280f84e1c (.n 0x682c90e501f09c3812 .e .e) (.n 0x682c9164c1f09c3801 .e .e))) (.n 0x682c916501f09c3804 (.n 0x682c916501f09c3802 (.n 0x682c916501f09c3801 .e .e) (.n 0x682c916501f09c3803 .e .e)) (.n 0x682c916501f09c3806 (.n 0x682c916501f09c3805 .e .e) (.n 0x682c916501f09c3807 .e .e)))) (.n 0x682c916501f0c83812 (.n 0x682c916501f09c3e1c (.n 0x682c916501f09c380d (.n 0x682c916501f09c380c (.n 0x682c916501f09c380a .e .e) .e) (.n 0x682c916501f09c380e .e .e)) (.n 0x682c916501f09c461c (.n 0x682c916501f09c401c .e .e) (.n 0x682c916501f0c83801 .e .e))) (.n 0x682c916501f0e44e1c (.n 0x682c916501f0e43801 (.n 0x682c916501f0c84e1c .e .e) (.n 0x682c916501f0e43812 .e .e)) (.n 0x682c91650220f84e1c (.n 0x682c916501f0ec4e1c .e .e) (.n 0x682c91650230f84e1c .e .e))))))

private def dead_7_c6 : BST :=
  (.n 0x682c932501f09c3812 (.n 0x682c9167f308f84e1c (.n 0x682c9166f280f83801 (.n 0x682c916611f09c3812 (.n 0x682c916611f09c2401 (.n 0x682c9165a280f84e1c (.n 0x682c91650260f84e1c .e .e) .e) (.n 0x682c916611f09c3801 .e .e)) (.n 0x682c91661280f84e12 (.n 0x682c91661280f84e01 .e .e) (.n 0x682c91661280f84e1c .e .e))) (.n 0x682c9167f280f8641c (.n 0x682c9166f280f84e1c (.n 0x682c9166f280f83812 .e .e) (.n 0x682c9167f260f84e1c .e .e)) (.n 0x682c9167f308f84e01 (.n 0x682c9167f280f8721c .e .e) (.n 0x682c9167f308f84e12 .e .e)))) (.n 0x682c9247f280f8641c (.n 0x682c9167f379407c1c (.n 0x682c9167f378f83812 (.n 0x682c9167f378f83801 (.n 0x682c9167f309407c27 .e .e) .e) (.n 0x682c9167f378f84e1c .e .e)) (.n 0x682c9188b280f84e1c (.n 0x682c91682280f84e1c .e .e) (.n 0x682c9244c1f09c3812 .e .e))) (.n 0x682c9248b280f84e1c (.n 0x682c9247f308f84e12 (.n 0x682c9247f280f87212 .e .e) (.n 0x682c9247f378f83812 .e .e)) (.n 0x682c92a8b280f84e1c (.n 0x682c9287f308f84e12 .e .e) (.n 0x682c92e501f09c3812 .e .e))))) (.n 0x682c93a7f2209c3812 (.n 0x682c9368b280f84e1c (.n 0x682c936501d89c3812 (.n 0x682c9347f2609c3812 (.n 0x682c9347f1f09c3812 (.n 0x682c9347f138702401 .e .e) .e) (.n 0x682c9347f2809c3812 .e .e)) (.n 0x682c9367f308f84e12 (.n 0x682c9367f280f8641c .e .e) (.n 0x682c9367f378f83812 .e .e))) (.n 0x682c93a7f1f0c83812 (.n 0x682c93a7f1f09c380e (.n 0x682c93a7e1f09c3812 .e .e) (.n 0x682c93a7f1f0c83801 .e .e)) (.n 0x682c93a7f1f0e43812 (.n 0x682c93a7f1f0c84e1c .e .e) (.n 0x682c93a7f2209c3801 .e .e)))) (.n 0x682c93a8b3f8f84e1c (.n 0x682c93a7f378f83812 (.n 0x682c93a7f281104e1c (.n 0x682c93a7f280f8641c (.n 0x682c93a7f220f84e1c .e .e) .e) (.n 0x682c93a7f308f84e12 .e .e)) (.n 0x682c93a8b1f09c3812 (.n 0x682c93a8b1f09c3801 .e .e) (.n 0x682c93a8b280f84e1c .e .e))) (.n 0x682c94a7f1f09c3812 (.n 0x682c9467f280f84e1c (.n 0x682c93a9b3f89c3812 .e .e) (.n 0x682c9468b280f84e1c .e .e)) (.n 0x682c94e4c1f09c3812 (.n 0x682c94a7f308f84e12 .e .e) (.n 0x682c94e7f280f8641c .e .e))))))

private def dead_7_c7 : BST :=
  (.n 0x68304fe501f09c3805 (.n 0x682dcfe501f09c3812 (.n 0x682c95c7f280f8641c (.n 0x682c9567f378f83812 (.n 0x682c9527f378f83812 (.n 0x682c94e8b280f84e1c (.n 0x682c94e7f378f83812 .e .e) .e) (.n 0x682c9567f1f09c3812 .e .e)) (.n 0x682c95a7f280f8641c (.n 0x682c95a7f280f84e1c .e .e) (.n 0x682c95a8b280f84e1c .e .e))) (.n 0x682ccfe501f09c3812 (.n 0x682c95c7f378f83812 (.n 0x682c95c7f308f84e12 .e .e) (.n 0x682c95c8b280f84e1c .e .e)) (.n 0x682d4fe501f09c3812 (.n 0x682d0fe501f09c3812 .e .e) (.n 0x682d8fe501f09c3812 .e .e)))) (.n 0x682f8fe501f09c3812 (.n 0x682ed5c7f280f84e1c (.n 0x682ecfe501f09c3801 (.n 0x682e4fe501f09c3812 (.n 0x682e0fe501f09c3812 .e .e) .e) (.n 0x682ecfe501f09c3812 .e .e)) (.n 0x682f8fe501f09c3801 (.n 0x682ed647f280f84e1c .e .e) (.n 0x682f8fe501f09c380e .e .e))) (.n 0x68304fe501f09c3801 (.n 0x68304fe4c1f09c3801 (.n 0x682f9647f280f84e1c .e .e) (.n 0x68304fe4c1f09c3812 .e .e)) (.n 0x68304fe501f09c3803 (.n 0x68304fe501f09c3802 .e .e) (.n 0x68304fe501f09c3804 .e .e))))) (.n 0x68304fe501f0ec4e1c (.n 0x68304fe501f09c401c (.n 0x68304fe501f09c380c (.n 0x68304fe501f09c3808 (.n 0x68304fe501f09c3807 (.n 0x68304fe501f09c3806 .e .e) .e) (.n 0x68304fe501f09c380a .e .e)) (.n 0x68304fe501f09c380e (.n 0x68304fe501f09c380d .e .e) (.n 0x68304fe501f09c3e1c .e .e))) (.n 0x68304fe501f0c84e1c (.n 0x68304fe501f0c83801 (.n 0x68304fe501f09c461c .e .e) (.n 0x68304fe501f0c83812 .e .e)) (.n 0x68304fe501f0e43812 (.n 0x68304fe501f0e43801 .e .e) (.n 0x68304fe501f0e44e1c .e .e)))) (.n 0x68304fe61280f84e12 (.n 0x68304fe5a280f84e1c (.n 0x68304fe50248f84e1c (.n 0x68304fe50230f84e1c (.n 0x68304fe50220f84e1c .e .e) .e) (.n 0x68304fe50260f84e1c .e .e)) (.n 0x68304fe611f09c3801 (.n 0x68304fe611f09c2401 .e .e) (.n 0x68304fe611f09c3812 .e .e))) (.n 0x68304fe6f1f09c3812 (.n 0x68304fe6f1f0702401 (.n 0x68304fe61280f84e1c .e .e) (.n 0x68304fe6f1f09c3801 .e .e)) (.n 0x68304fe6f280f83812 (.n 0x68304fe6f280f83801 .e .e) (.n 0x68304fe6f280f84e1c .e .e))))))

private def dead_7_c8 : BST :=
  (.n 0x6832cfe501f0e44e12 (.n 0x68305647f378f83812 (.n 0x683054e7f280f84e1c (.n 0x68305367f280f84e1c (.n 0x68305167f280f84e1c (.n 0x6830516501f09c3812 (.n 0x6830516501f09c3801 .e .e) .e) (.n 0x68305247f280f84e1c .e .e)) (.n 0x683053a7f1f09c3812 (.n 0x683053a7f1f09c3801 .e .e) (.n 0x683053a7f280f84e1c .e .e))) (.n 0x68305647f280f8721c (.n 0x68305647f260f84e1c (.n 0x683055c7f280f84e1c .e .e) (.n 0x68305647f280f8641c .e .e)) (.n 0x68305647f308f84e1c (.n 0x68305647f308f84e12 .e .e) (.n 0x68305647f378f83801 .e .e)))) (.n 0x6832cfe4c1f09c3812 (.n 0x68324fe501f09c2401 (.n 0x68305648b280f84e1c (.n 0x68305647f379407c1c (.n 0x68305647f378f84e1c .e .e) .e) (.n 0x68305649d3f8f84e1c .e .e)) (.n 0x683255c7f280f84e12 (.n 0x68324fe501f09c3812 .e .e) (.n 0x68325647f280f84e12 .e .e))) (.n 0x6832cfe501f0c83812 (.n 0x6832cfe501f09c3811 (.n 0x6832cfe501f09c380e .e .e) (.n 0x6832cfe501f0c83801 .e .e)) (.n 0x6832cfe501f0e42401 (.n 0x6832cfe501f0c84e1c .e .e) (.n 0x6832cfe501f0e43812 .e .e))))) (.n 0x6832d648b280f84e1c (.n 0x6832d16501f09c3812 (.n 0x6832cfe6f1f0702401 (.n 0x6832cfe611f09c3812 (.n 0x6832cfe611f09c2401 (.n 0x6832cfe50220f84e1c .e .e) .e) (.n 0x6832cfe61280f84e12 .e .e)) (.n 0x6832cfe6f280f83812 (.n 0x6832cfe6f1f09c3812 .e .e) (.n 0x6832d16501f09c3801 .e .e))) (.n 0x6832d647f280f8641c (.n 0x6832d247f280f84e12 (.n 0x6832d167f280f84e1c .e .e) (.n 0x6832d3a7f1f09c3812 .e .e)) (.n 0x6832d647f308f84e12 (.n 0x6832d647f280f87212 .e .e) (.n 0x6832d647f378f83812 .e .e)))) (.n 0x69341647f308f84e12 (.n 0x68338fe501f09c3812 (.n 0x68331827f280f84e1c (.n 0x68330fe501f09c3812 (.n 0x6832d827f280f84e1c .e .e) .e) (.n 0x68334fe501f09c3812 .e .e)) (.n 0x692b8fe501f09c3812 (.n 0x68ac8fe501f09c3812 .e .e) (.n 0x69341647f280f8641c .e .e))) (.n 0x69ac8fe501f09c3812 (.n 0x69341648b280f84e1c (.n 0x69341647f378f83812 .e .e) (.n 0x69341827f280f84e1c .e .e)) (.n 0x6bac8fe501f09c380e (.n 0x6bac8fe501f09c3801 .e .e) (.n 0x6bac8fe501f09c3812 .e .e))))))

private def dead_7_c9 : BST :=
  (.n 0x71b40fe4c1f09c3812 (.n 0x6cb41967f280f84e1c (.n 0x6cb41647f309407c27 (.n 0x6cb41647f280f8721c (.n 0x6cb41647f260f84e1c (.n 0x6cb41627f280f84e1c (.n 0x6cb415c7f280f84e1c .e .e) .e) (.n 0x6cb41647f280f8641c .e .e)) (.n 0x6cb41647f308f84e12 (.n 0x6cb41647f308f84e01 .e .e) (.n 0x6cb41647f308f84e1c .e .e))) (.n 0x6cb41647f379407c1c (.n 0x6cb41647f378f83812 (.n 0x6cb41647f378f83801 .e .e) (.n 0x6cb41647f378f84e1c .e .e)) (.n 0x6cb41649d3f8f84e1c (.n 0x6cb41648b280f84e1c .e .e) (.n 0x6cb41827f280f84e1c .e .e)))) (.n 0x6eb41827f280f84e1c (.n 0x6eb41647f280f87212 (.n 0x6eac8fe501f09c240c (.n 0x6d341827f280f84e1c (.n 0x6d341647f280f84e1c .e .e) .e) (.n 0x6eb41647f280f8641c .e .e)) (.n 0x6eb41647f378f83812 (.n 0x6eb41647f308f84e12 .e .e) (.n 0x6eb41648b280f84e1c .e .e))) (.n 0x70340fe501f0702401 (.n 0x6eb65647f280f84e1c (.n 0x6eb41967f280f84e12 .e .e) (.n 0x6f340fe501f09c3812 .e .e)) (.n 0x703415c7f280f83812 (.n 0x70340fe501f09c3812 .e .e) (.n 0x70341647f280f83812 .e .e))))) (.n 0x71b413a7f1f09c3812 (.n 0x71b40fe611f09c3812 (.n 0x71b40fe501f0c84e1c (.n 0x71b40fe501f0c83801 (.n 0x71b40fe501f09c380e (.n 0x71b40fe501f08c3812 .e .e) .e) (.n 0x71b40fe501f0c83812 .e .e)) (.n 0x71b40fe50220f84e1c (.n 0x71b40fe501f0e43812 .e .e) (.n 0x71b40fe611f09c2401 .e .e))) (.n 0x71b40fe6f280f83812 (.n 0x71b40fe6f1f0702401 (.n 0x71b40fe61280f84e12 .e .e) (.n 0x71b40fe6f1f09c3812 .e .e)) (.n 0x71b4116501f09c3812 (.n 0x71b4116501f09c3801 .e .e) (.n 0x71b41167f280f84e1c .e .e)))) (.n 0x732c8fe501f0803812 (.n 0x71b41648b280f84e1c (.n 0x71b41647f308f84e12 (.n 0x71b41647f280f8641c (.n 0x71b414e7f280f83812 .e .e) .e) (.n 0x71b41647f378f83812 .e .e)) (.n 0x71b65a07f280f84e1c (.n 0x71b41827f280f84e1c .e .e) (.n 0x72ac8fe501f09c3812 .e .e))) (.n 0x73341648b280f84e1c (.n 0x73341647f308f84e12 (.n 0x73341647f280f8641c .e .e) (.n 0x73341647f378f83812 .e .e)) (.n 0x7338da07f280f83812 (.n 0x73341827f280f84e1c .e .e) (.n 0x75b40fe501f09c3801 .e .e))))))

private def dead_7_c10 : BST :=
  (.n 0x7db40fe50138803812 (.n 0x7c341647f2809c3812 (.n 0x77341647f280f8641c (.n 0x75b41647f280f8641c (.n 0x75b40fe501f0c84e1c (.n 0x75b40fe501f0c83812 (.n 0x75b40fe501f0c83801 .e .e) .e) (.n 0x75b41647f280f84e1c .e .e)) (.n 0x75b8da07f280f84e1c (.n 0x75b41827f280f84e1c .e .e) (.n 0x77341647f280f84e1c .e .e))) (.n 0x7bac8fe501f09c3812 (.n 0x78340fe501f0e43812 (.n 0x78340fe501f09c3812 .e .e) (.n 0x79b40fe501f09c3812 .e .e)) (.n 0x7c340fe501f09c3812 (.n 0x7c340fe50138702401 .e .e) (.n 0x7c3415c7f2809c3812 .e .e)))) (.n 0x7db40fe50138702406 (.n 0x7db40fe50138702402 (.n 0x7db40fe50138701c01 (.n 0x7db40fe4c1f09c3812 (.n 0x7db40fe4c138702401 .e .e) .e) (.n 0x7db40fe50138702401 .e .e)) (.n 0x7db40fe50138702404 (.n 0x7db40fe50138702403 .e .e) (.n 0x7db40fe50138702405 .e .e))) (.n 0x7db40fe5013870240c (.n 0x7db40fe50138702408 (.n 0x7db40fe50138702407 .e .e) (.n 0x7db40fe5013870240a .e .e)) (.n 0x7db40fe5013870240e (.n 0x7db40fe5013870240d .e .e) (.n 0x7db40fe501387c3812 .e .e))))) (.n 0x7db40fe502609c3812 (.n 0x7db40fe501f0c83812 (.n 0x7db40fe501c89c3812 (.n 0x7db40fe501909c3812 (.n 0x7db40fe501909c3801 (.n 0x7db40fe501388c3812 .e .e) .e) (.n 0x7db40fe501c8702401 .e .e)) (.n 0x7db40fe501f09c380e (.n 0x7db40fe501d89c3812 .e .e) (.n 0x7db40fe501f0c83801 .e .e))) (.n 0x7db40fe502209c3812 (.n 0x7db40fe501f0e43812 (.n 0x7db40fe501f0c84e1c .e .e) (.n 0x7db40fe502209c3801 .e .e)) (.n 0x7db40fe502309c3812 (.n 0x7db40fe50220f84e1c .e .e) (.n 0x7db40fe502489c3812 .e .e)))) (.n 0x7db40fe6f1f09c3812 (.n 0x7db40fe612809c3812 (.n 0x7db40fe611f09c2401 (.n 0x7db40fe61138702401 (.n 0x7db40fe5a2809c3812 .e .e) .e) (.n 0x7db40fe611f09c3812 .e .e)) (.n 0x7db40fe6f138702401 (.n 0x7db40fe61280f84e12 .e .e) (.n 0x7db40fe6f1f0702401 .e .e))) (.n 0x7db4116501f09c3801 (.n 0x7db40fe6f280f83812 (.n 0x7db40fe6f2809c3812 .e .e) (.n 0x7db41047f2809c3812 .e .e)) (.n 0x7db41167f2809c3801 (.n 0x7db4116501f09c3812 .e .e) (.n 0x7db41167f2809c3812 .e .e))))))

private def dead_7_c11 : BST :=
  (.n 0x80b40fe501f09c3801 (.n 0x7db41647f378f83812 (.n 0x7db41647f2809c380e (.n 0x7db413a7f2809c3812 (.n 0x7db413a7f138702401 (.n 0x7db41367f2809c3812 (.n 0x7db41247f2809c3812 .e .e) .e) (.n 0x7db413a7f1f09c3812 .e .e)) (.n 0x7db415c7f2809c3812 (.n 0x7db414e7f2809c3812 .e .e) (.n 0x7db41647f2609c3812 .e .e))) (.n 0x7db41647f281104e1c (.n 0x7db41647f280e43812 (.n 0x7db41647f280c84e1c .e .e) (.n 0x7db41647f280f8641c .e .e)) (.n 0x7db41647f308f84e12 (.n 0x7db41647f3089c3812 .e .e) (.n 0x7db41647f3789c3812 .e .e)))) (.n 0x7db49a07f2809c3812 (.n 0x7db41827f2809c3812 (.n 0x7db41649d3f89c3812 (.n 0x7db41648b3f9404e1c (.n 0x7db41648b280f84e1c .e .e) .e) (.n 0x7db41827f2809c3801 .e .e)) (.n 0x7db4182b23f9404e1c (.n 0x7db41827f280f84e1c .e .e) (.n 0x7db41967f2809c3812 .e .e))) (.n 0x7db65a0b23f9404e1c (.n 0x7db65a07f2809c3812 (.n 0x7db65a07f2809c3801 .e .e) (.n 0x7db65a07f280f84e1c .e .e)) (.n 0x7db8da07f2809c3812 (.n 0x7db75a07f2809c3812 .e .e) (.n 0x7db99a07f2809c3812 .e .e))))) (.n 0x84b41647f378f83812 (.n 0x82340fe501f09c3812 (.n 0x80beda07f2809c3801 (.n 0x80b41647f280f84e1c (.n 0x80b40fe50220f84e1c (.n 0x80b40fe501f09c3812 .e .e) .e) (.n 0x80b41827f280f84e1c .e .e)) (.n 0x80beda07f280f84e1c (.n 0x80beda07f2809c3812 .e .e) (.n 0x80beda0b23f9404e1c .e .e))) (.n 0x84ab8fe501f09c3812 (.n 0x84340fe501f09c3812 (.n 0x823eda07f2809c3812 .e .e) (.n 0x843eda07f2809c3812 .e .e)) (.n 0x84b41647f281104e1c (.n 0x84b41647f280f8641c .e .e) (.n 0x84b41647f308f84e12 .e .e)))) (.n 0x89340fe501f09c3812 (.n 0x84beda07f2809c3812 (.n 0x84b41827f280f84e1c (.n 0x84b41649d3f89c3812 (.n 0x84b41648b280f84e1c .e .e) .e) (.n 0x84b65647f280f84e1c .e .e)) (.n 0x86341647f280f84e1c (.n 0x853eda07f2809c3812 .e .e) (.n 0x89340fe3e138702401 .e .e))) (.n 0x8b340fe4c1f09c3812 (.n 0x89341647f1f09c3812 (.n 0x893415c7f1f09c3812 .e .e) (.n 0x8b340fe3e138702401 .e .e)) (.n 0x8b341647f1f09c3812 (.n 0x8b340fe501f09c3812 .e .e) (.n 0x8cb40fe3e138701c01 .e .e))))))

private def dead_7_c12 : BST :=
  (.n 0x8cb40fe611f09c3812 (.n 0x8cb40fe3e1909c3812 (.n 0x8cb40fe3e13870240c (.n 0x8cb40fe3e138702406 (.n 0x8cb40fe3e138702404 (.n 0x8cb40fe3e138702403 (.n 0x8cb40fe3e138702402 .e .e) .e) (.n 0x8cb40fe3e138702405 .e .e)) (.n 0x8cb40fe3e138702408 (.n 0x8cb40fe3e138702407 .e .e) (.n 0x8cb40fe3e13870240a .e .e))) (.n 0x8cb40fe3e138803812 (.n 0x8cb40fe3e13870240e (.n 0x8cb40fe3e13870240d .e .e) (.n 0x8cb40fe3e1387c3812 .e .e)) (.n 0x8cb40fe3e190702401 (.n 0x8cb40fe3e1388c3812 .e .e) (.n 0x8cb40fe3e1909c3801 .e .e)))) (.n 0x8cb40fe501f09c380e (.n 0x8cb40fe441f09c3812 (.n 0x8cb40fe3e1d89c3812 (.n 0x8cb40fe3e1c89c3812 (.n 0x8cb40fe3e1c8702401 .e .e) .e) (.n 0x8cb40fe441f09c3801 .e .e)) (.n 0x8cb40fe491f09c3812 (.n 0x8cb40fe461f09c3812 .e .e) (.n 0x8cb40fe4c1f09c3812 .e .e))) (.n 0x8cb40fe501f0e43812 (.n 0x8cb40fe501f0c83812 (.n 0x8cb40fe501f0c83801 .e .e) (.n 0x8cb40fe501f0c84e1c .e .e)) (.n 0x8cb40fe5a1f09c3812 (.n 0x8cb40fe50220f84e1c .e .e) (.n 0x8cb40fe611f09c2401 .e .e))))) (.n 0x8cb41647f1f0c83801 (.n 0x8cb41167f1f09c3812 (.n 0x8cb41047f1f09c3812 (.n 0x8cb40fe6f1f09c3812 (.n 0x8cb40fe6f1f0702401 (.n 0x8cb40fe61280f84e12 .e .e) .e) (.n 0x8cb40fe6f280f83812 .e .e)) (.n 0x8cb4116501f09c3812 (.n 0x8cb4116501f09c3801 .e .e) (.n 0x8cb41167f1f09c3801 .e .e))) (.n 0x8cb413a7f1f09c3812 (.n 0x8cb41247f1f09c3812 (.n 0x8cb41167f280f84e1c .e .e) (.n 0x8cb41367f1f09c3812 .e .e)) (.n 0x8cb415c7f1f09c3812 (.n 0x8cb414e7f1f09c3812 .e .e) (.n 0x8cb41647f1f09c380e .e .e)))) (.n 0x8cb41648b3f8f84e1c (.n 0x8cb41647f280f8641c (.n 0x8cb41647f1f0e43812 (.n 0x8cb41647f1f0c84e1c (.n 0x8cb41647f1f0c83812 .e .e) .e) (.n 0x8cb41647f220f84e1c .e .e)) (.n 0x8cb41647f378f83812 (.n 0x8cb41647f308f84e12 .e .e) (.n 0x8cb41648b280f84e1c .e .e))) (.n 0x8cb4182b23f8f84e1c (.n 0x8cb41827f1f09c3812 (.n 0x8cb41827f1f09c3801 .e .e) (.n 0x8cb41827f280f84e1c .e .e)) (.n 0x8cb49a07f1f09c3812 (.n 0x8cb41967f1f09c3812 .e .e) (.n 0x8cb65a07f1f09c3801 .e .e))))))

private def dead_7_c13 : BST :=
  (.n 0x9c341647f308f84e12 (.n 0x96340fe611f09c3812 (.n 0x8cbeda0b23f89c3812 (.n 0x8cb99a07f1f09c3812 (.n 0x8cb75a07f1f09c3812 (.n 0x8cb65a0b23f8f84e1c (.n 0x8cb65a07f280f84e1c .e .e) .e) (.n 0x8cb8da07f1f09c3812 .e .e)) (.n 0x8cbeda07f1f09c3812 (.n 0x8cbeda07f138702401 .e .e) (.n 0x8cbeda07f2809c3812 .e .e))) (.n 0x92c65a07f1f09c3812 (.n 0x92b40fe501f09c3812 (.n 0x8cc25a07f1f09c3812 .e .e) (.n 0x92b41827f280f84e1c .e .e)) (.n 0x96340fe501f09c3812 (.n 0x96340fe3e138702401 .e .e) (.n 0x96340fe611f09c2401 .e .e)))) (.n 0x99b41647f308f84e12 (.n 0x96465a07f1f09c3812 (.n 0x96341647f308f84e12 (.n 0x96341647f1f09c3812 (.n 0x96340fe61280f84e12 .e .e) .e) (.n 0x96341967f1f09c3812 .e .e)) (.n 0x992c8fe501f09c3812 (.n 0x992c8fe4c1f09c3812 .e .e) (.n 0x99b41647f280f8641c .e .e))) (.n 0x99b65647f280f84e1c (.n 0x99b41648b280f84e1c (.n 0x99b41647f378f83812 .e .e) (.n 0x99b41827f280f84e1c .e .e)) (.n 0x99c65a07f1f09c3812 (.n 0x99beda07f2809c3812 .e .e) (.n 0x9a465a07f1f09c3812 .e .e))))) (.n 0xa9341827f280f84e1c (.n 0xa0465a07f1f09c3812 (.n 0xa0340fe6f280f83812 (.n 0xa0340fe6f1f0702401 (.n 0xa0340fe501f09c3812 (.n 0xa0340fe3e138702401 .e .e) .e) (.n 0xa0340fe6f1f09c3812 .e .e)) (.n 0xa0341647f378f83812 (.n 0xa0341647f1f09c3812 .e .e) (.n 0xa038da07f1f09c3812 .e .e))) (.n 0xa9341647f280f8641c (.n 0xa73415c501f09c3812 (.n 0xa1b41647f378f83812 .e .e) (.n 0xa734164501f09c3812 .e .e)) (.n 0xa9341647f378f83812 (.n 0xa9341647f308f84e12 .e .e) (.n 0xa9341648b280f84e1c .e .e)))) (.n 0xad2c8983e138702401 (.n 0xab341648b280f84e1c (.n 0xa9c65a07f1f09c3812 (.n 0xa9465a07f1f09c3812 (.n 0xa93eda07f2809c3812 .e .e) .e) (.n 0xab341647f280f84e1c .e .e)) (.n 0xad2b8a03e138702401 (.n 0xab341827f280f84e1c .e .e) (.n 0xad2b8fe501f09c3812 .e .e))) (.n 0xad2c8a03e138702403 (.n 0xad2c8a03e138702401 (.n 0xad2c8a03e138701c01 .e .e) (.n 0xad2c8a03e138702402 .e .e)) (.n 0xad2c8a03e138702405 (.n 0xad2c8a03e138702404 .e .e) (.n 0xad2c8a03e138702406 .e .e))))))

private def dead_7_c14 : BST :=
  (.n 0xad2c8fe6f1f0702401 (.n 0xad2c8a0491f09c3812 (.n 0xad2c8a03e1909c3801 (.n 0xad2c8a03e13870240e (.n 0xad2c8a03e13870240c (.n 0xad2c8a03e13870240a (.n 0xad2c8a03e138702408 .e .e) .e) (.n 0xad2c8a03e13870240d .e .e)) (.n 0xad2c8a03e138803812 (.n 0xad2c8a03e1387c3812 .e .e) (.n 0xad2c8a03e1388c3812 .e .e))) (.n 0xad2c8a03e1d89c3812 (.n 0xad2c8a03e1c8702401 (.n 0xad2c8a03e1909c3812 .e .e) (.n 0xad2c8a03e1c89c3812 .e .e)) (.n 0xad2c8a0441f09c3812 (.n 0xad2c8a0441f09c3801 .e .e) (.n 0xad2c8a0461f09c3812 .e .e)))) (.n 0xad2c8fe4c1f09c3812 (.n 0xad2c8c2501f09c3812 (.n 0xad2c8c23e138702401 (.n 0xad2c8b4501f09c3812 (.n 0xad2c8a04c1f09c3812 .e .e) .e) (.n 0xad2c8c2501f09c2401 .e .e)) (.n 0xad2c8de501f0702401 (.n 0xad2c8de3e138702401 .e .e) (.n 0xad2c8de501f09c3812 .e .e))) (.n 0xad2c8fe50220f84e1c (.n 0xad2c8fe501f0c84e1c (.n 0xad2c8fe501f09c380e .e .e) (.n 0xad2c8fe501f0e43812 .e .e)) (.n 0xad2c8fe611f09c3812 (.n 0xad2c8fe611f09c2401 .e .e) (.n 0xad2c8fe61280f84e12 .e .e))))) (.n 0xad32ca03e138702401 (.n 0xad2c93a3e138702401 (.n 0xad2c916501f09c3812 (.n 0xad2c904501f09c3812 (.n 0xad2c8fe6f280f83812 (.n 0xad2c8fe6f1f09c3812 .e .e) .e) (.n 0xad2c916501f09c3801 .e .e)) (.n 0xad2c924501f09c3812 (.n 0xad2c9167f280f84e1c .e .e) (.n 0xad2c936501f09c3812 .e .e))) (.n 0xad2c95c501f09c3812 (.n 0xad2c93a7f1f09c3812 (.n 0xad2c93a501f09c3812 .e .e) (.n 0xad2c94e501f09c3812 .e .e)) (.n 0xad30564501f09c3812 (.n 0xad30564501f09c3801 .e .e) (.n 0xad305647f280f84e1c .e .e)))) (.n 0xad34164501f0e43812 (.n 0xad34164501f09c380e (.n 0xad3415c501f09c3812 (.n 0xad32d64501f09c3812 (.n 0xad32cfe501f09c3812 .e .e) .e) (.n 0xad341644c1f09c3812 .e .e)) (.n 0xad34164501f0c83812 (.n 0xad34164501f0c83801 .e .e) (.n 0xad34164501f0c84e1c .e .e))) (.n 0xad3416461280f84e12 (.n 0xad34164611f09c2401 (.n 0xad3416450220f84e1c .e .e) (.n 0xad34164611f09c3812 .e .e)) (.n 0xad341646f1f09c3812 (.n 0xad341646f1f0702401 .e .e) (.n 0xad341646f280f83812 .e .e))))))

private def dead_7_c15 : BST :=
  (.n 0xad464fe501f09c3812 (.n 0xad38cfe501f09c3812 (.n 0xad34196501f09c3812 (.n 0xad34182501f09c3801 (.n 0xad341648b280f84e1c (.n 0xad341647f378f83812 (.n 0xad341647f308f84e12 .e .e) .e) (.n 0xad341649d1f09c3812 .e .e)) (.n 0xad341827f280f84e1c (.n 0xad34182501f09c3812 .e .e) (.n 0xad34182b2280f84e1c .e .e))) (.n 0xad365647f280f84e1c (.n 0xad36564501f09c3801 (.n 0xad34964501f09c3812 .e .e) (.n 0xad36564501f09c3812 .e .e)) (.n 0xad37564501f09c3812 (.n 0xad365a0b2280f84e1c .e .e) (.n 0xad38ca03e138702401 .e .e)))) (.n 0xad3ed647f2809c3812 (.n 0xad3ecfe50138702401 (.n 0xad39964501f09c3812 (.n 0xad38da0501f09c3812 (.n 0xad38d64501f09c3812 .e .e) .e) (.n 0xad3eca03e138702401 .e .e)) (.n 0xad3ed6450138702401 (.n 0xad3ecfe501f09c3812 .e .e) (.n 0xad3ed64501f09c3812 .e .e))) (.n 0xad3eda0b22809c3812 (.n 0xad3eda0501f09c3812 (.n 0xad3eda050138702401 .e .e) (.n 0xad3eda07f2809c3812 .e .e)) (.n 0xad464a03e138702401 (.n 0xad42564501f09c3812 .e .e) (.n 0xad464fe3e138702401 .e .e))))) (.n 0xb0d6964501f09c3801 (.n 0xad54964501f09c3812 (.n 0xad465a0501f09c3812 (.n 0xad465647f1f09c3812 (.n 0xad46564501f09c3812 (.n 0xad465643e138702401 .e .e) .e) (.n 0xad465a03e138702401 .e .e)) (.n 0xad465a0b21f09c3812 (.n 0xad465a07f1f09c3812 .e .e) (.n 0xad4cd64501f09c3812 .e .e))) (.n 0xb0b4164501f09c3812 (.n 0xae56964501f09c3812 (.n 0xadd6964501f09c3812 .e .e) (.n 0xb0b4164501f09c3801 .e .e)) (.n 0xb0b41648b280f84e1c (.n 0xb0b41647f280f84e1c .e .e) (.n 0xb0b65a0b2280f84e1c .e .e)))) (.n 0xb53eda07f138702401 (.n 0xb5340fe3e138702401 (.n 0xb0d69a0b2280f84e1c (.n 0xb0d69647f280f84e1c (.n 0xb0d6964501f09c3812 .e .e) .e) (.n 0xb256964501f09c3812 .e .e)) (.n 0xb53413a7f1f09c3812 (.n 0xb5340fe501f09c3812 .e .e) (.n 0xb5341647f1f09c3812 .e .e))) (.n 0xb5465a07f1f09c3812 (.n 0xb53eda07f2809c3812 (.n 0xb53eda07f1f09c3812 .e .e) (.n 0xb53eda0b23f89c3812 .e .e)) (.n 0xbd56964501f09c3812 (.n 0xb5beda07f2809c3812 .e .e) (.n 0xbfd6964501f09c3812 .e .e))))))

private def dead_7 : BST :=
  (.n 0x68305047f280f84e1c (.n 0x682c8fe5e1f09c3812 (.n 0x569c6501f09c3812 (.n 0x38da07f280f8641c dead_7_c0 dead_7_c1) (.n 0x682c8fe501f09c4a12 dead_7_c2 dead_7_c3)) (.n 0x682c91650248f84e1c (.n 0x682c8fe6f1f0e43812 dead_7_c4 dead_7_c5) (.n 0x682c94e7f308f84e12 dead_7_c6 dead_7_c7))) (.n 0x8cb40fe3e138702401 (.n 0x75b40fe501f09c3812 (.n 0x6bb41647f280f84e1c dead_7_c8 dead_7_c9) (.n 0x7db41167f280f84e1c dead_7_c10 dead_7_c11)) (.n 0xad2c8a03e138702407 (.n 0x8cb65a07f1f09c3812 dead_7_c12 dead_7_c13) (.n 0xad341647f280f8641c dead_7_c14 dead_7_c15))))

private def dead_8_c0 : BST :=
  (.n 0x68304fe501f09c3812 (.n 0x682c8fe501f0c84e1c (.n 0x465a07f1f09c3812 (.n 0x341648b280f84e1c (.n 0x341647f308f84e12 (.n 0x341647f280f8641c .e .e) (.n 0x341647f378f83812 .e .e)) (.n 0x3eda07f2809c3812 (.n 0x341827f280f84e1c .e .e) .e)) (.n 0x682c8fe501f09c380e (.n 0x682b8fe501f09c3812 (.n 0x56964501f09c3812 .e .e) (.n 0x682c8fe4c1f09c3812 .e .e)) (.n 0x682c8fe501f0c83812 (.n 0x682c8fe501f0c83801 .e .e) .e))) (.n 0x682c8fe6f1f09c3812 (.n 0x682c8fe611f09c3812 (.n 0x682c8fe50220f84e1c (.n 0x682c8fe501f0e43812 .e .e) (.n 0x682c8fe611f09c2401 .e .e)) (.n 0x682c8fe6f1f0702401 (.n 0x682c8fe61280f84e12 .e .e) .e)) (.n 0x682c9167f280f84e1c (.n 0x682c916501f09c3801 (.n 0x682c8fe6f280f83812 .e .e) (.n 0x682c916501f09c3812 .e .e)) (.n 0x68304fe501f09c3801 (.n 0x682c93a7f1f09c3812 .e .e) .e)))) (.n 0xd0571fca03e138702401 (.n 0x7db41647f2809c3812 (.n 0x71b40fe501f09c3812 (.n 0x6832cfe501f09c3812 (.n 0x68305647f280f84e1c .e .e) (.n 0x6cb41647f280f84e1c .e .e)) (.n 0x7db40fe501f09c3812 (.n 0x7db40fe50138702401 .e .e) .e)) (.n 0xad2c8a03e138702401 (.n 0x8cb40fe501f09c3812 (.n 0x8cb40fe3e138702401 .e .e) (.n 0x8cb41647f1f09c3812 .e .e)) (.n 0xad34164501f09c3812 (.n 0xad2c8fe501f09c3812 .e .e) .e))) (.n 0xd0591fca03e138702405 (.n 0xd0591fca03e138702402 (.n 0xd0591fca03e138701c01 (.n 0xd0591fc983e138702401 .e .e) (.n 0xd0591fca03e138702401 .e .e)) (.n 0xd0591fca03e138702404 (.n 0xd0591fca03e138702403 .e .e) .e)) (.n 0xd0591fca03e13870240a (.n 0xd0591fca03e138702407 (.n 0xd0591fca03e138702406 .e .e) (.n 0xd0591fca03e138702408 .e .e)) (.n 0xd0591fca03e13870240d (.n 0xd0591fca03e13870240c .e .e) .e)))))

private def dead_8_c1 : BST :=
  (.n 0xd059274fe3e138702401 (.n 0xd0591fca04c1f09c3812 (.n 0xd0591fca03e1c8702401 (.n 0xd0591fca03e190702401 (.n 0xd0591fca03e138803812 (.n 0xd0591fca03e1387c3812 .e .e) (.n 0xd0591fca03e1388c3812 .e .e)) (.n 0xd0591fca03e1909c3812 (.n 0xd0591fca03e1909c3801 .e .e) .e)) (.n 0xd0591fca0441f09c3812 (.n 0xd0591fca03e1d89c3812 (.n 0xd0591fca03e1c89c3812 .e .e) (.n 0xd0591fca0441f09c3801 .e .e)) (.n 0xd0591fca0491f09c3812 (.n 0xd0591fca0461f09c3812 .e .e) .e))) (.n 0xd0591fcde501f09c3812 (.n 0xd0591fcc2501f09c3812 (.n 0xd0591fcc23e138702401 (.n 0xd0591fcb4501f09c3812 .e .e) (.n 0xd0591fcc2501f09c2401 .e .e)) (.n 0xd0591fcde501f0702401 (.n 0xd0591fcde3e138702401 .e .e) .e)) (.n 0xd05922cfe501f09c3812 (.n 0xd05922ca03e138702401 (.n 0xd059208fe501f09c3812 .e .e) (.n 0xd05922cfe501f09c3801 .e .e)) (.n 0xd05926cfe501f09c3812 (.n 0xd059248fe501f09c3812 .e .e) .e)))) (.n 0xe3682c8fe501f09c3812 (.n 0xd0659fca03e138702401 (.n 0xd0609fca03e138702401 (.n 0xd05929cfe501f09c3812 (.n 0xd059274fe501f09c3812 .e .e) (.n 0xd0592b8fe501f09c3812 .e .e)) (.n 0xd060ac8fe501f09c3812 (.n 0xd060ac8fe501f09c3801 .e .e) .e)) (.n 0xd9682c8fe501f09c3812 (.n 0xd2682c8fe501f09c3812 (.n 0xd065ac8fe501f09c3812 .e .e) (.n 0xd9682c8fe501f09c3801 .e .e)) (.n 0xe3681fca03e138702401 (.n 0xdd682c8fe501f09c3812 .e .e) .e))) (.n 0x119682c8fe3e138702401 (.n 0xfb682c8fe501f09c3812 (.n 0xfb681fca03e138702401 (.n 0xe6682c8fe501f09c3812 .e .e) (.n 0xfb682c8fe50138702401 .e .e)) (.n 0x119681fca03e138702401 (.n 0x109682c8fe501f09c3812 .e .e) .e)) (.n 0x15a591fca03e138702401 (.n 0x133682c8fe501f09c3812 (.n 0x119682c8fe501f09c3812 .e .e) (.n 0x152682c8fe501f09c3812 .e .e)) (.n 0x15a682c8fe501f09c3812 (.n 0x15a682c8a03e138702401 .e .e) .e)))))

private def dead_8 : BST :=
  (.n 0xd0591fca03e13870240e dead_8_c0 dead_8_c1)

private def dead_9 : BST :=
  (.n 0xd0591fca03e138702401 (.n 0x682c8fe501f09c3812 .e .e) .e)

private def dead : ℕ → BST
  | 0 => dead_0
  | 1 => dead_1
  | 2 => dead_2
  | 3 => dead_3
  | 4 => dead_4
  | 5 => dead_5
  | 6 => dead_6
  | 7 => dead_7
  | 8 => dead_8
  | 9 => dead_9
  | _ => .e

private theorem hvalid_0 : allBST (checkState dead_0 0) dead_1 = true := rfl

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_1 : allBST (checkState dead_1 1) dead_2 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_2_c0 : allBST (checkState dead_2 2) dead_3_c0 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_2_c1 : allBST (checkState dead_2 2) dead_3_c1 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_2_c2 : allBST (checkState dead_2 2) dead_3_c2 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_2_c3 : allBST (checkState dead_2 2) dead_3_c3 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_2 : allBST (checkState dead_2 2) dead_3 = true := by
  simp only [dead_3, allBST, hvalid_2_c0, hvalid_2_c1, hvalid_2_c2, hvalid_2_c3, Bool.and_true]
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_3_c0 : allBST (checkState dead_3 3) dead_4_c0 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_3_c1 : allBST (checkState dead_3 3) dead_4_c1 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_3_c2 : allBST (checkState dead_3 3) dead_4_c2 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_3_c3 : allBST (checkState dead_3 3) dead_4_c3 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_3_c4 : allBST (checkState dead_3 3) dead_4_c4 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_3_c5 : allBST (checkState dead_3 3) dead_4_c5 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_3_c6 : allBST (checkState dead_3 3) dead_4_c6 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_3_c7 : allBST (checkState dead_3 3) dead_4_c7 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_3_c8 : allBST (checkState dead_3 3) dead_4_c8 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_3_c9 : allBST (checkState dead_3 3) dead_4_c9 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_3_c10 : allBST (checkState dead_3 3) dead_4_c10 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_3_c11 : allBST (checkState dead_3 3) dead_4_c11 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_3_c12 : allBST (checkState dead_3 3) dead_4_c12 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_3_c13 : allBST (checkState dead_3 3) dead_4_c13 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_3_c14 : allBST (checkState dead_3 3) dead_4_c14 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_3_c15 : allBST (checkState dead_3 3) dead_4_c15 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_3 : allBST (checkState dead_3 3) dead_4 = true := by
  simp only [dead_4, allBST, hvalid_3_c0, hvalid_3_c1, hvalid_3_c2, hvalid_3_c3, hvalid_3_c4, hvalid_3_c5, hvalid_3_c6, hvalid_3_c7, hvalid_3_c8, hvalid_3_c9, hvalid_3_c10, hvalid_3_c11, hvalid_3_c12, hvalid_3_c13, hvalid_3_c14, hvalid_3_c15, Bool.and_true]
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c0 : allBST (checkState dead_4 4) dead_5_c0 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c1 : allBST (checkState dead_4 4) dead_5_c1 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c2 : allBST (checkState dead_4 4) dead_5_c2 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c3 : allBST (checkState dead_4 4) dead_5_c3 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c4 : allBST (checkState dead_4 4) dead_5_c4 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c5 : allBST (checkState dead_4 4) dead_5_c5 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c6 : allBST (checkState dead_4 4) dead_5_c6 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c7 : allBST (checkState dead_4 4) dead_5_c7 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c8 : allBST (checkState dead_4 4) dead_5_c8 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c9 : allBST (checkState dead_4 4) dead_5_c9 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c10 : allBST (checkState dead_4 4) dead_5_c10 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c11 : allBST (checkState dead_4 4) dead_5_c11 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c12 : allBST (checkState dead_4 4) dead_5_c12 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c13 : allBST (checkState dead_4 4) dead_5_c13 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c14 : allBST (checkState dead_4 4) dead_5_c14 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c15 : allBST (checkState dead_4 4) dead_5_c15 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c16 : allBST (checkState dead_4 4) dead_5_c16 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c17 : allBST (checkState dead_4 4) dead_5_c17 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c18 : allBST (checkState dead_4 4) dead_5_c18 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c19 : allBST (checkState dead_4 4) dead_5_c19 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c20 : allBST (checkState dead_4 4) dead_5_c20 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c21 : allBST (checkState dead_4 4) dead_5_c21 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c22 : allBST (checkState dead_4 4) dead_5_c22 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c23 : allBST (checkState dead_4 4) dead_5_c23 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c24 : allBST (checkState dead_4 4) dead_5_c24 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c25 : allBST (checkState dead_4 4) dead_5_c25 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c26 : allBST (checkState dead_4 4) dead_5_c26 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c27 : allBST (checkState dead_4 4) dead_5_c27 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c28 : allBST (checkState dead_4 4) dead_5_c28 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c29 : allBST (checkState dead_4 4) dead_5_c29 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c30 : allBST (checkState dead_4 4) dead_5_c30 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c31 : allBST (checkState dead_4 4) dead_5_c31 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c32 : allBST (checkState dead_4 4) dead_5_c32 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c33 : allBST (checkState dead_4 4) dead_5_c33 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c34 : allBST (checkState dead_4 4) dead_5_c34 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c35 : allBST (checkState dead_4 4) dead_5_c35 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c36 : allBST (checkState dead_4 4) dead_5_c36 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c37 : allBST (checkState dead_4 4) dead_5_c37 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c38 : allBST (checkState dead_4 4) dead_5_c38 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c39 : allBST (checkState dead_4 4) dead_5_c39 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c40 : allBST (checkState dead_4 4) dead_5_c40 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c41 : allBST (checkState dead_4 4) dead_5_c41 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c42 : allBST (checkState dead_4 4) dead_5_c42 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c43 : allBST (checkState dead_4 4) dead_5_c43 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c44 : allBST (checkState dead_4 4) dead_5_c44 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c45 : allBST (checkState dead_4 4) dead_5_c45 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c46 : allBST (checkState dead_4 4) dead_5_c46 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c47 : allBST (checkState dead_4 4) dead_5_c47 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c48 : allBST (checkState dead_4 4) dead_5_c48 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c49 : allBST (checkState dead_4 4) dead_5_c49 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c50 : allBST (checkState dead_4 4) dead_5_c50 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c51 : allBST (checkState dead_4 4) dead_5_c51 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c52 : allBST (checkState dead_4 4) dead_5_c52 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c53 : allBST (checkState dead_4 4) dead_5_c53 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c54 : allBST (checkState dead_4 4) dead_5_c54 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c55 : allBST (checkState dead_4 4) dead_5_c55 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c56 : allBST (checkState dead_4 4) dead_5_c56 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c57 : allBST (checkState dead_4 4) dead_5_c57 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c58 : allBST (checkState dead_4 4) dead_5_c58 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c59 : allBST (checkState dead_4 4) dead_5_c59 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c60 : allBST (checkState dead_4 4) dead_5_c60 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c61 : allBST (checkState dead_4 4) dead_5_c61 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c62 : allBST (checkState dead_4 4) dead_5_c62 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c63 : allBST (checkState dead_4 4) dead_5_c63 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4 : allBST (checkState dead_4 4) dead_5 = true := by
  simp only [dead_5, allBST, hvalid_4_c0, hvalid_4_c1, hvalid_4_c2, hvalid_4_c3, hvalid_4_c4, hvalid_4_c5, hvalid_4_c6, hvalid_4_c7, hvalid_4_c8, hvalid_4_c9, hvalid_4_c10, hvalid_4_c11, hvalid_4_c12, hvalid_4_c13, hvalid_4_c14, hvalid_4_c15, hvalid_4_c16, hvalid_4_c17, hvalid_4_c18, hvalid_4_c19, hvalid_4_c20, hvalid_4_c21, hvalid_4_c22, hvalid_4_c23, hvalid_4_c24, hvalid_4_c25, hvalid_4_c26, hvalid_4_c27, hvalid_4_c28, hvalid_4_c29, hvalid_4_c30, hvalid_4_c31, hvalid_4_c32, hvalid_4_c33, hvalid_4_c34, hvalid_4_c35, hvalid_4_c36, hvalid_4_c37, hvalid_4_c38, hvalid_4_c39, hvalid_4_c40, hvalid_4_c41, hvalid_4_c42, hvalid_4_c43, hvalid_4_c44, hvalid_4_c45, hvalid_4_c46, hvalid_4_c47, hvalid_4_c48, hvalid_4_c49, hvalid_4_c50, hvalid_4_c51, hvalid_4_c52, hvalid_4_c53, hvalid_4_c54, hvalid_4_c55, hvalid_4_c56, hvalid_4_c57, hvalid_4_c58, hvalid_4_c59, hvalid_4_c60, hvalid_4_c61, hvalid_4_c62, hvalid_4_c63, Bool.and_true]
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c0 : allBST (checkState dead_5 5) dead_6_c0 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c1 : allBST (checkState dead_5 5) dead_6_c1 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c2 : allBST (checkState dead_5 5) dead_6_c2 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c3 : allBST (checkState dead_5 5) dead_6_c3 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c4 : allBST (checkState dead_5 5) dead_6_c4 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c5 : allBST (checkState dead_5 5) dead_6_c5 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c6 : allBST (checkState dead_5 5) dead_6_c6 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c7 : allBST (checkState dead_5 5) dead_6_c7 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c8 : allBST (checkState dead_5 5) dead_6_c8 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c9 : allBST (checkState dead_5 5) dead_6_c9 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c10 : allBST (checkState dead_5 5) dead_6_c10 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c11 : allBST (checkState dead_5 5) dead_6_c11 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c12 : allBST (checkState dead_5 5) dead_6_c12 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c13 : allBST (checkState dead_5 5) dead_6_c13 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c14 : allBST (checkState dead_5 5) dead_6_c14 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c15 : allBST (checkState dead_5 5) dead_6_c15 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c16 : allBST (checkState dead_5 5) dead_6_c16 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c17 : allBST (checkState dead_5 5) dead_6_c17 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c18 : allBST (checkState dead_5 5) dead_6_c18 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c19 : allBST (checkState dead_5 5) dead_6_c19 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c20 : allBST (checkState dead_5 5) dead_6_c20 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c21 : allBST (checkState dead_5 5) dead_6_c21 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c22 : allBST (checkState dead_5 5) dead_6_c22 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c23 : allBST (checkState dead_5 5) dead_6_c23 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c24 : allBST (checkState dead_5 5) dead_6_c24 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c25 : allBST (checkState dead_5 5) dead_6_c25 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c26 : allBST (checkState dead_5 5) dead_6_c26 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c27 : allBST (checkState dead_5 5) dead_6_c27 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c28 : allBST (checkState dead_5 5) dead_6_c28 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c29 : allBST (checkState dead_5 5) dead_6_c29 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c30 : allBST (checkState dead_5 5) dead_6_c30 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c31 : allBST (checkState dead_5 5) dead_6_c31 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c32 : allBST (checkState dead_5 5) dead_6_c32 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c33 : allBST (checkState dead_5 5) dead_6_c33 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c34 : allBST (checkState dead_5 5) dead_6_c34 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c35 : allBST (checkState dead_5 5) dead_6_c35 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c36 : allBST (checkState dead_5 5) dead_6_c36 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c37 : allBST (checkState dead_5 5) dead_6_c37 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c38 : allBST (checkState dead_5 5) dead_6_c38 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c39 : allBST (checkState dead_5 5) dead_6_c39 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c40 : allBST (checkState dead_5 5) dead_6_c40 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c41 : allBST (checkState dead_5 5) dead_6_c41 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c42 : allBST (checkState dead_5 5) dead_6_c42 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c43 : allBST (checkState dead_5 5) dead_6_c43 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c44 : allBST (checkState dead_5 5) dead_6_c44 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c45 : allBST (checkState dead_5 5) dead_6_c45 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c46 : allBST (checkState dead_5 5) dead_6_c46 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c47 : allBST (checkState dead_5 5) dead_6_c47 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c48 : allBST (checkState dead_5 5) dead_6_c48 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c49 : allBST (checkState dead_5 5) dead_6_c49 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c50 : allBST (checkState dead_5 5) dead_6_c50 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c51 : allBST (checkState dead_5 5) dead_6_c51 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c52 : allBST (checkState dead_5 5) dead_6_c52 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c53 : allBST (checkState dead_5 5) dead_6_c53 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c54 : allBST (checkState dead_5 5) dead_6_c54 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c55 : allBST (checkState dead_5 5) dead_6_c55 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c56 : allBST (checkState dead_5 5) dead_6_c56 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c57 : allBST (checkState dead_5 5) dead_6_c57 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c58 : allBST (checkState dead_5 5) dead_6_c58 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c59 : allBST (checkState dead_5 5) dead_6_c59 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c60 : allBST (checkState dead_5 5) dead_6_c60 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c61 : allBST (checkState dead_5 5) dead_6_c61 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c62 : allBST (checkState dead_5 5) dead_6_c62 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c63 : allBST (checkState dead_5 5) dead_6_c63 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5 : allBST (checkState dead_5 5) dead_6 = true := by
  simp only [dead_6, allBST, hvalid_5_c0, hvalid_5_c1, hvalid_5_c2, hvalid_5_c3, hvalid_5_c4, hvalid_5_c5, hvalid_5_c6, hvalid_5_c7, hvalid_5_c8, hvalid_5_c9, hvalid_5_c10, hvalid_5_c11, hvalid_5_c12, hvalid_5_c13, hvalid_5_c14, hvalid_5_c15, hvalid_5_c16, hvalid_5_c17, hvalid_5_c18, hvalid_5_c19, hvalid_5_c20, hvalid_5_c21, hvalid_5_c22, hvalid_5_c23, hvalid_5_c24, hvalid_5_c25, hvalid_5_c26, hvalid_5_c27, hvalid_5_c28, hvalid_5_c29, hvalid_5_c30, hvalid_5_c31, hvalid_5_c32, hvalid_5_c33, hvalid_5_c34, hvalid_5_c35, hvalid_5_c36, hvalid_5_c37, hvalid_5_c38, hvalid_5_c39, hvalid_5_c40, hvalid_5_c41, hvalid_5_c42, hvalid_5_c43, hvalid_5_c44, hvalid_5_c45, hvalid_5_c46, hvalid_5_c47, hvalid_5_c48, hvalid_5_c49, hvalid_5_c50, hvalid_5_c51, hvalid_5_c52, hvalid_5_c53, hvalid_5_c54, hvalid_5_c55, hvalid_5_c56, hvalid_5_c57, hvalid_5_c58, hvalid_5_c59, hvalid_5_c60, hvalid_5_c61, hvalid_5_c62, hvalid_5_c63, Bool.and_true]
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_6_c0 : allBST (checkState dead_6 6) dead_7_c0 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_6_c1 : allBST (checkState dead_6 6) dead_7_c1 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_6_c2 : allBST (checkState dead_6 6) dead_7_c2 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_6_c3 : allBST (checkState dead_6 6) dead_7_c3 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_6_c4 : allBST (checkState dead_6 6) dead_7_c4 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_6_c5 : allBST (checkState dead_6 6) dead_7_c5 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_6_c6 : allBST (checkState dead_6 6) dead_7_c6 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_6_c7 : allBST (checkState dead_6 6) dead_7_c7 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_6_c8 : allBST (checkState dead_6 6) dead_7_c8 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_6_c9 : allBST (checkState dead_6 6) dead_7_c9 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_6_c10 : allBST (checkState dead_6 6) dead_7_c10 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_6_c11 : allBST (checkState dead_6 6) dead_7_c11 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_6_c12 : allBST (checkState dead_6 6) dead_7_c12 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_6_c13 : allBST (checkState dead_6 6) dead_7_c13 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_6_c14 : allBST (checkState dead_6 6) dead_7_c14 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_6_c15 : allBST (checkState dead_6 6) dead_7_c15 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_6 : allBST (checkState dead_6 6) dead_7 = true := by
  simp only [dead_7, allBST, hvalid_6_c0, hvalid_6_c1, hvalid_6_c2, hvalid_6_c3, hvalid_6_c4, hvalid_6_c5, hvalid_6_c6, hvalid_6_c7, hvalid_6_c8, hvalid_6_c9, hvalid_6_c10, hvalid_6_c11, hvalid_6_c12, hvalid_6_c13, hvalid_6_c14, hvalid_6_c15, Bool.and_true]
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_7_c0 : allBST (checkState dead_7 7) dead_8_c0 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_7_c1 : allBST (checkState dead_7 7) dead_8_c1 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_7 : allBST (checkState dead_7 7) dead_8 = true := by
  simp only [dead_8, allBST, hvalid_7_c0, hvalid_7_c1, Bool.and_true]
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_8 : allBST (checkState dead_8 8) dead_9 = true := by
  decide +kernel

private theorem hvalid_all (r : ℕ) (hr : r < 9) :
    allBST (checkState (dead r) r) (dead (r + 1)) = true := by
  match r with
  | 0 => exact hvalid_0
  | 1 => exact hvalid_1
  | 2 => exact hvalid_2
  | 3 => exact hvalid_3
  | 4 => exact hvalid_4
  | 5 => exact hvalid_5
  | 6 => exact hvalid_6
  | 7 => exact hvalid_7
  | 8 => exact hvalid_8
  | n + 9 => omega

private def DeadCode (r : ℕ) (S : Finset W) : Prop :=
  ∃ code : ℕ, bstMem code (dead r) = true ∧ ((decode 11 code).map wireW).toFinset = S

private theorem inDead_sound {r : ℕ} {w : W} {keptIds : List ℕ}
    (hb : ∀ i ∈ keptIds, i + 1 < 512)
    (h : inDead (dead r) w keptIds = true) :
    DeadCode r (insert w (keptIds.map wireW).toFinset) := by
  unfold inDead at h
  cases hid : idOf w wireIdTree with
  | none => simp [hid] at h
  | some wid =>
    simp only [hid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨⟨hw, hwid⟩, hlen, hmem⟩
    refine ⟨encode (sortNat (wid :: keptIds)), hmem, ?_⟩
    have hball : ∀ i ∈ sortNat (wid :: keptIds), i + 1 < 512 := by
      intro i hi
      rw [mem_sortNat] at hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact hwid
      · exact hb i hi
    rw [decode_encode 11 _ hlen hball]
    ext u
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_insert]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [mem_sortNat] at hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact Or.inl hw
      · exact Or.inr ⟨i, hi, rfl⟩
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨wid, (mem_sortNat _ _).mpr (by simp), hw⟩
      · exact ⟨i, (mem_sortNat _ _).mpr (List.mem_cons_of_mem _ hi), rfl⟩

private theorem checkPair_sound {r aId bId : ℕ} {rIds keptIds : List ℕ} {z : W}
    (hcp : checkPair (dead r) r aId bId rIds = true)
    (hb : ∀ i ∈ aId :: bId :: rIds, i + 1 < 512)
    (hz : z ∈ basicOps (wireW aId) (wireW bId))
    (hnot : z ≠ wireW aId ∧ z ≠ wireW bId ∧ z ∉ rIds.map wireW)
    (hk : keptIds ∈ keepChoices aId bId rIds)
    (hlen : keptIds.length ≤ r)
    (hcut : cuts (z :: keptIds.map wireW) = allP) :
    DeadCode r (insert z (keptIds.map wireW).toFinset) := by
  unfold checkPair at hcp
  have hze := List.all_eq_true.mp hcp z (List.mem_toFinset.mp hz)
  have hcond : (z == wireW aId || z == wireW bId || (rIds.map wireW).elem z) = false := by
    simp [hnot.1, hnot.2.1, hnot.2.2]
  simp only [hcond, Bool.false_eq_true, ite_false, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at hze
  have hbk : ∀ i ∈ keptIds, i + 1 < 512 := by
    simp only [keepChoices, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact fun i hi => hb i (by simp [hi])
    · exact fun i hi => hb i (by rcases List.mem_cons.mp hi with rfl | hi <;> simp [hi])
    · exact fun i hi => hb i (by rcases List.mem_cons.mp hi with rfl | hi <;> simp [hi])
    · exact hb
  simp only [keepChoices, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · simp only [cuts, List.foldr_cons] at hcut
    apply inDead_sound hbk
    rcases hze.1.1.1 with (h1 | h2) | h3
    · exact False.elim (h1 hlen)
    · exact False.elim (h2 hcut)
    · exact h3
  · simp only [List.map_cons, cuts, List.foldr_cons] at hcut
    simp only [List.length_cons] at hlen
    have hcut' : (sep z ||| cuts (rIds.map wireW)) ||| sep (wireW aId) = allP := by
      rw [← hcut]; unfold cuts; ac_rfl
    apply inDead_sound hbk
    rcases hze.1.1.2 with (h1 | h2) | h3
    · exact False.elim (h1 hlen)
    · exact False.elim (h2 hcut')
    · exact h3
  · simp only [List.map_cons, cuts, List.foldr_cons] at hcut
    simp only [List.length_cons] at hlen
    have hcut' : (sep z ||| cuts (rIds.map wireW)) ||| sep (wireW bId) = allP := by
      rw [← hcut]; unfold cuts; ac_rfl
    apply inDead_sound hbk
    rcases hze.1.2 with (h1 | h2) | h3
    · exact False.elim (h1 hlen)
    · exact False.elim (h2 hcut')
    · exact h3
  · simp only [List.map_cons, cuts, List.foldr_cons] at hcut
    simp only [List.length_cons] at hlen
    have hcut' : ((sep z ||| cuts (rIds.map wireW)) ||| sep (wireW aId)) ||| sep (wireW bId) = allP := by
      rw [← hcut]; unfold cuts; ac_rfl
    apply inDead_sound hbk
    rcases hze.2 with (h1 | h2) | h3
    · exact False.elim (h1 hlen)
    · exact False.elim (h2 hcut')
    · exact h3

private theorem dead_sound : ∀ r ≤ 9, ∀ S : Finset W, DeadCode r S → ¬ live basicOps goal r S := by
  intro r
  induction r with
  | zero =>
    intro _ S ⟨code, hmem, _⟩ _
    simp [dead, dead_0, bstMem] at hmem
  | succ r ih =>
    intro hr S ⟨code, hmem, hS⟩ hl
    have hchk := allBST_mem (hvalid_all r (by omega)) hmem
    unfold checkState at hchk
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hchk
    rcases hchk with ⟨⟨⟨hsort, hnegoal⟩, hallB⟩, hpairs⟩
    set ids := decode 11 code
    have hndW : (ids.map wireW).Nodup := strictSorted_nodup hsort
    have hallB' : ∀ i ∈ ids, i + 1 < 512 := fun i hi =>
      decide_eq_true_eq.mp (List.all_eq_true.mp hallB i hi)
    rcases first_live hl with hdone | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · exact hnegoal (singleton_list hndW (hS.trans hdone))
    · have ha' : a ∈ ids.map wireW := List.mem_toFinset.mp (hS ▸ ha)
      have hb' : b ∈ ids.map wireW := List.mem_toFinset.mp (hS ▸ hb)
      obtain ⟨aId, haId, rfl⟩ := List.mem_map.mp ha'
      obtain ⟨bId, hbId, rfl⟩ := List.mem_map.mp hb'
      have habId : aId ≠ bId := fun e => hab (e ▸ rfl)
      obtain ⟨rIds, hm, hp⟩ := pick_two haId hbId habId
      have go {xId yId : ℕ} (perm : ids.Perm (xId :: yId :: rIds))
          (hset : (ids.map wireW).toFinset = insert (wireW xId) (insert (wireW yId) needed))
          (hop : z ∈ basicOps (wireW xId) (wireW yId))
          (hpair : (xId, yId, rIds) ∈ pairs ids) : False := by
        obtain ⟨keptIds, hk, hnk, hfin⟩ := recover_kept_map perm hndW hset
        have hznew : z ∉ keptIds.map wireW := by
          intro hu
          apply hout
          rw [← hS, hset]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
        have hndZ : (z :: keptIds.map wireW).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
        have hl' : live basicOps goal r (z :: keptIds.map wireW).toFinset := by
          simpa [hfin] using tail
        have hc := live_card hl'
        rw [List.toFinset_card_of_nodup hndZ, List.length_cons, List.length_map] at hc
        have hnot : z ≠ wireW xId ∧ z ≠ wireW yId ∧ z ∉ rIds.map wireW := by
          have hzout : z ∉ ids.map wireW := fun hu => hout (hS ▸ List.mem_toFinset.mpr hu)
          have hpW := (perm.map wireW).mem_iff (a := z)
          simp only [List.map_cons, List.mem_cons] at hpW
          exact ⟨fun e => hzout (hpW.mpr (.inl e)),
                 fun e => hzout (hpW.mpr (.inr (.inl e))),
                 fun hu => hzout (hpW.mpr (.inr (.inr hu)))⟩
        have hbx : ∀ i ∈ xId :: yId :: rIds, i + 1 < 512 := fun i hi =>
          hallB' i (perm.mem_iff.mpr hi)
        have hcp := List.all_eq_true.mp hpairs (xId, yId, rIds) hpair
        have hdc := checkPair_sound hcp hbx hop hnot hk (by omega) (cuts_full hl')
        exact ih (by omega) _ hdc (hfin ▸ tail)
      rcases hm with direct | swap
      · exact go hp (hS.trans hs) hz direct
      · exact go (hp.trans (.swap _ _ _)) (by rw [hS, hs, Finset.insert_comm])
          (ops_swap (wireW aId) (wireW bId) ▸ hz) swap

private def A : Fin 6 → Fin 6 → Bool :=
  fun (u : Fin 6) (v : Fin 6) => (2617310191 : ℕ).testBit (6 * u.val + v.val) && decide (u ∈ ({0, 2, 4, 5} : Finset (Fin 6))) && decide (v ∈ ({1, 2, 4, 5} : Finset (Fin 6)))

private def posL : List (Fin 6 × Fin 6) := [(0, 1), (0, 2), (0, 5), (2, 1), (2, 2), (4, 2), (4, 4), (5, 1)]

private def negL : List (Fin 6 × Fin 6) := [(0, 4), (2, 4), (2, 5), (4, 1), (4, 5), (5, 2), (5, 4), (5, 5)]

private def samp (i : Fin 128) : Fin 6 × Fin 6 :=
  if i.val < 64 then negL.getD (i.val % 8) (0, 0)
  else posL.getD ((i.val - 64) / 8) (0, 0)

private def rawInputs : List W := [0xffffff0101010101010101, 0x0, 0xffff0000000606060606060606, 0x0, 0xffff00000000001818181818181818, 0xff00000000000000e0e0e0e0e0e0e0e0, 0x0, 0xff000000ff0000ff0808080808080808, 0xffff0000ff002020202020202020, 0x0, 0xff0000000000004343434343434343, 0xff00009494949494949494]

private def activeInputs : List W := [0xffffff0101010101010101, 0xffff0000000606060606060606, 0xffff00000000001818181818181818, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000ff0000ff0808080808080808, 0xffff0000ff002020202020202020, 0xff0000000000004343434343434343, 0xff00009494949494949494]

private theorem input_rows : ∀ i : Fin 128,
    rawInputs.map (bit i) = PEqualNP.Represents.oneEach (samp i).1 (samp i).2 := by
  decide +kernel

private theorem goal_rows : ∀ i : Fin 128, bit i goal = A (samp i).1 (samp i).2 := by
  decide +kernel

private theorem rows_eval (C : Circuit) (hr : PEqualNP.Represents.Represents A C) (i : Fin 128) :
    (C.gates.foldl step (rawInputs.map (bit i))).getD C.output false = bit i goal := by
  rw [input_rows i, goal_rows i]
  exact hr (samp i).1 (samp i).2

private theorem active_inputs_check : (rawInputs.all fun u => u == 0 || activeInputs.contains u) = true := by
  decide +kernel

private theorem initial_rep : represents activeInputs.toFinset rawInputs := by
  intro u hu
  have hc := List.all_eq_true.mp active_inputs_check u hu
  have h : u = 0 ∨ u ∈ activeInputs := by simpa using hc
  exact h.elim (fun hz => .inl hz) (fun hi => .inr (.inr (List.mem_toFinset.mpr hi)))

private theorem get_build (C : Circuit) (hg : Monotone2 C) (hr : PEqualNP.Represents.Represents A C) :
    build basicOps goal C.gates.length activeInputs.toFinset :=
  compile C.gates C.output hg rawInputs activeInputs.toFinset initial_rep (rows_eval C hr)

private theorem extend_live {m n : ℕ} {s : Finset W} (le : m ≤ n) (h : live basicOps goal m s) :
    live basicOps goal n s := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

private theorem inputs_nodup : activeInputs.Nodup := by decide +kernel

private def inDeadList (tbl : BST) (l : List W) : Bool :=
  match l.mapM (fun w => idOf w wireIdTree) with
  | none => false
  | some ids =>
    ids.map wireW == l &&
    ids.all (fun i => decide (i + 1 < 512)) &&
    let s := sortNat ids
    decide (s.length ≤ 11) &&
    bstMem (encode s) tbl

private theorem inDeadList_sound {r : ℕ} {l : List W}
    (h : inDeadList (dead r) l = true) : DeadCode r l.toFinset := by
  unfold inDeadList at h
  cases hm : l.mapM (fun w => idOf w wireIdTree) with
  | none => simp [hm] at h
  | some ids =>
    simp only [hm, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨⟨hmap, hallB⟩, hlen, hmem⟩
    refine ⟨encode (sortNat ids), hmem, ?_⟩
    have hb : ∀ i ∈ sortNat ids, i + 1 < 512 := fun i hi =>
      decide_eq_true_eq.mp (List.all_eq_true.mp hallB i ((mem_sortNat i ids).mp hi))
    rw [decode_encode 11 _ hlen hb]
    rw [← hmap]
    ext u
    simp only [List.mem_toFinset, List.mem_map, mem_sortNat]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem all_front : activeInputs.sublists.all
    (fun l => decide (10 < l.length) || (cuts l != allP) || inDeadList (dead 9) l) = true := by
  decide +kernel

theorem no_small (C : Circuit) (hm : Monotone2 C) (hs : C.size ≤ 9)
    (hr : PEqualNP.Represents.Represents A C) : False := by
  obtain ⟨S, hsub, hl⟩ := compress (get_build C hm hr)
  have hlK : live basicOps goal 9 S := extend_live hs hl
  let l := activeInputs.filter (fun w => decide (w ∈ S))
  have hlS : l.toFinset = S := by
    ext v
    simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨List.mem_toFinset.mp (hsub h), h⟩
  have hnd : l.Nodup := inputs_nodup.filter _
  have hcard := live_card hlK
  rw [← hlS, List.toFinset_card_of_nodup hnd] at hcard
  have hcut := cuts_full (hlS ▸ hlK)
  have hmem : l ∈ activeInputs.sublists := List.mem_sublists.mpr List.filter_sublist
  have hrow := List.all_eq_true.mp all_front l hmem
  have hlen : decide (10 < l.length) = false := by simp; omega
  have hcutf : (cuts l != allP) = false := by simp [hcut]
  rw [hlen, hcutf] at hrow
  simp only [Bool.false_or] at hrow
  have hdc := inDeadList_sound hrow
  exact dead_sound 9 (le_refl _) S (hlS ▸ hdc) hlK

end PEqualNP.Outside.V_meta_124143__k13_aux

theorem PEqualNP.Outside.V_meta_124143__k13 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 2617310191 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 2617310191 (6 * i.val + j.val)) C →
  13 ≤ C.size) := by
  refine ⟨?_, ?_⟩
  · exact ⟨({ gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [8, 9] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [6, 7] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [13, 12] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0, 1] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [12, 10] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [14, 11] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [15, 17] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [2, 14] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [4, 16] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [5, 7] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [18, 19] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [22, 20] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [23, 21] }], output := 24 } : PEqualNP.CircuitLowerBounds.Circuit),
      by simp [PEqualNP.MetaComplexity.Monotone2], by decide, by decide, by decide +kernel⟩
  · intro C hm _ hr
    by_contra hlt
    have hs : C.size ≤ 12 := by omega
    obtain ⟨s, hD, hbound⟩ := PEqualNP.Outside.V_meta_124143__k13_aux.RepInduced.induced 6 6 12
      (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 2617310191 (6 * i.val + j.val)) ({0, 2, 4, 5} : Finset (Fin 6)) ({1, 2, 4, 5} : Finset (Fin 6))
      (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨C, hm, hs, hr⟩
    have h1 : (Finset.univ.filter (fun a : Fin 6 => ∃ b : Fin 6, Nat.testBit 2617310191 (6 * a.val + b.val) = true ∧ ∃ a' : Fin 6, Nat.testBit 2617310191 (6 * a'.val + b.val) = false)).card = 5 := by decide +kernel
    have h2 : (Finset.univ.filter (fun b : Fin 6 => ∃ a : Fin 6, Nat.testBit 2617310191 (6 * a.val + b.val) = true ∧ ∃ b' : Fin 6, Nat.testBit 2617310191 (6 * a.val + b'.val) = false)).card = 6 := by decide +kernel
    have h3 : (({0, 2, 4, 5} : Finset (Fin 6)).filter (fun a => ∃ b ∈ ({1, 2, 4, 5} : Finset (Fin 6)), Nat.testBit 2617310191 (6 * a.val + b.val) = true)).card = 4 := by decide +kernel
    have h4 : (({1, 2, 4, 5} : Finset (Fin 6)).filter (fun b => ∃ a ∈ ({0, 2, 4, 5} : Finset (Fin 6)), Nat.testBit 2617310191 (6 * a.val + b.val) = true)).card = 4 := by decide +kernel
    change s + ((Finset.univ.filter (fun a : Fin 6 => ∃ b : Fin 6, Nat.testBit 2617310191 (6 * a.val + b.val) = true ∧ ∃ a' : Fin 6, Nat.testBit 2617310191 (6 * a'.val + b.val) = false)).card + (Finset.univ.filter (fun b : Fin 6 => ∃ a : Fin 6, Nat.testBit 2617310191 (6 * a.val + b.val) = true ∧ ∃ b' : Fin 6, Nat.testBit 2617310191 (6 * a.val + b'.val) = false)).card) ≤ 12 + ((({0, 2, 4, 5} : Finset (Fin 6)).filter (fun a => ∃ b ∈ ({1, 2, 4, 5} : Finset (Fin 6)), Nat.testBit 2617310191 (6 * a.val + b.val) = true)).card + (({1, 2, 4, 5} : Finset (Fin 6)).filter (fun b => ∃ a ∈ ({0, 2, 4, 5} : Finset (Fin 6)), Nat.testBit 2617310191 (6 * a.val + b.val) = true)).card) at hbound
    rw [h1, h2, h3, h4] at hbound
    obtain ⟨D, hmD, hsD, hrD⟩ := hD
    exact PEqualNP.Outside.V_meta_124143__k13_aux.no_small D hmD (by omega) hrD
