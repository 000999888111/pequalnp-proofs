import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3124_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def run (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

theorem run_length (gs : List Gate) (x : List Bool) :
    (run gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [run]
  | cons g gs ih =>
    rw [show run (g :: gs) x = run gs (x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)]) by rfl, ih]
    simp
    omega

theorem run_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    run (gs ++ [g]) x = run gs x ++ [g.op.eval (g.inputs.map fun i => (run gs x).getD i false)] := by
  simp [run, List.foldl_append]

structure Net (n : ℕ) where
  gates : List Gate
  positive : Monotone2 ⟨gates, 0⟩
  back : ∀ j (hj : j < gates.length), ∀ i ∈ gates[j].inputs, i < n + j

def initial (n : ℕ) : Net n := ⟨[], by simp [Monotone2], by simp⟩

variable {n : ℕ}

def Has (p : Net n) (f : (Fin n → Bool) → Bool) :=
  ∃ i, i < n + p.gates.length ∧ ∀ x, (run p.gates (List.ofFn x)).getD i false = f x

def Extend (p q : Net n) (budget : ℕ) : Prop :=
  (∀ f, Has p f → Has q f) ∧ q.gates.length ≤ p.gates.length + budget

theorem extend_refl (p : Net n) : Extend p p 0 := by simp [Extend]

theorem extend_trans {p q r : Net n} {a b : ℕ}
    (pq : Extend p q a) (qr : Extend q r b) : Extend p r (a + b) :=
  ⟨fun f h => qr.1 _ (pq.1 _ h), by have := pq.2; have := qr.2; omega⟩

theorem extend_of_le {p q : Net n} {a b : ℕ} (h : Extend p q a) (le : a ≤ b) :
    Extend p q b := ⟨h.1, by have := h.2; omega⟩

def snoc (p : Net n) (g : Gate)
    (op : g.op = .and ∨ g.op = .or) (arity : g.inputs.length ≤ 2)
    (ok : ∀ i ∈ g.inputs, i < n + p.gates.length) : Net n where
  gates := p.gates ++ [g]
  positive := by
    intro v hv
    rcases List.mem_append.mp hv with old | last
    · exact p.positive v old
    · have eq := List.mem_singleton.mp last
      subst v
      exact ⟨op, arity⟩
  back := by
    intro j hj i hi
    by_cases h : j < p.gates.length
    · rw [List.getElem_append_left h] at hi
      exact p.back j h i hi
    · have len : j = p.gates.length := by simp at hj; omega
      subst j
      simp at hi
      exact ok i hi

theorem emit (p : Net n) (g : Gate)
    (op : g.op = .and ∨ g.op = .or) (arity : g.inputs.length ≤ 2)
    (ok : ∀ i ∈ g.inputs, i < n + p.gates.length) :
    ∃ q, Extend p q 1 ∧ Has q
      (fun x => g.op.eval (g.inputs.map fun i => (run p.gates (List.ofFn x)).getD i false)) := by
  let q := snoc p g op arity ok
  have width (x : Fin n → Bool) : (run p.gates (List.ofFn x)).length = n + p.gates.length := by
    simp [run_length]
  refine ⟨q, ⟨?_, by simp [q, snoc]⟩, n + p.gates.length, by simp [q, snoc], ?_⟩
  · rintro f ⟨i, hi, read⟩
    refine ⟨i, by simp [q,snoc]; omega, ?_⟩
    intro x
    change (run (p.gates ++ [g]) (List.ofFn x)).getD i false = _
    rw [run_snoc, List.getD_append _ _ _ _ ((width x).symm ▸ hi), read]
  · intro x
    change (run (p.gates ++ [g]) (List.ofFn x)).getD (n + p.gates.length) false = _
    rw [run_snoc, ← width x]
    simp

theorem binary (p : Net n) (a b : (Fin n → Bool) → Bool) (ha : Has p a) (hb : Has p b)
    (conjunction : Bool) : ∃ q, Extend p q 1 ∧
      Has q (fun x => if conjunction then a x && b x else a x || b x) := by
  obtain ⟨i, hi, ai⟩ := ha
  obtain ⟨j, hj, bj⟩ := hb
  let g : Gate := ⟨if conjunction then .and else .or, [i,j]⟩
  obtain ⟨q, hq, ⟨w, hw, read⟩⟩ := emit p g (by cases conjunction <;> simp [g])
    (by simp [g]) (by simp [g,hi,hj])
  refine ⟨q, hq, w, hw, fun x => ?_⟩
  rw [read x]
  cases conjunction <;> simp only [g, Bool.false_eq_true, ite_false, ite_true, List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil, List.any_cons, List.any_nil, id_eq, ai, bj, Bool.and_true, Bool.or_false]

theorem const (p : Net n) (b : Bool) :
    ∃ q, Extend p q 1 ∧ Has q (fun _ => b) := by
  let g : Gate := ⟨if b then .and else .or, []⟩
  obtain ⟨q, hq, ⟨w, hw, read⟩⟩ := emit p g (by cases b <;> simp [g]) (by simp [g]) (by simp [g])
  exact ⟨q, hq, w, hw, fun x => by rw [read x]; cases b <;> rfl⟩

theorem get_input (j : Fin n) : Has (initial n) (fun x => x j) := by
  refine ⟨j.val, by simpa [initial] using j.isLt, fun x => ?_⟩
  change (List.ofFn x).getD (j : Nat) false = x j
  rw [List.getD_eq_getElem _ _ (by simpa using j.isLt)]
  simp

theorem fold {A : Type} (p : Net n) (b : Bool)
    (base : Has p (fun _ => b)) (l : List A) (f : A → (Fin n → Bool) → Bool)
    (ready : ∀ i ∈ l, Has p (f i)) :
    ∃ q, Extend p q l.length ∧ Has q
      (fun x => if b then l.all (fun i => f i x) else l.any (fun i => f i x)) := by
  induction l with
  | nil =>
    refine ⟨p, extend_refl _, ?_⟩
    cases b <;> simpa using base
  | cons i l ih =>
    obtain ⟨q, hq, read⟩ := ih (fun j hj => ready j (by simp [hj]))
    obtain ⟨r, hr, answer⟩ := binary q _ _ (hq.1 _ (ready i (by simp))) read b
    exact ⟨r, by simpa using extend_trans hq hr, by cases b <;> simpa using answer⟩

theorem batch {A : Type} (p : Net n) (l : List A) (f : A → (Fin n → Bool) → Bool) (budget : ℕ)
    (build : ∀ a ∈ l, ∀ q : Net n, (∀ g, Has p g → Has q g) →
      ∃ r, Extend q r budget ∧ Has r (f a)) :
    ∃ r, Extend p r (l.length * budget) ∧ ∀ a ∈ l, Has r (f a) := by
  induction l with
  | nil => exact ⟨p, by simpa using extend_refl p, by simp⟩
  | cons a l ih =>
    obtain ⟨q, hq, old⟩ := ih (fun i hi => build i (by simp [hi]))
    obtain ⟨r, hr, ans⟩ := build a (by simp) q hq.1
    refine ⟨r, by simpa [Nat.succ_mul] using extend_trans hq hr, ?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hm
    · exact ans
    · exact hr.1 _ (old i hm)

end PEqualNP.Outside.L_lib_3124_aux

namespace PEqualNP.Outside.L_lib_3124_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev Signal (d : ℕ) := (Fin d → Bool) → Bool

noncomputable def states (A : Type) [Fintype A] : List A := Finset.univ.toList

theorem states_length (A : Type) [Fintype A] : (states A).length = Fintype.card A := by simp [states]

theorem states_mem {A : Type} [Fintype A] (a : A) : a ∈ states A := by simp [states]

variable {d n : ℕ} {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [Nonempty A]

def feasible (R : V → V → Prop) (F : Finset V)
    (p : V → A → Signal d) (c : V → V → A → A → Signal d) (x : Fin d → Bool) : Prop :=
  ∃ a : V → A, (∀ v ∈ F, p v (a v) x = true) ∧
    ∀ v ∈ F, ∀ w ∈ F, R v w → c v w (a v) (a w) x = true

noncomputable def leaf (p : V → A → Signal d) (v : V) : Signal d :=
  fun x => (states A).any (fun a => p v a x)

noncomputable def msg (p : V → A → Signal d) (c : V → V → A → A → Signal d) (v w : V) (b : A) : Signal d :=
  fun x => p w b x && (states A).any (fun a => p v a x && c v w a b x)

theorem leaf_correct (p : V → A → Signal d) (v : V) (x : Fin d → Bool) :
    leaf p v x = true ↔ ∃ a, p v a x = true := by
  simp [leaf, List.any_eq_true, states_mem]

theorem msg_correct (p : V → A → Signal d) (c : V → V → A → A → Signal d) (v w : V)
    (b : A) (x : Fin d → Bool) :
    msg p c v w b x = true ↔ p w b x = true ∧ ∃ a, p v a x = true ∧ c v w a b x = true := by
  simp [msg, List.any_eq_true, states_mem]

theorem isolated {R : V → V → Prop} {F : Finset V} {v : V}
    (hv : v ∈ F) (noIn : ∀ w ∈ F, ¬ R w v) (noOut : ∀ w ∈ F, ¬ R v w)
    (p : V → A → Signal d) (c : V → V → A → A → Signal d) (x : Fin d → Bool) :
    feasible R F p c x ↔ leaf p v x = true ∧ feasible R (F.erase v) p c x := by
  classical
  constructor
  · rintro ⟨a, ha, hc⟩
    exact ⟨(leaf_correct p v x).mpr ⟨a v, ha v hv⟩,
      a, fun w h => ha w (Finset.mem_of_mem_erase h),
      fun i hi j hj => hc i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj)⟩
  · rintro ⟨hl, a, ha, hc⟩
    obtain ⟨b, hb⟩ := (leaf_correct p v x).mp hl
    refine ⟨Function.update a v b, ?_, ?_⟩
    · intro w h
      by_cases e : w = v
      · subst w; simpa
      · simpa [Function.update_of_ne e] using ha w (Finset.mem_erase.mpr ⟨e,h⟩)
    · intro i hi j hj hr
      have neI : i ≠ v := fun e => noOut j hj (e ▸ hr)
      have neJ : j ≠ v := fun e => noIn i hi (e ▸ hr)
      simpa [Function.update_of_ne neI, Function.update_of_ne neJ] using
        hc i (Finset.mem_erase.mpr ⟨neI,hi⟩) j (Finset.mem_erase.mpr ⟨neJ,hj⟩) hr

theorem join_leaf {R : V → V → Prop} {F : Finset V} {v w : V}
    (hv : v ∈ F) (hw : w ∈ F.erase v) (noIn : ∀ j ∈ F, ¬ R j v)
    (out : ∀ j ∈ F, R v j ↔ j = w)
    (p : V → A → Signal d) (c : V → V → A → A → Signal d) (x : Fin d → Bool) :
    feasible R F p c x ↔ feasible R (F.erase v) (Function.update p w (msg p c v w)) c x := by
  classical
  have hr : R v w := (out w (Finset.mem_of_mem_erase hw)).mpr rfl
  constructor
  · rintro ⟨a, ha, hc⟩
    refine ⟨a, ?_, fun i hi j hj => hc i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj)⟩
    intro i hi
    by_cases e : i = w
    · subst i
      rw [Function.update_self, msg_correct]
      exact ⟨ha w (Finset.mem_of_mem_erase hw), a v, ha v hv, hc v hv w (Finset.mem_of_mem_erase hw) hr⟩
    · simpa [Function.update_of_ne e] using ha i (Finset.mem_of_mem_erase hi)
  · rintro ⟨a, ha, hc⟩
    have h := ha w hw
    rw [Function.update_self, msg_correct] at h
    obtain ⟨hw', b, hb, hbc⟩ := h
    refine ⟨Function.update a v b, ?_, ?_⟩
    · intro i hi
      by_cases e : i = v
      · subst i; simpa
      · by_cases e' : i = w
        · subst i; simpa [Function.update_of_ne (Finset.ne_of_mem_erase hw)] using hw'
        · simpa [Function.update_of_ne e, Function.update_of_ne e'] using
            ha i (Finset.mem_erase.mpr ⟨e,hi⟩)
    · intro i hi j hj hij
      have neJ : j ≠ v := fun e => noIn i hi (e ▸ hij)
      by_cases e : i = v
      · subst i
        have ej : j = w := (out j hj).mp hij
        subst j
        simpa [Function.update_of_ne neJ] using hbc
      · simpa [Function.update_of_ne e, Function.update_of_ne neJ] using
          hc i (Finset.mem_erase.mpr ⟨e,hi⟩) j (Finset.mem_erase.mpr ⟨neJ,hj⟩) hij

theorem compile_msg (card : Fintype.card A = 6) (net : Net d) (v w : V) (b : A)
    (p : V → A → Signal d) (c : V → V → A → A → Signal d)
    (zero : Has net (fun _ => false)) (pv : ∀ a, Has net (p v a))
    (pw : Has net (p w b)) (edge : ∀ a, Has net (c v w a b)) :
    ∃ q, Extend net q 13 ∧ Has q (msg p c v w b) := by
  obtain ⟨q, hq, ands⟩ := batch net (states A) (fun a x => p v a x && c v w a b x) 1
    (fun a _ q grow => by
      simpa using binary q _ _ (grow _ (pv a)) (grow _ (edge a)) true)
  obtain ⟨r, hr, orResult⟩ := fold q false (hq.1 _ zero) (states A)
    (fun a x => p v a x && c v w a b x) ands
  obtain ⟨s, hs, result⟩ := binary r _ _ (hr.1 _ (hq.1 _ pw)) (by simpa using orResult) true
  refine ⟨s, ?_, ?_⟩
  · simpa [states_length, card] using extend_trans (extend_trans hq hr) hs
  · exact result

theorem min_vertex (order : V → Fin n) (injective : Function.Injective order)
    (F : Finset V) (hF : F.Nonempty) :
    ∃ v ∈ F, ∀ w ∈ F, w ≠ v → order v < order w := by
  classical
  let G := F.image order
  have hG : G.Nonempty := hF.image _
  obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp (Finset.min'_mem G hG)
  refine ⟨v,hv,fun w hw hne => ?_⟩
  have le := Finset.min'_le G (order w) (Finset.mem_image_of_mem order hw)
  rw [← eq] at le
  exact lt_of_le_of_ne le (fun h => hne (injective h.symm))

theorem forest (card : Fintype.card A = 6) (order : V → Fin n) (injective : Function.Injective order)
    (R : V → V → Prop) (allowed : Finset V)
    (forward : ∀ v w, R v w → order v < order w)
    (unique : ∀ v ∈ allowed, ∀ i ∈ allowed, ∀ j ∈ allowed, R v i → R v j → i = j)
    (F : Finset V) (subset : F ⊆ allowed)
    (p : V → A → Signal d) (c : V → V → A → A → Signal d)
    (net : Net d) (zero : Has net (fun _ => false)) (one : Has net (fun _ => true))
    (unary : ∀ v ∈ F, ∀ a, Has net (p v a))
    (edge : ∀ v ∈ F, ∀ w ∈ F, R v w → ∀ a b, Has net (c v w a b)) :
    ∃ q f, Extend net q (79 * F.card) ∧ Has q f ∧ ∀ x, f x = true ↔ feasible R F p c x := by
  classical
  revert subset p net
  refine Finset.strongInductionOn F ?_
  intro F ih subset p net zero one unary edge
  by_cases hF : F.Nonempty
  · obtain ⟨v, hv, minimum⟩ := min_vertex order injective F hF
    have rem : F.erase v ⊆ F := Finset.erase_subset _ _
    have proper : F.erase v ⊂ F := Finset.erase_ssubset hv
    have count := Finset.card_erase_add_one hv
    have noIn (w : V) (hw : w ∈ F) : ¬ R w v := by
      intro hr
      have h := forward w v hr
      by_cases e : w = v
      · subst w; exact (lt_irrefl _ h)
      · exact (not_lt_of_gt (minimum w hw e)) h
    by_cases has : ∃ w ∈ F, R v w
    · obtain ⟨w, hw, hr⟩ := has
      have ne : w ≠ v := fun h => noIn w hw (h ▸ hr)
      have hw' : w ∈ F.erase v := Finset.mem_erase.mpr ⟨ne,hw⟩
      have out (j : V) (hj : j ∈ F) : R v j ↔ j = w :=
        ⟨fun hjr => unique v (subset hv) j (subset hj) w (subset hw) hjr hr, fun eq => eq.symm ▸ hr⟩
      obtain ⟨q, hq, reads⟩ := batch net (states A) (msg p c v w) 13
        (fun b _ z grow => compile_msg card z v w b p c (grow _ zero)
          (fun a => grow _ (unary v hv a)) (grow _ (unary w hw b))
          (fun a => grow _ (edge v hv w hw hr a b)))
      let next := Function.update p w (msg p c v w)
      have hNext : ∀ i ∈ F.erase v, ∀ a, Has q (next i a) := by
        intro i hi a
        by_cases eq : i = w
        · subst i; simpa [next] using reads a (states_mem a)
        · simpa [next, Function.update_of_ne eq] using hq.1 _ (unary i (rem hi) a)
      obtain ⟨z, f, hz, read, correct⟩ := ih (F.erase v) proper (rem.trans subset) next q
        (hq.1 _ zero) (hq.1 _ one) hNext
        (fun i hi j hj h a b => hq.1 _ (edge i (rem hi) j (rem hj) h a b))
      refine ⟨z,f,extend_of_le (extend_trans hq hz) ?_, read, fun x => (correct x).trans ?_⟩
      · simp [states_length, card]; omega
      · exact (join_leaf hv hw' noIn out p c x).symm
    · have noOut (w : V) (hw : w ∈ F) : ¬ R v w := fun h => has ⟨w,hw,h⟩
      obtain ⟨q, hq, readLeaf⟩ := fold net false zero (states A) (p v) (fun a _ => unary v hv a)
      obtain ⟨z, f, hz, read, correct⟩ := ih (F.erase v) proper (rem.trans subset) p q
        (hq.1 _ zero) (hq.1 _ one) (fun i hi a => hq.1 _ (unary i (rem hi) a))
        (fun i hi j hj h a b => hq.1 _ (edge i (rem hi) j (rem hj) h a b))
      obtain ⟨t, ht, final⟩ := binary z (leaf p v) f (hz.1 _ readLeaf) read true
      refine ⟨t,fun x => leaf p v x && f x, extend_of_le (extend_trans (extend_trans hq hz) ht) ?_,
        by simpa using final, ?_⟩
      · simp [states_length,card]; omega
      · intro x
        rw [Bool.and_eq_true, correct x]
        exact (isolated hv noIn noOut p c x).symm
  · have h : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF
    subst F
    refine ⟨net,fun _ => true,by simpa using extend_refl net,one,fun x => ?_⟩
    constructor
    · intro _
      exact ⟨fun _ => Classical.choice (inferInstance : Nonempty A), by simp, by simp⟩
    · intro _; rfl

end PEqualNP.Outside.L_lib_3124_aux

namespace PEqualNP.Outside.L_lib_3124_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev Q := ZMod 3

theorem index_lt {m : ℕ} (e : Fin m) (j k : Q) :
    9 * e.val + 3 * j.val + k.val < 9 * m := by
  have he := e.isLt
  have hj := ZMod.val_lt j
  have hk := ZMod.val_lt k
  omega

def index {m : ℕ} (e : Fin m) (j k : Q) : Fin (9 * m) :=
  ⟨9 * e.val + 3 * j.val + k.val, index_lt e j k⟩

theorem eval_index {m : ℕ} (e : Fin m) (j k : Q) (x : Fin (9 * m) → Bool) :
    (List.ofFn x).getD (9 * e.val + 3 * j.val + k.val) false = x (index e j k) := by
  rw [List.getD_eq_getElem _ _ (by simpa using index_lt e j k)]
  simp [index]

section Compat

variable {m : ℕ} {A : Type} [Fintype A]

noncomputable def matchColor (perm : A → Q → Q)
    (hinj : ∀ a, Function.Injective (perm a)) (a b : A) (j : Q) : Q :=
  Classical.choose ((Finite.surjective_of_injective (hinj b)) (perm a j))

theorem match_eq (perm : A → Q → Q)
    (hinj : ∀ a, Function.Injective (perm a)) (a b : A) (j : Q) :
    perm b (matchColor perm hinj a b j) = perm a j :=
  Classical.choose_spec ((Finite.surjective_of_injective (hinj b)) (perm a j))

noncomputable def valid (ok : Fin m → A → A → Prop) (perm : A → Q → Q)
    (hinj : ∀ a, Function.Injective (perm a)) (e : Fin m) (a b : A) :
    Signal (9 * m) := by
  classical
  exact if ok e a b then fun x => (states Q).all (fun j => x (index e j (matchColor perm hinj a b j))) else fun _ => false

theorem valid_correct (ok : Fin m → A → A → Prop) (perm : A → Q → Q)
    (hinj : ∀ a, Function.Injective (perm a)) (e : Fin m) (a b : A) (x : Fin (9 * m) → Bool) :
    valid ok perm hinj e a b x = true ↔ ok e a b ∧
      ∀ j k : Q, perm a j = perm b k → (List.ofFn x).getD (9 * e.val + 3 * j.val + k.val) false = true := by
  classical
  by_cases h : ok e a b
  · simp only [valid, h, ite_true, true_and, List.all_eq_true]
    simp only [states_mem, forall_const]
    constructor
    · intro H j k eq
      have ek : k = matchColor perm hinj a b j := hinj b (eq.symm.trans (match_eq perm hinj a b j).symm)
      rw [ek, eval_index]
      exact H j
    · intro H j
      simpa only [eval_index] using H j (matchColor perm hinj a b j) (match_eq perm hinj a b j).symm
  · simp [valid, h]

theorem compile_valid (ok : Fin m → A → A → Prop) (perm : A → Q → Q)
    (hinj : ∀ a, Function.Injective (perm a)) (card : Fintype.card A = 6)
    (net : Net (9 * m)) (zero : Has net (fun _ => false)) (one : Has net (fun _ => true))
    (ins : ∀ i, Has net (fun x => x i)) :
    ∃ q, Extend net q (108 * m) ∧ ∀ e a b, Has q (valid ok perm hinj e a b) := by
  classical
  have q3 : Fintype.card Q = 3 := by decide
  let T := Fin m × A × A
  obtain ⟨q,hq,values⟩ := batch net (states T) (fun t => valid ok perm hinj t.1 t.2.1 t.2.2) 3
    (fun t _ z grow => by
      by_cases h : ok t.1 t.2.1 t.2.2
      · obtain ⟨r,hr,himpl⟩ := fold z true (grow _ one) (states Q)
          (fun j x => x (index t.1 j (matchColor perm hinj t.2.1 t.2.2 j)))
          (fun j _ => grow _ (ins _))
        exact ⟨r, by simpa [states_length, q3] using hr, by simpa [valid, h] using himpl⟩
      · exact ⟨z,extend_of_le (extend_refl z) (by decide), by simpa [valid,h] using grow _ zero⟩)
  refine ⟨q, ?_, fun e a b => values (e,a,b) (states_mem _)⟩
  rw [states_length] at hq
  convert hq using 1
  simp only [T,Fintype.card_prod,Fintype.card_fin,card]
  ring

end Compat
end PEqualNP.Outside.L_lib_3124_aux

namespace PEqualNP.Outside.L_lib_3124_aux

theorem accumulate {d : ℕ} {V A I : Type} [DecidableEq V] [Fintype A] [Nonempty A]
    (card : Fintype.card A = 6) (net : Net d) (base : V → A → Signal d)
    (hb : ∀ v a, Has net (base v a)) (loc : I → V) (test : I → A → Signal d)
    (ht : ∀ e a, Has net (test e a)) (l : List I) :
    ∃ (q : Net d) (p : V → A → Signal d), Extend net q (6*l.length) ∧ (∀ v a, Has q (p v a)) ∧
      ∀ v a x, p v a x = true ↔ base v a x = true ∧ ∀ e ∈ l, loc e = v → test e a x = true := by
  classical
  induction l with
  | nil => exact ⟨net,base,by simpa using extend_refl net,hb,by simp⟩
  | cons e l ih =>
    obtain ⟨q,p,hq,hp,hs⟩ := ih
    let gate := fun a x => p (loc e) a x && test e a x
    obtain ⟨r,hr,ready⟩ := batch q (states A) gate 1 (fun a _ z grow => by
      simpa [gate] using binary z _ _ (grow _ (hp (loc e) a)) (grow _ (hq.1 _ (ht e a))) true)
    refine ⟨r,Function.update p (loc e) gate,?_,?_,?_⟩
    · simpa [states_length,card,Nat.mul_add] using extend_trans hq hr
    · intro v a
      by_cases h : v = loc e
      · subst v; simpa using ready a (states_mem a)
      · simpa [Function.update_of_ne h] using hr.1 _ (hp v a)
    · intro v a x
      by_cases h : v = loc e
      · subst v
        simp only [Function.update_self,gate,Bool.and_eq_true,hs,List.forall_mem_cons]
        tauto
      · simp [Function.update_of_ne h,hs,Ne.symm h]

theorem undirected_unique {n m : ℕ} {u v : Fin m → Fin n}
    (lt : ∀ e, u e < v e) (inj : Function.Injective (fun e => (u e,v e)))
    {i j : Fin n} {e f : Fin m}
    (he : (u e = i ∧ v e = j) ∨ (u e = j ∧ v e = i))
    (hf : (u f = i ∧ v f = j) ∨ (u f = j ∧ v f = i)) : e=f := by
  apply inj
  have le := lt e
  have lf := lt f
  rcases he with ⟨a,b⟩|⟨a,b⟩ <;> rcases hf with ⟨c,d⟩|⟨c,d⟩ <;>
    simp only [a,b,c,d] at le lf ⊢ <;> first | rfl | exact False.elim (lt_asymm le lf)

theorem branch {d n m : ℕ} {A : Type} [Fintype A] [Nonempty A]
    (card : Fintype.card A = 6) (u v : Fin m → Fin n)
    (lt : ∀ e, u e < v e) (inj : Function.Injective (fun e => (u e,v e)))
    (S : Finset (Fin n)) (order : Fin n ≃ Fin n)
    (thin : ∀ i, i ∉ S → (Finset.univ.filter (fun j => j ∉ S ∧ order i < order j ∧
      ∃ e, (u e=i ∧ v e=j) ∨ (u e=j ∧ v e=i))).card ≤ 1)
    (fixed : Fin n → A) (valid : Fin m → A → A → Signal d)
    (net : Net d) (zero : Has net (fun _ => false)) (one : Has net (fun _ => true))
    (hv : ∀ e a b, Has net (valid e a b)) :
    ∃ q f, Extend net q (79*n+7*m+1) ∧ Has q f ∧
      ∀ x, f x = true ↔ ∃ a : Fin n → A, (∀ i ∈ S, a i = fixed i) ∧
        ∀ e, valid e (a (u e)) (a (v e)) x = true := by
  classical
  let touched := Finset.univ.filter (fun e => u e ∈ S ∨ v e ∈ S)
  let loc := fun e => if u e ∈ S then v e else u e
  let test := fun e b => if u e ∈ S then valid e (fixed (u e)) b else valid e b (fixed (v e))
  let base := fun (i : Fin n) (b : A) (_ : Fin d → Bool) => decide (i ∈ S → b = fixed i)
  have hbase (i b) : Has net (base i b) := by
    by_cases h : i ∈ S → b = fixed i
    · simpa only [base,decide_eq_true h] using one
    · simpa only [base,decide_eq_false h] using zero
  have htest (e b) : Has net (test e b) := by
    by_cases h : u e ∈ S <;> simp only [test,h,ite_true,ite_false] <;> apply hv
  obtain ⟨q,p,hq,hp,hpSpec⟩ := accumulate card net base hbase loc test htest touched.toList
  let adj := fun i j => ∃ e, (u e=i ∧ v e=j) ∨ (u e=j ∧ v e=i)
  let R := fun i j => i ∉ S ∧ j ∉ S ∧ order i < order j ∧ adj i j
  let c := fun i j a b => if h : adj i j then
      if u h.choose = i then valid h.choose a b else valid h.choose b a
    else fun _ => false
  have cEdge (i j : Fin n) (e : Fin m) (a b : A) (h : (u e=i ∧ v e=j) ∨ (u e=j ∧ v e=i)) :
      c i j a b = if u e = i then valid e a b else valid e b a := by
    have adjh : adj i j := ⟨e,h⟩
    simp only [c,dif_pos adjh]
    rw [undirected_unique lt inj adjh.choose_spec h]
  have uniq : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ j ∈ Finset.univ, ∀ k ∈ Finset.univ, R i j → R i k → j=k := by
    intro i _ j _ k _ hj hk
    exact Finset.card_le_one.mp (thin i hj.1) j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj.2⟩)
      k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk.2⟩)
  obtain ⟨z,f,hz,read,spec⟩ := forest card order order.injective R Finset.univ
    (fun i j h => h.2.2.1) uniq Finset.univ (by rfl) p c q (hq.1 _ zero) (hq.1 _ one)
    (fun i _ a => hp i a) (fun i _ j _ h a b => by
      obtain ⟨e,he⟩ := h.2.2.2
      rw [cEdge i j e a b he]
      split <;> exact hq.1 _ (hv _ _ _))
  refine ⟨z,f,extend_of_le (extend_trans hq hz) ?_,read,?_⟩
  · have h : touched.card ≤ m := by simpa using Finset.card_le_univ touched
    simp only [Finset.length_toList,Finset.card_univ,Fintype.card_fin]
    omega
  · intro x
    rw [spec]
    constructor
    · rintro ⟨a,unary,edge⟩
      have pins (i) (hi : i ∈ S) : a i = fixed i := by
        have h := ((hpSpec i (a i) x).mp (unary i (Finset.mem_univ _))).1
        exact (of_decide_eq_true h) hi
      refine ⟨a,pins,?_⟩
      intro e
      by_cases touchedE : u e ∈ S ∨ v e ∈ S
      · have h := ((hpSpec (loc e) (a (loc e)) x).mp (unary _ (Finset.mem_univ _))).2 e
          (by simpa [touched] using touchedE) rfl
        by_cases hu : u e ∈ S
        · simpa [loc,test,hu,←pins _ hu] using h
        · have ho := touchedE.resolve_left hu
          simpa [loc,test,hu,←pins _ ho] using h
      · push Not at touchedE
        have ne := (lt e).ne
        rcases lt_or_gt_of_ne (fun he => ne (order.injective he)) with hl | hl
        · have h := edge (u e) (Finset.mem_univ _) (v e) (Finset.mem_univ _) ⟨touchedE.1,touchedE.2,hl,e,Or.inl ⟨rfl,rfl⟩⟩
          simpa only [cEdge _ _ e _ _ (Or.inl ⟨rfl,rfl⟩),ite_true] using h
        · have h := edge (v e) (Finset.mem_univ _) (u e) (Finset.mem_univ _) ⟨touchedE.2,touchedE.1,hl,e,Or.inr ⟨rfl,rfl⟩⟩
          simpa only [cEdge _ _ e _ _ (Or.inr ⟨rfl,rfl⟩),if_neg ne] using h
    · rintro ⟨a,pins,all⟩
      refine ⟨a,?_,?_⟩
      · intro i _; apply (hpSpec i (a i) x).mpr
        refine ⟨by exact decide_eq_true (pins i),?_⟩
        intro e he hit
        have touch : u e ∈ S ∨ v e ∈ S := by simpa [touched] using he
        subst i
        by_cases hu : u e ∈ S
        · simpa [test,loc,hu,←pins _ hu] using all e
        · simpa [test,loc,hu,←pins _ (touch.resolve_left hu)] using all e
      · intro i _ j _ h
        obtain ⟨e,he⟩ := h.2.2.2
        rw [cEdge _ _ e _ _ he]
        rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · simpa using all e
        · simpa [(lt e).ne] using all e

end PEqualNP.Outside.L_lib_3124_aux

namespace PEqualNP.Outside.L_lib_3124

abbrev Q := ZMod 3

def sgn (s : Bool) : Q := if s then -1 else 1

def aff (a : Q) (s : Bool) (j : Q) : Q := a + sgn s * j

theorem affine_exists (c : Q → Q) (hc : Function.Injective c) :
    ∃ (a : Q) (s : Bool), aff a s = c := by
  exact (show ∀ c : Q → Q, Function.Injective c → ∃ a s, aff a s = c by
    decide +kernel) c hc

theorem aff_injective (a : Q) (s : Bool) : Function.Injective (aff a s) := by
  exact (show ∀ a s, Function.Injective (aff a s) by decide +kernel) a s

theorem affine_id (a : Q) (s : Bool) (h : aff a s = id) : a = 0 ∧ s = false := by
  exact (show ∀ a s, aff a s = id → a = 0 ∧ s = false by decide +kernel) a s h

theorem avoid_iff (a b d : Q) (s t f : Bool) :
    (∀ j : Q, aff a s j ≠ aff b t (d + sgn f * j)) ↔
      s = xor t f ∧ a ≠ aff b t d := by
  exact (show ∀ (a b d : Q) (s t f : Bool),
    (∀ j : Q, aff a s j ≠ aff b t (d + sgn f * j)) ↔
      s = xor t f ∧ a ≠ aff b t d by decide +kernel) a b d s t f

theorem factorSigns {V E : Type*} (u v : E → V) (K : Finset E) (flip : E → Bool)
    (tag : V → V) (s t : V → Bool)
    (htag : ∀ i j, tag i = tag j ↔ Relation.EqvGen (fun i j => ∃ e ∈ K, u e = i ∧ v e = j) i j)
    (hs : ∀ e ∈ K, s (u e) = xor (s (v e)) (flip e))
    (ht : ∀ e ∈ K, t (u e) = xor (t (v e)) (flip e)) :
    ∃ f : V → Bool, ∀ i, s i = xor (t i) (f (tag i)) := by
  classical
  let q (i : V) := xor (t i) (s i)
  have eq_on_edge (e : E) (he : e ∈ K) : q (u e) = q (v e) := by
    unfold q
    rw [hs e he, ht e he]
    cases s (v e) <;> cases t (v e) <;> cases flip e <;> rfl
  have eq_on_component (i j : V)
      (h : Relation.EqvGen (fun i j => ∃ e ∈ K, u e = i ∧ v e = j) i j) : q i = q j := by
    induction h with
    | rel i j h =>
      obtain ⟨e, he, rfl, rfl⟩ := h
      exact eq_on_edge e he
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  let f (z : V) : Bool := if h : ∃ i, tag i = z then q (Classical.choose h) else false
  refine ⟨f, fun i => ?_⟩
  have h : ∃ j, tag j = tag i := ⟨i, rfl⟩
  have hf : f (tag i) = q i := by
    unfold f
    rw [dite_eq_left h]
    exact eq_on_component _ _ ((htag _ _).mp (Classical.choose_spec h))
  rw [hf]
  unfold q
  cases t i <;> cases s i <;> rfl

theorem normalize {V : Type*} (c : V → Q → Q) (hc : ∀ i, Function.Injective (c i))
    (anchor : V) :
    ∃ d : V → Q → Q, d anchor = id ∧ (∀ i, Function.Injective (d i)) ∧
      ∀ i j a b, d i a = d j b ↔ c i a = c j b := by
  classical
  let e : Q ≃ Q :=
    Equiv.ofBijective (c anchor) ⟨hc anchor, Finite.surjective_of_injective (hc anchor)⟩
  let d (i : V) (a : Q) := e.symm (c i a)
  refine ⟨d, ?_, fun i => e.symm.injective.comp (hc i), fun i j a b => e.symm.injective.eq_iff⟩
  funext a
  exact e.symm_apply_apply a

def Valid {V E : Type*} (u v : E → V) (K : Finset E) (flip : E → Bool)
    (shift : E → Q) (read : E → Q → Q → Prop) (c : V → Q → Q) : Prop :=
  (∀ i, Function.Injective (c i)) ∧
  (∀ e ∈ K, ∀ j, c (u e) j ≠ c (v e) (shift e + sgn (flip e) * j)) ∧
  ∀ e j k, c (u e) j = c (v e) k → read e j k

def coloring {V : Type*} (a : V → Q × Bool) (i : V) : Q → Q :=
  aff (a i).1 (a i).2

theorem profiles {V E : Type} [DecidableEq V]
    (u v : E → V) (K : Finset E) (flip : E → Bool) (shift : E → Q)
    (tag : V → V) (S : Finset V)
    (htag : ∀ i j, tag i = tag j ↔ Relation.EqvGen (fun i j => ∃ e ∈ K, u e = i ∧ v e = j) i j) :
    ∃ (B : Type) (fB : Fintype B) (fixed : B → V → Q × Bool),
      @Fintype.card B fB ≤ 2 ^ ((S.image tag).card - 1) * 3 ^ (S.card - 1) ∧
      ∀ read : E → Q → Q → Prop,
        (∃ c, Valid u v K flip shift read c) ↔
        ∃ b a, (∀ i ∈ S, a i = fixed b i) ∧ Valid u v K flip shift read (coloring a) := by
  classical
  have repr : ∀ (c : V → Q → Q), (∀ i, Function.Injective (c i)) →
      ∃ a : V → Q × Bool, coloring a = c := by
    intro c hc
    choose a s h using fun i => affine_exists (c i) (hc i)
    exact ⟨fun i => (a i, s i), funext h⟩
  have parity : ∀ read a, Valid u v K flip shift read (coloring a) →
      ∀ e ∈ K, (a (u e)).2 = xor (a (v e)).2 (flip e) := by
    intro read a h e he
    exact ((avoid_iff (a (u e)).1 (a (v e)).1 (shift e)
      (a (u e)).2 (a (v e)).2 (flip e)).mp (h.2.1 e he)).1
  by_cases hS : S.Nonempty
  · obtain ⟨r, hr⟩ := hS
    by_cases ht : ∃ t : V → Bool, ∀ e ∈ K, t (u e) = xor (t (v e)) (flip e)
    · obtain ⟨t, ht⟩ := ht
      let T := (S.image tag).erase (tag r)
      let R := S.erase r
      let B := (↥T → Bool) × (↥R → Q)
      let fixed (b : B) (i : V) : Q × Bool :=
        (if h : i ∈ R then b.2 ⟨i,h⟩ else 0,
         xor (t i) (if h : tag i ∈ T then b.1 ⟨tag i,h⟩ else t r))
      refine ⟨B, inferInstance, fixed, ?_, ?_⟩
      · have htr : tag r ∈ S.image tag := Finset.mem_image.mpr ⟨r, hr, rfl⟩
        simp [B, T, R, Finset.card_erase_of_mem htr,
          Finset.card_erase_of_mem hr]
      · intro read
        constructor
        · rintro ⟨c, hc⟩
          obtain ⟨d, dr, dinj, deq⟩ := normalize c hc.1 r
          have hd : Valid u v K flip shift read d :=
            ⟨dinj, fun e he j eq => hc.2.1 e he j ((deq _ _ _ _).mp eq),
              fun e j k eq => hc.2.2 e j k ((deq _ _ _ _).mp eq)⟩
          obtain ⟨a, ha⟩ := repr d dinj
          rw [← ha] at hd dr
          have ar : (a r).1 = 0 ∧ (a r).2 = false := affine_id _ _ dr
          obtain ⟨f, hf⟩ := factorSigns u v K flip tag (fun i => (a i).2) t
            htag (parity read a hd) ht
          have hfr : f (tag r) = t r := by
            have h := hf r
            rw [ar.2] at h
            exact (show ∀ x y : Bool, false = xor x y → y = x by decide +kernel) _ _ h
          refine ⟨(fun z => f z, fun z => (a z).1), a, ?_, hd⟩
          intro i hi
          apply Prod.ext
          · by_cases hir : i ∈ R
            · simp [fixed, hir]
            · have hiEq : i = r := by
                by_contra hne
                exact hir (Finset.mem_erase.mpr ⟨hne, hi⟩)
              subst i
              simp [fixed, hir, ar.1]
          · by_cases hit : tag i ∈ T
            · simpa [fixed, hit] using hf i
            · have heq : tag i = tag r := by
                by_contra hne
                exact hit (Finset.mem_erase.mpr ⟨hne, Finset.mem_image.mpr ⟨i,hi,rfl⟩⟩)
              simpa [fixed, hit, heq, hfr] using hf i
        · rintro ⟨b, a, _, ha⟩
          exact ⟨coloring a, ha⟩
    · refine ⟨Empty, inferInstance, (fun b : Empty => Empty.elim b), by simp, ?_⟩
      intro read
      constructor
      · rintro ⟨c, hc⟩
        obtain ⟨a, ha⟩ := repr c hc.1
        rw [← ha] at hc
        exact (ht ⟨fun i => (a i).2, parity read a hc⟩).elim
      · rintro ⟨b, _, _⟩
        exact nomatch b
  · refine ⟨Unit, inferInstance, fun _ _ => (0, false), by simp [Finset.not_nonempty_iff_eq_empty.mp hS], ?_⟩
    intro read
    constructor
    · rintro ⟨c, hc⟩
      obtain ⟨a, ha⟩ := repr c hc.1
      rw [← ha] at hc
      exact ⟨(), a, fun i hi => (hS ⟨i, hi⟩).elim, hc⟩
    · rintro ⟨b, a, _, ha⟩
      exact ⟨coloring a, ha⟩

end PEqualNP.Outside.L_lib_3124

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_lib_3124_aux

theorem PEqualNP.Outside.L_lib_3124 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n m : Nat,
  let V := Fin n
  let E := Fin m
  let Q := ZMod 3
  let U := (Finset.univ : Finset V)
  let sign := fun (s : Bool) => if s then (-1 : Q) else 1
  ∀ (u v : E → V) (K : Finset E) (flip : E → Bool) (shift : E → Q)
    (tag : V → V) (S : Finset V),
    let linked := fun (i j : V) => ∃ e ∈ K, u e = i ∧ v e = j
    let proper := fun (x : Fin (9 * m) → Bool) (c : V → Q → Q) =>
      (∀ i : V, Function.Injective (c i)) ∧
      (∀ e ∈ K, ∀ j : Q, c (u e) j ≠ c (v e) (shift e + sign (flip e) * j)) ∧
      ∀ (e : E) (j k : Q), c (u e) j = c (v e) k →
        (List.ofFn x).getD (9 * e.val + 3 * j.val + k.val) false = true
    (∀ i j : V, tag i = tag j ↔ Relation.EqvGen linked i j) →
    (∀ e : E, u e < v e) →
    Function.Injective (fun e : E => (u e, v e)) →
    ∀ order : V ≃ V,
    (∀ i : V, i ∉ S →
      (U.filter (fun j => j ∉ S ∧ order i < order j ∧
        ∃ e : E, (u e = i ∧ v e = j) ∨ (u e = j ∧ v e = i))).card ≤ 1) →
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      (∀ i : Fin C.gates.length, ∀ w ∈ (C.gates.get i).inputs, w < 9 * m + i.val) ∧
      C.size ≤ 256 * (n + m + 1) * 2 ^ ((S.image tag).card - 1) * 3 ^ (S.card - 1) ∧
      ∀ x : Fin (9 * m) → Bool, C.eval (List.ofFn x) = true ↔ ∃ c : V → Q → Q, proper x c) := by
  classical
  dsimp only
  intro n m u v K flip shift tag S htag hlt hinj order hthin
  let A := ZMod 3 × Bool
  let Bnd := 2 ^ ((S.image tag).card - 1) * 3 ^ (S.card - 1)
  have hA : Fintype.card A = 6 := by decide
  let perm : A → ZMod 3 → ZMod 3 := fun a => PEqualNP.Outside.L_lib_3124.aff a.1 a.2
  have hperm : ∀ a, Function.Injective (perm a) :=
    fun a => PEqualNP.Outside.L_lib_3124.aff_injective a.1 a.2
  let ok (e : Fin m) (a b : A) : Prop :=
    e ∈ K → ∀ j, perm a j ≠ perm b (shift e + PEqualNP.Outside.L_lib_3124.sgn (flip e) * j)
  let test := valid ok perm hperm
  obtain ⟨B, fB, fixed, hB, complete⟩ :=
    PEqualNP.Outside.L_lib_3124.profiles u v K flip shift tag S htag
  letI : Fintype B := fB
  let read (x : Fin (9*m) → Bool) (e : Fin m) (j k : ZMod 3) :=
    (List.ofFn x).getD (9 * e.val + 3 * j.val + k.val) false = true
  have correct (a : Fin n → A) (x : Fin (9*m) → Bool) :
      (∀ e, test e (a (u e)) (a (v e)) x = true) ↔
      PEqualNP.Outside.L_lib_3124.Valid u v K flip shift (read x)
        (PEqualNP.Outside.L_lib_3124.coloring a) := by
    have hEq (e : Fin m) := valid_correct ok perm hperm e (a (u e)) (a (v e)) x
    constructor
    · intro h
      refine ⟨fun i => hperm (a i), fun e he => ((hEq e).mp (h e)).1 he, ?_⟩
      intro e j k same
      exact ((hEq e).mp (h e)).2 j k same
    · intro h e
      exact (hEq e).mpr ⟨h.2.1 e, h.2.2 e⟩
  let target (b : B) (x : Fin (9*m) → Bool) :=
    decide (∃ a : Fin n → A, (∀ i∈S, a i = fixed b i) ∧
      ∀ e, test e (a (u e)) (a (v e)) x = true)
  let start := initial (9*m)
  obtain ⟨q0,hq0,zero⟩ := const start false
  obtain ⟨q1,hq1,one⟩ := const q0 true
  have zero1 := hq1.1 _ zero
  have inputs (i : Fin (9*m)) : Has q1 (fun x => x i) := hq1.1 _ (hq0.1 _ (get_input i))
  obtain ⟨base,hbase,tests⟩ := compile_valid ok perm hperm hA q1 zero1 one inputs
  obtain ⟨all, hall, outputs⟩ := batch base (states B) target (79*n+7*m+1)
    (fun b _ q grow => by
      obtain ⟨r,f,hr,signal,sem⟩ := branch hA u v hlt hinj S order (by
        intro i hi
        convert hthin i hi using 2 <;> ext j <;> simp) (fixed b) test q
        (grow _ (hbase.1 _ zero1)) (grow _ (hbase.1 _ one)) (fun e a b => grow _ (tests e a b))
      have eq : f = target b := by
        funext x
        specialize sem x
        cases hx : f x <;> simp_all [target]
      exact ⟨r,hr,eq ▸ signal⟩)
  obtain ⟨out, hout, ⟨w, _, result⟩⟩ := fold all false
    (hall.1 _ (hbase.1 _ zero1)) (states B) target outputs
  let C : Circuit := ⟨out.gates, w⟩
  refine ⟨C, out.positive, ?_, ?_, ?_⟩
  · intro i v hv
    exact out.back i i.isLt v hv
  · have s0 := hq0.2
    have s1 := hq1.2
    have sb := hbase.2
    have sa := hall.2
    have so := hout.2
    simp only [start, initial, List.length_nil, Nat.zero_add] at s0
    rw [states_length] at sa so
    have cost : C.size ≤ 2 + 108*m + Fintype.card B * (79*n+7*m+2) := by
      change out.gates.length ≤ _
      simp only [Nat.mul_add, Nat.mul_one] at sa ⊢
      omega
    have hpow : 1 ≤ Bnd := by
      apply Nat.succ_le_of_lt
      dsimp [Bnd]; positivity
    have hBnd : Fintype.card B ≤ Bnd := hB
    calc
      C.size ≤ 2 + 108*m + Fintype.card B * (79*n+7*m+2) := cost
      _ ≤ Bnd*(2+108*m) + Bnd*(79*n+7*m+2) :=
        Nat.add_le_add (by simpa using Nat.mul_le_mul_right (2+108*m) hpow)
          (Nat.mul_le_mul_right _ hBnd)
      _ ≤ 256 * (n + m + 1) * 2 ^ ((S.image tag).card - 1) * 3 ^ (S.card - 1) := by
        have eq : 256 * (n + m + 1) * 2 ^ ((S.image tag).card - 1) * 3 ^ (S.card - 1) =
            Bnd * (256 * (n+m+1)) := by dsimp [Bnd]; ring
        rw [eq, ← Nat.mul_add]
        exact Nat.mul_le_mul_left _ (by omega)
    apply le_of_eq
    congr 6 <;> apply Subsingleton.elim
  · intro x
    change (run out.gates (List.ofFn x)).getD w false = true ↔ _
    rw [result x]
    simp only [Bool.false_eq_true, ite_false, List.any_eq_true, states_mem, true_and,
      target, decide_eq_true_eq]
    have signEq (s : Bool) : PEqualNP.Outside.L_lib_3124.sgn s =
      @ite (ZMod 3) (s = true) (Classical.propDecidable _) (-1) 1 := by
      cases s <;> simp [PEqualNP.Outside.L_lib_3124.sgn]
    have h := complete (read x)
    simp only [PEqualNP.Outside.L_lib_3124.Valid, read, signEq] at h
    constructor
    · rintro ⟨b,a,hfix,ht⟩
      exact h.mpr ⟨b,a,hfix,by simpa only [PEqualNP.Outside.L_lib_3124.Valid, read, signEq] using (correct a x).mp ht⟩
    · intro hs
      obtain ⟨b,a,hfix,ht⟩ := h.mp hs
      exact ⟨b,a,hfix,(correct a x).mpr (by simpa only [PEqualNP.Outside.L_lib_3124.Valid, read, signEq] using ht)⟩
