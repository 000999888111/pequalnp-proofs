import PEqualNP.Defs
import PEqualNP.Defs.TopForm

open PEqualNP.CircuitLowerBounds PEqualNP.ReadOnceFormula

namespace PEqualNP.Outside.L_lib_2460

open scoped BigOperators

def pins (C : Circuit) : List ℕ :=
  C.gates.flatMap (fun g => g.inputs) ++ [C.output]

def vars {m : ℕ} (p : Formula m) : List ℕ := p.leaves.map Fin.val

def value {m : ℕ} (p : Formula m) (v : ℕ → Bool) : Bool :=
  p.eval fun i => v i.val

def opVal : Op → Bool → Bool → Bool
  | .and, a, b => a && b
  | .or, a, b => a || b

def gateOp : Op → GateOp
  | .and => .and
  | .or => .or

lemma value_node {m : ℕ} (o : Op) (p q : Formula m) (v : ℕ → Bool) :
    value (.node o p q) v = opVal o (value p v) (value q v) := by
  cases o <;> rfl

lemma vars_node {m : ℕ} (o : Op) (p q : Formula m) :
    vars (.node o p q) = vars p ++ vars q := by
  simp [vars, Formula.leaves]

lemma value_congr {m : ℕ} (p : Formula m) (v u : ℕ → Bool)
    (h : ∀ i ∈ vars p, v i = u i) : value p v = value p u := by
  induction p with
  | leaf i => exact h i.val (by simp [vars, Formula.leaves])
  | node o p q hp hq =>
    rw [vars_node] at h
    rw [value_node, value_node, hp (fun i hi => h i (List.mem_append_left _ hi)),
      hq (fun i hi => h i (List.mem_append_right _ hi))]

lemma value_const {m : ℕ} (p : Formula m) (b : Bool) : value p (fun _ => b) = b := by
  induction p with
  | leaf i => rfl
  | node o p q hp hq =>
    rw [value_node, hp, hq]
    cases o <;> cases b <;> rfl

lemma value_mono {m : ℕ} (p : Formula m) (v u : ℕ → Bool)
    (h : ∀ i, v i ≤ u i) : value p v ≤ value p u := by
  induction p with
  | leaf i => exact h i.val
  | node o p q hp hq =>
    rw [value_node, value_node]
    cases o <;> cases h₁ : value p v <;> cases h₂ : value q v <;>
      cases h₃ : value p u <;> cases h₄ : value q u <;> simp_all [opVal]

def subst {m : ℕ} (w : ℕ) (q : Formula m) : Formula m → Formula m
  | .leaf i => if i.val = w then q else .leaf i
  | .node o l r => .node o (subst w q l) (subst w q r)

lemma value_subst {m : ℕ} (p q : Formula m) (w : ℕ) (v : ℕ → Bool) :
    value (subst w q p) v = value p (fun i => if i = w then value q v else v i) := by
  induction p with
  | leaf i =>
    by_cases h : i.val = w <;> simp [subst, value, Formula.eval, h]
  | node o p r hp hr => simp only [subst, value_node, hp, hr]

lemma count_subst {m : ℕ} (p q : Formula m) (w i : ℕ) :
    (vars (subst w q p)).count i =
      (if i = w then 0 else (vars p).count i) + (vars p).count w * (vars q).count i := by
  induction p with
  | leaf j =>
    by_cases hw : j.val = w <;> by_cases hi : i = w <;>
      simp_all [subst, vars, Formula.leaves, List.count_cons, beq_iff_eq, eq_comm (a := w)]
  | node o p r hp hr =>
    simp only [subst, vars_node, List.count_append, hp, hr, Nat.add_mul]
    split <;> omega

def partialValue {m : ℕ} (v : ℕ → Bool) : Bool ⊕ Formula m → Bool
  | .inl b => b
  | .inr p => value p v

def partialVars {m : ℕ} : Bool ⊕ Formula m → List ℕ
  | .inl _ => []
  | .inr p => vars p

def join {m : ℕ} : Op → (Bool ⊕ Formula m) → (Bool ⊕ Formula m) → Bool ⊕ Formula m
  | .and, .inl false, _ | .and, _, .inl false => .inl false
  | .and, .inl true, r => r
  | .and, l, .inl true => l
  | .or, .inl true, _ | .or, _, .inl true => .inl true
  | .or, .inl false, r => r
  | .or, l, .inl false => l
  | o, .inr l, .inr r => .inr (.node o l r)

lemma partialValue_join {m : ℕ} (o : Op) (l r : Bool ⊕ Formula m) (v : ℕ → Bool) :
    partialValue v (join o l r) = opVal o (partialValue v l) (partialValue v r) := by
  cases o <;> rcases l with (a | p) <;> rcases r with (b | q) <;>
    (try cases a) <;> (try cases b) <;> simp [join, partialValue, value_node, opVal]

lemma count_join {m : ℕ} (o : Op) (l r : Bool ⊕ Formula m) (i : ℕ) :
    (partialVars (join o l r)).count i ≤
      (partialVars l).count i + (partialVars r).count i := by
  cases o <;> rcases l with (a | p) <;> rcases r with (b | q) <;>
    (try cases a) <;> (try cases b) <;> simp [join, partialVars, vars_node, List.count_append]

def cofactor {m : ℕ} (w : ℕ) (b : Bool) : Formula m → Bool ⊕ Formula m
  | .leaf i => if i.val = w then .inl b else .inr (.leaf i)
  | .node o l r => join o (cofactor w b l) (cofactor w b r)

lemma value_cofactor {m : ℕ} (p : Formula m) (w : ℕ) (b : Bool) (v : ℕ → Bool) :
    partialValue v (cofactor w b p) = value p (fun i => if i = w then b else v i) := by
  induction p with
  | leaf i => by_cases h : i.val = w <;> simp [cofactor, partialValue, value, Formula.eval, h]
  | node o p q hp hq => simp only [cofactor, partialValue_join, value_node, hp, hq]

lemma count_cofactor {m : ℕ} (p : Formula m) (w : ℕ) (b : Bool) (i : ℕ) :
    (partialVars (cofactor w b p)).count i ≤ if i = w then 0 else (vars p).count i := by
  induction p with
  | leaf j =>
    by_cases hw : j.val = w <;> by_cases hi : i = w <;>
      simp_all [cofactor, partialVars, vars, Formula.leaves, List.count_cons, beq_iff_eq]
  | node o p q hp hq =>
    refine (count_join o _ _ i).trans ?_
    rw [vars_node, List.count_append]
    by_cases hi : i = w <;> simp only [hi, ite_true, ite_false] at hp hq ⊢ <;> omega

-- The monotone cofactor identity inserts one copy of q and at most two copies
-- of every leaf of p other than w. The joins remove any constant branches.
lemma factor {m : ℕ} (p q : Formula m) (w : ℕ) :
    ∃ r : Formula m,
      (∀ v, value r v = value p (fun i => if i = w then value q v else v i)) ∧
      (∀ i, (vars r).count i ≤
        2 * (if i = w then 0 else (vars p).count i) + (vars q).count i) := by
  let r := join .or (cofactor w false p) (join .and (.inr q) (cofactor w true p))
  have hv (v : ℕ → Bool) :
      partialValue v r = value p (fun i => if i = w then value q v else v i) := by
    simp only [r, partialValue_join, value_cofactor]
    change (_ || (value q v && _)) = _
    cases e : value q v with
    | false => simp
    | true =>
      have h := value_mono p (fun i => if i = w then false else v i)
        (fun i => if i = w then true else v i) (by intro i; split <;> simp)
      simp only [Bool.true_and]
      cases h₀ : value p (fun i => if i = w then false else v i) <;>
        cases h₁ : value p (fun i => if i = w then true else v i) <;> simp_all
      exact (by decide : ¬ true ≤ false) h
  have hc (i : ℕ) : (partialVars r).count i ≤
      2 * (if i = w then 0 else (vars p).count i) + (vars q).count i := by
    have h₁ := count_join .or (cofactor w false p) (join .and (.inr q) (cofactor w true p)) i
    have h₂ := count_join .and (.inr q) (cofactor w true p) i
    have h₀ := count_cofactor p w false i
    have h₃ := count_cofactor p w true i
    change (partialVars r).count i ≤ _ at h₁
    change _ ≤ (vars q).count i + _ at h₂
    omega
  cases hr : r with
  | inl b =>
    have hb (d : Bool) : b = d := by
      have h := hv (fun _ => d)
      rw [hr, partialValue, value_const] at h
      simpa only [ite_self, value_const] using h
    have h₀ := hb false
    have h₁ := hb true
    simp_all
  | inr t =>
    exact ⟨t, fun v => by simpa only [hr, partialValue] using hv v,
      fun i => by simpa only [hr, partialVars] using hc i⟩

def run (gs : List Gate) (z : List Bool) : List Bool :=
  (⟨gs, 0⟩ : Circuit).wires z

def gateValue (g : Gate) (z : List Bool) : Bool :=
  g.op.eval (g.inputs.map fun i => z.getD i false)

lemma run_append (gs hs : List Gate) (z : List Bool) :
    run (gs ++ hs) z = run hs (run gs z) :=
  List.foldl_append

lemma run_snoc (gs : List Gate) (g : Gate) (z : List Bool) :
    run (gs ++ [g]) z = run gs z ++ [gateValue g (run gs z)] := by
  rw [run_append]
  rfl

lemma run_length (gs : List Gate) (z : List Bool) : (run gs z).length = z.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [run, Circuit.wires]
  | append_singleton gs g ih => simp [run_snoc, ih, Nat.add_assoc]

lemma run_getD (gs : List Gate) (z : List Bool) (i : ℕ) (hi : i < z.length) :
    (run gs z).getD i false = z.getD i false := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih =>
    rw [run_snoc, List.getD_append _ _ _ _ (by rw [run_length]; omega), ih]

def good (n : ℕ) (gs : List Gate) : Prop :=
  TopForm.IsAO2 n ⟨gs, 0⟩

lemma good_prefix {n : ℕ} {gs : List Gate} {g : Gate} (h : good n (gs ++ [g])) :
    good n gs := by
  refine ⟨fun a ha => h.1 a (List.mem_append_left _ ha), ?_,
    fun a ha => h.2.2 a (List.mem_append_left _ ha)⟩
  intro j hj i hi
  change j < gs.length at hj
  apply h.2.1 j (by simp; omega) i
  simpa only [MetaComplexity.NestedCover.gateAt, List.getD_append _ _ _ _ hj] using hi

lemma inputs_lt {n : ℕ} {gs : List Gate} (h : good n gs) :
    ∀ g ∈ gs, ∀ i ∈ g.inputs, i < n + gs.length := by
  intro g hg i hi
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
  have hread := h.2.1 j hj i
  have hgi : MetaComplexity.NestedCover.gateAt ⟨gs, 0⟩ j = gs[j] := by
    simp [MetaComplexity.NestedCover.gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  rw [hgi] at hread
  exact (hread hi).trans (Nat.add_lt_add_left hj n)

lemma last_inputs {n : ℕ} {gs : List Gate} {g : Gate} (h : good n (gs ++ [g])) :
    ∀ i ∈ g.inputs, i < n + gs.length := by
  intro i hi
  apply h.2.1 gs.length (by simp) i
  simpa [MetaComplexity.NestedCover.gateAt, List.getD_append_right] using hi

def budget (gs : List Gate) (A : List ℕ) : List ℕ :=
  gs.flatMap Gate.inputs ++ A

def shared (n : ℕ) (gs : List Gate) (A : List ℕ) : ℕ :=
  ((Finset.range gs.length).filter (fun j => 2 ≤ (budget gs A).count (n + j))).card

lemma budget_snoc (gs : List Gate) (g : Gate) (A : List ℕ) :
    budget (gs ++ [g]) A = budget gs (g.inputs ++ A) := by
  simp [budget, List.append_assoc]

lemma shared_snoc {n : ℕ} {gs : List Gate} {g : Gate} (A : List ℕ)
    (h : good n (gs ++ [g])) :
    shared n (gs ++ [g]) A = shared n gs (g.inputs ++ A) +
      (if 2 ≤ A.count (n + gs.length) then 1 else 0) := by
  have hn : (n + gs.length) ∉ (gs ++ [g]).flatMap Gate.inputs := by
    intro hmem
    obtain ⟨a, ha, hread⟩ := List.mem_flatMap.mp hmem
    rw [List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | ha
    · exact (Nat.lt_irrefl _) (inputs_lt (good_prefix h) a ha _ hread)
    · exact (Nat.lt_irrefl _) (last_inputs h _ (ha ▸ hread))
  have hc : (budget (gs ++ [g]) A).count (n + gs.length) = A.count (n + gs.length) := by
    rw [budget, List.count_append, List.count_eq_zero.mpr hn, Nat.zero_add]
  unfold shared
  rw [List.length_append, List.length_singleton, Finset.range_add_one, Finset.filter_insert, hc]
  by_cases hs : 2 ≤ A.count (n + gs.length)
  · rw [ite_eq_left hs, ite_eq_left hs, Finset.card_insert_of_notMem]
    · rw [budget_snoc]
    · simp
  · simp only [ite_eq_right hs, Nat.add_zero, budget_snoc]

lemma replace_last {m n : ℕ} {gs : List Gate} {g : Gate} (A : List ℕ)
    (h : good n (gs ++ [g])) (hm : n + gs.length + 1 ≤ m) (k : ℕ) (hk : 0 < k)
    (p : Formula m)
    (hp : ∀ i, (vars p).count i ≤ if i < n + gs.length + 1 then k * A.count i else 0) :
    ∃ q : Formula m,
      (∀ z : List Bool, z.length = n →
        value q (fun i => (run gs z).getD i false) =
          value p (fun i => (run (gs ++ [g]) z).getD i false)) ∧
      (∀ i, (vars q).count i ≤
        if i < n + gs.length then
          (if 2 ≤ A.count (n + gs.length) then 2 * k else k) * (g.inputs ++ A).count i
        else 0) := by
  let w := n + gs.length
  have hgmem : g ∈ gs ++ [g] := by simp
  have hlen := h.2.2 g hgmem
  obtain ⟨a, b, hab⟩ : ∃ a b : ℕ, g.inputs = [a, b] := by
    cases he : g.inputs with
    | nil => simp [he] at hlen
    | cons a l =>
      cases l with
      | nil => simp [he] at hlen
      | cons b t =>
        have ht : t = [] := by simpa [he] using hlen
        exact ⟨a, b, by simp [ht]⟩
  have ha : a < w := last_inputs h a (by simp [hab])
  have hb : b < w := last_inputs h b (by simp [hab])
  obtain ⟨o, ho⟩ : ∃ o : Op, g.op = gateOp o := by
    rcases h.1 g hgmem with ho | ho
    · exact ⟨.and, ho⟩
    · exact ⟨.or, ho⟩
  let gate : Formula m := .node o (.leaf ⟨a, by dsimp [w] at ha; omega⟩)
    (.leaf ⟨b, by dsimp [w] at hb; omega⟩)
  have hgvars : vars gate = g.inputs := by
    rw [hab]
    rfl
  have hgvalue (v : List Bool) : value gate (fun i => v.getD i false) = gateValue g v := by
    cases o <;> simp [gate, value, Formula.eval, gateValue, hab, ho, gateOp, GateOp.eval]
  have hgzero (i : ℕ) (hi : w ≤ i) : (vars gate).count i = 0 := by
    rw [hgvars, hab]
    exact List.count_eq_zero.mpr (by simp; omega)
  have heval (q : Formula m)
      (hq : ∀ v, value q v = value p (fun i => if i = w then value gate v else v i))
      (z : List Bool) (hz : z.length = n) :
      value q (fun i => (run gs z).getD i false) =
        value p (fun i => (run (gs ++ [g]) z).getD i false) := by
    rw [hq]
    apply value_congr
    intro i hi
    have hil : i < w + 1 := by
      have hip := List.count_pos_iff.mpr hi
      have hpi := hp i
      by_contra! hbad
      have : ¬ i < n + gs.length + 1 := by simpa [w] using hbad
      rw [ite_eq_right this] at hpi
      omega
    have hrun : (run gs z).length = w := by rw [run_length, hz]
    rw [run_snoc]
    by_cases hiw : i = w
    · subst i
      rw [ite_eq_left rfl, hgvalue, List.getD_append_right _ _ _ _ (by omega), hrun, Nat.sub_self]
      rfl
    · rw [ite_eq_right hiw, List.getD_append _ _ _ _ (by omega)]
  by_cases hs : 2 ≤ A.count w
  · obtain ⟨q, hqv, hqc⟩ := factor p gate w
    refine ⟨q, heval q hqv, fun i => (hqc i).trans ?_⟩
    change _ ≤ if i < w then (if 2 ≤ A.count w then 2 * k else k) * _ else 0
    rw [ite_eq_left hs]
    by_cases hi : i < w
    · have hine : i ≠ w := by omega
      have hpi : (vars p).count i ≤ k * A.count i := by
        apply (hp i).trans
        rw [ite_eq_left (by dsimp [w] at hi; omega)]
      rw [ite_eq_left hi, ite_eq_right hine, hgvars, List.count_append, Nat.mul_add]
      rw [Nat.add_comm (2 * k * g.inputs.count i), Nat.mul_assoc 2 k (A.count i)]
      exact Nat.add_le_add (Nat.mul_le_mul_left 2 hpi)
        (by simpa using Nat.mul_le_mul_right (g.inputs.count i) (show 1 ≤ 2 * k by omega))
    · rw [ite_eq_right hi, hgzero i (by omega), Nat.add_zero]
      by_cases hiw : i = w
      · simp [hiw]
      · have hpi := hp i
        have hib : ¬ i < n + gs.length + 1 := by dsimp [w] at hi hiw; omega
        rw [ite_eq_right hib] at hpi
        simp [hiw, Nat.eq_zero_of_le_zero hpi]
  · let q := subst w gate p
    refine ⟨q, heval q (value_subst p gate w), ?_⟩
    intro i
    change (vars (subst w gate p)).count i ≤
      if i < w then (if 2 ≤ A.count w then 2 * k else k) * _ else 0
    rw [count_subst, ite_eq_right hs]
    by_cases hi : i < w
    · have hine : i ≠ w := by omega
      have hpi : (vars p).count i ≤ k * A.count i := by
        apply (hp i).trans
        rw [ite_eq_left (by dsimp [w] at hi; omega)]
      have hpw : (vars p).count w ≤ k := by
        have h := hp w
        rw [ite_eq_left (by simp [w])] at h
        exact h.trans (by simpa using Nat.mul_le_mul_left k (show A.count w ≤ 1 by omega))
      rw [ite_eq_left hi, ite_eq_right hine, hgvars, List.count_append, Nat.mul_add, Nat.add_comm (k * g.inputs.count i)]
      exact Nat.add_le_add hpi (Nat.mul_le_mul_right (g.inputs.count i) hpw)
    · rw [ite_eq_right hi, hgzero i (by omega), Nat.mul_zero, Nat.add_zero]
      by_cases hiw : i = w
      · simp [hiw]
      · have hpi := hp i
        have hib : ¬ i < n + gs.length + 1 := by dsimp [w] at hi hiw; omega
        simpa [hiw, hib] using hpi

-- A contains the original pins of the gates already eliminated, together with
-- the output pin. The current formula may have up to k leaves for each such pin.
lemma eliminate {m n : ℕ} (gs : List Gate) (A : List ℕ) (h : good n gs)
    (hm : n + gs.length ≤ m) (k : ℕ) (hk : 0 < k) (p : Formula m)
    (hp : ∀ i, (vars p).count i ≤ if i < n + gs.length then k * A.count i else 0) :
    ∃ q : Formula m,
      (∀ z : List Bool, z.length = n →
        value q (fun i => z.getD i false) = value p (fun i => (run gs z).getD i false)) ∧
      (∀ i, (vars q).count i ≤
        if i < n then k * 2 ^ shared n gs A * (budget gs A).count i else 0) := by
  induction gs using List.reverseRecOn generalizing A k p with
  | nil =>
    refine ⟨p, fun _ _ => rfl, ?_⟩
    simpa [shared, budget] using hp
  | append_singleton gs g ih =>
    simp only [List.length_append, List.length_singleton, ← Nat.add_assoc] at hm hp
    obtain ⟨q, hqv, hqc⟩ := replace_last A h hm k hk p hp
    let hsg := 2 ≤ A.count (n + gs.length)
    let k' := if hsg then 2 * k else k
    have hk' : 0 < k' := by dsimp [k']; split <;> omega
    obtain ⟨r, hrv, hrc⟩ := ih (g.inputs ++ A) (good_prefix h) (by omega) k' hk' q hqc
    refine ⟨r, fun z hz => (hrv z hz).trans (hqv z hz), ?_⟩
    rw [shared_snoc A h, budget_snoc]
    have he : k' * 2 ^ shared n gs (g.inputs ++ A) =
        k * 2 ^ (shared n gs (g.inputs ++ A) + (if hsg then 1 else 0)) := by
      dsimp [k']
      split <;> simp_all [pow_succ]
      ac_rfl
    simpa only [he] using hrc

lemma good_append {k : ℕ} {gs hs : List Gate} (hg : good k gs)
    (hh : good (k + gs.length) hs) : good k (gs ++ hs) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g h
    rcases List.mem_append.mp h with h | h
    · exact hg.1 g h
    · exact hh.1 g h
  · intro j hj i hi
    change j < (gs ++ hs).length at hj
    change i ∈ ((gs ++ hs).getD j ⟨.or, []⟩).inputs at hi
    by_cases h : j < gs.length
    · rw [List.getD_append _ _ _ _ h] at hi
      exact hg.2.1 j h i hi
    · rw [List.getD_append_right _ _ _ _ (by omega)] at hi
      have hsub : j - gs.length < hs.length := by simp only [List.length_append] at hj; omega
      have hlt := hh.2.1 (j - gs.length) hsub i hi
      omega
  · intro g h
    rcases List.mem_append.mp h with h | h
    · exact hg.2.2 g h
    · exact hh.2.2 g h

lemma good_pair {k a b : ℕ} (o : Op) (ha : a < k) (hb : b < k) :
    good k [⟨gateOp o, [a, b]⟩] := by
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    change g ∈ [⟨gateOp o, [a, b]⟩] at hg
    obtain rfl := List.mem_singleton.mp hg
    cases o <;> simp [gateOp]
  · intro j hj i hi
    have hjz : j = 0 := by change j < 1 at hj; omega
    subst j
    change i ∈ [a, b] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false, Nat.add_zero] at hi ⊢
    rcases hi with rfl | rfl <;> assumption
  · intro g hg
    change g ∈ [⟨gateOp o, [a, b]⟩] at hg
    obtain rfl := List.mem_singleton.mp hg
    rfl

-- Compile the two subtrees into consecutive wire intervals, then add their root.
def compile {m : ℕ} : Formula m → ℕ → Circuit
  | .leaf i, _ => ⟨[], i.val⟩
  | .node o p q, k =>
    let L := compile p k
    let R := compile q (k + L.size)
    ⟨(L.gates ++ R.gates) ++ [⟨gateOp o, [L.output, R.output]⟩], k + L.size + R.size⟩

lemma count_compile_node {m : ℕ} (o : Op) (p q : Formula m) (k i : ℕ) :
    let L := compile p k
    let R := compile q (k + L.size)
    (pins (compile (.node o p q) k)).count i =
      (pins L).count i + (pins R).count i + [k + L.size + R.size].count i := by
  dsimp only [compile, pins]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.count_append]
  simp only [List.count_cons, List.count_nil]
  omega

lemma compile_spec {m : ℕ} (p : Formula m) (k : ℕ) (h : ∀ i ∈ vars p, i < k) :
    let D := compile p k
    good k D.gates ∧ D.output < k + D.size ∧
    (∀ i, (pins D).count i =
      (vars p).count i + if k ≤ i ∧ i < k + D.size then 1 else 0) ∧
    D.size + 1 = (vars p).length ∧
    (∀ z : List Bool, z.length = k →
      (run D.gates z).getD D.output false = value p (fun i => z.getD i false)) := by
  induction p generalizing k with
  | leaf i =>
    have hi : i.val < k := h i.val (by simp [vars, Formula.leaves])
    refine ⟨⟨?_, ?_, ?_⟩, by simpa [compile, Circuit.size] using hi, ?_, rfl, fun _ _ => rfl⟩
    · simp [EdgeOwnership.AndOrOnly, compile]
    · simp [MetaComplexity.NestedCover.ReadsBack, compile]
    · simp [compile]
    · intro j
      have hj : ¬ (k ≤ j ∧ j < k) := by omega
      simp [compile, pins, vars, Formula.leaves, Circuit.size, hj]
  | node o p q ihp ihq =>
    let L := compile p k
    let R := compile q (k + L.size)
    let g : Gate := ⟨gateOp o, [L.output, R.output]⟩
    let u := k + L.size + R.size
    rw [vars_node] at h ⊢
    have hp i (hi : i ∈ vars p) : i < k := h i (List.mem_append_left _ hi)
    have hq i (hi : i ∈ vars q) : i < k := h i (List.mem_append_right _ hi)
    obtain ⟨hLg, hLo, hLc, hLs, hLv⟩ := ihp k hp
    obtain ⟨hRg, hRo, hRc, hRs, hRv⟩ :=
      ihq (k + L.size) (fun i hi => (hq i hi).trans_le (Nat.le_add_right _ _))
    change L.output < k + L.size at hLo
    change R.output < u at hRo
    have hL' : L.output < u := hLo.trans_le (Nat.le_add_right _ _)
    have hLL : L.size = L.gates.length := rfl
    have hRR : R.size = R.gates.length := rfl
    have hD : (compile (.node o p q) k).size = L.size + R.size + 1 := by
      simp only [compile, Circuit.size, List.length_append, List.length_singleton]
      rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change good k ((L.gates ++ R.gates) ++ [g])
      have hLR : good k (L.gates ++ R.gates) := good_append hLg hRg
      apply good_append hLR
      have hk : k + (L.gates ++ R.gates).length = u := by
        simp only [List.length_append, ← hLL, ← hRR, u, Nat.add_assoc]
      rw [hk]
      exact good_pair o hL' hRo
    · change u < k + (compile (.node o p q) k).size
      rw [hD]
      dsimp [u]
      omega
    · intro i
      rw [count_compile_node, List.count_append, hD]
      change (pins L).count i + (pins R).count i + [u].count i = _
      rw [hLc i, hRc i]
      have hu : [u].count i = if i = u then 1 else 0 := by
        by_cases hi : i = u <;> simp [hi, Ne.symm]
      rw [hu]
      have hi :
          (if k ≤ i ∧ i < k + L.size then 1 else 0) +
          (if k + L.size ≤ i ∧ i < u then 1 else 0) +
          (if i = u then 1 else 0) =
          (if k ≤ i ∧ i < k + (L.size + R.size + 1) then 1 else 0) := by
        dsimp only [u]
        split <;> split <;> split <;> split <;> omega
      change (vars p).count i + (if k ≤ i ∧ i < k + L.size then 1 else 0) +
        ((vars q).count i + (if k + L.size ≤ i ∧ i < u then 1 else 0)) +
        (if i = u then 1 else 0) =
        (vars p).count i + (vars q).count i +
        (if k ≤ i ∧ i < k + (L.size + R.size + 1) then 1 else 0)
      omega
    · rw [hD, List.length_append, ← hLs, ← hRs]
      change L.size + R.size + 1 + 1 = L.size + 1 + (R.size + 1)
      omega
    · intro z hz
      let v := run L.gates z
      let t := run R.gates v
      have hv : v.length = k + L.size := by rw [run_length, hz, hLL]
      have ht : t.length = u := by rw [run_length, hv, ← hRR]
      change (run ((L.gates ++ R.gates) ++ [g]) z).getD u false = _
      rw [run_snoc, run_append]
      change (t ++ [gateValue g t]).getD u false = _
      rw [List.getD_append_right _ _ _ _ (by omega), ht, Nat.sub_self]
      change gateValue g t = _
      have hl : t.getD L.output false = value p (fun i => z.getD i false) := by
        rw [run_getD _ _ _ (by omega)]
        exact hLv z hz
      have hr : t.getD R.output false = value q (fun i => z.getD i false) := by
        change (run R.gates v).getD R.output false = _
        rw [hRv v hv]
        apply value_congr
        intro i hi
        exact run_getD _ _ _ (by rw [hz]; exact hq i hi)
      rw [value_node]
      cases o <;> simp [g, gateValue, gateOp, GateOp.eval, opVal, hl, hr, -List.getD_eq_getElem?_getD]

lemma sum_counts (l : List ℕ) (N : ℕ) (h : ∀ i ∈ l, i < N) :
    ∑ i ∈ Finset.range N, l.count i = l.length := by
  rw [← List.sum_toFinset_count_eq_length l]
  symm
  apply Finset.sum_subset
  · intro i hi
    exact Finset.mem_range.mpr (h i (List.mem_toFinset.mp hi))
  · intro i _ hi
    exact List.count_eq_zero.mpr (fun hm => hi (List.mem_toFinset.mpr hm))

lemma flatMap_length (gs : List Gate) (h : ∀ g ∈ gs, g.inputs.length = 2) :
    (gs.flatMap Gate.inputs).length = 2 * gs.length := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [List.flatMap_cons, List.length_append, h g (List.mem_cons_self),
      ih (fun a ha => h a (List.mem_cons_of_mem _ ha)), List.length_cons]
    omega

-- Each internal wire consumes one pin, and every shared wire consumes another.
lemma input_budget (n : ℕ) (C : Circuit) (h : TopForm.IsAO2 n C)
    (ho : C.output < n + C.size) (live : ∀ j : Fin C.size, 0 < (pins C).count (n + j.val)) :
    ∑ i ∈ Finset.range n, (pins C).count i ≤ C.size + 1 - shared n C.gates [C.output] := by
  have hl : (pins C).length = 2 * C.size + 1 := by
    rw [pins, List.length_append, flatMap_length C.gates h.2.2, List.length_singleton]
    rfl
  have ha : ∀ i ∈ pins C, i < n + C.size := by
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨g, hg, hi⟩ := List.mem_flatMap.mp hi
      exact inputs_lt h g hg i hi
    · rwa [List.mem_singleton.mp hi]
  have hs := sum_counts (pins C) (n + C.size) ha
  rw [Finset.sum_range_add, hl] at hs
  have hg : C.size + shared n C.gates [C.output] ≤
      ∑ j ∈ Finset.range C.size, (pins C).count (n + j) := by
    calc
      _ = ∑ j ∈ Finset.range C.size,
          (1 + if 2 ≤ (pins C).count (n + j) then 1 else 0) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        simp [shared, pins, budget, Circuit.size]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j hj
        have hjp := live ⟨j, Finset.mem_range.mp hj⟩
        change 0 < (pins C).count (n + j) at hjp
        split <;> omega
  omega

end PEqualNP.Outside.L_lib_2460

open PEqualNP.Outside.L_lib_2460

theorem PEqualNP.Outside.L_lib_2460 :
  let pins := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    C.gates.flatMap (fun g => g.inputs) ++ [C.output]
  ∀ (n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit),
    PEqualNP.TopForm.IsAO2 n C → C.output < n + C.size →
    (∀ j : Fin C.size, 0 < (pins C).count (n+j.val)) →
    let f := ((Finset.range C.size).filter (fun j => 2 ≤ (pins C).count (n+j))).card
    ∃ D : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.TopForm.IsAO2 n D ∧ D.output < n+D.size ∧
      (∀ j : Fin D.size, (pins D).count (n+j.val) = 1) ∧
      (∀ x : Fin n → Bool, D.eval (List.ofFn x) = C.eval (List.ofFn x)) ∧
      (∀ i : Fin n, (pins D).count i.val ≤ 2^f * (pins C).count i.val) ∧
      D.size + 1 ≤ 2^f * (C.size + 1 - f) := by
  dsimp only
  intro n C h ho live
  let p : Formula (n + C.size) := .leaf ⟨C.output, ho⟩
  have hp (i : ℕ) :
      (vars p).count i ≤ if i < n + C.size then 1 * [C.output].count i else 0 := by
    by_cases hi : i < n + C.size
    · simp [p, vars, Formula.leaves, hi]
    · have hne : C.output ≠ i := by omega
      simp [p, vars, Formula.leaves, hi, hne]
  obtain ⟨q, hqv, hqbound⟩ :=
    eliminate C.gates [C.output] h (by rfl) 1 (by decide) p hp
  have hqleaf (i : ℕ) (hi : i ∈ vars q) : i < n := by
    have hpos := List.count_pos_iff.mpr hi
    by_contra! hn
    have hh := hqbound i
    rw [ite_eq_right (by omega)] at hh
    omega
  obtain ⟨hg, hout, hc, hsize, hv⟩ := compile_spec q n hqleaf
  refine ⟨compile q n, hg, hout, ?_, ?_, ?_, ?_⟩
  · intro j
    change (pins (compile q n)).count (n + j.val) = 1
    rw [hc (n + j.val), List.count_eq_zero.mpr (fun hi => by have := hqleaf _ hi; omega)]
    have hj : j.val < (compile q n).size := j.isLt
    have hlt : n ≤ n + j.val ∧ n + j.val < n + (compile q n).size := by omega
    rw [ite_eq_left hlt, Nat.zero_add]
  · intro x
    change (run (compile q n).gates (List.ofFn x)).getD (compile q n).output false =
      (run C.gates (List.ofFn x)).getD C.output false
    rw [hv _ (List.length_ofFn), hqv _ (List.length_ofFn)]
    rfl
  · intro i
    change (pins (compile q n)).count i.val ≤
      2 ^ shared n C.gates [C.output] * (pins C).count i.val
    have hi := i.isLt
    have hb := hqbound i.val
    rw [hc i.val, ite_eq_right (by omega), Nat.add_zero]
    simpa only [ite_eq_left hi, Nat.one_mul, budget, pins] using hb
  · change (compile q n).size + 1 ≤
      2 ^ shared n C.gates [C.output] * (C.size + 1 - shared n C.gates [C.output])
    rw [hsize, ← sum_counts (vars q) n hqleaf]
    calc
      _ ≤ ∑ i ∈ Finset.range n, 2 ^ shared n C.gates [C.output] * (pins C).count i := by
        apply Finset.sum_le_sum
        intro i hi
        simpa only [ite_eq_left (Finset.mem_range.mp hi), Nat.one_mul, budget, pins] using hqbound i
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact Nat.mul_le_mul_left _ (input_budget n C h ho live)
