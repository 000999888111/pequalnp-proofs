import PEqualNP.Defs

-- Wire bypass lemmas from the published L_meta_1485.
namespace PEqualNP.Outside.L_meta_64067.Pin

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

def stepWire (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma wires_eq_foldl (C : Circuit) (x : List Bool) :
    C.wires x = C.gates.foldl stepWire x := rfl

lemma foldl_length (gs : List Gate) (w : List Bool) :
    (gs.foldl stepWire w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp [stepWire]
    omega

lemma foldl_getD_lt (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl stepWire w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hlt : i < (stepWire w g).length := by simp [stepWire]; omega
    rw [ih (stepWire w g) hlt]
    simp [stepWire, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma getD_ge (w : List Bool) (i : ℕ) (hi : w.length ≤ i) : w.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

lemma foldl_getD_gate (gs : List Gate) (w : List Bool) (j : ℕ) (hj : j < gs.length) :
    (gs.foldl stepWire w).getD (w.length + j) false =
      (gs[j]).op.eval ((gs[j]).inputs.map fun i =>
        if i < w.length + j then (gs.foldl stepWire w).getD i false else false) := by
  induction gs generalizing w j with
  | nil => simp at hj
  | cons g gs ih =>
    rw [List.foldl_cons]
    cases j with
    | zero =>
      have h1 : w.length < (stepWire w g).length := by simp [stepWire]
      rw [Nat.add_zero, foldl_getD_lt gs (stepWire w g) w.length h1]
      simp only [List.getElem_cons_zero]
      have h2 : (stepWire w g).getD w.length false =
          g.op.eval (g.inputs.map fun i => w.getD i false) := by
        simp [stepWire, List.getD_eq_getElem?_getD]
      rw [h2]
      congr 1
      apply List.map_congr_left
      intro i _
      by_cases hi : i < w.length
      · rw [if_pos hi, foldl_getD_lt gs (stepWire w g) i (by simp [stepWire]; omega)]
        simp [stepWire, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      · rw [if_neg hi]; exact getD_ge w i (by omega)
    | succ j =>
      have hj' : j < gs.length := by simpa using hj
      have key := ih (stepWire w g) j hj'
      have hl : (stepWire w g).length = w.length + 1 := by simp [stepWire]
      rw [hl] at key
      have e : w.length + (j + 1) = w.length + 1 + j := by omega
      simp only [List.getElem_cons_succ]
      rw [e]
      exact key

def val (C : Circuit) (x : List Bool) (u : ℕ) : Bool := (C.wires x).getD u false

lemma eval_eq_val (C : Circuit) (x : List Bool) : C.eval x = val C x C.output := rfl

lemma gateAt_eq {C : Circuit} {j : ℕ} (hj : j < C.gates.length) : gateAt C j = C.gates[j] := by
  simp [gateAt, List.getD_eq_getElem?_getD, hj]

lemma gateAt_mem {C : Circuit} {j : ℕ} (hj : j < C.gates.length) : gateAt C j ∈ C.gates := by
  rw [gateAt_eq hj]; exact List.getElem_mem hj

lemma val_input {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {u : ℕ} (hu : u < n) :
    val C x u = x.getD u false := by
  unfold val; rw [wires_eq_foldl]; exact foldl_getD_lt _ _ _ (by omega)

lemma val_ge {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {u : ℕ}
    (hu : n + C.gates.length ≤ u) : val C x u = false := by
  unfold val; apply getD_ge; rw [wires_eq_foldl, foldl_length]; omega

lemma val_gate {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {j : ℕ}
    (hj : j < C.gates.length) :
    val C x (n + j) = (gateAt C j).op.eval ((gateAt C j).inputs.map fun i =>
      if i < n + j then val C x i else false) := by
  subst hx
  rw [gateAt_eq hj]
  exact foldl_getD_gate C.gates x j hj

def OpMono (R : Bool → Bool → Prop) : Prop :=
  ∀ (op : GateOp), (op = GateOp.and ∨ op = GateOp.or) → ∀ (l : List ℕ) (f g : ℕ → Bool),
    (∀ i ∈ l, R (f i) (g i)) → R (op.eval (l.map f)) (op.eval (l.map g))

lemma opMono_eq : OpMono Eq := by
  intro op _ l f g h
  rw [List.map_congr_left h]

lemma opMono_imp : OpMono (fun a b => a = true → b = true) := by
  intro op hop l f g h
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id_eq]
    intro h1 i hi; exact h i hi (h1 i hi)
  · simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id_eq]
    rintro ⟨i, hi, h1⟩; exact ⟨i, hi, h i hi h1⟩

lemma val_or {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {r : ℕ}
    (hr : r < C.gates.length) (hop : (gateAt C r).op = GateOp.or) :
    val C x (n + r) = true ↔ ∃ i ∈ (gateAt C r).inputs, i < n + r ∧ val C x i = true := by
  rw [val_gate hx hr, hop]
  simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id_eq]
  constructor
  · rintro ⟨i, hi, h⟩
    by_cases hlt : i < n + r
    · rw [if_pos hlt] at h; exact ⟨i, hi, hlt, h⟩
    · rw [if_neg hlt] at h; cases h
  · rintro ⟨i, hi, hlt, h⟩
    exact ⟨i, hi, by rw [if_pos hlt]; exact h⟩

lemma val_and {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {r : ℕ}
    (hr : r < C.gates.length) (hop : (gateAt C r).op = GateOp.and) :
    val C x (n + r) = true ↔ ∀ i ∈ (gateAt C r).inputs, i < n + r ∧ val C x i = true := by
  rw [val_gate hx hr, hop]
  simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id_eq]
  constructor
  · intro h i hi
    have h' := h i hi
    by_cases hlt : i < n + r
    · rw [if_pos hlt] at h'; exact ⟨hlt, h'⟩
    · rw [if_neg hlt] at h'; cases h'
  · intro h i hi
    rw [if_pos (h i hi).1]; exact (h i hi).2

lemma val_prefix {n : ℕ} {C D : Circuit} {x : List Bool} (hx : x.length = n) {m : ℕ}
    (hmC : m ≤ C.gates.length) (hmD : m ≤ D.gates.length)
    (hg : ∀ k < m, gateAt D k = gateAt C k) : ∀ u, u < n + m → val D x u = val C x u := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro hu
    by_cases hun : u < n
    · rw [val_input hx hun, val_input hx hun]
    · obtain ⟨k, rfl⟩ : ∃ k, u = n + k := ⟨u - n, by omega⟩
      have hk : k < m := by omega
      rw [val_gate hx (by omega), val_gate hx (by omega), hg k hk]
      congr 1
      apply List.map_congr_left
      intro i _
      by_cases hi : i < n + k
      · rw [if_pos hi, if_pos hi]; exact ih i hi (by omega)
      · rw [if_neg hi, if_neg hi]

def aliasWire (w i u : ℕ) : ℕ := if u = w then i else if w < u then u - 1 else u

def aliasGate (w i : ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map (aliasWire w i)⟩

def bypass (n : ℕ) (C : Circuit) (r i : ℕ) : Circuit :=
  ⟨(List.range (C.gates.length - 1)).map (fun k =>
      if k < r then gateAt C k else aliasGate (n + r) i (gateAt C (k + 1))),
    aliasWire (n + r) i C.output⟩

lemma bypass_length (n : ℕ) (C : Circuit) (r i : ℕ) :
    (bypass n C r i).gates.length = C.gates.length - 1 := by simp [bypass]

lemma bypass_output (n : ℕ) (C : Circuit) (r i : ℕ) :
    (bypass n C r i).output = aliasWire (n + r) i C.output := rfl

lemma gateAt_bypass {n : ℕ} {C : Circuit} {r i k : ℕ} (hk : k < C.gates.length - 1) :
    gateAt (bypass n C r i) k =
      if k < r then gateAt C k else aliasGate (n + r) i (gateAt C (k + 1)) := by
  have hk' : k < (bypass n C r i).gates.length := by rw [bypass_length]; exact hk
  rw [gateAt_eq hk']
  simp [bypass]

lemma bypass_val_lt {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {r i : ℕ}
    (hr : r < C.gates.length) : ∀ u, u < n + r → val (bypass n C r i) x u = val C x u := by
  apply val_prefix hx (by omega) (by rw [bypass_length]; omega)
  intro k hk
  rw [gateAt_bypass (by omega), if_pos hk]

lemma aliasWire_self (w i : ℕ) : aliasWire w i w = i := by simp [aliasWire]

lemma aliasWire_lt_self {w i u : ℕ} (hu : u < w) : aliasWire w i u = u := by
  unfold aliasWire; rw [if_neg (by omega), if_neg (by omega)]

lemma aliasWire_gt_self {w i u : ℕ} (hu : w < u) : aliasWire w i u = u - 1 := by
  unfold aliasWire; rw [if_neg (by omega), if_pos hu]

lemma bypass_rel {R : Bool → Bool → Prop} (hrefl : ∀ b, R b b) (hmono : OpMono R)
    {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n)
    (hAO : ∀ k < C.gates.length,
      (gateAt C k).op = GateOp.and ∨ (gateAt C k).op = GateOp.or)
    {r i : ℕ} (hr : r < C.gates.length) (hi : i < n + r ∨ n + C.gates.length ≤ i)
    (hR : (∃ k, k < C.gates.length ∧ n + r ∈ (gateAt C k).inputs) →
      R (val C x (n + r)) (val C x i)) :
    ∀ u, u ≠ n + r → R (val C x u) (val (bypass n C r i) x (aliasWire (n + r) i u)) := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro hne
    by_cases hlt : u < n + r
    · rw [aliasWire_lt_self hlt, bypass_val_lt hx hr u hlt]; exact hrefl _
    · rw [aliasWire_gt_self (by omega)]
      by_cases hge : n + C.gates.length ≤ u
      · rw [val_ge hx hge, val_ge hx (by rw [bypass_length]; omega)]; exact hrefl _
      · obtain ⟨k, rfl⟩ : ∃ k, u = n + (k + 1) := ⟨u - n - 1, by omega⟩
        have hk1 : k + 1 < C.gates.length := by omega
        have hkr : ¬ k < r := by omega
        have e : n + (k + 1) - 1 = n + k := by omega
        rw [e, val_gate hx hk1, val_gate hx (by rw [bypass_length]; omega),
          gateAt_bypass (by omega), if_neg hkr]
        simp only [aliasGate, List.map_map]
        refine hmono _ (hAO _ hk1) _ _ _ ?_
        intro i' hi'
        simp only [Function.comp_apply]
        by_cases h1 : i' = n + r
        · subst h1
          rw [aliasWire_self, if_pos (by omega)]
          have hgi : (if i < n + k then val (bypass n C r i) x i else false) = val C x i := by
            rcases hi with hi | hi
            · rw [if_pos (by omega), bypass_val_lt hx hr i hi]
            · rw [if_neg (by omega), val_ge hx hi]
          rw [hgi]
          exact hR ⟨k + 1, hk1, hi'⟩
        · by_cases h2 : i' < n + r
          · rw [aliasWire_lt_self h2, if_pos (by omega), if_pos (by omega),
              bypass_val_lt hx hr i' h2]
            exact hrefl _
          · by_cases h3 : i' < n + (k + 1)
            · have key := ih i' h3 h1
              rw [aliasWire_gt_self (by omega)] at key
              rw [aliasWire_gt_self (by omega), if_pos h3, if_pos (by omega)]
              exact key
            · rw [aliasWire_gt_self (by omega), if_neg h3, if_neg (by omega)]
              exact hrefl _

lemma bypass_eval_rel {R : Bool → Bool → Prop} (hrefl : ∀ b, R b b) (hmono : OpMono R)
    {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n)
    (hAO : ∀ k < C.gates.length,
      (gateAt C k).op = GateOp.and ∨ (gateAt C k).op = GateOp.or)
    {r i : ℕ} (hr : r < C.gates.length) (hi : i < n + r ∨ n + C.gates.length ≤ i)
    (hR : R (val C x (n + r)) (val C x i)) :
    R (C.eval x) ((bypass n C r i).eval x) := by
  rw [eval_eq_val, eval_eq_val, bypass_output]
  by_cases h : C.output = n + r
  · have hgi : val (bypass n C r i) x i = val C x i := by
      rcases hi with hi | hi
      · exact bypass_val_lt hx hr i hi
      · rw [val_ge hx hi, val_ge hx (by rw [bypass_length]; omega)]
    rw [h, aliasWire_self, hgi]; exact hR
  · exact bypass_rel hrefl hmono hx hAO hr hi (fun _ => hR) _ h

lemma bypass_eval_eq {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n)
    (hAO : ∀ k < C.gates.length,
      (gateAt C k).op = GateOp.and ∨ (gateAt C k).op = GateOp.or)
    {r i : ℕ} (hr : r < C.gates.length) (hi : i < n + r ∨ n + C.gates.length ≤ i)
    (hR : val C x (n + r) = val C x i) :
    (bypass n C r i).eval x = C.eval x :=
  (bypass_eval_rel (R := Eq) (fun _ => rfl) opMono_eq hx hAO hr hi hR).symm

lemma bypass_eval_unread {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n)
    (hAO : ∀ k < C.gates.length,
      (gateAt C k).op = GateOp.and ∨ (gateAt C k).op = GateOp.or)
    {r i : ℕ} (hr : r < C.gates.length) (hi : i < n + r ∨ n + C.gates.length ≤ i)
    (hout : C.output ≠ n + r)
    (hno : ∀ k < C.gates.length, n + r ∉ (gateAt C k).inputs) :
    (bypass n C r i).eval x = C.eval x := by
  rw [eval_eq_val, eval_eq_val, bypass_output]
  exact (bypass_rel (R := Eq) (fun _ => rfl) opMono_eq hx hAO hr hi
    (fun ⟨k, hk, hm⟩ => absurd hm (hno k hk)) _ hout).symm

lemma bypass_AO {n : ℕ} {C : Circuit} {r i : ℕ} (hr : r < C.gates.length)
    (hAO : ∀ k < C.gates.length,
      (gateAt C k).op = GateOp.and ∨ (gateAt C k).op = GateOp.or) :
    ∀ k < (bypass n C r i).gates.length,
      (gateAt (bypass n C r i) k).op = GateOp.and ∨
        (gateAt (bypass n C r i) k).op = GateOp.or := by
  intro k hk
  rw [bypass_length] at hk
  rw [gateAt_bypass hk]
  split_ifs with h
  · exact hAO k (by omega)
  · exact hAO (k + 1) (by omega)

lemma bypass_mem {n : ℕ} {C : Circuit} {r i : ℕ} :
    ∀ g ∈ (bypass n C r i).gates, ∃ g' ∈ C.gates, g.op = g'.op ∧
      g.inputs.length = g'.inputs.length := by
  intro g hg
  simp only [bypass, List.mem_map, List.mem_range] at hg
  obtain ⟨k, hk, rfl⟩ := hg
  split_ifs with h
  · exact ⟨gateAt C k, gateAt_mem (by omega), rfl, rfl⟩
  · exact ⟨gateAt C (k + 1), gateAt_mem (by omega), rfl, by simp [aliasGate]⟩

open PEqualNP.MetaComplexity

lemma reader_alias (op : GateOp) (xs : List Nat) (b j : Nat) (hj : j < b)
    (hm : op = .and ∨ op = .or) (len : xs.length ≤ 2) (mem : j ∈ xs) :
    ∃ k < b, ∀ v : Nat → Bool, v j = false →
      op.eval (xs.map fun t => if t<b then v t else false) = v k := by
  have shapes : xs=[j] ∨ ∃ t, xs=[j,t] ∨ xs=[t,j] := by
    cases xs with
    | nil => simp at mem
    | cons a tail =>
      cases tail with
      | nil =>
        have e : j=a := by simpa using mem
        exact Or.inl (by rw [e])
      | cons c rest =>
        cases rest with
        | nil =>
          simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
          rcases mem with rfl|rfl
          · exact Or.inr ⟨c,Or.inl rfl⟩
          · exact Or.inr ⟨a,Or.inr rfl⟩
        | cons z rest => simp only [List.length_cons] at len; omega
  rcases shapes with rfl|⟨t,ht⟩
  · refine ⟨j,hj,?_⟩
    intro v hv
    rcases hm with rfl|rfl <;> simp [GateOp.eval,hj,hv]
  · rcases hm with rfl|rfl
    · refine ⟨j,hj,?_⟩
      intro v hv
      rcases ht with rfl|rfl <;> simp [GateOp.eval,hj,hv]
    · by_cases h : t < b
      · refine ⟨t,h,?_⟩
        intro v hv
        rcases ht with rfl|rfl <;> simp [GateOp.eval,h,hj,hv]
      · refine ⟨j,hj,?_⟩
        intro v hv
        rcases ht with rfl|rfl <;> simp [GateOp.eval,h,hj,hv]

theorem deleteReader {n j r : Nat} {C : Circuit} (hC : Monotone2 C) (hj : j<n)
    (hr : r<C.gates.length) (hm : j ∈ (gateAt C r).inputs) :
    ∃ D : Circuit, Monotone2 D ∧ D.size+1=C.size ∧
      ∀ x : List Bool, x.length=n → x.getD j false=false → D.eval x=C.eval x := by
  have ops (k : Nat) (hk : k<C.gates.length) :
      (gateAt C k).op=.and ∨ (gateAt C k).op=.or := by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using (hC _ (gateAt_mem hk)).1
  obtain ⟨k,hk,halias⟩ := reader_alias _ _ (n+r) j (by omega) (ops r hr)
    (hC _ (gateAt_mem hr)).2 hm
  refine ⟨bypass n C r k,?_,?_,?_⟩
  · intro g hg
    obtain ⟨g',hg',hop,hlen⟩ := bypass_mem g hg
    rw [hop,hlen]
    exact hC g' hg'
  · change (bypass n C r k).gates.length+1=C.gates.length
    rw [bypass_length]; omega
  · intro x hx hfalse
    apply bypass_eval_eq hx ops hr (Or.inl hk)
    rw [val_gate hx hr]
    exact halias (val C x) (by rw [val_input hx hj,hfalse])

end PEqualNP.Outside.L_meta_64067.Pin


namespace PEqualNP.Outside.L_meta_64067.Shrink

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def route (n m : Nat) (π : Nat → Nat) (wire : Nat) : Nat :=
  if wire<n then π wire else wire-n+m

def replace (n m : Nat) (π : Nat → Nat) (g : Gate) : Gate :=
  ⟨g.op,g.inputs.map (route n m π)⟩

def Rel (n m : Nat) (π : Nat → Nat) (a b : List Bool) : Prop :=
  n ≤ a.length ∧ b.length+n=a.length+m ∧ ∀ t, b.getD (route n m π t) false=a.getD t false

theorem step_rel {n m S : Nat} {π : Nat → Nat} (valid : ∀ i<n, π i<m ∨ π i=S)
    {a b : List Bool} (rel : Rel n m π a b) (bound : b.length < S) (g : Gate) :
    Rel n m π (step a g) (step b (replace n m π g)) := by
  obtain ⟨ha,hb,hh⟩ := rel
  have hv : (replace n m π g).op.eval ((replace n m π g).inputs.map fun i => b.getD i false) =
      g.op.eval (g.inputs.map fun i => a.getD i false) := by
    simp only [replace,List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    exact hh i
  refine ⟨by simp [step]; omega,by simp [step]; omega,?_⟩
  intro t
  simp only [step,hv]
  rcases Nat.lt_trichotomy t a.length with h|h|h
  · rw [List.getD_append _ _ _ _ h]
    have loc : route n m π t < b.length ∨ route n m π t = S := by
      by_cases small : t<n
      · rw [route,if_pos small]
        rcases valid t small with hv|hv
        · exact Or.inl (by omega)
        · exact Or.inr hv
      · exact Or.inl (by simp [route,small]; omega)
    rcases loc with l|l
    · rw [List.getD_append _ _ _ _ l]; exact hh t
    · have k := hh t
      rw [l,List.getD_eq_default _ _ (by omega)] at k
      rw [l,List.getD_eq_default _ _ (by simp; omega)]
      exact k
  · have loc : route n m π t = b.length := by
      rw [route,if_neg (by omega)]; omega
    rw [loc,h]
    simp
  · have loc : b.length+1 ≤ route n m π t := by
      rw [route,if_neg (by omega)]; omega
    rw [List.getD_eq_default _ _ (by simp; omega),List.getD_eq_default _ _ (by simp; omega)]

theorem fold_rel {n m S : Nat} {π : Nat → Nat} (valid : ∀ i<n, π i<m ∨ π i=S) (gs : List Gate) :
    ∀ (a b : List Bool), Rel n m π a b → b.length+gs.length≤S →
      Rel n m π (gs.foldl step a) ((gs.map (replace n m π)).foldl step b) := by
  induction gs with
  | nil => intro a b h _; exact h
  | cons g gs ih =>
    intro a b h bound
    simp only [List.length_cons] at bound
    apply ih
    · exact step_rel valid h (by omega) g
    · simp [step]; omega

def reduced (n m : Nat) (π : Nat → Nat) (C : Circuit) : Circuit :=
  ⟨C.gates.map (replace n m π),route n m π C.output⟩

theorem cost (n m : Nat) (π : Nat → Nat) (C : Circuit) : (reduced n m π C).size = C.size := by
  simp [Circuit.size,reduced]

theorem mono (n m : Nat) (π : Nat → Nat) {C : Circuit} (hm : Monotone2 C) :
    Monotone2 (reduced n m π C) := by
  intro g hg
  change g ∈ C.gates.map (replace n m π) at hg
  obtain ⟨old,ho,rfl⟩ := List.mem_map.mp hg
  simpa [replace] using hm old ho

theorem evaluation {n m S : Nat} (π : Nat → Nat) (valid : ∀ i<n, π i<m ∨ π i=S)
    (C : Circuit) (cover : m+C.gates.length ≤ S) (a b : List Bool)
    (la : a.length=n) (lb : b.length=m)
    (hr : ∀ i<n, a.getD i false = b.getD (π i) false) :
    (reduced n m π C).eval b = C.eval a := by
  have r : Rel n m π a b := by
    refine ⟨by omega,by omega,?_⟩
    intro t
    by_cases h : t<n
    · simpa [route,h] using (hr t h).symm
    · rw [route,if_neg h,List.getD_eq_default _ _ (by omega),List.getD_eq_default _ _ (by omega)]
  exact (fold_rel valid C.gates a b r (by omega)).2.2 C.output

end PEqualNP.Outside.L_meta_64067.Shrink

namespace PEqualNP.Outside.L_meta_64067.Contraction
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
open PEqualNP.Outside.L_meta_64067.Pin

theorem reader_of_order {C : Circuit} (hm : Monotone2 C) {n j : Nat} {x y : List Bool}
    (hx : x.length=n) (hy : y.length=n)
    (hxy : ∀ t, t≠j → x.getD t false=true → y.getD t false=true)
    (ho : C.output≠j) (px : C.eval x=true) (ny : C.eval y=false) :
    ∃ r, r<C.gates.length ∧ j ∈ (gateAt C r).inputs := by
  by_contra! none
  have order : ∀ i, i≠j → val C x i=true → val C y i=true := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro ne good
      have casesI : i < n ∨ n + C.gates.length ≤ i ∨ (n ≤ i ∧ i < n + C.gates.length) := by omega
      rcases casesI with raw | past | bounds
      · rw [val_input hx raw] at good
        rw [val_input hy raw]
        exact hxy i ne good
      · rw [val_ge hx past] at good; contradiction
      · let k := i - n
        have eq : i=n+k := by dsimp [k]; omega
        have hk : k<C.gates.length := by dsimp [k]; omega
        have ops : (gateAt C k).op=.and ∨ (gateAt C k).op=.or := by
          simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using (hm _ (gateAt_mem hk)).1
        rw [eq,val_gate hx hk] at good
        rw [eq,val_gate hy hk]
        apply opMono_imp _ ops _ _ _ ?_ good
        intro t used
        by_cases lt : t<n+k
        · rw [if_pos lt,if_pos lt]
          apply ih t (by omega)
          intro hj
          exact none k hk (hj ▸ used)
        · simp [lt]
  have bad := order C.output ho px
  change C.eval y=true at bad
  rw [ny] at bad
  contradiction

end PEqualNP.Outside.L_meta_64067.Contraction

namespace PEqualNP.Outside.L_meta_64067.Contraction
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
open PEqualNP.Outside.L_meta_64067

theorem contractProjection {n m j : Nat} {C : Circuit} (hm : Monotone2 C) (hj : j<n)
    (π : Nat → Nat) (route : ∀ i<n, π i<m ∨ π i=m+C.size)
    {x y : List Bool} (hx : x.length=n) (hy : y.length=n)
    (hxy : ∀ i, i≠j → x.getD i false=true → y.getD i false=true)
    (px : C.eval x=true) (ny : C.eval y=false)
    {z : List Bool} (hz : z.length=n) (zero : z.getD j false=false) (pz : C.eval z=true) :
    ∃ D : Circuit, Monotone2 D ∧ D.size+1=C.size ∧
      ∀ a b : List Bool, a.length=n → b.length=m → a.getD j false=false →
        (∀ i<n, a.getD i false=b.getD (π i) false) → D.eval b=C.eval a := by
  have ho : C.output≠j := by
    intro eq
    rw [Pin.eval_eq_val,eq,Pin.val_input hz hj,zero] at pz
    contradiction
  obtain ⟨r,hr,read⟩ := reader_of_order hm hx hy hxy ho px ny
  obtain ⟨E,he,hcost,pin⟩ := Pin.deleteReader hm hj hr read
  refine ⟨Shrink.reduced n m π E,Shrink.mono n m π he,?_,?_⟩
  · rw [Shrink.cost]; exact hcost
  · intro a b ha hb hj0 agree
    have cover : m+E.gates.length ≤ m+C.size := by
      change E.gates.length+1=C.size at hcost
      omega
    exact (Shrink.evaluation π route E cover a b ha hb agree).trans (pin a ha hj0)

end PEqualNP.Outside.L_meta_64067.Contraction



namespace PEqualNP.Outside.L_meta_64067.Step0
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.Outside.L_meta_64067.Contraction
def embed (v : Fin 4) : Fin 5 := if v.val < 1 then ⟨v.val, by omega⟩ else ⟨v.val+1,by omega⟩
def reducedPin (S t : Nat) : Nat := if t < 6 then t else if t = 6 then S else t - 1
theorem transport : ∀ (u : Fin 5) (v : Fin 4) (i : Fin 10), i.val ≠ 6 →
    (oneEach u (embed v)).getD i.val false = (oneEach u v).getD (reducedPin 0 i.val) false := by decide +kernel
theorem noPin : ∀ (u : Fin 5) (v : Fin 4), (oneEach u (embed v)).getD 6 false = false := by decide +kernel
theorem sameLabels : ∀ (u : Fin 5) (v : Fin 4), (fun (u : Fin 5) (v : Fin 5) => (17310950 : ℕ).testBit (5 * u.val + v.val)) u (embed v) = (fun (u : Fin 5) (v : Fin 4) => (558386 : ℕ).testBit (4 * u.val + v.val)) u v := by decide +kernel
theorem drop (k : Nat) : RepSizeAtMost (fun (u : Fin 5) (v : Fin 5) => (17310950 : ℕ).testBit (5 * u.val + v.val)) (k+1) → RepSizeAtMost (fun (u : Fin 5) (v : Fin 4) => (558386 : ℕ).testBit (4 * u.val + v.val)) k := by
  rintro ⟨C,hm,hs,hr⟩
  let S := 9 + C.size
  have routes (i : Nat) (hi : i < 10) : reducedPin S i < 9 ∨ reducedPin S i = 9 + C.size := by
    by_cases h : i < 6
    · left; simpa [reducedPin,h] using (show i < 9 by omega)
    · by_cases j : i = 6
      · right; simp [reducedPin,h,j,S]
      · left; simp only [reducedPin,if_neg h,if_neg j]; omega
  let x := oneEach (0 : Fin 5) (1 : Fin 5)
  let y := oneEach (0 : Fin 5) (0 : Fin 5)
  let z := oneEach (1 : Fin 5) (0 : Fin 5)
  have cmp (i : Nat) (other : i ≠ 6) (bit : x.getD i false = true) : y.getD i false = true := by
    by_cases b : i < 10
    · exact (show ∀ t : Fin 10, t.val ≠ 6 → x.getD t.val false = true → y.getD t.val false = true by decide +kernel) ⟨i,b⟩ other bit
    · have len : x.length = 10 := by decide
      rw [List.getD_eq_default _ _ (by omega)] at bit
      contradiction
  have px : C.eval x = true := by dsimp only [x]; rw [hr] <;> decide
  have ny : C.eval y = false := by dsimp only [y]; rw [hr] <;> decide
  have pz : C.eval z = true := by dsimp only [z]; rw [hr] <;> decide
  obtain ⟨D,md,cost,eval⟩ := contractProjection (n:=10) (m:=9) (j:=6) hm (by decide)
    (reducedPin S) routes (x:=x) (y:=y) (by decide) (by decide) cmp px ny (z:=z) (by decide) (by decide) pz
  refine ⟨D,md,by omega,?_⟩
  intro u v
  have lenA : (oneEach u (embed v)).length = 10 := by simp [oneEach]
  have lenB : (oneEach u v).length = 9 := by simp [oneEach]
  have agree (i : Nat) (hi : i < 10) : (oneEach u (embed v)).getD i false =
      (oneEach u v).getD (reducedPin S i) false := by
    by_cases h : i = 6
    · subst i
      rw [noPin]
      change false = (oneEach u v).getD S false
      exact (List.getD_eq_default _ _ (by dsimp [S]; omega)).symm
    · simpa [reducedPin,h] using transport u v ⟨i,hi⟩ h
  rw [eval _ _ lenA lenB (noPin u v) agree,hr]
  exact sameLabels u v
end PEqualNP.Outside.L_meta_64067.Step0

namespace PEqualNP.Outside.L_meta_64067.Step1
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.Outside.L_meta_64067.Contraction
def embed (v : Fin 4) : Fin 5 := if v.val < 3 then ⟨v.val, by omega⟩ else ⟨v.val+1,by omega⟩
def reducedPin (S t : Nat) : Nat := if t < 3 then t else if t = 3 then S else t - 1
theorem transport : ∀ (u : Fin 4) (v : Fin 4) (i : Fin 9), i.val ≠ 3 →
    (oneEach (embed u) v).getD i.val false = (oneEach u v).getD (reducedPin 0 i.val) false := by decide +kernel
theorem noPin : ∀ (u : Fin 4) (v : Fin 4), (oneEach (embed u) v).getD 3 false = false := by decide +kernel
theorem sameLabels : ∀ (u : Fin 4) (v : Fin 4), (fun (u : Fin 5) (v : Fin 4) => (558386 : ℕ).testBit (4 * u.val + v.val)) (embed u) v = (fun (u : Fin 4) (v : Fin 4) => (34098 : ℕ).testBit (4 * u.val + v.val)) u v := by decide +kernel
theorem drop (k : Nat) : RepSizeAtMost (fun (u : Fin 5) (v : Fin 4) => (558386 : ℕ).testBit (4 * u.val + v.val)) (k+1) → RepSizeAtMost (fun (u : Fin 4) (v : Fin 4) => (34098 : ℕ).testBit (4 * u.val + v.val)) k := by
  rintro ⟨C,hm,hs,hr⟩
  let S := 8 + C.size
  have routes (i : Nat) (hi : i < 9) : reducedPin S i < 8 ∨ reducedPin S i = 8 + C.size := by
    by_cases h : i < 3
    · left; simpa [reducedPin,h] using (show i < 8 by omega)
    · by_cases j : i = 3
      · right; simp [reducedPin,h,j,S]
      · left; simp only [reducedPin,if_neg h,if_neg j]; omega
  let x := oneEach (3 : Fin 5) (3 : Fin 4)
  let y := oneEach (0 : Fin 5) (3 : Fin 4)
  let z := oneEach (0 : Fin 5) (1 : Fin 4)
  have cmp (i : Nat) (other : i ≠ 3) (bit : x.getD i false = true) : y.getD i false = true := by
    by_cases b : i < 9
    · exact (show ∀ t : Fin 9, t.val ≠ 3 → x.getD t.val false = true → y.getD t.val false = true by decide +kernel) ⟨i,b⟩ other bit
    · have len : x.length = 9 := by decide
      rw [List.getD_eq_default _ _ (by omega)] at bit
      contradiction
  have px : C.eval x = true := by dsimp only [x]; rw [hr] <;> decide
  have ny : C.eval y = false := by dsimp only [y]; rw [hr] <;> decide
  have pz : C.eval z = true := by dsimp only [z]; rw [hr] <;> decide
  obtain ⟨D,md,cost,eval⟩ := contractProjection (n:=9) (m:=8) (j:=3) hm (by decide)
    (reducedPin S) routes (x:=x) (y:=y) (by decide) (by decide) cmp px ny (z:=z) (by decide) (by decide) pz
  refine ⟨D,md,by omega,?_⟩
  intro u v
  have lenA : (oneEach (embed u) v).length = 9 := by simp [oneEach]
  have lenB : (oneEach u v).length = 8 := by simp [oneEach]
  have agree (i : Nat) (hi : i < 9) : (oneEach (embed u) v).getD i false =
      (oneEach u v).getD (reducedPin S i) false := by
    by_cases h : i = 3
    · subst i
      rw [noPin]
      change false = (oneEach u v).getD S false
      exact (List.getD_eq_default _ _ (by dsimp [S]; omega)).symm
    · simpa [reducedPin,h] using transport u v ⟨i,hi⟩ h
  rw [eval _ _ lenA lenB (noPin u v) agree,hr]
  exact sameLabels u v
end PEqualNP.Outside.L_meta_64067.Step1


namespace PEqualNP.Outside.L_meta_64067.Minor

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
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

theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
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

theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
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

theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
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

abbrev W := BitVec 120

def ops (x y : W) : List W := [x &&& y, x ||| y]

def sep (x : W) : BitVec 60 := ((x >>> 60) &&& ~~~x).setWidth 60

def cuts (ws : List W) : BitVec 60 := ws.foldr (fun w v => sep w ||| v) 0

def goal : W := (-1 : BitVec 60) ++ (0 : BitVec 60)

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

def rawInputs : List W :=
  [(BitVec.ofNat 120 ((0x3f * 2^64 + 0xf01c0701c0701c07) : Nat)), (BitVec.ofNat 120 ((0x3ffffc0 * 2^64 + 0x60180601806018) : Nat)), (BitVec.ofNat 120 ((0x3ffffc000000 * 2^64 + 0x180601806018060) : Nat)), (BitVec.ofNat 120 ((0xffc00000000000 * 2^64 + 0xe0380e0380e0380) : Nat)), (BitVec.ofNat 120 ((0xffc00ffc0 * 2^64 + 0x204812048120481) : Nat)), (BitVec.ofNat 120 ((0x3ff003f * 2^64 + 0xf481204812048120) : Nat)), (BitVec.ofNat 120 ((0x3ff000000000 * 2^64 + 0x82a0a82a0a82a0a) : Nat)), (BitVec.ofNat 120 ((0xffc00000000000 * 2^64 + 0x150541505415054) : Nat))]

def inputs : List W := rawInputs

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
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

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 60) (w : W) : Prop :=
  w.getLsbD (60 + i.val) = true ∧ w.getLsbD i.val = false

theorem ops_differs (i : Fin 60) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  rcases hz with rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] <;>
    cases a.getLsbD (60 + i.val) <;> cases a.getLsbD i.val <;>
    cases b.getLsbD (60 + i.val) <;> cases b.getLsbD i.val <;> simp

theorem goal_differs : ∀ i : Fin 60, differs i goal := by
  unfold differs
  decide

theorem cuts_spec (ws : List W) (i : Fin 60) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have hi : i.val < 120 := by omega
    simp [sep, i.isLt, differs, hi, Nat.add_comm]

theorem cuts_full {k : ℕ} {ws : List W} (h : live basicOps goal k ws.toFinset) :
    cuts ws = -1 := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (goal_differs ⟨j, hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 60)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp [basicOps, ops, BitVec.and_comm, BitVec.or_comm]

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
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
  z == 0 || z == BitVec.allOnes 120 || w.any (fun u => z == u ||
    w.any (fun v => z == (u &&& v) || z == (u ||| v)))

private def bit (k : Fin 120) (z : W) : Bool := z[k.val]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 120) :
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
    · exact ⟨BitVec.allOnes 120, by simp [possible], by simp [step, GateOp.eval, bit]; decide⟩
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

def represents (available : Finset W) (w : List W) : Prop :=
  ∀ u ∈ w, u = 0 ∨ u = BitVec.allOnes 120 ∨ u ∈ available

theorem classify {available : Finset W} {ws : List W} (hw : represents available ws)
    {z : W} (hz : possible ws z) :
    z = 0 ∨ z = BitVec.allOnes 120 ∨ z ∈ available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ z ∈ basicOps a b := by
  have lift {t : W} (h : t = 0 ∨ t = BitVec.allOnes 120 ∨ t ∈ available) :
      t = 0 ∨ t = BitVec.allOnes 120 ∨ t ∈ available ∨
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
    · exact False.elim ((by decide : goal ≠ (0 : W)) hz)
    · rcases hw _ hm with h | h | h
      · exact False.elim ((by decide : goal ≠ (0 : W)) h)
      · exact False.elim ((by decide : goal ≠ BitVec.allOnes 120) h)
      · exact h
  | cons g gs ih =>
    obtain ⟨z, hz, hstep⟩ := gate_table w w (fun _ h => h) g (hg g (by simp))
    have fn := ih (fun g' h => hg g' (by simp [h])) (w ++ [z])
    have he' : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
      intro k; simpa only [List.foldl_cons, hstep] using he k
    have appendOK (h : z = 0 ∨ z = BitVec.allOnes 120 ∨ z ∈ av) : represents av (w ++ [z]) := by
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

def dispatch (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  (ops a b).any fun w =>
    let v := sep w ||| base
    ((v == -1) && next extra (w :: r)) ||
    ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
                       ((v ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
    ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r))

def optimized : ℕ → ℕ → List W → Bool
  | 0, _, ws => ws == [goal]
  | k + 1, extra, ws => ws == [goal] ||
    (pairs ws).any (fun (a, b, r) => dispatch extra (optimized k) a b r)

theorem dispatch_complete {k extra : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → List W → Bool)
    (hz : z ∈ basicOps a b) (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) (z :: kept) = true) :
    dispatch extra next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

theorem optimized_complete (n : ℕ) (ws : List W) (extra : ℕ) (hn : ws.Nodup)
    (room : extra + ws.length = n + 1) (h : live basicOps goal n ws.toFinset) :
    optimized n extra ws = true := by
  induction n generalizing ws extra with
  | zero => simp [optimized, singleton_list hn h]
  | succ k ih =>
    rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · simp [optimized, singleton_list hn done]
    · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      have go {a b : W} (perm : ws.Perm (a :: b :: r))
          (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
          dispatch extra (optimized k) a b r = true := by
        obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
        have hznew : z ∉ kept := by
          intro hu
          apply hout
          rw [hset]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
        have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
        have hl : live basicOps goal k (z :: kept).toFinset := by
          simpa [hfin] using tail
        have hc := live_card hl
        rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
        have len := perm.length_eq
        simp only [List.length_cons] at len
        apply dispatch_complete (k := k) (extra := extra) (optimized k) hop hk (by omega) (by omega) (cuts_full hl)
        apply ih _ _ hnd _ hl
        simp; omega
      simp only [optimized, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def A : Fin 4 → Fin 4 → Bool := fun (u : Fin 4) (v : Fin 4) => (34098 : ℕ).testBit (4 * u.val + v.val)

def posL : List (Fin 4 × Fin 4) :=
  [(0, 1), (1, 0), (1, 1), (2, 0), (2, 2), (3, 3)]

def negL : List (Fin 4 × Fin 4) :=
  [(0, 0), (0, 2), (0, 3), (1, 2), (1, 3), (2, 1), (2, 3), (3, 0), (3, 1), (3, 2)]

def samp (k : Fin 120) : Fin 4 × Fin 4 :=
  if k.val < 60 then negL.getD (k.val % 10) (0, 0) else posL.getD ((k.val - 60) / 10) (0, 0)

theorem input_rows : ∀ k : Fin 120,
    rawInputs.map (bit k) = PEqualNP.Represents.oneEach (samp k).1 (samp k).2 := by
  decide +kernel

theorem goal_rows : ∀ k : Fin 120, bit k goal = A (samp k).1 (samp k).2 := by
  decide +kernel

theorem rows_eval (C : Circuit) (hr : PEqualNP.Represents.Represents A C) (k : Fin 120) :
    (C.gates.foldl step (rawInputs.map (bit k))).getD C.output false = bit k goal := by
  rw [input_rows k, goal_rows k]
  exact hr (samp k).1 (samp k).2

theorem initial_rep : represents inputs.toFinset rawInputs := by
  intro u hu
  exact .inr (.inr (List.mem_toFinset.mpr hu))

theorem get_build (C : Circuit) (hg : Monotone2 C) (hr : PEqualNP.Represents.Represents A C) :
    build basicOps goal C.gates.length inputs.toFinset :=
  compile C.gates C.output hg rawInputs inputs.toFinset initial_rep (rows_eval C hr)

theorem extend_live {m n : ℕ} {s : Finset W} (le : m ≤ n) (h : live basicOps goal m s) :
    live basicOps goal n s := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem inputs_nodup : inputs.Nodup := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem all_front : inputs.sublists.all
    (fun l => decide (9 < l.length) || !(optimized 8 (9 - l.length) l)) = true := by
  decide +kernel

theorem no_small (C : Circuit) (hm : Monotone2 C) (hs : C.size ≤ 8)
    (hr : PEqualNP.Represents.Represents A C) : False := by
  obtain ⟨S, hsub, hl⟩ := compress (get_build C hm hr)
  have hl3 : live basicOps goal 8 S := extend_live hs hl
  let l := inputs.filter (fun w => decide (w ∈ S))
  have hlS : l.toFinset = S := by
    ext v
    simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨List.mem_toFinset.mp (hsub h), h⟩
  have hnd : l.Nodup := inputs_nodup.filter _
  have hcard := live_card hl3
  rw [← hlS, List.toFinset_card_of_nodup hnd] at hcard
  have hsearch := optimized_complete 8 l (9 - l.length) hnd (by omega) (hlS ▸ hl3)
  have hmem : l ∈ inputs.sublists := List.mem_sublists.mpr List.filter_sublist
  have hrow := List.all_eq_true.mp all_front l hmem
  have h4 : decide (9 < l.length) = false := by simp; omega
  rw [h4, hsearch] at hrow
  exact Bool.noConfusion hrow

theorem result : ¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 4) => (34098 : ℕ).testBit (4 * u.val + v.val)) 8) := by
  rintro ⟨C, hm, hs, hr⟩
  exact no_small C hm hs hr

end PEqualNP.Outside.L_meta_64067.Minor

theorem PEqualNP.Outside.L_meta_64067 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17310950 (5 * i.val + j.val)) C) := by
  rintro ⟨C, hm, _, hs, hr⟩
  exact PEqualNP.Outside.L_meta_64067.Minor.result (PEqualNP.Outside.L_meta_64067.Step1.drop 8 (PEqualNP.Outside.L_meta_64067.Step0.drop 9 (show PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 5) (v : Fin 5) => (17310950 : ℕ).testBit (5 * u.val + v.val)) 10 from ⟨C, hm, hs, hr⟩)))
