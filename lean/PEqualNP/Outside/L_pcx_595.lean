import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_595

open PEqualNP.CircuitLowerBounds

def stp (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def gv (g : Gate) (w : List Bool) : Bool := g.op.eval (g.inputs.map fun i => w.getD i false)

lemma gd_app_l (l l' : List Bool) (i : ℕ) (h : i < l.length) :
    (l ++ l').getD i false = l.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

lemma gd_app_r (l l' : List Bool) (i : ℕ) :
    (l ++ l').getD (l.length + i) false = l'.getD i false := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega)]
  simp

lemma gd_ofFn {n : ℕ} (a : Fin n → Bool) (i : ℕ) (h : i < n) :
    (List.ofFn a).getD i false = a ⟨i, h⟩ := by
  simp [List.getD_eq_getElem?_getD, h]

lemma run_len (gs : List Gate) : ∀ W : List Bool, (gs.foldl stp W).length = W.length + gs.length := by
  induction gs with
  | nil => intro W; simp
  | cons g gs ih => intro W; simp only [List.foldl_cons]; rw [ih]; simp [stp]; omega

lemma run_keep (gs : List Gate) : ∀ (W : List Bool) (i : ℕ), i < W.length →
    (gs.foldl stp W).getD i false = W.getD i false := by
  induction gs with
  | nil => intro W i _; simp
  | cons g gs ih =>
    intro W i h
    simp only [List.foldl_cons]
    rw [ih _ i (by simp [stp]; omega)]
    exact gd_app_l _ _ _ h

lemma stp_new (W : List Bool) (g : Gate) : (stp W g).getD W.length false = gv g W := by
  have := gd_app_r W [gv g W] 0
  simp [stp, gv]

def RB : ℕ → List Gate → Prop
  | _, [] => True
  | b, g :: gs => (∀ i ∈ g.inputs, i < b) ∧ RB (b + 1) gs

lemma RB_iff (gs : List Gate) : ∀ b : ℕ, RB b gs ↔
    ∀ j < gs.length, ∀ i ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, i < b + j := by
  induction gs with
  | nil => intro b; simp [RB]
  | cons g gs ih =>
    intro b
    simp only [RB, ih]
    constructor
    · rintro ⟨h0, h1⟩ j hj i hi
      rcases j with _ | j
      · simpa using h0 i (by simpa using hi)
      · have := h1 j (by simpa using hj) i (by simpa using hi); omega
    · intro h
      refine ⟨fun i hi => by simpa using h 0 (by simp) i (by simpa using hi), ?_⟩
      intro j hj i hi
      have := h (j + 1) (by simpa using hj) i (by simpa using hi); omega

lemma RB_app (l1 l2 : List Gate) : ∀ b, RB b (l1 ++ l2) ↔ RB b l1 ∧ RB (b + l1.length) l2 := by
  induction l1 with
  | nil => intro b; simp [RB]
  | cons g gs ih =>
    intro b
    simp only [List.cons_append, RB, ih, List.length_cons]
    rw [show b + (gs.length + 1) = b + 1 + gs.length by omega]; tauto

lemma RB_mono (gs : List Gate) : ∀ b b', b ≤ b' → RB b gs → RB b' gs := by
  induction gs with
  | nil => intro b b' _ _; trivial
  | cons g gs ih =>
    intro b b' hb ⟨h0, h1⟩
    exact ⟨fun i hi => lt_of_lt_of_le (h0 i hi) hb, ih _ _ (by omega) h1⟩

lemma RB_get (gs : List Gate) (b : ℕ) (h : RB b gs) (j : ℕ) (hj : j < gs.length) :
    ∀ i ∈ gs[j].inputs, i < b + j := by
  have := (RB_iff gs b).1 h j hj
  simpa [List.getD_eq_getElem?_getD, hj] using this

lemma run_gate (gs : List Gate) : ∀ (W : List Bool), RB W.length gs →
    ∀ j (hj : j < gs.length), (gs.foldl stp W).getD (W.length + j) false = gv gs[j] (gs.foldl stp W) := by
  induction gs with
  | nil => intro W _ j hj; simp at hj
  | cons g gs ih =>
    intro W hrb j hj
    obtain ⟨h0, h1⟩ := hrb
    simp only [List.foldl_cons]
    rcases j with _ | j
    · have hl : W.length < (stp W g).length := by simp [stp]
      rw [Nat.add_zero, run_keep gs _ _ hl, stp_new]
      simp only [List.getElem_cons_zero, gv]
      congr 1
      apply List.map_congr_left
      intro i hi
      rw [run_keep gs _ _ (by simp [stp]; have := h0 i hi; omega), stp, gd_app_l _ _ _ (h0 i hi)]
    · have hl : (stp W g).length = W.length + 1 := by simp [stp]
      have := ih (stp W g) (by rw [hl]; exact h1) j (by simpa using hj)
      rw [hl] at this
      rw [show W.length + (j + 1) = W.length + 1 + j by omega, this]
      simp

lemma readsBack_iff (n : ℕ) (C : Circuit) :
    PEqualNP.MetaComplexity.NestedCover.ReadsBack n C ↔ RB n C.gates := by
  rw [RB_iff]; rfl

lemma wires_gate (C : Circuit) (x : List Bool) (h : RB x.length C.gates) (j : ℕ)
    (hj : j < C.gates.length) :
    (C.wires x).getD (x.length + j) false = gv C.gates[j] (C.wires x) :=
  run_gate C.gates x h j hj

lemma wires_in (C : Circuit) (x : List Bool) (i : ℕ) (h : i < x.length) :
    (C.wires x).getD i false = x.getD i false := run_keep C.gates x i h

lemma wires_len (C : Circuit) (x : List Bool) : (C.wires x).length = x.length + C.gates.length :=
  run_len C.gates x

lemma gen (V : ℕ → Bool) (σ : ℕ → ℕ) : ∀ (gs : List Gate) (K : ℕ) (W : List Bool),
    (∀ i < K, σ i < W.length ∧ W.getD (σ i) false = V i) →
    (∀ j, σ (K + j) = W.length + j) →
    (∀ j (hj : j < gs.length) (W' : List Bool), W'.length = W.length + j →
      (∀ i < K + j, σ i < W'.length ∧ W'.getD (σ i) false = V i) → gv gs[j] W' = V (K + j)) →
    ∀ i < K + gs.length, σ i < (gs.foldl stp W).length ∧ (gs.foldl stp W).getD (σ i) false = V i := by
  intro gs
  induction gs with
  | nil => intro K W hb _ _ i hi; simpa using hb i (by simpa using hi)
  | cons g gs ih =>
    intro K W hb hs hg
    simp only [List.foldl_cons, List.length_cons]
    have hl : (stp W g).length = W.length + 1 := by simp [stp]
    have hb' : ∀ i < K + 1, σ i < (stp W g).length ∧ (stp W g).getD (σ i) false = V i := by
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
      · obtain ⟨h1, h2⟩ := hb i hi
        refine ⟨by omega, ?_⟩
        rw [stp, gd_app_l _ _ _ h1, h2]
      · subst hi
        have := hs 0
        simp only [Nat.add_zero] at this
        rw [this, hl, stp_new]
        refine ⟨by omega, ?_⟩
        have := hg 0 (by simp) W (by simp) (fun i hi => hb i (by omega))
        simpa using this
    have := ih (K + 1) (stp W g) hb' (fun j => by rw [hl, show K + 1 + j = K + (j + 1) by omega, hs]; omega)
      (fun j hj W' hW' hag => by
        have := hg (j + 1) (by simp; omega) W' (by rw [hW', hl]; omega)
          (fun i hi => hag i (by omega))
        simpa [show K + (j + 1) = K + 1 + j by omega] using this)
    intro i hi
    exact this i (by omega)


lemma wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl stp x := rfl

def cp (g : Gate) : Bool := (g.inputs.length == 2) && xor (xor (g.op.eval [false,false])
  (g.op.eval [false,true])) (xor (g.op.eval [true,false]) (g.op.eval [true,true]))

def cost (C : Circuit) : ℕ := C.gates.countP cp

def legal (n : ℕ) (C : Circuit) : Prop :=
  RB n C.gates ∧ C.output < n + C.size ∧ ∀ g ∈ C.gates, g.inputs.length ≤ 2

def fits (n : ℕ) (D : (Fin n → Bool) → Prop) (f : (Fin n → Bool) → Bool) (s : ℕ) : Prop :=
  ∃ C : Circuit, legal n C ∧ cost C ≤ s ∧ ∀ x, D x → C.eval (List.ofFn x) = f x

def kc (b : Bool) : Gate := ⟨if b then GateOp.and else GateOp.or, []⟩

def un (φ : Bool → Bool) (r : ℕ) : Gate :=
  if φ false = φ true then kc (φ false) else if φ false then ⟨GateOp.not, [r]⟩ else ⟨GateOp.and, [r]⟩

def xg (r s : ℕ) : Gate := ⟨GateOp.mod 2, [r, s]⟩

def rmap (σ : ℕ → ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map σ⟩

lemma gv_kc (b : Bool) (W : List Bool) : gv (kc b) W = b := by
  cases b <;> rfl

lemma gv_un (φ : Bool → Bool) (r : ℕ) (W : List Bool) : gv (un φ r) W = φ (W.getD r false) := by
  unfold un
  generalize hx : W.getD r false = x
  split_ifs with h1 h2
  · rw [gv_kc]; cases x <;> simp [h1]
  · simp only [gv, List.map_cons, List.map_nil, GateOp.eval, List.headD_cons, hx]
    cases x <;> cases h3 : φ true <;> simp_all
  · simp only [gv, List.map_cons, List.map_nil, GateOp.eval, hx]
    cases x <;> cases h3 : φ true <;> simp_all

lemma gv_xg (r s : ℕ) (W : List Bool) : gv (xg r s) W = !(xor (W.getD r false) (W.getD s false)) := by
  simp only [gv, xg, List.map_cons, List.map_nil, GateOp.eval]
  cases W.getD r false <;> cases W.getD s false <;> decide

lemma cp_kc (b : Bool) : cp (kc b) = false := by cases b <;> rfl
lemma cp_un (φ : Bool → Bool) (r : ℕ) : cp (un φ r) = false := by
  unfold un; split_ifs
  · exact cp_kc _
  all_goals simp [cp]
lemma cp_xg (r s : ℕ) : cp (xg r s) = false := by simp [cp, xg, GateOp.eval]
lemma cp_rmap (σ : ℕ → ℕ) (g : Gate) : cp (rmap σ g) = cp g := by simp [cp, rmap]
lemma len_un (φ : Bool → Bool) (r : ℕ) : (un φ r).inputs.length ≤ 2 := by
  unfold un; split_ifs <;> simp [kc]
lemma in_un (φ : Bool → Bool) (r : ℕ) : ∀ i ∈ (un φ r).inputs, i = r := by
  unfold un; split_ifs <;> simp [kc]

lemma runfix (gs : List Gate) : ∀ W : List Bool, (∀ g ∈ gs, ∀ i ∈ g.inputs, i < W.length) →
    gs.foldl stp W = W ++ gs.map (fun g => gv g W) := by
  induction gs with
  | nil => intro W _; simp
  | cons g gs ih =>
    intro W h
    simp only [List.foldl_cons, List.map_cons]
    rw [ih (stp W g) (fun g' hg' i hi => by
      have := h g' (List.mem_cons_of_mem _ hg') i hi; simp [stp]; omega)]
    simp only [stp, List.append_assoc, List.cons_append, List.nil_append]
    congr 2
    apply List.map_congr_left
    intro g' hg'
    simp only [gv]
    congr 1
    apply List.map_congr_left
    intro i hi
    exact gd_app_l _ _ _ (h g' (List.mem_cons_of_mem _ hg') i hi)

lemma RB_fix (gs : List Gate) (b : ℕ) (h : ∀ g ∈ gs, ∀ i ∈ g.inputs, i < b) : RB b gs := by
  induction gs generalizing b with
  | nil => trivial
  | cons g gs ih =>
    exact ⟨h g (by simp), ih (b + 1) (fun g' hg' i hi => by
      have := h g' (List.mem_cons_of_mem _ hg') i hi; omega)⟩

lemma RB_rmap (σ : ℕ → ℕ) (gs : List Gate) : ∀ K b, RB K gs → (∀ i < K, σ i < b) →
    (∀ j, σ (K + j) = b + j) → RB b (gs.map (rmap σ)) := by
  induction gs with
  | nil => intros; trivial
  | cons g gs ih =>
    intro K b ⟨h0, h1⟩ hl hs
    refine ⟨?_, ih (K + 1) (b + 1) h1 ?_ ?_⟩
    · intro i hi
      simp only [rmap, List.mem_map] at hi
      obtain ⟨i', hi', rfl⟩ := hi
      exact hl i' (h0 i' hi')
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
      · have := hl i hi; omega
      · subst hi; have := hs 0; simp at this; omega
    · intro j; rw [show K + 1 + j = K + (j + 1) by omega, hs]; omega

lemma copy (V : ℕ → Bool) (σ : ℕ → ℕ) (gs : List Gate) (K : ℕ) (W : List Bool)
    (hb : ∀ i < K, σ i < W.length ∧ W.getD (σ i) false = V i)
    (hs : ∀ j, σ (K + j) = W.length + j) (hrb : RB K gs)
    (hv : ∀ j (hj : j < gs.length), V (K + j) = gs[j].op.eval (gs[j].inputs.map V)) :
    ∀ i < K + gs.length, σ i < ((gs.map (rmap σ)).foldl stp W).length ∧
      ((gs.map (rmap σ)).foldl stp W).getD (σ i) false = V i := by
  have := gen V σ (gs.map (rmap σ)) K W hb hs ?_
  · simpa using this
  intro j hj W' _ hag
  simp only [List.getElem_map, gv, rmap, List.map_map]
  rw [hv j (by simpa using hj)]
  congr 1
  apply List.map_congr_left
  intro i hi
  exact (hag i (RB_get gs K hrb j _ i hi)).2

lemma seg_ok (C : Circuit) (x : List Bool) (A gs B : List Gate) (hC : C.gates = A ++ gs ++ B)
    (h : RB x.length C.gates) : RB (x.length + A.length) gs ∧
    ∀ j (hj : j < gs.length), (C.wires x).getD (x.length + A.length + j) false =
      gs[j].op.eval (gs[j].inputs.map fun i => (C.wires x).getD i false) := by
  have h' := h
  rw [hC, RB_app, RB_app] at h'
  refine ⟨h'.1.2, ?_⟩
  intro j hj
  have hj' : A.length + j < C.gates.length := by rw [hC]; simp; omega
  rw [add_assoc, wires_gate C x h _ hj', gv]
  have : C.gates[A.length + j] = gs[j] := by
    simp only [hC]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
    simp
  rw [this]


lemma cost_app (l1 l2 : List Gate) (o : ℕ) :
    cost ⟨l1 ++ l2, o⟩ = l1.countP cp + l2.countP cp := List.countP_append ..

lemma countP_rmap (σ : ℕ → ℕ) (l : List Gate) : (l.map (rmap σ)).countP cp = l.countP cp := by
  rw [List.countP_map]; congr 1; funext g; simp [cp_rmap]

lemma comb (n m : ℕ) (C1 C2 : Circuit) (D : (Fin n → Bool) → Prop) (f : (Fin n → Bool) → Bool)
    (P : List Bool → Bool → Prop) (hP : ∀ v b, P v b → v.length = m)
    (h1 : legal n C1) (h1s : ∀ x, D x → C1.eval (List.ofFn x) = f x)
    (h2 : legal m C2) (h2s : ∀ v b, P v b → C2.eval v = b) :
    ∃ C, legal (n + m) C ∧ cost C = cost C1 + cost C2 ∧
      ∀ x, D x → ∀ v b, P v b → C.eval (List.ofFn x ++ v) = xor (f x) b := by
  obtain ⟨r1, o1, l1⟩ := h1
  obtain ⟨r2, o2, l2⟩ := h2
  set N1 := C1.gates.length
  set N2 := C2.gates.length
  let τ1 : ℕ → ℕ := fun i => if i < n then i else i + m
  let τ2 : ℕ → ℕ := fun i => if i < m then n + i else i + n + N1
  let L1 := C1.gates.map (rmap τ1)
  let L2 := C2.gates.map (rmap τ2)
  let L3 : List Gate := [xg (τ1 C1.output) (τ2 C2.output), ⟨GateOp.not, [n + m + N1 + N2]⟩]
  have hs1 : C1.size = N1 := rfl
  have hs2 : C2.size = N2 := rfl
  have o1' : C1.output < n + N1 := o1
  have o2' : C2.output < m + N2 := o2
  have t1 : τ1 C1.output < n + m + N1 := by simp only [τ1]; split_ifs <;> omega
  have t2 : τ2 C2.output < n + m + N1 + N2 := by simp only [τ2]; split_ifs <;> omega
  refine ⟨⟨L1 ++ L2 ++ L3, n + m + N1 + N2 + 1⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [RB_app]
    refine ⟨⟨RB_rmap τ1 _ n _ r1 (fun i hi => by simp [τ1, hi]; omega)
      (fun j => by simp [τ1]; omega), ?_⟩, ?_⟩
    · refine RB_rmap τ2 _ m _ r2 (fun i hi => by simp [τ2, hi]; omega) (fun j => ?_)
      simp [τ2, L1, N1]; omega
    · refine ⟨?_, ?_, trivial⟩
      · intro i hi
        simp only [L3, xg, List.mem_cons, List.mem_nil_iff, or_false] at hi
        simp only [L1, L2, List.length_append, List.length_map]
        rcases hi with rfl | rfl <;> omega
      · intro i hi
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
        simp only [L1, L2, List.length_append, List.length_map]
        omega
  · simp [Circuit.size, L1, L2, L3]; omega
  · intro g hg
    simp only [List.mem_append, L1, L2, L3, List.mem_map, List.mem_cons, List.mem_nil_iff,
      or_false] at hg
    rcases hg with (⟨g', hg', rfl⟩ | ⟨g', hg', rfl⟩) | rfl | rfl
    · simpa [rmap] using l1 g' hg'
    · simpa [rmap] using l2 g' hg'
    · simp [xg]
    · simp
  · rw [cost_app, List.countP_append, countP_rmap, countP_rmap]
    simp only [L3, List.countP_cons, List.countP_nil, cp_xg, cost]; simp [cp]
  · intro x hx v b hv
    have hvl := hP v b hv
    set W0 := List.ofFn x ++ v with hW0
    have hW0l : W0.length = n + m := by simp [W0, hvl]
    rw [Circuit.eval, wires_eq]
    simp only [List.foldl_append]
    set W1 := L1.foldl stp W0 with hW1
    set W2 := L2.foldl stp W1 with hW2
    have hW1l : W1.length = n + m + N1 := by simp [W1, run_len, hW0l, L1, N1]
    have hW2l : W2.length = n + m + N1 + N2 := by simp [W2, run_len, hW1l, L2, N2]
    have c1 := copy (fun i => (C1.wires (List.ofFn x)).getD i false) τ1 C1.gates n W0
      (fun i hi => by
        refine ⟨by simp [τ1, hi]; omega, ?_⟩
        simp only [τ1, hi, ite_true]
        rw [hW0, gd_app_l _ _ _ (by simpa using hi), wires_in _ _ _ (by simpa using hi)])
      (fun j => by simp [τ1, hW0l]; omega) (by simpa using r1)
      (fun j hj => by
        have := (seg_ok C1 (List.ofFn x) [] C1.gates [] (by simp) (by simpa using r1)).2 j hj
        simpa using this)
    have c2 := copy (fun i => (C2.wires v).getD i false) τ2 C2.gates m W1
      (fun i hi => by
        refine ⟨by simp [τ2, hi, hW1l]; omega, ?_⟩
        simp only [τ2, hi, ite_true]
        rw [hW1, run_keep _ _ _ (by omega), hW0,
          show n + i = (List.ofFn x).length + i by simp, gd_app_r, wires_in _ _ _ (by omega)])
      (fun j => by simp [τ2, hW1l]; omega) r2
      (fun j hj => by
        have := (seg_ok C2 v [] C2.gates [] (by simp) (by rw [hvl]; exact r2)).2 j hj
        simpa [hvl] using this)
    have e1 := c1 C1.output (by simpa using o1')
    have e2 := c2 C2.output (by simpa [hvl] using o2')
    simp only [List.foldl_cons, List.foldl_nil, L3]
    have hidx : n + m + N1 + N2 + 1 = (stp W2 (xg (τ1 C1.output) (τ2 C2.output))).length := by
      simp [stp, hW2l]
    rw [hidx, stp_new]
    simp only [gv, List.map_cons, List.map_nil, GateOp.eval, List.headD_cons]
    rw [show n + m + N1 + N2 = W2.length by omega, stp_new, gv_xg]
    rw [hW2, run_keep _ _ _ e1.1, e1.2, e2.2]
    simp only [Circuit.eval] at h1s h2s
    rw [h1s x hx, h2s v b hv]
    simp


def XX (C : Circuit) {n : ℕ} (a : Fin n → Bool) (v : List Bool) (i : ℕ) : Bool :=
  (C.wires (List.ofFn a ++ v)).getD i false

lemma un_x (φ : Bool → Bool) (x y : Bool) :
    xor (φ x) (φ y) = (xor x y && xor (φ false) (φ true)) := by
  cases x <;> cases y <;> cases h0 : φ false <;> cases h1 : φ true <;> simp

lemma bin_x (ψ : Bool → Bool → Bool)
    (h : xor (xor (ψ false false) (ψ false true)) (xor (ψ true false) (ψ true true)) = false)
    (x y x' y' : Bool) : xor (ψ x y) (ψ x' y') =
      xor (xor x x' && xor (ψ false false) (ψ true false))
        (xor y y' && xor (ψ false false) (ψ false true)) := by
  cases x <;> cases y <;> cases x' <;> cases y' <;>
  (revert h; generalize ψ false false = A; generalize ψ false true = B;
   generalize ψ true false = E; generalize ψ true true = G; revert A B E G; decide)

lemma XX_gate (C : Circuit) {n m : ℕ} (hrb : RB (n + m) C.gates) (a : Fin n → Bool) (v : List Bool)
    (hv : v.length = m) (j : ℕ) (hj : j < C.gates.length) :
    XX C a v (n + m + j) = C.gates[j].op.eval (C.gates[j].inputs.map (XX C a v)) := by
  have hl : (List.ofFn a ++ v).length = n + m := by simp [hv]
  have := wires_gate C (List.ofFn a ++ v) (by rw [hl]; exact hrb) j hj
  rw [hl] at this
  exact this

lemma XX_in_l (C : Circuit) {n : ℕ} (a : Fin n → Bool) (v : List Bool) (i : ℕ) (hi : i < n) :
    XX C a v i = a ⟨i, hi⟩ := by
  unfold XX
  rw [wires_in _ _ _ (by simp; omega), gd_app_l _ _ _ (by simpa using hi), gd_ofFn _ _ hi]

lemma XX_in_r (C : Circuit) {n : ℕ} (a : Fin n → Bool) (v : List Bool) (i : ℕ)
    (hi : i < v.length) : XX C a v (n + i) = v.getD i false := by
  unfold XX
  rw [wires_in _ _ _ (by simp; omega)]
  have := gd_app_r (List.ofFn a) v i
  simpa using this

lemma sep_lem (n m : ℕ) (C : Circuit) (D : (Fin n → Bool) → Prop) (P : List Bool → Bool → Prop)
    (hP : ∀ v b, P v b → v.length = m) (hrb : RB (n + m) C.gates)
    (hfan : ∀ g ∈ C.gates, g.inputs.length ≤ 2) (k : ℕ) (hkN : k ≤ C.gates.length)
    (hk : ∀ j (hj : j < C.gates.length), j < k → cp C.gates[j] = true → ∀ w ∈ C.gates[j].inputs,
      ∀ v b, P v b → ∀ a a', D a → D a' → XX C a v w = XX C a' v w) :
    ∀ i < n + m + k, ∀ a a' v v' b b', D a → D a' → P v b → P v' b' →
      xor (XX C a v i) (XX C a' v i) = xor (XX C a v' i) (XX C a' v' i) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi a a' v v' b b' ha ha' hv hv'
  have hvl := hP v b hv
  have hvl' := hP v' b' hv'
  by_cases hin : i < n + m
  · by_cases h1 : i < n
    · rw [XX_in_l C a v i h1, XX_in_l C a' v i h1, XX_in_l C a v' i h1, XX_in_l C a' v' i h1]
    · obtain ⟨r, rfl⟩ : ∃ r, i = n + r := ⟨i - n, by omega⟩
      rw [XX_in_r C a v r (by omega), XX_in_r C a' v r (by omega), XX_in_r C a v' r (by omega),
        XX_in_r C a' v' r (by omega)]
      simp
  · obtain ⟨j, rfl⟩ : ∃ j, i = n + m + j := ⟨i - (n + m), by omega⟩
    have hj : j < C.gates.length := by omega
    rw [XX_gate C hrb a v hvl j hj, XX_gate C hrb a' v hvl j hj, XX_gate C hrb a v' hvl' j hj,
      XX_gate C hrb a' v' hvl' j hj]
    have hrd := RB_get C.gates (n + m) hrb j hj
    have hf2 := hfan _ (List.getElem_mem hj)
    have hcpv := hk j hj (by omega)
    generalize hg : C.gates[j] = g at hrd hf2 hcpv
    obtain ⟨op, ins⟩ := g
    simp only at hrd hf2 hcpv ⊢
    rcases ins with _ | ⟨p, _ | ⟨q, _ | ⟨r, rest⟩⟩⟩
    · simp
    · simp only [List.map_cons, List.map_nil]
      have e := un_x (fun x => op.eval [x])
      rw [e (XX C a v p), e (XX C a v' p)]
      rw [ih p (by have := hrd p (by simp); omega) (by have := hrd p (by simp); omega)
        a a' v v' b b' ha ha' hv hv']
    · simp only [List.map_cons, List.map_nil]
      by_cases hc : cp ⟨op, [p, q]⟩ = true
      · have e1 := hcpv hc
        rw [e1 p (by simp) v b hv a a' ha ha', e1 q (by simp) v b hv a a' ha ha',
          e1 p (by simp) v' b' hv' a a' ha ha', e1 q (by simp) v' b' hv' a a' ha ha']
        simp
      · have h4 : xor (xor (op.eval [false, false]) (op.eval [false, true]))
            (xor (op.eval [true, false]) (op.eval [true, true])) = false := by
          simpa [cp] using hc
        have hp := hrd p (by simp)
        have hq := hrd q (by simp)
        have e := bin_x (fun x y => op.eval [x, y]) h4
        rw [e (XX C a v p) (XX C a v q), e (XX C a v' p) (XX C a v' q)]
        rw [ih p (by omega) (by omega) a a' v v' b b' ha ha' hv hv',
          ih q (by omega) (by omega) a a' v v' b b' ha ha' hv hv']
    · simp at hf2

lemma RB_sub (F : Gate → Gate) (gs : List Gate) : ∀ b, RB b gs →
    (∀ g ∈ gs, ∀ i ∈ (F g).inputs, i ∈ g.inputs) → RB b (gs.map F) := by
  induction gs with
  | nil => intros; trivial
  | cons g gs ih =>
    intro b ⟨h0, h1⟩ hF
    exact ⟨fun i hi => h0 i (hF g (by simp) i hi),
      ih (b + 1) h1 (fun g' hg' => hF g' (List.mem_cons_of_mem _ hg'))⟩

lemma caseA (n m : ℕ) (C : Circuit) (D : (Fin n → Bool) → Prop) (f : (Fin n → Bool) → Bool)
    (P : List Bool → Bool → Prop) (hP : ∀ v b, P v b → v.length = m) (hne : ∃ v b, P v b)
    (hDne : ∃ a, D a) (hC : legal (n + m) C)
    (hspec : ∀ x, D x → ∀ v b, P v b → C.eval (List.ofFn x ++ v) = xor (f x) b)
    (hnone : ∀ j (hj : j < C.gates.length), cp C.gates[j] = true → ∀ w ∈ C.gates[j].inputs,
      ∀ v b, P v b → ∀ a a', D a → D a' → XX C a v w = XX C a' v w) :
    fits n D f 0 := by
  obtain ⟨hrb, hout, hfan⟩ := hC
  obtain ⟨v0, b0, hv0⟩ := hne
  obtain ⟨a0, ha0⟩ := hDne
  have hvl := hP v0 b0 hv0
  let rk : Gate → Gate := fun g =>
    if cp g = true then kc (gv g (C.wires (List.ofFn a0 ++ v0))) else g
  have rk_in : ∀ g, ∀ i ∈ (rk g).inputs, i ∈ g.inputs := by
    intro g i hi; simp only [rk] at hi; split_ifs at hi
    · simp [kc] at hi
    · exact hi
  have rk_cp : ∀ g, cp (rk g) = false := by
    intro g; simp only [rk]; split_ifs with h
    · exact cp_kc _
    · simpa using h
  let L1 := v0.map kc
  let L2 := C.gates.map rk
  let L3 := [un (fun z => xor z b0) C.output]
  have hout' : C.output < n + m + C.gates.length := hout
  refine ⟨⟨L1 ++ L2 ++ L3, n + m + C.gates.length⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [RB_app, RB_app]
    refine ⟨⟨RB_fix _ _ (fun g hg i hi => by
      simp only [L1, List.mem_map] at hg; obtain ⟨b, _, rfl⟩ := hg; simp [kc] at hi), ?_⟩, ?_⟩
    · simp only [L1, List.length_map, hvl]
      exact RB_sub rk _ _ hrb (fun g _ => rk_in g)
    · apply RB_fix
      intro g hg i hi
      simp only [L3, List.mem_cons, List.mem_nil_iff, or_false] at hg
      subst hg
      have := in_un _ _ i hi
      simp only [L1, L2, List.length_append, List.length_map, hvl]; omega
  · simp [Circuit.size, L1, L2, L3]; omega
  · intro g hg
    simp only [List.mem_append, L1, L2, L3, List.mem_map, List.mem_cons, List.mem_nil_iff,
      or_false] at hg
    rcases hg with (⟨b, _, rfl⟩ | ⟨g', hg', rfl⟩) | rfl
    · simp [kc]
    · simp only [rk]; split_ifs
      · simp [kc]
      · exact hfan g' hg'
    · exact len_un _ _
  · simp only [cost, List.countP_append, nonpos_iff_eq_zero, Nat.add_eq_zero_iff,
      List.countP_eq_zero]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro g hg; simp only [L1, List.mem_map] at hg; obtain ⟨b, _, rfl⟩ := hg; simp [cp_kc]
    · intro g hg; simp only [L2, List.mem_map] at hg; obtain ⟨g', _, rfl⟩ := hg; simp [rk_cp]
    · intro g hg; simp only [L3, List.mem_cons, List.mem_nil_iff, or_false] at hg; subst hg
      simp [cp_un]
  · intro x hx
    rw [Circuit.eval, wires_eq]
    simp only [List.foldl_append]
    have hW1 : L1.foldl stp (List.ofFn x) = List.ofFn x ++ v0 := by
      rw [runfix _ _ (fun g hg i hi => by
        simp only [L1, List.mem_map] at hg; obtain ⟨b, _, rfl⟩ := hg; simp [kc] at hi)]
      simp [L1, Function.comp_def, gv_kc]
    rw [hW1]
    set W2 := L2.foldl stp (List.ofFn x ++ v0) with hW2
    have hW1l : (List.ofFn x ++ v0).length = n + m := by simp [hvl]
    have G := gen (XX C x v0) id L2 (n + m) (List.ofFn x ++ v0)
      (fun i hi => ⟨by simp [hW1l, hi], by simp only [id, XX]; rw [wires_in _ _ _ (by omega)]⟩)
      (fun j => by simp [hW1l])
      (fun j hj W' _ hag => by
        have hj' : j < C.gates.length := by simpa [L2] using hj
        simp only [L2, List.getElem_map]
        rw [XX_gate C hrb x v0 hvl j hj']
        have hrd := RB_get C.gates (n + m) hrb j hj'
        simp only [rk]
        split_ifs with hc
        · rw [gv_kc]
          simp only [gv]
          congr 1
          apply List.map_congr_left
          intro w hw
          exact hnone j hj' hc w hw v0 b0 hv0 a0 x ha0 hx
        · simp only [gv]
          congr 1
          apply List.map_congr_left
          intro w hw
          exact (hag w (hrd w hw)).2)
    have hW2l : W2.length = n + m + C.gates.length := by simp [W2, run_len, hW1l, L2]
    have e := (G C.output (by simpa [L2] using hout')).2
    simp only [id] at e
    simp only [L3, List.foldl_cons, List.foldl_nil]
    rw [← hW2l, stp_new, gv_un, e]
    have := hspec x hx v0 b0 hv0
    rw [Circuit.eval] at this
    simp only [XX]
    rw [this]
    simp

lemma segXX (C : Circuit) {n m : ℕ} (hrb : RB (n + m) C.gates) (a : Fin n → Bool) (v : List Bool)
    (hv : v.length = m) (A gs B : List Gate) (hC : C.gates = A ++ gs ++ B) :
    RB (n + m + A.length) gs ∧ ∀ j (hj : j < gs.length),
      XX C a v (n + m + A.length + j) = gs[j].op.eval (gs[j].inputs.map (XX C a v)) := by
  have hl : (List.ofFn a ++ v).length = n + m := by simp [hv]
  have := seg_ok C (List.ofFn a ++ v) A gs B hC (by rw [hl]; exact hrb)
  rw [hl] at this
  exact this

lemma caseB (n m : ℕ) (C : Circuit) (D : (Fin n → Bool) → Prop) (f : (Fin n → Bool) → Bool)
    (P : List Bool → Bool → Prop) (hP : ∀ v b, P v b → v.length = m)
    (hC : legal (n + m) C)
    (hspec : ∀ x, D x → ∀ v b, P v b → C.eval (List.ofFn x ++ v) = xor (f x) b)
    (k : ℕ) (hkN : k < C.gates.length) (hcpk : cp C.gates[k] = true) (w : ℕ)
    (hw : w ∈ C.gates[k].inputs) (v0 : List Bool) (b0 : Bool) (hv0 : P v0 b0)
    (a a' : Fin n → Bool) (ha : D a) (ha' : D a') (hvar : XX C a v0 w ≠ XX C a' v0 w)
    (hsep : ∀ i < n + m + k, ∀ a a' v v' b b', D a → D a' → P v b → P v' b' →
      xor (XX C a v i) (XX C a' v i) = xor (XX C a v' i) (XX C a' v' i)) :
    ∃ C', legal m C' ∧ cost C' + 1 ≤ cost C ∧ ∀ v b, P v b → C'.eval v = b := by
  obtain ⟨hrb, hout, hfan⟩ := hC
  have hout' : C.output < n + m + C.gates.length := hout
  have hrdk := RB_get C.gates (n + m) hrb k hkN
  have hlen2 : C.gates[k].inputs.length = 2 := by
    have := hcpk; simp only [cp, Bool.and_eq_true, beq_iff_eq] at this; exact this.1
  obtain ⟨p, q, hpq⟩ : ∃ p q, C.gates[k].inputs = [p, q] := by
    rcases h : C.gates[k].inputs with _ | ⟨p, _ | ⟨q, _ | ⟨r, rest⟩⟩⟩ <;> simp [h] at hlen2
    exact ⟨p, q, rfl⟩
  have hp : p < n + m + k := hrdk p (by simp [hpq])
  have hq : q < n + m + k := hrdk q (by simp [hpq])
  have hwlt : w < n + m + k := hrdk w hw
  have hwpq : w = p ∨ w = q := by simpa [hpq] using hw
  have F1 : ∀ v b, P v b → ∀ i < n + m + k,
      XX C a' v i = xor (XX C a v i) (xor (XX C a v0 i) (XX C a' v0 i)) := by
    intro v b hv i hi
    have := hsep i hi a a' v v0 b b0 ha ha' hv hv0
    rw [← this]; cases XX C a v i <;> cases XX C a' v i <;> rfl
  have cw : xor (XX C a v0 w) (XX C a' v0 w) = true := by
    revert hvar; cases XX C a v0 w <;> cases XX C a' v0 w <;> simp
  let c : ℕ → Bool := fun j => xor (XX C a v0 (n + m + j)) (XX C a' v0 (n + m + j))
  let σ1 : ℕ → ℕ := fun i => if i < n then m + i else if i < n + m then i - n else i
  let zi := σ1 w
  let zb := m + n + k
  let σ2 : ℕ → ℕ := fun i => if i < n then m + n + k + 1 + i else if i < n + m then i - n else
    if i < n + m + k then (if c (i - n - m) = true then m + 2 * n + k + 1 + (i - n - m)
      else m + n + (i - n - m)) else i - (n + m + k) + (m + 2 * n + 2 * k + 1)
  have hzi : zi < m + n + k := by simp only [zi, σ1]; split_ifs <;> omega
  have hσ2a : ∀ i < n + m + k, σ2 i < m + 2 * n + 2 * k + 1 := by
    intro i hi; simp only [σ2]; split_ifs <;> omega
  have hσ2b : ∀ j, σ2 (n + m + k + j) = m + 2 * n + 2 * k + 1 + j := by
    intro j; simp only [σ2]; split_ifs <;> omega
  have hσ2c : ∀ i < n + m + C.gates.length, σ2 i < m + 2 * n + k + C.gates.length + 1 := by
    intro i hi; simp only [σ2]; split_ifs <;> omega
  set op := C.gates[k].op with hop
  let L1 := (List.ofFn a).map kc
  let L2 := (C.gates.take k).map (rmap σ1)
  let L3 := un not zi :: List.ofFn (fun i : Fin n => un (fun z => if z then a' i else a i) zi)
  let L4 := List.ofFn (fun j : Fin k => xg (m + n + j) zb)
  let g5 := if p = w then un (fun x => op.eval [false, x]) (σ2 q)
    else un (fun x => op.eval [x, false]) (σ2 p)
  let L6 := (C.gates.drop (k + 1)).map (rmap σ2)
  let g7 := if xor (f a) (f a') = true then xg (σ2 C.output) (if f a = true then zi else zb)
    else un (fun x => xor x (f a)) (σ2 C.output)
  have hL1 : L1.length = n := by simp [L1]
  have hL2 : L2.length = k := by simp [L2]; omega
  have hL3 : L3.length = n + 1 := by simp [L3]
  have hL4 : L4.length = k := by simp [L4]
  have hL6 : L6.length = C.gates.length - (k + 1) := by simp [L6]
  have hsplit1 : C.gates = [] ++ C.gates.take k ++ C.gates.drop k := by simp
  have hsplit2 : C.gates = C.gates.take (k + 1) ++ C.gates.drop (k + 1) ++ [] := by simp
  have htk1 : (C.gates.take (k + 1)).length = k + 1 := by simp; omega
  refine ⟨⟨L1 ++ L2 ++ L3 ++ L4 ++ (g5 :: L6) ++ [g7], m + 2 * n + k + C.gates.length + 1⟩,
    ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [RB_app, List.length_append, hL1, hL2, hL3, hL4, List.length_cons, hL6]
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ⟨?_, ?_⟩⟩, ⟨?_, trivial⟩⟩
    · exact RB_fix _ _ (fun g hg i hi => by
        simp only [L1, List.mem_map] at hg; obtain ⟨b, _, rfl⟩ := hg; simp [kc] at hi)
    · refine RB_rmap σ1 _ (n + m) (m + n) ?_ (fun i hi => by simp only [σ1]; split_ifs <;> omega)
        (fun j => by simp only [σ1]; split_ifs <;> omega)
      have := ((RB_app _ _ _).1 (hsplit1 ▸ hrb)).1
      simpa using this
    · apply RB_fix
      intro g hg i hi
      simp only [L3, List.mem_cons, List.mem_ofFn] at hg
      rcases hg with rfl | ⟨j, rfl⟩
      · have := in_un _ _ i hi; omega
      · have := in_un _ _ i hi; omega
    · apply RB_fix
      intro g hg i hi
      simp only [L4, List.mem_ofFn] at hg
      obtain ⟨j, rfl⟩ := hg
      simp only [xg, List.mem_cons, List.mem_nil_iff, or_false] at hi
      rcases hi with rfl | rfl <;> omega
    · intro i hi
      simp only [g5] at hi
      split_ifs at hi
      · have := in_un _ _ i hi; subst this; have := hσ2a q hq; omega
      · have := in_un _ _ i hi; subst this; have := hσ2a p hp; omega
    · refine RB_rmap σ2 _ (n + m + (k + 1)) _ ?_ (fun i hi => ?_) (fun j => ?_)
      · have := (segXX C hrb a v0 (hP v0 b0 hv0) _ _ _ hsplit2).1
        rw [htk1] at this; exact this
      · rcases Nat.lt_succ_iff_lt_or_eq.1 (show i < n + m + k + 1 by omega) with hi | hi
        · have := hσ2a i hi; omega
        · subst hi; have := hσ2b 0; rw [Nat.add_zero] at this; omega
      · have := hσ2b (j + 1); rw [show n + m + (k + 1) + j = n + m + k + (j + 1) by omega, this]
        omega
    · intro i hi
      simp only [g7] at hi
      split_ifs at hi
      · simp only [xg, List.mem_cons, List.mem_nil_iff, or_false] at hi
        rcases hi with rfl | rfl
        · have := hσ2c _ hout'; omega
        · omega
      · simp only [xg, List.mem_cons, List.mem_nil_iff, or_false] at hi
        rcases hi with rfl | rfl
        · have := hσ2c _ hout'; omega
        · omega
      · have := in_un _ _ i hi; subst this; have := hσ2c _ hout'; omega
  · simp only [Circuit.size, List.length_append, hL1, hL2, hL3, hL4, List.length_cons, hL6,
      List.length_singleton]
    omega
  · intro g hg
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with ((((hg | hg) | hg) | hg) | (rfl | hg)) | rfl
    · simp only [L1, List.mem_map] at hg; obtain ⟨b, _, rfl⟩ := hg; simp [kc]
    · simp only [L2, List.mem_map] at hg; obtain ⟨g', hg', rfl⟩ := hg
      simpa [rmap] using hfan g' (List.mem_of_mem_take hg')
    · simp only [L3, List.mem_cons, List.mem_ofFn] at hg
      rcases hg with rfl | ⟨j, rfl⟩ <;> exact len_un _ _
    · simp only [L4, List.mem_ofFn] at hg; obtain ⟨j, rfl⟩ := hg; simp [xg]
    · simp only [g5]; split_ifs <;> exact len_un _ _
    · simp only [L6, List.mem_map] at hg; obtain ⟨g', hg', rfl⟩ := hg
      simpa [rmap] using hfan g' (List.mem_of_mem_drop hg')
    · simp only [g7]; split_ifs
      · simp [xg]
      · simp [xg]
      · exact len_un _ _
  · have hc0 : cost C = (C.gates.take k).countP cp + 1 + (C.gates.drop (k + 1)).countP cp := by
      unfold cost
      conv_lhs => rw [← List.take_append_drop k C.gates]
      rw [List.countP_append, List.drop_eq_getElem_cons hkN, List.countP_cons, hcpk]
      simp; omega
    rw [hc0]
    simp only [cost, List.countP_append, List.countP_cons, List.countP_nil]
    have z1 : L1.countP cp = 0 := List.countP_eq_zero.2 (fun g hg => by
      simp only [L1, List.mem_map] at hg; obtain ⟨b, _, rfl⟩ := hg; simp [cp_kc])
    have z3 : L3.countP cp = 0 := List.countP_eq_zero.2 (fun g hg => by
      simp only [L3, List.mem_cons, List.mem_ofFn] at hg
      rcases hg with rfl | ⟨j, rfl⟩ <;> simp [cp_un])
    have z4 : L4.countP cp = 0 := List.countP_eq_zero.2 (fun g hg => by
      simp only [L4, List.mem_ofFn] at hg; obtain ⟨j, rfl⟩ := hg; simp [cp_xg])
    have z5 : cp g5 = false := by simp only [g5]; split_ifs <;> exact cp_un _ _
    have z7 : cp g7 = false := by
      simp only [g7]; split_ifs
      · exact cp_xg _ _
      · exact cp_xg _ _
      · exact cp_un _ _
    rw [z1, z3, z4, z5, z7, countP_rmap, countP_rmap]
    simp
  · intro v b hv
    have hvl := hP v b hv
    obtain ⟨z, hz⟩ : ∃ z, XX C a v w = z := ⟨_, rfl⟩
    obtain ⟨u, hu⟩ : ∃ u : Fin n → Bool, u = if z then a' else a := ⟨_, rfl⟩
    have hDu : D u := by rw [hu]; split_ifs <;> assumption
    have hui : ∀ i, u i = if z then a' i else a i := by intro i; rw [hu]; split_ifs <;> rfl
    have Ff : ∀ i < n + m + k,
        XX C u v i = xor (XX C a v i) (xor (XX C a v0 i) (XX C a' v0 i) && z) := by
      intro i hi
      rw [hu]
      cases z
      · simp
      · simp only [ite_true, Bool.and_true]; exact F1 v b hv i hi
    have Fw : XX C u v w = false := by
      rw [Ff w hwlt, cw, hz]; cases z <;> rfl
    rw [Circuit.eval, wires_eq]
    simp only [List.foldl_append]
    have hW1 : L1.foldl stp v = v ++ List.ofFn a := by
      rw [runfix _ _ (fun g hg i hi => by
        simp only [L1, List.mem_map] at hg; obtain ⟨b, _, rfl⟩ := hg; simp [kc] at hi)]
      simp [L1, Function.comp_def, gv_kc]
    rw [hW1]
    have hW1l : (v ++ List.ofFn a).length = m + n := by simp [hvl]
    have R2 := copy (XX C a v) σ1 (C.gates.take k) (n + m) (v ++ List.ofFn a)
      (fun i hi => by
        by_cases h1 : i < n
        · simp only [σ1, h1, ite_true]
          refine ⟨by omega, ?_⟩
          rw [XX_in_l C a v i h1, show m + i = v.length + i by omega, gd_app_r, gd_ofFn _ _ h1]
        · simp only [σ1, h1, ite_false, show i < n + m from hi, ite_true]
          refine ⟨by omega, ?_⟩
          obtain ⟨r, rfl⟩ : ∃ r, i = n + r := ⟨i - n, by omega⟩
          rw [show n + r - n = r by omega, gd_app_l _ _ _ (by omega), XX_in_r C a v r (by omega)])
      (fun j => by simp only [σ1, hW1l]; split_ifs <;> omega)
      (by have := (segXX C hrb a v hvl _ _ _ hsplit1).1; simpa using this)
      (fun j hj => by have := (segXX C hrb a v hvl _ _ _ hsplit1).2 j hj; simpa using this)
    simp only [List.length_take, show min k C.gates.length = k by omega] at R2
    set W2 := L2.foldl stp (v ++ List.ofFn a) with hW2
    have hW2l : W2.length = m + n + k := by simp [W2, run_len, hW1l, hL2]
    have hz2 : W2.getD zi false = z := by rw [(R2 w hwlt).2, hz]
    have hW3 : L3.foldl stp W2 = W2 ++ ((!z) :: List.ofFn u) := by
      rw [runfix _ _ (fun g hg i hi => by
        simp only [L3, List.mem_cons, List.mem_ofFn] at hg
        rcases hg with rfl | ⟨j, rfl⟩ <;> (have := in_un _ _ i hi; omega))]
      simp only [L3, List.map_cons, List.map_ofFn, gv_un, hz2]
      congr 2
      rw [List.ofFn_inj]; funext i; simp only [Function.comp_apply, hui]; rw [gv_un, hz2]
    rw [hW3]
    set W3 := W2 ++ ((!z) :: List.ofFn u) with hW3d
    have hW3l : W3.length = m + n + k + (n + 1) := by simp [W3, hW2l]
    have hW4 : L4.foldl stp W3 =
        W3 ++ List.ofFn (fun j : Fin k => xor (XX C a v (n + m + j)) z) := by
      rw [runfix _ _ (fun g hg i hi => by
        simp only [L4, List.mem_ofFn] at hg; obtain ⟨j, rfl⟩ := hg
        simp only [xg, List.mem_cons, List.mem_nil_iff, or_false] at hi
        rcases hi with rfl | rfl <;> omega)]
      simp only [L4, List.map_ofFn]
      congr 1
      rw [List.ofFn_inj]
      funext j
      simp only [Function.comp_apply, gv_xg]
      have e1 : W3.getD (m + n + j) false = XX C a v (n + m + j) := by
        rw [hW3d, gd_app_l _ _ _ (by omega)]
        have := (R2 (n + m + j) (by omega)).2
        simp only [σ1, show ¬ (n + m + (j : ℕ) < n) by omega, show ¬ (n + m + (j : ℕ) < n + m) by omega,
          ite_false] at this
        rw [show m + n + (j : ℕ) = n + m + j by omega, this]
      have e2 : W3.getD zb false = !z := by
        rw [hW3d, show zb = W2.length + 0 by omega, gd_app_r]; rfl
      rw [e1, e2]; cases XX C a v (n + m + j) <;> cases z <;> rfl
    rw [hW4]
    set W4 := W3 ++ List.ofFn (fun j : Fin k => xor (XX C a v (n + m + j)) z) with hW4d
    have hW4l : W4.length = m + 2 * n + 2 * k + 1 := by simp [W4, hW3l]; omega
    have Acc1 : ∀ i < m + n + k, W4.getD i false = W2.getD i false := by
      intro i hi; rw [hW4d, gd_app_l _ _ _ (by omega), hW3d, gd_app_l _ _ _ (by omega)]
    have Acc2 : W4.getD zb false = !z := by
      rw [hW4d, gd_app_l _ _ _ (by omega), hW3d, show zb = W2.length + 0 by omega, gd_app_r]; rfl
    have Acc3 : ∀ i (hi : i < n), W4.getD (m + n + k + 1 + i) false = u ⟨i, hi⟩ := by
      intro i hi
      rw [hW4d, gd_app_l _ _ _ (by omega), hW3d, show m + n + k + 1 + i = W2.length + (i + 1) by omega,
        gd_app_r]
      simp [List.getD_eq_getElem?_getD, hi]
    have Acc4 : ∀ j (hj : j < k), W4.getD (m + 2 * n + k + 1 + j) false =
        xor (XX C a v (n + m + j)) z := by
      intro j hj
      rw [hW4d, show m + 2 * n + k + 1 + j = W3.length + j by omega, gd_app_r]
      simp [List.getD_eq_getElem?_getD, hj]
    have Acc5 : ∀ i < m, W2.getD i false = v.getD i false := by
      intro i hi; rw [hW2, run_keep _ _ _ (by omega), gd_app_l _ _ _ (by omega)]
    have G := gen (XX C u v) σ2 (g5 :: L6) (n + m + k) W4
      (fun i hi => by
        refine ⟨by have := hσ2a i hi; rw [hW4l]; omega, ?_⟩
        by_cases h1 : i < n
        · simp only [σ2, h1, ite_true]
          rw [Acc3 i h1, XX_in_l C u v i h1]
        by_cases h2 : i < n + m
        · simp only [σ2, h1, h2, ite_true, ite_false]
          obtain ⟨r, rfl⟩ : ∃ r, i = n + r := ⟨i - n, by omega⟩
          rw [show n + r - n = r by omega, Acc1 _ (by omega), Acc5 _ (by omega),
            XX_in_r C u v r (by omega)]
        · obtain ⟨j, rfl⟩ : ∃ j, i = n + m + j := ⟨i - (n + m), by omega⟩
          have hj : j < k := by omega
          simp only [σ2, h1, h2, hi, ite_true, ite_false, show n + m + j - n - m = j by omega]
          rw [Ff _ hi]
          have hcj : c j = xor (XX C a v0 (n + m + j)) (XX C a' v0 (n + m + j)) := rfl
          split_ifs with hc
          · rw [Acc4 j hj, ← hcj, hc]; simp
          · have hc' : c j = false := by simpa using hc
            rw [Acc1 _ (by omega), ← hcj, hc']
            have := (R2 (n + m + j) (by omega)).2
            simp only [σ1, show ¬ (n + m + j < n) by omega, show ¬ (n + m + j < n + m) by omega,
              ite_false] at this
            rw [show m + n + j = n + m + j by omega, this]; simp)
      (fun j => by rw [hσ2b, hW4l])
      (fun j hj W' hW' hag => by
        rcases j with _ | j
        · simp only [List.getElem_cons_zero, Nat.add_zero]
          rw [XX_gate C hrb u v hvl k hkN, hpq]
          simp only [List.map_cons, List.map_nil]
          simp only [g5]
          split_ifs with hpw
          · rw [gv_un, (hag q hq).2, hpw, Fw]
          · have hqw : w = q := by rcases hwpq with h | h; exact absurd h.symm hpw; exact h
            rw [gv_un, (hag p hp).2, ← hqw, Fw]
        · simp only [List.getElem_cons_succ, L6, List.getElem_map, gv, rmap, List.map_map]
          have hj' : j < (C.gates.drop (k + 1)).length := by simpa [L6] using hj
          have S := segXX C hrb u v hvl _ _ _ hsplit2
          rw [htk1] at S
          rw [show n + m + k + (j + 1) = n + m + (k + 1) + j by omega, S.2 j hj']
          congr 1
          apply List.map_congr_left
          intro i hi
          exact (hag i (by have := RB_get _ _ S.1 j hj' i hi; omega)).2)
    set W6 := (g5 :: L6).foldl stp W4 with hW6
    have hW6l : W6.length = m + 2 * n + k + C.gates.length + 1 := by
      rw [hW6, run_len, hW4l, List.length_cons, hL6]; omega
    have eo := (G C.output (by simp only [List.length_cons, hL6]; omega)).2
    have ezi : W6.getD zi false = z := by
      rw [hW6, run_keep _ _ _ (by omega), Acc1 _ hzi, hz2]
    have ezb : W6.getD zb false = !z := by
      rw [hW6, run_keep _ _ _ (by omega), Acc2]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [← hW6l, stp_new]
    have hout2 := hspec u hDu v b hv
    rw [Circuit.eval] at hout2
    have eo' : W6.getD (σ2 C.output) false = xor (f u) b := by rw [eo]; exact hout2
    have hfu : f u = if z then f a' else f a := by rw [hu]; split_ifs <;> rfl
    simp only [g7]
    split_ifs with he hfa
    · rw [gv_xg, eo', ezi, hfu]
      revert he hfa; cases z <;> cases f a <;> cases f a' <;> cases b <;> decide
    · rw [gv_xg, eo', ezb, hfu]
      revert he hfa; cases z <;> cases f a <;> cases f a' <;> cases b <;> decide
    · rw [gv_un, eo', hfu]
      revert he; cases z <;> cases f a <;> cases f a' <;> cases b <;> decide

lemma beq_cl (inst : DecidableEq ℕ) (a b : ℕ) :
    @BEq.beq ℕ (@instBEqOfDecidableEq ℕ inst) a b =
      @BEq.beq ℕ (@instBEqOfDecidableEq ℕ instDecidableEqNat) a b := by
  congr; exact Subsingleton.elim _ _

lemma foldl_xor (l : List Bool) : ∀ a c : Bool, l.foldl xor (xor a c) = xor (l.foldl xor a) c := by
  induction l with
  | nil => intros; rfl
  | cons x l ih =>
    intro a c
    simp only [List.foldl_cons]
    rw [← ih]; congr 1; cases a <;> cases c <;> cases x <;> rfl

lemma len_flat (n : ℕ) : ∀ (t : ℕ) (x : Fin t → Fin n → Bool),
    ((List.ofFn fun i => List.ofFn (x i)).flatten).length = t * n := by
  intro t
  induction t with
  | zero => intro x; simp
  | succ t ih =>
    intro x
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, ih]
    simp; ring

lemma flat_succ (n t : ℕ) (x : Fin (t + 1) → Fin n → Bool) :
    (List.ofFn fun i => List.ofFn (x i)).flatten =
      List.ofFn (x 0) ++ (List.ofFn fun i : Fin t => List.ofFn (x i.succ)).flatten := by
  rw [List.ofFn_succ, List.flatten_cons]

lemma fold_succ (n t : ℕ) (f : Fin (t + 1) → (Fin n → Bool) → Bool) (x : Fin (t + 1) → Fin n → Bool)
    (a : Bool) : (List.ofFn fun i => f i (x i)).foldl xor a =
      xor (f 0 (x 0)) ((List.ofFn fun i : Fin t => f i.succ (x i.succ)).foldl xor a) := by
  rw [List.ofFn_succ, List.foldl_cons, show xor a (f 0 (x 0)) = xor a (f 0 (x 0)) from rfl,
    foldl_xor, Bool.xor_comm]

lemma nonempty_of (n : ℕ) (D : (Fin n → Bool) → Prop) (f : (Fin n → Bool) → Bool)
    (h : ¬ fits n D f 0) : ∃ x, D x := by
  by_contra hc
  push Not at hc
  apply h
  refine ⟨⟨[kc true], n⟩, ⟨⟨fun i hi => by simp [kc] at hi, trivial⟩, by simp [Circuit.size], ?_⟩,
    by simp [cost, cp_kc], fun x hx => absurd hx (hc x)⟩
  intro g hg; simp at hg; subst hg; simp [kc]

lemma elim (n m : ℕ) (C : Circuit) (D : (Fin n → Bool) → Prop) (f : (Fin n → Bool) → Bool)
    (P : List Bool → Bool → Prop) (hP : ∀ v b, P v b → v.length = m) (hne : ∃ v b, P v b)
    (hC : legal (n + m) C)
    (hspec : ∀ x, D x → ∀ v b, P v b → C.eval (List.ofFn x ++ v) = xor (f x) b)
    (hf : ¬ fits n D f 0) :
    ∃ C', legal m C' ∧ cost C' + 1 ≤ cost C ∧ ∀ v b, P v b → C'.eval v = b := by
  classical
  obtain ⟨hrb, hout, hfan⟩ := hC
  by_cases hQ : ∃ j, ∃ hj : j < C.gates.length, cp C.gates[j] = true ∧ ∃ w ∈ C.gates[j].inputs,
      ∃ v b, P v b ∧ ∃ a a', D a ∧ D a' ∧ XX C a v w ≠ XX C a' v w
  · obtain ⟨hkN, hcpk, w, hw, v0, b0, hv0, a, a', ha, ha', hvar⟩ := Nat.find_spec hQ
    have hsep := sep_lem n m C D P hP hrb hfan (Nat.find hQ) hkN.le
      (fun j hj hjk hcp w hw v b hv a a' ha ha' => by
        by_contra hne
        exact Nat.find_min hQ hjk ⟨hj, hcp, w, hw, v, b, hv, a, a', ha, ha', hne⟩)
    exact caseB n m C D f P hP ⟨hrb, hout, hfan⟩ hspec (Nat.find hQ) hkN hcpk w hw v0 b0 hv0
      a a' ha ha' hvar hsep
  · exfalso
    apply hf
    exact caseA n m C D f P hP hne (nonempty_of n D f hf) ⟨hrb, hout, hfan⟩ hspec
      (fun j hj hcp w hw v b hv a a' ha ha' => by
        by_contra hne
        exact hQ ⟨j, hj, hcp, w, hw, v, b, hv, a, a', ha, ha', hne⟩)

lemma fwd (n d : ℕ) (R : (Fin d → Bool) → Prop) (h : (Fin d → Bool) → Bool) (hR : ∃ y, R y) :
    ∀ (t : ℕ) (D : Fin t → (Fin n → Bool) → Prop) (f : Fin t → (Fin n → Bool) → Bool) (C : Circuit),
    (∀ i, ¬ fits n (D i) (f i) 0) → legal (t * n + d) C →
    (∀ (x : Fin t → Fin n → Bool) (y : Fin d → Bool), (∀ i, D i (x i)) → R y →
      C.eval ((List.ofFn (fun i => List.ofFn (x i))).flatten ++ List.ofFn y) =
        (List.ofFn (fun i => f i (x i))).foldl Bool.xor (h y)) →
    ∃ b, t + b ≤ cost C ∧ fits d R h b := by
  intro t
  induction t with
  | zero =>
    intro D f C _ hC hs
    refine ⟨cost C, by simp, C, by simpa using hC, le_rfl, fun y hy => ?_⟩
    have := hs (fun i => i.elim0) y (fun i => i.elim0) hy
    simpa using this
  | succ t ih =>
    intro D f C hf hC hs
    let P : List Bool → Bool → Prop := fun v b => ∃ (x : Fin t → Fin n → Bool) (y : Fin d → Bool),
      (∀ i, D i.succ (x i)) ∧ R y ∧ v = (List.ofFn fun i => List.ofFn (x i)).flatten ++ List.ofFn y ∧
      b = (List.ofFn (fun i => f i.succ (x i))).foldl Bool.xor (h y)
    have hne : ∃ v b, P v b := by
      obtain ⟨y, hy⟩ := hR
      choose x hx using fun i : Fin t => nonempty_of n (D i.succ) (f i.succ) (hf i.succ)
      exact ⟨_, _, x, y, hx, hy, rfl, rfl⟩
    obtain ⟨C', hC', hcost, hC's⟩ := elim n (t * n + d) C (D 0) (f 0) P
      (fun v b ⟨x, y, _, _, hv, _⟩ => by rw [hv, List.length_append, len_flat]; simp)
      hne (by rw [show n + (t * n + d) = (t + 1) * n + d by ring]; exact hC)
      (fun x0 hx0 v b ⟨x, y, hx, hy, hv, hb⟩ => by
        have := hs (Fin.cons x0 x) y (fun i => Fin.cases hx0 (fun i => hx i) i) hy
        rw [flat_succ, fold_succ] at this
        simp only [Fin.cons_zero, Fin.cons_succ] at this
        rw [hv, hb, ← List.append_assoc, this])
      (hf 0)
    obtain ⟨b, hb, hfit⟩ := ih (fun i => D i.succ) (fun i => f i.succ) C' (fun i => hf i.succ) hC'
      (fun x y hx hy => hC's _ _ ⟨x, y, hx, hy, rfl, rfl⟩)
    exact ⟨b, by omega, hfit⟩

lemma bwd (n d : ℕ) (R : (Fin d → Bool) → Prop) (h : (Fin d → Bool) → Bool) (b : ℕ)
    (hh : fits d R h b) :
    ∀ (t : ℕ) (D : Fin t → (Fin n → Bool) → Prop) (f : Fin t → (Fin n → Bool) → Bool),
    (∀ i, fits n (D i) (f i) 1) →
    ∃ C, legal (t * n + d) C ∧ cost C ≤ t + b ∧
    (∀ (x : Fin t → Fin n → Bool) (y : Fin d → Bool), (∀ i, D i (x i)) → R y →
      C.eval ((List.ofFn (fun i => List.ofFn (x i))).flatten ++ List.ofFn y) =
        (List.ofFn (fun i => f i (x i))).foldl Bool.xor (h y)) := by
  intro t
  induction t with
  | zero =>
    intro D f _
    obtain ⟨C, hC, hc, hs⟩ := hh
    exact ⟨C, by simpa using hC, by simpa using hc, fun x y _ hy => by simpa using hs y hy⟩
  | succ t ih =>
    intro D f hf
    obtain ⟨C2, hC2, hc2, hs2⟩ := ih (fun i => D i.succ) (fun i => f i.succ) (fun i => hf i.succ)
    obtain ⟨C1, hC1, hc1, hs1⟩ := hf 0
    let P : List Bool → Bool → Prop := fun v b => ∃ (x : Fin t → Fin n → Bool) (y : Fin d → Bool),
      (∀ i, D i.succ (x i)) ∧ R y ∧ v = (List.ofFn fun i => List.ofFn (x i)).flatten ++ List.ofFn y ∧
      b = (List.ofFn (fun i => f i.succ (x i))).foldl Bool.xor (h y)
    obtain ⟨C, hC, hc, hs⟩ := comb n (t * n + d) C1 C2 (D 0) (f 0) P
      (fun v b ⟨x, y, _, _, hv, _⟩ => by rw [hv, List.length_append, len_flat]; simp) hC1 hs1 hC2
      (fun v b ⟨x, y, hx, hy, hv, hb⟩ => by rw [hv, hb]; exact hs2 x y hx hy)
    refine ⟨C, by rw [show (t + 1) * n + d = n + (t * n + d) by ring]; exact hC, by omega, ?_⟩
    intro x y hx hy
    rw [flat_succ, fold_succ, List.append_assoc]
    exact hs (x 0) (hx 0) _ _ ⟨fun i => x i.succ, y, fun i => hx i.succ, hy, rfl, rfl⟩

end PEqualNP.Outside.L_pcx_595

theorem PEqualNP.Outside.L_pcx_595 : (letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
let Circ := PEqualNP.CircuitLowerBounds.Circuit
let legal := fun (n : ℕ) (C : Circ) =>
  PEqualNP.MetaComplexity.NestedCover.ReadsBack n C ∧ C.output < n + C.size ∧
    ∀ g ∈ C.gates, g.inputs.length ≤ 2
let cost := fun (C : Circ) => C.gates.countP (fun g =>
  (g.inputs.length == 2) && xor (xor (g.op.eval [false,false]) (g.op.eval [false,true]))
    (xor (g.op.eval [true,false]) (g.op.eval [true,true])))
let fits := fun (n : ℕ) (D : (Fin n → Bool) → Prop) (f : (Fin n → Bool) → Bool) (s : ℕ) =>
  ∃ C : Circ, legal n C ∧ cost C ≤ s ∧ ∀ x, D x → C.eval (List.ofFn x) = f x
∀ (t n d s : ℕ) (D : Fin t → (Fin n → Bool) → Prop) (f : Fin t → (Fin n → Bool) → Bool)
  (R : (Fin d → Bool) → Prop) (h : (Fin d → Bool) → Bool),
  (∃ y, R y) → (∀ i, fits n (D i) (f i) 1 ∧ ¬ fits n (D i) (f i) 0) →
  ((∃ C : Circ, legal (t*n+d) C ∧ cost C ≤ s ∧
    ∀ (x : Fin t → Fin n → Bool) (y : Fin d → Bool), (∀ i, D i (x i)) → R y →
      C.eval ((List.ofFn (fun i => List.ofFn (x i))).flatten ++ List.ofFn y) =
        (List.ofFn (fun i => f i (x i))).foldl Bool.xor (h y)) ↔
  ∃ b : ℕ, t+b ≤ s ∧ fits d R h b)) := by
  intro Circ legal cost fits t n d s D f R h hR hfit
  have hl : ∀ k C, legal k C ↔ PEqualNP.Outside.L_pcx_595.legal k C := by
    intro k C
    simp only [legal, PEqualNP.Outside.L_pcx_595.legal, PEqualNP.Outside.L_pcx_595.readsBack_iff]
  have hc : ∀ C, cost C = PEqualNP.Outside.L_pcx_595.cost C := by
    intro C
    simp only [cost, PEqualNP.Outside.L_pcx_595.cost]
    congr 1
    funext g
    simp only [PEqualNP.Outside.L_pcx_595.cp]
    congr 1
    exact PEqualNP.Outside.L_pcx_595.beq_cl _ _ _
  have hf : ∀ k D f s, fits k D f s ↔ PEqualNP.Outside.L_pcx_595.fits k D f s := by
    intro k D f s
    simp only [fits, PEqualNP.Outside.L_pcx_595.fits, hl, hc]
    exact Iff.rfl
  simp only [hl, hc, hf] at hfit ⊢
  constructor
  · rintro ⟨C, hC, hcs, hs⟩
    obtain ⟨b, hb, hfb⟩ := PEqualNP.Outside.L_pcx_595.fwd n d R h hR t D f C
      (fun i => (hfit i).2) hC hs
    exact ⟨b, by omega, hfb⟩
  · rintro ⟨b, hb, hfb⟩
    obtain ⟨C, hC, hcs, hs⟩ := PEqualNP.Outside.L_pcx_595.bwd n d R h b hfb t D f
      (fun i => (hfit i).1)
    exact ⟨C, hC, by omega, hs⟩
