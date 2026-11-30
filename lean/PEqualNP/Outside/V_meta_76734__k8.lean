import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_76734__k8

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

structure CDag (n m : ℕ) where
  op : Fin m → Fin 3
  s1 : Fin m → ℕ
  s2 : Fin m → ℕ
  hs1 : ∀ j : Fin m, s1 j < n + j.val
  hs2 : ∀ j : Fin m, s2 j < n + j.val
  hord : ∀ j : Fin m, (op j = 2 ∧ s1 j = s2 j) ∨ (op j ≠ 2 ∧ s1 j < s2 j)

theorem fin3_eq_one {o : Fin 3} (h0 : o ≠ 0) (h2 : o ≠ 2) : o = 1 := by
  have := o.isLt
  have : o.val ≠ 0 := fun h => h0 (Fin.ext h)
  have : o.val ≠ 2 := fun h => h2 (Fin.ext h)
  exact Fin.ext (by omega)

theorem fin3_exhaust {o : Fin 3} (h0 : o ≠ 0) (h1 : o ≠ 1) (h2 : o ≠ 2) : False :=
  h1 (fin3_eq_one h0 h2)

theorem bool_and_le_and {a₁ a₂ b₁ b₂ : Bool} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    (a₁ && b₁) ≤ (a₂ && b₂) := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp_all

theorem bool_or_le_or {a₁ a₂ b₁ b₂ : Bool} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    (a₁ || b₁) ≤ (a₂ || b₂) := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp_all

def gateApply (o : Fin 3) (a b : Bool) : Bool :=
  if o = 0 then a && b else if o = 1 then a || b else !a

def CDag.evalK {n m : ℕ} (D : CDag n m) (x : Fin n → Bool) : ℕ → (ℕ → Bool)
  | 0 => fun w => if h : w < n then x ⟨w, h⟩ else false
  | k + 1 =>
    let prev := D.evalK x k
    if hk : k < m then
      let j : Fin m := ⟨k, hk⟩
      let v := gateApply (D.op j) (prev (D.s1 j)) (prev (D.s2 j))
      fun w => if w = n + k then v else prev w
    else prev

def CDag.eval {n m : ℕ} (D : CDag n m) (x : Fin n → Bool) : Bool :=
  D.evalK x m (n + m - 1)

theorem CDag.evalK_ne {n m : ℕ} (D : CDag n m) (x : Fin n → Bool) {k w : ℕ} (h : w ≠ n + k) :
    D.evalK x (k + 1) w = D.evalK x k w := by
  simp only [CDag.evalK]; split_ifs <;> simp [h]

theorem CDag.evalK_ge {n m : ℕ} (D : CDag n m) (x : Fin n → Bool) {k₁ k₂ w : ℕ}
    (hw : w < n + k₁) (hk : k₁ ≤ k₂) : D.evalK x k₂ w = D.evalK x k₁ w := by
  induction hk with
  | refl => rfl
  | @step k hle ih =>
    have hle' : k₁ ≤ k := hle
    rw [CDag.evalK_ne D x (by omega), ih]

theorem CDag.evalK_in {n m : ℕ} (D : CDag n m) (x : Fin n → Bool) {k w : ℕ} (hw : w < n) :
    D.evalK x k w = x ⟨w, hw⟩ := by
  rw [CDag.evalK_ge D x (k₁ := 0) (by omega) (Nat.zero_le k)]
  simp [CDag.evalK, hw]

theorem CDag.evalK_gate {n m : ℕ} (D : CDag n m) (x : Fin n → Bool) (j : Fin m) :
    D.evalK x m (n + j.val) =
      gateApply (D.op j) (D.evalK x m (D.s1 j)) (D.evalK x m (D.s2 j)) := by
  have h1 := CDag.evalK_ge D x (k₁ := j.val + 1) (k₂ := m) (w := n + j.val) (by omega) (by omega)
  have h2 := CDag.evalK_ge D x (k₁ := j.val) (k₂ := m) (D.hs1 j) (by omega)
  have h3 := CDag.evalK_ge D x (k₁ := j.val) (k₂ := m) (D.hs2 j) (by omega)
  rw [h1, h2, h3]; simp [CDag.evalK, j.isLt]

def CDag.snoc {n m : ℕ} (D : CDag n m) (o : Fin 3) (a b : ℕ)
    (ha : a < n + m) (hb : b < n + m)
    (ho : (o = 2 ∧ a = b) ∨ (o ≠ 2 ∧ a < b)) : CDag n (m + 1) where
  op j := if h : j.val < m then D.op ⟨j.val, h⟩ else o
  s1 j := if h : j.val < m then D.s1 ⟨j.val, h⟩ else a
  s2 j := if h : j.val < m then D.s2 ⟨j.val, h⟩ else b
  hs1 j := by
    split_ifs with h
    · exact D.hs1 ⟨j.val, h⟩
    · have : j.val = m := by omega
      rw [this]; exact ha
  hs2 j := by
    split_ifs with h
    · exact D.hs2 ⟨j.val, h⟩
    · have : j.val = m := by omega
      rw [this]; exact hb
  hord j := by
    split_ifs with h
    · exact D.hord ⟨j.val, h⟩
    · exact ho

theorem CDag.evalK_snoc {n m : ℕ} (D : CDag n m) (o : Fin 3) (a b : ℕ)
    (ha : a < n + m) (hb : b < n + m) (ho : (o = 2 ∧ a = b) ∨ (o ≠ 2 ∧ a < b))
    (x : Fin n → Bool) : ∀ k ≤ m, ∀ w, (D.snoc o a b ha hb ho).evalK x k w = D.evalK x k w
  | 0, _, _ => rfl
  | k + 1, hk, w => by
    have ih := CDag.evalK_snoc D o a b ha hb ho x k (by omega)
    have hkm : k < m := by omega
    have h1 : (D.snoc o a b ha hb ho).op ⟨k, by omega⟩ = D.op ⟨k, hkm⟩ := by simp [CDag.snoc, hkm]
    have h2 : (D.snoc o a b ha hb ho).s1 ⟨k, by omega⟩ = D.s1 ⟨k, hkm⟩ := by simp [CDag.snoc, hkm]
    have h3 : (D.snoc o a b ha hb ho).s2 ⟨k, by omega⟩ = D.s2 ⟨k, hkm⟩ := by simp [CDag.snoc, hkm]
    simp only [CDag.evalK, show k < m + 1 by omega, hkm, dite_true, h1, h2, h3, ih]

def CDag.take {n m : ℕ} (D : CDag n m) (k : ℕ) (hk : k ≤ m) : CDag n k where
  op j := D.op ⟨j.val, by omega⟩
  s1 j := D.s1 ⟨j.val, by omega⟩
  s2 j := D.s2 ⟨j.val, by omega⟩
  hs1 j := D.hs1 ⟨j.val, by omega⟩
  hs2 j := D.hs2 ⟨j.val, by omega⟩
  hord j := D.hord ⟨j.val, by omega⟩

theorem CDag.evalK_take {n m : ℕ} (D : CDag n m) (k : ℕ) (hk : k ≤ m) (x : Fin n → Bool) :
    ∀ t ≤ k, ∀ w, (D.take k hk).evalK x t w = D.evalK x t w
  | 0, _, _ => rfl
  | t + 1, ht, w => by
    have ih := CDag.evalK_take D k hk x t (by omega)
    have htk : t < k := by omega
    have htm : t < m := by omega
    have h1 : (D.take k hk).op ⟨t, htk⟩ = D.op ⟨t, htm⟩ := rfl
    have h2 : (D.take k hk).s1 ⟨t, htk⟩ = D.s1 ⟨t, htm⟩ := rfl
    have h3 : (D.take k hk).s2 ⟨t, htk⟩ = D.s2 ⟨t, htm⟩ := rfl
    simp only [CDag.evalK, htk, htm, dite_true]
    rw [h1, h2, h3, ih, ih, ih]

def evalWireVal {n m : ℕ} (D : CDag n m) (x : Fin n → Bool) : Bool ⊕ ℕ → Bool
  | Sum.inl b => b
  | Sum.inr w => D.evalK x m w

def ValOk (n m : ℕ) : Bool ⊕ ℕ → Prop
  | Sum.inl _ => True
  | Sum.inr w => w < n + m

theorem valOk_mono {n m₁ m₂ : ℕ} (h : m₁ ≤ m₂) {v : Bool ⊕ ℕ} (hv : ValOk n m₁ v) : ValOk n m₂ v := by
  cases v with | inl _ => trivial | inr w => dsimp [ValOk] at *; omega

theorem evalWireVal_snoc {n m : ℕ} (D : CDag n m) (o : Fin 3) (a b : ℕ)
    (ha : a < n + m) (hb : b < n + m) (ho : (o = 2 ∧ a = b) ∨ (o ≠ 2 ∧ a < b))
    (x : Fin n → Bool) {v : Bool ⊕ ℕ} (hv : ValOk n m v) :
    evalWireVal (D.snoc o a b ha hb ho) x v = evalWireVal D x v := by
  cases v with
  | inl _ => rfl
  | inr w =>
    dsimp [evalWireVal, ValOk] at hv ⊢
    rw [CDag.evalK_ne _ x (by omega), CDag.evalK_snoc D o a b ha hb ho x m le_rfl]

theorem wires_fold_len (l : List Gate) : ∀ acc : List Bool,
    (l.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun idx => w.getD idx false)]) acc).length =
      acc.length + l.length := by
  induction l with
  | nil => intro acc; simp
  | cons hd tl ih => intro acc; simp only [List.foldl_cons, List.length_cons]; rw [ih, List.length_append, List.length_singleton]; omega

theorem foldl_append_step (gs : List Gate) (n : ℕ)
    (hgs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∃ (m : ℕ) (D : CDag n m) (env : List (Bool ⊕ ℕ)),
      m ≤ gs.length ∧ env.length = n + gs.length ∧ (∀ v ∈ env, ValOk n m v) ∧
      (∀ x : Fin n → Bool, ∀ i, evalWireVal D x (env.getD i (Sum.inl false)) =
        (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun idx => w.getD idx false)]) (List.ofFn x)).getD i false) := by
  induction gs using List.reverseRecOn with
  | nil =>
    refine ⟨0, ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩,
      (List.range n).map Sum.inr, le_rfl, by simp, ?_, ?_⟩
    · intro v hv; simp only [List.mem_map, List.mem_range] at hv; obtain ⟨i, hi, rfl⟩ := hv; simpa [ValOk] using hi
    · intro x i; simp only [List.foldl_nil]
      by_cases hi : i < n
      · have h1 : ((List.range n).map Sum.inr).getD i (Sum.inl false) = Sum.inr i := by simp [List.getD_eq_getElem?_getD, hi]
        rw [h1]; simp [evalWireVal, CDag.evalK, hi, List.getD_eq_getElem?_getD]
      · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]; rfl
  | append_singleton gs g ih =>
    have hgs0 : ∀ g' ∈ gs, g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2 :=
      fun g' hg' => hgs g' (List.mem_append_left _ hg')
    have hg := hgs g (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨m, D, env, hm, hlen, hok, hev⟩ := ih hgs0
    have step_fold : ∀ (x : Fin n → Bool) (i : ℕ),
        ((gs ++ [g]).foldl (fun w g' => w ++ [g'.op.eval (g'.inputs.map fun idx => w.getD idx false)]) (List.ofFn x)).getD i false =
        if i = n + gs.length then g.op.eval (g.inputs.map fun idx => evalWireVal D x (env.getD idx (Sum.inl false)))
        else evalWireVal D x (env.getD i (Sum.inl false)) := by
      intro x i; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      set W := gs.foldl (fun w g' => w ++ [g'.op.eval (g'.inputs.map fun idx => w.getD idx false)]) (List.ofFn x)
      have hWlen : W.length = n + gs.length := by rw [wires_fold_len, List.length_ofFn]
      have hmap : (g.inputs.map fun idx => W.getD idx false) = (g.inputs.map fun idx => evalWireVal D x (env.getD idx (Sum.inl false))) :=
        List.map_congr_left fun idx _ => (hev x idx).symm
      rw [hmap]; split_ifs with hi
      · subst hi; rw [← hWlen]; simp
      · by_cases hlt : i < W.length
        · rw [List.getD_append _ _ _ _ hlt, hev x i]
        · have h1 : (W ++ [g.op.eval (g.inputs.map fun idx => evalWireVal D x (env.getD idx (Sum.inl false)))]).getD i false = false := List.getD_eq_default _ _ (by simp [hWlen]; omega)
          have h2 : W.getD i false = false := List.getD_eq_default _ _ (by omega)
          rw [h1, hev x i, h2]
    have getOk : ∀ idx, ValOk n m (env.getD idx (Sum.inl false)) := by
      intro idx; by_cases hlt : idx < env.length
      · rw [List.getD_eq_getElem _ _ hlt]; exact hok _ (List.getElem_mem hlt)
      · rw [List.getD_eq_default _ _ (by omega)]; trivial
    have mkNoGate : ∀ v : Bool ⊕ ℕ, ValOk n m v →
        (∀ x : Fin n → Bool, evalWireVal D x v = g.op.eval (g.inputs.map fun idx => evalWireVal D x (env.getD idx (Sum.inl false)))) →
        ∃ (m' : ℕ) (D' : CDag n m') (env' : List (Bool ⊕ ℕ)), m' ≤ (gs ++ [g]).length ∧ env'.length = n + (gs ++ [g]).length ∧
          (∀ u ∈ env', ValOk n m' u) ∧ (∀ x : Fin n → Bool, ∀ i, evalWireVal D' x (env'.getD i (Sum.inl false)) =
            ((gs ++ [g]).foldl (fun w g' => w ++ [g'.op.eval (g'.inputs.map fun idx => w.getD idx false)]) (List.ofFn x)).getD i false) := by
      intro v hv heq
      refine ⟨m, D, env ++ [v], by simp; omega, by simp [hlen]; omega, ?_, ?_⟩
      · intro u hu
        rcases List.mem_append.1 hu with hu | hu
        · exact hok u hu
        · rw [List.mem_singleton.1 hu]; exact hv
      · intro x i; rw [step_fold x i]; split_ifs with hi
        · subst hi; rw [← hlen]; simp [heq x]
        · by_cases hlt : i < env.length
          · rw [List.getD_append _ _ _ _ hlt]
          · rw [List.getD_eq_default _ _ (by simp [hlen]; omega), List.getD_eq_default _ _ (by omega)]
    have mkOneGate : ∀ (o : Fin 3) (a b : ℕ) (ha : a < n + m) (hb : b < n + m) (ho : (o = 2 ∧ a = b) ∨ (o ≠ 2 ∧ a < b)),
        (∀ x : Fin n → Bool, gateApply o (D.evalK x m a) (D.evalK x m b) =
          g.op.eval (g.inputs.map fun idx => evalWireVal D x (env.getD idx (Sum.inl false)))) →
        ∃ (m' : ℕ) (D' : CDag n m') (env' : List (Bool ⊕ ℕ)), m' ≤ (gs ++ [g]).length ∧ env'.length = n + (gs ++ [g]).length ∧
          (∀ u ∈ env', ValOk n m' u) ∧ (∀ x : Fin n → Bool, ∀ i, evalWireVal D' x (env'.getD i (Sum.inl false)) =
            ((gs ++ [g]).foldl (fun w g' => w ++ [g'.op.eval (g'.inputs.map fun idx => w.getD idx false)]) (List.ofFn x)).getD i false) := by
      intro o a b ha hb ho heq
      let D' := D.snoc o a b ha hb ho
      refine ⟨m + 1, D', env ++ [Sum.inr (n + m)], by simp; omega, by simp [hlen]; omega, ?_, ?_⟩
      · intro u hu
        rcases List.mem_append.1 hu with hu | hu
        · exact valOk_mono (by omega) (hok u hu)
        · rw [List.mem_singleton.1 hu]; dsimp [ValOk]; omega
      · intro x i; rw [step_fold x i]; split_ifs with hi
        · subst hi
          have hget : (env ++ [Sum.inr (n + m)]).getD (n + gs.length) (Sum.inl false) = Sum.inr (n + m) := by rw [← hlen]; simp
          rw [hget]; change D'.evalK x (m + 1) (n + m) = _
          rw [CDag.evalK_gate D' x ⟨m, by omega⟩]
          have hsn1 : D'.op ⟨m, by omega⟩ = o := by simp [D', CDag.snoc]
          have hsn2 : D'.s1 ⟨m, by omega⟩ = a := by simp [D', CDag.snoc]
          have hsn3 : D'.s2 ⟨m, by omega⟩ = b := by simp [D', CDag.snoc]
          rw [hsn1, hsn2, hsn3, CDag.evalK_ne D' x (by omega), CDag.evalK_snoc D o a b ha hb ho x m le_rfl,
              CDag.evalK_ne D' x (by omega), CDag.evalK_snoc D o a b ha hb ho x m le_rfl]
          exact heq x
        · by_cases hlt : i < env.length
          · rw [List.getD_append _ _ _ _ hlt]; exact evalWireVal_snoc D o a b ha hb ho x (getOk i)
          · rw [List.getD_eq_default _ _ (by simp [hlen]; omega), List.getD_eq_default _ _ (by omega)]; rfl
    rcases g with ⟨gop, gins⟩; dsimp only at hg; rcases hg with ⟨hop, hglen⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with rfl | rfl | rfl
    · rcases gins with _ | ⟨i1, _ | ⟨i2, _ | ⟨i3, l⟩⟩⟩
      · exact mkNoGate (Sum.inl true) trivial (fun _ => rfl)
      · exact mkNoGate (env.getD i1 (Sum.inl false)) (getOk i1) (fun x => by simp [GateOp.eval])
      · have ok1 := getOk i1; have ok2 := getOk i2
        cases hv1 : env.getD i1 (Sum.inl false) with
        | inl b1 =>
          cases b1
          · exact mkNoGate (Sum.inl false) trivial (fun x => by dsimp only; simp only [List.map_cons, List.map_nil]; rw [hv1]; simp [GateOp.eval, evalWireVal])
          · exact mkNoGate (env.getD i2 (Sum.inl false)) ok2 (fun x => by dsimp only; simp only [List.map_cons, List.map_nil]; rw [hv1]; simp [GateOp.eval, evalWireVal])
        | inr w1 =>
          rw [hv1] at ok1; dsimp [ValOk] at ok1
          cases hv2 : env.getD i2 (Sum.inl false) with
          | inl b2 =>
            cases b2
            · exact mkNoGate (Sum.inl false) trivial (fun x => by dsimp only; simp only [List.map_cons, List.map_nil]; rw [hv2]; simp [GateOp.eval, evalWireVal])
            · exact mkNoGate (Sum.inr w1) ok1 (fun x => by dsimp only; simp only [List.map_cons, List.map_nil]; rw [hv1, hv2]; simp [GateOp.eval, evalWireVal])
          | inr w2 =>
            rw [hv2] at ok2; dsimp [ValOk] at ok2
            rcases lt_trichotomy w1 w2 with hlt | heq | hgt
            · exact mkOneGate 0 w1 w2 ok1 ok2 (Or.inr ⟨by decide, hlt⟩) (fun x => by dsimp only; simp only [List.map_cons, List.map_nil]; rw [hv1, hv2]; simp [GateOp.eval, gateApply, evalWireVal])
            · subst heq; exact mkNoGate (Sum.inr w1) ok1 (fun x => by dsimp only; simp only [List.map_cons, List.map_nil]; rw [hv1, hv2]; simp [GateOp.eval, evalWireVal])
            · exact mkOneGate 0 w2 w1 ok2 ok1 (Or.inr ⟨by decide, hgt⟩) (fun x => by dsimp only; simp only [List.map_cons, List.map_nil]; rw [hv1, hv2]; simp [GateOp.eval, gateApply, evalWireVal, Bool.and_comm])
      · simp at hglen
    · rcases gins with _ | ⟨i1, _ | ⟨i2, _ | ⟨i3, l⟩⟩⟩
      · exact mkNoGate (Sum.inl false) trivial (fun _ => rfl)
      · exact mkNoGate (env.getD i1 (Sum.inl false)) (getOk i1) (fun x => by simp [GateOp.eval])
      · have ok1 := getOk i1; have ok2 := getOk i2
        cases hv1 : env.getD i1 (Sum.inl false) with
        | inl b1 =>
          cases b1
          · exact mkNoGate (env.getD i2 (Sum.inl false)) ok2 (fun x => by dsimp only; simp only [List.map_cons, List.map_nil]; rw [hv1]; simp [GateOp.eval, evalWireVal])
          · exact mkNoGate (Sum.inl true) trivial (fun x => by dsimp only; simp only [List.map_cons, List.map_nil]; rw [hv1]; simp [GateOp.eval, evalWireVal])
        | inr w1 =>
          rw [hv1] at ok1; dsimp [ValOk] at ok1
          cases hv2 : env.getD i2 (Sum.inl false) with
          | inl b2 =>
            cases b2
            · exact mkNoGate (Sum.inr w1) ok1 (fun x => by dsimp only; simp only [List.map_cons, List.map_nil]; rw [hv1, hv2]; simp [GateOp.eval, evalWireVal])
            · exact mkNoGate (Sum.inl true) trivial (fun x => by dsimp only; simp only [List.map_cons, List.map_nil]; rw [hv2]; simp [GateOp.eval, evalWireVal])
          | inr w2 =>
            rw [hv2] at ok2; dsimp [ValOk] at ok2
            rcases lt_trichotomy w1 w2 with hlt | heq | hgt
            · exact mkOneGate 1 w1 w2 ok1 ok2 (Or.inr ⟨by decide, hlt⟩) (fun x => by dsimp only; simp only [List.map_cons, List.map_nil]; rw [hv1, hv2]; simp [GateOp.eval, gateApply, evalWireVal])
            · subst heq; exact mkNoGate (Sum.inr w1) ok1 (fun x => by dsimp only; simp only [List.map_cons, List.map_nil]; rw [hv1, hv2]; simp [GateOp.eval, evalWireVal])
            · exact mkOneGate 1 w2 w1 ok2 ok1 (Or.inr ⟨by decide, hgt⟩) (fun x => by dsimp only; simp only [List.map_cons, List.map_nil]; rw [hv1, hv2]; simp [GateOp.eval, gateApply, evalWireVal, Bool.or_comm])
      · simp at hglen
    · rcases gins with _ | ⟨i1, rest⟩
      · exact mkNoGate (Sum.inl true) trivial (fun _ => rfl)
      · have ok1 := getOk i1
        cases hv1 : env.getD i1 (Sum.inl false) with
        | inl b1 => exact mkNoGate (Sum.inl (!b1)) trivial (fun x => by dsimp only; simp only [List.map_cons]; rw [hv1]; simp [GateOp.eval, evalWireVal])
        | inr w1 =>
          rw [hv1] at ok1; dsimp [ValOk] at ok1
          exact mkOneGate 2 w1 w1 ok1 ok1 (Or.inl ⟨rfl, rfl⟩) (fun x => by dsimp only; simp only [List.map_cons]; rw [hv1]; simp [GateOp.eval, gateApply, evalWireVal])

abbrev Ess {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) : Prop :=
  ∃ x : Fin n → Bool, f x ≠ f (Function.update x i (!(x i)))

abbrev IsMono {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ (x : Fin n → Bool) (i : Fin n), f (Function.update x i false) ≤ f (Function.update x i true)

abbrev IsAnti {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ (x : Fin n → Bool) (i : Fin n), f (Function.update x i true) ≤ f (Function.update x i false)

theorem hasClean_of_hasCircuitSize {n s : ℕ} {f : (Fin n → Bool) → Bool}
    (hess : ∀ i : Fin n, Ess f i) (hn : 2 ≤ n) (h : HasCircuitSize n f s) :
    ∃ m ≤ s, 1 ≤ m ∧ ∃ D : CDag n m, ∀ x, D.eval x = f x := by
  obtain ⟨C, hfan, hsz, hev⟩ := h
  have hclen : C.gates.length ≤ s := hsz
  obtain ⟨m, D, env, hm, _, hok, hwire⟩ := foldl_append_step C.gates n hfan
  have hgetOk : ValOk n m (env.getD C.output (Sum.inl false)) := by
    by_cases hlt : C.output < env.length
    · rw [List.getD_eq_getElem _ _ hlt]; exact hok _ (List.getElem_mem hlt)
    · rw [List.getD_eq_default _ _ (by omega)]; trivial
  cases hv : env.getD C.output (Sum.inl false) with
  | inl b =>
    exfalso; obtain ⟨x, hx⟩ := hess ⟨0, by omega⟩
    have h1 : f x = b := by have hw := hwire x C.output; rw [hv] at hw; exact (hev x).symm.trans hw.symm
    have h2 : f (Function.update x ⟨0, by omega⟩ (!(x ⟨0, by omega⟩))) = b := by
      have hw := hwire (Function.update x ⟨0, by omega⟩ (!(x ⟨0, by omega⟩))) C.output; rw [hv] at hw; exact (hev _).symm.trans hw.symm
    exact hx (h1.trans h2.symm)
  | inr w =>
    rw [hv] at hgetOk; dsimp [ValOk] at hgetOk
    by_cases hwn : w < n
    · exfalso
      let j : Fin n := if w = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hjne : j.val ≠ w := by dsimp [j]; split_ifs with hw0 <;> dsimp <;> omega
      obtain ⟨x, hx⟩ := hess j
      have h1 : f x = x ⟨w, hwn⟩ := by
        have hw := hwire x C.output; rw [hv] at hw
        exact ((hev x).symm.trans hw.symm).trans (CDag.evalK_in D x hwn)
      have h2 : f (Function.update x j (!(x j))) = Function.update x j (!(x j)) ⟨w, hwn⟩ := by
        have hw := hwire (Function.update x j (!(x j))) C.output; rw [hv] at hw
        exact ((hev _).symm.trans hw.symm).trans (CDag.evalK_in D _ hwn)
      have h3 : Function.update x j (!(x j)) ⟨w, hwn⟩ = x ⟨w, hwn⟩ :=
        Function.update_of_ne (by intro he; exact hjne (congrArg Fin.val he).symm) _ _
      exact hx (h1.trans (h2.trans h3).symm)
    · refine ⟨w - n + 1, by omega, by omega, D.take (w - n + 1) (by omega), ?_⟩
      intro x; dsimp [CDag.eval]
      rw [show n + (w - n) = w by omega, CDag.evalK_take D (w - n + 1) (by omega) x (w - n + 1) le_rfl,
          ← CDag.evalK_ge D x (k₁ := w - n + 1) (k₂ := m) (by omega) (by omega)]
      have hw := hwire x C.output; rw [hv] at hw; exact hw.trans (hev x)

def CDag.delGate {n m : ℕ} (D : CDag n (m + 1)) (h : Fin (m + 1))
    (hun : ∀ g : Fin (m + 1), h.val < g.val → D.s1 g ≠ n + h.val ∧ D.s2 g ≠ n + h.val) : CDag n m where
  op j := D.op (if hj : j.val < h.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩)
  s1 j := let w := D.s1 (if hj : j.val < h.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩); if w < n + h.val then w else w - 1
  s2 j := let w := D.s2 (if hj : j.val < h.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩); if w < n + h.val then w else w - 1
  hs1 j := by
    have hjlt := j.isLt; by_cases hj : j.val < h.val
    · simp only [hj, dite_true]; have hlt : D.s1 ⟨j.val, by omega⟩ < n + j.val := D.hs1 ⟨j.val, by omega⟩; split_ifs <;> omega
    · simp only [hj, dite_false]; have hlt : D.s1 ⟨j.val + 1, by omega⟩ < n + (j.val + 1) := D.hs1 ⟨j.val + 1, by omega⟩
      have hu := hun ⟨j.val + 1, by omega⟩ (show h.val < j.val + 1 by omega); split_ifs <;> omega
  hs2 j := by
    have hjlt := j.isLt; by_cases hj : j.val < h.val
    · simp only [hj, dite_true]; have hlt : D.s2 ⟨j.val, by omega⟩ < n + j.val := D.hs2 ⟨j.val, by omega⟩; split_ifs <;> omega
    · simp only [hj, dite_false]; have hlt : D.s2 ⟨j.val + 1, by omega⟩ < n + (j.val + 1) := D.hs2 ⟨j.val + 1, by omega⟩
      have hu := hun ⟨j.val + 1, by omega⟩ (show h.val < j.val + 1 by omega); split_ifs <;> omega
  hord j := by
    have hjlt := j.isLt; by_cases hj : j.val < h.val
    · simp only [hj, dite_true]
      have h1 : D.s1 ⟨j.val, by omega⟩ < n + j.val := D.hs1 ⟨j.val, by omega⟩
      have h2 : D.s2 ⟨j.val, by omega⟩ < n + j.val := D.hs2 ⟨j.val, by omega⟩
      have h1' : D.s1 ⟨j.val, by omega⟩ < n + h.val := by omega
      have h2' : D.s2 ⟨j.val, by omega⟩ < n + h.val := by omega
      simp only [h1', h2', ite_true]; exact D.hord ⟨j.val, by omega⟩
    · simp only [hj, dite_false]
      have ho := D.hord ⟨j.val + 1, by omega⟩
      have hu := hun ⟨j.val + 1, by omega⟩ (show h.val < j.val + 1 by omega)
      rcases ho with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨h1, by rw [h2]⟩
      · right; refine ⟨h1, ?_⟩; split_ifs <;> omega

theorem CDag.evalK_delGate {n m : ℕ} (D : CDag n (m + 1)) (h : Fin (m + 1))
    (hun : ∀ g : Fin (m + 1), h.val < g.val → D.s1 g ≠ n + h.val ∧ D.s2 g ≠ n + h.val) (x : Fin n → Bool) :
    ∀ k ≤ m, ∀ w < n + k, (D.delGate h hun).evalK x k w = D.evalK x (m + 1) (if w < n + h.val then w else w + 1) := by
  intro k; induction k with
  | zero =>
    intro _ w hw
    have hlt : w < n + h.val := by omega
    rw [CDag.evalK_in _ x hw, ite_eq_left_iff.2 (fun hc => absurd hlt hc), CDag.evalK_in D x hw]
  | succ k ih =>
    intro hk w hw
    by_cases hwk : w = n + k
    · subst hwk
      have hgate := CDag.evalK_gate (D.delGate h hun) x ⟨k, by omega⟩
      rw [CDag.evalK_ge (D.delGate h hun) x (k₁ := k + 1) (k₂ := m) (by omega) hk] at hgate
      rw [hgate]
      have h1 := CDag.evalK_ge (D.delGate h hun) x (k₁ := k) (k₂ := m) ((D.delGate h hun).hs1 ⟨k, by omega⟩) (by omega)
      have h2 := CDag.evalK_ge (D.delGate h hun) x (k₁ := k) (k₂ := m) ((D.delGate h hun).hs2 ⟨k, by omega⟩) (by omega)
      rw [h1, h2, ih (by omega) _ ((D.delGate h hun).hs1 ⟨k, by omega⟩), ih (by omega) _ ((D.delGate h hun).hs2 ⟨k, by omega⟩)]
      by_cases hkh : k < h.val
      · have hcond : n + k < n + h.val := by omega
        rw [ite_eq_left_iff.2 (fun hc => absurd hcond hc), CDag.evalK_gate D x ⟨k, by omega⟩]
        have hs1lt : D.s1 ⟨k, by omega⟩ < n + h.val := by have : D.s1 ⟨k, by omega⟩ < n + k := D.hs1 ⟨k, by omega⟩; omega
        have hs2lt : D.s2 ⟨k, by omega⟩ < n + h.val := by have : D.s2 ⟨k, by omega⟩ < n + k := D.hs2 ⟨k, by omega⟩; omega
        simp [CDag.delGate, hkh, hs1lt, hs2lt]
      · have hcond : ¬ (n + k < n + h.val) := by omega
        rw [ite_eq_right_iff.2 (fun hc => absurd hc hcond), show n + k + 1 = n + (k + 1) by omega, CDag.evalK_gate D x ⟨k + 1, by omega⟩]
        have hu := hun ⟨k + 1, by omega⟩ (show h.val < k + 1 by omega)
        simp only [CDag.delGate, hkh, dite_false]
        have e1 : (if (if D.s1 ⟨k + 1, by omega⟩ < n + h.val then D.s1 ⟨k + 1, by omega⟩ else D.s1 ⟨k + 1, by omega⟩ - 1) < n + h.val
            then (if D.s1 ⟨k + 1, by omega⟩ < n + h.val then D.s1 ⟨k + 1, by omega⟩ else D.s1 ⟨k + 1, by omega⟩ - 1)
            else (if D.s1 ⟨k + 1, by omega⟩ < n + h.val then D.s1 ⟨k + 1, by omega⟩ else D.s1 ⟨k + 1, by omega⟩ - 1) + 1) = D.s1 ⟨k + 1, by omega⟩ := by split_ifs <;> omega
        have e2 : (if (if D.s2 ⟨k + 1, by omega⟩ < n + h.val then D.s2 ⟨k + 1, by omega⟩ else D.s2 ⟨k + 1, by omega⟩ - 1) < n + h.val
            then (if D.s2 ⟨k + 1, by omega⟩ < n + h.val then D.s2 ⟨k + 1, by omega⟩ else D.s2 ⟨k + 1, by omega⟩ - 1)
            else (if D.s2 ⟨k + 1, by omega⟩ < n + h.val then D.s2 ⟨k + 1, by omega⟩ else D.s2 ⟨k + 1, by omega⟩ - 1) + 1) = D.s2 ⟨k + 1, by omega⟩ := by split_ifs <;> omega
        rw [e1, e2]
    · rw [CDag.evalK_ne _ x hwk]; exact ih (by omega) w (by omega)

def fanout {n m : ℕ} (D : CDag n m) (w : ℕ) : ℕ :=
  (Finset.univ.filter fun j : Fin m => D.s1 j = w).card +
  (Finset.univ.filter fun j : Fin m => D.op j ≠ 2 ∧ D.s2 j = w).card

def notCount {n m : ℕ} (D : CDag n m) : ℕ :=
  (Finset.univ.filter fun j : Fin m => D.op j = 2).card

theorem sum_fanout {n m : ℕ} (D : CDag n m) (hm : 1 ≤ m) :
    (Finset.range (n + m - 1)).sum (fanout D) = 2 * m - notCount D := by
  have h1 : (Finset.range (n + m - 1)).sum (fun w => (Finset.univ.filter fun j : Fin m => D.s1 j = w).card) = m := by
    rw [Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Fin m))) (t := Finset.range (n + m - 1)) (g := D.s1)]
    have hall : (Finset.univ.filter fun j : Fin m => D.s1 j ∈ Finset.range (n + m - 1)) = Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range, iff_true]; have := D.hs1 j; omega
    rw [hall, Finset.card_univ, Fintype.card_fin]
  have h2 : (Finset.range (n + m - 1)).sum (fun w => (Finset.univ.filter fun j : Fin m => D.op j ≠ 2 ∧ D.s2 j = w).card) = m - notCount D := by
    have hfilt : ∀ w, (Finset.univ.filter fun j : Fin m => D.op j ≠ 2 ∧ D.s2 j = w) =
        ((Finset.univ.filter fun j : Fin m => D.op j ≠ 2).filter fun j => D.s2 j = w) := fun w => by ext j; simp
    simp_rw [hfilt]; rw [Finset.sum_card_fiberwise_eq_card_filter]
    have hall : ((Finset.univ.filter fun j : Fin m => D.op j ≠ 2).filter fun j => D.s2 j ∈ Finset.range (n + m - 1)) =
        (Finset.univ.filter fun j : Fin m => D.op j ≠ 2) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range, and_iff_left_iff_imp]; intro _; have := D.hs2 j; omega
    rw [hall]
    have hcomp : (Finset.univ.filter fun j : Fin m => D.op j ≠ 2).card + notCount D = m := by
      unfold notCount; rw [← Finset.card_union_of_disjoint]
      · have : (Finset.univ.filter fun j : Fin m => D.op j ≠ 2) ∪ (Finset.univ.filter fun j : Fin m => D.op j = 2) = Finset.univ := by ext j; simp [em']
        rw [this, Finset.card_univ, Fintype.card_fin]
      · rw [Finset.disjoint_filter]; intro j _ hne heq; exact hne heq
    omega
  have hsum : (Finset.range (n + m - 1)).sum (fanout D) =
      (Finset.range (n + m - 1)).sum (fun w => (Finset.univ.filter fun j : Fin m => D.s1 j = w).card) +
      (Finset.range (n + m - 1)).sum (fun w => (Finset.univ.filter fun j : Fin m => D.op j ≠ 2 ∧ D.s2 j = w).card) := by
    rw [← Finset.sum_add_distrib]; rfl
  rw [hsum, h1, h2]
  have hle : notCount D ≤ m := le_trans (Finset.card_filter_le _ _) (by simp)
  omega

theorem cdag_zero_not_ess {n : ℕ} {f : (Fin n → Bool) → Bool} (hn : 2 ≤ n)
    (hess : ∀ i : Fin n, Ess f i) (D : CDag n 0) (hD : ∀ x, D.eval x = f x) : False := by
  obtain ⟨x, hx⟩ := hess ⟨0, by omega⟩
  have h1 : D.eval x = x ⟨n - 1, by omega⟩ := CDag.evalK_in D x (by omega)
  have h2 : D.eval (Function.update x ⟨0, by omega⟩ (!(x ⟨0, by omega⟩))) =
      Function.update x ⟨0, by omega⟩ (!(x ⟨0, by omega⟩)) ⟨n - 1, by omega⟩ := CDag.evalK_in D _ (by omega)
  have h3 : Function.update x ⟨0, by omega⟩ (!(x ⟨0, by omega⟩)) ⟨n - 1, by omega⟩ = x ⟨n - 1, by omega⟩ :=
    Function.update_of_ne (by intro he; have := congrArg Fin.val he; dsimp at this; omega) _ _
  exact hx (by rw [← hD x, ← hD _, h1, h2, h3])

theorem exists_min_cdag {n s : ℕ} {f : (Fin n → Bool) → Bool} (hn : 2 ≤ n)
    (hess : ∀ i : Fin n, Ess f i) (h : ∃ m ≤ s, 1 ≤ m ∧ ∃ D : CDag n m, ∀ x, D.eval x = f x) :
    ∃ m ≤ s, 1 ≤ m ∧ ∃ D : CDag n m, (∀ x, D.eval x = f x) ∧ (∀ m' < m, ∀ D' : CDag n m', ¬ ∀ x, D'.eval x = f x) := by
  classical
  have hex : ∃ m, 1 ≤ m ∧ ∃ D : CDag n m, ∀ x, D.eval x = f x := by obtain ⟨m, _, hm1, D, hD⟩ := h; exact ⟨m, hm1, D, hD⟩
  obtain ⟨m₀, hm₀le, hm₀1, D₀, hD₀⟩ := h
  refine ⟨Nat.find hex, le_trans (Nat.find_min' hex ⟨hm₀1, D₀, hD₀⟩) hm₀le, ?_⟩
  obtain ⟨hm1, D, hD⟩ := Nat.find_spec hex
  refine ⟨hm1, D, hD, fun m' hm' D' hD' => ?_⟩
  by_cases hm'0 : m' = 0
  · subst hm'0; exact cdag_zero_not_ess hn hess D' hD'
  · exact Nat.find_min hex hm' ⟨by omega, D', hD'⟩

theorem exists_min_mono_cdag {n s : ℕ} {g : (Fin n → Bool) → Bool} (hn : 2 ≤ n)
    (hess : ∀ i : Fin n, Ess g i)
    (h : ∃ m ≤ s, 1 ≤ m ∧ ∃ M : CDag n m, notCount M = 0 ∧ ∀ x, M.eval x = g x) :
    ∃ m ≤ s, 1 ≤ m ∧ ∃ M : CDag n m, notCount M = 0 ∧ (∀ x, M.eval x = g x) ∧
      (∀ m' < m, ∀ M' : CDag n m', notCount M' = 0 → ¬ ∀ x, M'.eval x = g x) := by
  classical
  have hex : ∃ m, 1 ≤ m ∧ ∃ M : CDag n m, notCount M = 0 ∧ ∀ x, M.eval x = g x := by
    obtain ⟨m, _, hm1, M, hno, hM⟩ := h; exact ⟨m, hm1, M, hno, hM⟩
  obtain ⟨m₀, hm₀le, hm₀1, M₀, hno₀, hM₀⟩ := h
  refine ⟨Nat.find hex, le_trans (Nat.find_min' hex ⟨hm₀1, M₀, hno₀, hM₀⟩) hm₀le, ?_⟩
  obtain ⟨hm1, M, hno, hM⟩ := Nat.find_spec hex
  refine ⟨hm1, M, hno, hM, fun m' hm' M' hno' hM' => ?_⟩
  by_cases hm'0 : m' = 0
  · subst hm'0; exact cdag_zero_not_ess hn hess M' hM'
  · exact Nat.find_min hex hm' ⟨by omega, M', hno', hM'⟩

theorem fanout_pos_of_min {n m : ℕ} {f : (Fin n → Bool) → Bool}
    (D : CDag n m) (hm : 1 ≤ m) (hD : ∀ x, D.eval x = f x)
    (hmin : ∀ m' < m, ∀ D' : CDag n m', ¬ ∀ x, D'.eval x = f x)
    (hess : ∀ i : Fin n, Ess f i) : ∀ w < n + m - 1, 1 ≤ fanout D w := by
  intro w hw; by_contra h0; have hfo0 : fanout D w = 0 := by omega
  have hno1 : ∀ j : Fin m, D.s1 j ≠ w := fun j hj => by
    have : 0 < (Finset.univ.filter fun j : Fin m => D.s1 j = w).card := Finset.card_pos.2 ⟨j, by simp [hj]⟩; unfold fanout at hfo0; omega
  have hno2 : ∀ j : Fin m, D.s2 j ≠ w := fun j hj => by
    rcases D.hord j with ⟨_, heq⟩ | ⟨hop, _⟩
    · exact hno1 j (heq.trans hj)
    · have : 0 < (Finset.univ.filter fun j : Fin m => D.op j ≠ 2 ∧ D.s2 j = w).card := Finset.card_pos.2 ⟨j, by simp [hop, hj]⟩; unfold fanout at hfo0; omega
  by_cases hwn : w < n
  · obtain ⟨x, hx⟩ := hess ⟨w, hwn⟩
    have hdep : ∀ k ≤ m, ∀ u < n + k, u ≠ w → D.evalK x k u = D.evalK (Function.update x ⟨w, hwn⟩ (!(x ⟨w, hwn⟩))) k u := by
      intro k; induction k with
      | zero => intro _ u hu hne; rw [CDag.evalK_in D _ hu, CDag.evalK_in D _ hu]; exact (Function.update_of_ne (by intro he; exact hne (congrArg Fin.val he)) _ _).symm
      | succ k ih =>
        intro hk u hu hne; by_cases huk : u = n + k
        · subst huk; simp only [CDag.evalK, show k < m by omega, dite_true, ite_true]
          rw [ih (by omega) _ (D.hs1 ⟨k, by omega⟩) (hno1 _), ih (by omega) _ (D.hs2 ⟨k, by omega⟩) (hno2 _)]
        · rw [CDag.evalK_ne D _ huk, CDag.evalK_ne D _ huk]; exact ih (by omega) u (by omega) hne
    exact hx (by rw [← hD x, ← hD _, CDag.eval, CDag.eval]; exact hdep m le_rfl (n + m - 1) (by omega) (by omega))
  · rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨m', rfl⟩
    let h : Fin (m' + 1) := ⟨w - n, by omega⟩
    have hun : ∀ g : Fin (m' + 1), h.val < g.val → D.s1 g ≠ n + h.val ∧ D.s2 g ≠ n + h.val := fun g _ => by
      have he : n + h.val = w := by dsimp [h]; omega
      rw [he]; exact ⟨hno1 g, hno2 g⟩
    refine hmin m' (by omega) (D.delGate h hun) fun x => ?_
    dsimp [CDag.eval]
    have he := CDag.evalK_delGate D h hun x m' le_rfl (n + m' - 1) (by omega)
    have hcond : ¬ (n + m' - 1 < n + h.val) := by dsimp [h]; omega
    rw [he, ite_eq_right_iff.2 (fun hc => absurd hc hcond), show n + m' - 1 + 1 = n + (m' + 1) - 1 by omega]; exact hD x

theorem fanout_pos_of_mono_min {n m : ℕ} {g : (Fin n → Bool) → Bool}
    (M : CDag n m) (hm : 1 ≤ m) (hno : notCount M = 0) (hM : ∀ x, M.eval x = g x)
    (hmin : ∀ m' < m, ∀ M' : CDag n m', notCount M' = 0 → ¬ ∀ x, M'.eval x = g x)
    (hess : ∀ i : Fin n, Ess g i) : ∀ w < n + m - 1, 1 ≤ fanout M w := by
  have hno_all : ∀ j : Fin m, M.op j ≠ 2 := fun j hj => by have : 0 < notCount M := Finset.card_pos.2 ⟨j, by simp [hj]⟩; omega
  intro w hw; by_contra h0; have hfo0 : fanout M w = 0 := by omega
  have hno1 : ∀ j : Fin m, M.s1 j ≠ w := fun j hj => by have : 0 < (Finset.univ.filter fun j : Fin m => M.s1 j = w).card := Finset.card_pos.2 ⟨j, by simp [hj]⟩; unfold fanout at hfo0; omega
  have hno2 : ∀ j : Fin m, M.s2 j ≠ w := fun j hj => by have : 0 < (Finset.univ.filter fun j : Fin m => M.op j ≠ 2 ∧ M.s2 j = w).card := Finset.card_pos.2 ⟨j, by simp [hno_all j, hj]⟩; unfold fanout at hfo0; omega
  by_cases hwn : w < n
  · obtain ⟨x, hx⟩ := hess ⟨w, hwn⟩
    have hdep : ∀ k ≤ m, ∀ u < n + k, u ≠ w → M.evalK x k u = M.evalK (Function.update x ⟨w, hwn⟩ (!(x ⟨w, hwn⟩))) k u := by
      intro k; induction k with
      | zero => intro _ u hu hne; rw [CDag.evalK_in M _ hu, CDag.evalK_in M _ hu]; exact (Function.update_of_ne (by intro he; exact hne (congrArg Fin.val he)) _ _).symm
      | succ k ih =>
        intro hk u hu hne; by_cases huk : u = n + k
        · subst huk; simp only [CDag.evalK, show k < m by omega, dite_true, ite_true]
          rw [ih (by omega) _ (M.hs1 ⟨k, by omega⟩) (hno1 _), ih (by omega) _ (M.hs2 ⟨k, by omega⟩) (hno2 _)]
        · rw [CDag.evalK_ne M _ huk, CDag.evalK_ne M _ huk]; exact ih (by omega) u (by omega) hne
    exact hx (by rw [← hM x, ← hM _, CDag.eval, CDag.eval]; exact hdep m le_rfl (n + m - 1) (by omega) (by omega))
  · rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨m', rfl⟩
    let h : Fin (m' + 1) := ⟨w - n, by omega⟩
    have hun : ∀ g : Fin (m' + 1), h.val < g.val → M.s1 g ≠ n + h.val ∧ M.s2 g ≠ n + h.val := fun g _ => by
      have he : n + h.val = w := by dsimp [h]; omega
      rw [he]; exact ⟨hno1 g, hno2 g⟩
    have hdel_no : notCount (M.delGate h hun) = 0 := by
      unfold notCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ hj; dsimp [CDag.delGate] at hj; split_ifs at hj with hlt
      · exact hno_all ⟨j.val, by omega⟩ hj
      · exact hno_all ⟨j.val + 1, by omega⟩ hj
    refine hmin m' (by omega) (M.delGate h hun) hdel_no fun x => ?_
    dsimp [CDag.eval]
    have he := CDag.evalK_delGate M h hun x m' le_rfl (n + m' - 1) (by omega)
    have hcond : ¬ (n + m' - 1 < n + h.val) := by dsimp [h]; omega
    rw [he, ite_eq_right_iff.2 (fun hc => absurd hc hcond), show n + m' - 1 + 1 = n + (m' + 1) - 1 by omega]; exact hM x

theorem evalK_mono_const {n m : ℕ} (D : CDag n m) (hno : ∀ j : Fin m, D.op j ≠ 2) :
    (∀ k ≤ m, ∀ w < n + k, D.evalK (fun _ => false) k w = false) ∧
    (∀ k ≤ m, ∀ w < n + k, D.evalK (fun _ => true) k w = true) := by
  constructor
  · intro k; induction k with
    | zero => intro _ w hw; rw [CDag.evalK_in D _ hw]
    | succ k ih =>
      intro hk w hw; by_cases hwk : w = n + k
      · subst hwk; simp only [CDag.evalK, show k < m by omega, dite_true, ite_true]
        rw [ih (by omega) _ (D.hs1 ⟨k, by omega⟩), ih (by omega) _ (D.hs2 ⟨k, by omega⟩)]
        unfold gateApply
        split_ifs with h0 h1
        · rfl
        · rfl
        · exact False.elim (fin3_exhaust h0 h1 (hno ⟨k, by omega⟩))
      · rw [CDag.evalK_ne D _ hwk]; exact ih (by omega) w (by omega)
  · intro k; induction k with
    | zero => intro _ w hw; rw [CDag.evalK_in D _ hw]
    | succ k ih =>
      intro hk w hw; by_cases hwk : w = n + k
      · subst hwk; simp only [CDag.evalK, show k < m by omega, dite_true, ite_true]
        rw [ih (by omega) _ (D.hs1 ⟨k, by omega⟩), ih (by omega) _ (D.hs2 ⟨k, by omega⟩)]
        unfold gateApply
        split_ifs with h0 h1
        · rfl
        · rfl
        · exact False.elim (fin3_exhaust h0 h1 (hno ⟨k, by omega⟩))
      · rw [CDag.evalK_ne D _ hwk]; exact ih (by omega) w (by omega)

theorem notCount_pos_of_f0_true {n m : ℕ} {f : (Fin n → Bool) → Bool}
    (D : CDag n m) (hm : 1 ≤ m) (hD : ∀ x, D.eval x = f x) (hf0 : f (fun _ => false) = true) :
    1 ≤ notCount D := by
  by_contra h0
  have hno : ∀ j : Fin m, D.op j ≠ 2 := fun j hj => by have : 0 < notCount D := Finset.card_pos.2 ⟨j, by simp [hj]⟩; omega
  have h1 : D.eval (fun _ => false) = false := (evalK_mono_const D hno).1 m le_rfl (n + m - 1) (by omega)
  rw [hD, hf0] at h1; cases h1

def evalFixW {n m : ℕ} (D : CDag n m) (wstar : ℕ) (b : Bool) (x : Fin n → Bool) : ℕ → (ℕ → Bool)
  | 0 => fun w => if w = wstar then b else if h : w < n then x ⟨w, h⟩ else false
  | k + 1 =>
    let prev := evalFixW D wstar b x k
    if hk : k < m then
      let j : Fin m := ⟨k, hk⟩
      let v := if n + k = wstar then b else gateApply (D.op j) (prev (D.s1 j)) (prev (D.s2 j))
      fun w => if w = n + k then v else prev w
    else prev

theorem evalFixW_eq_evalK {n m : ℕ} (D : CDag n m) (wstar : ℕ) (x : Fin n → Bool) :
    ∀ k ≤ m, ∀ w < n + k, evalFixW D wstar (D.evalK x m wstar) x k w = D.evalK x k w := by
  intro k; induction k with
  | zero =>
    intro _ w hw
    have hwn : w < n := by omega
    simp only [evalFixW, CDag.evalK, hwn, dite_true]
    split_ifs with hwst
    · subst hwst; exact CDag.evalK_in D x hwn
    · rfl
  | succ k ih =>
    intro hk w hw; have hkm : k < m := by omega
    simp only [evalFixW, CDag.evalK, hkm, dite_true]
    split_ifs with hwk hst
    · rw [← hst, CDag.evalK_ge D x (k₁ := k + 1) (k₂ := m) (by omega) (by omega)]
      simp [CDag.evalK, hkm]
    · rw [ih (by omega) _ (D.hs1 ⟨k, hkm⟩), ih (by omega) _ (D.hs2 ⟨k, hkm⟩)]
    · exact ih (by omega) w (by omega)

theorem evalFixW_mono_gnot {n m : ℕ} (D : CDag n m) (gnot : Fin m)
    (huniq : ∀ j : Fin m, D.op j = 2 → j = gnot) (b : Bool)
    {x y : Fin n → Bool} (hxy : ∀ i, x i ≤ y i) :
    ∀ k ≤ m, ∀ w < n + k, evalFixW D (n + gnot.val) b x k w ≤ evalFixW D (n + gnot.val) b y k w := by
  intro k; induction k with
  | zero =>
    intro _ w hw
    have hw' : w < n := by omega
    have hne : w ≠ n + gnot.val := by omega
    simp [evalFixW, hw', hne, hxy]
  | succ k ih =>
    intro hk w hw; have hkm : k < m := by omega
    simp only [evalFixW, hkm, dite_true]
    split_ifs with hwk hst
    · exact le_rfl
    · have hne : D.op ⟨k, hkm⟩ ≠ 2 := fun h2 => hst (by have := congrArg Fin.val (huniq _ h2); dsimp at this; omega)
      have h1 := ih (by omega) _ (D.hs1 ⟨k, hkm⟩)
      have h2 := ih (by omega) _ (D.hs2 ⟨k, hkm⟩)
      unfold gateApply; split_ifs with h0 h1'
      · exact bool_and_le_and h1 h2
      · exact bool_or_le_or h1 h2
      · exact False.elim (fin3_exhaust h0 h1' hne)
    · exact ih (by omega) w (by omega)

theorem evalK_before_gnot_const {n m : ℕ} (D : CDag n m) (gnot : Fin m)
    (huniq : ∀ j : Fin m, D.op j = 2 → j = gnot) :
    (∀ k ≤ gnot.val, ∀ w < n + k, D.evalK (fun _ => false) k w = false) ∧
    (∀ k ≤ gnot.val, ∀ w < n + k, D.evalK (fun _ => true) k w = true) := by
  have hno : ∀ j : Fin gnot.val, (D.take gnot.val (by omega)).op j ≠ 2 := fun j hj => by
    have := congrArg Fin.val (huniq ⟨j.val, by omega⟩ hj); dsimp at this; omega
  have hc := evalK_mono_const (D.take gnot.val (by omega)) hno
  exact ⟨fun k hk w hw => by rw [← CDag.evalK_take D gnot.val (by omega) _ k hk w]; exact hc.1 k hk w hw,
         fun k hk w hw => by rw [← CDag.evalK_take D gnot.val (by omega) _ k hk w]; exact hc.2 k hk w hw⟩

theorem one_not_top {n m : ℕ} {f : (Fin n → Bool) → Bool}
    (D : CDag n m) (hm : 1 ≤ m) (hn : 2 ≤ n) (hD : ∀ x, D.eval x = f x)
    (hess : ∀ i : Fin n, Ess f i)
    (hf0 : f (fun _ => false) = true) (hf1 : f (fun _ => true) = false)
    (hu : notCount D = 1) :
    ∃ m' ≤ m - 1, 1 ≤ m' ∧ ∃ M : CDag n m', notCount M = 0 ∧ ∀ x, M.eval x = !(f x) := by
  obtain ⟨gnot, hgnot⟩ := Finset.card_eq_one.1 hu
  have hop2 : D.op gnot = 2 := (Finset.mem_filter.1 (by rw [hgnot]; simp : gnot ∈ _)).2
  have huniq : ∀ j : Fin m, D.op j = 2 → j = gnot := fun j hj =>
    Finset.mem_singleton.1 (by rw [← hgnot]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)
  have hbc := evalK_before_gnot_const D gnot huniq
  have hgn0 : D.evalK (fun _ => false) m (n + gnot.val) = true := by
    rw [CDag.evalK_gate D _ gnot, CDag.evalK_ge D _ (D.hs1 gnot) (by omega), hbc.1 gnot.val le_rfl _ (D.hs1 gnot), hop2]; rfl
  have hgn1 : D.evalK (fun _ => true) m (n + gnot.val) = false := by
    rw [CDag.evalK_gate D _ gnot, CDag.evalK_ge D _ (D.hs1 gnot) (by omega), hbc.2 gnot.val le_rfl _ (D.hs1 gnot), hop2]; rfl
  have htrue : ∀ x, evalFixW D (n + gnot.val) true x m (n + m - 1) = true := by
    intro x
    have h0 : evalFixW D (n + gnot.val) true (fun _ => false) m (n + m - 1) = true := by
      calc evalFixW D (n + gnot.val) true (fun _ => false) m (n + m - 1)
          = evalFixW D (n + gnot.val) (D.evalK (fun _ => false) m (n + gnot.val)) (fun _ => false) m (n + m - 1) := by rw [hgn0]
        _ = D.evalK (fun _ => false) m (n + m - 1) := evalFixW_eq_evalK D (n + gnot.val) _ m le_rfl (n + m - 1) (by omega)
        _ = true := by rw [← CDag.eval, hD, hf0]
    have hle := evalFixW_mono_gnot D gnot huniq true (x := fun _ => false) (y := x) (fun i => by cases x i <;> decide) m le_rfl (n + m - 1) (by omega)
    rw [h0] at hle
    cases h : evalFixW D (n + gnot.val) true x m (n + m - 1)
    · rw [h] at hle; exact absurd hle (by decide)
    · rfl
  have hfalse : ∀ x, evalFixW D (n + gnot.val) false x m (n + m - 1) = false := by
    intro x
    have h1 : evalFixW D (n + gnot.val) false (fun _ => true) m (n + m - 1) = false := by
      calc evalFixW D (n + gnot.val) false (fun _ => true) m (n + m - 1)
          = evalFixW D (n + gnot.val) (D.evalK (fun _ => true) m (n + gnot.val)) (fun _ => true) m (n + m - 1) := by rw [hgn1]
        _ = D.evalK (fun _ => true) m (n + m - 1) := evalFixW_eq_evalK D (n + gnot.val) _ m le_rfl (n + m - 1) (by omega)
        _ = false := by rw [← CDag.eval, hD, hf1]
    have hle := evalFixW_mono_gnot D gnot huniq false (x := x) (y := fun _ => true) (fun i => by cases x i <;> decide) m le_rfl (n + m - 1) (by omega)
    rw [h1] at hle
    cases h : evalFixW D (n + gnot.val) false x m (n + m - 1)
    · rfl
    · rw [h] at hle; exact absurd hle (by decide)
  have heq : ∀ x, D.evalK x gnot.val (D.s1 gnot) = !(f x) := by
    intro x
    have h1 : f x = D.evalK x m (n + gnot.val) := by
      rw [← hD x, CDag.eval, ← evalFixW_eq_evalK D (n + gnot.val) x m le_rfl (n + m - 1) (by omega)]
      cases D.evalK x m (n + gnot.val)
      · exact hfalse x
      · exact htrue x
    have h2 : D.evalK x m (n + gnot.val) = !(D.evalK x gnot.val (D.s1 gnot)) := by
      rw [CDag.evalK_gate D x gnot, CDag.evalK_ge D x (D.hs1 gnot) (by omega), hop2]; rfl
    rw [h1, h2, Bool.not_not]
  have hs1ge : n ≤ D.s1 gnot := by
    by_contra hlt; push Not at hlt
    let j : Fin n := if D.s1 gnot = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hjne : j.val ≠ D.s1 gnot := by dsimp [j]; split_ifs with h0 <;> dsimp <;> omega
    obtain ⟨x, hx⟩ := hess j; have e1 := heq x; have e2 := heq (Function.update x j (!(x j)))
    rw [CDag.evalK_in D _ hlt] at e1 e2
    have e3 : Function.update x j (!(x j)) ⟨D.s1 gnot, hlt⟩ = x ⟨D.s1 gnot, hlt⟩ :=
      Function.update_of_ne (by intro h'; exact hjne (congrArg Fin.val h').symm) _ _
    rw [e3, e1] at e2; exact hx (by cases f x <;> cases f (Function.update x j (!(x j))) <;> simp_all)
  let m' := D.s1 gnot - n + 1
  have hm'le : m' ≤ gnot.val := by have := D.hs1 gnot; omega
  let M := D.take m' (by omega)
  refine ⟨m', by omega, by omega, M, ?_, ?_⟩
  · unfold notCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ hj; have := congrArg Fin.val (huniq ⟨j.val, by omega⟩ hj); dsimp at this; omega
  · intro x; dsimp [CDag.eval, M]
    rw [show n + m' - 1 = D.s1 gnot by dsimp [m']; omega, CDag.evalK_take D m' (by omega) x m' le_rfl,
        ← CDag.evalK_ge D x (k₁ := m') (k₂ := gnot.val) (by dsimp [m']; omega) hm'le]; exact heq x

inductive MTreeC (n : ℕ) where
  | const (b : Bool)
  | var (i : Fin n)
  | and (l r : MTreeC n)
  | or (l r : MTreeC n)

def MTreeC.eval {n : ℕ} : MTreeC n → (Fin n → Bool) → Bool
  | .const b, _ => b
  | .var i, x => x i
  | .and l r, x => l.eval x && r.eval x
  | .or l r, x => l.eval x || r.eval x

def MTreeC.vars {n : ℕ} : MTreeC n → Finset (Fin n)
  | .const _ => ∅
  | .var i => {i}
  | .and l r => l.vars ∪ r.vars
  | .or l r => l.vars ∪ r.vars

def MTreeC.ro {n : ℕ} : MTreeC n → Prop
  | .const _ => True
  | .var _ => True
  | .and l r => l.ro ∧ r.ro ∧ Disjoint l.vars r.vars
  | .or l r => l.ro ∧ r.ro ∧ Disjoint l.vars r.vars

theorem MTreeC.eval_congr {n : ℕ} : ∀ (t : MTreeC n) (x y : Fin n → Bool),
    (∀ i ∈ t.vars, x i = y i) → t.eval x = t.eval y
  | .const _, _, _, _ => rfl
  | .var i, x, y, h => h i (by simp [MTreeC.vars])
  | .and l r, x, y, h => by
    simp only [MTreeC.eval]
    rw [MTreeC.eval_congr l x y (fun i hi => h i (by simp [MTreeC.vars, hi])),
        MTreeC.eval_congr r x y (fun i hi => h i (by simp [MTreeC.vars, hi]))]
  | .or l r, x, y, h => by
    simp only [MTreeC.eval]
    rw [MTreeC.eval_congr l x y (fun i hi => h i (by simp [MTreeC.vars, hi])),
        MTreeC.eval_congr r x y (fun i hi => h i (by simp [MTreeC.vars, hi]))]

abbrev IsMinterm {n : ℕ} (f : (Fin n → Bool) → Bool) (p : Fin n → Bool) : Prop :=
  f p = true ∧ ∀ i, p i = true → f (Function.update p i false) = false

abbrev IsMaxterm {n : ℕ} (f : (Fin n → Bool) → Bool) (q : Fin n → Bool) : Prop :=
  f q = false ∧ ∀ i, q i = false → f (Function.update q i true) = true

theorem MTreeC.ro_inter_card {n : ℕ} : ∀ (t : MTreeC n), t.ro →
    ∀ (p q : Fin n → Bool),
      t.eval p = true →
      (∀ i ∈ t.vars, p i = true → t.eval (Function.update p i false) = false) →
      t.eval q = false →
      (∀ i ∈ t.vars, q i = false → t.eval (Function.update q i true) = true) →
      (t.vars.filter fun i => p i = true ∧ q i = false).card = 1
  | .const b, _, _, _, hp, _, hq, _ => by simp only [MTreeC.eval] at hp hq; rw [hp] at hq; cases hq
  | .var i, _, p, q, hp, _, hq, _ => by simp only [MTreeC.eval] at hp hq; simp [MTreeC.vars, Finset.filter_singleton, hp, hq]
  | .and l r, ⟨hl, hr, hdisj⟩, p, q, hp, hpm, hq, hqm => by
    simp only [MTreeC.eval, Bool.and_eq_true, Bool.and_eq_false_iff] at hp hq
    have hpl : ∀ i ∈ l.vars, p i = true → l.eval (Function.update p i false) = false := fun i hi hpi => by
      have h0 := hpm i (by simp [MTreeC.vars, hi]) hpi
      have hrp := MTreeC.eval_congr r (Function.update p i false) p fun j hj =>
        Function.update_of_ne (fun he => by subst he; exact Finset.disjoint_left.1 hdisj hi hj) _ _
      simp only [MTreeC.eval, hrp, hp.2, Bool.and_true] at h0; exact h0
    have hpr : ∀ i ∈ r.vars, p i = true → r.eval (Function.update p i false) = false := fun i hi hpi => by
      have h0 := hpm i (by simp [MTreeC.vars, hi]) hpi
      have hlp := MTreeC.eval_congr l (Function.update p i false) p fun j hj =>
        Function.update_of_ne (fun he => by subst he; exact Finset.disjoint_right.1 hdisj hi hj) _ _
      simp only [MTreeC.eval, hlp, hp.1, Bool.true_and] at h0; exact h0
    rcases hq with hql | hqr
    · have hqr1 : ∀ i ∈ r.vars, q i = true := fun i hi => by
        by_contra hqf; have hqi : q i = false := by cases h : q i <;> simp_all
        have h0 := hqm i (by simp [MTreeC.vars, hi]) hqi
        have hle := MTreeC.eval_congr l (Function.update q i true) q fun j hj =>
          Function.update_of_ne (fun he => by subst he; exact Finset.disjoint_right.1 hdisj hi hj) _ _
        simp [MTreeC.eval, hle, hql] at h0
      have hqlm : ∀ i ∈ l.vars, q i = false → l.eval (Function.update q i true) = true := fun i hi hqi => by
        have h0 := hqm i (by simp [MTreeC.vars, hi]) hqi; simp only [MTreeC.eval, Bool.and_eq_true] at h0; exact h0.1
      have hfilt : ((l.vars ∪ r.vars).filter fun i => p i = true ∧ q i = false) = (l.vars.filter fun i => p i = true ∧ q i = false) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_union]; constructor
        · rintro ⟨hl' | hr', hp', hq'⟩
          · exact ⟨hl', hp', hq'⟩
          · have := hqr1 i hr'; rw [hq'] at this; cases this
        · rintro ⟨hl', hp', hq'⟩; exact ⟨Or.inl hl', hp', hq'⟩
      dsimp only [MTreeC.vars]; rw [hfilt]; exact MTreeC.ro_inter_card l hl p q hp.1 hpl hql hqlm
    · have hql1 : ∀ i ∈ l.vars, q i = true := fun i hi => by
        by_contra hqf; have hqi : q i = false := by cases h : q i <;> simp_all
        have h0 := hqm i (by simp [MTreeC.vars, hi]) hqi
        have hre := MTreeC.eval_congr r (Function.update q i true) q fun j hj =>
          Function.update_of_ne (fun he => by subst he; exact Finset.disjoint_left.1 hdisj hi hj) _ _
        simp [MTreeC.eval, hre, hqr] at h0
      have hqrm : ∀ i ∈ r.vars, q i = false → r.eval (Function.update q i true) = true := fun i hi hqi => by
        have h0 := hqm i (by simp [MTreeC.vars, hi]) hqi; simp only [MTreeC.eval, Bool.and_eq_true] at h0; exact h0.2
      have hfilt : ((l.vars ∪ r.vars).filter fun i => p i = true ∧ q i = false) = (r.vars.filter fun i => p i = true ∧ q i = false) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_union]; constructor
        · rintro ⟨hl' | hr', hp', hq'⟩
          · have := hql1 i hl'; rw [hq'] at this; cases this
          · exact ⟨hr', hp', hq'⟩
        · rintro ⟨hr', hp', hq'⟩; exact ⟨Or.inr hr', hp', hq'⟩
      dsimp only [MTreeC.vars]; rw [hfilt]; exact MTreeC.ro_inter_card r hr p q hp.2 hpr hqr hqrm
  | .or l r, ⟨hl, hr, hdisj⟩, p, q, hp, hpm, hq, hqm => by
    simp only [MTreeC.eval, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hq
    have hql : ∀ i ∈ l.vars, q i = false → l.eval (Function.update q i true) = true := fun i hi hqi => by
      have h0 := hqm i (by simp [MTreeC.vars, hi]) hqi
      have hrq := MTreeC.eval_congr r (Function.update q i true) q fun j hj =>
        Function.update_of_ne (fun he => by subst he; exact Finset.disjoint_left.1 hdisj hi hj) _ _
      simp only [MTreeC.eval, hrq, hq.2, Bool.or_false] at h0; exact h0
    have hqr : ∀ i ∈ r.vars, q i = false → r.eval (Function.update q i true) = true := fun i hi hqi => by
      have h0 := hqm i (by simp [MTreeC.vars, hi]) hqi
      have hlq := MTreeC.eval_congr l (Function.update q i true) q fun j hj =>
        Function.update_of_ne (fun he => by subst he; exact Finset.disjoint_right.1 hdisj hi hj) _ _
      simp only [MTreeC.eval, hlq, hq.1, Bool.false_or] at h0; exact h0
    rcases hp with hpl | hpr
    · have hpr0 : ∀ i ∈ r.vars, p i = false := fun i hi => by
        by_contra hpt; have hpi : p i = true := by cases h : p i <;> simp_all
        have h0 := hpm i (by simp [MTreeC.vars, hi]) hpi
        have hle := MTreeC.eval_congr l (Function.update p i false) p fun j hj =>
          Function.update_of_ne (fun he => by subst he; exact Finset.disjoint_right.1 hdisj hi hj) _ _
        simp [MTreeC.eval, hle, hpl] at h0
      have hplm : ∀ i ∈ l.vars, p i = true → l.eval (Function.update p i false) = false := fun i hi hpi => by
        have h0 := hpm i (by simp [MTreeC.vars, hi]) hpi; simp only [MTreeC.eval, Bool.or_eq_false_iff] at h0; exact h0.1
      have hfilt : ((l.vars ∪ r.vars).filter fun i => p i = true ∧ q i = false) = (l.vars.filter fun i => p i = true ∧ q i = false) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_union]; constructor
        · rintro ⟨hl' | hr', hp', hq'⟩
          · exact ⟨hl', hp', hq'⟩
          · have := hpr0 i hr'; rw [hp'] at this; cases this
        · rintro ⟨hl', hp', hq'⟩; exact ⟨Or.inl hl', hp', hq'⟩
      dsimp only [MTreeC.vars]; rw [hfilt]; exact MTreeC.ro_inter_card l hl p q hpl hplm hq.1 hql
    · have hpl0 : ∀ i ∈ l.vars, p i = false := fun i hi => by
        by_contra hpt; have hpi : p i = true := by cases h : p i <;> simp_all
        have h0 := hpm i (by simp [MTreeC.vars, hi]) hpi
        have hre := MTreeC.eval_congr r (Function.update p i false) p fun j hj =>
          Function.update_of_ne (fun he => by subst he; exact Finset.disjoint_left.1 hdisj hi hj) _ _
        simp [MTreeC.eval, hre, hpr] at h0
      have hprm : ∀ i ∈ r.vars, p i = true → r.eval (Function.update p i false) = false := fun i hi hpi => by
        have h0 := hpm i (by simp [MTreeC.vars, hi]) hpi; simp only [MTreeC.eval, Bool.or_eq_false_iff] at h0; exact h0.2
      have hfilt : ((l.vars ∪ r.vars).filter fun i => p i = true ∧ q i = false) = (r.vars.filter fun i => p i = true ∧ q i = false) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_union]; constructor
        · rintro ⟨hl' | hr', hp', hq'⟩
          · have := hpl0 i hl'; rw [hp'] at this; cases this
          · exact ⟨hr', hp', hq'⟩
        · rintro ⟨hr', hp', hq'⟩; exact ⟨Or.inr hr', hp', hq'⟩
      dsimp only [MTreeC.vars]; rw [hfilt]; exact MTreeC.ro_inter_card r hr p q hpr hprm hq.2 hqr

theorem MTreeC.no_ro_obs_on {n : ℕ} {g : (Fin n → Bool) → Bool} (T : MTreeC n) (hro : T.ro)
    (hT : ∀ x, T.eval x = g x) (S : Finset (Fin n)) (hsub : T.vars ⊆ S)
    (p q : Fin n → Bool)
    (hp : g p = true ∧ ∀ i ∈ S, p i = true → g (Function.update p i false) = false)
    (hq : g q = false ∧ ∀ i ∈ S, q i = false → g (Function.update q i true) = true)
    (hcard : 2 ≤ (S.filter fun i => p i = true ∧ q i = false).card) : False := by
  have h1 := MTreeC.ro_inter_card T hro p q
    (by rw [hT]; exact hp.1) (fun i hi hpi => by rw [hT]; exact hp.2 i (hsub hi) hpi)
    (by rw [hT]; exact hq.1) (fun i hi hqi => by rw [hT]; exact hq.2 i (hsub hi) hqi)
  have hfilt : (S.filter fun i => p i = true ∧ q i = false) ⊆ (T.vars.filter fun i => p i = true ∧ q i = false) := by
    intro i hi; simp only [Finset.mem_filter] at hi ⊢
    refine ⟨?_, hi.2⟩
    by_contra hni
    have he := MTreeC.eval_congr T p (Function.update p i false) fun j hj =>
      (Function.update_of_ne (fun h => by subst h; exact hni hj) _ _).symm
    rw [hT, hT, hp.1, hp.2 i hi.1 hi.2.1] at he; cases he
  have := Finset.card_le_card hfilt; omega

inductive NTree (n : ℕ) where
  | var (i : Fin n)
  | and (l r : NTree n)
  | or (l r : NTree n)
  | not (t : NTree n)

def NTree.eval {n : ℕ} : NTree n → (Fin n → Bool) → Bool
  | .var i, x => x i
  | .and l r, x => l.eval x && r.eval x
  | .or l r, x => l.eval x || r.eval x
  | .not t, x => !(t.eval x)

def NTree.vars {n : ℕ} : NTree n → Finset (Fin n)
  | .var i => {i}
  | .and l r => l.vars ∪ r.vars
  | .or l r => l.vars ∪ r.vars
  | .not t => t.vars

def NTree.ro {n : ℕ} : NTree n → Prop
  | .var _ => True
  | .and l r => l.ro ∧ r.ro ∧ Disjoint l.vars r.vars
  | .or l r => l.ro ∧ r.ro ∧ Disjoint l.vars r.vars
  | .not t => t.ro

def NTree.pol {n : ℕ} : NTree n → Fin n → Bool
  | .var _, _ => false
  | .and l r, i => if i ∈ l.vars then l.pol i else r.pol i
  | .or l r, i => if i ∈ l.vars then l.pol i else r.pol i
  | .not t, i => !(t.pol i)

theorem NTree.eval_congr {n : ℕ} : ∀ (t : NTree n) (x y : Fin n → Bool),
    (∀ i ∈ t.vars, x i = y i) → t.eval x = t.eval y
  | .var i, x, y, h => h i (by simp [NTree.vars])
  | .and l r, x, y, h => by
    simp only [NTree.eval]; rw [NTree.eval_congr l x y (fun i hi => h i (by simp [NTree.vars, hi])),
      NTree.eval_congr r x y (fun i hi => h i (by simp [NTree.vars, hi]))]
  | .or l r, x, y, h => by
    simp only [NTree.eval]; rw [NTree.eval_congr l x y (fun i hi => h i (by simp [NTree.vars, hi])),
      NTree.eval_congr r x y (fun i hi => h i (by simp [NTree.vars, hi]))]
  | .not t, x, y, h => by simp only [NTree.eval]; rw [NTree.eval_congr t x y h]

theorem NTree.ro_pol_mono {n : ℕ} : ∀ (t : NTree n), t.ro → ∀ i ∈ t.vars,
    (t.pol i = false → ∀ x, t.eval (Function.update x i false) ≤ t.eval (Function.update x i true)) ∧
    (t.pol i = true → ∀ x, t.eval (Function.update x i true) ≤ t.eval (Function.update x i false))
  | .var j, _, i, hi => by
    have hij : i = j := Finset.mem_singleton.1 hi; subst hij
    exact ⟨fun _ x => by simp [NTree.eval], fun h => by simp [NTree.pol] at h⟩
  | .not t, ht, i, hi => by
    obtain ⟨ih0, ih1⟩ := NTree.ro_pol_mono t ht i hi
    constructor
    · intro hp x; simp only [NTree.pol, Bool.not_eq_false'] at hp
      have h := ih1 hp x; simp only [NTree.eval]
      cases h1 : t.eval (Function.update x i false) <;> cases h2 : t.eval (Function.update x i true) <;> simp_all
    · intro hp x; simp only [NTree.pol, Bool.not_eq_true'] at hp
      have h := ih0 hp x; simp only [NTree.eval]
      cases h1 : t.eval (Function.update x i false) <;> cases h2 : t.eval (Function.update x i true) <;> simp_all
  | .and l r, ⟨hl, hr, hdisj⟩, i, hi => by
    rcases Finset.mem_union.1 hi with hil | hir
    · have hnr : i ∉ r.vars := Finset.disjoint_left.1 hdisj hil
      obtain ⟨ih0, ih1⟩ := NTree.ro_pol_mono l hl i hil
      have hr_eq : ∀ x, r.eval (Function.update x i false) = r.eval (Function.update x i true) := fun x =>
        NTree.eval_congr r _ _ fun j hj => by
          have hne : j ≠ i := fun h => by subst h; exact hnr hj
          simp [Function.update_of_ne hne]
      constructor
      · intro hp x; simp only [NTree.pol, hil, ite_true] at hp
        simp only [NTree.eval, hr_eq x]; exact bool_and_le_and (ih0 hp x) le_rfl
      · intro hp x; simp only [NTree.pol, hil, ite_true] at hp
        simp only [NTree.eval, hr_eq x]; exact bool_and_le_and (ih1 hp x) le_rfl
    · have hnl : i ∉ l.vars := Finset.disjoint_right.1 hdisj hir
      obtain ⟨ih0, ih1⟩ := NTree.ro_pol_mono r hr i hir
      have hl_eq : ∀ x, l.eval (Function.update x i false) = l.eval (Function.update x i true) := fun x =>
        NTree.eval_congr l _ _ fun j hj => by
          have hne : j ≠ i := fun h => by subst h; exact hnl hj
          simp [Function.update_of_ne hne]
      constructor
      · intro hp x; simp only [NTree.pol, hnl, ite_false] at hp
        simp only [NTree.eval, hl_eq x]; exact bool_and_le_and le_rfl (ih0 hp x)
      · intro hp x; simp only [NTree.pol, hnl, ite_false] at hp
        simp only [NTree.eval, hl_eq x]; exact bool_and_le_and le_rfl (ih1 hp x)
  | .or l r, ⟨hl, hr, hdisj⟩, i, hi => by
    rcases Finset.mem_union.1 hi with hil | hir
    · have hnr : i ∉ r.vars := Finset.disjoint_left.1 hdisj hil
      obtain ⟨ih0, ih1⟩ := NTree.ro_pol_mono l hl i hil
      have hr_eq : ∀ x, r.eval (Function.update x i false) = r.eval (Function.update x i true) := fun x =>
        NTree.eval_congr r _ _ fun j hj => by
          have hne : j ≠ i := fun h => by subst h; exact hnr hj
          simp [Function.update_of_ne hne]
      constructor
      · intro hp x; simp only [NTree.pol, hil, ite_true] at hp
        simp only [NTree.eval, hr_eq x]; exact bool_or_le_or (ih0 hp x) le_rfl
      · intro hp x; simp only [NTree.pol, hil, ite_true] at hp
        simp only [NTree.eval, hr_eq x]; exact bool_or_le_or (ih1 hp x) le_rfl
    · have hnl : i ∉ l.vars := Finset.disjoint_right.1 hdisj hir
      obtain ⟨ih0, ih1⟩ := NTree.ro_pol_mono r hr i hir
      have hl_eq : ∀ x, l.eval (Function.update x i false) = l.eval (Function.update x i true) := fun x =>
        NTree.eval_congr l _ _ fun j hj => by
          have hne : j ≠ i := fun h => by subst h; exact hnl hj
          simp [Function.update_of_ne hne]
      constructor
      · intro hp x; simp only [NTree.pol, hnl, ite_false] at hp
        simp only [NTree.eval, hl_eq x]; exact bool_or_le_or le_rfl (ih0 hp x)
      · intro hp x; simp only [NTree.pol, hnl, ite_false] at hp
        simp only [NTree.eval, hl_eq x]; exact bool_or_le_or le_rfl (ih1 hp x)

theorem NTree.ro_to_mtree {n : ℕ} : ∀ (t : NTree n), t.ro →
    ((∀ i ∈ t.vars, t.pol i = false) → ∃ m : MTreeC n, m.ro ∧ m.vars = t.vars ∧ ∀ x, m.eval x = t.eval x) ∧
    ((∀ i ∈ t.vars, t.pol i = true) → ∃ m : MTreeC n, m.ro ∧ m.vars = t.vars ∧ ∀ x, m.eval x = !(t.eval x))
  | .var i, _ => ⟨fun _ => ⟨.var i, trivial, rfl, fun _ => rfl⟩,
      fun h => by have := h i (by simp [NTree.vars]); simp [NTree.pol] at this⟩
  | .not t, ht => by
    obtain ⟨ih0, ih1⟩ := NTree.ro_to_mtree t ht
    constructor
    · intro h
      obtain ⟨m, hm1, hm2, hm3⟩ := ih1 fun i hi => by have := h i hi; simp [NTree.pol] at this; exact this
      exact ⟨m, hm1, hm2, fun x => hm3 x⟩
    · intro h
      obtain ⟨m, hm1, hm2, hm3⟩ := ih0 fun i hi => by have := h i hi; simp [NTree.pol] at this; exact this
      exact ⟨m, hm1, hm2, fun x => by simp [NTree.eval, hm3 x]⟩
  | .and l r, ⟨hl, hr, hdisj⟩ => by
    obtain ⟨l0, l1⟩ := NTree.ro_to_mtree l hl
    obtain ⟨r0, r1⟩ := NTree.ro_to_mtree r hr
    constructor
    · intro h
      obtain ⟨ml, hml1, hml2, hml3⟩ := l0 fun i hi => by have := h i (by simp [NTree.vars, hi]); simpa [NTree.pol, hi] using this
      obtain ⟨mr, hmr1, hmr2, hmr3⟩ := r0 fun i hi => by
        have hnl : i ∉ l.vars := Finset.disjoint_right.1 hdisj hi
        have := h i (by simp [NTree.vars, hi]); simpa [NTree.pol, hnl] using this
      exact ⟨.and ml mr, ⟨hml1, hmr1, by rw [hml2, hmr2]; exact hdisj⟩, by simp [MTreeC.vars, NTree.vars, hml2, hmr2],
        fun x => by simp [MTreeC.eval, NTree.eval, hml3, hmr3]⟩
    · intro h
      obtain ⟨ml, hml1, hml2, hml3⟩ := l1 fun i hi => by have := h i (by simp [NTree.vars, hi]); simpa [NTree.pol, hi] using this
      obtain ⟨mr, hmr1, hmr2, hmr3⟩ := r1 fun i hi => by
        have hnl : i ∉ l.vars := Finset.disjoint_right.1 hdisj hi
        have := h i (by simp [NTree.vars, hi]); simpa [NTree.pol, hnl] using this
      exact ⟨.or ml mr, ⟨hml1, hmr1, by rw [hml2, hmr2]; exact hdisj⟩, by simp [MTreeC.vars, NTree.vars, hml2, hmr2],
        fun x => by simp [MTreeC.eval, NTree.eval, hml3, hmr3, Bool.not_and]⟩
  | .or l r, ⟨hl, hr, hdisj⟩ => by
    obtain ⟨l0, l1⟩ := NTree.ro_to_mtree l hl
    obtain ⟨r0, r1⟩ := NTree.ro_to_mtree r hr
    constructor
    · intro h
      obtain ⟨ml, hml1, hml2, hml3⟩ := l0 fun i hi => by have := h i (by simp [NTree.vars, hi]); simpa [NTree.pol, hi] using this
      obtain ⟨mr, hmr1, hmr2, hmr3⟩ := r0 fun i hi => by
        have hnl : i ∉ l.vars := Finset.disjoint_right.1 hdisj hi
        have := h i (by simp [NTree.vars, hi]); simpa [NTree.pol, hnl] using this
      exact ⟨.or ml mr, ⟨hml1, hmr1, by rw [hml2, hmr2]; exact hdisj⟩, by simp [MTreeC.vars, NTree.vars, hml2, hmr2],
        fun x => by simp [MTreeC.eval, NTree.eval, hml3, hmr3]⟩
    · intro h
      obtain ⟨ml, hml1, hml2, hml3⟩ := l1 fun i hi => by have := h i (by simp [NTree.vars, hi]); simpa [NTree.pol, hi] using this
      obtain ⟨mr, hmr1, hmr2, hmr3⟩ := r1 fun i hi => by
        have hnl : i ∉ l.vars := Finset.disjoint_right.1 hdisj hi
        have := h i (by simp [NTree.vars, hi]); simpa [NTree.pol, hnl] using this
      exact ⟨.and ml mr, ⟨hml1, hmr1, by rw [hml2, hmr2]; exact hdisj⟩, by simp [MTreeC.vars, NTree.vars, hml2, hmr2],
        fun x => by simp [MTreeC.eval, NTree.eval, hml3, hmr3, Bool.not_or]⟩

def toNTreeK {n m : ℕ} (D : CDag n m) (hn : 0 < n) : ℕ → (ℕ → NTree n)
  | 0 => fun w => if h : w < n then .var ⟨w, h⟩ else .var ⟨0, hn⟩
  | k + 1 =>
    let prev := toNTreeK D hn k
    if hk : k < m then
      let j : Fin m := ⟨k, hk⟩
      let t := if D.op j = 0 then .and (prev (D.s1 j)) (prev (D.s2 j))
               else if D.op j = 1 then .or (prev (D.s1 j)) (prev (D.s2 j))
               else .not (prev (D.s1 j))
      fun w => if w = n + k then t else prev w
    else prev

theorem toNTreeK_eval {n m : ℕ} (D : CDag n m) (hn : 0 < n) (x : Fin n → Bool) :
    ∀ k ≤ m, ∀ w < n + k, (toNTreeK D hn k w).eval x = D.evalK x k w := by
  intro k; induction k with
  | zero =>
    intro _ w hw
    have hw' : w < n := by omega
    simp [toNTreeK, CDag.evalK, NTree.eval, hw']
  | succ k ih =>
    intro hk w hw; have hkm : k < m := by omega
    simp only [toNTreeK, CDag.evalK, hkm, dite_true]
    split_ifs with hwk h0 h1
    · simp only [NTree.eval, gateApply, h0, ite_true]
      rw [ih (by omega) _ (D.hs1 ⟨k, hkm⟩), ih (by omega) _ (D.hs2 ⟨k, hkm⟩)]
    · simp only [NTree.eval, gateApply, h0, ite_false]; simp only [h1, ite_true]
      rw [ih (by omega) _ (D.hs1 ⟨k, hkm⟩), ih (by omega) _ (D.hs2 ⟨k, hkm⟩)]
    · simp only [NTree.eval, gateApply, h0, h1, ite_false]
      rw [ih (by omega) _ (D.hs1 ⟨k, hkm⟩)]
    · exact ih (by omega) w (by omega)

def Unread {n m : ℕ} (D : CDag n m) (k w : ℕ) : Prop :=
  w < n + k ∧ ∀ j : Fin m, j.val < k → D.s1 j ≠ w ∧ D.s2 j ≠ w

theorem fanout_le1_uniq {n m : ℕ} (D : CDag n m) {w : ℕ} (hfo : fanout D w ≤ 1)
    {j₁ j₂ : Fin m} (h₁ : D.s1 j₁ = w ∨ (D.op j₁ ≠ 2 ∧ D.s2 j₁ = w))
    (h₂ : D.s1 j₂ = w ∨ (D.op j₂ ≠ 2 ∧ D.s2 j₂ = w)) : j₁ = j₂ := by
  by_contra hne
  have hm1 : (j₁ ∈ Finset.univ.filter fun j : Fin m => D.s1 j = w) ∨
      (j₁ ∈ Finset.univ.filter fun j : Fin m => D.op j ≠ 2 ∧ D.s2 j = w) := by
    rcases h₁ with h₁ | ⟨ho, h₁⟩
    · exact Or.inl (by simp [h₁])
    · exact Or.inr (by simp [ho, h₁])
  have hm2 : (j₂ ∈ Finset.univ.filter fun j : Fin m => D.s1 j = w) ∨
      (j₂ ∈ Finset.univ.filter fun j : Fin m => D.op j ≠ 2 ∧ D.s2 j = w) := by
    rcases h₂ with h₂ | ⟨ho, h₂⟩
    · exact Or.inl (by simp [h₂])
    · exact Or.inr (by simp [ho, h₂])
  unfold fanout at hfo
  rcases hm1 with a1 | a1 <;> rcases hm2 with a2 | a2
  · have := Finset.one_lt_card.2 ⟨j₁, a1, j₂, a2, hne⟩; omega
  · have := Finset.card_pos.2 ⟨j₁, a1⟩; have := Finset.card_pos.2 ⟨j₂, a2⟩; omega
  · have := Finset.card_pos.2 ⟨j₂, a2⟩; have := Finset.card_pos.2 ⟨j₁, a1⟩; omega
  · have := Finset.one_lt_card.2 ⟨j₁, a1, j₂, a2, hne⟩; omega

theorem toNTreeK_ro_inv {n m : ℕ} (D : CDag n m) (hn : 0 < n)
    (hfo : ∀ w < n + m - 1, fanout D w ≤ 1) :
    ∀ k ≤ m, (∀ w < n + k, (toNTreeK D hn k w).ro) ∧
      (∀ a b, Unread D k a → Unread D k b → a ≠ b → Disjoint (toNTreeK D hn k a).vars (toNTreeK D hn k b).vars) := by
  have hread_imp : ∀ (j : Fin m) (w : ℕ), (D.s1 j = w ∨ D.s2 j = w) → (D.s1 j = w ∨ (D.op j ≠ 2 ∧ D.s2 j = w)) := by
    intro j w h; rcases h with h | h
    · exact Or.inl h
    · rcases D.hord j with ⟨_, heq⟩ | ⟨hop, _⟩
      · exact Or.inl (heq.trans h)
      · exact Or.inr ⟨hop, h⟩
  intro k; induction k with
  | zero =>
    intro _; refine ⟨fun w hw => ?_, ?_⟩
    · have hw' : w < n := by omega
      simp [toNTreeK, hw', NTree.ro]
    · intro a b ha hb hne
      have ha' : a < n := by have := ha.1; omega
      have hb' : b < n := by have := hb.1; omega
      simp only [toNTreeK, ha', hb', dite_true, NTree.vars, Finset.disjoint_singleton]
      intro he; exact hne (congrArg Fin.val he)
  | succ k ih =>
    intro hk; obtain ⟨ih_ro, ih_disj⟩ := ih (by omega); have hkm : k < m := by omega
    let j : Fin m := ⟨k, hkm⟩
    have hs1_unr : Unread D k (D.s1 j) := ⟨D.hs1 j, fun g hg => by
      have hne : g ≠ j := fun he => by have := congrArg Fin.val he; dsimp [j] at this; omega
      exact ⟨fun h => hne (fanout_le1_uniq D (hfo _ (by have := D.hs1 j; omega)) (Or.inl h) (Or.inl rfl)),
             fun h => hne (fanout_le1_uniq D (hfo _ (by have := D.hs1 j; omega)) (hread_imp g _ (Or.inr h)) (Or.inl rfl))⟩⟩
    have hs2_unr : D.op j ≠ 2 → Unread D k (D.s2 j) := fun hop => ⟨D.hs2 j, fun g hg => by
      have hne : g ≠ j := fun he => by have := congrArg Fin.val he; dsimp [j] at this; omega
      exact ⟨fun h => hne (fanout_le1_uniq D (hfo _ (by have := D.hs2 j; omega)) (Or.inl h) (Or.inr ⟨hop, rfl⟩)),
             fun h => hne (fanout_le1_uniq D (hfo _ (by have := D.hs2 j; omega)) (hread_imp g _ (Or.inr h)) (Or.inr ⟨hop, rfl⟩))⟩⟩
    have to_prev : ∀ u, Unread D (k + 1) u → u ≠ n + k → Unread D k u ∧ u ≠ D.s1 j ∧ u ≠ D.s2 j := fun u hu hune => by
      have hlt : u < n + k := by have := hu.1; omega
      have hnotj := hu.2 j (by dsimp [j]; omega)
      exact ⟨⟨hlt, fun g hg => hu.2 g (by omega)⟩, Ne.symm hnotj.1, Ne.symm hnotj.2⟩
    have hvars_sub : (toNTreeK D hn (k + 1) (n + k)).vars ⊆
        (toNTreeK D hn k (D.s1 j)).vars ∪ (if D.op j = 2 then ∅ else (toNTreeK D hn k (D.s2 j)).vars) := by
      simp only [toNTreeK, hkm, dite_true, ite_true]
      by_cases h2 : D.op j = 2
      · have h0 : D.op j ≠ 0 := by rw [h2]; decide
        have h1 : D.op j ≠ 1 := by rw [h2]; decide
        simp [j, h2, NTree.vars]
      · simp only [h2, ite_false]
        by_cases h0 : D.op j = 0
        · simp [j, h0, NTree.vars]
        · have h1 : D.op j = 1 := fin3_eq_one h0 h2
          simp [j, h1, NTree.vars]
    constructor
    · intro w hw; by_cases hwk : w = n + k
      · subst hwk; simp only [toNTreeK, hkm, dite_true, ite_true]
        split_ifs with h0 h1
        · have hop : D.op j ≠ 2 := by intro h2; rw [h0] at h2; cases h2
          have h12 : D.s1 j ≠ D.s2 j := by
            rcases D.hord j with ⟨h2, _⟩ | ⟨_, hlt⟩
            · exact absurd h2 hop
            · omega
          exact ⟨ih_ro _ (D.hs1 j), ih_ro _ (D.hs2 j), ih_disj _ _ hs1_unr (hs2_unr hop) h12⟩
        · have hop : D.op j ≠ 2 := by intro h2; rw [h1] at h2; cases h2
          have h12 : D.s1 j ≠ D.s2 j := by
            rcases D.hord j with ⟨h2, _⟩ | ⟨_, hlt⟩
            · exact absurd h2 hop
            · omega
          exact ⟨ih_ro _ (D.hs1 j), ih_ro _ (D.hs2 j), ih_disj _ _ hs1_unr (hs2_unr hop) h12⟩
        · exact ih_ro _ (D.hs1 j)
      · simp only [toNTreeK, hkm, dite_true, hwk, ite_false]; exact ih_ro w (by omega)
    · intro a b ha hb hne
      have hdisj_new : ∀ u, Unread D (k + 1) u → u ≠ n + k → Disjoint (toNTreeK D hn (k + 1) (n + k)).vars (toNTreeK D hn k u).vars := by
        intro u hu hune
        obtain ⟨hu0, hu1, hu2⟩ := to_prev u hu hune
        apply Finset.disjoint_of_subset_left hvars_sub
        apply Finset.disjoint_union_left.2
        refine ⟨ih_disj _ _ hs1_unr hu0 (Ne.symm hu1), ?_⟩
        split_ifs with h2
        · exact Finset.disjoint_empty_left _
        · exact ih_disj _ _ (hs2_unr h2) hu0 (Ne.symm hu2)
      by_cases hak : a = n + k
      · subst hak; have hbk : b ≠ n + k := Ne.symm hne
        have hbeq : toNTreeK D hn (k + 1) b = toNTreeK D hn k b := by simp [toNTreeK, hkm, hbk]
        rw [hbeq]; exact hdisj_new b hb hbk
      · by_cases hbk : b = n + k
        · subst hbk
          have haeq : toNTreeK D hn (k + 1) a = toNTreeK D hn k a := by simp [toNTreeK, hkm, hak]
          rw [haeq]; exact (hdisj_new a ha hak).symm
        · obtain ⟨ha0, _, _⟩ := to_prev a ha hak
          obtain ⟨hb0, _, _⟩ := to_prev b hb hbk
          simp only [toNTreeK, hkm, dite_true, hak, hbk, ite_false]
          exact ih_disj a b ha0 hb0 hne

theorem no_ro_cdag_mono {n m : ℕ} {f : (Fin n → Bool) → Bool}
    (D : CDag n m) (hn : 0 < n) (hm : 1 ≤ m) (hD : ∀ x, D.eval x = f x)
    (hfo : ∀ w < n + m - 1, fanout D w ≤ 1)
    (hmono : IsMono f) (hess : ∀ i : Fin n, Ess f i)
    (p q : Fin n → Bool) (hp : IsMinterm f p) (hq : IsMaxterm f q)
    (hcard : 2 ≤ (Finset.univ.filter fun i : Fin n => p i = true ∧ q i = false).card) : False := by
  let T := toNTreeK D hn m (n + m - 1)
  have hTev : ∀ x, T.eval x = f x := fun x => (toNTreeK_eval D hn x m le_rfl (n + m - 1) (by omega)).trans (hD x)
  have hTro : T.ro := (toNTreeK_ro_inv D hn hfo m le_rfl).1 (n + m - 1) (by omega)
  have hvars : T.vars = Finset.univ := by
    ext i; simp only [Finset.mem_univ, iff_true]; by_contra hni
    obtain ⟨x, hx⟩ := hess i
    have he := NTree.eval_congr T x (Function.update x i (!(x i))) fun j hj =>
      (Function.update_of_ne (fun h => by subst h; exact hni hj) _ _).symm
    rw [hTev, hTev] at he; exact hx he
  have hpol : ∀ i ∈ T.vars, T.pol i = false := fun i hi => by
    cases hpi : T.pol i
    · rfl
    · exfalso; obtain ⟨x, hx⟩ := hess i
      have h1 := (NTree.ro_pol_mono T hTro i hi).2 hpi x
      rw [hTev, hTev] at h1
      have h2 := hmono x i
      have heq : f (Function.update x i false) = f (Function.update x i true) := le_antisymm h2 h1
      cases hxi : x i
      · have : Function.update x i false = x := by
          ext j; by_cases hji : j = i
          · subst hji; simp [hxi]
          · simp [Function.update_of_ne hji]
        rw [hxi] at hx; rw [this] at heq; exact hx heq
      · have : Function.update x i true = x := by
          ext j; by_cases hji : j = i
          · subst hji; simp [hxi]
          · simp [Function.update_of_ne hji]
        rw [hxi] at hx; rw [this] at heq; exact hx heq.symm
  obtain ⟨M, hMro, _, hMev⟩ := (NTree.ro_to_mtree T hTro).1 hpol
  exact MTreeC.no_ro_obs_on M hMro (fun x => (hMev x).trans (hTev x)) Finset.univ (Finset.subset_univ _) p q
    ⟨hp.1, fun i _ => hp.2 i⟩ ⟨hq.1, fun i _ => hq.2 i⟩ hcard

theorem no_ro_cdag_anti {n m : ℕ} {f : (Fin n → Bool) → Bool}
    (D : CDag n m) (hn : 0 < n) (hm : 1 ≤ m) (hD : ∀ x, D.eval x = f x)
    (hfo : ∀ w < n + m - 1, fanout D w ≤ 1)
    (hanti : IsAnti f) (hess : ∀ i : Fin n, Ess f i)
    (p q : Fin n → Bool) (hp : IsMinterm (fun x => !(f x)) p) (hq : IsMaxterm (fun x => !(f x)) q)
    (hcard : 2 ≤ (Finset.univ.filter fun i : Fin n => p i = true ∧ q i = false).card) : False := by
  let T := toNTreeK D hn m (n + m - 1)
  have hTev : ∀ x, T.eval x = f x := fun x => (toNTreeK_eval D hn x m le_rfl (n + m - 1) (by omega)).trans (hD x)
  have hTro : T.ro := (toNTreeK_ro_inv D hn hfo m le_rfl).1 (n + m - 1) (by omega)
  have hvars : T.vars = Finset.univ := by
    ext i; simp only [Finset.mem_univ, iff_true]; by_contra hni
    obtain ⟨x, hx⟩ := hess i
    have he := NTree.eval_congr T x (Function.update x i (!(x i))) fun j hj =>
      (Function.update_of_ne (fun h => by subst h; exact hni hj) _ _).symm
    rw [hTev, hTev] at he; exact hx he
  have hpol : ∀ i ∈ T.vars, T.pol i = true := fun i hi => by
    cases hpi : T.pol i
    · exfalso; obtain ⟨x, hx⟩ := hess i
      have h1 := (NTree.ro_pol_mono T hTro i hi).1 hpi x
      rw [hTev, hTev] at h1
      have h2 := hanti x i
      have heq : f (Function.update x i false) = f (Function.update x i true) := le_antisymm h1 h2
      cases hxi : x i
      · have : Function.update x i false = x := by
          ext j; by_cases hji : j = i
          · subst hji; simp [hxi]
          · simp [Function.update_of_ne hji]
        rw [hxi] at hx; rw [this] at heq; exact hx heq
      · have : Function.update x i true = x := by
          ext j; by_cases hji : j = i
          · subst hji; simp [hxi]
          · simp [Function.update_of_ne hji]
        rw [hxi] at hx; rw [this] at heq; exact hx heq.symm
    · rfl
  obtain ⟨M, hMro, _, hMev⟩ := (NTree.ro_to_mtree T hTro).2 hpol
  exact MTreeC.no_ro_obs_on M hMro (fun x => (hMev x).trans (by rw [hTev])) Finset.univ (Finset.subset_univ _) p q
    ⟨hp.1, fun i _ => hp.2 i⟩ ⟨hq.1, fun i _ => hq.2 i⟩ hcard

theorem fanout_le1_of_sum_eq {n m : ℕ} (D : CDag n m)
    (hpos : ∀ w < n + m - 1, 1 ≤ fanout D w)
    (hsum : (Finset.range (n + m - 1)).sum (fanout D) = n + m - 1) :
    ∀ w < n + m - 1, fanout D w ≤ 1 := by
  intro w hw; by_contra hgt
  have hsplit : (Finset.range (n + m - 1)).sum (fanout D) = fanout D w + ((Finset.range (n + m - 1)).erase w).sum (fanout D) := (Finset.add_sum_erase _ _ (Finset.mem_range.2 hw)).symm
  have hrest : ((Finset.range (n + m - 1)).erase w).card ≤ ((Finset.range (n + m - 1)).erase w).sum (fanout D) := by
    calc ((Finset.range (n + m - 1)).erase w).card = ((Finset.range (n + m - 1)).erase w).sum (fun _ => 1) := by simp
      _ ≤ ((Finset.range (n + m - 1)).erase w).sum (fanout D) :=
        Finset.sum_le_sum fun u hu => hpos u (Finset.mem_range.1 (Finset.mem_of_mem_erase hu))
  have hcard_e : ((Finset.range (n + m - 1)).erase w).card = n + m - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.2 hw), Finset.card_range]; omega
  omega

theorem reduce_mono_n_to_fo2 {n : ℕ} (f : (Fin n → Bool) → Bool) (hn : 2 ≤ n)
    (hmono : IsMono f) (hess : ∀ i : Fin n, Ess f i)
    (p q : Fin n → Bool) (hp : IsMinterm f p) (hq : IsMaxterm f q)
    (hcard : 2 ≤ (Finset.univ.filter fun i : Fin n => p i = true ∧ q i = false).card)
    (ht : HasCircuitSize n f n) :
    ∃ M : CDag n n, notCount M = 0 ∧ (∀ w < 2 * n - 1, 1 ≤ fanout M w) ∧
      (∀ x, M.eval x = f x) ∧ (∀ m' < n, ∀ M' : CDag n m', notCount M' = 0 → ¬ ∀ x, M'.eval x = f x) := by
  obtain ⟨m, hm_le, hm1, D, hD, hmin⟩ := exists_min_cdag hn hess (hasClean_of_hasCircuitSize hess hn ht)
  have hpos := fanout_pos_of_min D hm1 hD hmin hess
  have hsum := sum_fanout D hm1
  have hge : n + m - 1 ≤ (Finset.range (n + m - 1)).sum (fanout D) := by
    calc n + m - 1 = (Finset.range (n + m - 1)).sum (fun _ => 1) := by simp
      _ ≤ _ := Finset.sum_le_sum fun w hw => hpos w (Finset.mem_range.1 hw)
  by_cases heq_sum : (Finset.range (n + m - 1)).sum (fanout D) = n + m - 1
  · exact False.elim (no_ro_cdag_mono D (by omega) hm1 hD (fanout_le1_of_sum_eq D hpos heq_sum) hmono hess p q hp hq hcard)
  · have hmn : m = n := by omega
    have hu0 : notCount D = 0 := by omega
    subst hmn
    refine ⟨D, hu0, ?_, hD, fun m' hm' M' _ hM' => hmin m' hm' M' hM'⟩
    intro w hw; exact hpos w (by omega)

theorem reduce_anti_n1_to_fo2 {n : ℕ} (f : (Fin n → Bool) → Bool) (hn : 2 ≤ n)
    (hanti : IsAnti f) (hess : ∀ i : Fin n, Ess f i)
    (hf0 : f (fun _ => false) = true) (hf1 : f (fun _ => true) = false)
    (p q : Fin n → Bool)
    (hp : IsMinterm (fun x => !(f x)) p) (hq : IsMaxterm (fun x => !(f x)) q)
    (hcard : 2 ≤ (Finset.univ.filter fun i : Fin n => p i = true ∧ q i = false).card)
    (ht : HasCircuitSize n f (n + 1)) :
    ∃ M : CDag n n, notCount M = 0 ∧ (∀ w < 2 * n - 1, 1 ≤ fanout M w) ∧
      (∀ x, M.eval x = !(f x)) ∧ (∀ m' < n, ∀ M' : CDag n m', notCount M' = 0 → ¬ ∀ x, M'.eval x = !(f x)) := by
  obtain ⟨m, hm_le, hm1, D, hD, hmin⟩ := exists_min_cdag hn hess (hasClean_of_hasCircuitSize hess hn ht)
  have hpos := fanout_pos_of_min D hm1 hD hmin hess
  have hsum := sum_fanout D hm1
  have hge : n + m - 1 ≤ (Finset.range (n + m - 1)).sum (fanout D) := by
    calc n + m - 1 = (Finset.range (n + m - 1)).sum (fun _ => 1) := by simp
      _ ≤ _ := Finset.sum_le_sum fun w hw => hpos w (Finset.mem_range.1 hw)
  have hu1 := notCount_pos_of_f0_true D hm1 hD hf0
  by_cases heq_sum : (Finset.range (n + m - 1)).sum (fanout D) = n + m - 1
  · exact False.elim (no_ro_cdag_anti D (by omega) hm1 hD (fanout_le1_of_sum_eq D hpos heq_sum) hanti hess p q hp hq hcard)
  · have hu_eq : notCount D = 1 := by omega
    obtain ⟨m', hm'le, hm'1, M, hMno, hMev⟩ := one_not_top D hm1 hn hD hess hf0 hf1 hu_eq
    have hess_not : ∀ i : Fin n, Ess (fun x => !(f x)) i := fun i => by
      obtain ⟨x, hx⟩ := hess i
      exact ⟨x, fun he => hx (by cases f x <;> cases f (Function.update x i (!(x i))) <;> simp_all)⟩
    have hmono_not : IsMono (fun x => !(f x)) := fun x i => by
      have := hanti x i; cases h1 : f (Function.update x i false) <;> cases h2 : f (Function.update x i true) <;> simp_all
    obtain ⟨m₂, hm₂_le, hm₂1, M₂, hM₂no, hM₂ev, hminM⟩ :=
      exists_min_mono_cdag hn hess_not ⟨m', by omega, hm'1, M, hMno, hMev⟩
    have hpos2 := fanout_pos_of_mono_min M₂ hm₂1 hM₂no hM₂ev hminM hess_not
    have hsum2 := sum_fanout M₂ hm₂1
    have hge2 : n + m₂ - 1 ≤ (Finset.range (n + m₂ - 1)).sum (fanout M₂) := by
      calc n + m₂ - 1 = (Finset.range (n + m₂ - 1)).sum (fun _ => 1) := by simp
        _ ≤ _ := Finset.sum_le_sum fun w hw => hpos2 w (Finset.mem_range.1 hw)
    by_cases heq2 : (Finset.range (n + m₂ - 1)).sum (fanout M₂) = n + m₂ - 1
    · exact False.elim (no_ro_cdag_mono M₂ (by omega) hm₂1 hM₂ev (fanout_le1_of_sum_eq M₂ hpos2 heq2) hmono_not hess_not p q hp hq hcard)
    · have hm₂n : m₂ = n := by omega
      subst hm₂n
      refine ⟨M₂, hM₂no, fun w hw => hpos2 w (by omega), hM₂ev, hminM⟩

theorem fo2_unique {n : ℕ} (M : CDag n n) (hn : 1 ≤ n) (hno : notCount M = 0)
    (hpos : ∀ w < 2 * n - 1, 1 ≤ fanout M w) :
    ∃ wstar < 2 * n - 1, fanout M wstar = 2 ∧ ∀ w < 2 * n - 1, w ≠ wstar → fanout M w = 1 := by
  have hsum : (Finset.range (2 * n - 1)).sum (fanout M) = 2 * n := by
    have := sum_fanout M hn; rw [show n + n - 1 = 2 * n - 1 by omega] at this; omega
  have hex : ∃ w ∈ Finset.range (2 * n - 1), 2 ≤ fanout M w := by
    by_contra hall; push Not at hall
    have hle : (Finset.range (2 * n - 1)).sum (fanout M) ≤ 2 * n - 1 := by
      calc (Finset.range (2 * n - 1)).sum (fanout M) ≤ (Finset.range (2 * n - 1)).sum (fun _ => 1) :=
            Finset.sum_le_sum fun w hw => by have := hall w hw; omega
        _ = 2 * n - 1 := by simp
    omega
  obtain ⟨wstar, hwstar, hge2⟩ := hex
  have hsplit : (Finset.range (2 * n - 1)).sum (fanout M) = fanout M wstar + ((Finset.range (2 * n - 1)).erase wstar).sum (fanout M) := (Finset.add_sum_erase _ _ hwstar).symm
  have hrest_ge : ((Finset.range (2 * n - 1)).erase wstar).card ≤ ((Finset.range (2 * n - 1)).erase wstar).sum (fanout M) := by
    calc ((Finset.range (2 * n - 1)).erase wstar).card = ((Finset.range (2 * n - 1)).erase wstar).sum (fun _ => 1) := by simp
      _ ≤ _ := Finset.sum_le_sum fun u hu => hpos u (Finset.mem_range.1 (Finset.mem_of_mem_erase hu))
  have hcard_e : ((Finset.range (2 * n - 1)).erase wstar).card = 2 * n - 2 := by
    rw [Finset.card_erase_of_mem hwstar, Finset.card_range]; omega
  have hfo_eq : fanout M wstar = 2 := by omega
  have hrest_eq : ((Finset.range (2 * n - 1)).erase wstar).sum (fanout M) = 2 * n - 2 := by omega
  refine ⟨wstar, Finset.mem_range.1 hwstar, hfo_eq, fun w hw hne => ?_⟩
  have hwmem : w ∈ (Finset.range (2 * n - 1)).erase wstar := Finset.mem_erase.2 ⟨hne, Finset.mem_range.2 hw⟩
  have hsp2 : ((Finset.range (2 * n - 1)).erase wstar).sum (fanout M) = fanout M w + (((Finset.range (2 * n - 1)).erase wstar).erase w).sum (fanout M) := (Finset.add_sum_erase _ _ hwmem).symm
  have hr2 : (((Finset.range (2 * n - 1)).erase wstar).erase w).card ≤ (((Finset.range (2 * n - 1)).erase wstar).erase w).sum (fanout M) := by
    calc (((Finset.range (2 * n - 1)).erase wstar).erase w).card = (((Finset.range (2 * n - 1)).erase wstar).erase w).sum (fun _ => 1) := by simp
      _ ≤ _ := Finset.sum_le_sum fun u hu => hpos u (Finset.mem_range.1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu)))
  have hc2 : (((Finset.range (2 * n - 1)).erase wstar).erase w).card = 2 * n - 3 := by
    rw [Finset.card_erase_of_mem hwmem, hcard_e]; omega
  have h1 := hpos w hw
  omega

def toFixTreeK {n m : ℕ} (D : CDag n m) (wstar : ℕ) (b : Bool) : ℕ → (ℕ → MTreeC n)
  | 0 => fun w => if w = wstar then .const b else if h : w < n then .var ⟨w, h⟩ else .const false
  | k + 1 =>
    let prev := toFixTreeK D wstar b k
    if hk : k < m then
      let j : Fin m := ⟨k, hk⟩
      let t := if n + k = wstar then .const b
               else if D.op j = 0 then .and (prev (D.s1 j)) (prev (D.s2 j))
               else .or (prev (D.s1 j)) (prev (D.s2 j))
      fun w => if w = n + k then t else prev w
    else prev

theorem toFixTreeK_eval {n m : ℕ} (D : CDag n m) (hno : ∀ j : Fin m, D.op j ≠ 2)
    (wstar : ℕ) (b : Bool) (x : Fin n → Bool) :
    ∀ k ≤ m, ∀ w < n + k, (toFixTreeK D wstar b k w).eval x = evalFixW D wstar b x k w := by
  intro k; induction k with
  | zero =>
    intro _ w hw; have hw' : w < n := by omega
    simp only [toFixTreeK, evalFixW, hw', dite_true]; split_ifs <;> rfl
  | succ k ih =>
    intro hk w hw; have hkm : k < m := by omega
    simp only [toFixTreeK, evalFixW, hkm, dite_true]
    split_ifs with hwk hst h0
    · rfl
    · simp only [MTreeC.eval, gateApply, h0, ite_true]
      rw [ih (by omega) _ (D.hs1 ⟨k, hkm⟩), ih (by omega) _ (D.hs2 ⟨k, hkm⟩)]
    · have h1 : D.op ⟨k, hkm⟩ = 1 := fin3_eq_one h0 (hno ⟨k, hkm⟩)
      simp only [MTreeC.eval, gateApply, h1]
      have h10 : ¬ ((1 : Fin 3) = 0) := by decide
      simp only [h10, ite_false, ite_true]
      rw [ih (by omega) _ (D.hs1 ⟨k, hkm⟩), ih (by omega) _ (D.hs2 ⟨k, hkm⟩)]
    · exact ih (by omega) w (by omega)

def UnreadEx {n m : ℕ} (D : CDag n m) (wstar k w : ℕ) : Prop :=
  w < n + k ∧ (w = wstar ∨ ∀ j : Fin m, j.val < k → D.s1 j ≠ w ∧ D.s2 j ≠ w)

theorem toFixTreeK_vars_wstar {n m : ℕ} (D : CDag n m) (wstar : ℕ) (b : Bool) :
    ∀ k ≤ m, wstar < n + k → (toFixTreeK D wstar b k wstar).vars = ∅ := by
  intro k; induction k with
  | zero => intro _ _; simp [toFixTreeK, MTreeC.vars]
  | succ k ih =>
    intro hk hw; have hkm : k < m := by omega
    by_cases hst : n + k = wstar
    · rw [← hst]; simp [toFixTreeK, hkm, MTreeC.vars]
    · simp only [toFixTreeK, hkm, dite_true, show wstar ≠ n + k by omega, ite_false]
      exact ih (by omega) (by omega)

theorem toFixTreeK_ro_inv {n m : ℕ} (D : CDag n m) (hno : ∀ j : Fin m, D.op j ≠ 2)
    (wstar : ℕ) (b : Bool) (hfo : ∀ w < n + m - 1, w ≠ wstar → fanout D w ≤ 1) :
    ∀ k ≤ m, (∀ w < n + k, (toFixTreeK D wstar b k w).ro) ∧
      (∀ a b', UnreadEx D wstar k a → UnreadEx D wstar k b' → a ≠ b' →
        Disjoint (toFixTreeK D wstar b k a).vars (toFixTreeK D wstar b k b').vars) := by
  have huniq : ∀ w < n + m - 1, w ≠ wstar → ∀ j₁ j₂ : Fin m,
      (D.s1 j₁ = w ∨ D.s2 j₁ = w) → (D.s1 j₂ = w ∨ D.s2 j₂ = w) → j₁ = j₂ := fun w hw hne j₁ j₂ h₁ h₂ =>
    fanout_le1_uniq D (hfo w hw hne)
      (h₁.elim Or.inl fun h => Or.inr ⟨hno j₁, h⟩) (h₂.elim Or.inl fun h => Or.inr ⟨hno j₂, h⟩)
  intro k; induction k with
  | zero =>
    intro _; refine ⟨fun w hw => ?_, ?_⟩
    · have hw' : w < n := by omega
      simp only [toFixTreeK, hw', dite_true]; split_ifs <;> trivial
    · intro a c ha hc hne
      have ha' : a < n := by have := ha.1; omega
      have hc' : c < n := by have := hc.1; omega
      simp only [toFixTreeK, ha', hc', dite_true]
      split_ifs with h1 h2
      · simp [MTreeC.vars]
      · simp [MTreeC.vars]
      · simp [MTreeC.vars]
      · simp only [MTreeC.vars, Finset.disjoint_singleton]; intro he; exact hne (congrArg Fin.val he)
  | succ k ih =>
    intro hk; obtain ⟨ih_ro, ih_disj⟩ := ih (by omega); have hkm : k < m := by omega
    let j : Fin m := ⟨k, hkm⟩
    have hs1_unr : UnreadEx D wstar k (D.s1 j) := ⟨D.hs1 j, by
      by_cases hst : D.s1 j = wstar
      · exact Or.inl hst
      · right; intro g hg
        have hne : g ≠ j := fun he => by have := congrArg Fin.val he; dsimp [j] at this; omega
        exact ⟨fun h => hne (huniq _ (by have := D.hs1 j; omega) hst g j (Or.inl h) (Or.inl rfl)),
               fun h => hne (huniq _ (by have := D.hs1 j; omega) hst g j (Or.inr h) (Or.inl rfl))⟩⟩
    have hs2_unr : UnreadEx D wstar k (D.s2 j) := ⟨D.hs2 j, by
      by_cases hst : D.s2 j = wstar
      · exact Or.inl hst
      · right; intro g hg
        have hne : g ≠ j := fun he => by have := congrArg Fin.val he; dsimp [j] at this; omega
        exact ⟨fun h => hne (huniq _ (by have := D.hs2 j; omega) hst g j (Or.inl h) (Or.inr rfl)),
               fun h => hne (huniq _ (by have := D.hs2 j; omega) hst g j (Or.inr h) (Or.inr rfl))⟩⟩
    have hs12_ne : D.s1 j ≠ D.s2 j := by
      rcases D.hord j with ⟨h2, _⟩ | ⟨_, hlt⟩
      · exact absurd h2 (hno j)
      · omega
    have to_prev : ∀ u, UnreadEx D wstar (k + 1) u → u ≠ n + k → u ≠ wstar → UnreadEx D wstar k u ∧ u ≠ D.s1 j ∧ u ≠ D.s2 j := by
      intro u hu hune hust
      have hlt : u < n + k := by have := hu.1; omega
      have hall := hu.2.resolve_left hust
      have hnotj := hall j (by dsimp [j]; omega)
      exact ⟨⟨hlt, Or.inr fun g hg => hall g (by omega)⟩, Ne.symm hnotj.1, Ne.symm hnotj.2⟩
    constructor
    · intro w hw; by_cases hwk : w = n + k
      · subst hwk; simp only [toFixTreeK, hkm, dite_true, ite_true]
        split_ifs with hst h0
        · trivial
        · exact ⟨ih_ro _ (D.hs1 j), ih_ro _ (D.hs2 j), ih_disj _ _ hs1_unr hs2_unr hs12_ne⟩
        · exact ⟨ih_ro _ (D.hs1 j), ih_ro _ (D.hs2 j), ih_disj _ _ hs1_unr hs2_unr hs12_ne⟩
      · simp only [toFixTreeK, hkm, dite_true, hwk, ite_false]; exact ih_ro w (by omega)
    · intro a c ha hc hne
      by_cases ha_st : a = wstar
      · subst ha_st; rw [toFixTreeK_vars_wstar D a b (k + 1) hk ha.1]; exact Finset.disjoint_empty_left _
      · by_cases hc_st : c = wstar
        · subst hc_st; rw [toFixTreeK_vars_wstar D c b (k + 1) hk hc.1]; exact Finset.disjoint_empty_right _
        · by_cases hak : a = n + k
          · subst hak; have hck : c ≠ n + k := Ne.symm hne
            obtain ⟨hc0, hc1, hc2⟩ := to_prev c hc hck hc_st
            simp only [toFixTreeK, hkm, dite_true, ite_true, hck, ite_false, ha_st]
            split_ifs <;> exact Finset.disjoint_union_left.2 ⟨ih_disj _ _ hs1_unr hc0 (Ne.symm hc1), ih_disj _ _ hs2_unr hc0 (Ne.symm hc2)⟩
          · by_cases hck : c = n + k
            · subst hck
              obtain ⟨ha0, ha1, ha2⟩ := to_prev a ha hak ha_st
              simp only [toFixTreeK, hkm, dite_true, ite_true, hak, ite_false, hc_st]
              split_ifs <;> exact Finset.disjoint_union_right.2 ⟨ih_disj _ _ ha0 hs1_unr ha1, ih_disj _ _ ha0 hs2_unr ha2⟩
            · obtain ⟨ha0, _, _⟩ := to_prev a ha hak ha_st
              obtain ⟨hc0, _, _⟩ := to_prev c hc hck hc_st
              simp only [toFixTreeK, hkm, dite_true, hak, hck, ite_false]
              exact ih_disj a c ha0 hc0 hne

theorem evalFixW_input_eq {n m : ℕ} (D : CDag n m) (i : Fin n) (b : Bool) (x : Fin n → Bool) :
    ∀ k ≤ m, ∀ w, evalFixW D i.val b x k w = D.evalK (Function.update x i b) k w := by
  intro k; induction k with
  | zero =>
    intro _ w; simp only [evalFixW, CDag.evalK]
    by_cases hwi : w = i.val
    · subst hwi; simp [i.isLt]
    · by_cases hwn : w < n
      · simp only [hwi, ite_false, hwn, dite_true]
        exact (Function.update_of_ne (fun h => hwi (congrArg Fin.val h)) _ _).symm
      · simp [hwi, hwn]
  | succ k ih =>
    intro hk w; have hkm : k < m := by omega
    have hne : n + k ≠ i.val := by have := i.isLt; omega
    simp only [evalFixW, CDag.evalK, hkm, dite_true, hne, ite_false, ih (by omega)]

theorem toFixTreeK_input_no_var {n m : ℕ} (D : CDag n m) (i : Fin n) (b : Bool) :
    ∀ k ≤ m, ∀ w < n + k, i ∉ (toFixTreeK D i.val b k w).vars := by
  intro k; induction k with
  | zero =>
    intro _ w hw; have hw' : w < n := by omega
    simp only [toFixTreeK, hw', dite_true]; split_ifs with hwi
    · simp [MTreeC.vars]
    · simp only [MTreeC.vars, Finset.mem_singleton]; intro h; exact hwi (congrArg Fin.val h).symm
  | succ k ih =>
    intro hk w hw; have hkm : k < m := by omega
    have hne : n + k ≠ i.val := by have := i.isLt; omega
    simp only [toFixTreeK, hkm, dite_true, hne, ite_false]
    split_ifs with hwk h0
    · simp only [MTreeC.vars, Finset.mem_union, not_or]
      exact ⟨ih (by omega) _ (D.hs1 ⟨k, hkm⟩), ih (by omega) _ (D.hs2 ⟨k, hkm⟩)⟩
    · simp only [MTreeC.vars, Finset.mem_union, not_or]
      exact ⟨ih (by omega) _ (D.hs1 ⟨k, hkm⟩), ih (by omega) _ (D.hs2 ⟨k, hkm⟩)⟩
    · exact ih (by omega) w (by omega)

def bits (n : ℕ) (m : ℕ) (i : Fin n) : Bool := m.testBit i.val

abbrev InputWitOk {n : ℕ} (h : (Fin n → Bool) → Bool) (i : Fin n) (b : Bool) (pm qm : ℕ) : Prop :=
  let p := bits n pm
  let q := bits n qm
  p i = b ∧ q i = b ∧
  h p = true ∧ (∀ j : Fin n, j ≠ i → p j = true → h (Function.update p j false) = false) ∧
  h q = false ∧ (∀ j : Fin n, j ≠ i → q j = false → h (Function.update q j true) = true) ∧
  2 ≤ (Finset.univ.filter fun j : Fin n => p j = true ∧ q j = false).card

theorem no_fo2_input_of_wit {n : ℕ} {h : (Fin n → Bool) → Bool}
    (M : CDag n n) (hn : 1 ≤ n) (hno : ∀ j : Fin n, M.op j ≠ 2) (hM : ∀ x, M.eval x = h x)
    (i : Fin n) (hfo : ∀ w < 2 * n - 1, w ≠ i.val → fanout M w ≤ 1)
    (b : Bool) (pm qm : ℕ) (hw : InputWitOk h i b pm qm) : False := by
  let F := toFixTreeK M i.val b n (2 * n - 1)
  have hFro : F.ro := (toFixTreeK_ro_inv M hno i.val b (fun w hw' => hfo w (by omega)) n le_rfl).1 (2 * n - 1) (by omega)
  have hFev : ∀ x, F.eval x = h (Function.update x i b) := fun x => by
    have h1 := toFixTreeK_eval M hno i.val b x n le_rfl (2 * n - 1) (by omega)
    have h2 := evalFixW_input_eq M i b x n le_rfl (2 * n - 1)
    rw [h1, h2, show 2 * n - 1 = n + n - 1 by omega]; exact hM (Function.update x i b)
  have hFsub : F.vars ⊆ Finset.univ.erase i := fun j hj =>
    Finset.mem_erase.2 ⟨fun he => by subst he; exact toFixTreeK_input_no_var M j b n le_rfl (2 * n - 1) (by omega) hj, Finset.mem_univ j⟩
  let p := bits n pm; let q := bits n qm
  obtain ⟨hpi, hqi, hpt, hpm, hqf, hqm, hcard⟩ := hw
  have hp_up : Function.update p i b = p := by
    ext j; by_cases hji : j = i
    · subst hji; simp [p, hpi]
    · simp [Function.update_of_ne hji]
  have hq_up : Function.update q i b = q := by
    ext j; by_cases hji : j = i
    · subst hji; simp [q, hqi]
    · simp [Function.update_of_ne hji]
  have hcard' : 2 ≤ ((Finset.univ.erase i).filter fun j : Fin n => p j = true ∧ q j = false).card := by
    have heq : ((Finset.univ.erase i).filter fun j : Fin n => p j = true ∧ q j = false) =
        (Finset.univ.filter fun j : Fin n => p j = true ∧ q j = false) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      constructor
      · rintro ⟨_, h1⟩; exact h1
      · rintro ⟨h1, h2⟩; refine ⟨fun he => (by subst he; change bits n pm j = true at h1; change bits n qm j = false at h2; rw [hpi] at h1; rw [hqi] at h2; rw [h1] at h2; cases h2), h1, h2⟩
    rw [heq]; exact hcard
  refine MTreeC.no_ro_obs_on F hFro hFev (Finset.univ.erase i) hFsub p q ?_ ?_ hcard'
  · refine ⟨by rw [hp_up]; exact hpt, fun j hj hpj => ?_⟩
    have hji : j ≠ i := (Finset.mem_erase.1 hj).1
    have hcomm : Function.update (Function.update p j false) i b = Function.update p j false := by
      ext u; by_cases hui : u = i
      · subst hui; simp [p, Function.update_of_ne (Ne.symm hji), hpi]
      · simp [Function.update_of_ne hui]
    rw [hcomm]; exact hpm j hji hpj
  · refine ⟨by rw [hq_up]; exact hqf, fun j hj hqj => ?_⟩
    have hji : j ≠ i := (Finset.mem_erase.1 hj).1
    have hcomm : Function.update (Function.update q j true) i b = Function.update q j true := by
      ext u; by_cases hui : u = i
      · subst hui; simp [q, Function.update_of_ne (Ne.symm hji), hqi]
      · simp [Function.update_of_ne hui]
    rw [hcomm]; exact hqm j hji hqj

theorem toFixTreeK_eq_none_before {n m : ℕ} (D : CDag n m) (g : Fin m) (b : Bool) :
    ∀ k ≤ g.val, ∀ w < n + k, toFixTreeK D (n + g.val) b k w = toFixTreeK D (n + m) false k w := by
  intro k; induction k with
  | zero =>
    intro _ w hw
    have hw' : w < n := by omega
    simp [toFixTreeK, hw', show w ≠ n + g.val by omega, show w ≠ n + m by omega]
  | succ k ih =>
    intro hk w hw; have hkm : k < m := by omega
    by_cases hwk : w = n + k
    · subst hwk
      simp only [toFixTreeK, hkm, dite_true, ite_true, show n + k ≠ n + g.val by omega, show n + k ≠ n + m by omega, ite_false]
      rw [ih (by omega) _ (D.hs1 ⟨k, hkm⟩), ih (by omega) _ (D.hs2 ⟨k, hkm⟩)]
    · simp only [toFixTreeK, hkm, dite_true, hwk, ite_false]
      exact ih (by omega) w (by omega)

theorem MTreeC.nonempty_of_toFix_none {n m : ℕ} (D : CDag n m) :
    ∀ k ≤ m, ∀ w < n + k, (toFixTreeK D (n + m) false k w).vars.Nonempty := by
  intro k; induction k with
  | zero =>
    intro _ w hw
    have hw' : w < n := by omega
    simp [toFixTreeK, hw', show w ≠ n + m by omega, MTreeC.vars]
  | succ k ih =>
    intro hk w hw; have hkm : k < m := by omega
    simp only [toFixTreeK, hkm, dite_true, show n + k ≠ n + m by omega, ite_false]
    split_ifs with hwk h0
    · obtain ⟨i, hi⟩ := ih (by omega) _ (D.hs1 ⟨k, hkm⟩); exact ⟨i, by simp [MTreeC.vars, hi]⟩
    · obtain ⟨i, hi⟩ := ih (by omega) _ (D.hs1 ⟨k, hkm⟩); exact ⟨i, by simp [MTreeC.vars, hi]⟩
    · exact ih (by omega) w (by omega)

def MTreeC.pure {n : ℕ} : MTreeC n → Prop
  | .const _ => False
  | .var _ => True
  | .and l r => l.pure ∧ r.pure
  | .or l r => l.pure ∧ r.pure

theorem MTreeC.pure_const_vals {n : ℕ} : ∀ (t : MTreeC n), t.pure →
    ∀ (x : Fin n → Bool),
      t.eval (fun i => if i ∈ t.vars then false else x i) = false ∧
      t.eval (fun i => if i ∈ t.vars then true else x i) = true
  | .const _, hp, _ => False.elim hp
  | .var i, _, _ => by simp [MTreeC.eval, MTreeC.vars]
  | .and l r, ⟨hl, hr⟩, x => by
    have hl0 := (MTreeC.pure_const_vals l hl x).1; have hr0 := (MTreeC.pure_const_vals r hr x).1
    have hl1 := (MTreeC.pure_const_vals l hl x).2; have hr1 := (MTreeC.pure_const_vals r hr x).2
    constructor
    · simp only [MTreeC.eval, MTreeC.vars]
      rw [MTreeC.eval_congr l _ (fun i => if i ∈ l.vars then false else x i) (fun i hi => by simp [hi]),
          MTreeC.eval_congr r _ (fun i => if i ∈ r.vars then false else x i) (fun i hi => by simp [hi]), hl0, hr0]; rfl
    · simp only [MTreeC.eval, MTreeC.vars]
      rw [MTreeC.eval_congr l _ (fun i => if i ∈ l.vars then true else x i) (fun i hi => by simp [hi]),
          MTreeC.eval_congr r _ (fun i => if i ∈ r.vars then true else x i) (fun i hi => by simp [hi]), hl1, hr1]; rfl
  | .or l r, ⟨hl, hr⟩, x => by
    have hl0 := (MTreeC.pure_const_vals l hl x).1; have hr0 := (MTreeC.pure_const_vals r hr x).1
    have hl1 := (MTreeC.pure_const_vals l hl x).2; have hr1 := (MTreeC.pure_const_vals r hr x).2
    constructor
    · simp only [MTreeC.eval, MTreeC.vars]
      rw [MTreeC.eval_congr l _ (fun i => if i ∈ l.vars then false else x i) (fun i hi => by simp [hi]),
          MTreeC.eval_congr r _ (fun i => if i ∈ r.vars then false else x i) (fun i hi => by simp [hi]), hl0, hr0]; rfl
    · simp only [MTreeC.eval, MTreeC.vars]
      rw [MTreeC.eval_congr l _ (fun i => if i ∈ l.vars then true else x i) (fun i hi => by simp [hi]),
          MTreeC.eval_congr r _ (fun i => if i ∈ r.vars then true else x i) (fun i hi => by simp [hi]), hl1, hr1]; rfl

theorem toFixTreeK_none_pure {n m : ℕ} (D : CDag n m) :
    ∀ k ≤ m, ∀ w < n + k, (toFixTreeK D (n + m) false k w).pure := by
  intro k; induction k with
  | zero =>
    intro _ w hw
    have hw' : w < n := by omega
    simp [toFixTreeK, hw', show w ≠ n + m by omega, MTreeC.pure]
  | succ k ih =>
    intro hk w hw; have hkm : k < m := by omega
    simp only [toFixTreeK, hkm, dite_true, show n + k ≠ n + m by omega, ite_false]
    split_ifs with hwk h0
    · exact ⟨ih (by omega) _ (D.hs1 ⟨k, hkm⟩), ih (by omega) _ (D.hs2 ⟨k, hkm⟩)⟩
    · exact ⟨ih (by omega) _ (D.hs1 ⟨k, hkm⟩), ih (by omega) _ (D.hs2 ⟨k, hkm⟩)⟩
    · exact ih (by omega) w (by omega)

theorem fanout_take_le {n m k : ℕ} (D : CDag n m) (hk : k ≤ m) (w : ℕ) :
    fanout (D.take k hk) w ≤ fanout D w := by
  let emb : Fin k → Fin m := fun j => ⟨j.val, by omega⟩
  have hinj : Function.Injective emb := fun a b h => Fin.ext (by simpa [emb] using congrArg Fin.val h)
  unfold fanout; apply Nat.add_le_add
  · calc (Finset.univ.filter fun j : Fin k => (D.take k hk).s1 j = w).card
        = ((Finset.univ.filter fun j : Fin k => (D.take k hk).s1 j = w).image emb).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (Finset.univ.filter fun j : Fin m => D.s1 j = w).card := by
          apply Finset.card_le_card; intro x hx
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
  · calc (Finset.univ.filter fun j : Fin k => (D.take k hk).op j ≠ 2 ∧ (D.take k hk).s2 j = w).card
        = ((Finset.univ.filter fun j : Fin k => (D.take k hk).op j ≠ 2 ∧ (D.take k hk).s2 j = w).image emb).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (Finset.univ.filter fun j : Fin m => D.op j ≠ 2 ∧ D.s2 j = w).card := by
          apply Finset.card_le_card; intro x hx
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj

theorem toFixTreeK_take_eq {n m k : ℕ} (D : CDag n m) (hk : k ≤ m) :
    ∀ t ≤ k, ∀ w < n + t, toFixTreeK (D.take k hk) (n + k) false t w = toFixTreeK D (n + m) false t w := by
  intro t; induction t with
  | zero =>
    intro _ w hw
    have hw' : w < n := by omega
    simp [toFixTreeK, hw', show w ≠ n + k by omega, show w ≠ n + m by omega]
  | succ t ih =>
    intro ht w hw
    have htk : t < k := by omega
    have htm : t < m := by omega
    by_cases hwt : w = n + t
    · subst hwt
      simp only [toFixTreeK, htk, htm, dite_true, ite_true, show n + t ≠ n + k by omega, show n + t ≠ n + m by omega, ite_false]
      have h1 : (D.take k hk).op ⟨t, htk⟩ = D.op ⟨t, htm⟩ := rfl
      have h2 : (D.take k hk).s1 ⟨t, htk⟩ = D.s1 ⟨t, htm⟩ := rfl
      have h3 : (D.take k hk).s2 ⟨t, htk⟩ = D.s2 ⟨t, htm⟩ := rfl
      rw [h1, h2, h3, ih (by omega) _ (D.hs1 ⟨t, htm⟩), ih (by omega) _ (D.hs2 ⟨t, htm⟩)]
    · simp only [toFixTreeK, htk, htm, dite_true, hwt, ite_false]
      exact ih (by omega) w (by omega)

theorem toFixTreeK_gate_disj_S {n m : ℕ} (D : CDag n m) (hno : ∀ j : Fin m, D.op j ≠ 2)
    (g : Fin m) (b : Bool) (hfo : ∀ w < n + m - 1, w ≠ n + g.val → fanout D w ≤ 1) :
    let Tg := toFixTreeK D (n + m) false (g.val + 1) (n + g.val)
    ∀ k, g.val + 1 ≤ k → k ≤ m → ∀ u, UnreadEx D (n + g.val) k u →
      Disjoint (toFixTreeK D (n + g.val) b k u).vars Tg.vars := by
  intro Tg
  have huniq : ∀ w < n + m - 1, w ≠ n + g.val → ∀ j₁ j₂ : Fin m,
      (D.s1 j₁ = w ∨ D.s2 j₁ = w) → (D.s1 j₂ = w ∨ D.s2 j₂ = w) → j₁ = j₂ := fun w hw hne j₁ j₂ h₁ h₂ =>
    fanout_le1_uniq D (hfo w hw hne)
      (h₁.elim Or.inl fun h => Or.inr ⟨hno j₁, h⟩) (h₂.elim Or.inl fun h => Or.inr ⟨hno j₂, h⟩)
  have hDtake_fo : ∀ w < n + (g.val + 1) - 1, fanout (D.take (g.val + 1) (by omega)) w ≤ 1 :=
    fun w hw => le_trans (fanout_take_le D (by omega) w) (hfo w (by omega) (by omega))
  have hbase : ∀ u, UnreadEx D (n + g.val) (g.val + 1) u → Disjoint (toFixTreeK D (n + g.val) b (g.val + 1) u).vars Tg.vars := by
    intro u hu
    by_cases hust : u = n + g.val
    · subst hust; rw [toFixTreeK_vars_wstar D (n + g.val) b (g.val + 1) (by omega) (by omega)]; exact Finset.disjoint_empty_left _
    · have hu_lt : u < n + g.val := by have := hu.1; omega
      have hu_all := hu.2.resolve_left hust
      have hu_unr_take : UnreadEx (D.take (g.val + 1) (by omega)) (n + (g.val + 1)) (g.val + 1) u :=
        ⟨by omega, Or.inr fun j hj => hu_all ⟨j.val, by omega⟩ (by dsimp; omega)⟩
      have hg_unr_take : UnreadEx (D.take (g.val + 1) (by omega)) (n + (g.val + 1)) (g.val + 1) (n + g.val) :=
        ⟨by omega, Or.inr fun j hj => ⟨by have := D.hs1 ⟨j.val, by omega⟩; dsimp [CDag.take] at *; omega,
                                        by have := D.hs2 ⟨j.val, by omega⟩; dsimp [CDag.take] at *; omega⟩⟩
      have hdisj_take := (toFixTreeK_ro_inv (D.take (g.val + 1) (by omega))
        (fun j => hno ⟨j.val, by omega⟩) (n + (g.val + 1)) false (fun w hw _ => hDtake_fo w hw)
        (g.val + 1) le_rfl).2 u (n + g.val) hu_unr_take hg_unr_take hust
      rw [toFixTreeK_take_eq D (by omega) (g.val + 1) le_rfl u (by omega),
          toFixTreeK_take_eq D (by omega) (g.val + 1) le_rfl (n + g.val) (by omega)] at hdisj_take
      have hu_eq : toFixTreeK D (n + g.val) b (g.val + 1) u = toFixTreeK D (n + m) false (g.val + 1) u := by
        simp only [toFixTreeK, g.isLt, dite_true, hust, ite_false]
        exact toFixTreeK_eq_none_before D g b g.val le_rfl u hu_lt
      rw [hu_eq]; exact hdisj_take
  intro k hgk
  induction hgk with
  | refl => intro _ u hu; exact hbase u hu
  | @step k hle ih =>
    intro hkm u hu
    have hle' : g.val + 1 ≤ k := hle
    have hk_lt : k < m := by omega
    by_cases hust : u = n + g.val
    · subst hust; rw [toFixTreeK_vars_wstar D (n + g.val) b (k + 1) hkm hu.1]; exact Finset.disjoint_empty_left _
    · let j : Fin m := ⟨k, hk_lt⟩
      have hne_g : n + k ≠ n + g.val := by omega
      have hs1_unr : UnreadEx D (n + g.val) k (D.s1 j) := ⟨D.hs1 j, by
        by_cases h1 : D.s1 j = n + g.val
        · exact Or.inl h1
        · right; intro j' hj'
          have hne : j' ≠ j := fun he => by have := congrArg Fin.val he; dsimp [j] at this; omega
          exact ⟨fun h => hne (huniq _ (by have := D.hs1 j; omega) h1 j' j (Or.inl h) (Or.inl rfl)),
                 fun h => hne (huniq _ (by have := D.hs1 j; omega) h1 j' j (Or.inr h) (Or.inl rfl))⟩⟩
      have hs2_unr : UnreadEx D (n + g.val) k (D.s2 j) := ⟨D.hs2 j, by
        by_cases h2 : D.s2 j = n + g.val
        · exact Or.inl h2
        · right; intro j' hj'
          have hne : j' ≠ j := fun he => by have := congrArg Fin.val he; dsimp [j] at this; omega
          exact ⟨fun h => hne (huniq _ (by have := D.hs2 j; omega) h2 j' j (Or.inl h) (Or.inr rfl)),
                 fun h => hne (huniq _ (by have := D.hs2 j; omega) h2 j' j (Or.inr h) (Or.inr rfl))⟩⟩
      by_cases huk : u = n + k
      · subst huk
        simp only [toFixTreeK, hk_lt, dite_true, ite_true, hne_g, ite_false]
        split_ifs <;> exact Finset.disjoint_union_left.2 ⟨ih (by omega) _ hs1_unr, ih (by omega) _ hs2_unr⟩
      · simp only [toFixTreeK, hk_lt, dite_true, huk, ite_false]
        have hu_all := hu.2.resolve_left hust
        exact ih (by omega) u ⟨by have := hu.1; omega, Or.inr fun j' hj' => hu_all j' (by omega)⟩

inductive ModWit where
  | notMod (a y1 y2 : ℕ)
  | obsC0 (pm qm : ℕ)
  | obsC1 (pm qm : ℕ)
  | obsG (y0 pm qm : ℕ)

def mixBits (n sm am ym : ℕ) (i : Fin n) : Bool :=
  if sm.testBit i.val then am.testBit i.val else ym.testBit i.val

def setSBits (n sm : ℕ) (b : Bool) (ym : ℕ) (i : Fin n) : Bool :=
  if sm.testBit i.val then b else ym.testBit i.val

abbrev ModWitOk {n : ℕ} (h : (Fin n → Bool) → Bool) (sm : ℕ) : ModWit → Prop
  | .notMod a y1 y2 =>
      h (mixBits n sm a y1) ≠ h (setSBits n sm false y1) ∧
      h (mixBits n sm a y2) ≠ h (setSBits n sm true y2)
  | .obsC0 pm qm =>
      let p := bits n pm; let q := bits n qm
      (∀ i : Fin n, sm.testBit i.val = true → p i = false ∧ q i = false) ∧
      h p = true ∧ (∀ i : Fin n, sm.testBit i.val = false → p i = true → h (Function.update p i false) = false) ∧
      h q = false ∧ (∀ i : Fin n, sm.testBit i.val = false → q i = false → h (Function.update q i true) = true) ∧
      2 ≤ (Finset.univ.filter fun i : Fin n => p i = true ∧ q i = false).card
  | .obsC1 pm qm =>
      let p := bits n pm; let q := bits n qm
      (∀ i : Fin n, sm.testBit i.val = true → p i = true ∧ q i = true) ∧
      h p = true ∧ (∀ i : Fin n, sm.testBit i.val = false → p i = true → h (Function.update p i false) = false) ∧
      h q = false ∧ (∀ i : Fin n, sm.testBit i.val = false → q i = false → h (Function.update q i true) = true) ∧
      2 ≤ (Finset.univ.filter fun i : Fin n => p i = true ∧ q i = false).card
  | .obsG y0 pm qm =>
      let p := bits n pm; let q := bits n qm
      h (setSBits n sm false y0) = false ∧ h (setSBits n sm true y0) = true ∧
      (∀ i : Fin n, sm.testBit i.val = false → p i = y0.testBit i.val ∧ q i = y0.testBit i.val) ∧
      h p = true ∧ (∀ i : Fin n, sm.testBit i.val = true → p i = true → h (Function.update p i false) = false) ∧
      h q = false ∧ (∀ i : Fin n, sm.testBit i.val = true → q i = false → h (Function.update q i true) = true) ∧
      2 ≤ (Finset.univ.filter fun i : Fin n => p i = true ∧ q i = false).card

instance {n : ℕ} (h : (Fin n → Bool) → Bool) (sm : ℕ) (w : ModWit) : Decidable (ModWitOk h sm w) := by
  cases w <;> dsimp [ModWitOk] <;> infer_instance

def maskOfList {n : ℕ} (S : Finset (Fin n)) : List (Fin n) → ℕ
  | [] => 0
  | i :: l => (if i ∈ S then 2 ^ i.val else 0) ||| maskOfList S l

def maskOf {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  maskOfList S (List.finRange n)

theorem testBit_maskOfList {n : ℕ} (S : Finset (Fin n)) : ∀ (l : List (Fin n)) (i : Fin n),
    (maskOfList S l).testBit i.val = decide (i ∈ l ∧ i ∈ S)
  | [], i => by simp [maskOfList]
  | j :: l, i => by
    simp only [maskOfList, Nat.testBit_or, testBit_maskOfList S l i]
    by_cases hj : j ∈ S
    · simp only [hj, ite_true, Nat.testBit_two_pow]
      by_cases hij : i = j
      · subst hij; simp [hj]
      · have hne : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
        simp [hne, hij]
    · simp only [hj, ite_false, Nat.zero_testBit, Bool.false_or]
      by_cases hij : i = j
      · subst hij; simp [hj]
      · simp [hij]

theorem testBit_maskOf {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    (maskOf S).testBit i.val = decide (i ∈ S) := by
  unfold maskOf; rw [testBit_maskOfList]; simp [List.mem_finRange]

theorem maskOfList_lt {n : ℕ} (S : Finset (Fin n)) : ∀ l : List (Fin n), maskOfList S l < 2 ^ n
  | [] => by simp [maskOfList]
  | j :: l => by
    simp only [maskOfList]
    apply Nat.or_lt_two_pow
    · split_ifs
      · exact Nat.pow_lt_pow_right (by omega) j.isLt
      · exact Nat.two_pow_pos n
    · exact maskOfList_lt S l

theorem maskOf_lt {n : ℕ} (S : Finset (Fin n)) : maskOf S < 2 ^ n :=
  maskOfList_lt S (List.finRange n)

theorem no_fo2_gate_of_wits {n : ℕ} {h : (Fin n → Bool) → Bool}
    (M : CDag n n) (hn : 2 ≤ n) (hno : ∀ j : Fin n, M.op j ≠ 2) (hM : ∀ x, M.eval x = h x)
    (p0 q0 : Fin n → Bool) (hp0 : IsMinterm h p0) (hq0 : IsMaxterm h q0)
    (hcard0 : 2 ≤ (Finset.univ.filter fun i : Fin n => p0 i = true ∧ q0 i = false).card)
    (g : Fin n) (hg_lt : g.val < n - 1)
    (hfo : ∀ w < 2 * n - 1, w ≠ n + g.val → fanout M w ≤ 1)
    (wits : Fin (2 ^ n) → ModWit)
    (hwits : ∀ sm : Fin (2 ^ n),
      let c := (Finset.univ.filter fun i : Fin n => sm.val.testBit i.val = true).card
      2 ≤ c → c < n → ModWitOk h sm.val (wits sm)) : False := by
  let Tg := toFixTreeK M (n + n) false (g.val + 1) (n + g.val)
  let S := Tg.vars
  have hTg_pure : Tg.pure := toFixTreeK_none_pure M (g.val + 1) (by omega) (n + g.val) (by omega)
  have hTg_ev : ∀ x, Tg.eval x = M.evalK x n (n + g.val) := fun x => by
    have h1 := toFixTreeK_eval M hno (n + n) false x (g.val + 1) (by omega) (n + g.val) (by omega)
    have h2 : evalFixW M (n + n) false x (g.val + 1) (n + g.val) = M.evalK x (g.val + 1) (n + g.val) := by
      have := evalFixW_eq_evalK M (n + n) x (g.val + 1) (by omega) (n + g.val) (by omega)
      have hnm : M.evalK x n (n + n) = false := by
        have hzero : ∀ k ≤ n, M.evalK x k (n + n) = false := by
          intro k; induction k with
          | zero => intro _; simp [CDag.evalK, show ¬ (n + n < n) by omega]
          | succ k ih => intro hk; rw [CDag.evalK_ne M x (by omega)]; exact ih (by omega)
        exact hzero n le_rfl
      rw [hnm] at this; exact this
    rw [h1, h2, CDag.evalK_ge M x (k₁ := g.val + 1) (k₂ := n) (by omega) (by omega)]
  have hDtake_fo : ∀ w < n + (g.val + 1) - 1, fanout (M.take (g.val + 1) (by omega)) w ≤ 1 :=
    fun w hw => le_trans (fanout_take_le M (by omega) w) (hfo w (by omega) (by omega))
  have hTg_ro : Tg.ro := by
    have := (toFixTreeK_ro_inv (M.take (g.val + 1) (by omega)) (fun j => hno ⟨j.val, by omega⟩)
      (n + (g.val + 1)) false (fun w hw _ => hDtake_fo w hw) (g.val + 1) le_rfl).1 (n + g.val) (by omega)
    rwa [toFixTreeK_take_eq M (by omega) (g.val + 1) le_rfl (n + g.val) (by omega)] at this
  have hS_ge2 : 2 ≤ S.card := by
    have hTg_def : Tg = if M.op g = 0 then .and (toFixTreeK M (n + n) false g.val (M.s1 g)) (toFixTreeK M (n + n) false g.val (M.s2 g))
                        else .or (toFixTreeK M (n + n) false g.val (M.s1 g)) (toFixTreeK M (n + n) false g.val (M.s2 g)) := by
      dsimp [Tg]; simp only [toFixTreeK, g.isLt, dite_true, ite_true, show n + g.val ≠ n + n by omega, ite_false]
    have h1ne : (toFixTreeK M (n + n) false g.val (M.s1 g)).vars.Nonempty := MTreeC.nonempty_of_toFix_none M g.val (by omega) _ (M.hs1 g)
    have h2ne : (toFixTreeK M (n + n) false g.val (M.s2 g)).vars.Nonempty := MTreeC.nonempty_of_toFix_none M g.val (by omega) _ (M.hs2 g)
    have h12 : Disjoint (toFixTreeK M (n + n) false g.val (M.s1 g)).vars (toFixTreeK M (n + n) false g.val (M.s2 g)).vars := by
      rw [hTg_def] at hTg_ro; split_ifs at hTg_ro <;> exact hTg_ro.2.2
    have hSc : S = (toFixTreeK M (n + n) false g.val (M.s1 g)).vars ∪ (toFixTreeK M (n + n) false g.val (M.s2 g)).vars := by
      dsimp [S]; rw [hTg_def]; split_ifs <;> rfl
    rw [hSc, Finset.card_union_of_disjoint h12]
    have := Finset.card_pos.2 h1ne; have := Finset.card_pos.2 h2ne; omega
  let F0 := toFixTreeK M (n + g.val) false n (2 * n - 1)
  let F1 := toFixTreeK M (n + g.val) true n (2 * n - 1)
  have hF0_ro : F0.ro := (toFixTreeK_ro_inv M hno (n + g.val) false (fun w hw => hfo w (by omega)) n le_rfl).1 (2 * n - 1) (by omega)
  have hF1_ro : F1.ro := (toFixTreeK_ro_inv M hno (n + g.val) true (fun w hw => hfo w (by omega)) n le_rfl).1 (2 * n - 1) (by omega)
  have hroot_unr : UnreadEx M (n + g.val) n (2 * n - 1) := ⟨by omega, Or.inr fun j _ =>
    ⟨by have := M.hs1 j; have := j.isLt; omega, by have := M.hs2 j; have := j.isLt; omega⟩⟩
  have hF0_disj : Disjoint F0.vars S := toFixTreeK_gate_disj_S M hno g false (fun w hw => hfo w (by omega)) n (by omega) le_rfl (2 * n - 1) hroot_unr
  have hF1_disj : Disjoint F1.vars S := toFixTreeK_gate_disj_S M hno g true (fun w hw => hfo w (by omega)) n (by omega) le_rfl (2 * n - 1) hroot_unr
  have hdecomp : ∀ x, h x = if Tg.eval x then F1.eval x else F0.eval x := fun x => by
    rw [← hM x, CDag.eval, show n + n - 1 = 2 * n - 1 by omega,
        ← evalFixW_eq_evalK M (n + g.val) x n le_rfl (2 * n - 1) (by omega), ← hTg_ev x]
    cases hv : Tg.eval x
    · exact (toFixTreeK_eval M hno (n + g.val) false x n le_rfl (2 * n - 1) (by omega)).symm
    · exact (toFixTreeK_eval M hno (n + g.val) true x n le_rfl (2 * n - 1) (by omega)).symm
  have hF0_ev : ∀ x, F0.eval x = h (fun i => if i ∈ S then false else x i) := fun x => by
    rw [hdecomp, (MTreeC.pure_const_vals Tg hTg_pure x).1]; simp only [Bool.false_eq_true, ite_false]
    exact MTreeC.eval_congr F0 x _ fun i hi => by simp [Finset.disjoint_left.1 hF0_disj hi]
  have hF1_ev : ∀ x, F1.eval x = h (fun i => if i ∈ S then true else x i) := fun x => by
    rw [hdecomp, (MTreeC.pure_const_vals Tg hTg_pure x).2]; simp only [ite_true]
    exact MTreeC.eval_congr F1 x _ fun i hi => by simp [Finset.disjoint_left.1 hF1_disj hi]
  have hS_lt : S.card < n := by
    by_contra hge
    have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by have := Finset.card_le_univ S; rw [Fintype.card_fin] at this ⊢; omega)
    have hc0 : ∀ x, F0.eval x = false := fun x => by
      have h0 : h (fun _ => false) = false := by rw [← hM, CDag.eval]; exact (evalK_mono_const M hno).1 n le_rfl (n + n - 1) (by omega)
      rw [hF0_ev x]; convert h0 using 2; ext i; simp [hSuniv]
    have hc1 : ∀ x, F1.eval x = true := fun x => by
      have h1 : h (fun _ => true) = true := by rw [← hM, CDag.eval]; exact (evalK_mono_const M hno).2 n le_rfl (n + n - 1) (by omega)
      rw [hF1_ev x]; convert h1 using 2; ext i; simp [hSuniv]
    have hTeq : ∀ x, Tg.eval x = h x := fun x => by rw [hdecomp x, hc0 x, hc1 x]; cases Tg.eval x <;> rfl
    exact MTreeC.no_ro_obs_on Tg hTg_ro hTeq Finset.univ (Finset.subset_univ _) p0 q0
      ⟨hp0.1, fun i _ => hp0.2 i⟩ ⟨hq0.1, fun i _ => hq0.2 i⟩ hcard0
  let sm : Fin (2 ^ n) := ⟨maskOf S, maskOf_lt S⟩
  have hS_eq : (Finset.univ.filter fun i : Fin n => sm.val.testBit i.val = true) = S := by
    ext i; simp [sm, testBit_maskOf]
  have hw := hwits sm (by rw [hS_eq]; exact hS_ge2) (by rw [hS_eq]; exact hS_lt)
  have htest : ∀ i : Fin n, sm.val.testBit i.val = true ↔ i ∈ S := fun i => by simp [sm, testBit_maskOf]
  have htestF : ∀ i : Fin n, sm.val.testBit i.val = false ↔ i ∉ S := fun i => by simp [sm, testBit_maskOf]
  cases hwm : wits sm with
  | notMod a y1 y2 =>
    rw [hwm] at hw; obtain ⟨h1, h2⟩ := hw
    have hm1 : mixBits n sm.val a y1 = fun i => if i ∈ S then bits n a i else bits n y1 i := by
      ext i; simp only [mixBits, bits]; by_cases hi : i ∈ S <;> simp [hi, (htest i).2, (htestF i).2]
    have hm2 : mixBits n sm.val a y2 = fun i => if i ∈ S then bits n a i else bits n y2 i := by
      ext i; simp only [mixBits, bits]; by_cases hi : i ∈ S <;> simp [hi, (htest i).2, (htestF i).2]
    have hs1 : setSBits n sm.val false y1 = fun i => if i ∈ S then false else bits n y1 i := by
      ext i; simp only [setSBits, bits]; by_cases hi : i ∈ S <;> simp [hi, (htest i).2, (htestF i).2]
    have hs2 : setSBits n sm.val true y2 = fun i => if i ∈ S then true else bits n y2 i := by
      ext i; simp only [setSBits, bits]; by_cases hi : i ∈ S <;> simp [hi, (htest i).2, (htestF i).2]
    cases hta : Tg.eval (bits n a)
    · apply h1; rw [hm1, hs1, hdecomp, ← hF0_ev]
      have htg : Tg.eval (fun i => if i ∈ S then bits n a i else bits n y1 i) = false :=
        (MTreeC.eval_congr Tg _ (bits n a) fun i hi => by have hi' : i ∈ S := hi; simp [hi']).trans hta
      rw [htg]; simp only [Bool.false_eq_true, ite_false]
      exact MTreeC.eval_congr F0 _ _ fun i hi => by simp [Finset.disjoint_left.1 hF0_disj hi]
    · apply h2; rw [hm2, hs2, hdecomp, ← hF1_ev]
      have htg : Tg.eval (fun i => if i ∈ S then bits n a i else bits n y2 i) = true :=
        (MTreeC.eval_congr Tg _ (bits n a) fun i hi => by have hi' : i ∈ S := hi; simp [hi']).trans hta
      rw [htg]; simp only [ite_true]
      exact MTreeC.eval_congr F1 _ _ fun i hi => by simp [Finset.disjoint_left.1 hF1_disj hi]
  | obsC0 pm qm =>
    rw [hwm] at hw; obtain ⟨hfix, hpt, hpm, hqf, hqm, hcard⟩ := hw
    let p := bits n pm; let q := bits n qm
    have hsub : F0.vars ⊆ Finset.univ \ S := fun i hi => Finset.mem_sdiff.2 ⟨Finset.mem_univ _, Finset.disjoint_left.1 hF0_disj hi⟩
    have hp_s : (fun i => if i ∈ S then false else p i) = p := by
      ext i; by_cases hi : i ∈ S
      · simp [p, hi, (hfix i ((htest i).2 hi)).1]
      · simp [hi]
    have hq_s : (fun i => if i ∈ S then false else q i) = q := by
      ext i; by_cases hi : i ∈ S
      · simp [q, hi, (hfix i ((htest i).2 hi)).2]
      · simp [hi]
    have hcard' : 2 ≤ ((Finset.univ \ S).filter fun i => p i = true ∧ q i = false).card := by
      have heq : ((Finset.univ \ S).filter fun i => p i = true ∧ q i = false) =
          (Finset.univ.filter fun i => p i = true ∧ q i = false) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, h'⟩; exact h'
        · rintro ⟨hp', hq'⟩; refine ⟨fun hi => ?_, hp', hq'⟩; have : p i = false := (hfix i ((htest i).2 hi)).1; rw [this] at hp'; cases hp'
      rw [heq]; exact hcard
    refine MTreeC.no_ro_obs_on F0 hF0_ro hF0_ev (Finset.univ \ S) hsub p q ?_ ?_ hcard'
    · refine ⟨by rw [hp_s]; exact hpt, fun i hi hpi => ?_⟩
      have hni : i ∉ S := (Finset.mem_sdiff.1 hi).2
      have hup : (fun j => if j ∈ S then false else Function.update p i false j) = Function.update p i false := by
        ext j; by_cases hj : j ∈ S
        · have hji : j ≠ i := fun h => by subst h; exact hni hj
          simp [p, hj, Function.update_of_ne hji, (hfix j ((htest j).2 hj)).1]
        · simp [hj]
      rw [hup]; exact hpm i ((htestF i).2 hni) hpi
    · refine ⟨by rw [hq_s]; exact hqf, fun i hi hqi => ?_⟩
      have hni : i ∉ S := (Finset.mem_sdiff.1 hi).2
      have hup : (fun j => if j ∈ S then false else Function.update q i true j) = Function.update q i true := by
        ext j; by_cases hj : j ∈ S
        · have hji : j ≠ i := fun h => by subst h; exact hni hj
          simp [q, hj, Function.update_of_ne hji, (hfix j ((htest j).2 hj)).2]
        · simp [hj]
      rw [hup]; exact hqm i ((htestF i).2 hni) hqi
  | obsC1 pm qm =>
    rw [hwm] at hw; obtain ⟨hfix, hpt, hpm, hqf, hqm, hcard⟩ := hw
    let p := bits n pm; let q := bits n qm
    have hsub : F1.vars ⊆ Finset.univ \ S := fun i hi => Finset.mem_sdiff.2 ⟨Finset.mem_univ _, Finset.disjoint_left.1 hF1_disj hi⟩
    have hp_s : (fun i => if i ∈ S then true else p i) = p := by
      ext i; by_cases hi : i ∈ S
      · simp [p, hi, (hfix i ((htest i).2 hi)).1]
      · simp [hi]
    have hq_s : (fun i => if i ∈ S then true else q i) = q := by
      ext i; by_cases hi : i ∈ S
      · simp [q, hi, (hfix i ((htest i).2 hi)).2]
      · simp [hi]
    have hcard' : 2 ≤ ((Finset.univ \ S).filter fun i => p i = true ∧ q i = false).card := by
      have heq : ((Finset.univ \ S).filter fun i => p i = true ∧ q i = false) =
          (Finset.univ.filter fun i => p i = true ∧ q i = false) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, h'⟩; exact h'
        · rintro ⟨hp', hq'⟩; refine ⟨fun hi => ?_, hp', hq'⟩; have : q i = true := (hfix i ((htest i).2 hi)).2; rw [this] at hq'; cases hq'
      rw [heq]; exact hcard
    refine MTreeC.no_ro_obs_on F1 hF1_ro hF1_ev (Finset.univ \ S) hsub p q ?_ ?_ hcard'
    · refine ⟨by rw [hp_s]; exact hpt, fun i hi hpi => ?_⟩
      have hni : i ∉ S := (Finset.mem_sdiff.1 hi).2
      have hup : (fun j => if j ∈ S then true else Function.update p i false j) = Function.update p i false := by
        ext j; by_cases hj : j ∈ S
        · have hji : j ≠ i := fun h => by subst h; exact hni hj
          simp [p, hj, Function.update_of_ne hji, (hfix j ((htest j).2 hj)).1]
        · simp [hj]
      rw [hup]; exact hpm i ((htestF i).2 hni) hpi
    · refine ⟨by rw [hq_s]; exact hqf, fun i hi hqi => ?_⟩
      have hni : i ∉ S := (Finset.mem_sdiff.1 hi).2
      have hup : (fun j => if j ∈ S then true else Function.update q i true j) = Function.update q i true := by
        ext j; by_cases hj : j ∈ S
        · have hji : j ≠ i := fun h => by subst h; exact hni hj
          simp [q, hj, Function.update_of_ne hji, (hfix j ((htest j).2 hj)).2]
        · simp [hj]
      rw [hup]; exact hqm i ((htestF i).2 hni) hqi
  | obsG y0 pm qm =>
    rw [hwm] at hw; obtain ⟨hy00, hy01, hfix, hpt, hpm, hqf, hqm, hcard⟩ := hw
    let p := bits n pm; let q := bits n qm
    have hF0y : F0.eval (bits n y0) = false := by
      rw [hF0_ev]; convert hy00 using 2; ext i; simp only [setSBits, bits]; by_cases hi : i ∈ S <;> simp [hi, (htest i).2, (htestF i).2]
    have hF1y : F1.eval (bits n y0) = true := by
      rw [hF1_ev]; convert hy01 using 2; ext i; simp only [setSBits, bits]; by_cases hi : i ∈ S <;> simp [hi, (htest i).2, (htestF i).2]
    have hTg_mix : ∀ x, Tg.eval x = h (fun i => if i ∈ S then x i else bits n y0 i) := fun x => by
      rw [hdecomp]
      have ht := MTreeC.eval_congr Tg (fun i => if i ∈ S then x i else bits n y0 i) x (fun i hi => by have hi' : i ∈ S := hi; simp [hi'])
      have hf0 := (MTreeC.eval_congr F0 (fun i => if i ∈ S then x i else bits n y0 i) (bits n y0)
        (fun i hi => by simp [Finset.disjoint_left.1 hF0_disj hi])).trans hF0y
      have hf1 := (MTreeC.eval_congr F1 (fun i => if i ∈ S then x i else bits n y0 i) (bits n y0)
        (fun i hi => by simp [Finset.disjoint_left.1 hF1_disj hi])).trans hF1y
      rw [ht, hf0, hf1]; cases Tg.eval x <;> rfl
    have hp_s : (fun i => if i ∈ S then p i else bits n y0 i) = p := by
      ext i; by_cases hi : i ∈ S
      · simp [hi]
      · simp [p, hi, bits, (hfix i ((htestF i).2 hi)).1]
    have hq_s : (fun i => if i ∈ S then q i else bits n y0 i) = q := by
      ext i; by_cases hi : i ∈ S
      · simp [hi]
      · simp [q, hi, bits, (hfix i ((htestF i).2 hi)).2]
    have hcard' : 2 ≤ (S.filter fun i => p i = true ∧ q i = false).card := by
      have heq : (S.filter fun i => p i = true ∧ q i = false) =
          (Finset.univ.filter fun i => p i = true ∧ q i = false) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, h'⟩; exact h'
        · rintro ⟨hp', hq'⟩; refine ⟨?_, hp', hq'⟩; by_contra hni
          have hf := hfix i ((htestF i).2 hni); change bits n pm i = true at hp'; change bits n qm i = false at hq'; rw [hf.1] at hp'; rw [hf.2] at hq'; rw [hp'] at hq'; cases hq'
      rw [heq]; exact hcard
    refine MTreeC.no_ro_obs_on Tg hTg_ro hTg_mix S (Finset.Subset.refl S) p q ?_ ?_ hcard'
    · refine ⟨by rw [hp_s]; exact hpt, fun i hi hpi => ?_⟩
      have hup : (fun j => if j ∈ S then Function.update p i false j else bits n y0 j) = Function.update p i false := by
        ext j; by_cases hj : j ∈ S
        · simp [hj]
        · have hji : j ≠ i := fun h => by subst h; exact hj hi
          simp only [hj, ite_false, Function.update_of_ne hji]
          exact ((hfix j ((htestF j).2 hj)).1).symm
      rw [hup]; exact hpm i ((htest i).2 hi) hpi
    · refine ⟨by rw [hq_s]; exact hqf, fun i hi hqi => ?_⟩
      have hup : (fun j => if j ∈ S then Function.update q i true j else bits n y0 j) = Function.update q i true := by
        ext j; by_cases hj : j ∈ S
        · simp [hj]
        · have hji : j ≠ i := fun h => by subst h; exact hj hi
          simp only [hj, ite_false, Function.update_of_ne hji]
          exact ((hfix j ((htestF j).2 hj)).2).symm
      rw [hup]; exact hqm i ((htest i).2 hi) hqi

theorem zero_lrat_fo2_mono {n : ℕ} (f : (Fin n → Bool) → Bool) (hn : 2 ≤ n)
    (hmono : IsMono f) (hess : ∀ i : Fin n, Ess f i)
    (p0 q0 : Fin n → Bool) (hp0 : IsMinterm f p0) (hq0 : IsMaxterm f q0)
    (hcard0 : 2 ≤ (Finset.univ.filter fun i : Fin n => p0 i = true ∧ q0 i = false).card)
    (inWits : Fin n → Bool × ℕ × ℕ)
    (hinWits : ∀ i : Fin n, InputWitOk f i (inWits i).1 (inWits i).2.1 (inWits i).2.2)
    (modWits : Fin (2 ^ n) → ModWit)
    (hmodWits : ∀ sm : Fin (2 ^ n),
      let c := (Finset.univ.filter fun i : Fin n => sm.val.testBit i.val = true).card
      2 ≤ c → c < n → ModWitOk f sm.val (modWits sm)) :
    ∀ t : ℕ, HasCircuitSize n f t → n + 1 ≤ t := by
  intro t ht; by_contra hlt; push Not at hlt
  have htn : HasCircuitSize n f n := by
    obtain ⟨C, h1, h2, h3⟩ := ht; exact ⟨C, h1, le_trans h2 (by omega), h3⟩
  obtain ⟨M, hno0, hpos, hMev, _⟩ := reduce_mono_n_to_fo2 f hn hmono hess p0 q0 hp0 hq0 hcard0 htn
  have hno : ∀ j : Fin n, M.op j ≠ 2 := fun j hj => by have : 0 < notCount M := Finset.card_pos.2 ⟨j, by simp [hj]⟩; omega
  obtain ⟨wstar, hwlt, _, huniq⟩ := fo2_unique M (by omega) hno0 hpos
  by_cases hwn : wstar < n
  · let i : Fin n := ⟨wstar, hwn⟩
    exact no_fo2_input_of_wit M (by omega) hno hMev i (fun w hw hne => by have := huniq w hw hne; omega)
      (inWits i).1 (inWits i).2.1 (inWits i).2.2 (hinWits i)
  · let g : Fin n := ⟨wstar - n, by omega⟩
    have hwg : n + g.val = wstar := by dsimp [g]; omega
    exact no_fo2_gate_of_wits M hn hno hMev p0 q0 hp0 hq0 hcard0 g (by dsimp [g]; omega)
      (fun w hw hne => by rw [hwg] at hne; have := huniq w hw hne; omega) modWits hmodWits

theorem zero_lrat_fo2_anti {n : ℕ} (f : (Fin n → Bool) → Bool) (hn : 2 ≤ n)
    (hanti : IsAnti f) (hess : ∀ i : Fin n, Ess f i)
    (hf0 : f (fun _ => false) = true) (hf1 : f (fun _ => true) = false)
    (p0 q0 : Fin n → Bool)
    (hp0 : IsMinterm (fun x => !(f x)) p0) (hq0 : IsMaxterm (fun x => !(f x)) q0)
    (hcard0 : 2 ≤ (Finset.univ.filter fun i : Fin n => p0 i = true ∧ q0 i = false).card)
    (inWits : Fin n → Bool × ℕ × ℕ)
    (hinWits : ∀ i : Fin n, InputWitOk (fun x => !(f x)) i (inWits i).1 (inWits i).2.1 (inWits i).2.2)
    (modWits : Fin (2 ^ n) → ModWit)
    (hmodWits : ∀ sm : Fin (2 ^ n),
      let c := (Finset.univ.filter fun i : Fin n => sm.val.testBit i.val = true).card
      2 ≤ c → c < n → ModWitOk (fun x => !(f x)) sm.val (modWits sm)) :
    ∀ t : ℕ, HasCircuitSize n f t → n + 2 ≤ t := by
  intro t ht; by_contra hlt; push Not at hlt
  have htn1 : HasCircuitSize n f (n + 1) := by
    obtain ⟨C, h1, h2, h3⟩ := ht; exact ⟨C, h1, le_trans h2 (by omega), h3⟩
  obtain ⟨M, hno0, hpos, hMev, _⟩ := reduce_anti_n1_to_fo2 f hn hanti hess hf0 hf1 p0 q0 hp0 hq0 hcard0 htn1
  have hno : ∀ j : Fin n, M.op j ≠ 2 := fun j hj => by have : 0 < notCount M := Finset.card_pos.2 ⟨j, by simp [hj]⟩; omega
  obtain ⟨wstar, hwlt, _, huniq⟩ := fo2_unique M (by omega) hno0 hpos
  by_cases hwn : wstar < n
  · let i : Fin n := ⟨wstar, hwn⟩
    exact no_fo2_input_of_wit M (by omega) hno hMev i (fun w hw hne => by have := huniq w hw hne; omega)
      (inWits i).1 (inWits i).2.1 (inWits i).2.2 (hinWits i)
  · let g : Fin n := ⟨wstar - n, by omega⟩
    have hwg : n + g.val = wstar := by dsimp [g]; omega
    exact no_fo2_gate_of_wits M hn hno hMev p0 q0 hp0 hq0 hcard0 g (by dsimp [g]; omega)
      (fun w hw hne => by rw [hwg] at hne; have := huniq w hw hne; omega) modWits hmodWits

def fn (x : Fin 6 → Bool) : Bool := (938980245725183 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def p0 (i : Fin 6) : Bool := (13 : ℕ).testBit i.val
def q0 (i : Fin 6) : Bool := (49 : ℕ).testBit i.val

def inWits : Fin 6 → Bool × ℕ × ℕ
  | ⟨0, _⟩ => (true, 13, 49)
  | ⟨1, _⟩ => (false, 13, 49)
  | ⟨2, _⟩ => (false, 56, 35)
  | ⟨3, _⟩ => (true, 41, 30)
  | ⟨4, _⟩ => (true, 29, 49)
  | ⟨5, _⟩ => (true, 56, 39)

def modWits (sm : Fin 64) : ModWit :=
  match sm.val with
  | 3 => .notMod 1 12 48
  | 5 => .notMod 1 40 8
  | 6 => .notMod 2 48 9
  | 7 => .notMod 1 40 8
  | 9 => .notMod 8 48 4
  | 10 => .notMod 2 48 5
  | 11 => .notMod 2 48 4
  | 12 => .notMod 4 48 1
  | 13 => .notMod 4 48 0
  | 14 => .notMod 2 48 1
  | 15 => .notMod 2 48 0
  | 17 => .notMod 1 12 34
  | 18 => .notMod 16 36 32
  | 19 => .notMod 1 12 32
  | 20 => .notMod 4 9 32
  | 21 => .notMod 1 40 8
  | 22 => .notMod 4 9 32
  | 23 => .notMod 1 40 8
  | 24 => .notMod 8 5 32
  | 25 => .notMod 16 34 4
  | 26 => .notMod 8 5 32
  | 27 => .notMod 16 36 4
  | 28 => .notMod 8 33 1
  | 29 => .notMod 9 32 0
  | 30 => .notMod 8 33 1
  | 31 => .notMod 9 32 0
  | 33 => .notMod 1 12 8
  | 34 => .notMod 32 9 16
  | 35 => .notMod 1 12 8
  | 36 => .notMod 4 9 16
  | 37 => .notMod 5 8 16
  | 38 => .notMod 4 9 16
  | 39 => .notMod 5 8 16
  | 40 => .notMod 8 5 1
  | 41 => .notMod 9 4 0
  | 42 => .notMod 8 5 1
  | 43 => .notMod 9 4 0
  | 44 => .notMod 12 1 16
  | 45 => .notMod 32 18 0
  | 46 => .notMod 12 1 16
  | 47 => .notMod 34 16 0
  | 48 => .notMod 32 9 2
  | 49 => .notMod 1 12 2
  | 50 => .notMod 32 9 0
  | 51 => .notMod 1 12 0
  | 52 => .notMod 4 9 0
  | 53 => .notMod 5 8 0
  | 54 => .notMod 4 9 0
  | 55 => .notMod 5 8 0
  | 56 => .notMod 8 5 0
  | 57 => .notMod 9 4 0
  | 58 => .notMod 8 5 0
  | 59 => .notMod 9 4 0
  | 60 => .notMod 12 1 0
  | 61 => .notMod 48 2 0
  | 62 => .notMod 12 1 0
  | _ => .notMod 0 0 0

set_option maxHeartbeats 0 in
theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (938980245725183 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  zero_lrat_fo2_anti fn (by omega) (by decide) (by decide) (by decide) (by decide) p0 q0 (by decide) (by decide) (by decide) inWits (by decide) modWits (by decide)

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [1, 3], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [0, 3], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [4, 5], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [5, 6], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [7, 8], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [2, 9], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [10, 11], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.not [12]] 13

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 fn 8 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide⟩

end PEqualNP.Outside.V_meta_76734__k8

theorem PEqualNP.Outside.V_meta_76734__k8 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (938980245725183 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (938980245725183 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_76734__k8.upper, PEqualNP.Outside.V_meta_76734__k8.lower⟩
