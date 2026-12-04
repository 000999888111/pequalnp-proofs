import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2582_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover PEqualNP.EdgeOwnership

def rd (ρ : ℕ → Option Bool) (w : List Bool) (i : ℕ) : Bool := (ρ i).getD (w.getD i false)

def W (ρ : ℕ → Option Bool) (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => rd ρ w i)]) x

def val (ρ : ℕ → Option Bool) (gs : List Gate) (x : List Bool) (k : ℕ) : Bool := (W ρ gs x).getD k false

def R (ρ : ℕ → Option Bool) (gs : List Gate) (x : List Bool) (k : ℕ) : Bool := (ρ k).getD (val ρ gs x k)

theorem W_snoc (ρ : ℕ → Option Bool) (gs : List Gate) (g : Gate) (x : List Bool) :
    W ρ (gs ++ [g]) x = W ρ gs x ++ [g.op.eval (g.inputs.map fun i => R ρ gs x i)] := by
  unfold W
  rw [List.foldl_append]
  rfl

theorem W_length (ρ : ℕ → Option Bool) (gs : List Gate) (x : List Bool) :
    (W ρ gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [W]
  | append_singleton gs g ih => rw [W_snoc]; simp [ih]; omega

theorem val_lt {n : ℕ} {ρ : ℕ → Option Bool} {gs : List Gate} {g : Gate} {x : List Bool} (hx : x.length = n)
    {k : ℕ} (hk : k < n + gs.length) : val ρ (gs ++ [g]) x k = val ρ gs x k := by
  unfold val
  rw [W_snoc, List.getD_append _ _ _ _ (by rw [W_length]; omega)]

theorem val_top {n : ℕ} {ρ : ℕ → Option Bool} {gs : List Gate} {g : Gate} {x : List Bool} (hx : x.length = n) :
    val ρ (gs ++ [g]) x (n + gs.length) = g.op.eval (g.inputs.map fun i => R ρ gs x i) := by
  unfold val
  rw [W_snoc, List.getD_append_right _ _ _ _ (by rw [W_length]; omega)]
  have e0 : n + gs.length - (W ρ gs x).length = 0 := by rw [W_length]; omega
  rw [e0, List.getD_cons_zero]

theorem val_ge {n : ℕ} {ρ : ℕ → Option Bool} {gs : List Gate} {x : List Bool} (hx : x.length = n)
    {k : ℕ} (hk : n + gs.length ≤ k) : val ρ gs x k = false := by
  unfold val
  exact List.getD_eq_default _ _ (by rw [W_length]; omega)

theorem val_stable {n : ℕ} {ρ : ℕ → Option Bool} (gs ex : List Gate) {x : List Bool} (hx : x.length = n)
    {k : ℕ} (hk : k < n + gs.length) : val ρ (gs ++ ex) x k = val ρ gs x k := by
  induction ex using List.reverseRecOn with
  | nil => simp
  | append_singleton ex g ih =>
    rw [← List.append_assoc, val_lt hx (by simp; omega)]
    exact ih

theorem val_input {n : ℕ} {ρ : ℕ → Option Bool} (gs : List Gate) {x : List Bool} (hx : x.length = n)
    {k : ℕ} (hk : k < n) : val ρ gs x k = x.getD k false := by
  have h := val_stable (ρ := ρ) [] gs hx (k := k) (by simpa using hk)
  simpa [val, W] using h

theorem R_none (C : Circuit) (x : List Bool) : R (fun _ => none) C.gates x C.output = C.eval x := by
  simp [R, val, Circuit.eval, W, Circuit.wires, rd]

def AO (n : ℕ) (gs : List Gate) : Prop :=
  ∀ (j : ℕ) (g : Gate), gs[j]? = some g → ∃ a b, a < n + j ∧ b < n + j ∧ g.inputs = [a, b] ∧
    (g.op = GateOp.and ∨ g.op = GateOp.or)

theorem AO_init {n : ℕ} {gs : List Gate} {g : Gate} (h : AO n (gs ++ [g])) : AO n gs := by
  intro j g' hj
  obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hj
  exact h j g' (by rw [List.getElem?_append_left hlt]; exact hj)

theorem AO_last {n : ℕ} {gs : List Gate} {g : Gate} (h : AO n (gs ++ [g])) :
    ∃ a b, a < n + gs.length ∧ b < n + gs.length ∧ g.inputs = [a, b] ∧
      (g.op = GateOp.and ∨ g.op = GateOp.or) := h gs.length g (by simp)

theorem AO_of {n : ℕ} {C : Circuit} (h : PEqualNP.TopForm.IsAO2 n C) : AO n C.gates := by
  intro j g hj
  obtain ⟨hlt, hg⟩ := List.getElem?_eq_some_iff.mp hj
  have hmem : g ∈ C.gates := hg ▸ List.getElem_mem hlt
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp (h.2.2 g hmem)
  have hrb := h.2.1 j hlt
  have hga : gateAt C j = g := by
    simp [gateAt, List.getD_eq_getElem?_getD, hj]
  rw [hga, hab] at hrb
  exact ⟨a, b, hrb a (by simp), hrb b (by simp), hab, h.1 g hmem⟩

theorem eval_and (p q : Bool) : GateOp.eval GateOp.and [p, q] = (p && q) := by simp [GateOp.eval]

theorem eval_or (p q : Bool) : GateOp.eval GateOp.or [p, q] = (p || q) := by simp [GateOp.eval]

def le2 (ρ ρ' : ℕ → Option Bool) : Prop := ∀ i, ρ i = ρ' i ∨ ρ i = some false ∨ ρ' i = some true

theorem R_of_val {ρ ρ' : ℕ → Option Bool} (hρ : le2 ρ ρ') {gs : List Gate} {x x' : List Bool}
    (hv : ∀ k, val ρ gs x k = true → val ρ' gs x' k = true) :
    ∀ k, R ρ gs x k = true → R ρ' gs x' k = true := by
  intro i hi
  unfold R at hi ⊢
  rcases hρ i with h | h | h
  · rw [← h]
    cases hri : ρ i with
    | none => rw [hri] at hi; exact hv i hi
    | some v => rw [hri] at hi; exact hi
  · rw [h] at hi
    simp at hi
  · rw [h]; rfl

theorem val_mono {n : ℕ} {ρ ρ' : ℕ → Option Bool} (hρ : le2 ρ ρ') {x x' : List Bool} (hx : x.length = n)
    (hx' : x'.length = n) (hxx : ∀ i, x.getD i false = true → x'.getD i false = true) (gs : List Gate)
    (hgs : AO n gs) : ∀ k, val ρ gs x k = true → val ρ' gs x' k = true := by
  induction gs using List.reverseRecOn with
  | nil => intro k hk; exact hxx k hk
  | append_singleton gs g ih =>
    have ih := ih (AO_init hgs)
    obtain ⟨a, b, -, -, hin, hop⟩ := AO_last hgs
    have hR := R_of_val hρ ih
    intro k hk
    rcases Nat.lt_trichotomy k (n + gs.length) with hlt | heq | hgt
    · rw [val_lt hx hlt] at hk
      rw [val_lt hx' hlt]
      exact ih k hk
    · subst heq
      rw [val_top hx, hin] at hk
      rw [val_top hx', hin]
      rcases hop with h | h
      · rw [h] at hk ⊢
        simp only [List.map_cons, List.map_nil, eval_and, Bool.and_eq_true] at hk ⊢
        exact ⟨hR a hk.1, hR b hk.2⟩
      · rw [h] at hk ⊢
        simp only [List.map_cons, List.map_nil, eval_or, Bool.or_eq_true] at hk ⊢
        exact hk.imp (hR a) (hR b)
    · rw [val_ge hx (by simp; omega)] at hk
      exact absurd hk (by simp)

theorem R_mono {n : ℕ} {ρ ρ' : ℕ → Option Bool} (hρ : le2 ρ ρ') {x x' : List Bool} (hx : x.length = n)
    (hx' : x'.length = n) (hxx : ∀ i, x.getD i false = true → x'.getD i false = true) (gs : List Gate)
    (hgs : AO n gs) : ∀ k, R ρ gs x k = true → R ρ' gs x' k = true :=
  R_of_val hρ (val_mono hρ hx hx' hxx gs hgs)

def cvs (n : ℕ) (F : Finset ℕ) (gs : List Gate) : List (Fin n → ℕ) :=
  gs.foldl (fun l g => l ++ [(g.inputs.map fun a => if a ∈ F then 0 else l.getD a 0).sum])
    (List.ofFn fun i : Fin n => Pi.single i 1)

def cv (n : ℕ) (F : Finset ℕ) (gs : List Gate) (k : ℕ) : Fin n → ℕ := (cvs n F gs).getD k 0

def ce (n : ℕ) (F : Finset ℕ) (gs : List Gate) (k : ℕ) : Fin n → ℕ := if k ∈ F then 0 else cv n F gs k

theorem cvs_snoc (n : ℕ) (F : Finset ℕ) (gs : List Gate) (g : Gate) :
    cvs n F (gs ++ [g]) = cvs n F gs ++ [(g.inputs.map fun a => ce n F gs a).sum] := by
  unfold cvs
  rw [List.foldl_append]
  rfl

theorem cvs_length (n : ℕ) (F : Finset ℕ) (gs : List Gate) : (cvs n F gs).length = n + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [cvs]
  | append_singleton gs g ih => rw [cvs_snoc]; simp [ih]; omega

theorem cv_lt {n : ℕ} {F : Finset ℕ} {gs : List Gate} {g : Gate} {k : ℕ} (hk : k < n + gs.length) :
    cv n F (gs ++ [g]) k = cv n F gs k := by
  unfold cv
  rw [cvs_snoc, List.getD_append _ _ _ _ (by rw [cvs_length]; omega)]

theorem cv_top {n : ℕ} {F : Finset ℕ} {gs : List Gate} {g : Gate} :
    cv n F (gs ++ [g]) (n + gs.length) = (g.inputs.map fun a => ce n F gs a).sum := by
  unfold cv
  rw [cvs_snoc, List.getD_append_right _ _ _ _ (by rw [cvs_length])]
  have e0 : n + gs.length - (cvs n F gs).length = 0 := by rw [cvs_length]; omega
  rw [e0, List.getD_cons_zero]

theorem ce_lt {n : ℕ} {F : Finset ℕ} {gs : List Gate} {g : Gate} {k : ℕ} (hk : k < n + gs.length) :
    ce n F (gs ++ [g]) k = ce n F gs k := by
  unfold ce
  rw [cv_lt hk]

theorem cv_input {n : ℕ} {F : Finset ℕ} (gs : List Gate) {k : ℕ} (hk : k < n) :
    cv n F gs k = Pi.single (⟨k, hk⟩ : Fin n) 1 := by
  induction gs using List.reverseRecOn with
  | nil => simp [cv, cvs, List.getD_eq_getElem?_getD, hk]
  | append_singleton gs g ih => rw [cv_lt (by omega)]; exact ih

def Closed {n : ℕ} (Base : ((Fin n → Bool) → Bool) → (Fin n → ℕ) → Prop) : Prop :=
  (∀ (b : Bool) (c : Fin n → ℕ), Base (fun _ => b) c) ∧
  (∀ i : Fin n, Base (fun x => x i) (Pi.single i 1)) ∧
  (∀ h1 c1 h2 c2, Base h1 c1 → Base h2 c2 → Base (fun x => h1 x && h2 x) (c1 + c2)) ∧
  (∀ h1 c1 h2 c2, Base h1 c1 → Base h2 c2 → Base (fun x => h1 x || h2 x) (c1 + c2))

theorem region {n : ℕ} {Base : ((Fin n → Bool) → Bool) → (Fin n → ℕ) → Prop} (hB : Closed Base)
    (F : Finset ℕ) (ρ : ℕ → Option Bool) (gs : List Gate) (hgs : AO n gs) :
    ∀ k, k < n + gs.length → (∀ i, i < k → i ∈ F → ρ i ≠ none) →
      Base (fun x : Fin n → Bool => val ρ gs (List.ofFn x) k) (cv n F gs k) := by
  induction gs using List.reverseRecOn with
  | nil =>
    intro k hk _
    have hk' : k < n := by simpa using hk
    have e1 : (fun x : Fin n → Bool => val ρ [] (List.ofFn x) k) = fun x => x ⟨k, hk'⟩ := by
      funext x
      simp [val, W, List.getD_eq_getElem?_getD, hk']
    rw [e1, cv_input [] hk']
    exact hB.2.1 _
  | append_singleton gs g ih =>
    have ih := ih (AO_init hgs)
    obtain ⟨a, b, ha, hb, hin, hop⟩ := AO_last hgs
    intro k hk hF
    rcases Nat.lt_or_ge k (n + gs.length) with hlt | hge
    · have e1 : (fun x : Fin n → Bool => val ρ (gs ++ [g]) (List.ofFn x) k) =
          fun x => val ρ gs (List.ofFn x) k := by
        funext x
        exact val_lt (by simp) hlt
      rw [e1, cv_lt hlt]
      exact ih k hlt hF
    · have hkeq : k = n + gs.length := by simp at hk; omega
      subst hkeq
      have hrd : ∀ i, i < n + gs.length →
          Base (fun x : Fin n → Bool => R ρ gs (List.ofFn x) i) (ce n F gs i) := by
        intro i hi
        cases hri : ρ i with
        | some v =>
          have e : (fun x : Fin n → Bool => R ρ gs (List.ofFn x) i) = fun _ => v := by
            funext x; simp [R, hri]
          rw [e]
          exact hB.1 _ _
        | none =>
          have hiF : i ∉ F := fun h => hF i hi h hri
          have e : (fun x : Fin n → Bool => R ρ gs (List.ofFn x) i) =
              fun x => val ρ gs (List.ofFn x) i := by
            funext x; simp [R, hri]
          rw [e]
          have ece : ce n F gs i = cv n F gs i := by simp [ce, hiF]
          rw [ece]
          exact ih i hi (fun i' hi' => hF i' (by omega))
      have e2 : ([a, b].map fun a => ce n F gs a).sum = ce n F gs a + ce n F gs b := by simp
      rw [cv_top, hin, e2]
      rcases hop with h | h
      · have e1 : (fun x : Fin n → Bool => val ρ (gs ++ [g]) (List.ofFn x) (n + gs.length)) =
            fun x => (R ρ gs (List.ofFn x) a && R ρ gs (List.ofFn x) b) := by
          funext x
          rw [val_top (by simp), hin, h]
          exact eval_and _ _
        rw [e1]
        exact hB.2.2.1 _ _ _ _ (hrd a ha) (hrd b hb)
      · have e1 : (fun x : Fin n → Bool => val ρ (gs ++ [g]) (List.ofFn x) (n + gs.length)) =
            fun x => (R ρ gs (List.ofFn x) a || R ρ gs (List.ofFn x) b) := by
          funext x
          rw [val_top (by simp), hin, h]
          exact eval_or _ _
        rw [e1]
        exact hB.2.2.2 _ _ _ _ (hrd a ha) (hrd b hb)

theorem region_read {n : ℕ} {Base : ((Fin n → Bool) → Bool) → (Fin n → ℕ) → Prop} (hB : Closed Base)
    (F : Finset ℕ) (ρ : ℕ → Option Bool) (gs : List Gate) (hgs : AO n gs) (k : ℕ) (hk : k < n + gs.length)
    (hF : ∀ i, i ≤ k → i ∈ F → ρ i ≠ none) :
    Base (fun x : Fin n → Bool => R ρ gs (List.ofFn x) k) (ce n F gs k) := by
  cases hri : ρ k with
  | some v =>
    have e : (fun x : Fin n → Bool => R ρ gs (List.ofFn x) k) = fun _ => v := by
      funext x; simp [R, hri]
    rw [e]
    exact hB.1 _ _
  | none =>
    have hiF : k ∉ F := fun h => hF k (le_refl k) h hri
    have e : (fun x : Fin n → Bool => R ρ gs (List.ofFn x) k) = fun x => val ρ gs (List.ofFn x) k := by
      funext x; simp [R, hri]
    rw [e]
    have ece : ce n F gs k = cv n F gs k := by simp [ce, hiF]
    rw [ece]
    exact region hB F ρ gs hgs k hk (fun i hi => hF i (by omega))

def pinsG (gs : List Gate) : List ℕ := gs.flatMap (fun g => g.inputs)

theorem pinsG_snoc (gs : List Gate) (g : Gate) : pinsG (gs ++ [g]) = pinsG gs ++ g.inputs := by
  simp [pinsG]

theorem pinsG_lt {n : ℕ} (gs : List Gate) (hgs : AO n gs) : ∀ a ∈ pinsG gs, a < n + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [pinsG]
  | append_singleton gs g ih =>
    obtain ⟨a, b, ha, hb, hin, -⟩ := AO_last hgs
    intro c hc
    rw [pinsG_snoc, hin] at hc
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    simp only [List.length_append, List.length_singleton]
    rcases hc with h | rfl | rfl
    · have := ih (AO_init hgs) c h
      omega
    · omega
    · omega

def gw (n : ℕ) (F : Finset ℕ) (gs : List Gate) (i : Fin n) (a : ℕ) : ℕ :=
  if n ≤ a ∧ a ∉ F then cv n F gs a i else 0

theorem ce_split {n : ℕ} {F : Finset ℕ} (gs : List Gate) (hF : ∀ k ∈ F, n ≤ k) (i : Fin n) (a : ℕ) :
    ce n F gs a i = (if a = i.val then 1 else 0) + gw n F gs i a := by
  unfold ce gw
  by_cases haF : a ∈ F
  · have h1 := hF a haF
    have h2 : a ≠ i.val := by omega
    simp [haF, h2]
  · by_cases han : n ≤ a
    · have h2 : a ≠ i.val := by omega
      simp [haF, han, h2]
    · have han' : a < n := by omega
      rw [cv_input gs han']
      by_cases h2 : a = i.val
      · subst h2
        simp [haF]
      · have h3 : i ≠ ⟨a, han'⟩ := fun h => h2 (by rw [h])
        simp [haF, han, h2, h3]

theorem count_id {n : ℕ} {F : Finset ℕ} (hF : ∀ k ∈ F, n ≤ k) (gs : List Gate) (hgs : AO n gs) (i : Fin n) :
    ∑ m ∈ Finset.Ico n (n + gs.length), cv n F gs m i =
      (pinsG gs).count i.val + ((pinsG gs).map (gw n F gs i)).sum := by
  induction gs using List.reverseRecOn with
  | nil => simp [pinsG]
  | append_singleton gs g ih =>
    have ih := ih (AO_init hgs)
    obtain ⟨a, b, ha, hb, hin, -⟩ := AO_last hgs
    have hgw : ∀ c, c < n + gs.length → gw n F (gs ++ [g]) i c = gw n F gs i c := by
      intro c hc
      unfold gw
      rw [cv_lt hc]
    have e1 : ∑ m ∈ Finset.Ico n (n + (gs ++ [g]).length), cv n F (gs ++ [g]) m i =
        ∑ m ∈ Finset.Ico n (n + gs.length), cv n F gs m i + (ce n F gs a i + ce n F gs b i) := by
      have e0 : n + (gs ++ [g]).length = n + gs.length + 1 := by simp; omega
      rw [e0, Finset.sum_Ico_succ_top (by omega), cv_top, hin]
      congr 1
      · exact Finset.sum_congr rfl (fun m hm => by rw [cv_lt (Finset.mem_Ico.mp hm).2])
    have e2 : ((pinsG (gs ++ [g])).map (gw n F (gs ++ [g]) i)).sum =
        ((pinsG gs).map (gw n F gs i)).sum + (gw n F gs i a + gw n F gs i b) := by
      rw [pinsG_snoc, hin, List.map_append, List.sum_append]
      congr 1
      · exact congrArg List.sum (List.map_congr_left (fun c hc => hgw c (pinsG_lt gs (AO_init hgs) c hc)))
      · simp [hgw a ha, hgw b hb]
    have e3 : (pinsG (gs ++ [g])).count i.val =
        (pinsG gs).count i.val + ((if a = i.val then 1 else 0) + (if b = i.val then 1 else 0)) := by
      rw [pinsG_snoc, hin, List.count_append]
      congr 1
      by_cases h1 : a = i.val <;> by_cases h2 : b = i.val <;> simp [h1, h2]
    rw [e1, e2, e3, ih, ce_split gs hF i a, ce_split gs hF i b]
    omega

theorem count_le {n : ℕ} {F : Finset ℕ} (hF : ∀ k ∈ F, n ≤ k) (gs : List Gate) (hgs : AO n gs)
    (hFlt : ∀ k ∈ F, k < n + gs.length) (o : ℕ) (ho : o < n + gs.length)
    (h1 : ∀ k, n ≤ k → k ∉ F → (pinsG gs ++ [o]).count k ≤ 1) (i : Fin n) :
    (ce n F gs o + ∑ k ∈ F, cv n F gs k) i ≤ (pinsG gs ++ [o]).count i.val := by
  classical
  have hid := count_id hF gs hgs i
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ, T = (pinsG gs).toFinset.filter (fun a => n ≤ a ∧ a ∉ F) := ⟨_, rfl⟩
  obtain ⟨S3, hS3⟩ : ∃ S3 : Finset ℕ, S3 = if n ≤ o ∧ o ∉ F then {o} else ∅ := ⟨_, rfl⟩
  have hcG : ∀ k, n ≤ k → k ∉ F → (pinsG gs).count k + (if o = k then 1 else 0) ≤ 1 := by
    intro k hk hkF
    have h2 := h1 k hk hkF
    rw [List.count_append] at h2
    by_cases hok : o = k
    · subst hok; simpa using h2
    · simp [hok]; simp [hok] at h2; exact h2
  have hL : ((pinsG gs).map (gw n F gs i)).sum ≤ ∑ m ∈ T, cv n F gs m i := by
    rw [Finset.sum_list_map_count, hT, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro m _
    unfold gw
    by_cases hc : n ≤ m ∧ m ∉ F
    · have h2 := hcG m hc.1 hc.2
      have h3 : (pinsG gs).count m ≤ 1 := by omega
      simp only [hc, and_self, ite_true, not_false_eq_true, smul_eq_mul]
      calc (pinsG gs).count m * cv n F gs m i ≤ 1 * cv n F gs m i := Nat.mul_le_mul_right _ h3
        _ = cv n F gs m i := one_mul _
    · simp [hc]
  have hgo : gw n F gs i o = ∑ m ∈ S3, cv n F gs m i := by
    unfold gw
    rw [hS3]
    by_cases hc : n ≤ o ∧ o ∉ F
    · simp [hc]
    · simp [hc]
  have hdFT : Disjoint F T := by
    rw [Finset.disjoint_left]
    intro k hk hkT
    rw [hT] at hkT
    exact (Finset.mem_filter.mp hkT).2.2 hk
  have hdS : Disjoint (F ∪ T) S3 := by
    rw [Finset.disjoint_left]
    intro k hk hk3
    rw [hS3] at hk3
    by_cases hc : n ≤ o ∧ o ∉ F
    · simp [hc] at hk3
      subst hk3
      rcases Finset.mem_union.mp hk with h | h
      · exact hc.2 h
      · rw [hT] at h
        have h4 : k ∈ pinsG gs := List.mem_toFinset.mp (Finset.mem_filter.mp h).1
        have h5 : 0 < (pinsG gs).count k := List.count_pos_iff.mpr h4
        have h6 := hcG k hc.1 hc.2
        simp at h6
        omega
    · simp [hc] at hk3
  have hsub : (F ∪ T) ∪ S3 ⊆ Finset.Ico n (n + gs.length) := by
    intro k hk
    rw [Finset.mem_Ico]
    rcases Finset.mem_union.mp hk with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact ⟨hF k h, hFlt k h⟩
      · rw [hT] at h
        exact ⟨(Finset.mem_filter.mp h).2.1, pinsG_lt gs hgs k (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)⟩
    · rw [hS3] at h
      by_cases hc : n ≤ o ∧ o ∉ F
      · simp [hc] at h
        subst h
        exact ⟨hc.1, ho⟩
      · simp [hc] at h
  have hsum := Finset.sum_le_sum_of_subset (f := fun m => cv n F gs m i) hsub
  rw [Finset.sum_union hdS, Finset.sum_union hdFT] at hsum
  have e5 : (ce n F gs o + ∑ k ∈ F, cv n F gs k) i = ce n F gs o i + ∑ k ∈ F, cv n F gs k i := by
    simp [Finset.sum_apply]
  have e6 : (pinsG gs ++ [o]).count i.val = (pinsG gs).count i.val + (if o = i.val then 1 else 0) := by
    rw [List.count_append]
    by_cases h : o = i.val <;> simp [h]
  rw [e5, e6, ce_split gs hF i o, hgo]
  omega

theorem R_none_eq (gs : List Gate) (x : List Bool) (k : ℕ) :
    R (fun _ => none) gs x k = val (fun _ => none) gs x k := rfl

theorem oneEach_len {n m : ℕ} (u : Fin n) (v : Fin m) :
    (PEqualNP.Represents.oneEach u v).length = n + m := by
  simp [PEqualNP.Represents.oneEach]

theorem oneEach_getD {n m : ℕ} (u : Fin n) (v : Fin m) (i : ℕ) :
    (PEqualNP.Represents.oneEach u v).getD i false = decide (i = u.val ∨ i = n + v.val) := by
  unfold PEqualNP.Represents.oneEach
  rcases Nat.lt_or_ge i n with h | h
  · have e1 : (List.ofFn (fun i : Fin n => decide (i = u)) ++
        List.ofFn (fun j : Fin m => decide (j = v))).getD i false = decide ((⟨i, h⟩ : Fin n) = u) := by
      rw [List.getD_append _ _ _ _ (by simpa using h)]
      simp [List.getD_eq_getElem?_getD, h]
    rw [e1]
    exact decide_eq_decide.mpr ⟨fun hh => Or.inl (by rw [← hh]), fun hh => by
      rcases hh with hh | hh
      · exact Fin.ext hh
      · omega⟩
  · rw [List.getD_append_right _ _ _ _ (by simpa using h)]
    simp only [List.length_ofFn]
    by_cases h2 : i - n < m
    · have e1 : (List.ofFn (fun j : Fin m => decide (j = v))).getD (i - n) false =
          decide ((⟨i - n, h2⟩ : Fin m) = v) := by
        simp [List.getD_eq_getElem?_getD, h2]
      rw [e1]
      exact decide_eq_decide.mpr ⟨fun hh => Or.inr (by rw [← hh]; simp; omega), fun hh => by
        rcases hh with hh | hh
        · have := u.isLt; omega
        · exact Fin.ext (by simp; omega)⟩
    · have e1 : (List.ofFn (fun j : Fin m => decide (j = v))).getD (i - n) false = false := by
        simp [List.getD_eq_getElem?_getD, h2]
      rw [e1]
      symm
      rw [decide_eq_false_iff_not]
      intro hh
      have := u.isLt
      have := v.isLt
      omega

theorem ev_mono {n : ℕ} (C : Circuit) (hC : AO n C.gates) {x x' : List Bool} (hx : x.length = n)
    (hx' : x'.length = n) (h : ∀ i, x.getD i false = true → x'.getD i false = true) :
    C.eval x = true → C.eval x' = true := by
  intro he
  rw [← R_none C] at he ⊢
  exact R_mono (fun i => Or.inl rfl) hx hx' h C.gates hC C.output he

theorem val_selfs {n : ℕ} {ρ : ℕ → Option Bool} {x : List Bool} (hx : x.length = n) (g : ℕ)
    (gs : List Gate) (hgs : AO n gs)
    (hρ : ∀ k v, ρ k = some v → k < g → k < n + gs.length → val (fun _ => none) gs x k = v) :
    ∀ k, k ≤ g → val ρ gs x k = val (fun _ => none) gs x k := by
  induction gs using List.reverseRecOn with
  | nil => intro k _; rfl
  | append_singleton gs gl ih =>
    have ih := ih (AO_init hgs) (fun k v h1 h2 h3 => by
      rw [← hρ k v h1 h2 (by simp; omega), val_lt hx h3])
    obtain ⟨a, b, ha, hb, hin, hop⟩ := AO_last hgs
    intro k hk
    rcases Nat.lt_trichotomy k (n + gs.length) with hlt | heq | hgt
    · rw [val_lt hx hlt, val_lt hx hlt]
      exact ih k hk
    · subst heq
      have hR : ∀ c, c < n + gs.length → R ρ gs x c = R (fun _ => none) gs x c := by
        intro c hc
        rw [R_none_eq]
        unfold R
        cases hρc : ρ c with
        | none => exact ih c (by omega)
        | some v =>
          have h5 := hρ c v hρc (by omega) (by simp; omega)
          rw [val_lt hx hc] at h5
          simp [h5]
      rw [val_top hx, val_top hx, hin]
      simp only [List.map_cons, List.map_nil]
      rw [hR a ha, hR b hb]
    · rw [val_ge hx (by simp; omega), val_ge hx (by simp; omega)]

theorem list_ext_getD (l1 l2 : List Bool) (hl : l1.length = l2.length)
    (h : ∀ k, l1.getD k false = l2.getD k false) : l1 = l2 := by
  apply List.ext_getElem hl
  intro k h1 h2
  have h3 := h k
  simpa [List.getD_eq_getElem?_getD, h1, h2] using h3

theorem getD_ofFn {N : ℕ} (X : Fin N → Bool) (k : ℕ) (hk : k < N) :
    (List.ofFn X).getD k false = X ⟨k, hk⟩ := by
  simp [List.getD_eq_getElem?_getD, hk]

theorem getD_ofFn_ge {N : ℕ} (X : Fin N → Bool) (k : ℕ) (hk : N ≤ k) :
    (List.ofFn X).getD k false = false := by
  have h : ¬ k < N := by omega
  simp [List.getD_eq_getElem?_getD, h]

theorem R_lt {n : ℕ} {ρ : ℕ → Option Bool} {gs : List Gate} {g : Gate} {x : List Bool} (hx : x.length = n)
    {k : ℕ} (hk : k < n + gs.length) : R ρ (gs ++ [g]) x k = R ρ gs x k := by
  unfold R
  rw [val_lt hx hk]

theorem val_gate {n : ℕ} {ρ : ℕ → Option Bool} {x : List Bool} (hx : x.length = n) (gs : List Gate)
    (hgs : AO n gs) : ∀ (j : ℕ) (g : Gate), gs[j]? = some g →
      val ρ gs x (n + j) = g.op.eval (g.inputs.map fun a => R ρ gs x a) := by
  induction gs using List.reverseRecOn with
  | nil => intro j g hj; simp at hj
  | append_singleton gs gl ih =>
    have ih := ih (AO_init hgs)
    intro j g hj
    obtain ⟨hl, -⟩ := List.getElem?_eq_some_iff.mp hj
    have hl' : j < gs.length + 1 := by simpa using hl
    obtain ⟨a, b, ha, hb, hin, -⟩ := hgs j g hj
    rw [hin]
    simp only [List.map_cons, List.map_nil]
    rcases Nat.lt_or_ge j gs.length with h1 | h1
    · rw [List.getElem?_append_left h1] at hj
      rw [val_lt hx (by omega), ih j g hj, hin, R_lt hx (by omega), R_lt hx (by omega)]
      simp only [List.map_cons, List.map_nil]
    · have hjl : j = gs.length := by omega
      subst hjl
      simp at hj
      subst hj
      rw [val_top hx, hin]
      simp only [List.map_cons, List.map_nil]
      rw [R_lt hx ha, R_lt hx hb]

def BaseD {N : ℕ} (h : (Fin N → Bool) → Bool) (c : Fin N → ℕ) : Prop :=
  ∀ X X' : Fin N → Bool, (∀ k, c k ≠ 0 → X k = X' k) → h X = h X'

theorem BaseD_closed (N : ℕ) : Closed (BaseD (N := N)) := by
  refine ⟨fun b c X X' _ => rfl, fun k X X' h => ?_, fun h1 c1 h2 c2 P1 P2 X X' h => ?_,
    fun h1 c1 h2 c2 P1 P2 X X' h => ?_⟩
  · exact h k (by simp)
  · have e1 := P1 X X' (fun k hk => h k (by rw [Pi.add_apply]; omega))
    have e2 := P2 X X' (fun k hk => h k (by rw [Pi.add_apply]; omega))
    simp only [e1, e2]
  · have e1 := P1 X X' (fun k hk => h k (by rw [Pi.add_apply]; omega))
    have e2 := P2 X X' (fun k hk => h k (by rw [Pi.add_apply]; omega))
    simp only [e1, e2]

def gateOf (C : Circuit) (j : ℕ) : Gate := C.gates.getD j ⟨.or,[]⟩

theorem gate_spec {N : ℕ} (C : Circuit) (h : AO N C.gates) (j : ℕ) (hj : j < C.size) :
    ∃ a b, a < N+j ∧ b < N+j ∧ (gateOf C j).inputs = [a,b] ∧
      ((gateOf C j).op = .and ∨ (gateOf C j).op = .or) := by
  apply h j
  simp [gateOf,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show j < C.gates.length from hj)]

def clamp (N : ℕ) (F : Finset ℕ) (σ : ℕ → Bool) (k : ℕ) : Option Bool :=
  if N ≤ k ∧ k-N ∈ F then some (σ (k-N)) else none

def lifted (N : ℕ) (F : Finset ℕ) := F.image (fun j => N+j)

theorem mem_lifted (N k : ℕ) (F : Finset ℕ) : k ∈ lifted N F ↔ N ≤ k ∧ k-N ∈ F := by
  simp only [lifted,Finset.mem_image]
  constructor
  · rintro ⟨j,hj,rfl⟩
    simpa using hj
  · rintro ⟨hn,hj⟩
    exact ⟨_,hj,by omega⟩

theorem cv_gate {N : ℕ} (F : Finset ℕ) (gs : List Gate) (hao : AO N gs) :
    ∀ j g, gs[j]? = some g → cv N F gs (N+j) = (g.inputs.map (fun a => ce N F gs a)).sum := by
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton gs gl ih =>
    intro j g hj
    obtain ⟨hl,-⟩ := List.getElem?_eq_some_iff.mp hj
    have hlt : j < gs.length+1 := by simpa using hl
    obtain ⟨a,b,ha,hb,hin,-⟩ := hao j g hj
    by_cases h : j < gs.length
    · rw [List.getElem?_append_left h] at hj
      rw [cv_lt (by omega),ih (AO_init hao) j g hj,hin]
      simp only [List.map_cons,List.map_nil,ce_lt (show a < N+gs.length by omega),ce_lt (show b < N+gs.length by omega)]
    · have he : j=gs.length := by omega
      subst j
      simp at hj
      subst g
      rw [cv_top,hin]
      simp only [List.map_cons,List.map_nil,ce_lt ha,ce_lt hb]

def limit (N : ℕ) (C : Circuit) := N+C.size

def observed {N : ℕ} (C : Circuit) (t : ℕ) (X : Fin N → Bool) :=
  if t=limit N C then C.eval (List.ofFn X) else val (fun _ => none) C.gates (List.ofFn X) t

def localRead (N : ℕ) (C : Circuit) (F : Finset ℕ) (t : ℕ) :=
  if t=limit N C then ce N F C.gates C.output else cv N F C.gates t

def history {N : ℕ} (C : Circuit) (F : Finset ℕ) (t : ℕ) (X : Fin N → Bool) (k : ℕ) :=
  if k ∈ F then some (if k<t then observed C k X else false) else none

def frozenAt {N : ℕ} (C : Circuit) (t : ℕ) (ρ : ℕ → Option Bool) (X : Fin N → Bool) :=
  if t=limit N C then R ρ C.gates (List.ofFn X) C.output else val ρ C.gates (List.ofFn X) t

theorem replay {N : ℕ} (C : Circuit) (hao : AO N C.gates) (ho : C.output < limit N C) (F : Finset ℕ)
    (hf : ∀ g ∈ F, g < limit N C) (t : ℕ) (X : Fin N → Bool) :
    frozenAt C t (history C F t X) X = observed C t X := by
  have vs := val_selfs (ρ := history C F t X) (by simp : (List.ofFn X).length = N) t C.gates hao
    (fun k b hk hlt _ => by
      by_cases hm : k ∈ F
      · have ne := (hf k hm).ne
        simpa only [history,hm,hlt,ite_true,observed,ite_eq_right ne,Option.some.injEq] using hk
      · simp [history,hm] at hk)
  by_cases top : t=limit N C
  · subst t
    simp only [frozenAt,observed,ite_true,R,history,ho]
    by_cases hm : C.output ∈ F
    · simp only [hm,ite_true,Option.getD_some]
      rw [ite_eq_right ho.ne,← R_none_eq,R_none]
    · simp only [hm,ite_false,Option.getD_none]
      rw [vs _ ho.le,← R_none_eq,R_none]
  · simpa only [frozenAt,observed,ite_eq_right top] using vs t le_rfl

theorem local_base {N : ℕ} (C : Circuit) (hao : AO N C.gates) (ho : C.output < limit N C) (F : Finset ℕ)
    (hf : ∀ g ∈ F, g < limit N C) (t : ℕ) (ht : t ∈ insert (limit N C) F) (X : Fin N → Bool)
    (P : ((Fin N → Bool) → Bool) → (Fin N → ℕ) → Prop) (hp : Closed P) :
    P (frozenAt C t (history C F t X)) (localRead N C F t) := by
  unfold frozenAt
  have clamp (k : ℕ) (hk : k ∈ F) : history C F t X k ≠ none := by simp [history,hk]
  rcases Finset.mem_insert.mp ht with eq | hm
  · subst t
    simp only [localRead,ite_true]
    exact region_read hp F _ _ hao _ ho (fun i _ hi => clamp i hi)
  · have lt := hf t hm
    simp only [localRead,ite_eq_right lt.ne]
    exact region hp F _ _ hao _ lt (fun i _ hi => clamp i hi)

theorem propagate {N : ℕ} (C : Circuit) (hao : AO N C.gates) (ho : C.output < limit N C) (F : Finset ℕ)
    (hf : ∀ g ∈ F, g < limit N C) (X Y : Fin N → Bool) (K : ℕ)
    (modifies : ∀ t ∈ insert (limit N C) F, t ≤ K →
      (∃ a, 0 < localRead N C F t a ∧ X a ≠ Y a) → observed C t X = observed C t Y) :
    ∀ t ∈ insert (limit N C) F, t ≤ K → observed C t X = observed C t Y := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht hK
    by_cases changeAt : ∃ a, 0 < localRead N C F t a ∧ X a ≠ Y a
    · exact modifies t ht hK changeAt
    have hist : history C F t X = history C F t Y := by
      funext k
      by_cases hm : k ∈ F <;> by_cases hl : k<t <;> simp [history,hm,hl]
      exact ih k hl (Finset.mem_insert_of_mem hm) (by omega)
    rw [← replay C hao ho F hf t X,← replay C hao ho F hf t Y,← hist]
    exact local_base C hao ho F hf t ht X _ (BaseD_closed N) X Y (fun a ha => by
      by_contra ne
      exact changeAt ⟨a,Nat.pos_of_ne_zero ha,ne⟩)

theorem total_locals {N : ℕ} (C : Circuit) (hao : AO N C.gates) (ho : C.output < limit N C) (F : Finset ℕ)
    (hge : ∀ g ∈ F, N ≤ g) (hf : ∀ g ∈ F, g < limit N C)
    (h1 : ∀ k, N ≤ k → k ∉ F → (pinsG C.gates ++ [C.output]).count k ≤ 1) (a : Fin N) :
    ∑ t ∈ insert (limit N C) F, localRead N C F t a ≤ (pinsG C.gates ++ [C.output]).count a.val := by
  have hn : limit N C ∉ F := fun h => (Nat.lt_irrefl _ (hf _ h))
  rw [Finset.sum_insert hn]
  have eq : ∑ k ∈ F, localRead N C F k a = ∑ k ∈ F, cv N F C.gates k a :=
    Finset.sum_congr rfl (fun k hk => by simp [localRead,(hf k hk).ne])
  rw [eq]
  simpa [localRead,Finset.sum_apply] using count_le hge C.gates hao hf _ ho h1 a

theorem one_owner {N : ℕ} (C : Circuit) (F : Finset ℕ) (a : Fin N) (t : ℕ) (ht : t ∈ insert (limit N C) F)
    (ha : ∑ u ∈ insert (limit N C) F, localRead N C F u a ≤ 1) (pos : 0 < localRead N C F t a) :
    ∀ u ∈ insert (limit N C) F, 0 < localRead N C F u a → u=t := by
  intro u hu hpos
  by_contra ne
  have sub : {u,t} ⊆ insert (limit N C) F := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hh
    · exact hu
    · exact Finset.mem_singleton.mp hh ▸ ht
  have h := Finset.sum_le_sum_of_subset (f := fun i => localRead N C F i a) sub
  rw [Finset.sum_pair ne] at h
  omega

theorem obs_mono {N : ℕ} (C : Circuit) (hao : AO N C.gates) (t : ℕ) (X Y : Fin N → Bool)
    (le : ∀ k, X k = true → Y k = true) : observed C t X = true → observed C t Y = true := by
  have hxy (a : ℕ) : (List.ofFn X).getD a false = true → (List.ofFn Y).getD a false = true := by
    by_cases ha : a<N
    · rw [getD_ofFn _ _ ha,getD_ofFn _ _ ha]
      exact le _
    · rw [getD_ofFn_ge _ _ (by omega)]
      simp
  by_cases top : t=limit N C
  · simp only [observed,top,ite_true]
    exact ev_mono C hao (by simp) (by simp) hxy
  · simp only [observed,ite_eq_right top]
    exact val_mono (fun _ => Or.inl rfl) (by simp) (by simp) hxy _ hao t

theorem obs_zero {N : ℕ} (C : Circuit) (hao : AO N C.gates) (t : ℕ) :
    observed C t (fun _ : Fin N => false) = false := by
  have hv (gs : List Gate) (hgs : AO N gs) (k : ℕ) :
      val (fun _ => none) gs (List.replicate N false) k = false := by
    induction gs using List.reverseRecOn generalizing k with
    | nil => simp [val,W,List.getD_eq_getElem?_getD,List.getElem?_replicate]; split <;> rfl
    | append_singleton gs g ih =>
      rcases lt_trichotomy k (N+gs.length) with hl | eq | hl
      · rw [val_lt (by simp) hl,ih (AO_init hgs)]
      · subst k
        obtain ⟨a,b,-,-,hin,hop⟩ := AO_last hgs
        rw [val_top (by simp),hin]
        simp only [List.map_cons,List.map_nil,R_none_eq,ih (AO_init hgs)]
        rcases hop with h | h <;> rw [h] <;> rfl
      · apply val_ge (n := N) (by simp)
        simp; omega
  simp only [observed,List.ofFn_const]
  by_cases eq : t=limit N C
  · rw [ite_eq_left eq,← R_none, R_none_eq,hv _ hao]
  · rw [ite_eq_right eq,hv _ hao]

abbrev Face := Fin 6 → Bool
abbrev PairMask := Bool × Bool

def bits6 (a : ℕ) : Face := fun i => a.testBit i.val

def faces : PairMask → List Face
  | (false,false) => [0, 32, 40, 48, 56].map bits6
  | (true,false) => [0, 8, 11, 32, 40, 43, 48, 56, 59].map bits6
  | (false,true) => [0, 16, 21, 32, 40, 48, 53, 56, 61].map bits6
  | (true,true) => [0, 1, 8, 9, 11, 16, 17, 21, 24, 27, 29, 31, 32, 33, 40, 41, 43, 48, 49, 53, 56, 57, 59, 61, 63].map bits6

def faceOp (op : Bool) (a b : Face) : Face := fun i => if op then a i && b i else a i || b i

set_option maxHeartbeats 1000000 in
theorem face_merge : ∀ p q : PairMask, (p.1 && q.1 || p.2 && q.2) = false →
    ∀ a ∈ faces p, ∀ b ∈ faces q, ∀ op : Bool, faceOp op a b ∈ faces (p.1 || q.1,p.2 || q.2) := by
  have chk : ∀ p q : PairMask, (p.1 && q.1 || p.2 && q.2) = false →
    (faces p).all (fun a => (faces q).all (fun b => decide (∀ op : Bool,
      faceOp op a b ∈ faces (p.1 || q.1,p.2 || q.2)))) = true := by decide
  intro p q h a ha b hb
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (chk p q h) a ha) b hb)

theorem face_end : ∀ p : PairMask, ∀ a ∈ faces p, a 0=true → a 1=false → a 2=false →
    a 3=true → a 4=true → a 5=true := by
  have chk : ∀ p : PairMask, (faces p).all (fun a => decide (a 0=true → a 1=false → a 2=false →
    a 3=true → a 4=true → a 5=true)) = true := by decide
  intro p a ha
  exact of_decide_eq_true (List.all_eq_true.mp (chk p) a ha)

def nuisance (a : Face) := a 0=false ∧ a 1=false ∧ a 2=false ∧ (a 3=true → a 5=true) ∧ (a 4=true → a 5=true)

theorem face_free (a : Face) (ha : nuisance a) : a ∈ faces (false,false) := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := ha
  have hh : ∀ x y z : Bool, (x=true → z=true) → (y=true → z=true) →
      (![false,false,false,x,y,z] : Face) ∈ faces (false,false) := by decide
  have he : a = ![false,false,false,a 3,a 4,a 5] := by
    funext i
    fin_cases i <;> first | exact h0 | exact h1 | exact h2 | rfl
  exact he ▸ hh _ _ _ h3 h4

def records {N : ℕ} (a b : Fin N) (h : Face) (c : Fin N → ℕ) :=
  c a ≤ 1 → c b ≤ 1 → h ∈ faces (decide (0<c a),decide (0<c b))

theorem records_merge {N : ℕ} (a b : Fin N) (op : Bool) (x y : Face) (c d : Fin N → ℕ)
    (hx : records a b x c) (hy : records a b y d) : records a b (faceOp op x y) (c+d) := by
  intro ha hb
  simp only [Pi.add_apply] at ha hb ⊢
  have p := face_merge (decide (0<c a),decide (0<c b)) (decide (0<d a),decide (0<d b))
  have sep : (decide (0<c a) && decide (0<d a) || decide (0<c b) && decide (0<d b))=false := by
    simp; omega
  have e (k : Fin N) : decide (0<c k+d k) = (decide (0<c k) || decide (0<d k)) := by
    apply Bool.eq_iff_iff.mpr
    simp
  rw [e,e]
  exact p sep _ (hx (by omega) (by omega)) _ (hy (by omega) (by omega)) op

theorem face_region {N : ℕ} (C : Circuit) (hao : AO N C.gates) (ho : C.output < limit N C)
    (F : Finset ℕ) (hf : ∀ g ∈ F, g < limit N C) (t : ℕ) (ht : t ∈ insert (limit N C) F)
    (a b : Fin N) (Q : Fin 6 → Fin N → Bool) (raw : ∀ k, records a b (fun x => Q x k) (Pi.single k 1))
    (nuis : ∀ g ∈ F, g<t → nuisance (fun x => observed C g (Q x))) :
    records a b (fun x => observed C t (Q x)) (localRead N C F t) := by
  let ρ := fun x => history C F t (Q x)
  let V := fun k x => val (ρ x) C.gates (List.ofFn (Q x)) k
  let Wv := fun k x => R (ρ x) C.gates (List.ofFn (Q x)) k
  have all (k : ℕ) : k < limit N C → records a b (V k) (cv N F C.gates k) ∧ records a b (Wv k) (ce N F C.gates k) := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have pv : records a b (V k) (cv N F C.gates k) := by
        by_cases hlow : k<N
        · have eq : V k = fun x => Q x ⟨k,hlow⟩ := by
            funext x
            dsimp only [V]
            rw [val_input _ (by simp : (List.ofFn (Q x)).length=N) hlow,getD_ofFn _ _ hlow]
          rw [eq,cv_input _ hlow]
          exact raw _
        · let j := k-N
          have eq : N+j=k := by dsimp [j]; omega
          have hj : j<C.size := by unfold limit at hk; omega
          have get : C.gates[j]? = some (gateOf C j) := by
            simp [gateOf,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show j < C.gates.length from hj)]
          obtain ⟨u,v,hu,hv,hin,hop⟩ := gate_spec C hao j hj
          have pu := (ih u (by omega) (by omega)).2
          have pw := (ih v (by omega) (by omega)).2
          have valEq (x : Fin 6) : V k x = (gateOf C j).op.eval [Wv u x,Wv v x] := by
            dsimp only [V,Wv]
            rw [← eq,val_gate (by simp) _ hao _ _ get,hin]
            rfl
          have cnt : cv N F C.gates k = ce N F C.gates u + ce N F C.gates v := by
            rw [← eq,cv_gate F _ hao _ _ get,hin]; simp
          rw [cnt]
          rcases hop with op | op
          · have e : V k = faceOp true (Wv u) (Wv v) := funext (fun x => by rw [valEq,op,eval_and]; rfl)
            exact e ▸ records_merge a b true _ _ _ _ pu pw
          · have e : V k = faceOp false (Wv u) (Wv v) := funext (fun x => by rw [valEq,op,eval_or]; rfl)
            exact e ▸ records_merge a b false _ _ _ _ pu pw
      refine ⟨pv,?_⟩
      by_cases hm : k ∈ F
      · have eq : Wv k = fun x => if k<t then observed C k (Q x) else false := by
          funext x; simp [Wv,R,ρ,history,hm]
        rw [eq,ce,ite_eq_left hm]
        intro _ _
        change _ ∈ faces (false,false)
        by_cases hl : k<t
        · simpa only [hl,ite_true] using face_free _ (nuis k hm hl)
        · simpa only [hl,ite_false] using (show (fun _ : Fin 6 => false) ∈ faces (false,false) by decide)
      · have eq : Wv k = V k := by funext x; simp [Wv,V,R,ρ,history,hm]
        rwa [eq,ce,ite_eq_right hm]
  have er : (fun x => observed C t (Q x)) = fun x => frozenAt C t (ρ x) (Q x) := funext (fun x => (replay C hao ho F hf t (Q x)).symm)
  rw [er]
  rcases Finset.mem_insert.mp ht with eq | hm
  · subst t
    simp only [frozenAt,localRead,ite_true]
    exact (all _ ho).2
  · simp only [frozenAt,localRead,ite_eq_right (hf t hm).ne]
    exact (all _ (hf t hm)).1

def inpSet {N : ℕ} (S : Finset (Fin N)) : Fin N → Bool := fun i => decide (i ∈ S)
def signal {N : ℕ} (C : Circuit) (t : ℕ) (S : Finset (Fin N)) := observed C t (inpSet S)

theorem signal_mono {N : ℕ} (C : Circuit) (hao : AO N C.gates) (t : ℕ) {S T : Finset (Fin N)} (h : S ⊆ T) :
    signal C t S = true → signal C t T = true :=
  obs_mono C hao t _ _ (fun _ hh => decide_eq_true (h (of_decide_eq_true hh)))

def owns {N : ℕ} (C : Circuit) (F : Finset ℕ) (t : ℕ) (a : Fin N) :=
  ∀ k ∈ insert (limit N C) F, 0 < localRead N C F k a → k=t

theorem sync {N : ℕ} (C : Circuit) (hao : AO N C.gates) (ho : C.output < limit N C) (F : Finset ℕ)
    (hf : ∀ g ∈ F, g < limit N C) (g : ℕ) (S T : Finset (Fin N)) (K : ℕ)
    (diff : ∀ a, ¬ (a ∈ S ↔ a ∈ T) → owns C F g a)
    (cond : g ≤ K → signal C g S = signal C g T) :
    ∀ t ∈ insert (limit N C) F, t ≤ K → signal C t S = signal C t T := by
  apply propagate C hao ho F hf
  intro t ht hK hh
  obtain ⟨a,ha,ne⟩ := hh
  have eq := diff a (fun he => ne (decide_eq_decide.mpr he)) t ht ha
  exact eq ▸ cond (eq ▸ hK)

theorem first_dep {N : ℕ} (C : Circuit) (hao : AO N C.gates) (ho : C.output < limit N C) (F : Finset ℕ)
    (hf : ∀ g ∈ F, g < limit N C) (g : ℕ) (hg : g ∈ insert (limit N C) F)
    (S T : Finset (Fin N)) (prior : ∀ k ∈ F, k<g → signal C k S = signal C k T)
    (ne : signal C g S ≠ signal C g T) :
    ∃ a, 0 < localRead N C F g a ∧ ¬ (a ∈ S ↔ a ∈ T) := by
  by_contra! neg
  have hist : history C F g (inpSet S) = history C F g (inpSet T) := by
    funext k
    by_cases hm : k ∈ F <;> by_cases hl : k<g <;> simp [history,hm,hl]
    exact prior k hm hl
  apply ne
  unfold signal
  rw [← replay C hao ho F hf g (inpSet S),← replay C hao ho F hf g (inpSet T),← hist]
  exact local_base C hao ho F hf g hg (inpSet S) _ (BaseD_closed N) _ _
    (fun k hk => decide_eq_decide.mpr (neg k (Nat.pos_of_ne_zero hk)))

theorem forbid_owned {N : ℕ} (C : Circuit) (hao : AO N C.gates) (ho : C.output < limit N C) (F : Finset ℕ)
    (hf : ∀ g ∈ F, g < limit N C) (g : ℕ) (D S : Finset (Fin N)) (a : Fin N) (own : owns C F g a)
    (reject : signal C (limit N C) D = false) (active : signal C g D = true)
    (sub : S ⊆ insert a D) : signal C (limit N C) S = false := by
  apply Bool.eq_false_iff.mpr
  intro hs
  have hpos := signal_mono C hao _ sub hs
  have eq := sync C hao ho F hf g D (insert a D) (limit N C) (fun v hv => by
    by_cases e : v=a
    · exact e ▸ own
    · exact (hv (by simp [e])).elim)
    (fun _ => active.trans (signal_mono C hao _ (Finset.subset_insert _ _) active).symm)
    _ (Finset.mem_insert_self _ _) le_rfl
  exact Bool.noConfusion (reject.symm.trans (eq.trans hpos))

theorem earliest_owner {N : ℕ} (C : Circuit) (hao : AO N C.gates) (ho : C.output < limit N C) (F : Finset ℕ)
    (hf : ∀ g ∈ F, g < limit N C) (g : ℕ) (hg : g ∈ insert (limit N C) F) (a b : Fin N)
    (ha : ∑ u ∈ insert (limit N C) F, localRead N C F u a ≤ 1)
    (hb : ∑ u ∈ insert (limit N C) F, localRead N C F u b ≤ 1)
    (on : signal C g {a,b} = true) (prior : ∀ k ∈ F, k<g → signal C k {a,b} = false) :
    owns C F g a ∨ owns C F g b := by
  have off (t : ℕ) : signal C t (∅ : Finset (Fin N))=false := by
    have eq : inpSet (∅ : Finset (Fin N)) = fun _ => false := funext (fun _ => by simp [inpSet])
    rw [signal,eq,obs_zero C hao]
  obtain ⟨v,hv,hh⟩ := first_dep C hao ho F hf g hg {a,b} ∅ (fun k hk hlt => (prior k hk hlt).trans (off k).symm)
    (by rw [on,off]; decide)
  have mem : v=a ∨ v=b := by by_contra! ne; exact hh (by simp [ne.1,ne.2])
  rcases mem with rfl | rfl
  · exact Or.inl (one_owner C F _ g hg ha hv)
  · exact Or.inr (one_owner C F _ g hg hb hv)

theorem unexposed {N : ℕ} (C : Circuit) (hao : AO N C.gates) (ho : C.output < limit N C) (F : Finset ℕ)
    (hf : ∀ g ∈ F, g < limit N C) (a b u v : Fin N)
    (ab : a ≠ b) (au : a ≠ u) (av : a ≠ v) (bu : b ≠ u) (bv : b ≠ v)
    (ha : ∑ t ∈ insert (limit N C) F, localRead N C F t a ≤ 1)
    (hb : ∑ t ∈ insert (limit N C) F, localRead N C F t b ≤ 1)
    (sa : ∀ t ∈ insert (limit N C) F, signal C t {a}=false)
    (sb : ∀ t ∈ insert (limit N C) F, signal C t {b}=false)
    (xy : signal C (limit N C) {a,b}=true) (xv : signal C (limit N C) {a,v}=true)
    (uy : signal C (limit N C) {u,b}=true) (uv : signal C (limit N C) {u,v}=false) : False := by
  classical
  let Z := (insert (limit N C) F).filter (fun t => signal C t {a,b}=true)
  have nz : Z.Nonempty := ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,xy⟩⟩
  let g := Z.min' nz
  have gm : g ∈ Z := Finset.min'_mem _ _
  obtain ⟨hg,on⟩ := Finset.mem_filter.mp gm
  have prior (t : ℕ) (ht : t ∈ F) (hlt : t<g) : signal C t {a,b}=false := by
    apply Bool.eq_false_iff.mpr
    intro he
    exact (Nat.not_le_of_gt hlt) (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem ht,he⟩))
  have both (k l : Fin N) (eq : ({a,b} : Finset (Fin N)) = {k,l}) (off : ∀ t ∈ insert (limit N C) F, signal C t {l}=false) :
      0 < localRead N C F g k := by
    obtain ⟨z,hz,hne⟩ := first_dep C hao ho F hf g hg {a,b} {l}
      (fun t ht hlt => (prior t ht hlt).trans (off t (Finset.mem_insert_of_mem ht)).symm)
      (by rw [on,off _ hg]; decide)
    by_cases e : z=k
    · exact e ▸ hz
    · exact (hne (by simp [eq,e])).elim
  have oa := one_owner C F a g hg ha (both a b rfl sb)
  have ob := one_owner C F b g hg hb (both b a (Finset.pair_comm _ _) sa)
  have compare (k l : Fin N) (own : owns C F g k) (t : ℕ) (ht : t ∈ insert (limit N C) F)
      (cond : g ≤ t → signal C g {k,l} = signal C g {l}) : signal C t {k,l} = signal C t {l} :=
    sync C hao ho F hf g {k,l} {l} t (fun z hh => by
      by_cases e : z=k
      · exact e ▸ own
      · exact (hh (by simp [e])).elim) cond t ht le_rfl
  have affected (k l : Fin N) (own : owns C F g k) (acc : signal C (limit N C) {k,l}=true)
      (reject : signal C (limit N C) {l}=false) : signal C g {k,l}=true := by
    cases he : signal C g {k,l} with
    | true => rfl
    | false =>
      have hl : signal C g {l}=false := by
        apply Bool.eq_false_iff.mpr
        intro h
        exact Bool.noConfusion (he.symm.trans (signal_mono C hao g (Finset.subset_insert _ _) h))
      have eq := compare k l own _ (Finset.mem_insert_self _ _) (fun _ => he.trans hl.symm)
      exact Bool.noConfusion (acc.symm.trans (eq.trans reject))
  have rv (z : Fin N) (hz : z ∈ ({u,v} : Finset (Fin N))) : signal C (limit N C) {z}=false := by
    apply Bool.eq_false_iff.mpr
    intro he
    exact Bool.noConfusion (uv.symm.trans (signal_mono C hao _ (Finset.singleton_subset_iff.mpr hz) he))
  have a3 := affected a v oa xv (rv v (by simp))
  have a4 := affected b u ob (by rwa [Finset.pair_comm]) (rv u (by simp))
  have a5 : signal C g {u,v}=false := by
    apply Bool.eq_false_iff.mpr
    intro h
    let D : Finset (Fin N) := insert b {u,v}
    have d0 : signal C (limit N C) D=false := forbid_owned C hao ho F hf g {u,v} D b ob uv h (by rfl)
    have d1 : signal C g D=true := signal_mono C hao g (Finset.subset_insert _ _) h
    have nxy := forbid_owned C hao ho F hf g D {a,b} a oa d0 d1 (by simp [D])
    exact Bool.noConfusion (xy.symm.trans nxy)
  let sets : Fin 6 → Finset (Fin N) := ![{a,b},{a},{b},{a,v},{b,u},{u,v}]
  let Q := fun i => inpSet (sets i)
  have raw (k : Fin N) : records a b (fun i => Q i k) (Pi.single k 1) := by
    intro _ _
    by_cases ka : k=a
    · subst k
      have eq : (fun i => Q i a) = bits6 11 := by
        funext i
        fin_cases i <;> simp [Q,sets,inpSet,ab,au,av,bits6,Nat.testBit]
      rw [eq]
      simpa [ab.symm] using (show bits6 11 ∈ faces (true,false) by decide)
    by_cases kb : k=b
    · subst k
      have eq : (fun i => Q i b) = bits6 21 := by
        funext i
        fin_cases i <;> simp [Q,sets,inpSet,ka,bu,bv,bits6,Nat.testBit]
      rw [eq]
      simpa [ab] using (show bits6 21 ∈ faces (false,true) by decide)
    have hn : nuisance (fun i => Q i k) := by
      change _ ∧ _ ∧ _ ∧ (_ → _) ∧ (_ → _)
      simp [Q,sets,inpSet,ka,kb]
      tauto
    simpa [Ne.symm ka,Ne.symm kb] using face_free _ hn
  have nf (t : ℕ) (ht : t ∈ F) (hlt : t<g) : nuisance (fun i => observed C t (Q i)) := by
    have tm : t ∈ insert (limit N C) F := Finset.mem_insert_of_mem ht
    refine ⟨prior t ht hlt,sa t tm,sb t tm,?_,?_⟩
    · intro h
      have eq := compare a v oa t tm (by omega)
      exact signal_mono C hao t (Finset.singleton_subset_iff.mpr (by simp : v ∈ ({u,v} : Finset (Fin N)))) (eq ▸ h)
    · intro h
      have eq := compare b u ob t tm (by omega)
      exact signal_mono C hao t (Finset.singleton_subset_iff.mpr (by simp : u ∈ ({u,v} : Finset (Fin N)))) (eq ▸ h)
  have low (k : Fin N) : localRead N C F g k ≤ ∑ t ∈ insert (limit N C) F, localRead N C F t k :=
    Finset.single_le_sum (f := fun t => localRead N C F t k) (fun _ _ => Nat.zero_le _) hg
  have ft := face_region C hao ho F hf g hg a b Q raw nf ((low a).trans ha) ((low b).trans hb)
  have impossible := face_end _ _ ft on (sa g hg) (sb g hg) a3 a4
  exact Bool.noConfusion (impossible.symm.trans a5)

def leftRaw {n : ℕ} (m : ℕ) (u : Fin n) : Fin (n+m) := ⟨u.val,by omega⟩
def rightRaw (n : ℕ) {m : ℕ} (v : Fin m) : Fin (n+m) := ⟨n+v.val,by omega⟩

theorem pair_signal {n m : ℕ} (A : Fin n → Fin m → Bool) (C : Circuit) (hr : PEqualNP.Represents.Represents A C)
    (u : Fin n) (v : Fin m) : signal C (limit (n+m) C) {leftRaw m u,rightRaw n v} = A u v := by
  simp only [signal,observed,ite_true]
  rw [← hr u v]
  congr 1
  apply list_ext_getD
  · rw [oneEach_len]; simp
  · intro k
    rw [oneEach_getD]
    by_cases hk : k < n+m
    · rw [getD_ofFn _ _ hk]
      simp only [inpSet,Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff,leftRaw,rightRaw]
    · rw [getD_ofFn_ge _ _ (by omega)]
      symm
      apply decide_eq_false
      omega

theorem coloring {n m p : ℕ} (A : Fin n → Fin m → Bool) (row : Fin p ↪ Fin n) (col : Fin p ↪ Fin m)
    (hd : ∀ i, A (row i) (col i)=false) (C : Circuit) (hC : PEqualNP.TopForm.IsAO2 (n+m) C)
    (ho : C.output < n+m+C.size) (hr : PEqualNP.Represents.Represents A C) :
    let J := (Finset.range C.size).filter (fun j => 2 ≤ (pinsG C.gates ++ [C.output]).count (n+m+j))
    ∃ color : Fin p → Fin (J.card+1), ∀ i j,
      ((pinsG C.gates ++ [C.output]).count (row i).val ≤ 1 ∧ (pinsG C.gates ++ [C.output]).count (n+(col i).val) ≤ 1) →
      ((pinsG C.gates ++ [C.output]).count (row j).val ≤ 1 ∧ (pinsG C.gates ++ [C.output]).count (n+(col j).val) ≤ 1) →
      (A (row i) (col j)=true ∧ ∃ u v, A u v=false ∧ A (row i) v=true ∧ A u (col j)=true) →
      (A (row j) (col i)=true ∧ ∃ u v, A u v=false ∧ A (row j) v=true ∧ A u (col i)=true) → color i ≠ color j := by
  classical
  intro J
  let N := n+m
  let F := lifted N J
  let top := limit N C
  let T := insert top F
  let r (i : Fin p) := leftRaw m (row i)
  let b (i : Fin p) := rightRaw n (col i)
  let D (i : Fin p) : Finset (Fin N) := {r i,b i}
  let hot (i : Fin p) := F.filter (fun g => signal C g (D i)=true)
  let tag (i : Fin p) : Option F := if h : (hot i).Nonempty then
    some ⟨(hot i).min' h,(Finset.mem_filter.mp (Finset.min'_mem _ h)).1⟩ else none
  have fc : F.card=J.card := Finset.card_image_of_injective _ (fun x y e => by omega)
  let code : Option F ≃ Fin (J.card+1) := (Fintype.equivFin _).trans (finCongr (by simp [fc]))
  refine ⟨fun i => code (tag i),?_⟩
  intro i j pi pj ex ey eq
  have same := code.injective eq
  have hao := AO_of hC
  have Jm (v : ℕ) : v ∈ J ↔ v<C.size ∧ 2 ≤ (pinsG C.gates ++ [C.output]).count (N+v) := by
    simp only [J,Finset.mem_filter,Finset.mem_range,N]
  have hf (g : ℕ) (hg : g ∈ F) : g < limit N C := by
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hg
    have := ((Jm v).mp hv).1
    dsimp [limit]; omega
  have total := total_locals C hao ho F (fun g hg => ((mem_lifted N g J).mp hg).1) hf (fun k hk hn => by
    by_contra! hc
    have hh : k ∈ pinsG C.gates ++ [C.output] := List.count_pos_iff.mp (by omega)
    have hl : k<N+C.size := by
      rcases List.mem_append.mp hh with h | h
      · exact pinsG_lt _ hao k h
      · exact List.mem_singleton.mp h ▸ ho
    exact hn ((mem_lifted _ _ _).mpr ⟨hk,(Jm _).mpr ⟨by omega,by rwa [show N+(k-N)=k by omega]⟩⟩))
  have sig (u v : Fin p) : signal C top {r u,b v} = A (row u) (col v) := pair_signal A C hr _ _
  have diag (u : Fin p) : signal C top (D u)=false := (sig u u).trans (hd u)
  have left := (total (r i)).trans pi.1
  have right := (total (b i)).trans pi.2
  have rightj := (total (b j)).trans pj.2
  by_cases hi : (hot i).Nonempty
  · have hj : (hot j).Nonempty := by
      by_contra neg
      simp [tag,hi,neg] at same
    let g := (hot i).min' hi
    have hg : g ∈ hot i := Finset.min'_mem _ _
    have eg : g=(hot j).min' hj := by
      simpa only [tag,dite_eq_left hi,dite_eq_left hj,Option.some.injEq,Subtype.mk.injEq] using same
    have hg' : g ∈ hot j := eg ▸ Finset.min'_mem _ hj
    obtain ⟨hf0,on⟩ := Finset.mem_filter.mp hg
    have onj := (Finset.mem_filter.mp hg').2
    have own := earliest_owner C hao ho F hf g (Finset.mem_insert_of_mem hf0) (r i) (b i) left right on
      (fun k hk hl => by
        apply Bool.eq_false_iff.mpr
        intro hh
        exact (Nat.not_le_of_gt hl) (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hk,hh⟩)))
    rcases own with ow | ow
    · have hx := forbid_owned C hao ho F hf g (D j) {r i,b j} (r i) ow (diag j) onj (by simp [D])
      rw [sig,ex.1] at hx
      contradiction
    · have hx := forbid_owned C hao ho F hf g (D j) {r j,b i} (b i) ow (diag j) onj (by intro a ha; simp [D] at ha ⊢; tauto)
      rw [sig,ey.1] at hx
      contradiction
  · have hj : ¬ (hot j).Nonempty := by
      intro hj
      simp [tag,hi,hj] at same
    have off (v : Fin p) (h : ¬ (hot v).Nonempty) (t : ℕ) (ht : t ∈ T) : signal C t (D v)=false := by
      rcases Finset.mem_insert.mp ht with eq | hm
      · exact eq ▸ diag v
      · exact Bool.eq_false_iff.mpr (fun hh => h ⟨t,Finset.mem_filter.mpr ⟨hm,hh⟩⟩)
    obtain ⟨xy,u,v,uv,xv,uy⟩ := ex
    have cross (x : Fin n) (y : Fin m) : leftRaw m x ≠ rightRaw n y := by
      intro eq
      have hh : x.val=n+y.val := congrArg Fin.val eq
      omega
    apply unexposed C hao ho F hf (r i) (b j) (leftRaw m u) (rightRaw n v) (cross _ _) ?_ (cross _ _) (Ne.symm (cross _ _)) ?_
      left rightj _ _ ((sig i j).trans xy) ((pair_signal A C hr _ _).trans xv)
      ((pair_signal A C hr _ _).trans uy) ((pair_signal A C hr _ _).trans uv)
    · intro eq
      have hh : row i = u := Fin.ext (congrArg (fun t : Fin (n+m) => t.val) eq)
      rw [hh,uv] at xv
      contradiction
    · intro eq
      have hh : col j = v := Fin.ext (Nat.add_left_cancel (congrArg (fun t : Fin (n+m) => t.val) eq))
      rw [hh,uv] at uy
      contradiction
    · intro t ht
      apply Bool.eq_false_iff.mpr
      intro hh
      exact Bool.noConfusion ((off i hi t ht).symm.trans (signal_mono C hao t (show {r i} ⊆ D i by simp [D]) hh))
    · intro t ht
      apply Bool.eq_false_iff.mpr
      intro hh
      exact Bool.noConfusion ((off j hj t ht).symm.trans (signal_mono C hao t (show {b j} ⊆ D j by simp [D]) hh))


end PEqualNP.Outside.L_lib_2582_aux

theorem PEqualNP.Outside.L_lib_2582 :
∀ (n m p : Nat) (A : Fin n → Fin m → Bool) (row : Fin p ↪ Fin n) (col : Fin p ↪ Fin m),
  (∀ i, A (row i) (col i) = false) →
  ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.TopForm.IsAO2 (n+m) C → C.output < n+m+C.size →
    PEqualNP.Represents.Represents A C →
    let pins := C.gates.flatMap (fun g => g.inputs) ++ [C.output]
    let f := ((Finset.range C.size).filter (fun j => 2 ≤ pins.count (n+m+j))).card
    let privatePair := fun (i : Fin p) =>
      pins.count (row i).val ≤ 1 ∧ pins.count (n+(col i).val) ≤ 1
    let exposed := fun (i j : Fin p) =>
      A (row i) (col j) = true ∧
      ∃ (u : Fin n) (v : Fin m), A u v = false ∧ A (row i) v = true ∧ A u (col j) = true
    ∃ color : Fin p → Fin (f+1), ∀ i j,
      privatePair i → privatePair j → exposed i j → exposed j i → color i ≠ color j := by
  intro n m p A row col hd C hC ho hr
  exact PEqualNP.Outside.L_lib_2582_aux.coloring A row col hd C hC ho hr
