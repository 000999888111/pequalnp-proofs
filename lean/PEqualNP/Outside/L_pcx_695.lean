import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_695_aux

namespace L958
open PEqualNP.CircuitLowerBounds

def run (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

def val (gs : List Gate) (x : List Bool) (w : ℕ) : Bool := (run gs x).getD w false

def Good (n : ℕ) (gs : List Gate) : Prop :=
  (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) ∧
  ∀ j < gs.length, ∀ i ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, i < n + j

def Cmp (ι κ : Type) (S : ℕ) (F : (ι → Bool) → κ → Bool) : Prop :=
  ∀ (n : ℕ) (gs : List Gate), Good n gs → 0 < n + gs.length →
    ∀ ws : ι → ℕ, (∀ j, ws j < n + gs.length) →
    ∃ (more : List Gate) (outs : κ → ℕ), Good n (gs ++ more) ∧ more.length ≤ S ∧
      (∀ k, outs k < n + gs.length + more.length) ∧
      ∀ x : List Bool, x.length = n → ∀ k,
        val (gs ++ more) x (outs k) = F (fun j => val gs x (ws j)) k

def Cb (ι : Type) (S : ℕ) (φ : (ι → Bool) → Bool) : Prop := Cmp ι Unit S (fun v _ => φ v)

def Cw (ι : Type) (W S : ℕ) (φ : (ι → Bool) → BitVec W) : Prop :=
  Cmp ι (Fin W) S (fun v i => (φ v).getLsbD i.val)

def bv {W : ℕ} (w : Fin W → Bool) : BitVec W := BitVec.ofFnLE w

theorem fa_run_append (gs more : List Gate) (x : List Bool) :
    run (gs ++ more) x = run more (run gs x) := by
  simp [run, List.foldl_append]

theorem fa_run_length (gs : List Gate) (x : List Bool) :
    (run gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [run]
  | cons g gs ih =>
    have : run (g :: gs) x = run gs (x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)]) := rfl
    rw [this, ih]
    simp
    omega

theorem fa_run_getD (more : List Gate) (l : List Bool) (w : ℕ) (hw : w < l.length) :
    (run more l).getD w false = l.getD w false := by
  induction more generalizing l with
  | nil => simp [run]
  | cons g more ih =>
    have : run (g :: more) l =
        run more (l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) := rfl
    rw [this, ih _ (by simp; omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hw]

theorem fa_val_append (n : ℕ) (gs more : List Gate) (x : List Bool) (w : ℕ)
    (hx : x.length = n) (hw : w < n + gs.length) :
    val (gs ++ more) x w = val gs x w := by
  unfold val
  rw [fa_run_append]
  exact fa_run_getD _ _ _ (by rw [fa_run_length]; omega)

theorem fa_good_snoc (n : ℕ) (gs : List Gate) (g : Gate) (hg : Good n gs)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hl : g.inputs.length ≤ 2) (hin : ∀ i ∈ g.inputs, i < n + gs.length) :
    Good n (gs ++ [g]) := by
  refine ⟨?_, ?_⟩
  · intro g' hg'
    rcases List.mem_append.1 hg' with h | h
    · exact hg.1 g' h
    · rw [List.mem_singleton.1 h]; exact ⟨hop, hl⟩
  · intro j hj i hi
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < gs.length
    · have : (gs ++ [g]).getD j ⟨GateOp.or, []⟩ = gs.getD j ⟨GateOp.or, []⟩ := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      rw [this] at hi
      exact hg.2 j hlt i hi
    · have hj' : j = gs.length := by omega
      subst hj'
      have : (gs ++ [g]).getD gs.length ⟨GateOp.or, []⟩ = g := by
        simp [List.getD_eq_getElem?_getD]
      rw [this] at hi
      exact hin i hi

theorem fa_val_snoc (n : ℕ) (gs : List Gate) (g : Gate) (x : List Bool) (hx : x.length = n) :
    val (gs ++ [g]) x (n + gs.length) = g.op.eval (g.inputs.map fun i => val gs x i) := by
  unfold val
  rw [fa_run_append]
  have h1 : run [g] (run gs x) =
      run gs x ++ [g.op.eval (g.inputs.map fun i => (run gs x).getD i false)] := rfl
  rw [h1]
  have h2 : n + gs.length = (run gs x).length := by rw [fa_run_length]; omega
  rw [h2]
  simp [List.getD_eq_getElem?_getD]

theorem fa_gate {ι : Type} (op : GateOp)
    (hop : op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) (js : List ι)
    (hl : js.length ≤ 2) : Cmp ι Unit 1 (fun v _ => op.eval (js.map v)) := by
  intro n gs hg hpos ws hws
  refine ⟨[⟨op, js.map ws⟩], fun _ => n + gs.length, ?_, by simp, ?_, ?_⟩
  · refine fa_good_snoc n gs _ hg hop (by simpa using hl) ?_
    intro i hi
    simp only [List.mem_map] at hi
    obtain ⟨j, _, rfl⟩ := hi
    exact hws j
  · intro _; simp
  · intro x hx _
    rw [fa_val_snoc n gs _ x hx]
    simp [List.map_map, Function.comp_def]

theorem Cmp.mono {ι κ : Type} {S S' : ℕ} {F : (ι → Bool) → κ → Bool}
    (h : Cmp ι κ S F) (hS : S ≤ S') : Cmp ι κ S' F := by
  intro n gs hg hpos ws hws
  obtain ⟨more, outs, h1, h2, h3, h4⟩ := h n gs hg hpos ws hws
  exact ⟨more, outs, h1, le_trans h2 hS, h3, h4⟩

theorem Cmp.congr {ι κ : Type} {S : ℕ} {F F' : (ι → Bool) → κ → Bool}
    (h : Cmp ι κ S F) (hF : ∀ v k, F v k = F' v k) : Cmp ι κ S F' := by
  have : F = F' := by funext v k; exact hF v k
  exact this ▸ h

theorem Cmp.wire {ι κ : Type} (σ : κ → ι) : Cmp ι κ 0 (fun v k => v (σ k)) := by
  intro n gs hg hpos ws hws
  refine ⟨[], fun k => ws (σ k), by simpa using hg, by simp, ?_, ?_⟩
  · intro k; simpa using hws (σ k)
  · intro x hx k; simp

theorem Cmp.comp {ι κ μ : Type} {S S' : ℕ} {F : (ι → Bool) → κ → Bool}
    {G : (κ → Bool) → μ → Bool} (h1 : Cmp ι κ S F) (h2 : Cmp κ μ S' G) :
    Cmp ι μ (S + S') (fun v => G (F v)) := by
  intro n gs hg hpos ws hws
  obtain ⟨m1, o1, g1, l1, b1, v1⟩ := h1 n gs hg hpos ws hws
  obtain ⟨m2, o2, g2, l2, b2, v2⟩ := h2 n (gs ++ m1) g1 (by simp; omega) o1
    (by intro j; simpa [Nat.add_assoc] using b1 j)
  refine ⟨m1 ++ m2, o2, by simpa [List.append_assoc] using g2, by simp; omega, ?_, ?_⟩
  · intro k; have := b2 k; simp at this ⊢; omega
  · intro x hx k
    rw [← List.append_assoc, v2 x hx k]
    congr 1
    funext j
    exact v1 x hx j

theorem Cmp.pair {ι κ κ' : Type} {S S' : ℕ} {F : (ι → Bool) → κ → Bool}
    {F' : (ι → Bool) → κ' → Bool} (h1 : Cmp ι κ S F) (h2 : Cmp ι κ' S' F') :
    Cmp ι (κ ⊕ κ') (S + S') (fun v => Sum.elim (F v) (F' v)) := by
  intro n gs hg hpos ws hws
  obtain ⟨m1, o1, g1, l1, b1, v1⟩ := h1 n gs hg hpos ws hws
  obtain ⟨m2, o2, g2, l2, b2, v2⟩ := h2 n (gs ++ m1) g1 (by simp; omega) ws
    (by intro j; have := hws j; simp; omega)
  refine ⟨m1 ++ m2, Sum.elim o1 o2, by simpa [List.append_assoc] using g2, by simp; omega, ?_, ?_⟩
  · intro k
    cases k with
    | inl k => have := b1 k; simp; omega
    | inr k => have := b2 k; simp at this ⊢; omega
  · intro x hx k
    cases k with
    | inl k =>
      simp only [Sum.elim_inl]
      rw [← List.append_assoc, fa_val_append n (gs ++ m1) m2 x _ hx (by
        have := b1 k; simp; omega)]
      exact v1 x hx k
    | inr k =>
      simp only [Sum.elim_inr]
      rw [← List.append_assoc, v2 x hx k]
      congr 1
      funext j
      exact fa_val_append n gs m1 x _ hx (hws j)

theorem Cmp.keep {ι κ : Type} {S : ℕ} {F : (ι → Bool) → κ → Bool} (h : Cmp ι κ S F) :
    Cmp ι (ι ⊕ κ) S (fun v => Sum.elim v (F v)) := by
  have := Cmp.pair (Cmp.wire (ι := ι) (fun k : ι => k)) h
  rw [Nat.zero_add] at this
  exact this

theorem Cmp.sel {ι ι' κ : Type} {S : ℕ} {F : (ι' → Bool) → κ → Bool} (σ : ι' → ι)
    (h : Cmp ι' κ S F) : Cmp ι κ S (fun v => F (fun j => v (σ j))) := by
  intro n gs hg hpos ws hws
  exact h n gs hg hpos (fun j => ws (σ j)) (fun j => hws (σ j))

theorem fa_pi_list {ι κ I : Type} {S : I → ℕ} {F : I → (ι → Bool) → κ → Bool}
    (h : ∀ i, Cmp ι κ (S i) (F i)) (L : List I) :
    ∀ (n : ℕ) (gs : List Gate), Good n gs → 0 < n + gs.length →
    ∀ ws : ι → ℕ, (∀ j, ws j < n + gs.length) →
    ∃ (more : List Gate) (outs : I × κ → ℕ), Good n (gs ++ more) ∧
      more.length ≤ (L.map S).sum ∧
      (∀ k, outs k < n + gs.length + more.length) ∧
      ∀ x : List Bool, x.length = n → ∀ p : I × κ, p.1 ∈ L →
        val (gs ++ more) x (outs p) = F p.1 (fun j => val gs x (ws j)) p.2 := by
  classical
  induction L with
  | nil =>
    intro n gs hg hpos ws hws
    refine ⟨[], fun _ => 0, by simpa using hg, by simp, ?_, ?_⟩
    · intro _; simpa using hpos
    · intro x hx p hp; simp at hp
  | cons i L ih =>
    intro n gs hg hpos ws hws
    obtain ⟨m1, o1, g1, l1, b1, v1⟩ := ih n gs hg hpos ws hws
    obtain ⟨m2, o2, g2, l2, b2, v2⟩ := h i n (gs ++ m1) g1 (by simp; omega) ws
      (by intro j; have := hws j; simp; omega)
    refine ⟨m1 ++ m2, fun p => if p.1 = i then o2 p.2 else o1 p,
      by simpa [List.append_assoc] using g2, by simp; omega, ?_, ?_⟩
    · intro k
      by_cases hk : k.1 = i
      · have := b2 k.2; simp [hk] at this ⊢; omega
      · have := b1 k; simp [hk]; omega
    · intro x hx p hp
      by_cases hk : p.1 = i
      · simp only [hk, ite_true]
        rw [← List.append_assoc, v2 x hx p.2]
        congr 1
        funext j
        exact fa_val_append n gs m1 x _ hx (hws j)
      · simp only [hk, ite_false]
        have hp' : p.1 ∈ L := by
          rcases List.mem_cons.1 hp with h' | h'
          · exact absurd h' hk
          · exact h'
        rw [← List.append_assoc, fa_val_append n (gs ++ m1) m2 x _ hx (by
          have := b1 p; simp; omega)]
        exact v1 x hx p hp'

theorem Cmp.pi {ι κ I : Type} [Fintype I] {S : I → ℕ} {F : I → (ι → Bool) → κ → Bool}
    (h : ∀ i, Cmp ι κ (S i) (F i)) : Cmp ι (I × κ) (∑ i, S i) (fun v p => F p.1 v p.2) := by
  intro n gs hg hpos ws hws
  obtain ⟨more, outs, g1, l1, b1, v1⟩ :=
    fa_pi_list h (Finset.univ : Finset I).toList n gs hg hpos ws hws
  rw [Finset.sum_map_toList] at l1
  exact ⟨more, outs, g1, l1, b1, fun x hx p => v1 x hx p (by simp)⟩

theorem Cmp.piU {ι κ I : Type} [Fintype I] {s : ℕ} {F : I → (ι → Bool) → κ → Bool}
    (h : ∀ i, Cmp ι κ s (F i)) : Cmp ι (I × κ) (Fintype.card I * s) (fun v p => F p.1 v p.2) := by
  have := Cmp.pi h
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
  exact this

theorem Cmp.foldl {ι α : Type} {s : ℕ} (L : List α) (F : α → (ι → Bool) → ι → Bool)
    (h : ∀ e ∈ L, Cmp ι ι s (F e)) :
    Cmp ι ι (L.length * s) (fun v => L.foldl (fun acc e => F e acc) v) := by
  induction L with
  | nil =>
    have := Cmp.wire (ι := ι) (fun k : ι => k)
    simpa using this
  | cons e L ih =>
    have h1 := h e (by simp)
    have h2 := ih (fun e' he' => h e' (by simp [he']))
    have := Cmp.comp h1 h2
    refine Cmp.mono this ?_
    simp [Nat.succ_mul]
    omega

theorem Cmp.chain {ι σ : Type} (n s : ℕ) (c : ℕ → (ι → Bool) → σ → Bool)
    (G : ℕ → (ι ⊕ σ → Bool) → σ → Bool)
    (h0 : Cmp ι σ s (c 0))
    (hG : ∀ i < n, Cmp (ι ⊕ σ) σ s (G i))
    (hc : ∀ i < n, ∀ v, c (i + 1) v = G i (Sum.elim v (c i v))) :
    Cmp ι (Fin (n + 1) × σ) ((n + 1) * s) (fun v p => c p.1.val v p.2) := by
  induction n with
  | zero =>
    have := Cmp.comp h0 (Cmp.wire (fun p : Fin 1 × σ => p.2))
    refine Cmp.congr (Cmp.mono this (by omega)) ?_
    intro v p
    have : p.1.val = 0 := by omega
    rw [this]
  | succ n ih =>
    have A := ih (fun i hi => hG i (by omega)) (fun i hi => hc i (by omega))
    have B := Cmp.sel (ι := ι ⊕ (Fin (n + 1) × σ))
      (fun j : ι ⊕ σ => Sum.map (fun k : ι => k) (fun k : σ => (Fin.last n, k)) j)
      (hG n (by omega))
    have C := Cmp.comp (Cmp.comp A.keep B.keep)
      (Cmp.wire (fun p : Fin (n + 2) × σ =>
        if hp : p.1.val < n + 1 then
          (Sum.inl (Sum.inr (⟨p.1.val, hp⟩, p.2)) : (ι ⊕ (Fin (n + 1) × σ)) ⊕ σ)
        else Sum.inr p.2))
    refine Cmp.congr (Cmp.mono C (by simp [Nat.succ_mul])) ?_
    intro v p
    by_cases hp : p.1.val < n + 1
    · simp [hp]
    · have hp' : p.1.val = n + 1 := by omega
      simp only [hp, ↓reduceDIte, Sum.elim_inr]
      rw [hp', hc n (by omega) v]
      congr 1
      funext j
      cases j with
      | inl j => simp
      | inr j => simp

theorem Cb.mono {ι : Type} {S S' : ℕ} {φ : (ι → Bool) → Bool} (h : Cb ι S φ) (hS : S ≤ S') :
    Cb ι S' φ := Cmp.mono h hS

theorem Cb.congr {ι : Type} {S : ℕ} {φ φ' : (ι → Bool) → Bool} (h : Cb ι S φ)
    (hF : ∀ v, φ v = φ' v) : Cb ι S φ' := Cmp.congr h (fun v _ => hF v)

theorem Cb.var {ι : Type} (i : ι) : Cb ι 0 (fun v => v i) := Cmp.wire (fun _ => i)

theorem Cb.const {ι : Type} (b : Bool) : Cb ι 1 (fun _ => b) := by
  cases b with
  | false =>
    have := fa_gate (ι := ι) GateOp.or (by simp) [] (by simp)
    exact Cmp.congr this (fun v k => by simp [GateOp.eval])
  | true =>
    have := fa_gate (ι := ι) GateOp.and (by simp) [] (by simp)
    exact Cmp.congr this (fun v k => by simp [GateOp.eval])

theorem Cb.not {ι : Type} {S : ℕ} {φ : (ι → Bool) → Bool} (h : Cb ι S φ) :
    Cb ι (S + 1) (fun v => !φ v) := by
  have g := fa_gate (ι := Unit) GateOp.not (by simp) [()] (by simp)
  have := Cmp.comp h g
  exact Cmp.congr this (fun v k => by simp [GateOp.eval])

theorem Cb.and {ι : Type} {S S' : ℕ} {φ ψ : (ι → Bool) → Bool} (h : Cb ι S φ) (h' : Cb ι S' ψ) :
    Cb ι (S + S' + 1) (fun v => φ v && ψ v) := by
  have g := fa_gate (ι := Unit ⊕ Unit) GateOp.and (by simp) [Sum.inl (), Sum.inr ()] (by simp)
  have := Cmp.comp (Cmp.pair h h') g
  exact Cmp.congr this (fun v k => by simp [GateOp.eval])

theorem Cb.or {ι : Type} {S S' : ℕ} {φ ψ : (ι → Bool) → Bool} (h : Cb ι S φ) (h' : Cb ι S' ψ) :
    Cb ι (S + S' + 1) (fun v => φ v || ψ v) := by
  have g := fa_gate (ι := Unit ⊕ Unit) GateOp.or (by simp) [Sum.inl (), Sum.inr ()] (by simp)
  have := Cmp.comp (Cmp.pair h h') g
  exact Cmp.congr this (fun v k => by simp [GateOp.eval])

theorem Cb.xor {ι : Type} {S S' : ℕ} {φ ψ : (ι → Bool) → Bool} (h : Cb ι S φ) (h' : Cb ι S' ψ) :
    Cb ι (S + S' + 4) (fun v => xor (φ v) (ψ v)) := by
  have l : Cb (Unit ⊕ Unit) 0 (fun v => v (Sum.inl ())) := Cb.var _
  have r : Cb (Unit ⊕ Unit) 0 (fun v => v (Sum.inr ())) := Cb.var _
  have g := Cb.and (Cb.or l r) (Cb.not (Cb.and l r))
  have := Cmp.comp (Cmp.pair h h') g
  refine Cmp.congr (Cmp.mono this (by omega)) ?_
  intro v k
  simp only [Sum.elim_inl, Sum.elim_inr]
  cases φ v <;> cases ψ v <;> rfl

theorem Cb.mux {ι : Type} {S S' S'' : ℕ} {χ φ ψ : (ι → Bool) → Bool} (hc : Cb ι S χ)
    (h : Cb ι S' φ) (h' : Cb ι S'' ψ) :
    Cb ι (S + S' + S'' + 4) (fun v => if χ v then φ v else ψ v) := by
  have c : Cb ((Unit ⊕ Unit) ⊕ Unit) 0 (fun v => v (Sum.inl (Sum.inl ()))) := Cb.var _
  have l : Cb ((Unit ⊕ Unit) ⊕ Unit) 0 (fun v => v (Sum.inl (Sum.inr ()))) := Cb.var _
  have r : Cb ((Unit ⊕ Unit) ⊕ Unit) 0 (fun v => v (Sum.inr ())) := Cb.var _
  have g := Cb.or (Cb.and c l) (Cb.and (Cb.not c) r)
  have := Cmp.comp (Cmp.pair (Cmp.pair hc h) h') g
  refine Cmp.congr (Cmp.mono this (by omega)) ?_
  intro v k
  simp only [Sum.elim_inl, Sum.elim_inr]
  cases χ v <;> cases φ v <;> cases ψ v <;> rfl

theorem Cb.comp {ι κ : Type} {S S' : ℕ} {F : (ι → Bool) → κ → Bool} {φ : (κ → Bool) → Bool}
    (h : Cmp ι κ S F) (h' : Cb κ S' φ) : Cb ι (S + S') (fun v => φ (F v)) := Cmp.comp h h'

theorem fa_listOr {ι I : Type} {s : ℕ} {φ : I → (ι → Bool) → Bool}
    (h : ∀ i, Cb ι s (φ i)) (L : List I) :
    Cb ι (L.length * (s + 1) + 1) (fun v => L.any (fun i => φ i v)) := by
  induction L with
  | nil => simpa using Cb.const (ι := ι) false
  | cons i L ih =>
    refine Cb.congr (Cb.mono (Cb.or (h i) ih) ?_) (fun v => by simp)
    simp [Nat.succ_mul]
    omega

theorem fa_listAnd {ι I : Type} {s : ℕ} {φ : I → (ι → Bool) → Bool}
    (h : ∀ i, Cb ι s (φ i)) (L : List I) :
    Cb ι (L.length * (s + 1) + 1) (fun v => L.all (fun i => φ i v)) := by
  induction L with
  | nil => simpa using Cb.const (ι := ι) true
  | cons i L ih =>
    refine Cb.congr (Cb.mono (Cb.and (h i) ih) ?_) (fun v => by simp)
    simp [Nat.succ_mul]
    omega

theorem Cb.bigOr {ι I : Type} [Fintype I] {s : ℕ} {φ : I → (ι → Bool) → Bool}
    (h : ∀ i, Cb ι s (φ i)) :
    Cb ι (Fintype.card I * (s + 1) + 1) (fun v => decide (∃ i, φ i v = true)) := by
  have := fa_listOr h (Finset.univ : Finset I).toList
  rw [Finset.length_toList, Finset.card_univ] at this
  refine Cb.congr this (fun v => ?_)
  rw [Bool.eq_iff_iff]
  simp [List.any_eq_true]

theorem Cb.bigAnd {ι I : Type} [Fintype I] {s : ℕ} {φ : I → (ι → Bool) → Bool}
    (h : ∀ i, Cb ι s (φ i)) :
    Cb ι (Fintype.card I * (s + 1) + 1) (fun v => decide (∀ i, φ i v = true)) := by
  have := fa_listAnd h (Finset.univ : Finset I).toList
  rw [Finset.length_toList, Finset.card_univ] at this
  refine Cb.congr this (fun v => ?_)
  rw [Bool.eq_iff_iff]
  simp [List.all_eq_true]

theorem Cmp.ofBits {ι κ : Type} [Fintype κ] {s : ℕ} {F : (ι → Bool) → κ → Bool}
    (h : ∀ k, Cb ι s (fun v => F v k)) : Cmp ι κ (Fintype.card κ * s) F := by
  have := Cmp.comp (Cmp.piU (I := κ) (κ := Unit) (F := fun k v _ => F v k) h)
    (Cmp.wire (fun k : κ => (k, ())))
  exact this

theorem getLsbD_bv {W : ℕ} (w : Fin W → Bool) (i : Fin W) : (bv w).getLsbD i.val = w i := by
  simp [bv]

theorem bv_getLsbD {W : ℕ} (x : BitVec W) : bv (fun i : Fin W => x.getLsbD i.val) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [bv, hi]

theorem Cw.mono {ι : Type} {W S S' : ℕ} {φ : (ι → Bool) → BitVec W} (h : Cw ι W S φ)
    (hS : S ≤ S') : Cw ι W S' φ := Cmp.mono h hS

theorem Cw.congr {ι : Type} {W S : ℕ} {φ φ' : (ι → Bool) → BitVec W} (h : Cw ι W S φ)
    (hF : ∀ v, φ v = φ' v) : Cw ι W S φ' := Cmp.congr h (fun v _ => by rw [hF v])

theorem Cw.var {ι : Type} {W : ℕ} (σ : Fin W → ι) : Cw ι W 0 (fun v => bv (fun i => v (σ i))) :=
  Cmp.congr (Cmp.wire σ) (fun v k => (getLsbD_bv (fun i => v (σ i)) k).symm)

theorem Cw.comp {ι κ : Type} {W S S' : ℕ} {F : (ι → Bool) → κ → Bool}
    {φ : (κ → Bool) → BitVec W} (h : Cmp ι κ S F) (h' : Cw κ W S' φ) :
    Cw ι W (S + S') (fun v => φ (F v)) := Cmp.comp h h'

theorem Cw.ofBits {ι : Type} {W s : ℕ} {φ : (ι → Bool) → BitVec W}
    (h : ∀ i : Fin W, Cb ι s (fun v => (φ v).getLsbD i.val)) : Cw ι W (W * s) φ := by
  have := Cmp.ofBits (F := fun v (i : Fin W) => (φ v).getLsbD i.val) h
  rw [Fintype.card_fin] at this
  exact this

theorem Cw.const {ι : Type} {W : ℕ} (c : BitVec W) : Cw ι W W (fun _ => c) := by
  have := Cw.ofBits (ι := ι) (φ := fun _ => c) (s := 1) (fun i => Cb.const _)
  rw [Nat.mul_one] at this
  exact this

theorem fb_addcore (W : ℕ) (c0 : Bool) :
    Cmp (Fin W ⊕ Fin W) (Fin W) (13 * (W + 1))
      (fun u i => (bv (fun j => u (Sum.inl j)) + bv (fun j => u (Sum.inr j)) +
        BitVec.setWidth W (BitVec.ofBool c0)).getLsbD i.val) := by
  have hch := Cmp.chain (ι := Fin W ⊕ Fin W) (σ := Unit) W 5
    (fun i u _ => BitVec.carry i (bv (fun j => u (Sum.inl j))) (bv (fun j => u (Sum.inr j))) c0)
    (fun i w _ => if h : i < W then
      ((w (Sum.inl (Sum.inl ⟨i, h⟩)) && w (Sum.inl (Sum.inr ⟨i, h⟩)) ||
        w (Sum.inl (Sum.inl ⟨i, h⟩)) && w (Sum.inr ())) ||
        w (Sum.inl (Sum.inr ⟨i, h⟩)) && w (Sum.inr ())) else false)
    (by
      refine Cmp.mono (Cmp.congr (Cb.const c0) ?_) (by omega)
      intro v k
      cases c0 <;> simp [BitVec.carry, Nat.mod_one])
    (by
      intro i hi
      have h := Cb.or (Cb.or (Cb.and (Cb.var (ι := (Fin W ⊕ Fin W) ⊕ Unit) (Sum.inl (Sum.inl ⟨i, hi⟩)))
          (Cb.var (Sum.inl (Sum.inr ⟨i, hi⟩))))
        (Cb.and (Cb.var (Sum.inl (Sum.inl ⟨i, hi⟩))) (Cb.var (Sum.inr ()))))
        (Cb.and (Cb.var (Sum.inl (Sum.inr ⟨i, hi⟩))) (Cb.var (Sum.inr ())))
      refine Cmp.mono (Cmp.congr h ?_) (by omega)
      intro v k
      simp [hi])
    (by
      intro i hi u
      funext k
      have hx : (bv (fun j => u (Sum.inl j))).getLsbD i = u (Sum.inl ⟨i, hi⟩) :=
        getLsbD_bv (fun j => u (Sum.inl j)) ⟨i, hi⟩
      have hy : (bv (fun j => u (Sum.inr j))).getLsbD i = u (Sum.inr ⟨i, hi⟩) :=
        getLsbD_bv (fun j => u (Sum.inr j)) ⟨i, hi⟩
      rw [BitVec.carry_succ, hx, hy]
      simp only [dite_true, hi, Sum.elim_inl, Sum.elim_inr, Bool.atLeastTwo])
  have hk := Cmp.keep hch
  have hb : Cmp ((Fin W ⊕ Fin W) ⊕ Fin (W + 1) × Unit) (Fin W) (Fintype.card (Fin W) * 8)
      (fun w i => xor (w (Sum.inl (Sum.inl i)))
        (xor (w (Sum.inl (Sum.inr i))) (w (Sum.inr ((⟨i.val, by omega⟩ : Fin (W + 1)), ()))))) := by
    apply Cmp.ofBits
    intro i
    exact Cb.mono (Cb.xor (Cb.var (Sum.inl (Sum.inl i)))
      (Cb.xor (Cb.var (Sum.inl (Sum.inr i))) (Cb.var (Sum.inr ((⟨i.val, by omega⟩ : Fin (W + 1)), ()))))) (by omega)
  refine Cmp.mono (Cmp.congr (Cmp.comp hk hb) ?_) (by rw [Fintype.card_fin]; omega)
  intro v i
  rw [BitVec.getLsbD_add_add_bool i.isLt]
  have hx : (bv (fun j => v (Sum.inl j))).getLsbD i.val = v (Sum.inl i) :=
    getLsbD_bv (fun j => v (Sum.inl j)) i
  have hy : (bv (fun j => v (Sum.inr j))).getLsbD i.val = v (Sum.inr i) :=
    getLsbD_bv (fun j => v (Sum.inr j)) i
  rw [hx, hy]
  rfl

theorem fb_adc {ι : Type} {W S S' : ℕ} {φ ψ : (ι → Bool) → BitVec W} (c0 : Bool)
    (h : Cw ι W S φ) (h' : Cw ι W S' ψ) :
    Cw ι W (S + S' + 13 * (W + 1))
      (fun v => φ v + ψ v + BitVec.setWidth W (BitVec.ofBool c0)) := by
  refine Cmp.congr (Cmp.comp (Cmp.pair h h') (fb_addcore W c0)) ?_
  intro v i
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [bv_getLsbD, bv_getLsbD]

theorem fb_not {ι : Type} {W S : ℕ} {φ : (ι → Bool) → BitVec W} (h : Cw ι W S φ) :
    Cw ι W (S + W) (fun v => ~~~ φ v) := by
  have hb : Cmp (Fin W) (Fin W) (Fintype.card (Fin W) * 1) (fun u i => !u i) := by
    apply Cmp.ofBits
    intro i
    exact Cb.mono (Cb.not (Cb.var i)) (by omega)
  refine Cmp.mono (Cmp.congr (Cmp.comp h hb) ?_) (by rw [Fintype.card_fin]; omega)
  intro v i
  simp

theorem Cw.add {ι : Type} {W S S' : ℕ} {φ ψ : (ι → Bool) → BitVec W} (h : Cw ι W S φ)
    (h' : Cw ι W S' ψ) : Cw ι W (S + S' + 20 * (W + 1)) (fun v => φ v + ψ v) := by
  refine Cw.mono (Cw.congr (fb_adc false h h') ?_) (by omega)
  intro v
  simp

theorem fb_sub_eq {W : ℕ} (x y : BitVec W) :
    x + ~~~ y + BitVec.setWidth W (BitVec.ofBool true) = x - y := by
  rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, BitVec.add_assoc]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp

theorem Cw.sub {ι : Type} {W S S' : ℕ} {φ ψ : (ι → Bool) → BitVec W} (h : Cw ι W S φ)
    (h' : Cw ι W S' ψ) : Cw ι W (S + S' + 20 * (W + 1)) (fun v => φ v - ψ v) := by
  refine Cw.mono (Cw.congr (fb_adc true h (fb_not h')) ?_) (by omega)
  intro v
  exact fb_sub_eq _ _

theorem Cw.neg {ι : Type} {W S : ℕ} {φ : (ι → Bool) → BitVec W} (h : Cw ι W S φ) :
    Cw ι W (S + 20 * (W + 1)) (fun v => - φ v) := by
  refine Cw.mono (Cw.congr (fb_adc true (Cw.const (ι := ι) (0 : BitVec W)) (fb_not h)) ?_)
    (by omega)
  intro v
  rw [fb_sub_eq]
  simp

theorem Cw.mux {ι : Type} {W S S' S'' : ℕ} {χ : (ι → Bool) → Bool} {φ ψ : (ι → Bool) → BitVec W}
    (hc : Cb ι S χ) (h : Cw ι W S' φ) (h' : Cw ι W S'' ψ) :
    Cw ι W (S + S' + S'' + 4 * W) (fun v => if χ v then φ v else ψ v) := by
  have hb : Cmp (Unit ⊕ (Fin W ⊕ Fin W)) (Fin W) (Fintype.card (Fin W) * 4)
      (fun w i => if w (Sum.inl ()) then w (Sum.inr (Sum.inl i)) else w (Sum.inr (Sum.inr i))) := by
    apply Cmp.ofBits
    intro i
    exact Cb.mono (Cb.mux (Cb.var (Sum.inl ())) (Cb.var (Sum.inr (Sum.inl i)))
      (Cb.var (Sum.inr (Sum.inr i)))) (by omega)
  refine Cmp.mono (Cmp.congr (Cmp.comp (Cmp.pair hc (Cmp.pair h h')) hb) ?_)
    (by rw [Fintype.card_fin]; omega)
  intro v i
  simp only [Sum.elim_inl, Sum.elim_inr]
  cases χ v <;> simp

def cnt {N : ℕ} (fl : Fin N → Bool) (i : ℕ) : ℕ :=
  (Finset.univ.filter (fun q : Fin N => q.val < i ∧ fl q = true)).card

theorem cnt_zero {N : ℕ} (fl : Fin N → Bool) : cnt fl 0 = 0 := by simp [cnt]

theorem cnt_succ {N : ℕ} (fl : Fin N → Bool) (i : ℕ) (h : i < N) :
    cnt fl (i + 1) = cnt fl i + (if fl ⟨i, h⟩ = true then 1 else 0) := by
  unfold cnt
  by_cases hf : fl ⟨i, h⟩ = true
  · have : (Finset.univ.filter (fun q : Fin N => q.val < i + 1 ∧ fl q = true)) =
        insert ⟨i, h⟩ (Finset.univ.filter (fun q : Fin N => q.val < i ∧ fl q = true)) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hq : q.val = i
        · left; exact Fin.ext hq
        · right; exact ⟨by omega, h2⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Nat.lt_succ_self i, hf⟩
        · exact ⟨by omega, h2⟩
    rw [this, Finset.card_insert_of_notMem (by simp), ite_eq_left hf]
  · have : (Finset.univ.filter (fun q : Fin N => q.val < i + 1 ∧ fl q = true)) =
        (Finset.univ.filter (fun q : Fin N => q.val < i ∧ fl q = true)) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        by_contra hc
        have : q = ⟨i, h⟩ := Fin.ext (show q.val = i by omega)
        exact hf (this ▸ h2)
      · rintro ⟨h1, h2⟩
        exact ⟨by omega, h2⟩
    rw [this, ite_eq_right hf, Nat.add_zero]

def cntG (N K : ℕ) (i : ℕ) (v : Fin N ⊕ Fin (K + 1) → Bool) (s : Fin (K + 1)) : Bool :=
  if hi : i < N then
    (if v (Sum.inl ⟨i, hi⟩) = true then
      (if hs : 0 < s.val then v (Sum.inr ⟨s.val - 1, by omega⟩) else false)
     else v (Sum.inr s))
  else v (Sum.inr s)

theorem cntG_cb (N K i : ℕ) (s : Fin (K + 1)) :
    Cb (Fin N ⊕ Fin (K + 1)) 6 (fun v => cntG N K i v s) := by
  by_cases hi : i < N
  · by_cases hs : 0 < s.val
    · refine ((Cb.mux (Cb.var (Sum.inl ⟨i, hi⟩)) (Cb.var (Sum.inr ⟨s.val - 1, by omega⟩))
        (Cb.var (Sum.inr s))).mono (by norm_num)).congr ?_
      intro v; simp [cntG, hi, hs]
    · refine ((Cb.mux (Cb.var (Sum.inl ⟨i, hi⟩)) (Cb.const false)
        (Cb.var (Sum.inr s))).mono (by norm_num)).congr ?_
      intro v; simp [cntG, hi, hs]
  · refine ((Cb.var (Sum.inr s)).mono (by norm_num)).congr ?_
    intro v; simp [cntG, hi]

theorem cmp_counter (N K : ℕ) :
    Cmp (Fin N) (Fin (N + 1) × Fin (K + 1)) ((N + 1) * ((K + 1) * 6))
      (fun fl p => decide (cnt fl p.1.val = p.2.val)) := by
  refine Cmp.chain N ((K + 1) * 6) (fun i fl s => decide (cnt fl i = s.val)) (cntG N K) ?_ ?_ ?_
  · have := Cmp.ofBits (ι := Fin N) (κ := Fin (K + 1)) (s := 6)
      (F := fun fl s => decide (cnt fl 0 = s.val)) (fun s => by
        refine ((Cb.const (decide (0 = s.val))).mono (by norm_num)).congr ?_
        intro v; simp [cnt_zero])
    rw [Fintype.card_fin] at this
    exact this
  · intro i _
    have := Cmp.ofBits (ι := Fin N ⊕ Fin (K + 1)) (κ := Fin (K + 1)) (s := 6)
      (F := cntG N K i) (fun s => cntG_cb N K i s)
    rw [Fintype.card_fin] at this
    exact this
  · intro i hi v
    funext s
    simp only [cntG, dite_eq_left hi, Sum.elim_inl, Sum.elim_inr, cnt_succ v i hi]
    by_cases hv : v ⟨i, hi⟩ = true
    · by_cases hs : 0 < s.val
      · simp [hv, hs]; omega
      · simp [hv, hs]; omega
    · simp [hv]

end L958

namespace L958

open PEqualNP.CircuitLowerBounds

theorem cnt_lt_rho {N : ℕ} (fl : Fin N → Bool) (j : Fin N) (hj : fl j = true) :
    cnt fl j.val < (Finset.univ.filter (fun q : Fin N => fl q = true)).card := by
  unfold cnt
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨j, by simp [hj], by simp⟩
  · intro q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨_, h2⟩
    exact h2

theorem cnt_strict {N : ℕ} (fl : Fin N → Bool) (j j' : Fin N) (h : j < j') (hj : fl j = true) :
    cnt fl j.val < cnt fl j'.val := by
  unfold cnt
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨j, by simp [h, hj], by simp⟩
  · intro q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨h1, h2⟩
    exact ⟨lt_trans h1 (Fin.lt_def.1 h), h2⟩

theorem cnt_inj {N : ℕ} (fl : Fin N → Bool) (j j' : Fin N) (hj : fl j = true)
    (hj' : fl j' = true) (h : cnt fl j.val = cnt fl j'.val) : j = j' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h1 | h1
  · have := cnt_strict fl j j' h1 hj; omega
  · have := cnt_strict fl j' j h1 hj'; omega

theorem cnt_full {N : ℕ} (fl : Fin N → Bool) :
    cnt fl N = (Finset.univ.filter (fun i : Fin N => fl i = true)).card := by
  unfold cnt
  congr 1
  ext q
  simp

def compactSlot {n k : ℕ} (z : Fin n → Bool) (hk : 0 < k)
    (bound : (Finset.univ.filter (fun u => z u = true)).card ≤ k) (v : Fin n) : Fin k :=
  if active : z v = true then ⟨cnt z v.val, lt_of_lt_of_le (cnt_lt_rho z v active) bound⟩
  else ⟨0, hk⟩

theorem compactSlot_inj {n k : ℕ} (z : Fin n → Bool) (hk : 0 < k)
    (bound : (Finset.univ.filter (fun u => z u = true)).card ≤ k) :
    Set.InjOn (compactSlot z hk bound) {v | z v = true} := by
  intro u hu v hv h
  apply cnt_inj z u v hu hv
  change z u = true at hu
  change z v = true at hv
  simpa [compactSlot, hu, hv] using congrArg Fin.val h

def slotEquals {n k : ℕ} (z : Fin n → Bool) (p : Fin n × Fin k) : Bool :=
  if z p.1 then decide (cnt z p.1.val = p.2.val) else decide (p.2.val = 0)

theorem slotEquals_spec {n k : ℕ} (z : Fin n → Bool) (hk : 0 < k)
    (bound : (Finset.univ.filter (fun u => z u = true)).card ≤ k) (v : Fin n) (j : Fin k) :
    slotEquals z (v, j) = decide (compactSlot z hk bound v = j) := by
  by_cases hv : z v = true
  · simp [slotEquals, compactSlot, hv, Fin.ext_iff]
  · simp [slotEquals, compactSlot, hv, Fin.ext_iff, eq_comm]

theorem cmp_slotEquals (n k : ℕ) :
    Cmp (Fin n) (Fin n × Fin k) ((n + 1) * ((k + 1) * 6) + n * k * 5) slotEquals := by
  let col (p : Fin n × Fin k) (w : Fin n ⊕ (Fin (n + 1) × Fin (k + 1)) → Bool) :=
    if w (Sum.inl p.1) then w (Sum.inr (p.1.castSucc, p.2.castSucc)) else decide (p.2.val = 0)
  have h : ∀ p, Cb _ 5 (col p) := fun p =>
    Cb.mux (Cb.var (Sum.inl p.1)) (Cb.var (Sum.inr (p.1.castSucc, p.2.castSucc)))
      (Cb.const (decide (p.2.val = 0)))
  have H := Cmp.ofBits (F := fun w p => col p w) h
  simp only [Fintype.card_prod, Fintype.card_fin] at H
  exact (cmp_counter n k).keep.comp H

end L958

namespace L958
open PEqualNP.CircuitLowerBounds

private def graftWire {J : ℕ} (base : ℕ) (pins : Fin J → ℕ) (i : ℕ) : ℕ :=
  if h : i < J then pins ⟨i,h⟩ else base + (i-J)

private def graftGate {J : ℕ} (base : ℕ) (pins : Fin J → ℕ) (g : Gate) : Gate :=
  ⟨g.op,g.inputs.map (graftWire base pins)⟩

private theorem graftBound {J base k i : ℕ} {pins : Fin J → ℕ} (valid : ∀ p, pins p < base)
    (hi : i < J+k) : graftWire base pins i < base+k := by
  unfold graftWire
  split <;> first | exact Nat.lt_of_lt_of_le (valid _) (Nat.le_add_right _ _) | omega

private theorem graftGood {J n : ℕ} {gs oracle : List Gate} {pins : Fin J → ℕ}
    (old : Good n gs) (spec : Good J oracle) (valid : ∀ p, pins p<n+gs.length) :
    Good n (gs ++ oracle.map (graftGate (n+gs.length) pins)) := by
  let gate := graftGate (n+gs.length) pins
  constructor
  · intro g mem
    rcases List.mem_append.mp mem with mem|mem
    · exact old.1 g mem
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
      simpa [graftGate] using spec.1 a ha
  · intro j hj i hi
    by_cases before : j<gs.length
    · rw [List.getD_append _ _ _ _ before] at hi
      exact old.2 _ before _ hi
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt before)
      have hk : k<oracle.length := by simpa using hj
      have eq : (gs++oracle.map gate).getD (gs.length+k) ⟨.or,[]⟩ = gate (oracle.getD k ⟨.or,[]⟩) := by
        rw [List.getD_append_right _ _ _ _ (by omega),Nat.add_sub_cancel_left]
        simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk]
      change i∈((gs++oracle.map gate).getD (gs.length+k) _).inputs at hi
      rw [eq] at hi
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
      simpa only [Nat.add_assoc] using graftBound valid (spec.2 _ hk _ ha)

private theorem lookupSnoc (l : List Bool) (b : Bool) (i : ℕ) : (l++[b]).getD i false =
    if i=l.length then b else l.getD i false := by
  by_cases eq : i=l.length
  · simp [eq]
  · by_cases lt : i<l.length
    · simpa only [eq,ite_false] using List.getD_append l [b] false i lt
    · rw [List.getD_eq_default _ _ (by simp;omega),List.getD_eq_default _ _ (by omega)]
      simp [eq]

private theorem graftSim {J base : ℕ} (pins : Fin J → ℕ) (valid : ∀ p, pins p<base)
    (oracle : List Gate) (src dst : List Bool) (lo : J ≤ src.length)
    (len : dst.length=base+(src.length-J))
    (eq : ∀ i, dst.getD (graftWire base pins i) false=src.getD i false) (i : ℕ) :
    (run (oracle.map (graftGate base pins)) dst).getD (graftWire base pins i) false =
    (run oracle src).getD i false := by
  induction oracle generalizing src dst with
  | nil => exact eq i
  | cons g gs ih =>
    let v := g.op.eval (g.inputs.map fun a => src.getD a false)
    have out : (graftGate base pins g).op.eval ((graftGate base pins g).inputs.map fun a => dst.getD a false)=v := by
      simp only [graftGate,List.map_map]
      congr 1
      exact List.map_congr_left (fun a _ => eq a)
    change (run _ (dst++[_])).getD _ false = (run _ (src++[v])).getD _ false
    rw [out]
    apply ih _ _ (by simp; omega) (by simp; omega)
    intro a
    have spot : graftWire base pins a=dst.length ↔ a=src.length := by
      unfold graftWire
      split
      · have := valid (⟨a,by assumption⟩ : Fin J)
        omega
      · omega
    simp only [lookupSnoc,spot,eq]

theorem Cmp.ofCircuit {J : ℕ} {κ : Type} (S : Circuit) (hs : Good J S.gates)
    (outS : κ → Fin (J+S.size)) :
    Cmp (Fin J) κ S.size (fun v t => (S.wires (List.ofFn v)).getD (outS t).val false) := by
  intro n gs old _ pins valid
  let base := n+gs.length
  let more := S.gates.map (graftGate base pins)
  have cost : more.length=S.size := by simp [more,Circuit.size]
  refine ⟨more,fun t => graftWire base pins (outS t),graftGood old hs valid,cost.le,?_,?_⟩
  · intro t
    rw [cost]
    exact graftBound valid (outS t).isLt
  · intro x lx t
    let dst := run gs x
    let src := List.ofFn (fun j => val gs x (pins j))
    have lsrc : src.length=J := List.length_ofFn
    have ldst : dst.length=base := by simp [dst,fa_run_length,lx,base]
    have eq (i) : dst.getD (graftWire base pins i) false=src.getD i false := by
      unfold graftWire
      split_ifs with hi
      · rw [List.getD_eq_getElem _ _ (lt_of_lt_of_eq hi lsrc.symm)]
        simp [dst,src,val]
      · rw [List.getD_eq_default _ _ (by omega),List.getD_eq_default _ _ (by omega)]
    unfold val
    rw [fa_run_append]
    exact graftSim pins valid S.gates src dst (by omega) (by omega) eq _
end L958

namespace L958
abbrev OracleCell (k : ℕ) := Fin k × Bool × Fin k × Bool
abbrev OraclePin (k : ℕ) := OracleCell k ⊕ Bool

private def cellList (k : ℕ) : List (OracleCell k) :=
  (List.finRange k).flatMap fun i => [false,true].flatMap fun e =>
    (List.finRange k).flatMap fun j => [false,true].map fun f => (i,e,j,f)

private def pinList (k : ℕ) : List (OraclePin k) :=
  (cellList k).map Sum.inl ++ [.inr false,.inr true]

private theorem blockLength {α β : Type} (l : List α) (f : α → List β) (m : ℕ)
    (h : ∀ a, (f a).length=m) : (l.flatMap f).length=l.length*m := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih,h,Nat.succ_mul,Nat.add_comm]
private theorem cellsLength (k : ℕ) : (cellList k).length=4*k*k := by
  have pieces (i : Fin k) (e : Bool) :
      ((List.finRange k).flatMap fun j => [false,true].map fun f => (i,e,j,f)).length=k*2 := by
    rw [blockLength _ _ 2 (fun _ => rfl),List.length_finRange]
  unfold cellList
  rw [blockLength _ _ (k*2+k*2) (by intro i; simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,pieces])]
  simp only [List.length_finRange]
  ring
private theorem pinsLength (k : ℕ) : (pinList k).length=4*k*k+2 := by simp [pinList,cellsLength]

def decodeWire (k : ℕ) (a : Fin (4*k*k+2)) : OraclePin k :=
  (pinList k).getD a.val (.inr false)

def encodeWire (k : ℕ) (F : Fin k → Bool → Fin k → Bool → Bool) (a : Fin (4*k*k+2)) : Bool :=
  (decodeWire k a).elim (fun c => F c.1 c.2.1 c.2.2.1 c.2.2.2) id

theorem ofFn_encodeWire (k : ℕ) (F : Fin k → Bool → Fin k → Bool → Bool) :
    List.ofFn (encodeWire k F) =
      ((List.finRange k).flatMap fun i => [false,true].flatMap fun e =>
        (List.finRange k).flatMap fun j => [false,true].map fun f => F i e j f) ++ [false,true] := by
  let eval : OraclePin k → Bool := Sum.elim (fun c => F c.1 c.2.1 c.2.2.1 c.2.2.2) id
  have evalKeys : List.ofFn (encodeWire k F) = (pinList k).map eval := by
    apply List.ext_getElem
    · simp [pinsLength]
    · intro j hj h'
      simp only [List.getElem_ofFn,List.getElem_map,encodeWire,decodeWire]
      rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map] using h')]
  rw [evalKeys]
  simp [pinList,cellList,List.map_flatMap,eval]

end L958

namespace L958

open PEqualNP.CircuitLowerBounds

end L958

namespace PCX695.SignedSum

open L958

abbrev Input (T : Type) (w : ℕ) := Unit ⊕ (T ⊕ (T × Fin w))

private def term {T : Type} {w : ℕ} (neg : T → Bool) (z : T)
    (u : Input T w → Bool) : BitVec w :=
  let bits := bv (fun i => u (.inr (.inr (z, i))))
  if u (.inr (.inl z)) then (if neg z then -bits else bits) else 0

theorem compile (T : Type) [Fintype T] (w : ℕ) (neg : T → Bool) :
    Cmp (Input T w) (Unit ⊕ Fin w) ((Fintype.card T + w + 3) ^ 6)
      (fun u => Sum.elim (fun _ => u (.inl ())) (fun i =>
        ((if u (.inl ()) then
            ∑ z : T, if u (.inr (.inl z)) then
              (if neg z then -bv (fun j => u (.inr (.inr (z, j))))
               else bv (fun j => u (.inr (.inr (z, j))))) else 0
          else 0) : BitVec w).getLsbD i.val)) := by
  classical
  have each (z : T) : Cw (Input T w) w (25 * (w + 1)) (term neg z) := by
    have raw := Cw.var (fun i : Fin w => (Sum.inr (Sum.inr (z, i)) : Input T w))
    have sign : Cw (Input T w) w (20 * (w + 1))
        (fun u => if neg z then -bv (fun j => u (.inr (.inr (z, j))))
          else bv (fun j => u (.inr (.inr (z, j))))) := by
      cases h : neg z with
      | false => simpa [h] using Cw.mono raw (Nat.zero_le (20 * (w + 1)))
      | true => simpa [h] using Cw.neg raw
    exact Cw.mono (Cw.mux (Cb.var (ι := Input T w) (.inr (.inl z))) sign
      (Cw.const (0 : BitVec w))) (by omega)
  have sums (s : Finset T) : Cw (Input T w) w (w + s.card * (45 * (w + 1)))
      (fun u => ∑ z ∈ s, term neg z u) := by
    induction s using Finset.induction_on with
    | empty => simpa using Cw.const (ι := Input T w) (0 : BitVec w)
    | @insert z s hz ih =>
      rw [Finset.card_insert_of_notMem hz, Nat.succ_mul]
      refine Cw.mono (Cw.congr (Cw.add (each z) ih) ?_) (by omega)
      intro u
      rw [Finset.sum_insert hz]
  have sumWord := Cw.mux (Cb.var (ι := Input T w) (.inl ())) (sums Finset.univ)
    (Cw.const (0 : BitVec w))
  have both := Cmp.pair (Cmp.wire (fun _ : Unit => (Sum.inl () : Input T w))) sumWord
  refine Cmp.mono (Cmp.congr both ?_) ?_
  · intro u i
    cases i <;> rfl
  · simp only [Nat.zero_add, Finset.card_univ]
    let n := Fintype.card T + w + 3
    have hn : 3 ≤ n := by dsimp [n]; omega
    have hw : w + 1 ≤ n := by dsimp [n]; omega
    have ht : Fintype.card T ≤ n := by dsimp [n]; omega
    have hprod := Nat.mul_le_mul ht hw
    have hp : 51 ≤ n ^ 4 :=
      (show 51 ≤ (3 : ℕ) ^ 4 by decide).trans (Nat.pow_le_pow_left hn 4)
    change w + Fintype.card T * (45 * (w + 1)) + w + 4 * w ≤ n ^ 6
    calc
      _ ≤ 45 * n * n + 6 * n := by nlinarith
      _ ≤ 51 * n * n := by nlinarith
      _ = n ^ 2 * 51 := by ring
      _ ≤ n ^ 2 * n ^ 4 := Nat.mul_le_mul_left _ hp
      _ = n ^ 6 := by ring

end PCX695.SignedSum

namespace PCX695
open Finset

abbrev Color := Fin 3

def Row (E : Fin l → Fin r → Bool) (i : Fin l) := univ.filter fun j => E i j = false
def Col (E : Fin l → Fin r → Bool) (j : Fin r) := univ.filter fun i => E i j = false
def Class (x : Fin l → Color) (c : Color) := univ.filter fun i => x i = c

def Valid (E : Fin l → Fin r → Bool) (d D : ℕ) :=
  (∀ i, (Row E i).card ≤ d) ∧ ∀ j, (Col E j).card ≤ D

def Cross (E : Fin l → Fin r → Bool) (x : Fin l → Color) (y : Fin r → Color) :=
  ∀ i j, E i j = true → x i ≠ y j

theorem class_in_col {E : Fin l → Fin r → Bool} {x y} (h : Cross E x y) (j : Fin r) :
    Class x (y j) ⊆ Col E j := by
  intro i hi
  apply mem_filter.mpr
  refine ⟨mem_univ _,Bool.eq_false_iff.mpr (fun on => h i j on (mem_filter.mp hi).2)⟩

theorem monochrome_disjoint {E : Fin l → Fin r → Bool} {x y} (h : Cross E x y)
    (v : Valid E d D) (pos : 0 < l) (half : 2*D ≤ l) {a : Color} (mono : ∀ i, x i=a) :
    ∀ j, y j ≠ a := by
  intro j hj
  have hc : Class x (y j) = univ := by ext i; simp [Class,hj,mono]
  have n := (card_le_card (class_in_col h j)).trans (v.2 j)
  rw [hc,card_univ,Fintype.card_fin] at n
  omega

theorem saturation {E : Fin l → Fin r → Bool} {x y} (h : Cross E x y)
    (v : Valid E d D) (half : 2 * D ≤ l) {a b : Color} (_ne : a ≠ b)
    (two : ∀ i, x i = a ∨ x i = b) {u v' : Fin r} (hu : y u=a) (hv : y v'=b) :
    l = 2*D ∧ (Class x a).card=D ∧ (Class x b).card=D ∧
    Col E u = Class x a ∧ Col E v' = Class x b := by
  have suba := class_in_col h u
  have subb := class_in_col h v'
  rw [hu] at suba; rw [hv] at subb
  have ca := (card_le_card suba).trans (v.2 u)
  have cb := (card_le_card subb).trans (v.2 v')
  have cover : Class x a ∪ Class x b = univ := by ext i; simpa [Class] using two i
  have part := card_union_le (Class x a) (Class x b)
  rw [cover,card_univ,Fintype.card_fin] at part
  exact ⟨by omega,by omega,by omega,(eq_of_subset_of_card_le suba ((v.2 u).trans (by omega))).symm,
    (eq_of_subset_of_card_le subb ((v.2 v').trans (by omega))).symm⟩

def permits (E : Fin l → Fin r → Bool) (x : Fin l → Color) (j : Fin r) (c : Color) :=
  ∀ i, x i = c → E i j = false

theorem one_shared_choice {E : Fin l → Fin r → Bool} {x : Fin l → Color} (v : Valid E d D)
    (pos : 0<l) (half : 2*D ≤ l) {a b : Color} (two : ∀ i, x i=a ∨ x i=b) (j : Fin r) :
    ¬(permits E x j a ∧ permits E x j b) := by
  intro ⟨pa,pb⟩
  have all : Col E j = univ := by
    ext i
    simp only [Col,mem_filter,mem_univ,true_and,iff_true]
    exact (two i).elim (pa i) (pb i)
  have bnd := v.2 j
  rw [all,card_univ,Fintype.card_fin] at bnd
  omega

theorem forced_left {E : Fin l → Fin r → Bool} {x y} (h : Cross E x y)
    (v : Valid E d D) (half : 2 * D ≤ l) {a b : Color} (ne : a ≠ b) (two : ∀ i, x i=a ∨ x i=b)
    {u v' : Fin r} (hu : y u=a) (hv : y v'=b) :
    x = fun i => if i ∈ Col E u then a else b := by
  have eq := (saturation h v half ne two hu hv).2.2.2.1
  funext i
  rw [eq]
  by_cases hx : x i=a
  · simp [Class,hx]
  · have hb := (two i).resolve_left hx
    simp [Class,hb,Ne.symm ne]

end PCX695

namespace PCX695
namespace Binary
open Finset Relation
open Classical

abbrev Graph (n : ℕ) := Fin n → Fin n → Bool
def Connected (H : Graph n) := EqvGen (fun i j => H i j = true)
def Signed (H : Graph n) := EqvGen (fun s t : Fin n × Bool => H s.1 t.1 = true ∧ s.2 ≠ t.2)
def Proper (H : Graph n) (x : Fin n → Bool) := ∀ i j, H i j = true → x i ≠ x j
def edgeOK (H : Graph n) (U : Fin n → Bool → Bool) (x : Fin n → Bool) :=
  Proper H x ∧ ∀ i, U i (x i)=true

def flip (s : Fin n × Bool) := (s.1,!s.2)
theorem signed_flip {H : Graph n} {s t} (h : Signed H s t) : Signed H (flip s) (flip t) := by
  induction h with
  | rel x y h =>
    refine .rel _ _ ⟨h.1,?_⟩
    rcases x with ⟨x,a⟩; rcases y with ⟨y,b⟩
    change (!a) ≠ (!b)
    have hn := h.2
    change a ≠ b at hn
    cases a <;> cases b <;> simp_all
  | refl x => exact .refl _
  | symm x y h ih => exact .symm _ _ ih
  | trans x y z h k ih ik => exact .trans _ _ _ ih ik

theorem signed_under {H : Graph n} {s t} (h : Signed H s t) : Connected H s.1 t.1 := by
  induction h with
  | rel x y h => exact .rel _ _ h.1
  | refl x => exact .refl _
  | symm x y h ih => exact .symm _ _ ih
  | trans x y z h k ih ik => exact .trans _ _ _ ih ik

theorem signed_lift {H : Graph n} {u v} (h : Connected H u v) :
    ∀ b : Bool, ∃ c : Bool, Signed H (u,b) (v,c) := by
  induction h with
  | rel x y h =>
    intro b
    refine ⟨!b,.rel _ _ ⟨h,?_⟩⟩
    change b ≠ !b
    cases b <;> decide
  | refl x => exact fun b => ⟨b,.refl _⟩
  | symm x y h ih =>
    intro b
    obtain ⟨c,hc⟩ := ih false
    by_cases eq : b=c
    · subst b
      exact ⟨false,.symm _ _ hc⟩
    · have eb : (!c)=b := by cases b <;> cases c <;> simp_all
      have lifted := signed_flip hc
      change Signed H (x,true) (y,!c) at lifted
      rw [eb] at lifted
      exact ⟨true,.symm _ _ lifted⟩
  | trans x y z h k ih ik =>
    intro b
    obtain ⟨c,hc⟩ := ih b
    obtain ⟨d,hd⟩ := ik c
    exact ⟨d,.trans _ _ _ hc hd⟩

lemma signed_invariant {H : Graph n} {x : Fin n → Bool} (ok : Proper H x) {s t} (h : Signed H s t) :
    (x s.1 ^^ s.2) = (x t.1 ^^ t.2) := by
  induction h with
  | rel a b h =>
    have bit_identity : ∀ p q i j : Bool, p ≠ q → i ≠ j → (p ^^ i) = (q ^^ j) := by decide
    exact bit_identity _ _ _ _ (ok _ _ h.1) h.2
  | refl x => rfl
  | symm x y h ih => exact ih.symm
  | trans x y z h k ih ik => exact ih.trans ik

open Classical in
noncomputable def comp (H : Graph n) (u : Fin n) := univ.filter (Connected H u)
lemma self_mem (H : Graph n) (u : Fin n) : u ∈ comp H u :=
  Finset.mem_filter.mpr ⟨mem_univ _,EqvGen.refl u⟩
noncomputable def root (H : Graph n) (u : Fin n) := (comp H u).min' ⟨u,self_mem H u⟩

lemma root_link (H : Graph n) (i : Fin n) : Connected H (root H i) i :=
  .symm _ _ (Finset.mem_filter.mp (Finset.min'_mem _ _)).2

lemma root_eq {H : Graph n} {i j} (h : Connected H i j) : root H i = root H j := by
  classical
  have he : comp H i = comp H j := by
    ext k
    simp only [comp,mem_filter,mem_univ,true_and]
    exact ⟨fun hi => .trans _ _ _ (.symm _ _ h) hi,fun hj => .trans _ _ _ h hj⟩
  unfold root
  congr 1

lemma root_idem (H : Graph n) (i : Fin n) : root H (root H i) = root H i := root_eq (root_link H i)

open Classical in
noncomputable def phase (H : Graph n) (i : Fin n) := decide (Signed H (root H i,false) (i,true))

lemma phase_relation {H : Graph n} {x : Fin n → Bool} (ok : Proper H x) (i : Fin n) :
    x i = (x (root H i) ^^ phase H i) := by
  classical
  by_cases hop : Signed H (root H i,false) (i,true)
  · have h := signed_invariant ok hop
    simp [phase,hop] at h ⊢
    have aux : ∀ a b : Bool, a = !b → b = !a := by decide
    exact aux _ _ h
  · obtain ⟨b,hb⟩ := signed_lift (root_link H i) false
    cases b with
    | true => exact (hop hb).elim
    | false =>
      have h := signed_invariant ok hb
      simpa [phase,hop] using h.symm

lemma phase_proper {H : Graph n} {x : Fin n → Bool} (ok : Proper H x) : Proper H (phase H) := by
  intro i j edge eq
  have roots := root_eq (H:=H) (EqvGen.rel i j edge)
  have a := phase_relation ok i
  have b := phase_relation ok j
  rw [roots,eq,←b] at a
  exact ok i j edge a

lemma phase_root {H : Graph n} (ok : Proper H (phase H)) (i : Fin n) : phase H (root H i)=false := by
  have h := phase_relation ok (root H i)
  rw [root_idem] at h
  cases hp : phase H (root H i) <;> simp_all

open Classical in
noncomputable def solutions (H : Graph n) (U : Fin n → Bool → Bool) :=
  univ.filter (edgeOK H U)

open Classical in
noncomputable def options (H : Graph n) (U : Fin n → Bool → Bool) (j : Fin n) : Finset Bool :=
  if root H j=j then univ.filter fun b => ∀ i, root H i=j → U i (b ^^ phase H i)=true else {false}

theorem count_by_components (H : Graph n) (U : Fin n → Bool → Bool) :
    (solutions H U).card = if Proper H (phase H) then ∏ j : Fin n, (options H U j).card else 0 := by
  classical
  by_cases ok : Proper H (phase H)
  · simp only [ok, ↓reduceIte]
    rw [←Fintype.card_piFinset]
    apply Finset.card_bij (fun x _ j => if root H j=j then x j else false)
    · intro x hx
      obtain ⟨prop,allowed⟩ := (Finset.mem_filter.mp hx).2
      rw [Fintype.mem_piFinset]
      intro j
      by_cases hj : root H j=j
      · simp only [options,hj,↓reduceIte,mem_filter,mem_univ,true_and]
        intro i hi
        have orient := phase_relation prop i
        rw [hi] at orient
        exact orient ▸ allowed i
      · simp [options,hj]
    · intro x hx y hy same
      funext i
      have r := root_idem H i
      have h := congrFun same (root H i)
      simp only [r,↓reduceIte] at h
      rw [phase_relation (Finset.mem_filter.mp hx).2.1 i,phase_relation (Finset.mem_filter.mp hy).2.1 i,h]
    · intro o ho
      have avail := Fintype.mem_piFinset.mp ho
      let x := fun i => o (root H i) ^^ phase H i
      have prop : Proper H x := by
        intro i j edge
        have rr := root_eq (H:=H) (EqvGen.rel i j edge)
        have diff := ok i j edge
        dsimp [x]
        rw [rr]
        cases o (root H j) <;> simp_all
      have allowed (i : Fin n) : U i (x i)=true := by
        have h := avail (root H i)
        simp only [options,root_idem,↓reduceIte,mem_filter,mem_univ,true_and] at h
        exact h i rfl
      refine ⟨x,Finset.mem_filter.mpr ⟨mem_univ _,prop,allowed⟩,?_⟩
      funext j
      by_cases hr : root H j=j
      · have hz := phase_root ok j
        rw [hr] at hz
        simp [x,hr,hz]
      · have h := avail j
        simp only [options,hr,↓reduceIte,mem_singleton] at h
        simp [hr,h]
  · simp only [ok,↓reduceIte,Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact ok (phase_proper (Finset.mem_filter.mp hx).2.1)

end Binary
end PCX695

namespace PCX695
open Finset

structure Instance (l r : ℕ) where
  E : Fin l → Fin r → Bool
  A : Fin l → Fin l → Bool
  H : Fin r → Fin r → Bool
  U : Fin l → Color → Bool
  V : Fin r → Color → Bool

abbrev Coloring (l r : ℕ) := (Fin l → Color) × (Fin r → Color)

def SameOK (A : Fin l → Fin l → Bool) (x : Fin l → Color) :=
  ∀ i j, A i j=true → x i ≠ x j

def ListOK (U : Fin l → Color → Bool) (x : Fin l → Color) := ∀ i, U i (x i)=true

def Feasible (g : Instance l r) (p : Coloring l r) :=
  (¬Function.Surjective p.1 ∨ ¬Function.Surjective p.2) ∧ Cross g.E p.1 p.2 ∧
    SameOK g.A p.1 ∧ SameOK g.H p.2 ∧ ListOK g.U p.1 ∧ ListOK g.V p.2

open Classical in
noncomputable def solutions (g : Instance l r) := univ.filter (Feasible g)

def other (a : Color) (b : Bool) : Color := if b then a+2 else a+1
def code (a c : Color) := decide (c=other a true)
lemma other_properties : (∀ a b, other a b ≠ a) ∧ (∀ a b, code a (other a b) = b) ∧
    ∀ a c, c ≠ a → other a (code a c) = c := by decide
lemma other_inj (a : Color) : Function.Injective (other a) :=
  Function.LeftInverse.injective (other_properties.2.1 a)

open Classical in
noncomputable def fixedLeft (g : Instance l r) (a : Color) :=
  (solutions g).filter fun p => ∀ i, p.1 i=a

def leftOK (g : Instance l r) (a : Color) :=
  (∀ i j, g.A i j=false) ∧ ∀ i, g.U i a=true

lemma mono_not_surj (a : Color) : ¬ Function.Surjective (fun _ : Fin l => a) := by
  rintro surj
  obtain ⟨i,hi⟩ := surj (other a false)
  exact other_properties.1 a false hi.symm

theorem fixed_left_count (g : Instance l r) (a : Color) (v : Valid g.E d D) (hl : 0<l) (half : 2*D ≤ l) :
    letI : Decidable (leftOK g a) := Classical.propDecidable _
    (fixedLeft g a).card = if leftOK g a then
      (Binary.solutions g.H (fun j b => g.V j (other a b))).card else 0 := by
  classical
  have left_ok (p : Coloring l r) (hp : p ∈ fixedLeft g a) : leftOK g a := by
    obtain ⟨sol,mono⟩ := mem_filter.mp hp
    obtain ⟨_,_,aa,_,uu,_⟩ := (mem_filter.mp sol).2
    refine ⟨fun i j => Bool.eq_false_iff.mpr (fun h => aa i j h ((mono i).trans (mono j).symm)),?_⟩
    intro i
    simpa only [← mono i] using uu i
  by_cases ok : leftOK g a
  · simp only [ok,↓reduceIte]
    symm
    apply Finset.card_bij (fun (y : Fin r → Bool) _ => ((fun _ => a),fun j => other a (y j)))
    · intro y hy
      obtain ⟨edges,lists⟩ := (mem_filter.mp hy).2
      apply mem_filter.mpr
      refine ⟨mem_filter.mpr ⟨mem_univ _,Or.inl (mono_not_surj a),?_,?_,?_,ok.2,lists⟩,fun _ => rfl⟩
      · intro _ j _
        exact Ne.symm (other_properties.1 a (y j))
      · intro i j on _
        exact Bool.noConfusion (on.symm.trans (ok.1 i j))
      · intro i j on heq
        exact edges i j on (other_inj a heq)
    · intro x _ y _ eq
      funext i
      exact other_inj a (congrFun (congrArg Prod.snd eq) i)
    · intro p hp
      obtain ⟨sol,mono⟩ := mem_filter.mp hp
      obtain ⟨_,cross,_,edges,_,lists⟩ := (mem_filter.mp sol).2
      have miss := monochrome_disjoint cross v hl half mono
      let y := fun j => code a (p.2 j)
      have ident (j) : other a (y j) = p.2 j := other_properties.2.2 a _ (miss j)
      refine ⟨y,mem_filter.mpr ⟨mem_univ _,?_,?_⟩,Prod.ext (funext (fun j => (mono j).symm)) (funext ident)⟩
      · intro i j h eq
        exact edges i j h ((ident i).symm.trans ((congrArg (other a) eq).trans (ident j)))
      · intro i
        simpa only [ident i] using lists i
  · simp only [ok,↓reduceIte,Finset.card_eq_zero]
    exact eq_empty_iff_forall_notMem.mpr (fun p hp => ok (left_ok p hp))

def flipI (g : Instance l r) : Instance r l :=
  ⟨fun j i => g.E i j,g.H,g.A,g.V,g.U⟩
lemma feasible_flip (g : Instance l r) (p : Coloring l r) : Feasible (flipI g) p.swap ↔ Feasible g p := by
  unfold Feasible Cross flipI
  simp only [Prod.fst_swap,Prod.snd_swap]
  constructor <;> rintro ⟨hs,h,ha,hb,hu,hv⟩ <;>
    exact ⟨hs.symm,fun i j hij => Ne.symm (h j i hij),hb,ha,hv,hu⟩

lemma zero_dense {E : Fin l → Fin r → Bool} (v : Valid E 0 0) (i : Fin l) (j : Fin r) : E i j=true := by
  have z := v.1 i
  by_contra! h
  have hj : j ∈ Row E i := mem_filter.mpr ⟨mem_univ _,Bool.eq_false_iff.mpr h⟩
  have := Finset.card_pos.mpr ⟨j,hj⟩
  omega

lemma disjoint_mono {x : Fin l → Color} {y : Fin r → Color} (hl : 0<l) (hr : 0<r)
    (dis : ∀ i j, x i ≠ y j) : (∃ a, ∀ i, x i=a) ∨ ∃ b, ∀ j, y j=b := by
  by_cases small : (univ.image x).card ≤ 1
  · exact Or.inl ⟨x ⟨0,hl⟩,fun i => Finset.card_le_one.mp small _ (mem_image_of_mem _ (mem_univ i)) _
      (mem_image_of_mem _ (mem_univ (⟨0,hl⟩ : Fin l)))⟩
  · right
    have dj : Disjoint (univ.image x) (univ.image y) := by
      rw [Finset.disjoint_left]
      rintro c hc hd
      obtain ⟨i,_,rfl⟩ := mem_image.mp hc
      obtain ⟨j,_,eq⟩ := mem_image.mp hd
      exact dis i j eq.symm
    have lim : ((univ.image x) ∪ (univ.image y)).card ≤ 3 := Finset.card_le_univ _
    rw [card_union_of_disjoint dj] at lim
    have yy : (univ.image y).card ≤ 1 := by omega
    exact ⟨y ⟨0,hr⟩,fun i => Finset.card_le_one.mp yy _ (mem_image_of_mem _ (mem_univ i)) _
      (mem_image_of_mem _ (mem_univ (⟨0,hr⟩ : Fin r)))⟩

end PCX695

namespace PCX695
open Finset
open Classical

def mono {n : ℕ} (x : Fin n → Color) := ∃ a, ∀ i, x i=a

noncomputable def monoLeft (g : Instance l r) := (solutions g).filter fun p => mono p.1
noncomputable def monoRight (g : Instance l r) := (solutions g).filter fun p => mono p.2
noncomputable def constPairs (g : Instance l r) :=
  univ.filter fun p : Color × Color => Feasible g ((fun _ => p.1),fun _ => p.2)

theorem left_disjoint_sum (g : Instance l r) (hl : 0<l) :
    (monoLeft g).card = ∑ a, (fixedLeft g a).card := by
  classical
  have eq : monoLeft g = univ.biUnion (fixedLeft g) := by
    ext p
    constructor
    · intro hp
      obtain ⟨hs,a,ha⟩ := mem_filter.mp hp
      exact mem_biUnion.mpr ⟨a,mem_univ _,mem_filter.mpr ⟨hs,ha⟩⟩
    · intro hp
      obtain ⟨a,_,ha⟩ := mem_biUnion.mp hp
      exact mem_filter.mpr ⟨(mem_filter.mp ha).1,a,(mem_filter.mp ha).2⟩
  rw [eq,Finset.card_biUnion]
  intro a _ b _ hn
  apply disjoint_left.mpr
  intro p ha hb
  have e := (mem_filter.mp ha).2 (⟨0,hl⟩ : Fin l)
  exact hn (e.symm.trans ((mem_filter.mp hb).2 _))

theorem right_flip_count (g : Instance l r) : (monoRight g).card = (monoLeft (flipI g)).card := by
  classical
  apply card_bij (fun (p : Coloring l r) _ => p.swap)
  · rintro p hp
    obtain ⟨hs,hm⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(feasible_flip g p).2 (mem_filter.mp hs).2⟩,hm⟩
  · exact fun p _ q _ h => Prod.swap_injective h
  · intro q hq
    obtain ⟨hs,hm⟩ := mem_filter.mp hq
    exact ⟨q.swap,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(feasible_flip g q.swap).1 (mem_filter.mp hs).2⟩,hm⟩,rfl⟩

theorem both_mono_count (g : Instance l r) (hl : 0<l) (hr : 0<r) :
    (monoLeft g ∩ monoRight g).card = (constPairs g).card := by
  classical
  symm
  apply card_bij (fun (p : Color × Color) _ => ((fun _ : Fin l => p.1),fun _ : Fin r => p.2))
  · intro p hp
    have hs := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2⟩
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨hs,p.1,fun _ => rfl⟩,mem_filter.mpr ⟨hs,p.2,fun _ => rfl⟩⟩
  · intro p _ q _ heq
    exact Prod.ext (congrFun (congrArg Prod.fst heq) ⟨0,hl⟩) (congrFun (congrArg Prod.snd heq) ⟨0,hr⟩)
  · intro p hp
    obtain ⟨ha,hb⟩ := mem_inter.mp hp
    obtain ⟨sol,a,ha'⟩ := mem_filter.mp ha
    obtain ⟨_,b,hb'⟩ := mem_filter.mp hb
    have eq : ((fun _ => a), fun _ => b) = p := Prod.ext (funext (fun i => (ha' i).symm)) (funext (fun j => (hb' j).symm))
    refine ⟨(a,b),mem_filter.mpr ⟨mem_univ _,?_⟩,eq⟩
    rw [eq]
    exact (mem_filter.mp sol).2

theorem mono_union_count (g : Instance l r) (hl : 0<l) (hr : 0<r) :
    (monoLeft g ∪ monoRight g).card + (constPairs g).card =
      ∑ a, (fixedLeft g a).card + ∑ a, (fixedLeft (flipI g) a).card := by
  rw [←both_mono_count g hl hr,←left_disjoint_sum g hl,←left_disjoint_sum (flipI g) hr,←right_flip_count]
  exact Finset.card_union_add_card_inter _ _

end PCX695

namespace PCX695
namespace Query
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}

structure Frame (V : Type) [DecidableEq V] (k : ℕ) where
  active : Finset V
  index : V → Fin k
  paint : V → Bool → Color
  injective : Set.InjOn index (active : Set V)
  distinct : ∀ v ∈ active, paint v false ≠ paint v true
  fixed : ∀ v ∉ active, paint v true = paint v false

def inPalette (f : Frame V k) (x : V → Color) :=
  ∀ v, x v = f.paint v false ∨ (v ∈ f.active ∧ x v = f.paint v true)

def painting (f : Frame V k) (z : Fin k → Bool) := fun v => f.paint v (z (f.index v))
def Padded (f : Frame V k) (z : Fin k → Bool) :=
  ∀ i, (¬ ∃ v ∈ f.active, f.index v=i) → z i=false

def Allowed (P : V → Color → Bool) (G : V → V → Bool) (x : V → Color) :=
  (∀ v, P v (x v) = true) ∧ ∀ u v, G u v=true → x u ≠ x v

open Classical in
noncomputable def forbidden (f : Frame V k) (P : V → Color → Bool) (G : V → V → Bool)
    (i : Fin k) (a : Bool) (j : Fin k) (b : Bool) : Bool :=
  decide ((i=j ∧ a=b ∧ ((a=true ∧ ¬∃ v ∈ f.active, f.index v=i) ∨
    ∃ v, f.index v=i ∧ P v (f.paint v a)=false)) ∨
    ∃ u v, f.index u=i ∧ f.index v=j ∧ G u v=true ∧ f.paint u a=f.paint v b)

theorem models_forbidden (f : Frame V k) (P : V → Color → Bool) (G : V → V → Bool) (z : Fin k → Bool) :
    (∀ i j, forbidden f P G i (z i) j (z j) = false) ↔ Padded f z ∧ Allowed P G (painting f z) := by
  classical
  simp only [forbidden,decide_eq_false_iff_not]
  constructor
  · intro hn
    refine ⟨?_,?_,?_⟩
    · intro i hi
      exact Bool.eq_false_iff.mpr (fun hv => hn i i (Or.inl ⟨rfl,rfl,Or.inl ⟨hv,hi⟩⟩))
    · intro v
      cases h : P v (painting f z v) with
      | true => rfl
      | false => exact (hn _ _ (Or.inl ⟨rfl,rfl,Or.inr ⟨v,rfl,h⟩⟩)).elim
    · intro u v edge same
      exact hn _ _ (Or.inr ⟨u,v,rfl,rfl,edge,same⟩)
  · rintro ⟨pad,unary,binary⟩ i j (⟨rfl,_,⟨ha,hi⟩|⟨v,hv,hn⟩⟩|⟨u,v,hu,hv,edge,same⟩)
    · exact Bool.noConfusion (ha.symm.trans (pad i hi))
    · subst i
      exact Bool.noConfusion ((unary v).symm.trans hn)
    · subst i
      subst j
      exact binary u v edge same

omit [Fintype V] in
lemma paints (f : Frame V k) (z : Fin k → Bool) : inPalette f (painting f z) := by
  intro v
  cases e : z (f.index v) with
  | false => exact Or.inl (by simp [painting,e])
  | true =>
    by_cases h : v ∈ f.active
    · exact Or.inr ⟨h,by simp [painting,e]⟩
    · exact Or.inl (by simp [painting,e,f.fixed v h])

open Classical in
noncomputable def unpaint (f : Frame V k) (x : V → Color) (i : Fin k) :=
  decide (∃ v ∈ f.active, f.index v=i ∧ x v = f.paint v true)

omit [Fintype V] in
lemma unpaint_padded (f : Frame V k) (x : V → Color) : Padded f (unpaint f x) := by
  classical
  intro i h
  simp only [unpaint,decide_eq_false_iff_not]
  rintro ⟨v,hv,hi,_⟩
  exact h ⟨v,hv,hi⟩

omit [Fintype V] in
lemma unpaint_paint (f : Frame V k) {z : Fin k → Bool} (pad : Padded f z) :
    unpaint f (painting f z) = z := by
  classical
  funext i
  by_cases used : ∃ v ∈ f.active, f.index v=i
  · obtain ⟨v,hv,rfl⟩ := used
    cases h : z (f.index v) with
    | false =>
      apply decide_eq_false
      rintro ⟨u,hu,hi,ht⟩
      obtain rfl := f.injective hu hv hi
      exact f.distinct u hu (by simpa [painting,h] using ht)
    | true =>
      exact decide_eq_true ⟨v,hv,rfl,by simp [painting,h]⟩
  · rw [pad i used]
    exact unpaint_padded f _ i used

omit [Fintype V] in
lemma paint_unpaint (f : Frame V k) {x : V → Color} (px : inPalette f x) :
    painting f (unpaint f x) = x := by
  classical
  funext v
  rcases px v with hv | ⟨live,hv⟩
  · by_cases live : v ∈ f.active
    · have h : unpaint f x (f.index v)=false := by
        apply decide_eq_false
        rintro ⟨u,hu,hi,ht⟩
        obtain rfl := f.injective hu live hi
        exact f.distinct u hu (hv.symm.trans ht)
      simp [painting,h,hv]
    · cases h : unpaint f x (f.index v) <;> simp [painting,h,hv,f.fixed v live]
  · have h : unpaint f x (f.index v)=true := decide_eq_true ⟨v,live,rfl,hv⟩
    simp [painting,h,hv]

open Classical in
theorem compact_count (f : Frame V k) (P : V → Color → Bool) (G : V → V → Bool) :
    (univ.filter fun z : Fin k → Bool => ∀ i j, forbidden f P G i (z i) j (z j) = false).card =
    (univ.filter fun x : V → Color => inPalette f x ∧ Allowed P G x).card := by
  classical
  apply Finset.card_bij (fun z _ => painting f z)
  · intro z hz
    exact mem_filter.mpr ⟨mem_univ _,paints f z,((models_forbidden f P G z).mp (mem_filter.mp hz).2).2⟩
  · intro z hz w hw same
    have pz := ((models_forbidden f P G z).mp (mem_filter.mp hz).2).1
    have pw := ((models_forbidden f P G w).mp (mem_filter.mp hw).2).1
    rw [←unpaint_paint f pz,←unpaint_paint f pw,same]
  · intro x hx
    obtain ⟨_,palette,ok⟩ := mem_filter.mp hx
    have hd := paint_unpaint f palette
    exact ⟨unpaint f x,mem_filter.mpr ⟨mem_univ _,(models_forbidden f P G _).mpr
      ⟨unpaint_padded f x,by rw [hd]; exact ok⟩⟩,hd⟩

end Query
end PCX695

namespace PCX695
open Finset
abbrev Mask := Finset Color

def support (x : Fin n → Color) : Mask := univ.image x

theorem support_eq_univ_iff (x : Fin n → Color) : support x = univ ↔ Function.Surjective x := by
  simp [support,eq_univ_iff_forall,Function.Surjective]

def weight (target allowed : Mask) : ℤ :=
  if allowed ⊆ target then (-1) ^ (target.card - allowed.card) else 0

lemma mask_delta : ∀ (target observed : Mask),
    (∑ allowed : Mask, if observed ⊆ allowed then weight target allowed else 0) =
       if observed=target then (1 : ℤ) else 0 := by decide +kernel

def pattern (P Q : Mask) : Prop :=
  (∃ a b s : Color, a≠b ∧ a≠s ∧ b≠s ∧ P={a,s} ∧ Q={b,s}) ∨
  (∃ a b : Color, a≠b ∧ P={a,b} ∧ P ⊆ Q) ∨
  (∃ a b : Color, a≠b ∧ Q={a,b} ∧ Q ⊆ P)
instance (P Q : Mask) : Decidable (pattern P Q) := by unfold pattern; infer_instance

lemma nonmono_pattern : ∀ (P Q : Mask), 2 ≤ P.card → 2 ≤ Q.card →
    (P≠univ ∨ Q≠univ) → pattern P Q := by decide +kernel

theorem exact_masks {T : Type} [Fintype T] (s : Finset T) (L R : T → Mask) (P Q : Mask) :
    (((s.filter fun x => L x=P ∧ R x=Q).card : ℕ) : ℤ) =
    ∑ A : Mask, ∑ B : Mask, weight P A * weight Q B *
      ((s.filter fun x => L x ⊆ A ∧ R x ⊆ B).card : ℤ) := by
  classical
  have cardm (t : T → Prop) [DecidablePred t] :
      ((s.filter t).card : ℤ) = ∑ x ∈ s, if t x then (1:ℤ) else 0 := by
    rw [←Finset.sum_filter]
    simp
  simp only [cardm,Finset.mul_sum]
  let f (a b : Mask) (x : T) := weight P a * weight Q b *
    (if L x ⊆ a ∧ R x ⊆ b then (1:ℤ) else 0)
  calc
    (∑ x ∈ s, if L x=P ∧ R x=Q then (1:ℤ) else 0) =
        ∑ x ∈ s, ∑ a : Mask, ∑ b : Mask, f a b x := by
      apply sum_congr rfl
      intro x _
      have e : (∑ a : Mask, ∑ b : Mask, f a b x) =
        (∑ a : Mask, if L x ⊆ a then weight P a else 0) *
        (∑ b : Mask, if R x ⊆ b then weight Q b else 0) := by
        rw [sum_mul]
        simp only [mul_sum]
        apply sum_congr rfl; intro a _
        apply sum_congr rfl; intro b _
        by_cases ha : L x ⊆ a <;> by_cases hb : R x ⊆ b <;> simp [f,ha,hb]
      rw [e,mask_delta,mask_delta]
      by_cases h : L x=P <;> by_cases k : R x=Q <;> simp [h,k]
    _ = ∑ a : Mask, ∑ x ∈ s, ∑ b : Mask, f a b x := Finset.sum_comm
    _ = ∑ a : Mask, ∑ b : Mask, ∑ x ∈ s, f a b x :=
      sum_congr rfl (fun _ _ => Finset.sum_comm)

end PCX695

namespace PCX695
open Finset

abbrev Vtx (l r : ℕ) := Fin l ⊕ Fin r

def pack (p : Coloring l r) : Vtx l r → Color := Sum.elim p.1 p.2
def unpack (x : Vtx l r → Color) : Coloring l r := (fun i => x (.inl i),fun j => x (.inr j))
def shapeL (i : Fin l) (j : Fin r) (E : Fin l → Fin r → Bool) :
    Vtx l r → Bool := Sum.elim (fun u => !E u j) (fun v => !E i v)
def lowL (a b : Color) : Vtx l r → Color := Sum.elim (fun _ => a) (fun _ => b)

def inBank {V : Type} (act : V → Bool) (lo hi : V → Color) (x : V → Color) :=
  ∀ v, x v=lo v ∨ (act v=true ∧ x v=hi v)

lemma packed_iff {g : Instance l r} {p : Coloring l r} :
    (Query.Allowed (Sum.elim g.U g.V)
      (fun v => match v with
       | .inl i => Sum.elim (g.A i) (g.E i)
       | .inr j => Sum.elim (fun _ => false) (g.H j)) (pack p)) ↔
    Cross g.E p.1 p.2 ∧ SameOK g.A p.1 ∧ SameOK g.H p.2 ∧ ListOK g.U p.1 ∧ ListOK g.V p.2 := by
  constructor
  · rintro ⟨u,e⟩
    exact ⟨fun i j => e (.inl i) (.inr j),fun i j => e (.inl i) (.inl j),
      fun i j => e (.inr i) (.inr j),fun i => u (.inl i),fun j => u (.inr j)⟩
  · rintro ⟨c,a,h,u,v⟩
    refine ⟨fun vtx => ?_,fun vtx vtx' => ?_⟩
    · cases vtx with | inl i => exact u i | inr j => exact v j
    · cases vtx with
      | inl i => cases vtx' with | inl j => exact a i j | inr j => exact c i j
      | inr i => cases vtx' with | inl j => intro h; contradiction | inr j => exact h i j

lemma single_mem {g : Instance l r} {p : Coloring l r} (cross : Cross g.E p.1 p.2)
    {a b s : Color} {i : Fin l} {j : Fin r}
    (lx : ∀u,p.1 u=a ∨ p.1 u=s) (ry : ∀v,p.2 v=b ∨ p.2 v=s)
    (xi : p.1 i=s) (yj : p.2 j=s) :
    inBank (shapeL i j g.E) (lowL a b) (fun _ => s) (pack p) := by
  intro v
  cases v with
  | inl u =>
    rcases lx u with ha|hs
    · exact Or.inl ha
    · exact Or.inr ⟨by simpa [shapeL] using Bool.eq_false_iff.mpr (fun h => cross u j h (hs.trans yj.symm)),hs⟩
  | inr v =>
    rcases ry v with hb|hs
    · exact Or.inl hb
    · exact Or.inr ⟨by simpa [shapeL] using Bool.eq_false_iff.mpr (fun h => cross i v h (xi.trans hs.symm)),hs⟩

lemma single_cap {g : Instance l r} (valid : Valid g.E d D) (i : Fin l) (j : Fin r) :
    (univ.filter fun v => shapeL i j g.E v=true).card ≤ 2 * max D d := by
  have eq : (univ.filter fun v => shapeL i j g.E v=true) =
      (Col g.E j).disjSum (Row g.E i) := by
    ext v
    rw [mem_filter]
    cases v <;> simp [shapeL,Row,Col]
  rw [eq,card_disjSum]
  have := valid.1 i
  have := valid.2 j
  omega

def forcedX (E : Fin l → Fin r → Bool) (a b : Color) (j : Fin r) (i : Fin l) :=
  if E i j=false then a else b

open Classical in
noncomputable def doubleAct (E : Fin l → Fin r → Bool) (x : Fin l → Color) (a b : Color) :
    Vtx l r → Bool := Sum.elim (fun _ => false) (fun j => decide (permits E x j a ∨ permits E x j b))

def doubleLow (x : Fin l → Color) (c : Color) : Vtx l r → Color := Sum.elim x (fun _ => c)

open Classical in
noncomputable def doubleHigh (E : Fin l → Fin r → Bool) (x : Fin l → Color) (a b : Color) :
    Vtx l r → Color := Sum.elim x (fun j => if permits E x j a then a else b)

lemma permit_actual {g : Instance l r} {p : Coloring l r} (hc : Cross g.E p.1 p.2)
    (j : Fin r) : permits g.E p.1 j (p.2 j) := fun i hi =>
  Bool.eq_false_iff.mpr (fun h => hc i j h hi)

lemma double_mem {g : Instance l r} {p : Coloring l r} (hc : Cross g.E p.1 p.2)
    (valid : Valid g.E d D) (hl : 0<l) (half : 2*D≤l) {a b c : Color}
    (cover : ∀z : Color, z=c ∨ z=a ∨ z=b) (two : ∀ i,p.1 i=a ∨ p.1 i=b) :
    inBank (doubleAct g.E p.1 a b) (doubleLow p.1 c) (doubleHigh g.E p.1 a b) (pack p) := by
  classical
  intro v
  cases v with
  | inl u => exact Or.inl rfl
  | inr j =>
    rcases cover (p.2 j) with hh|ha|hb
    · exact Or.inl hh
    · have pa := ha ▸ permit_actual hc j
      exact Or.inr ⟨by simp [doubleAct,pa],by simpa [pack,doubleHigh,pa] using ha⟩
    · have pb := hb ▸ permit_actual hc j
      have na : ¬ permits g.E p.1 j a := fun h => one_shared_choice valid hl half two j ⟨h,pb⟩
      exact Or.inr ⟨by simp [doubleAct,pb],by simpa [pack,doubleHigh,na] using hb⟩

lemma double_cap {g : Instance l r} (valid : Valid g.E d D) {x : Fin l → Color}
    {a b : Color} (ha : ∃u,x u=a) (hb : ∃u,x u=b) :
    (univ.filter fun v => doubleAct g.E x a b v=true).card ≤ 2*max D d := by
  classical
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  have sub : (univ.filter fun t => doubleAct g.E x a b t=true) ⊆
      (∅ : Finset (Fin l)).disjSum (Row g.E u ∪ Row g.E v) := by
    intro t ht
    have hact := (mem_filter.mp ht).2
    cases t with
    | inl i => simp [doubleAct] at hact
    | inr j =>
      change decide (permits g.E x j a ∨ permits g.E x j b)=true at hact
      have hp := of_decide_eq_true hact
      simpa [Row] using hp.elim (fun h => Or.inl (h u hu)) (fun h => Or.inr (h v hv))
  have h := card_le_card sub
  simp only [card_disjSum,card_empty,zero_add] at h
  have hbnd := card_union_le (Row g.E u) (Row g.E v)
  have := valid.1 u
  have := valid.1 v
  omega

end PCX695

namespace PCX695
open Finset
open Classical

def First (x : Fin n → Color) (c : Color) (v : Fin n) :=
  x v=c ∧ ∀ u<v, x u≠c
def anchor (c : Color) (v u : Fin n) (d : Color) := (u=v → d=c) ∧ (u<v → d≠c)
lemma first_anchor (x : Fin n → Color) (c : Color) (v : Fin n) :
    First x c v ↔ ∀u, anchor c v u (x u) := by
  constructor
  · exact fun h u => ⟨fun eq => eq ▸ h.1, h.2 u⟩
  · exact fun h => ⟨(h v).1 rfl,fun u => (h u).2⟩
lemma first_exists {x : Fin n → Color} {c : Color} (hc : c ∈ support x) :
    ∃! v, First x c v := by
  obtain ⟨i,_,hi⟩ := mem_image.mp hc
  let C := Class x c
  have hi' : i ∈ C := mem_filter.mpr ⟨mem_univ _,hi⟩
  let v := C.min' ⟨i,hi'⟩
  have hv : First x c v := ⟨(mem_filter.mp (min'_mem C _)).2,fun u lt eq =>
    (not_le_of_gt lt) (min'_le C u (mem_filter.mpr ⟨mem_univ _,eq⟩))⟩
  refine ⟨v,hv,fun w hw => le_antisymm ?_ ?_⟩
  · exact le_of_not_gt (fun h => hw.2 _ h hv.1)
  · exact le_of_not_gt (fun h => hv.2 _ h hw.1)

def physical (g : Instance l r) (p : Coloring l r) :=
  Cross g.E p.1 p.2 ∧ SameOK g.A p.1 ∧ SameOK g.H p.2 ∧ ListOK g.U p.1 ∧ ListOK g.V p.2

structure Region (l r : ℕ) where
  act : Vtx l r → Bool
  low : Vtx l r → Color
  high : Vtx l r → Color
  pin : Vtx l r → Color → Prop
  enabled : Prop

def Region.admits (f : Region l r) (p : Coloring l r) :=
  f.enabled ∧ inBank f.act f.low f.high (pack p) ∧ ∀ v, f.pin v (pack p v)

noncomputable def pool (g : Instance l r) (f : Region l r) :=
  univ.filter fun p => physical g p ∧ f.admits p

noncomputable def exactPool (g : Instance l r) (P Q : Mask) :=
  univ.filter fun p => physical g p ∧ support p.1=P ∧ support p.2=Q

noncomputable def masked (s : Finset (Coloring l r)) (P Q : Mask) :=
  s.filter fun p => support p.1=P ∧ support p.2=Q

theorem region_partition {J : Type} [Fintype J] (g : Instance l r) (P Q : Mask)
    (regions : J → Region l r)
    (uniq : ∀ p ∈ exactPool g P Q, ∃! j, (regions j).admits p) :
    (exactPool g P Q).card = ∑ j, (masked (pool g (regions j)) P Q).card := by
  classical
  let t (j : J) := masked (pool g (regions j)) P Q
  have membership (p : Coloring l r) (i : J) : p ∈ t i ↔ p ∈ exactPool g P Q ∧ (regions i).admits p := by
    change p ∈ Finset.filter _ (Finset.filter _ univ) ↔ p ∈ Finset.filter _ univ ∧ _
    rw [mem_filter,mem_filter,mem_filter]
    tauto
  have union : exactPool g P Q = univ.biUnion t := by
    ext p
    constructor
    · intro hp
      obtain ⟨j,hj,_⟩ := uniq p hp
      exact mem_biUnion.mpr ⟨j,mem_univ _,(membership p j).mpr ⟨hp,hj⟩⟩
    · intro h
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
      exact ((membership p j).mp hj).1
  rw [union,Finset.card_biUnion]
  intro i _ j _ ne
  apply disjoint_left.mpr
  intro p hp hq
  obtain ⟨he,hp'⟩ := (membership p i).mp hp
  exact ne ((uniq p he).unique hp' ((membership p j).mp hq).2)

def singleRegion (g : Instance l r) (a b s : Color) (ij : Fin l × Fin r) : Region l r where
  act := shapeL ij.1 ij.2 g.E
  low := lowL a b
  high := fun _ => s
  pin := Sum.elim (anchor s ij.1) (anchor s ij.2)
  enabled := True

lemma single_unique (g : Instance l r) (a b s : Color) (p : Coloring l r)
    (hp : p ∈ exactPool g {a,s} {b,s}) :
    ∃! ij, (singleRegion g a b s ij).admits p := by
  obtain ⟨_,ph,lh,rh⟩ := mem_filter.mp hp
  have lm : s ∈ support p.1 := by rw [lh]; simp
  have rm : s ∈ support p.2 := by rw [rh]; simp
  obtain ⟨i,hi,ui⟩ := first_exists lm
  obtain ⟨j,hj,uj⟩ := first_exists rm
  have lx (u) : p.1 u=a ∨ p.1 u=s := by
    have hu : p.1 u ∈ support p.1 := mem_image_of_mem _ (mem_univ u)
    simpa [lh] using hu
  have ry (v) : p.2 v=b ∨ p.2 v=s := by
    have hv : p.2 v ∈ support p.2 := mem_image_of_mem _ (mem_univ v)
    simpa [rh] using hv
  refine ⟨(i,j),⟨trivial,single_mem ph.1 lx ry hi.1 hj.1,?_⟩,?_⟩
  · rintro (u|v)
    · exact (first_anchor _ _ _).1 hi u
    · exact (first_anchor _ _ _).1 hj v
  · intro other ho
    exact Prod.ext (ui _ ((first_anchor _ _ _).2 (fun u => ho.2.2 (.inl u))))
      (uj _ ((first_anchor _ _ _).2 (fun v => ho.2.2 (.inr v))))

open Classical in
noncomputable def doubleRegion (g : Instance l r) (a b c : Color) (j : Fin r) : Region l r :=
  let x := forcedX g.E a b j
  ⟨doubleAct g.E x a b,doubleLow x c,doubleHigh g.E x a b,
    Sum.elim (fun _ _ => True) (anchor a j),(∃i,x i=a) ∧ (∃i,x i=b)⟩

lemma double_unique (g : Instance l r) (valid : Valid g.E d D) (hl : 0<l) (half : 2*D≤l)
    (a b c : Color) (ne : a≠b) (cover : ∀z : Color,z=c ∨ z=a ∨ z=b)
    (Q : Mask) (sub : ({a,b} : Mask) ⊆ Q) (p : Coloring l r)
    (hp : p ∈ exactPool g {a,b} Q) : ∃! j, (doubleRegion g a b c j).admits p := by
  obtain ⟨_,ph,lh,rh⟩ := mem_filter.mp hp
  have ma : a ∈ support p.2 := by rw [rh]; exact sub (by simp)
  have mb : b ∈ support p.2 := by rw [rh]; exact sub (by simp)
  obtain ⟨j,hj,uj⟩ := first_exists ma
  obtain ⟨v,_,hv⟩ := mem_image.mp mb
  have lx (u) : p.1 u=a ∨ p.1 u=b := by
    have hu : p.1 u ∈ support p.1 := mem_image_of_mem _ (mem_univ u)
    simpa [lh] using hu
  have fx : p.1 = forcedX g.E a b j := by
    funext i
    simpa [forcedX,Col] using congrFun (forced_left ph.1 valid half ne lx hj.1 hv) i
  have hits (z) (hz : z∈({a,b} : Mask)) : ∃i,p.1 i=z := by
    rw [←lh] at hz
    obtain ⟨i,_,eq⟩ := mem_image.mp hz
    exact ⟨i,eq⟩
  refine ⟨j,?_,fun j' h => uj _ ((first_anchor _ _ _).2 (fun v => h.2.2 (.inr v)))⟩
  refine ⟨?_,?_,?_⟩
  · change (∃i,forcedX g.E a b j i=a) ∧ ∃i,forcedX g.E a b j i=b
    rw [←fx]
    exact ⟨hits a (by simp),hits b (by simp)⟩
  · change inBank (doubleAct g.E (forcedX g.E a b j) a b) (doubleLow (forcedX g.E a b j) c) (doubleHigh g.E (forcedX g.E a b j) a b) (pack p)
    rw [←fx]
    exact double_mem ph.1 valid hl half cover lx
  · rintro (i|v)
    · trivial
    · exact (first_anchor _ _ _).1 hj v

end PCX695

namespace PCX695
open Finset
open Classical

def good (P Q : Mask) := 2≤P.card ∧ 2≤Q.card ∧ (P≠univ ∨ Q≠univ)

inductive Mode where
  | one (a b s : Color)
  | left (a b c : Color)
  | right (a b c : Color)

def Mode.matches (P Q : Mask) : Mode → Prop
  | .one a b s => a≠b ∧ a≠s ∧ b≠s ∧ P={a,s} ∧ Q={b,s}
  | .left a b c => a≠b ∧ a≠c ∧ b≠c ∧ P={a,b} ∧ P⊆Q
  | .right a b c => a≠b ∧ a≠c ∧ b≠c ∧ Q={a,b} ∧ Q⊆P

lemma spare : ∀ a b : Color, a ≠ b → ∃ c, a≠c ∧ b≠c := by decide
lemma three_cover : ∀ a b c : Color, a≠b → a≠c → b≠c → ∀z,z=c ∨ z=a ∨ z=b := by decide
theorem exists_mode {P Q : Mask} (h : good P Q) : ∃ m, Mode.matches P Q m := by
  rcases nonmono_pattern P Q h.1 h.2.1 h.2.2 with ⟨a,b,s,desc⟩|⟨a,b,ne,e,sub⟩|⟨a,b,ne,e,sub⟩
  · exact ⟨.one a b s,desc⟩
  · obtain ⟨c,ac,bc⟩ := spare a b ne
    exact ⟨.left a b c,ne,ac,bc,e,sub⟩
  · obtain ⟨c,ac,bc⟩ := spare a b ne
    exact ⟨.right a b c,ne,ac,bc,e,sub⟩

noncomputable def mode (P Q : Mask) := if h : good P Q then (exists_mode h).choose else Mode.one 0 1 2

lemma mode_spec {P Q : Mask} (h : good P Q) : Mode.matches P Q (mode P Q) := by
  simpa [mode,h] using (exists_mode h).choose_spec

def Mode.arity (l r : ℕ) : Mode → ℕ
  | .one .. => l*r
  | .left .. => r
  | .right .. => l

abbrev Mode.Tag (l r : ℕ) (m : Mode) := Fin (m.arity l r)

def flipRegion (f : Region r l) : Region l r where
  act v := f.act v.swap
  low v := f.low v.swap
  high v := f.high v.swap
  pin v := f.pin v.swap
  enabled := f.enabled

theorem admit_flip (f : Region r l) (p : Coloring l r) : (flipRegion f).admits p ↔ f.admits p.swap := by
  constructor
  · rintro ⟨h,b,pp⟩
    refine ⟨h,fun t => ?_,fun t => ?_⟩
    · cases t with | inl i => exact b (.inr i) | inr j => exact b (.inl j)
    · cases t with | inl i => exact pp (.inr i) | inr j => exact pp (.inl j)
  · rintro ⟨h,b,pp⟩
    refine ⟨h,fun t => ?_,fun t => ?_⟩
    · cases t with | inl i => exact b (.inr i) | inr j => exact b (.inl j)
    · cases t with | inl i => exact pp (.inr i) | inr j => exact pp (.inl j)

theorem phys_flip (g : Instance l r) (p : Coloring l r) : physical (flipI g) p.swap ↔ physical g p := by
  constructor <;> rintro ⟨h,a,b,u,v⟩ <;> exact ⟨fun i j e => Ne.symm (h j i e),b,a,v,u⟩

noncomputable def modeRegion (g : Instance l r) (m : Mode) : m.Tag l r → Region l r :=
  match m with
  | .one a b s => fun x => singleRegion g a b s (finProdFinEquiv.symm x)
  | .left a b c => doubleRegion g a b c
  | .right a b c => fun j => flipRegion (doubleRegion (flipI g) a b c j)

theorem mode_count (g : Instance l r) (valid : Valid g.E d D) (hl : 0<l) (hr : 0<r)
    (hl' : 2*D≤l) (hr' : 2*d≤r) (P Q : Mask) (m : Mode) (matchH : Mode.matches P Q m) :
    (exactPool g P Q).card = ∑ j, (masked (pool g (modeRegion g m j)) P Q).card := by
  apply region_partition
  intro p hp
  cases m with
  | one a b s =>
    obtain ⟨_,_,_,rfl,rfl⟩ := matchH
    obtain ⟨x,hx,unique⟩ := single_unique g a b s p hp
    refine ⟨finProdFinEquiv x,?_,?_⟩
    · simpa only [modeRegion,Equiv.symm_apply_apply] using hx
    · intro z hz
      apply finProdFinEquiv.symm.injective
      rw [Equiv.symm_apply_apply]
      exact unique _ hz
  | left a b c =>
    obtain ⟨ne,ac,bc,rfl,sub⟩ := matchH
    exact double_unique g valid hl hl' a b c ne (three_cover a b c ne ac bc) Q sub p hp
  | right a b c =>
    obtain ⟨ne,ac,bc,rfl,sub⟩ := matchH
    have hv : Valid (flipI g).E D d := ⟨valid.2,valid.1⟩
    have post := (mem_filter.mp hp).2
    have hq : p.swap ∈ exactPool (flipI g) {a,b} P :=
      mem_filter.mpr ⟨mem_univ _,(phys_flip g p).2 post.1,post.2.2,post.2.1⟩
    obtain ⟨j,hj,uj⟩ := double_unique (flipI g) hv hr hr' a b c ne (three_cover a b c ne ac bc) P sub p.swap hq
    exact ⟨j,(admit_flip _ p).2 hj,fun u hu => uj u ((admit_flip _ p).1 hu)⟩

noncomputable def mixed (g : Instance l r) := (solutions g) \ (monoLeft g ∪ monoRight g)

theorem mono_iff_small (x : Fin n → Color) (hn : 0<n) : mono x ↔ (support x).card ≤ 1 := by
  constructor
  · rintro ⟨a,ha⟩
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact (ha i).trans (ha j).symm
  · exact fun h => ⟨x ⟨0,hn⟩,fun i => card_le_one.mp h _ (mem_image_of_mem _ (mem_univ i)) _
      (mem_image_of_mem _ (mem_univ (⟨0,hn⟩ : Fin n)))⟩

lemma mixed_iff (g : Instance l r) (hl : 0<l) (hr : 0<r) (p : Coloring l r) :
    p ∈ mixed g ↔ physical g p ∧ good (support p.1) (support p.2) := by
  rw [mixed,mem_sdiff,mem_union]
  have ml : p ∈ monoLeft g ↔ p ∈ solutions g ∧ mono p.1 := mem_filter
  have mr : p ∈ monoRight g ↔ p ∈ solutions g ∧ mono p.2 := mem_filter
  have sol : p ∈ solutions g ↔ (¬ Function.Surjective p.1 ∨ ¬ Function.Surjective p.2) ∧ physical g p := by
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩
  rw [ml,mr,sol,mono_iff_small _ hl,mono_iff_small _ hr]
  unfold good
  have lr : 2 ≤ (support p.1).card ↔ ¬(support p.1).card ≤ 1 := by omega
  have rr : 2 ≤ (support p.2).card ↔ ¬(support p.2).card ≤ 1 := by omega
  simp only [ne_eq,support_eq_univ_iff,lr,rr]
  constructor
  · rintro ⟨⟨ns,ph⟩,neg⟩
    exact ⟨ph,fun h => neg (Or.inl ⟨⟨ns,ph⟩,h⟩),fun h => neg (Or.inr ⟨⟨ns,ph⟩,h⟩),ns⟩
  · rintro ⟨ph,nl,nr,ns⟩
    exact ⟨⟨ns,ph⟩,fun e => e.elim (fun h => nl h.2) (fun h => nr h.2)⟩

theorem mixed_card (g : Instance l r) (hl : 0<l) (hr : 0<r) :
    (mixed g).card = ∑ P : Mask, ∑ Q : Mask, if good P Q then (exactPool g P Q).card else 0 := by
  classical
  have fiber := card_eq_sum_card_fiberwise (s:=mixed g) (t:=univ)
    (f:= fun p => (support p.1,support p.2)) (fun _ _ => mem_univ _)
  rw [fiber,Fintype.sum_prod_type]
  apply sum_congr rfl; intro P _
  apply sum_congr rfl; intro Q _
  by_cases h : good P Q
  · simp only [h, ↓reduceIte]
    congr 1; ext p
    rw [mem_filter,exactPool,mem_filter,mixed_iff g hl hr,Prod.mk.injEq]
    simp only [mem_univ,true_and]
    constructor
    · exact fun x => ⟨x.1.1,x.2⟩
    · rintro ⟨ph,e1,e2⟩
      exact ⟨⟨ph,by simpa only [e1,e2] using h⟩,e1,e2⟩
  · simp only [h, ↓reduceIte, Finset.card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hm,e⟩ := mem_filter.mp hp
    obtain ⟨e1,e2⟩ := Prod.mk.inj e
    exact h (e1 ▸ e2 ▸ ((mixed_iff g hl hr p).mp hm).2)

end PCX695

namespace PCX695.Binary.Reach

abbrev States (n : ℕ) := Fin n × Bool

def base {n : ℕ} (h : Fin n × Fin n → Bool) (p : States n × States n) : Bool :=
  if p.1 = p.2 then true
  else if p.1.2 = p.2.2 then false
  else h (p.1.1, p.2.1) || h (p.2.1, p.1.1)

def step {α : Type} (v : α) (R : α × α → Bool) (p : α × α) : Bool :=
  R p || (R (p.1, v) && R (v, p.2))

noncomputable def pivots (n : ℕ) : List (States n) :=
  (Finset.univ : Finset (States n)).toList

noncomputable def bits {n : ℕ} (h : Fin n × Fin n → Bool) : States n × States n → Bool :=
  (pivots n).foldl (fun R v => step v R) (base h)

private theorem base_iff {n : ℕ} (h : Fin n × Fin n → Bool) (a b : States n) :
    base h (a, b) = true ↔
      a = b ∨ ((h (a.1, b.1) = true ∨ h (b.1, a.1) = true) ∧ a.2 ≠ b.2) := by
  by_cases eq : a = b
  · simp [base, eq]
  · by_cases phase : a.2 = b.2 <;> simp [base, eq, phase, Bool.or_eq_true]

private theorem step_iff {α : Type} {v : α} {R : α × α → Bool} {a b : α} :
    step v R (a, b) = true ↔ R (a, b) = true ∨ (R (a, v) = true ∧ R (v, b) = true) := by
  simp [step, Bool.or_eq_true, Bool.and_eq_true]

private def ClosedAt {α : Type} (R : α × α → Bool) (v : α) : Prop :=
  ∀ a b, R (a, v) = true → R (v, b) = true → R (a, b) = true

private theorem step_closed_here {α : Type} (v : α) (R : α × α → Bool) :
    ClosedAt (step v R) v := by
  intro a b ha hb
  have ha' : R (a, v) = true := by
    rcases step_iff.mp ha with h | ⟨h, _⟩ <;> exact h
  have hb' : R (v, b) = true := by
    rcases step_iff.mp hb with h | ⟨_, h⟩ <;> exact h
  exact step_iff.mpr (Or.inr ⟨ha', hb'⟩)

private theorem step_preserves_closed {α : Type} {R : α × α → Bool} {v w : α}
    (closed : ClosedAt R w) : ClosedAt (step v R) w := by
  intro a b ha hb
  apply step_iff.mpr
  rcases step_iff.mp ha with haw | ⟨hav, hvw⟩ <;>
    rcases step_iff.mp hb with hwb | ⟨hwv, hvb⟩
  · exact Or.inl (closed a b haw hwb)
  · exact Or.inr ⟨closed a v haw hwv, hvb⟩
  · exact Or.inr ⟨hav, closed v b hvw hwb⟩
  · exact Or.inr ⟨hav, hvb⟩

private theorem fold_closed {α : Type} (L : List α) (R : α × α → Bool) (v : α)
    (hv : v ∈ L ∨ ClosedAt R v) :
    ClosedAt (L.foldl (fun R w => step w R) R) v := by
  induction L generalizing R with
  | nil => simpa using hv
  | cons w L ih =>
    apply ih
    rcases hv with hv | closed
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact Or.inr (step_closed_here _ _)
      · exact Or.inl hv
    · exact Or.inr (step_preserves_closed closed)

private theorem fold_invariant {α : Type} (P : (α × α → Bool) → Prop)
    (preserves : ∀ v R, P R → P (step v R)) (L : List α) (R : α × α → Bool)
    (start : P R) : P (L.foldl (fun R v => step v R) R) := by
  induction L generalizing R with
  | nil => exact start
  | cons v L ih => exact ih (step v R) (preserves v R start)

private theorem base_in_bits {n : ℕ} (h : Fin n × Fin n → Bool)
    {a b : States n} (edge : base h (a,b) = true) : bits h (a,b) = true := by
  unfold bits
  refine fold_invariant (fun R => R (a,b) = true) ?_ _ _ edge
  intro v R yes
  exact step_iff.mpr (Or.inl yes)

private theorem bits_symmetric {n : ℕ} (h : Fin n × Fin n → Bool) :
    ∀ {a b : States n}, bits h (a,b) = true → bits h (b,a) = true := by
  unfold bits
  apply fold_invariant (fun R => ∀ {a b : States n}, R (a,b) = true → R (b,a) = true)
  · intro v R sym a b edge
    apply step_iff.mpr
    rcases step_iff.mp edge with direct | ⟨toPivot, fromPivot⟩
    · exact Or.inl (sym direct)
    · exact Or.inr ⟨sym fromPivot, sym toPivot⟩
  · intro a b edge
    apply (base_iff h b a).mpr
    rcases (base_iff h a b).mp edge with eq | ⟨link, phase⟩
    · exact Or.inl eq.symm
    · exact Or.inr ⟨link.symm, Ne.symm phase⟩

theorem bits_correct {n : ℕ} (h : Fin n × Fin n → Bool) (a b : States n) :
    bits h (a,b) = true ↔ Signed (fun i j => h (i,j)) a b := by
  constructor
  · intro edge
    unfold bits at edge
    revert edge
    refine fold_invariant
      (fun R => ∀ s t, R (s,t) = true → Signed (fun i j => h (i,j)) s t)
      ?_ _ _ ?_ a b
    · intro v R below s t yes
      rcases step_iff.mp yes with direct | ⟨left, right⟩
      · exact below s t direct
      · exact .trans _ _ _ (below s v left) (below v t right)
    · intro s t yes
      rcases (base_iff h s t).mp yes with rfl | ⟨link | link, diff⟩
      · exact .refl _
      · exact .rel _ _ ⟨link, diff⟩
      · exact .symm _ _ (.rel _ _ ⟨link, Ne.symm diff⟩)
  · intro path
    induction path with
    | rel s t e =>
      exact base_in_bits h ((base_iff h s t).mpr (Or.inr ⟨Or.inl e.1, e.2⟩))
    | refl s => exact base_in_bits h ((base_iff h s s).mpr (Or.inl rfl))
    | symm s t _ ih => exact bits_symmetric h ih
    | trans s v t _ _ left right =>
      have closed := fold_closed (pivots n) (base h) v (Or.inl (by simp [pivots]))
      exact closed s t left right

end PCX695.Binary.Reach

namespace PCX695.Binary

open Reach (States)

noncomputable section

local instance (P : Prop) : Decidable P := Classical.propDecidable P

private theorem baseCmp (n : ℕ) :
    L958.Cmp (Fin n × Fin n) (States n × States n)
      (Fintype.card (States n × States n) * 1) (fun h p => Reach.base h p) := by
  apply L958.Cmp.ofBits
  intro p
  by_cases equal : p.1 = p.2
  · simpa [Reach.base, equal] using (L958.Cb.const (ι := Fin n × Fin n) true)
  · by_cases phase : p.1.2 = p.2.2
    · simpa [Reach.base, equal, phase] using (L958.Cb.const (ι := Fin n × Fin n) false)
    · simpa [Reach.base, equal, phase] using
        (L958.Cb.or (L958.Cb.var (p.1.1, p.2.1)) (L958.Cb.var (p.2.1, p.1.1)))

private theorem stepCmp (n : ℕ) (v : States n) :
    L958.Cmp (States n × States n) (States n × States n)
      (Fintype.card (States n × States n) * 2) (fun R p => Reach.step v R p) := by
  apply L958.Cmp.ofBits
  intro p
  exact L958.Cb.or (L958.Cb.var p) (L958.Cb.and (L958.Cb.var (p.1,v)) (L958.Cb.var (v,p.2)))

private theorem scheduledCost (n : ℕ) :
    Fintype.card (States n × States n) * 1 +
      (Reach.pivots n).length * (Fintype.card (States n × States n) * 2) =
        4 * n ^ 2 + 16 * n ^ 3 := by
  simp [Reach.pivots, Fintype.card_prod]
  ring

theorem signedCmpSized (n : ℕ) :
    L958.Cmp (Fin n × Fin n) (States n × States n) (4 * n ^ 2 + 16 * n ^ 3)
      (fun h ij => decide (Signed (fun i j => h (i,j)) ij.1 ij.2)) := by
  have steps := L958.Cmp.foldl (Reach.pivots n) (fun v R => Reach.step v R) (fun v _ => stepCmp n v)
  have compiled := L958.Cmp.comp (baseCmp n) steps
  rw [scheduledCost n] at compiled
  refine L958.Cmp.congr compiled ?_
  intro h ij
  change Reach.bits h ij = _
  apply Bool.eq_iff_iff.mpr
  simpa using Reach.bits_correct h ij.1 ij.2

end

end PCX695.Binary

namespace PCX695.Binary
open Finset Relation
open Classical

lemma connected_signed (H : Graph n) (i j : Fin n) : Connected H i j ↔
    Signed H (i,false) (j,false) ∨ Signed H (i,false) (j,true) := by
  constructor
  · intro h
    obtain ⟨b,hb⟩ := signed_lift h false
    cases b <;> tauto
  · rintro (h|h) <;> exact signed_under h

lemma root_iff (H : Graph n) (i j : Fin n) : root H i = j ↔
    Connected H i j ∧ ∀ a, a < j → ¬ Connected H i a := by
  constructor
  · rintro rfl
    refine ⟨.symm _ _ (root_link H i),?_⟩
    intro a ha hac
    exact (not_le_of_gt ha) (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨mem_univ _,hac⟩))
  · rintro ⟨hc,hm⟩
    apply le_antisymm (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨mem_univ _,hc⟩))
    apply le_of_not_gt
    intro h
    exact hm _ h (.symm _ _ (root_link H i))

private theorem bool_product_bits {α : Type} [Fintype α] (A : α → Finset Bool) (t : ℕ) :
    (∏ j, (A j).card).testBit t =
      (decide (∀ j, false ∈ A j ∨ true ∈ A j) &&
        decide ((univ.filter (fun j => false ∈ A j ∧ true ∈ A j)).card = t)) := by
  classical
  by_cases live : ∀ j, false ∈ A j ∨ true ∈ A j
  · have hsize : ∀ s : Finset Bool, (false ∈ s ∨ true ∈ s) →
        s.card = if false ∈ s ∧ true ∈ s then 2 else 1 := by decide
    have he : (∏ j, (A j).card) = 2 ^ (univ.filter (fun j => false ∈ A j ∧ true ∈ A j)).card := by
      simp_rw [hsize _ (live _)]
      rw [Finset.prod_ite]
      simp
    rw [he, Nat.testBit_two_pow]
    simp [live]
  · have hz : ∃ j, ¬(false ∈ A j ∨ true ∈ A j) := Classical.not_forall.mp live
    obtain ⟨j,hj⟩ := hz
    have empty : ∀ s : Finset Bool, ¬(false ∈ s ∨ true ∈ s) → s.card = 0 := by decide
    rw [Finset.prod_eq_zero (mem_univ j) (empty _ hj)]
    simp [live]

theorem solutions_bit (H : Graph n) (U : Fin n → Bool → Bool) (t : ℕ) :
    (solutions H U).card.testBit t =
      ((decide (Proper H (phase H)) && decide (∀ j, false ∈ options H U j ∨ true ∈ options H U j)) &&
        decide ((univ.filter (fun j => false ∈ options H U j ∧ true ∈ options H U j)).card = t)) := by
  rw [count_by_components]
  split_ifs with good
  · rw [bool_product_bits]
    apply Bool.eq_iff_iff.mpr
    simp [good]
  · simp [good]

end PCX695.Binary
namespace PCX695.Binary.Compile
open L958

noncomputable section
open Classical

structure Term (ι : Type) (s : ℕ) where
  bit : (ι → Bool) → Bool
  ok : Cb ι s bit

def termVar (i : ι) : Term ι 0 := ⟨_, Cb.var i⟩
def termConst (ι : Type) (b : Bool) : Term ι 1 := ⟨_, Cb.const b⟩
def Term.neg (a : Term ι s) : Term ι (s+1) := ⟨_,a.ok.not⟩
def Term.conj (a : Term ι s) (b : Term ι t) : Term ι (s+t+1) := ⟨_,a.ok.and b.ok⟩
def Term.disj (a : Term ι s) (b : Term ι t) : Term ι (s+t+1) := ⟨_,a.ok.or b.ok⟩
def Term.xorB (a : Term ι s) (b : Term ι t) : Term ι (s+t+4) := ⟨_,a.ok.xor b.ok⟩
def Term.mux (a : Term ι s) (b : Term ι t) (c : Term ι u) : Term ι (s+t+u+4) :=
  ⟨_,a.ok.mux b.ok c.ok⟩
def termAll (a : Fin n → Term ι s) : Term ι (n*(s+1)+1) :=
  ⟨_, by simpa only [Fintype.card_fin] using Cb.bigAnd (fun i => (a i).ok)⟩
def termAny (a : Fin n → Term ι s) : Term ι (n*(s+1)+1) :=
  ⟨_, by simpa only [Fintype.card_fin] using Cb.bigOr (fun i => (a i).ok)⟩

abbrev Raw (n : ℕ) := (Fin n × Fin n) ⊕ (Fin n × Bool)
abbrev Aug (n : ℕ) := Raw n ⊕ ((Fin n × Bool) × (Fin n × Bool))
def graph (h : Raw n → Bool) : Graph n := fun i j => h (.inl (i,j))
def palette (h : Raw n → Bool) := fun i b => h (.inr (i,b))
def enriched (h : Raw n → Bool) : Aug n → Bool := Sum.elim h
  (fun p => decide (Signed (graph h) p.1 p.2))

def edgeQ (i j : Fin n) := termVar (ι := Aug n) (.inl (.inl (i,j)))
def paintQ (i : Fin n) (b : Bool) := termVar (ι := Aug n) (.inl (.inr (i,b)))
def signedQ (i : Fin n) (b : Bool) (j : Fin n) (c : Bool) :=
  termVar (ι := Aug n) (.inr ((i,b),(j,c)))
def connQ (i j : Fin n) := (signedQ i false j false).disj (signedQ i false j true)
def rootQ (i j : Fin n) := (connQ i j).conj (termAll fun a =>
  (termConst (Aug n) (decide (¬a < j))).disj (connQ i a).neg)
def phaseQ (i : Fin n) := termAny fun j => (rootQ i j).conj (signedQ j false i true)
def properQ (n : ℕ) := termAll fun i : Fin n => termAll fun j =>
  (edgeQ i j).neg.disj ((phaseQ i).xorB (phaseQ j))
def optionQ (j : Fin n) (b : Bool) := (rootQ j j).mux
  (termAll fun i => (rootQ i j).neg.disj
    ((phaseQ i).mux (paintQ i (!b)) (paintQ i b))) (termConst (Aug n) (decide (b=false)))
def acceptQ (n : ℕ) := (properQ n).conj
  (termAll fun j => (optionQ j false).disj (optionQ j true))
def freeQ (j : Fin n) := (optionQ j false).conj (optionQ j true)

end
end PCX695.Binary.Compile
namespace PCX695.Binary.Compile
open Finset
open Classical

@[simp] lemma signed_eval (h : Raw n → Bool) (i : Fin n) (b : Bool) (j : Fin n) (c : Bool) :
    (signedQ i b j c).bit (enriched h) = decide (Signed (graph h) (i,b) (j,c)) := rfl

@[simp] lemma conn_eval (h : Raw n → Bool) (i j : Fin n) :
    (connQ i j).bit (enriched h) = decide (Connected (graph h) i j) := by
  apply Bool.eq_iff_iff.mpr
  simp [connQ,Term.disj,connected_signed]

@[simp] lemma root_eval (h : Raw n → Bool) (i j : Fin n) :
    (rootQ i j).bit (enriched h) = decide (root (graph h) i = j) := by
  apply Bool.eq_iff_iff.mpr
  simp [rootQ,Term.conj,termAll,Term.disj,termConst,Term.neg,root_iff,imp_iff_not_or]

@[simp] lemma phase_eval (h : Raw n → Bool) (i : Fin n) :
    (phaseQ i).bit (enriched h) = phase (graph h) i := by
  apply Bool.eq_iff_iff.mpr
  simp [phaseQ,termAny,Term.conj,phase]

@[simp] lemma edge_eval (h : Raw n → Bool) (i j : Fin n) :
    (edgeQ i j).bit (enriched h) = graph h i j := rfl

@[simp] lemma proper_eval (h : Raw n → Bool) :
    (properQ n).bit (enriched h) = decide (Proper (graph h) (phase (graph h))) := by
  apply Bool.eq_iff_iff.mpr
  simp [properQ,termAll,Term.disj,Term.neg,Term.xorB,Proper,
    imp_iff_not_or]

lemma paint_eval (h : Raw n → Bool) (i : Fin n) (b : Bool) :
    ((phaseQ i).mux (paintQ i (!b)) (paintQ i b)).bit (enriched h) = palette h i (b ^^ phase (graph h) i) := by
  change (if (phaseQ i).bit (enriched h) then palette h i (!b) else palette h i b) = _
  rw [phase_eval]
  cases phase (graph h) i <;> cases b <;> rfl

@[simp] lemma option_eval (h : Raw n → Bool) (j : Fin n) (b : Bool) :
    (optionQ j b).bit (enriched h) = decide (b ∈ options (graph h) (palette h) j) := by
  have muxBit {ι s t u} (a : Term ι s) (p : Term ι t) (q : Term ι u) (x : ι → Bool) :
      (a.mux p q).bit x = (if a.bit x then p.bit x else q.bit x) := rfl
  rw [optionQ,muxBit,root_eval]
  by_cases fixed : root (graph h) j = j
  · apply Bool.eq_iff_iff.mpr
    simp [termAll,Term.neg,Term.disj,options,fixed,imp_iff_not_or,paint_eval]
  · simp [termConst,options,fixed]

@[simp] lemma accept_eval (h : Raw n → Bool) :
    (acceptQ n).bit (enriched h) =
      (decide (Proper (graph h) (phase (graph h))) &&
        decide (∀ j, false ∈ options (graph h) (palette h) j ∨ true ∈ options (graph h) (palette h) j)) := by
  apply Bool.eq_iff_iff.mpr
  simp [acceptQ,Term.conj,termAll,Term.disj]

@[simp] lemma free_eval (h : Raw n → Bool) (j : Fin n) :
    (freeQ j).bit (enriched h) = decide (false ∈ options (graph h) (palette h) j ∧ true ∈ options (graph h) (palette h) j) := by
  apply Bool.eq_iff_iff.mpr
  simp [freeQ,Term.conj]

end PCX695.Binary.Compile
namespace PCX695.Binary.Compile
open L958
open Classical

private def sizeOfTerm (_ : Term ι s) := s
private def sizeOfFamily (_ : α → Term ι s) := s

private def budget (n w : ℕ) := 4*n^2+16*n^3 +
  (sizeOfTerm (acceptQ n) + (n*sizeOfFamily (@freeQ n) + (n+1)*((w+1)*6)) + w*1)

private theorem budget_bound (n w : ℕ) : budget n w ≤ (n+w+2)^6 := by
  have mono : budget n w ≤ budget (n+w) (n+w) := by
    unfold budget sizeOfTerm sizeOfFamily
    gcongr <;> omega
  apply mono.trans
  generalize n + w = m
  unfold budget sizeOfTerm sizeOfFamily
  ring_nf
  omega

private theorem sized (n w : ℕ) : Cmp (Raw n) (Fin w) (budget n w)
    (fun h t => (solutions (graph h) (palette h)).card.testBit t.val) := by
  have augment : Cmp (Raw n) (Aug n) (4*n^2+16*n^3) enriched :=
    (Cmp.sel (Sum.inl : Fin n × Fin n → Raw n) (signedCmpSized n)).keep
  have flags := Cmp.ofBits (F := fun (x : Aug n → Bool) j => (freeQ j).bit x) (fun j => (freeQ j).ok)
  simp only [Fintype.card_fin] at flags
  have shared := Cmp.pair (acceptQ n).ok (flags.comp (cmp_counter n w))
  have out := Cmp.ofBits (F := fun (v : Unit ⊕ (Fin (n+1) × Fin (w+1)) → Bool) (t : Fin w) =>
      v (.inl ()) && v (.inr (Fin.last n,t.castSucc))) (fun t =>
    (Cb.var (Sum.inl () : Unit ⊕ (Fin (n+1) × Fin (w+1)))).and (Cb.var (Sum.inr (Fin.last n,t.castSucc))))
  simp only [Fintype.card_fin] at out
  apply (augment.comp (shared.comp out)).congr
  intro h t
  change ((acceptQ n).bit (enriched h) && decide (cnt (fun j => (freeQ j).bit (enriched h)) n = t.val)) = _
  rw [solutions_bit,accept_eval,cnt_full]
  apply Bool.eq_iff_iff.mpr
  simp

end PCX695.Binary.Compile

namespace PCX695.Binary
open L958

theorem cmp_solutions : ∃ K, ∀ n w,
    Cmp ((Fin n × Fin n) ⊕ (Fin n × Bool)) (Fin w) ((n+w+2)^K)
      (fun h t => (solutions (fun i j => h (.inl (i,j))) (fun i b => h (.inr (i,b)))).card.testBit t.val) :=
  ⟨6, fun n w => (Compile.sized n w).mono (Compile.budget_bound n w)⟩

end PCX695.Binary

namespace PCX695

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev Raw (l r : ℕ) :=
  (Fin l × Fin r) ⊕ (Fin l × Fin l) ⊕ (Fin r × Fin r) ⊕ (Fin l × Fin 3) ⊕ (Fin r × Fin 3)

def raw {l r : ℕ}
    (E : Fin l → Fin r → Bool) (A : Fin l → Fin l → Bool) (H : Fin r → Fin r → Bool)
    (U : Fin l → Fin 3 → Bool) (V : Fin r → Fin 3 → Bool) : Raw l r → Bool
  | .inl (i,j) => E i j
  | .inr (.inl (i,j)) => A i j
  | .inr (.inr (.inl (i,j))) => H i j
  | .inr (.inr (.inr (.inl (i,j)))) => U i j
  | .inr (.inr (.inr (.inr (i,j)))) => V i j

def flatten (a b : ℕ) (M : Fin a → Fin b → Bool) : List Bool :=
  (List.finRange a).flatMap (fun i => List.ofFn (M i))

private theorem flatten_ofFn {a b : ℕ} (M : Fin a → Fin b → Bool) :
    flatten a b M = List.ofFn (fun k : Fin (a*b) =>
      let p := finProdFinEquiv.symm k
      M p.1 p.2) := by
  rw [List.ofFn_mul]
  simp only [flatten, List.finRange, List.flatMap_def, List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have eq : finProdFinEquiv (i,j) = (⟨i.val*b+j.val, by
    calc
      i.val * b + j.val < (i.val + 1) * b := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_lt_add_left j.isLt _
      _ ≤ a * b := Nat.mul_le_mul_right _ i.isLt⟩ : Fin (a*b)) := by
    apply Fin.ext
    simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
  rw [← eq, Equiv.symm_apply_apply]

private theorem flatten_length {a b : ℕ} (M : Fin a → Fin b → Bool) :
    (flatten a b M).length = a*b := by
  rw [flatten_ofFn]
  simp

private theorem flatten_read {a b : ℕ} (M : Fin a → Fin b → Bool)
    (p : Fin a × Fin b) :
    (flatten a b M).getD (finProdFinEquiv p).val false = M p.1 p.2 := by
  rw [flatten_ofFn]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    dite_eq_left (finProdFinEquiv p).isLt, Option.getD_some]
  have eta : (⟨(finProdFinEquiv p).val, (finProdFinEquiv p).isLt⟩ : Fin (a*b)) =
      finProdFinEquiv p := Fin.ext rfl
  rw [eta, Equiv.symm_apply_apply]

private def inputCount (l r : ℕ) : ℕ := l*r+l*l+r*r+3*l+3*r+2

private def inputWord {l r : ℕ}
    (E : Fin l → Fin r → Bool) (A : Fin l → Fin l → Bool) (H : Fin r → Fin r → Bool)
    (U : Fin l → Fin 3 → Bool) (V : Fin r → Fin 3 → Bool) : List Bool :=
  flatten l r E ++ flatten l l A ++ flatten r r H ++ flatten l 3 U ++ flatten r 3 V ++ [false,true]

private def slot {l r : ℕ} : Raw l r → ℕ
  | .inl p => (finProdFinEquiv p).val
  | .inr (.inl p) => l*r + (finProdFinEquiv p).val
  | .inr (.inr (.inl p)) => l*r+l*l + (finProdFinEquiv p).val
  | .inr (.inr (.inr (.inl p))) => l*r+l*l+r*r + (finProdFinEquiv p).val
  | .inr (.inr (.inr (.inr p))) => l*r+l*l+r*r+l*3 + (finProdFinEquiv p).val

private theorem slot_bound {l r : ℕ} (p : Raw l r) : slot p < inputCount l r := by
  rcases p with p | p | p | p | p <;>
    have bound := (finProdFinEquiv p).isLt <;>
    simp only [slot,inputCount] <;> omega

private theorem word_length {l r : ℕ}
    (E : Fin l → Fin r → Bool) (A : Fin l → Fin l → Bool) (H : Fin r → Fin r → Bool)
    (U : Fin l → Fin 3 → Bool) (V : Fin r → Fin 3 → Bool) :
    (inputWord E A H U V).length = inputCount l r := by
  simp [inputWord, inputCount, flatten_length]
  omega

private theorem read_block (pre block post : List Bool) {i : ℕ} (hi : i < block.length) :
    (pre ++ block ++ post).getD (pre.length+i) false = block.getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.append_assoc]
  have hpre : pre.length ≤ pre.length + i := Nat.le_add_right _ _
  rw [List.getElem?_append_right (l₁ := pre) (l₂ := block ++ post) hpre]
  rw [show pre.length + i - pre.length = i by omega]
  rw [List.getElem?_append_left hi]

private theorem word_read {l r : ℕ}
    (E : Fin l → Fin r → Bool) (A : Fin l → Fin l → Bool) (H : Fin r → Fin r → Bool)
    (U : Fin l → Fin 3 → Bool) (V : Fin r → Fin 3 → Bool) (p : Raw l r) :
    (inputWord E A H U V).getD (slot p) false = raw E A H U V p := by
  rcases p with p | p | p | p | p
  · simpa only [inputWord, slot, raw, flatten_length, flatten_read,
      List.length_nil, Nat.zero_add, List.nil_append, List.append_assoc] using
      (read_block [] (flatten l r E)
        (flatten l l A ++ flatten r r H ++ flatten l 3 U ++ flatten r 3 V ++ [false,true])
        (i := (finProdFinEquiv p).val) (by simpa [flatten_length] using (finProdFinEquiv p).isLt))
  · simpa only [inputWord, slot, raw, flatten_length, flatten_read, List.append_assoc] using
      (read_block (flatten l r E) (flatten l l A)
        (flatten r r H ++ flatten l 3 U ++ flatten r 3 V ++ [false,true])
        (i := (finProdFinEquiv p).val) (by simpa [flatten_length] using (finProdFinEquiv p).isLt))
  · simpa only [inputWord, slot, raw, flatten_length, flatten_read, List.length_append,
      List.append_assoc, Nat.add_assoc] using
      (read_block (flatten l r E ++ flatten l l A) (flatten r r H)
        (flatten l 3 U ++ flatten r 3 V ++ [false,true])
        (i := (finProdFinEquiv p).val) (by simpa [flatten_length] using (finProdFinEquiv p).isLt))
  · simpa only [inputWord, slot, raw, flatten_length, flatten_read, List.length_append,
      List.append_assoc, Nat.add_assoc] using
      (read_block (flatten l r E ++ flatten l l A ++ flatten r r H) (flatten l 3 U)
        (flatten r 3 V ++ [false,true])
        (i := (finProdFinEquiv p).val) (by simpa [flatten_length] using (finProdFinEquiv p).isLt))
  · simpa only [inputWord, slot, raw, flatten_length, flatten_read, List.length_append,
      List.append_assoc, Nat.add_assoc] using
      (read_block (flatten l r E ++ flatten l l A ++ flatten r r H ++ flatten l 3 U)
        (flatten r 3 V) [false,true]
        (i := (finProdFinEquiv p).val) (by simpa [flatten_length] using (finProdFinEquiv p).isLt))

theorem materialize {l r w s : ℕ} {F : (Raw l r → Bool) → Unit ⊕ Fin w → Bool}
    (h : L958.Cmp (Raw l r) (Unit ⊕ Fin w) s F) :
    let I := l*r+l*l+r*r+3*l+3*r+2
    ∃ (C : Circuit) (outC : Fin w → Fin (I+C.size)),
      (NestedCover.ReadsBack I C ∧ C.output < I+C.size ∧ FanInTwo C ∧
        ∀ a ∈ C.gates, a.op = .and ∨ a.op = .or ∨ a.op = .not) ∧
      C.size ≤ s ∧
      ∀ (E : Fin l → Fin r → Bool) (A : Fin l → Fin l → Bool) (H : Fin r → Fin r → Bool)
        (U : Fin l → Fin 3 → Bool) (V : Fin r → Fin 3 → Bool),
        let word := flatten l r E ++ flatten l l A ++ flatten r r H ++
          flatten l 3 U ++ flatten r 3 V ++ [false,true]
        C.eval word = F (raw E A H U V) (.inl ()) ∧ ∀ t : Fin w,
          (C.wires word).getD (outC t).val false = F (raw E A H U V) (.inr t) := by
  let I := inputCount l r
  have emptyGood : L958.Good I [] := ⟨by simp, by simp⟩
  have positive : 0 < I + ([] : List Gate).length := by dsimp [I,inputCount]; omega
  obtain ⟨gs, outs, good, size, bounded, value⟩ :=
    h I [] emptyGood positive slot (fun p => by simpa [I] using slot_bound p)
  let C : Circuit := ⟨gs, outs (.inl ())⟩
  let outC : Fin w → Fin (I+C.size) := fun t =>
    ⟨outs (.inr t), by simpa [C,Circuit.size] using bounded (.inr t)⟩
  have hg : L958.Good I gs := by simpa using good
  have arity : FanInTwo C := hg.1
  refine ⟨C,outC,⟨?_, ?_, arity, ?_⟩, size, ?_⟩
  · exact hg.2
  · simpa [C,Circuit.size,I,inputCount] using bounded (.inl ())
  · intro g member
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using (arity g member).1
  · intro E A H U V
    let word := inputWord E A H U V
    have read : (fun p => L958.val [] word (slot p)) = raw E A H U V := by
      funext p
      exact word_read E A H U V p
    have correct (k : Unit ⊕ Fin w) :
        L958.val gs word (outs k) = F (raw E A H U V) k := by
      simpa only [List.nil_append, read] using value word (word_length E A H U V) k
    exact ⟨correct (.inl ()), fun t => correct (.inr t)⟩

end PCX695

namespace PCX695.Query

open L958

abbrev Input (n : ℕ) :=
  Fin n ⊕ ((Fin n × Bool × Fin 3) ⊕ ((Fin n × Fin 3) ⊕ (Fin n × Fin n)))

abbrev Output (k : ℕ) := (Fin k × Bool) × (Fin k × Bool)

def act {n : ℕ} (z : Input n → Bool) (v : Fin n) : Bool := z (.inl v)

def hit {n : ℕ} (z : Input n → Bool) (v : Fin n) (a : Bool) (c : Fin 3) : Bool :=
  z (.inr (.inl (v,a,c)))

def permit {n : ℕ} (z : Input n → Bool) (v : Fin n) (c : Fin 3) : Bool :=
  z (.inr (.inr (.inl (v,c))))

def edge {n : ℕ} (z : Input n → Bool) (u v : Fin n) : Bool :=
  z (.inr (.inr (.inr (u,v))))

def slot {n k : ℕ} (z : Input n → Bool) (v : Fin n) (i : Fin k) : Prop :=
  slotEquals (act z) (v,i) = true

open Classical in
noncomputable def formula {n k : ℕ} (z : Input n → Bool) : Output k → Bool
  | ((i,a),(j,b)) => decide
      (((i=j ∧ a=b) ∧ ((a=true ∧ ¬ ∃ v, act z v=true ∧ slot z v i) ∨
        ∃ v c, slot z v i ∧ hit z v a c=true ∧ permit z v c=false)) ∨
        ∃ u v c, slot z u i ∧ slot z v j ∧ edge z u v=true ∧
          hit z u a c=true ∧ hit z v b c=true)

private abbrev Prepared (n k : ℕ) := Input n ⊕ (Fin n × Fin k)

private def original {n k : ℕ} (z : Prepared n k → Bool) : Input n → Bool :=
  fun p => z (.inl p)

private def chosen {n k : ℕ} (z : Prepared n k → Bool) (v : Fin n) (i : Fin k) : Bool :=
  z (.inr (v,i))

private def hasActive {n k : ℕ} (z : Prepared n k → Bool) (i : Fin k) : Bool :=
  decide (∃ v, (act (original z) v && chosen z v i) = true)

private def badPaint {n k : ℕ} (z : Prepared n k → Bool) (i : Fin k) (a : Bool) : Bool :=
  decide (∃ p : Fin n × Fin 3,
    (chosen z p.1 i && (hit (original z) p.1 a p.2 && !permit (original z) p.1 p.2)) = true)

private def clash {n k : ℕ} (z : Prepared n k → Bool) (i j : Fin k) (a b : Bool) : Bool :=
  decide (∃ p : Fin n × Fin n × Fin 3,
    (chosen z p.1 i && (chosen z p.2.1 j && (edge (original z) p.1 p.2.1 &&
      (hit (original z) p.1 a p.2.2 && hit (original z) p.2.1 b p.2.2)))) = true)

private def diagonal {n k : ℕ} (z : Prepared n k → Bool) (p : Output k) : Bool :=
  if p.1.1 = p.2.1 ∧ p.1.2 = p.2.2 then
    (p.1.2 && !hasActive z p.1.1) || badPaint z p.1.1 p.1.2
  else false

private def preparedFormula {n k : ℕ} (z : Prepared n k → Bool) (p : Output k) : Bool :=
  diagonal z p || clash z p.1.1 p.2.1 p.1.2 p.2.2

private theorem preparation_correct {n k : ℕ} (z : Input n → Bool) (p : Output k) :
    preparedFormula (Sum.elim z (slotEquals (act z))) p = formula z p := by
  rcases p with ⟨⟨i,a⟩,⟨j,b⟩⟩
  apply Bool.eq_iff_iff.mpr
  by_cases h : i = j ∧ a = b <;>
    simp [preparedFormula, diagonal, hasActive, badPaint, clash, formula, slot, original,
      chosen, act, hit, permit, edge, h, Bool.and_eq_true, Bool.or_eq_true, Prod.exists]

private theorem actCmp {n k : ℕ} (v : Fin n) :
    Cb (Prepared n k) 0 (fun z => act (original z) v) :=
  Cb.var (ι := Prepared n k) (.inl (.inl v))

private theorem pickedCmp {n k : ℕ} (v : Fin n) (i : Fin k) :
    Cb (Prepared n k) 0 (fun z => chosen z v i) :=
  Cb.var (ι := Prepared n k) (.inr (v,i))

private theorem hitCmp {n k : ℕ} (v : Fin n) (a : Bool) (c : Fin 3) :
    Cb (Prepared n k) 0 (fun z => hit (original z) v a c) :=
  Cb.var (ι := Prepared n k) (.inl (.inr (.inl (v,a,c))))

private theorem permitCmp {n k : ℕ} (v : Fin n) (c : Fin 3) :
    Cb (Prepared n k) 0 (fun z => permit (original z) v c) :=
  Cb.var (ι := Prepared n k) (.inl (.inr (.inr (.inl (v,c)))))

private theorem edgeCmp {n k : ℕ} (u v : Fin n) :
    Cb (Prepared n k) 0 (fun z => edge (original z) u v) :=
  Cb.var (ι := Prepared n k) (.inl (.inr (.inr (.inr (u,v)))))

private theorem activeCmp {n k : ℕ} (i : Fin k) :
    Cb (Prepared n k) (n*2+1) (fun z => hasActive z i) := by
  have built := Cb.bigOr (fun v : Fin n => Cb.and (actCmp v) (pickedCmp v i))
  refine Cb.congr (Cb.mono built ?_) (fun z => ?_)
  · simp
  · apply Bool.eq_iff_iff.mpr
    simp only [hasActive, decide_eq_true_eq]

private theorem paintCmp {n k : ℕ} (i : Fin k) (a : Bool) :
    Cb (Prepared n k) (n*3*4+1) (fun z => badPaint z i a) := by
  have built := Cb.bigOr (fun p : Fin n × Fin 3 =>
    Cb.and (pickedCmp p.1 i) (Cb.and (hitCmp p.1 a p.2) (Cb.not (permitCmp p.1 p.2))))
  refine Cb.congr (Cb.mono built ?_) (fun z => ?_)
  · simp [Fintype.card_prod]
  · apply Bool.eq_iff_iff.mpr
    simp only [badPaint, decide_eq_true_eq]

private theorem clashCmp {n k : ℕ} (i j : Fin k) (a b : Bool) :
    Cb (Prepared n k) (n*(n*3)*5+1) (fun z => clash z i j a b) := by
  have built := Cb.bigOr (fun p : Fin n × Fin n × Fin 3 =>
    Cb.and (pickedCmp p.1 i) (Cb.and (pickedCmp p.2.1 j)
      (Cb.and (edgeCmp p.1 p.2.1) (Cb.and (hitCmp p.1 a p.2.2) (hitCmp p.2.1 b p.2.2)))))
  refine Cb.congr (Cb.mono built ?_) (fun z => ?_)
  · simp [Fintype.card_prod]
  · apply Bool.eq_iff_iff.mpr
    simp only [clash, decide_eq_true_eq]

private def diagonalCost (n : ℕ) : ℕ :=
  (1 + (n*2+1+1) + 1) + (n*3*4+1) + 1

private theorem diagonalCmp {n k : ℕ} (p : Output k) :
    Cb (Prepared n k) (diagonalCost n) (fun z => diagonal z p) := by
  by_cases h : p.1.1 = p.2.1 ∧ p.1.2 = p.2.2
  · simpa only [diagonal, diagonalCost, ite_eq_left h] using
      (Cb.or (Cb.and (Cb.const p.1.2) (Cb.not (activeCmp p.1.1))) (paintCmp p.1.1 p.1.2))
  · simpa only [diagonal, ite_eq_right h] using
      (Cb.mono (Cb.const (ι := Prepared n k) false) (show 1 ≤ diagonalCost n by
        unfold diagonalCost
        omega))

private def bitCost (n : ℕ) : ℕ := diagonalCost n + (n*(n*3)*5+1) + 1

private theorem eachCmp {n k : ℕ} (p : Output k) :
    Cb (Prepared n k) (bitCost n) (fun z => preparedFormula z p) :=
  Cb.or (diagonalCmp p) (clashCmp p.1.1 p.2.1 p.1.2 p.2.2)

private def rankCost (n k : ℕ) : ℕ := (n+1)*((k+1)*6)+n*k*5

private theorem prepareCmp (n k : ℕ) :
    Cmp (Input n) (Prepared n k) (rankCost n k)
      (fun z => Sum.elim z (slotEquals (act z))) :=
  (Cmp.sel (ι := Input n) Sum.inl (cmp_slotEquals n k)).keep

private def totalCost (n k : ℕ) : ℕ :=
  rankCost n k + 4*k^2*(15*n^2+14*n+8)

private theorem count_eq (n k : ℕ) :
    rankCost n k + Fintype.card (Output k) * bitCost n = totalCost n k := by
  simp [Fintype.card_prod, bitCost, diagonalCost, totalCost]
  ring

theorem cmp_query_sized (n k : ℕ) :
    Cmp (Input n) (Output k) (rankCost n k + 4*k^2*(15*n^2+14*n+8)) formula := by
  have gates := Cmp.comp (prepareCmp n k) (Cmp.ofBits (fun p : Output k => eachCmp (n := n) p))
  change Cmp (Input n) (Output k) (rankCost n k + Fintype.card (Output k) * bitCost n) _ at gates
  rw [count_eq] at gates
  exact Cmp.congr gates preparation_correct

private theorem total_le (n k : ℕ) : totalCost n k ≤ (n+k+3)^6 := by
  let m := n+k
  have hn : n ≤ m := by omega
  have hk : k ≤ m := by omega
  calc
    _ ≤ totalCost m m := by
      unfold totalCost rankCost
      gcongr
    _ ≤ totalCost m m + (m^6+18*m^5+75*m^4+484*m^3+1172*m^2+1446*m+723) :=
      Nat.le_add_right _ _
    _ = (n+k+3)^6 := by
      change _ = (m+3)^6
      unfold totalCost rankCost
      ring

theorem cmp_query : ∃ K, ∀ n k, Cmp (Input n) (Output k) ((n+k+3)^K) formula :=
  ⟨6, fun n k => Cmp.mono (cmp_query_sized n k) (total_le n k)⟩

end PCX695.Query

namespace PCX695
open Finset L958
open Classical

def Region.clamp (f : Region l r) (v : Vtx l r) (b : Bool) : Color :=
  if f.act v && b then f.high v else f.low v

def ordinal {l r : ℕ} : Vtx l r ≃ Fin (l+r) := finSumFinEquiv

def population (f : Region l r) (i : Fin (l+r)) := f.act (ordinal.symm i)
def Region.pop (f : Region l r) := (univ.filter fun v => f.act v=true).card
def Region.separate (f : Region l r) := ∀ v,f.act v=true → f.low v ≠ f.high v
lemma population_size (f : Region l r) :
    (univ.filter (fun v => population f v=true)).card = f.pop := by
  apply card_bij (fun i _ => ordinal.symm i)
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  · exact fun _ _ _ _ h => ordinal.symm.injective h
  · intro v hv
    refine ⟨ordinal v,mem_filter.mpr ⟨mem_univ _,?_⟩,ordinal.symm_apply_apply _⟩
    simpa [population] using (mem_filter.mp hv).2

lemma frame_bound (g : Instance l r) (valid : Valid g.E d D) (P Q : Mask) (m : Mode)
    (hm : Mode.matches P Q m) (j : m.Tag l r) (on : (modeRegion g m j).enabled) :
    (modeRegion g m j).pop ≤ 2*max D d ∧ (modeRegion g m j).separate := by
  cases m with
  | one a b s =>
    obtain ⟨_,as',bs,_,_⟩ := hm
    exact ⟨single_cap valid (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2,fun v _ => by cases v with | inl i => exact as' | inr i => exact bs⟩
  | left a b c =>
    obtain ⟨_,ac,bc,_,_⟩ := hm
    refine ⟨double_cap valid on.1 on.2,?_⟩
    intro v hv
    cases v with
    | inl i => contradiction
    | inr t =>
      change c ≠ if _ then a else b
      split <;> first | exact Ne.symm ac | exact Ne.symm bc
  | right a b c =>
    obtain ⟨_,ac,bc,_,_⟩ := hm
    have hv : Valid (flipI g).E D d := ⟨valid.2,valid.1⟩
    let q := doubleRegion (flipI g) a b c j
    have sz : (flipRegion q).pop = q.pop := by
      apply card_bij (fun i _ => i.swap)
      · intro i hi
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
      · exact fun _ _ _ _ he => by simpa using congrArg Sum.swap he
      · intro v vv
        refine ⟨v.swap,mem_filter.mpr ⟨mem_univ _,?_⟩,by simp⟩
        change q.act v.swap.swap=true
        simpa using (mem_filter.mp vv).2
    refine ⟨sz ▸ ?_,?_⟩
    · change (univ.filter fun v => doubleAct (flipI g).E (forcedX (flipI g).E a b j) a b v=true).card ≤ _
      simpa only [Nat.max_comm] using (double_cap hv on.1 on.2)
    · intro v hh
      cases v with
      | inr i => contradiction
      | inl t =>
        change c ≠ if _ then a else b
        split <;> first | exact Ne.symm ac | exact Ne.symm bc

def matrix (g : Instance l r) : Vtx l r → Vtx l r → Bool :=
  fun v => match v with
  | .inl i => Sum.elim (g.A i) (g.E i)
  | .inr j => Sum.elim (fun _ => false) (g.H j)

def shore (A B : Mask) : Vtx l r → Mask := Sum.elim (fun _ => A) (fun _ => B)

noncomputable def permission (g : Instance l r) (f : Region l r) (A B : Mask)
    (v : Vtx l r) (c : Color) := decide (Sum.elim g.U g.V v c=true ∧ f.pin v c ∧ c∈shore A B v)

noncomputable def feed (g : Instance l r) (f : Region l r) (A B : Mask) : Query.Input (l+r) → Bool
  | .inl i => population f i
  | .inr (.inl (i,a,c)) => decide (f.clamp (ordinal.symm i) a = c)
  | .inr (.inr (.inl (i,c))) => permission g f A B (ordinal.symm i) c
  | .inr (.inr (.inr (i,j))) => matrix g (ordinal.symm i) (ordinal.symm j)

noncomputable def rankedFrame (f : Region l r) (hk : 0<k) (hpop : f.pop ≤ k) (hd : f.separate) : Query.Frame (Fin (l+r)) k where
  active := univ.filter fun i => population f i=true
  index := compactSlot (population f) hk (by rwa [population_size])
  paint i a := f.clamp (ordinal.symm i) a
  injective := by
    intro i hi j hj e
    exact compactSlot_inj _ hk _ (mem_filter.mp hi).2 (mem_filter.mp hj).2 e
  distinct := by
    intro i hi
    have ha := (mem_filter.mp hi).2
    change f.act (ordinal.symm i)=true at ha
    simpa [Region.clamp,ha] using hd _ ha
  fixed := by
    intro i hi
    have ha : ¬ population f i=true := fun e => hi (mem_filter.mpr ⟨mem_univ _,e⟩)
    change ¬f.act (ordinal.symm i)=true at ha
    simp [Region.clamp,ha]

theorem formula_agrees (g : Instance l r) (f : Region l r) (A B : Mask)
    (hk : 0<k) (hpop : f.pop≤k) (hd : f.separate) (i : Fin k) (a : Bool) (j : Fin k) (b : Bool) :
    Query.formula (feed g f A B) ((i,a),(j,b)) =
      Query.forbidden (rankedFrame f hk hpop hd) (fun v => permission g f A B (ordinal.symm v))
        (fun u v => matrix g (ordinal.symm u) (ordinal.symm v)) i a j b := by
  classical
  have slots (v : Fin (l+r)) (t : Fin k) : Query.slot (feed g f A B) v t ↔
      (rankedFrame f hk hpop hd).index v = t := by
    change slotEquals (population f) (v,t)=true ↔ _
    rw [slotEquals_spec (population f) hk (by rwa [population_size]),decide_eq_true_eq]
    rfl
  simp only [Query.formula,Query.forbidden]
  congr 1
  simp only [slots, Query.act, Query.hit, Query.edge, Query.permit, feed,rankedFrame,mem_filter,mem_univ,
    true_and,decide_eq_true_eq,exists_eq_left',exists_and_left]
  aesop

end PCX695

namespace PCX695
open Finset L958
open Classical

noncomputable def maskedBelow (g : Instance l r) (f : Region l r) (A B : Mask) :=
  (pool g f).filter fun p => support p.1 ⊆ A ∧ support p.2 ⊆ B

def numbered (p : Coloring l r) (i : Fin (l+r)) := pack p (ordinal.symm i)

lemma numbered_inj : Function.Injective (numbered (l:=l) (r:=r)) := by
  intro p q e
  have h (v : Vtx l r) : pack p v=pack q v := by
    simpa [numbered] using congrFun e (ordinal v)
  exact Prod.ext (funext (fun i => h (.inl i))) (funext (fun j => h (.inr j)))

lemma numbered_surj : Function.Surjective (numbered (l:=l) (r:=r)) := by
  intro x
  refine ⟨unpack (fun v => x (ordinal v)),?_⟩
  funext i
  let v : Vtx l r := ordinal.symm i
  have eh : ordinal v=i := ordinal.apply_symm_apply i
  rw [←eh]; unfold numbered
  rw [ordinal.symm_apply_apply]
  cases v <;> rfl

lemma mem_shore (p : Coloring l r) (A B : Mask) :
    (∀v,pack p v ∈ shore A B v) ↔ support p.1 ⊆ A ∧ support p.2 ⊆ B := by
  constructor
  · intro h
    constructor
    · rintro c hc
      obtain ⟨i,_,rfl⟩ := mem_image.mp hc
      exact h (.inl i)
    · rintro c hc
      obtain ⟨j,_,rfl⟩ := mem_image.mp hc
      exact h (.inr j)
  · rintro ⟨a,b⟩ (i|j)
    · exact a (mem_image_of_mem _ (mem_univ i))
    · exact b (mem_image_of_mem _ (mem_univ j))

lemma palette_mem (f : Region l r) (hk : 0<k) (bd : f.pop≤k) (dis : f.separate) (p : Coloring l r) :
    Query.inPalette (rankedFrame f hk bd dis) (numbered p) ↔ inBank f.act f.low f.high (pack p) := by
  have e (i : Fin (l+r)) :
      ((numbered p i = (rankedFrame f hk bd dis).paint i false) ∨
       (i∈(rankedFrame f hk bd dis).active ∧ numbered p i=(rankedFrame f hk bd dis).paint i true)) ↔
      pack p (ordinal.symm i)=f.low (ordinal.symm i) ∨
      (f.act (ordinal.symm i)=true ∧ pack p (ordinal.symm i)=f.high (ordinal.symm i)) := by
    have live : i∈(rankedFrame f hk bd dis).active ↔ f.act (ordinal.symm i)=true := by
      exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩
    rw [live]
    by_cases h : f.act (ordinal.symm i)=true <;> simp [rankedFrame,numbered,Region.clamp,h]
  constructor
  · intro h v
    simpa using (e _).mp (h (ordinal v))
  · exact fun h i => (e i).mpr (h _)

lemma allowed_mem (g : Instance l r) (f : Region l r) (A B : Mask) (p : Coloring l r) :
    Query.Allowed (fun v => permission g f A B (ordinal.symm v)) (fun u v => matrix g (ordinal.symm u) (ordinal.symm v)) (numbered p) ↔
    physical g p ∧ (∀v, f.pin v (pack p v)) ∧ support p.1 ⊆ A ∧ support p.2 ⊆ B := by
  rw [←mem_shore]
  have allowed (v : Vtx l r) : permission g f A B v (pack p v)=true ↔
      Sum.elim g.U g.V v (pack p v)=true ∧ f.pin v (pack p v) ∧ pack p v ∈ shore A B v :=
    decide_eq_true_iff
  constructor
  · rintro ⟨u,e⟩
    have hh (v) := (allowed v).mp (by simpa [numbered] using u (ordinal v))
    have eg (v w : Vtx l r) : matrix g v w=true → pack p v≠pack p w := by
      simpa [numbered] using e (ordinal v) (ordinal w)
    exact ⟨packed_iff.mp ⟨fun v => (hh v).1,eg⟩,fun v => (hh v).2.1,fun v => (hh v).2.2⟩
  · rintro ⟨ph,pin,mask⟩
    obtain ⟨u,e⟩ := packed_iff.mpr ph
    exact ⟨fun v => (allowed _).mpr ⟨u _,pin _,mask _⟩,fun v w => e _ _⟩

theorem frame_count (g : Instance l r) (f : Region l r) (A B : Mask) (hk : 0<k) (bd : f.pop≤k)
    (dis : f.separate) (en : f.enabled) :
    (univ.filter fun z : Fin k → Bool => ∀i j, Query.formula (feed g f A B) ((i,z i),(j,z j))=false).card =
    (maskedBelow g f A B).card := by
  classical
  have eqF := formula_agrees g f A B hk bd dis
  simp_rw [eqF]
  rw [Query.compact_count]
  symm
  apply card_bij (fun p _ => numbered p)
  · intro p hp
    obtain ⟨hpool,masks⟩ := mem_filter.mp hp
    obtain ⟨_,ph,_,bank,pin⟩ := mem_filter.mp hpool
    exact mem_filter.mpr ⟨mem_univ _,(palette_mem f hk bd dis p).mpr bank,
      (allowed_mem g f A B p).mpr ⟨ph,pin,masks⟩⟩
  · exact fun _ _ _ _ eq => numbered_inj eq
  · intro x hx
    obtain ⟨p,rfl⟩ := numbered_surj x
    obtain ⟨_,pa,ok⟩ := mem_filter.mp hx
    obtain ⟨ph,pin,masks⟩ := (allowed_mem g f A B p).mp ok
    exact ⟨p,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ph,en,(palette_mem f hk bd dis p).mp pa,pin⟩,masks⟩,rfl⟩

end PCX695

namespace PCX695
open Finset
open Classical

abbrev MixTag (l r : ℕ) := Σ pq : Mask × Mask, ((mode pq.1 pq.2).Tag l r × (Mask × Mask))

noncomputable def tagRegion (g : Instance l r) (t : MixTag l r) :=
  modeRegion g (mode t.1.1 t.1.2) t.2.1

def coefficient (t : MixTag l r) : ℤ := weight t.1.1 t.2.2.1 * weight t.1.2 t.2.2.2

def enabled (g : Instance l r) (k : ℕ) (t : MixTag l r) :=
  good t.1.1 t.1.2 ∧ 0<k ∧ coefficient t ≠ 0 ∧ (tagRegion g t).enabled

noncomputable def queryNat (g : Instance l r) (k : ℕ) (t : MixTag l r) :=
  (univ.filter (fun z : Fin k → Bool => ∀i j, Query.formula
    (feed g (tagRegion g t) t.2.2.1 t.2.2.2) ((i,z i),(j,z j))=false)).card

theorem coefficient_small (t : MixTag l r) : coefficient t = -1 ∨ coefficient t = 0 ∨ coefficient t = 1 := by
  have small : ∀p q : Mask, weight p q = -1 ∨ weight p q = 0 ∨ weight p q = 1 := by decide +kernel
  unfold coefficient
  rcases small t.1.1 t.2.2.1 with h|h|h <;> rw [h] <;>
    rcases small t.1.2 t.2.2.2 with h'|h'|h' <;> simp [h']

lemma zero_mixed (g : Instance l r) (hl : 0<l) (hr : 0<r) (v : Valid g.E 0 0) : mixed g = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨ph,gl,gr,_⟩ := (mixed_iff g hl hr p).mp hp
  rcases disjoint_mono hl hr (fun i j => ph.1 i j (zero_dense v i j)) with h|h
  · have := (mono_iff_small _ hl).mp h; omega
  · have := (mono_iff_small _ hr).mp h; omega

theorem mixed_integer (g : Instance l r) (hl : 0<l) (hr : 0<r) (valid : Valid g.E d D)
    (hl' : 2*D≤l) (hr' : 2*d≤r) : let k := 2*max D d
    ((mixed g).card : ℤ) = ∑ t : MixTag l r, if enabled g k t then
      coefficient t * (queryNat g k t : ℤ) else 0 := by
  classical
  dsimp only
  by_cases hk : 0 < 2*max D d
  · rw [mixed_card g hl hr]
    simp only [Nat.cast_sum, Fintype.sum_sigma, Fintype.sum_prod_type]
    apply sum_congr rfl; intro P _
    apply sum_congr rfl; intro Q _
    by_cases h : good P Q
    · simp only [h,↓reduceIte]
      rw [mode_count g valid hl hr hl' hr' P Q (mode P Q) (mode_spec h)]
      simp only [Nat.cast_sum]
      apply sum_congr rfl; intro j _
      rw [show ((masked (pool g (modeRegion g (mode P Q) j)) P Q).card : ℤ) =
        ∑ A : Mask, ∑ B : Mask, weight P A * weight Q B *
        ((maskedBelow g (modeRegion g (mode P Q) j) A B).card : ℤ) from exact_masks _ _ _ _ _]
      apply sum_congr rfl; intro A _
      apply sum_congr rfl; intro B _
      let t : MixTag l r := ⟨(P,Q),j,(A,B)⟩
      change coefficient t * ((maskedBelow g (tagRegion g t) A B).card : ℤ) =
        if enabled g _ t then coefficient t * (_ : ℤ) else 0
      by_cases zero : coefficient t=0
      · simp [enabled,zero]
      by_cases on : (tagRegion g t).enabled
      · have en : enabled g (2*max D d) t := ⟨h,hk,zero,on⟩
        obtain ⟨bd,ds⟩ := frame_bound g valid P Q (mode P Q) (mode_spec h) j on
        have e := frame_count g (tagRegion g t) A B hk bd ds on
        simp only [en,↓reduceIte]
        rw [←e]
        rfl
      · have en : ¬ enabled g (2*max D d) t := fun w => on w.2.2.2
        have no : maskedBelow g (tagRegion g t) A B = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro p hp
          exact on (mem_filter.mp (mem_filter.mp hp).1).2.2.1
        simp [en,no]
    · have em (j : (mode P Q).Tag l r) (A B : Mask) :
          ¬enabled g (2*max D d) (⟨(P,Q),j,(A,B)⟩ : MixTag l r) := fun x => h x.1
      simp [h,em]
  · have d0 : d=0 := by omega
    have D0 : D=0 := by omega
    subst d; subst D
    rw [zero_mixed g hl hr valid]
    simp [enabled]

theorem tag_card (l r : ℕ) : Fintype.card (MixTag l r) ≤ 4096*(l+1)*(r+1) := by
  classical
  have htag (m : Mode) : Fintype.card (m.Tag l r) ≤ (l+1)*(r+1) := by
    rw [show Fintype.card (m.Tag l r) = m.arity l r from Fintype.card_fin _]
    cases m <;> dsimp [Mode.arity] <;> nlinarith
  have cm : Fintype.card Mask=8 := by decide
  change Fintype.card (Sigma _) ≤ _
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _pq : Mask×Mask, ((l+1)*(r+1))*(8*8) := by
      apply sum_le_sum; intro pq _
      simp only [Fintype.card_prod,cm]
      exact Nat.mul_le_mul_right _ (htag _)
    _ = _ := by simp [cm]; ring

end PCX695

namespace PCX695
open Finset
open Classical

def unraw (x : Raw l r → Bool) : Instance l r :=
  ⟨fun i j => x (.inl (i,j)),fun i j => x (.inr (.inl (i,j))),
   fun i j => x (.inr (.inr (.inl (i,j)))),fun i c => x (.inr (.inr (.inr (.inl (i,c))))),
   fun j c => x (.inr (.inr (.inr (.inr (j,c)))))⟩

@[simp] theorem unraw_raw (g : Instance l r) : unraw (raw g.E g.A g.H g.U g.V) = g := rfl

abbrev MonoTag := (Color ⊕ Color) ⊕ (Color × Color)

noncomputable def monoLeftValue (g : Instance l r) (a : Color) :=
  if leftOK g a then (Binary.solutions g.H (fun j b => g.V j (other a b))).card else 0

noncomputable def monoTerm (g : Instance l r) : MonoTag → ℕ
  | .inl (.inl a) => monoLeftValue g a
  | .inl (.inr a) => monoLeftValue (flipI g) a
  | .inr p => if p ∈ constPairs g then 1 else 0

noncomputable def monoAnswer (d D : ℕ) (x : Raw l r → Bool) : Unit ⊕ (MonoTag × Fin w) → Bool :=
  Sum.elim (fun _ => decide (Valid (unraw x).E d D)) (fun p => (monoTerm (unraw x) p.1).testBit p.2.val)

namespace MonoCircuit
open L958
open Binary.Compile (Term termAll termVar termConst)

def flipPin : Raw r l → Raw l r
  | .inl (j,i) => .inl (i,j)
  | .inr (.inl p) => .inr (.inr (.inl p))
  | .inr (.inr (.inl p)) => .inr (.inl p)
  | .inr (.inr (.inr (.inl p))) => .inr (.inr (.inr (.inr p)))
  | .inr (.inr (.inr (.inr p))) => .inr (.inr (.inr (.inl p)))

@[simp] theorem unraw_flip (x : Raw l r → Bool) : unraw (fun p => x (flipPin p)) = flipI (unraw x) := rfl

def sameQ (G : Fin n → Fin n → ι) (L : Fin n → ι) :=
  (termAll fun i => termAll fun j => (termVar (G i j)).neg).conj (termAll fun i => termVar (L i))

def leftQ (l r : ℕ) (a : Color) := sameQ (ι := Raw l r) (n := l) (fun i j => .inr (.inl (i,j)))
  (fun i => .inr (.inr (.inr (.inl (i,a)))))

def rightQ (l r : ℕ) (b : Color) := sameQ (ι := Raw l r) (n := r) (fun i j => .inr (.inr (.inl (i,j))))
  (fun j => .inr (.inr (.inr (.inr (j,b)))))

def overlapQ (l r : ℕ) (a b : Color) := ((leftQ l r a).conj (rightQ l r b)).conj
  (termAll fun i : Fin l => termAll fun j : Fin r =>
   (termVar (ι := Raw l r) (.inl (i,j))).neg.disj (termConst _ (decide (a ≠ b))))

private theorem all_true (q : Fin n → Term ι s) (x : ι → Bool) :
    (termAll q).bit x = true ↔ ∀ i, (q i).bit x = true :=
  @decide_eq_true_iff (∀ i, (q i).bit x = true) Fintype.decidableForallFintype

private theorem same_true (G : Fin n → Fin n → ι) (L : Fin n → ι) (x : ι → Bool) :
    (sameQ G L).bit x = true ↔ (∀ i j, x (G i j) = false) ∧ ∀ i, x (L i) = true := by
  change ((termAll fun i => termAll fun j => (termVar (G i j)).neg).bit x &&
    (termAll fun i => termVar (L i)).bit x) = true ↔ _
  simp only [Bool.and_eq_true,all_true,Term.neg,termVar,Bool.not_eq_true']

@[simp] theorem left_eval (x : Raw l r → Bool) (a : Color) :
    (leftQ l r a).bit x = decide (leftOK (unraw x) a) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  apply same_true

@[simp] theorem right_eval (x : Raw l r → Bool) (a : Color) :
    (rightQ l r a).bit x = decide (leftOK (flipI (unraw x)) a) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  apply same_true

@[simp] theorem overlap_eval (x : Raw l r → Bool) (a b : Color) :
    (overlapQ l r a b).bit x = decide ((a,b) ∈ constPairs (unraw x)) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  simp only [overlapQ,Term.conj,Bool.and_eq_true,all_true,Term.disj,Term.neg,termVar,termConst,
    Bool.or_eq_true,Bool.not_eq_true',left_eval,right_eval,decide_eq_true_eq]
  simp [constPairs, Feasible, mono_not_surj, Cross,SameOK,ListOK,imp_iff_not_or,leftOK,flipI,unraw]
  tauto

end MonoCircuit
end PCX695

namespace PCX695.MonoCircuit
open Finset L958
open Classical

private def scanCost (n : ℕ) := n*1 + (n+1)*((n+1)*6) + ((n+1)*3+1)

theorem missingBound (n d : ℕ) : Cb (Fin n) (scanCost n)
    (fun x => decide ((univ.filter fun i => x i = false).card ≤ d)) := by
  have inv := Cmp.ofBits (ι := Fin n) (κ := Fin n) (F := fun x i => !x i)
    (fun i => (Cb.var i).not)
  simp only [Fintype.card_fin] at inv
  have accept := Cb.bigOr (ι := Fin (n+1) × Fin (n+1)) (I := Fin (n+1))
    (fun j => (Cb.const (decide (j.val ≤ d))).and (Cb.var (Fin.last n,j)))
  simp only [Fintype.card_fin] at accept
  apply Cb.congr ((inv.comp (cmp_counter n n)).comp accept)
  intro x
  let s := (univ.filter fun i => x i = false).card
  have hs : cnt (fun i => !x i) n = s := by
    rw [cnt_full]
    apply congrArg Finset.card
    ext i
    simp
  have hb : s < n+1 := by
    have h := Finset.card_le_univ (univ.filter fun i => x i = false)
    simpa [s] using Nat.lt_succ_of_le h
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,Bool.and_eq_true,Fin.val_last,hs]
  constructor
  · rintro ⟨j,h,rfl'⟩
    change s ≤ d
    omega
  · intro h
    exact ⟨⟨s,hb⟩,h,rfl⟩

def validCost (l r : ℕ) := (l*(scanCost r+1)+1) + (r*(scanCost l+1)+1) + 1

theorem validityCmp (l r d D : ℕ) : Cb (Raw l r) (validCost l r)
    (fun x => decide (Valid (unraw x).E d D)) := by
  have row (i : Fin l) : Cb (Raw l r) (scanCost r) (fun x => decide ((Row (unraw x).E i).card ≤ d)) :=
    Cmp.sel (fun j : Fin r => (Sum.inl (i,j) : Raw l r)) (missingBound r d)
  have col (j : Fin r) : Cb (Raw l r) (scanCost l) (fun x => decide ((Col (unraw x).E j).card ≤ D)) :=
    Cmp.sel (fun i : Fin l => (Sum.inl (i,j) : Raw l r)) (missingBound l D)
  have a := Cb.bigAnd row
  have b := Cb.bigAnd col
  simp only [Fintype.card_fin] at a b
  apply (a.and b).congr
  intro x
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  rfl

theorem validCost_bound (l r w : ℕ) : validCost l r ≤ (l+r+w+3)^6 := by
  have m : validCost l r ≤ validCost (l+r+w) (l+r+w) := by
    unfold validCost scanCost
    gcongr <;> omega
  apply m.trans
  generalize l+r+w = z
  unfold validCost scanCost
  ring_nf
  omega

end PCX695.MonoCircuit

namespace PCX695.MonoCircuit
open Finset L958
open Binary.Compile (Term)
open Classical

private def termSize (_ : Term ι s) := s
private def guardCost (l r : ℕ) := termSize (leftQ l r 0)
private def pairCost (l r : ℕ) := termSize (overlapQ l r 0 0)
private def extra (l r w : ℕ) := guardCost l r + pairCost l r + 2*w

private theorem extra_bound (l r w : ℕ) : extra l r w ≤ (l+r+w+3)^6 := by
  have mono : extra l r w ≤ extra (l+r+w) (l+r+w) (l+r+w) := by
    unfold extra guardCost pairCost termSize
    gcongr <;> omega
  apply mono.trans
  generalize l+r+w = z
  unfold extra guardCost pairCost termSize
  ring_nf
  omega

private theorem maskWith {F : (ι → Bool) → Fin w → Bool} {g : (ι → Bool) → Bool}
    (guard : Cb ι a g) (bits : Cmp ι (Fin w) b F) :
    Cmp ι (Fin w) (a+b+w) (fun x t => g x && F x t) := by
  have gates := Cmp.ofBits (F := fun (v : Unit ⊕ Fin w → Bool) (t : Fin w) => v (.inl ()) && v (.inr t))
    (fun t => (Cb.var (Sum.inl () : Unit ⊕ Fin w)).and (Cb.var (Sum.inr t)))
  simp only [Fintype.card_fin] at gates
  change Cmp _ _ (w*1) _ at gates
  rw [Nat.mul_one] at gates
  exact (Cmp.pair guard bits).comp gates

private def binaryPin (l r : ℕ) (a : Color) : Binary.Compile.Raw r → Raw l r
  | .inl p => .inr (.inr (.inl p))
  | .inr (j,b) => .inr (.inr (.inr (.inr (j,other a b))))

private theorem leftStage (l r w k : ℕ) (a : Color)
    (hb : Cmp (Binary.Compile.Raw r) (Fin w) ((r+w+2)^k)
      (fun h t => (Binary.solutions (fun i j => h (.inl (i,j))) (fun i b => h (.inr (i,b)))).card.testBit t.val)) :
    Cmp (Raw l r) (Fin w) ((l+r+w+3)^k+(l+r+w+3)^6) (fun x t => (monoLeftValue (unraw x) a).testBit t.val) := by
  have q := maskWith (leftQ l r a).ok (Cmp.sel (binaryPin l r a) hb)
  apply (q.mono ?_).congr
  · intro x t
    change ((leftQ l r a).bit x && (Binary.solutions (unraw x).H (fun j b => (unraw x).V j (other a b))).card.testBit t.val) = _
    rw [left_eval]
    by_cases ok : leftOK (unraw x) a <;> simp [monoLeftValue,ok]
  · change guardCost l r + (r+w+2)^k + w ≤ _
    have h₁ := extra_bound l r w
    unfold extra at h₁
    have h₂ : (r+w+2)^k ≤ (l+r+w+3)^k := Nat.pow_le_pow_left (by omega) k
    omega

private theorem pairStage (l r w k : ℕ) (a b : Color) :
    Cmp (Raw l r) (Fin w) ((l+r+w+3)^k+(l+r+w+3)^6)
      (fun x t => (monoTerm (unraw x) (.inr (a,b))).testBit t.val) := by
  have bits := Cmp.ofBits (F := fun (v : Unit → Bool) (t : Fin w) => v () && decide (t.val=0))
    (fun t => (Cb.var ()).and (Cb.const (decide (t.val=0))))
  simp only [Fintype.card_fin] at bits
  have q := Cmp.comp (overlapQ l r a b).ok bits
  apply (q.mono ?_).congr
  · intro x t
    change ((overlapQ l r a b).bit x && decide (t.val=0)) = _
    rw [overlap_eval]
    by_cases ok : (a,b) ∈ constPairs (unraw x)
    · apply Bool.eq_iff_iff.mpr
      simp [monoTerm,ok,Nat.testBit_one_eq_true_iff_self_eq_zero]
    · simp [monoTerm,ok]
  · change pairCost l r + w*2 ≤ _
    have h := extra_bound l r w
    unfold extra at h
    omega

theorem tagStage (k : ℕ) (hb : ∀ n w, Cmp (Binary.Compile.Raw n) (Fin w) ((n+w+2)^k)
    (fun h t => (Binary.solutions (fun i j => h (.inl (i,j))) (fun i b => h (.inr (i,b)))).card.testBit t.val))
    (l r w : ℕ) (tag : MonoTag) : Cmp (Raw l r) (Fin w) ((l+r+w+3)^k+(l+r+w+3)^6)
      (fun x t => (monoTerm (unraw x) tag).testBit t.val) := by
  rcases tag with (a|a)|⟨a,b⟩
  · exact leftStage l r w k a (hb r w)
  · simpa only [unraw_flip,monoTerm,Nat.add_comm r l] using
      Cmp.sel (flipPin (l := l) (r := r)) (leftStage r l w k a (hb l w))
  · exact pairStage l r w k a b

end PCX695.MonoCircuit

namespace PCX695
open L958
open Classical

private theorem monoSize (l r w k : ℕ) :
    (l+r+w+3)^6 + 15*((l+r+w+3)^k + (l+r+w+3)^6) ≤ (l+r+w+3)^(k+10) := by
  let m := l+r+w+3
  have base : 3 ≤ m := by dsimp [m]; omega
  have ha : m^6 ≤ m^(k+6) := Nat.pow_le_pow_right (by omega) (by omega)
  have hb : m^k ≤ m^(k+6) := Nat.pow_le_pow_right (by omega) (by omega)
  have factor : 31 ≤ m^4 := by
    calc 31 ≤ 3^4 := by decide
         _ ≤ m^4 := Nat.pow_le_pow_left base 4
  calc
    _ ≤ 31*m^(k+6) := by change m^6 + 15*(m^k+m^6) ≤ _; omega
    _ ≤ m^4*m^(k+6) := Nat.mul_le_mul_right _ factor
    _ = _ := by rw [←pow_add, show 4+(k+6) = k+10 by omega]

theorem cmp_monochrome : ∃ K, ∀ l r w d D,
    Cmp (Raw l r) (Unit ⊕ (MonoTag × Fin w)) ((l+r+w+3)^K) (monoAnswer d D) := by
  obtain ⟨k,h⟩ := Binary.cmp_solutions
  refine ⟨k+10,fun l r w d D => ?_⟩
  have tags := Cmp.piU (MonoCircuit.tagStage k h l r w)
  have hc : Fintype.card MonoTag = 15 := by decide
  rw [hc] at tags
  have valid := (MonoCircuit.validityCmp l r d D).mono (MonoCircuit.validCost_bound l r w)
  exact (Cmp.pair valid tags).mono (monoSize l r w k)

end PCX695

namespace PCX695
open Finset
open Classical

abbrev Tag (l r : ℕ) := MonoTag ⊕ MixTag l r

noncomputable def negative : Tag l r → Bool
  | .inl (.inl _) => false
  | .inl (.inr _) => true
  | .inr t => decide (coefficient t < 0)

noncomputable def onTerm (g : Instance l r) (k : ℕ) : Tag l r → Bool
  | .inl _ => true
  | .inr t => decide (enabled g k t)

noncomputable def amount (g : Instance l r) (k : ℕ) : Tag l r → ℕ := Sum.elim (monoTerm g) (queryNat g k)

theorem left_value (g : Instance l r) (valid : Valid g.E d D) (hl : 0<l) (hd : 2*D≤l) (a : Color) :
    monoLeftValue g a = (fixedLeft g a).card := (fixed_left_count g a valid hl hd).symm

theorem total_integer (g : Instance l r) (hl : 0<l) (hr : 0<r) (valid : Valid g.E d D)
    (hl' : 2*D≤l) (hr' : 2*d≤r) : let k := 2*max D d
    ((solutions g).card : ℤ) = ∑ t : Tag l r, if onTerm g k t then
      (if negative t then -(amount g k t : ℤ) else (amount g k t : ℤ)) else 0 := by
  classical
  dsimp only
  let M := monoLeft g ∪ monoRight g
  have sub : M ⊆ solutions g :=
    fun _ h => (mem_union.mp h).elim (fun h => (mem_filter.mp h).1) (fun h => (mem_filter.mp h).1)
  have card : (mixed g).card + M.card = (solutions g).card :=
    Finset.card_sdiff_add_card_eq_card sub
  have mono := mono_union_count g hl hr
  have clip : (∑ p : Color × Color, if p ∈ constPairs g then (1:ℤ) else 0) = (constPairs g).card := by
    rw [←Finset.sum_filter]
    simp
  rw [Fintype.sum_sum_type]
  have left : (∑ t : MonoTag, if onTerm g (2*max D d) (.inl t) then
      if negative (l:=l) (r:=r) (.inl t) then -(amount g (2*max D d) (.inl t) : ℤ) else (amount g (2*max D d) (.inl t) : ℤ)
      else 0) = (M.card : ℤ) := by
    have hv : Valid (flipI g).E D d := ⟨valid.2,valid.1⟩
    simp only [Fintype.sum_sum_type,onTerm,negative,amount,Sum.elim_inl,monoTerm,Bool.false_eq_true,↓reduceIte]
    simp_rw [left_value g valid hl hl',left_value (flipI g) hv hr hr']
    have aux : ((M.card : ℕ) : ℤ) + ((constPairs g).card : ℤ) =
        ∑ a, ((fixedLeft g a).card : ℤ) + ∑ a, ((fixedLeft (flipI g) a).card : ℤ) := by
      exact_mod_cast mono
    have overlap : (∑ p : Color × Color, -((if p ∈ constPairs g then 1 else 0 : ℕ) : ℤ)) =
        -((constPairs g).card : ℤ) := by
      rw [sum_neg_distrib,←clip]
      apply congrArg Neg.neg
      apply sum_congr rfl
      intro p _
      split <;> rfl
    rw [overlap]
    linarith
  rw [left]
  have mi := mixed_integer g hl hr valid hl' hr'
  dsimp only at mi
  have eq : (∑ t : MixTag l r, if onTerm g (2*max D d) (.inr t) then
      if negative (l:=l) (r:=r) (.inr t) then -(amount g (2*max D d) (.inr t) : ℤ) else (amount g (2*max D d) (.inr t) : ℤ)
      else 0) = ((mixed g).card : ℤ) := by
    rw [mi]
    apply sum_congr rfl; intro t _
    by_cases h : enabled g (2*max D d) t
    · have nz := h.2.2.1
      rcases coefficient_small t with neg|zero|pos
      · simp [onTerm,negative,amount,neg,h]
      · exact (nz zero).elim
      · simp [onTerm,negative,amount,pos,h]
    · simp [onTerm,h]
  rw [eq,←card,Nat.cast_add]
  abel

end PCX695

namespace PCX695.FeedCircuit

open L958
open Classical

private theorem colorCmp {ι : Type} {s : ℕ} {χ : (ι → Bool) → Bool}
    (h : Cb ι s χ) (a b c : Color) :
    Cb ι (s+1) (fun z => decide ((if χ z then a else b) = c)) := by
  by_cases ha : a = c <;> by_cases hb : b = c
  · apply (Cb.const true).mono (show 1 ≤ s+1 by omega) |>.congr
    intro z
    cases χ z <;> simp [ha,hb]
  · apply (h.mono (show s ≤ s+1 by omega)).congr
    intro z
    cases χ z <;> simp [ha,hb]
  · apply h.not.congr
    intro z
    cases χ z <;> simp [ha,hb]
  · apply (Cb.const false).mono (show 1 ≤ s+1 by omega) |>.congr
    intro z
    cases χ z <;> simp [ha,hb]

private theorem staticCmp {ι : Type} (p : Prop) : Cb ι 1 (fun _ => decide p) :=
  Cb.const (decide p)

private theorem forcedCmp {ι : Type} {g : (ι → Bool) → Instance l r}
    (wire : ∀ i j, Cb ι 0 (fun z => (g z).E i j)) (a b : Color) (j : Fin r)
    (i : Fin l) (c : Color) :
    Cb ι 1 (fun z => decide (forcedX (g z).E a b j i = c)) := by
  refine (colorCmp (wire i j) b a c).congr (fun z => ?_)
  cases h : (g z).E i j <;> simp [forcedX,h]

private theorem crossPermitCmp {ι : Type} {g : (ι → Bool) → Instance l r}
    (wire : ∀ i j, Cb ι 0 (fun z => (g z).E i j)) (a b : Color) (j t : Fin r)
    (c : Color) : Cb ι (3*l+2) (fun z => decide (permits (g z).E (forcedX (g z).E a b j) t c)) := by
  have bad := Cb.bigOr (fun i : Fin l => (forcedCmp wire a b j i c).and (wire i t))
  refine (bad.not.mono ?_).congr (fun z => ?_)
  · simp
    omega
  · apply Bool.eq_iff_iff.mpr
    rw [@decide_eq_true_eq (permits (g z).E (forcedX (g z).E a b j) t c)
      (Classical.propDecidable _)]
    simp [permits, Bool.and_eq_true, Bool.not_eq_true]

private theorem doubleEnableCmp {ι : Type} {g : (ι → Bool) → Instance l r}
    (wire : ∀ i j, Cb ι 0 (fun z => (g z).E i j)) (a b c : Color) (j : Fin r) :
    Cb ι (4*l+3) (fun z => decide (doubleRegion (g z) a b c j).enabled) := by
  have has (p : Color) := Cb.bigOr (fun i : Fin l => forcedCmp wire a b j i p)
  refine ((has a).and (has b)).mono ?_ |>.congr (fun z => ?_)
  · simp
    omega
  · apply Bool.eq_iff_iff.mpr
    rw [@decide_eq_true_eq ((doubleRegion (g z) a b c j).enabled) (Classical.propDecidable _)]
    simp [doubleRegion,Bool.and_eq_true]

private theorem doubleActCmp {ι : Type} {g : (ι → Bool) → Instance l r}
    (wire : ∀ i j, Cb ι 0 (fun z => (g z).E i j)) (a b c : Color) (j : Fin r)
    (v : Vtx l r) : Cb ι (6*l+5) (fun z => (doubleRegion (g z) a b c j).act v) := by
  rcases v with i|t
  · exact (Cb.const false).mono (by omega)
  · refine ((crossPermitCmp wire a b j t a).or (crossPermitCmp wire a b j t b)).mono ?_
      |>.congr (fun z => ?_)
    · omega
    · exact Bool.eq_iff_iff.mpr (by simp [doubleRegion,doubleAct,Bool.or_eq_true])

private theorem doubleLowCmp {ι : Type} {g : (ι → Bool) → Instance l r}
    (wire : ∀ i j, Cb ι 0 (fun z => (g z).E i j)) (a b c : Color) (j : Fin r)
    (v : Vtx l r) (p : Color) :
    Cb ι 1 (fun z => decide ((doubleRegion (g z) a b c j).low v = p)) := by
  rcases v with i|t
  · exact forcedCmp wire a b j i p
  · exact Cb.const (decide (c = p))

private theorem doubleHighCmp {ι : Type} {g : (ι → Bool) → Instance l r}
    (wire : ∀ i j, Cb ι 0 (fun z => (g z).E i j)) (a b c : Color) (j : Fin r)
    (v : Vtx l r) (p : Color) :
    Cb ι (3*l+3) (fun z => decide ((doubleRegion (g z) a b c j).high v = p)) := by
  rcases v with i|t
  · exact (forcedCmp wire a b j i p).mono (by omega)
  · refine (colorCmp (crossPermitCmp wire a b j t a) a b p).mono (by omega)
      |>.congr (fun z => ?_)
    by_cases h : permits (g z).E (forcedX (g z).E a b j) t a <;>
      simp [doubleRegion,doubleHigh,h]

private theorem feedBits {ι : Type} (g : (ι → Bool) → Instance l r)
    (f : (ι → Bool) → Region l r) (A B : Mask) (s : ℕ)
    (enable : Cb ι s (fun z => decide (f z).enabled))
    (act : ∀ v, Cb ι s (fun z => (f z).act v))
    (low : ∀ v c, Cb ι s (fun z => decide ((f z).low v = c)))
    (high : ∀ v c, Cb ι s (fun z => decide ((f z).high v = c)))
    (pin : Vtx l r → Color → Prop) (pin_eq : ∀ z v c, (f z).pin v c = pin v c)
    (lists : ∀ v c, Cb ι 0 (fun z => Sum.elim (g z).U (g z).V v c))
    (edges : ∀ v w, Cb ι 1 (fun z => matrix (g z) v w)) :
    Cmp ι (Unit ⊕ Query.Input (l+r))
      (Fintype.card (Unit ⊕ Query.Input (l+r)) * (3*s+6))
      (fun z => Sum.elim (fun _ => decide (f z).enabled) (feed (g z) (f z) A B)) := by
  apply Cmp.ofBits
  rintro (_ | i | ⟨i,a,c⟩ | ⟨i,c⟩ | ⟨i,j⟩)
  · exact enable.mono (by omega)
  · exact (act (ordinal.symm i)).mono (by omega)
  · let v : Vtx l r := ordinal.symm i
    have condition := (act v).and (Cb.const (ι := ι) a)
    refine (condition.mux (high v c) (low v c)).mono (by omega) |>.congr (fun z => ?_)
    change (if (f z).act v && a then decide ((f z).high v = c) else decide ((f z).low v = c)) =
      decide ((f z).clamp v a = c)
    cases h : ((f z).act v && a) <;> simp [Region.clamp,h]
  · let v : Vtx l r := ordinal.symm i
    refine ((lists v c).and (staticCmp (pin v c ∧ c ∈ shore A B v))).mono (by omega)
      |>.congr (fun z => ?_)
    exact Bool.eq_iff_iff.mpr (by simp [feed,permission,pin_eq,v,Bool.and_eq_true])
  · exact (edges (ordinal.symm i) (ordinal.symm j)).mono (by omega)

private theorem mixedBits {l r : ℕ} (m : Mode) (j : m.Tag l r) (A B : Mask) :
    Cmp (Raw l r) (Unit ⊕ Query.Input (l+r))
      (Fintype.card (Unit ⊕ Query.Input (l+r)) * (3*(6*(l+r)+5)+6))
      (fun z => let g := unraw z; let f := modeRegion g m j
        Sum.elim (fun _ => decide f.enabled) (feed g f A B)) := by
  have cross (i : Fin l) (j : Fin r) :
      Cb (Raw l r) 0 (fun z => (unraw z).E i j) := Cb.var (ι := Raw l r) (.inl (i,j))
  have lists (v : Vtx l r) (c : Color) :
      Cb (Raw l r) 0 (fun z => Sum.elim (unraw z).U (unraw z).V v c) := by
    rcases v with i|j
    · exact Cb.var (ι := Raw l r) (.inr (.inr (.inr (.inl (i,c)))))
    · exact Cb.var (ι := Raw l r) (.inr (.inr (.inr (.inr (j,c)))))
  have edges (v w : Vtx l r) : Cb (Raw l r) 1 (fun z => matrix (unraw z) v w) := by
    rcases v with i|i <;> rcases w with j|j
    · exact (Cb.var (ι := Raw l r) (.inr (.inl (i,j)))).mono (by decide)
    · exact (cross i j).mono (by decide)
    · exact Cb.const false
    · exact (Cb.var (ι := Raw l r) (.inr (.inr (.inl (i,j))))).mono (by decide)
  refine feedBits unraw (fun z => modeRegion (unraw z) m j) A B (6*(l+r)+5)
    ?_ ?_ ?_ ?_ (fun v c => (modeRegion (unraw (fun _ => false)) m j).pin v c)
    ?_ lists edges
  · cases m with
    | one a b s => exact (staticCmp True).mono (by omega)
    | left a b c => exact (doubleEnableCmp cross a b c j).mono (by omega)
    | right a b c =>
      exact (doubleEnableCmp (g := fun z => flipI (unraw z)) (fun i j => cross j i) a b c j).mono (by omega)
  · intro v
    cases m with
    | one a b s =>
      rcases v with i|t
      · exact (cross i (finProdFinEquiv.symm j).2).not.mono (by omega)
      · exact (cross (finProdFinEquiv.symm j).1 t).not.mono (by omega)
    | left a b c => exact (doubleActCmp cross a b c j v).mono (by omega)
    | right a b c =>
      exact (doubleActCmp (g := fun z => flipI (unraw z)) (fun i j => cross j i) a b c j v.swap).mono (by omega)
  · intro v p
    cases m with
    | one a b s =>
      exact (Cb.const (decide (lowL a b v = p))).mono (show 1 ≤ 6*(l+r)+5 by omega)
    | left a b c => exact (doubleLowCmp cross a b c j v p).mono (by omega)
    | right a b c =>
      exact (doubleLowCmp (g := fun z => flipI (unraw z)) (fun i j => cross j i) a b c j v.swap p).mono (by omega)
  · intro v p
    cases m with
    | one a b s => exact (Cb.const (decide (s = p))).mono (show 1 ≤ 6*(l+r)+5 by omega)
    | left a b c => exact (doubleHighCmp cross a b c j v p).mono (by omega)
    | right a b c =>
      exact (doubleHighCmp (g := fun z => flipI (unraw z)) (fun i j => cross j i) a b c j v.swap p).mono (by omega)
  · intro z v p
    cases m <;> cases v <;> rfl

private theorem mixedBound (n : ℕ) :
    Fintype.card (Unit ⊕ Query.Input n) * (3*(6*n+5)+6) ≤ (n+3)^5 := by
  simp [Fintype.card_sum,Fintype.card_prod]
  ring_nf
  omega

theorem cmp_feed :
    ∃ K, ∀ l r (m : Mode) (j : m.Tag l r) (A B : Mask),
      Cmp (Raw l r) (Unit ⊕ Query.Input (l+r)) ((l+r+3)^K)
        (fun z => let g := unraw z; let f := modeRegion g m j
          Sum.elim (fun _ => decide f.enabled) (feed g f A B)) :=
  ⟨5,fun l r m j A B => (mixedBits m j A B).mono (mixedBound (l+r))⟩

end PCX695.FeedCircuit

namespace PCX695.Pipeline
open PEqualNP.CircuitLowerBounds
open L958
open Finset

abbrev Ready (M T : Type) (w J : ℕ) :=
  (Unit ⊕ (M × Fin w)) ⊕ (T × (Unit ⊕ Fin J))
abbrev Returned (M T : Type) (w J k : ℕ) := Ready M T w J ⊕ (T × Fin (k+1))

def pick {M T : Type} {w J k : ℕ} :
    SignedSum.Input (M ⊕ T) w → (Returned M T w J k ⊕ Bool)
  | .inl _ => .inl (.inl (.inl (.inl ())))
  | .inr (.inl (.inl _)) => .inr true
  | .inr (.inl (.inr t)) => .inl (.inl (.inr (t,.inl ())))
  | .inr (.inr (.inl a,i)) => .inl (.inl (.inl (.inr (a,i))))
  | .inr (.inr (.inr t,i)) =>
      if h : i.val<k+1 then .inl (.inr (t,⟨i.val,h⟩)) else .inr false

theorem selectBits {V I : Type} [Fintype I] (p : I → V ⊕ Bool) :
    Cmp V I (Fintype.card I) (fun x i => (p i).elim x id) := by
  have each (i : I) : Cb V 1 (fun x => (p i).elim x id) := by
    cases h : p i with
    | inl v => exact (Cb.var v).mono (by decide)
    | inr b => exact Cb.const b
  simpa using Cmp.ofBits (F:=fun x i => (p i).elim x id) each

def valuation {I M T : Type} {w : ℕ} (good : (I→Bool)→Bool)
    (mono : (I→Bool)→M→ℕ) (en : (I→Bool)→T→Bool) (amt : (I→Bool)→T→ℕ)
    (u : I→Bool) : SignedSum.Input (M ⊕ T) w → Bool
  | .inl _ => good u
  | .inr (.inl (.inl _)) => true
  | .inr (.inl (.inr t)) => en u t
  | .inr (.inr (.inl a,i)) => (mono u a).testBit i.val
  | .inr (.inr (.inr t,i)) => (amt u t).testBit i.val

theorem wires {I M T : Type} [Fintype T] [Fintype M] {w k J : ℕ}
    (S : Circuit) (hs : Good J S.gates) (out : Fin (k+1) → Fin (J+S.size))
    (good : (I→Bool)→Bool) (mono : (I→Bool)→M→ℕ) (en : (I→Bool)→T→Bool)
    (amt : (I→Bool)→T→ℕ) (pins : (I→Bool)→T→Fin J→Bool)
    (monoCmp : Cmp I (Unit ⊕ (M×Fin w)) mcost (fun u => Sum.elim (fun _=>good u) (fun p=>(mono u p.1).testBit p.2.val)))
    (pcmp : ∀t, Cmp I (Unit ⊕ Fin J) pcost (fun u => Sum.elim (fun _=>en u t) (pins u t)))
    (oracle : ∀u t i,(S.wires (List.ofFn (pins u t))).getD (out i).val false=(amt u t).testBit i.val)
    (small : ∀u t,amt u t < 2^(k+1)) :
    Cmp I (SignedSum.Input (M ⊕ T) w)
      (mcost + Fintype.card T*pcost + Fintype.card T*S.size + Fintype.card (SignedSum.Input (M⊕T) w))
      (valuation good mono en amt) := by
  classical
  have pre := monoCmp.pair (Cmp.piU pcmp)
  let P := Ready M T w J
  let map (t : T) (i : Fin J) : P := .inr (t,.inr i)
  have many := Cmp.piU (fun t : T => Cmp.sel (map t) (Cmp.ofCircuit S hs out))
  have route := selectBits (pick (M:=M) (T:=T) (w:=w) (J:=J) (k:=k))
  have comp := pre.comp many.keep |>.comp route
  apply comp.congr
  intro u p
  rcases p with _|((_ | t) | ⟨a|t,i⟩)
  · rfl
  · rfl
  · rfl
  · rfl
  · by_cases h : i.val < k+1
    · simpa only [pick,h,↓reduceDIte,Sum.elim_inl,Sum.elim_inr,valuation,map] using (oracle u t ⟨i.val,h⟩)
    · have ge : k+1 ≤ i.val := by omega
      have hp : (2:ℕ)^(k+1) ≤ 2^i.val := Nat.pow_le_pow_right (by decide) ge
      have lt := (small u t).trans_le hp
      simpa only [pick,h,↓reduceDIte,Sum.elim_inr,id_eq,valuation] using (Nat.testBit_lt_two_pow lt).symm

lemma bits_as_word (w n : ℕ) : bv (fun i : Fin w => n.testBit i.val) = (n : BitVec w) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change (BitVec.ofFnLE _).getLsbD i = (BitVec.ofNat w n).getLsbD i
  rw [BitVec.getLsbD_ofNat]
  simp [hi]

theorem signed_bits {T : Type} [Fintype T] {w : ℕ} (valid : Bool) (count : ℕ)
    (neg enable : T → Bool) (val : T → ℕ)
    (h : valid=true → (count:ℤ) = ∑ t : T, if enable t then if neg t then -(val t : ℤ) else (val t : ℤ) else 0)
    (i : Fin w) :
    ((if valid then ∑ t : T, if enable t then
      (if neg t then -bv (fun j : Fin w => (val t).testBit j.val)
       else bv (fun j : Fin w => (val t).testBit j.val)) else 0
      else 0) : BitVec w).getLsbD i.val = (if valid then count else 0).testBit i.val := by
  cases valid with
  | false => simp
  | true =>
    have ident : (count : BitVec w) = ∑ t : T, if enable t then
        (if neg t then -(val t : BitVec w) else (val t : BitVec w)) else 0 := by
      have eq := congrArg (fun z : ℤ => (z : BitVec w)) (h rfl)
      push_cast at eq
      simpa only [Int.cast_ite,Int.cast_neg,Int.cast_natCast,Int.cast_zero] using eq
    simp only [↓reduceIte,bits_as_word,←ident]
    change (BitVec.ofNat w count).getLsbD i.val = _
    rw [BitVec.getLsbD_ofNat]
    simp [i.isLt]

end PCX695.Pipeline

namespace PCX695

def prepCost (l r k f e : ℕ) :=
  (l+r+3)^f + (l+r+k+3)^e + (4*k*k+3)

theorem price (hm hf hq : ℕ) :
    ∃ K : ℕ, 0<K ∧ ∀ l r k q w s B : ℕ,
    k≤l+r → w=2*(l+r)+1 → q≤4096*(l+1)*(r+1) → s≤B →
    ((l+r+w+3)^hm + q*prepCost l r k hf hq + q*s + (1+(15+q)+(15+q)*w)) +
      ((15+q)+w+3)^6 + w ≤ (l+r+3)^K + K*(l+1)*(r+1)*(B+1) := by
  let H := 2*hm + hf + 2*hq + 80
  refine ⟨4096 + H, by omega, ?_⟩
  intro l r k q w s B hk hw qq sb
  let n := l+r+3
  have hn : 3 ≤ n := by dsimp [n]; omega
  have nk : k ≤ n := by dsimp [n]; omega
  have nr : r+1 ≤ n := by dsimp [n]; omega
  have nl : l+1 ≤ n := by dsimp [n]; omega
  have hw' : w ≤ 2*n := by dsimp [n]; omega
  have square : 3*n ≤ n^2 := by rw [pow_two]; exact Nat.mul_le_mul_right n hn
  have squareConst : 9 ≤ n^2 := Nat.pow_le_pow_left hn 2
  have nw : w ≤ n^2 := (hw'.trans (by omega : 2*n ≤ 3*n)).trans square
  have ng : l+r+w+3 ≤ n^2 := (show l+r+w+3 ≤ 3*n by dsimp [n] at hw' ⊢; omega).trans square
  have nq : l+r+k+3 ≤ n^2 := (show l+r+k+3 ≤ 3*n by dsimp [n] at nk ⊢; omega).trans square
  have hp (a b : ℕ) (h : a≤b) : n^a ≤ n^b := Nat.pow_le_pow_right (by omega) h
  have c4096 : 4096 ≤ n^8 :=
    (show 4096 ≤ (3 : ℕ)^8 by decide).trans (Nat.pow_le_pow_left hn 8)
  have qc : q ≤ n^10 := calc
    _ ≤ 4096*(l+1)*(r+1) := qq
    _ ≤ n^8*n*n := Nat.mul_le_mul (Nat.mul_le_mul c4096 nl) nr
    _ = n^9*n := congrArg (· * n) (pow_succ n 8).symm
    _ = n^10 := (pow_succ n 9).symm
  have jc : 4*k*k+3 ≤ n^4 := calc
    _ = 4*(k*k)+3 := by rw [Nat.mul_assoc]
    _ ≤ 4*n^2+n^2 := Nat.add_le_add
      (Nat.mul_le_mul_left 4 (by simpa only [pow_two] using Nat.mul_le_mul nk nk)) (by omega)
    _ = 5*n^2 := by omega
    _ ≤ n^2*n^2 := Nat.mul_le_mul_right _ (by omega)
    _ = n^4 := (pow_add n 2 2).symm
  let C := hf+2*hq+6
  have cq : prepCost l r k hf hq ≤ n^C := by
    have middle := Nat.pow_le_pow_left nq hq
    rw [← pow_mul] at middle
    have a := hp hf (C-1) (by dsimp [C]; omega)
    have b := (middle.trans (hp (2*hq) (C-1) (by dsimp [C]; omega)))
    have c := jc.trans (hp 4 (C-1) (by dsimp [C]; omega))
    have advance : C - 1 + 1 = C := by dsimp [C]
    calc
      _ ≤ 3*n^(C-1) := by unfold prepCost; change n^hf + _ + _ ≤ _; omega
      _ ≤ n*n^(C-1) := Nat.mul_le_mul_right _ hn
      _ = n^C := by rw [← pow_succ', advance]
  have qprep : q*prepCost l r k hf hq ≤ n^H := calc
    _ ≤ n^10*n^C := Nat.mul_le_mul qc cq
    _ = n^(10+C) := (pow_add n 10 C).symm
    _ ≤ _ := hp _ _ (by dsimp [C,H]; omega)
  have width : 15+q+w+3 ≤ n^12 := by
    have c18 : 18 ≤ n^10 := (show 18 ≤ (3 : ℕ)^10 by decide).trans (Nat.pow_le_pow_left hn 10)
    have w10 := nw.trans (hp 2 10 (by decide))
    calc
      _ ≤ 3*n^10 := by omega
      _ ≤ n^2*n^10 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := (pow_add n 2 10).symm
  have routing : 1+(15+q)+(15+q)*w ≤ n^16 := by
    have left : 15+q ≤ n^12 := by omega
    have prod : (15+q)*w ≤ n^14 :=
      (Nat.mul_le_mul left nw).trans_eq (pow_add n 12 2).symm
    have a := left.trans (hp 12 14 (by decide))
    have one : 1 ≤ n^14 := (show 1 ≤ (3 : ℕ)^14 by decide).trans (Nat.pow_le_pow_left hn 14)
    calc
      _ ≤ 3*n^14 := by omega
      _ ≤ n^2*n^14 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := (pow_add n 2 14).symm
  have a := Nat.pow_le_pow_left ng hm
  have b := Nat.pow_le_pow_left width 6
  rw [← pow_mul] at a b
  have mono := a.trans (hp (2*hm) H (by dsimp [H]; omega))
  have route := routing.trans (hp _ H (by dsimp [H]; omega))
  have sum := b.trans (hp _ H (by dsimp [H]; omega))
  have bits := nw.trans (hp _ H (by dsimp [H]; omega))
  have base : (l+r+w+3)^hm + q*prepCost l r k hf hq + (1+(15+q)+(15+q)*w) +
      ((15+q)+w+3)^6 + w ≤ n^(4096+H) := calc
    _ ≤ 5*n^H := by omega
    _ ≤ n^2*n^H := Nat.mul_le_mul_right _ (by omega)
    _ = n^(2+H) := (pow_add n 2 H).symm
    _ ≤ _ := hp _ _ (by omega)
  have wallet : q*s ≤ (4096+H)*(l+1)*(r+1)*(B+1) := calc
    _ ≤ 4096*(l+1)*(r+1)*(B+1) := Nat.mul_le_mul qq (by omega)
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.le_add_right 4096 H)))
  simpa only [n, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using Nat.add_le_add base wallet

end PCX695

namespace PCX695
open Finset PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open L958
open Classical

noncomputable def pins (g : Instance l r) (k : ℕ) (t : MixTag l r) : Fin (4*k*k+2) → Bool :=
  encodeWire k (fun i a j b => Query.formula (feed g (tagRegion g t) t.2.2.1 t.2.2.2) ((i,a),(j,b)))

private def pinSelect (k : ℕ) (on : Bool) :
    (Unit ⊕ Fin (4*k*k+2)) → ((Unit ⊕ Query.Output k) ⊕ Bool)
  | .inl _ => if on then .inl (.inl ()) else .inr false
  | .inr i => (decodeWire k i).elim (fun c => .inl (.inr ((c.1,c.2.1),(c.2.2.1,c.2.2.2)))) Sum.inr

theorem prepare (l r k : ℕ) (t : MixTag l r) (f e : ℕ)
    (hprod : ∀ (m : Mode) (j : m.Tag l r) (A B : Mask),
      Cmp (Raw l r) (Unit⊕Query.Input (l+r)) ((l+r+3)^f) (fun z =>
        let g := unraw z; let region := modeRegion g m j
        Sum.elim (fun _ => decide region.enabled) (feed g region A B)))
    (hquery : Cmp (Query.Input (l+r)) (Query.Output k) ((l+r+k+3)^e) Query.formula) :
    Cmp (Raw l r) (Unit⊕Fin (4*k*k+2)) (prepCost l r k f e)
      (fun u => Sum.elim (fun _ => decide (enabled (unraw u) k t)) (pins (unraw u) k t)) := by
  let on := decide (good t.1.1 t.1.2 ∧ 0<k ∧ coefficient t≠0)
  have inStage := hprod (mode t.1.1 t.1.2) t.2.1 t.2.2.1 t.2.2.2
  have queryStage := Cmp.pair
    (Cmp.wire (fun _ : Unit => (Sum.inl () : Unit ⊕ Query.Input (l+r)))) (Cmp.sel Sum.inr hquery)
  have pickStage := Pipeline.selectBits (pinSelect k on)
  have comp := inStage.comp queryStage |>.comp pickStage
  apply Cmp.mono (Cmp.congr comp ?_) ?_
  · intro u x
    cases x with
    | inl q =>
      change (if on then (Sum.inl (Sum.inl ()) : (Unit ⊕ Query.Output k) ⊕ Bool) else .inr false).elim _ id = _
      by_cases h : good t.1.1 t.1.2 ∧ 0<k ∧ coefficient t≠0
      · have he : on=true := decide_eq_true h
        rw [he]
        change decide (tagRegion (unraw u) t).enabled = decide (enabled (unraw u) k t)
        simp [enabled,h.1,h.2.1,h.2.2]
      · have he : on=false := decide_eq_false h
        rw [he]
        exact (decide_eq_false (fun hh : enabled (unraw u) k t => h ⟨hh.1,hh.2.1,hh.2.2.1⟩)).symm
    | inr i =>
      simp only [pinSelect,pins,encodeWire,Sum.elim_inr]
      cases decodeWire k i <;> rfl
  · simp [prepCost,Fintype.card_sum]; omega

lemma queryNat_lt (g : Instance l r) (k : ℕ) (t : MixTag l r) : queryNat g k t < 2^(k+1) := by
  have le : queryNat g k t ≤ 2^k := by
    unfold queryNat
    calc
      _ ≤ Fintype.card (Fin k → Bool) := Finset.card_le_univ _
      _ = _ := by simp
  rw [pow_succ]
  have := Nat.two_pow_pos k
  omega

noncomputable def answer (l r d D : ℕ) (u : Raw l r → Bool) : (Unit ⊕ Fin (2*(l+r)+1)) → Bool :=
  let g := unraw u
  Sum.elim (fun _ => decide (Valid g.E d D)) (fun t => (if Valid g.E d D then (solutions g).card else 0).testBit t.val)

theorem allBits (hm hf hq : ℕ) (l r D d : ℕ)
    (hl : 0<l) (hr : 0<r) (hL : 2*D≤l) (hR : 2*d≤r)
    (S : Circuit) (letK : ℕ)
    (hk : letK=2*max D d) (out : Fin (letK+1) → Fin (4*letK*letK+2+S.size))
    (structural : Good (4*letK*letK+2) S.gates)
    (correct : ∀ (F : Fin letK→Bool→Fin letK→Bool→Bool) (i : Fin (letK+1)),
      (S.wires (List.ofFn (encodeWire letK F))).getD (out i).val false =
      ((univ.filter fun z : Fin letK→Bool => ∀i j,F i (z i) j (z j)=false).card).testBit i.val)
    (mon : ∀ l r w d D, Cmp (Raw l r) (Unit ⊕ (MonoTag×Fin w)) ((l+r+w+3)^hm) (monoAnswer d D))
    (fed : ∀ l r (m : Mode) (j : m.Tag l r) (A B : Mask),
      Cmp (Raw l r) (Unit⊕Query.Input (l+r)) ((l+r+3)^hf) (fun u =>
        let g:=unraw u; let f:=modeRegion g m j
        Sum.elim (fun _=>decide f.enabled) (feed g f A B)))
    (que : ∀ n k, Cmp (Query.Input n) (Query.Output k) ((n+k+3)^hq) Query.formula) :
    let w := 2*(l+r)+1
    let q := Fintype.card (MixTag l r)
    Cmp (Raw l r) (Unit⊕Fin w)
      (((l+r+w+3)^hm + q*prepCost l r letK hf hq + q*S.size + (1+(15+q)+(15+q)*w)) +
        (15+q+w+3)^6) (answer l r d D) := by
  classical
  subst letK
  let k := 2*max D d
  let w := 2*(l+r)+1
  let sign := @negative l r
  let comb (u : Raw l r → Bool) := Pipeline.valuation (w:=w) (fun x => decide (Valid (unraw x).E d D))
    (fun x t => monoTerm (unraw x) t) (fun x t => decide (enabled (unraw x) k t)) (fun x t => queryNat (unraw x) k t) u
  have mono' : Cmp (Raw l r) (Unit ⊕ (MonoTag × Fin w)) ((l+r+w+3)^hm) (fun u =>
        Sum.elim (fun _ => decide (Valid (unraw u).E d D)) (fun p => (monoTerm (unraw u) p.1).testBit p.2.val)) :=
    mon l r w d D
  have each := fun t : MixTag l r => prepare l r k t hf hq (fed l r) (que (l+r) k)
  have all := Pipeline.wires S structural out (fun u => decide (Valid (unraw u).E d D))
    (fun u => monoTerm (unraw u)) (fun u t => decide (enabled (unraw u) k t)) (fun u => queryNat (unraw u) k)
    (fun u => pins (unraw u) k) mono' each
    (fun u t i => correct (fun v a j b => Query.formula (feed (unraw u) (tagRegion (unraw u) t) t.2.2.1 t.2.2.2) ((v,a),(j,b))) i)
    (fun u => queryNat_lt (unraw u) k)
  have built := all.comp (SignedSum.compile (Tag l r) w sign)
  have moncard : Fintype.card MonoTag=15 := by decide
  have htag : Fintype.card (Tag l r) = 15+Fintype.card (MixTag l r) := by simp [Tag,Fintype.card_sum,moncard]
  have cost : Fintype.card (SignedSum.Input (MonoTag ⊕ MixTag l r) w) = 1+(15+Fintype.card (MixTag l r))+(15+Fintype.card (MixTag l r))*w := by
    simp [SignedSum.Input,Fintype.card_sum,moncard,Nat.add_assoc]
  rw [htag,cost] at built
  apply built.congr
  intro u arg
  cases arg with
  | inl _ => rfl
  | inr i =>
    have fix (t : Tag l r) : bv (fun j : Fin w => comb u (.inr (.inr (t,j)))) =
          bv (fun j : Fin w => (amount (unraw u) k t).testBit j.val) := by cases t <;> rfl
    have guards (t : Tag l r) : comb u (.inr (.inl t)) = onTerm (unraw u) k t := by cases t <;> rfl
    change ((if decide (Valid (unraw u).E d D) then ∑ t, if comb u (.inr (.inl t)) then
      (if negative t then -bv (fun j : Fin w => comb u (.inr (.inr (t,j)))) else bv (fun j : Fin w => comb u (.inr (.inr (t,j)))))
      else 0 else 0) : BitVec w).getLsbD i.val = _
    simp_rw [fix,guards]
    have e := Pipeline.signed_bits (w:=w) (decide (Valid (unraw u).E d D)) (solutions (unraw u)).card
      negative (onTerm (unraw u) k) (amount (unraw u) k)
      (fun v => total_integer (unraw u) hl hr (of_decide_eq_true v) hL hR) i
    simpa [answer] using e

end PCX695

end PEqualNP.Outside.L_pcx_695_aux

open PEqualNP.Outside.L_pcx_695_aux in
theorem PEqualNP.Outside.L_pcx_695 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
let flatten := fun (a b : ℕ) (M : Fin a → Fin b → Bool) =>
  (List.finRange a).flatMap (fun i => List.ofFn (M i))
let encode := fun (k : ℕ) (F : Fin k → Bool → Fin k → Bool → Bool) =>
  (List.finRange k).flatMap (fun i => [false,true].flatMap (fun e =>
    (List.finRange k).flatMap (fun j => [false,true].map (fun f => F i e j f))))
let circuit := fun (I : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
  PEqualNP.MetaComplexity.NestedCover.ReadsBack I C ∧ C.output < I+C.size ∧
  PEqualNP.MetaComplexity.FanInTwo C ∧
  ∀ a ∈ C.gates, a.op = .and ∨ a.op = .or ∨ a.op = .not
∃ K : ℕ, 0 < K ∧ ∀ l r D d B : ℕ, 0 < l → 0 < r → 2*D ≤ l → 2*d ≤ r →
  let k := 2 * max D d
  let J := 4*k*k+2
  (∃ (S : PEqualNP.CircuitLowerBounds.Circuit) (outS : Fin (k+1) → Fin (J+S.size)),
    circuit J S ∧ S.size+(k+1) ≤ B ∧ ∀ F : Fin k → Bool → Fin k → Bool → Bool,
      let m := (Finset.univ.filter (fun z : Fin k → Bool => ∀ i j, F i (z i) j (z j) = false)).card
      ∀ t : Fin (k+1), (S.wires (encode k F ++ [false,true])).getD (outS t).val false =
        m.testBit t.val) →
  let I := l*r+l*l+r*r+3*l+3*r+2
  let w := 2*(l+r)+1
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (outC : Fin w → Fin (I+C.size)),
    circuit I C ∧ C.size+w ≤ (l+r+3)^K + K*(l+1)*(r+1)*(B+1) ∧
    ∀ (E : Fin l → Fin r → Bool) (A : Fin l → Fin l → Bool) (H : Fin r → Fin r → Bool)
      (U : Fin l → Fin 3 → Bool) (V : Fin r → Fin 3 → Bool),
      let word := flatten l r E ++ flatten l l A ++ flatten r r H ++
        flatten l 3 U ++ flatten r 3 V ++ [false,true]
      let X : Finset (Fin l) := Finset.univ
      let Y : Finset (Fin r) := Finset.univ
      let valid := (∀ i, (Y.filter (fun j => E i j = false)).card ≤ d) ∧
        ∀ j, (X.filter (fun i => E i j = false)).card ≤ D
      let m := (Finset.univ.filter (fun p : (Fin l → Fin 3) × (Fin r → Fin 3) =>
        (¬ Function.Surjective p.1 ∨ ¬ Function.Surjective p.2) ∧
        (∀ i j, E i j = true → p.1 i ≠ p.2 j) ∧
        (∀ i v, A i v = true → p.1 i ≠ p.1 v) ∧
        (∀ j v, H j v = true → p.2 j ≠ p.2 v) ∧
        (∀ i, U i (p.1 i) = true) ∧ ∀ j, V j (p.2 j) = true)).card
      (C.eval word = true ↔ valid) ∧ ∀ t : Fin w,
        (C.wires word).getD (outC t).val false = (if valid then m else 0).testBit t.val) := by
  classical
  have independent {α : Type} {p : α→Prop} {s t : Fintype α} {a b : DecidablePred p} :
      @Finset.filter α p a (@Finset.univ α s) = @Finset.filter α p b (@Finset.univ α t) := by
    rw [Subsingleton.elim a b,Subsingleton.elim s t]
  dsimp only
  obtain ⟨hm,mon⟩ := PCX695.cmp_monochrome
  obtain ⟨hf,fed⟩ := PCX695.FeedCircuit.cmp_feed
  obtain ⟨hq,que⟩ := PCX695.Query.cmp_query
  obtain ⟨K,pos,meter⟩ := PCX695.price hm hf hq
  refine ⟨K,pos,?_⟩
  intro l r D d B hl hr hL hR oracle
  obtain ⟨S,out,shape,budget,correct⟩ := oracle
  let k := 2*max D d
  let w := 2*(l+r)+1
  have ok : L958.Good (4*k*k+2) S.gates := ⟨shape.2.2.1,shape.1⟩
  have build := PCX695.allBits hm hf hq l r D d hl hr hL hR S k rfl out ok
    (fun F i => by
      rw [L958.ofFn_encodeWire]
      apply (correct F i).trans
      apply congrArg (fun n : ℕ => n.testBit i.val)
      apply congrArg Finset.card
      exact independent)
    mon fed que
  obtain ⟨C,outC,structural,size,sem⟩ := PCX695.materialize build
  refine ⟨C,outC,structural,?_,?_⟩
  · have cap := meter l r k (Fintype.card (PCX695.MixTag l r)) w S.size B
      (by dsimp [k]; omega) rfl (PCX695.tag_card l r) (by omega)
    exact (Nat.add_le_add_right size w).trans cap
  · intro E A H U V
    obtain ⟨res,bits⟩ := sem E A H U V
    let g : PCX695.Instance l r := ⟨E,A,H,U,V⟩
    let word := PCX695.flatten l r E ++ PCX695.flatten l l A ++ PCX695.flatten r r H ++ PCX695.flatten l 3 U ++ PCX695.flatten r 3 V ++ [false,true]
    let postedValid := (∀ i : Fin l, (@Finset.filter (Fin r) (fun j => E i j=false)
        (fun _ => Classical.propDecidable _) Finset.univ).card ≤ d) ∧
      ∀ j : Fin r, (@Finset.filter (Fin l) (fun i => E i j=false)
        (fun _ => Classical.propDecidable _) Finset.univ).card ≤ D
    have validity : PCX695.Valid g.E d D ↔ postedValid := by
      apply and_congr
      · apply forall_congr'; intro i
        apply Iff.of_eq
        apply congrArg (fun s : Finset (Fin r) => s.card ≤ d)
        exact independent
      · apply forall_congr'; intro j
        apply Iff.of_eq
        apply congrArg (fun s : Finset (Fin l) => s.card ≤ D)
        exact independent
    have eq : C.eval word = decide (PCX695.Valid g.E d D) := res
    have accepted : C.eval word = true ↔ PCX695.Valid g.E d D := by rw [eq]; exact decide_eq_true_iff
    refine ⟨?_,?_⟩
    · exact accepted.trans validity
    · intro t
      apply (bits t).trans
      apply congrArg (fun n : ℕ => n.testBit t.val)
      change (if PCX695.Valid g.E d D then (PCX695.solutions g).card else 0) = @ite ℕ postedValid (Classical.propDecidable _) _ 0
      by_cases hv : PCX695.Valid g.E d D
      · have hpost := validity.mp hv
        simp only [hv,hpost,↓reduceIte]
        apply congrArg Finset.card
        exact independent
      · have hpost := mt validity.mpr hv
        simp only [hv,hpost,↓reduceIte]
