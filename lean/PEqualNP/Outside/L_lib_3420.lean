import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_lib_3420_aux

private def buildStep {α : Type} (v : List (α → Bool)) (g : Gate) : List (α → Bool) :=
  v ++ [fun x => g.op.eval (g.inputs.map fun i => v.getD i (fun _ => false) x)]

def Build {α : Type} (v : List (α → Bool)) (B : ℕ)
    (P : List (α → Bool) → Prop) : Prop :=
  ∃ G : List Gate, Monotone2 ⟨G, 0⟩ ∧ G.length ≤ B ∧ P (G.foldl buildStep v)

theorem buildWeaken {α : Type} {v : List (α → Bool)} {a b : ℕ}
    {P : List (α → Bool) → Prop} (h : Build v a P) (hab : a ≤ b) : Build v b P := by
  obtain ⟨G, hG, hn, hp⟩ := h
  exact ⟨G, hG, hn.trans hab, hp⟩

theorem buildMono {α : Type} {v : List (α → Bool)} {a : ℕ}
    {P Q : List (α → Bool) → Prop} (h : Build v a P)
    (hpq : ∀ w, P w → Q w) : Build v a Q := by
  obtain ⟨G, hG, hn, hp⟩ := h
  exact ⟨G, hG, hn, hpq _ hp⟩

theorem buildPure {α : Type} {v : List (α → Bool)}
    {P : List (α → Bool) → Prop} (h : P v) : Build v 0 P := by
  refine ⟨[], ?_, by simp, h⟩
  simp [Monotone2]

theorem buildBind {α : Type} {v : List (α → Bool)} {a b : ℕ}
    {P Q : List (α → Bool) → Prop} (h : Build v a P)
    (j : ∀ w, P w → Build w b Q) : Build v (a + b) Q := by
  obtain ⟨G, hG, hn, hp⟩ := h
  obtain ⟨H, hH, hm, hq⟩ := j _ hp
  refine ⟨G ++ H, ?_, ?_, ?_⟩
  · intro g hg
    change g ∈ G ++ H at hg
    exact (List.mem_append.mp hg).elim (hG g) (hH g)
  · simpa only [List.length_append] using Nat.add_le_add hn hm
  · simpa only [List.foldl_append] using hq

private theorem buildFoldKeep {α : Type} (G : List Gate) (v : List (α → Bool))
    (q : α → Bool) (hq : q ∈ v) : q ∈ G.foldl buildStep v := by
  induction G generalizing v with
  | nil => exact hq
  | cons g G ih =>
    exact ih _ (List.mem_append.mpr (Or.inl hq))

theorem buildKeep {α : Type} {v : List (α → Bool)} {a : ℕ}
    {P : List (α → Bool) → Prop} (h : Build v a P) :
    Build v a (fun w => P w ∧ ∀ q ∈ v, q ∈ w) := by
  obtain ⟨G, hG, hn, hp⟩ := h
  exact ⟨G, hG, hn, hp, fun q hq => buildFoldKeep G v q hq⟩

theorem buildBin {α : Type} {v : List (α → Bool)} (p q : α → Bool)
    (hp : p ∈ v) (hq : q ∈ v) (isor : Bool) :
    Build v 1 (fun w => (fun x => if isor then p x || q x else p x && q x) ∈ w) := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hq
  cases isor
  · refine ⟨[⟨GateOp.and, [i, j]⟩], ?_, by simp, ?_⟩
    · simp [Monotone2]
    · simp [buildStep, GateOp.eval, List.getD_eq_getElem?_getD, hi, hj]
  · refine ⟨[⟨GateOp.or, [i, j]⟩], ?_, by simp, ?_⟩
    · simp [Monotone2]
    · simp [buildStep, GateOp.eval, List.getD_eq_getElem?_getD, hi, hj]

theorem buildConst {α : Type} {v : List (α → Bool)} (b : Bool) :
    Build v 1 (fun w => (fun _ => b) ∈ w) := by
  cases b
  · exact ⟨[⟨GateOp.or, []⟩], by simp [Monotone2], by simp,
      List.mem_append.mpr (Or.inr (by simp [GateOp.eval]))⟩
  · exact ⟨[⟨GateOp.and, []⟩], by simp [Monotone2], by simp,
      List.mem_append.mpr (Or.inr (by simp [GateOp.eval]))⟩

private theorem buildGetDMap {α : Type} (v : List (α → Bool)) (x : α) (i : ℕ) :
    (v.map (fun f => f x)).getD i false = v.getD i (fun _ => false) x := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases v[i]? <;> rfl

private theorem buildFoldMap {α : Type} (G : List Gate) (v : List (α → Bool)) (x : α) :
    (G.foldl buildStep v).map (fun f => f x) =
      G.foldl (fun (w : List Bool) g =>
        w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (v.map fun f => f x) := by
  induction G generalizing v with
  | nil => rfl
  | cons g G ih =>
    simp only [List.foldl_cons, ih, buildStep, List.map_append, List.map_cons, List.map_nil,
      buildGetDMap]

theorem buildCircuit {n a : ℕ} {p : (Fin n → Bool) → Bool}
    (h : Build (List.ofFn (fun i : Fin n => fun x : Fin n → Bool => x i)) a
      (fun w => p ∈ w)) :
    ∃ D : Circuit, Monotone2 D ∧ D.size ≤ a ∧ ∀ x, D.eval (List.ofFn x) = p x := by
  let v := List.ofFn (fun i : Fin n => fun x : Fin n → Bool => x i)
  obtain ⟨G, hG, hn, hp⟩ := h
  change p ∈ G.foldl buildStep v at hp
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
  refine ⟨⟨G, i⟩, hG, hn, ?_⟩
  intro x
  have hx : v.map (fun f => f x) = List.ofFn x := by
    simp [v, List.map_ofFn, Function.comp_def]
  change (G.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)])
    (List.ofFn x)).getD i false = p x
  rw [← hx, ← buildFoldMap, buildGetDMap]
  simp [List.getD_eq_getElem?_getD, hi]

private def thresholdSignal {α : Type} (ps : List (α → Bool)) (t : ℕ) : α → Bool :=
  fun x => decide (t ≤ (ps.map (fun p => p x)).count true)

private theorem thresholdSignal_zero {α : Type} (ps : List (α → Bool)) :
    thresholdSignal ps 0 = (fun _ => true) := by
  funext x
  simp [thresholdSignal]

private theorem thresholdSignal_large {α : Type} (ps : List (α → Bool)) (t : ℕ)
    (hlt : ps.length < t) : thresholdSignal ps t = (fun _ => false) := by
  funext x
  have hc : (ps.map (fun p => p x)).count true ≤ ps.length := by
    simpa only [List.length_map] using
      (List.count_le_length (a := true) (l := ps.map (fun p => p x)))
  exact decide_eq_false (by omega)

private theorem thresholdSignal_cons {α : Type} (p : α → Bool)
    (ps : List (α → Bool)) (k : ℕ) :
    (fun x => thresholdSignal ps (k + 1) x || (p x && thresholdSignal ps k x)) =
      thresholdSignal (p :: ps) (k + 1) := by
  funext x
  apply Bool.eq_iff_iff.mpr
  cases hx : p x
  · simp [thresholdSignal, hx]
  · simp [thresholdSignal, hx]
    omega

-- Extend the first k positive thresholds by two gates for the next one.
private theorem buildThresholdStep {α : Type} {v : List (α → Bool)}
    (p : α → Bool) (ps : List (α → Bool)) (k : ℕ)
    (hp : p ∈ v) (hs : ∀ t, thresholdSignal ps t ∈ v) :
    Build v (2 * k) (fun w => ∀ j < k, thresholdSignal (p :: ps) (j + 1) ∈ w) := by
  induction k with
  | zero =>
    simpa only [Nat.mul_zero] using
      (buildPure (v := v) (P := fun w => ∀ j < 0, thresholdSignal (p :: ps) (j + 1) ∈ w)
        (fun j hj => (Nat.not_lt_zero j hj).elim))
  | succ k ih =>
    rw [Nat.mul_succ]
    refine buildBind (buildKeep ih) ?_
    intro w hw
    have hAnd := buildKeep (buildBin p (thresholdSignal ps k) (hw.2 p hp)
      (hw.2 _ (hs k)) false)
    change Build w 1 (fun u => (fun x => p x && thresholdSignal ps k x) ∈ u ∧
      ∀ q ∈ w, q ∈ u) at hAnd
    change Build w (1 + 1) _
    refine buildBind hAnd ?_
    intro u hu
    have hOr := buildKeep (buildBin (thresholdSignal ps (k + 1))
      (fun x => p x && thresholdSignal ps k x) (hu.2 _ (hw.2 _ (hs (k + 1)))) hu.1 true)
    change Build u 1 (fun z =>
      (fun x => thresholdSignal ps (k + 1) x || (p x && thresholdSignal ps k x)) ∈ z ∧
      ∀ q ∈ u, q ∈ z) at hOr
    refine buildMono hOr ?_
    intro z hz j hj
    by_cases he : j = k
    · subst j
      rw [← thresholdSignal_cons p ps k]
      exact hz.1
    · exact hz.2 _ (hu.2 _ (hw.1 j (by omega)))

private theorem buildThresholds {α : Type} {v : List (α → Bool)}
    (ps : List (α → Bool)) (hp : ∀ p ∈ ps, p ∈ v)
    (hf : (fun _ : α => false) ∈ v) (ht : (fun _ : α => true) ∈ v) :
    Build v (ps.length * (ps.length + 1)) (fun w => ∀ t, thresholdSignal ps t ∈ w) := by
  induction ps with
  | nil =>
    simp only [List.length_nil, Nat.zero_mul]
    apply buildPure
    intro t
    cases t with
    | zero => simpa only [thresholdSignal_zero] using ht
    | succ t =>
      rw [thresholdSignal_large [] (t + 1) (by simp)]
      exact hf
  | cons p ps ih =>
    have hp' : ∀ q ∈ ps, q ∈ v := fun q hq => hp q (List.mem_cons_of_mem p hq)
    rw [show (p :: ps).length * ((p :: ps).length + 1) =
      ps.length * (ps.length + 1) + 2 * (ps.length + 1) by
        simp only [List.length_cons]
        ring]
    refine buildBind (buildKeep (ih hp')) ?_
    intro w hw
    have hStep := buildKeep (buildThresholdStep p ps (ps.length + 1)
      (hw.2 p (hp p List.mem_cons_self)) hw.1)
    refine buildMono hStep ?_
    intro u hu t
    cases t with
    | zero =>
      rw [thresholdSignal_zero]
      exact hu.2 _ (hw.2 _ ht)
    | succ j =>
      by_cases hj : j < ps.length + 1
      · exact hu.1 j hj
      · rw [thresholdSignal_large (p :: ps) (j + 1) (by
          simp only [List.length_cons]
          omega)]
        exact hu.2 _ (hw.2 _ hf)

theorem buildThreshold {α : Type} {v : List (α → Bool)}
    (ps : List (α → Bool)) (t : ℕ) (hp : ∀ p ∈ ps, p ∈ v)
    (hf : (fun _ : α => false) ∈ v) (ht : (fun _ : α => true) ∈ v) :
    Build v (ps.length * (ps.length + 1))
      (fun w => (fun x => decide (t ≤ (ps.map (fun p => p x)).count true)) ∈ w) :=
  buildMono (buildThresholds ps hp hf ht) (fun _ hw => hw t)

private def drRel (u a c b : Bool) : Prop :=
  (u = b → a = b) ∧ (Bool.not u = b → c = b)

private def drBin (o a c : Bool) : Bool := if o then a || c else a && c

private theorem drTruth : ∀ o u v a c d e b : Bool,
    drRel u a c b → drRel v d e b →
    drRel (drBin o u v) (drBin o a d) (drBin (Bool.not o) c e) b := by
  unfold drRel drBin
  decide

private def drSpec {α β : Type} (H : α → β → Bool → Prop)
    (r : (α → Bool) × (α → Bool)) (f : β → Bool) : Prop :=
  ∀ z x b, H z x b → drRel (f x) (r.1 z) (r.2 z) b

private theorem drConst {α β : Type} (H : α → β → Bool → Prop) (a : Bool) :
    drSpec H (fun _ => a, fun _ => Bool.not a) (fun _ => a) :=
  fun _ _ _ _ => ⟨id, id⟩

private theorem drSwap {α β : Type} {H : α → β → Bool → Prop}
    {r : (α → Bool) × (α → Bool)} {f : β → Bool} (h : drSpec H r f) :
    drSpec H (r.2, r.1) (fun x => Bool.not (f x)) := by
  intro z x b hb
  exact ⟨(h z x b hb).2, fun he => (h z x b hb).1 (by simpa using he)⟩

private theorem drBuildPair {α β : Type} {w : List (α → Bool)}
    {H : α → β → Bool → Prop} {r s : (α → Bool) × (α → Bool)}
    {f g : β → Bool} (hr : drSpec H r f) (hs : drSpec H s g)
    (mr : r.1 ∈ w ∧ r.2 ∈ w) (ms : s.1 ∈ w ∧ s.2 ∈ w) (o : Bool) :
    Build w 2 (fun w' => ∃ t : (α → Bool) × (α → Bool),
      t.1 ∈ w' ∧ t.2 ∈ w' ∧ drSpec H t (fun x => drBin o (f x) (g x))) := by
  refine buildBind (b := 1) (buildKeep (buildBin r.1 s.1 mr.1 ms.1 o)) ?_
  intro w' hw
  refine buildMono (buildKeep (buildBin r.2 s.2 (hw.2 _ mr.2) (hw.2 _ ms.2)
    (Bool.not o))) ?_
  intro w'' hw'
  exact ⟨(fun z => drBin o (r.1 z) (s.1 z),
      fun z => drBin (Bool.not o) (r.2 z) (s.2 z)),
    hw'.2 _ hw.1, hw'.1, fun z x b hb => drTruth _ _ _ _ _ _ _ _ (hr z x b hb) (hs z x b hb)⟩

private theorem drGate {α β : Type} {w : List (α → Bool)}
    (H : α → β → Bool → Prop) (l : β → List Bool)
    (r : ℕ → (α → Bool) × (α → Bool))
    (hr : ∀ i, drSpec H (r i) (fun x => (l x).getD i false))
    (mr : ∀ i, (r i).1 ∈ w ∧ (r i).2 ∈ w)
    (hf : (fun _ : α => false) ∈ w) (ht : (fun _ : α => true) ∈ w)
    (g : Gate) (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
      g.inputs.length ≤ 2) :
    Build w 2 (fun w' => ∃ t : (α → Bool) × (α → Bool),
      t.1 ∈ w' ∧ t.2 ∈ w' ∧
      drSpec H t (fun x => g.op.eval (g.inputs.map fun i => (l x).getD i false))) := by
  have reuse (a : (α → Bool) × (α → Bool)) (f : β → Bool)
      (ma : a.1 ∈ w ∧ a.2 ∈ w) (ha : drSpec H a f) :
      Build w 2 (fun w' => ∃ t : (α → Bool) × (α → Bool),
        t.1 ∈ w' ∧ t.2 ∈ w' ∧ drSpec H t f) :=
    buildWeaken (buildPure ⟨a, ma.1, ma.2, ha⟩) (by decide)
  have const (a : Bool) : Build w 2 (fun w' => ∃ t : (α → Bool) × (α → Bool),
      t.1 ∈ w' ∧ t.2 ∈ w' ∧ drSpec H t (fun _ => a)) := by
    apply reuse _ _ ?_ (drConst H a)
    cases a
    · exact ⟨hf, ht⟩
    · exact ⟨ht, hf⟩
  have ao (o : Bool) (op : GateOp) (hop : op = if o then GateOp.or else GateOp.and)
      (is : List ℕ) (hi : is.length ≤ 2) :
      Build w 2 (fun w' => ∃ t : (α → Bool) × (α → Bool), t.1 ∈ w' ∧ t.2 ∈ w' ∧
        drSpec H t (fun x => op.eval (is.map fun i => (l x).getD i false))) := by
    subst op
    rcases is with _ | ⟨i, _ | ⟨j, _ | ⟨k, js⟩⟩⟩
    · cases o <;> exact const _
    · cases o <;> simpa [GateOp.eval] using reuse (r i) _ (mr i) (hr i)
    · cases o
      · simpa [GateOp.eval, drBin] using drBuildPair (hr i) (hr j) (mr i) (mr j) false
      · simpa [GateOp.eval, drBin] using drBuildPair (hr i) (hr j) (mr i) (mr j) true
    · simp only [List.length_cons] at hi
      omega
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · exact ao false g.op hop g.inputs hlen
  · exact ao true g.op hop g.inputs hlen
  · rw [hop]
    cases hi : g.inputs with
    | nil => exact const true
    | cons i is =>
      simpa [GateOp.eval] using reuse ((r i).2, (r i).1) _ ⟨(mr i).2, (mr i).1⟩ (drSwap (hr i))

private theorem drAppend {δ : Type} (l : List δ) (d a : δ) (i : ℕ) :
    (l ++ [a]).getD i d = if i = l.length then a else l.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append]
  by_cases h : i < l.length
  · simp [h, Nat.ne_of_lt h]
  · by_cases he : i = l.length
    · simp [he]
    · have hs : ([a] : List δ)[i - l.length]? = none :=
        (getElem?_eq_none_iff [a] (i - l.length)).mpr (by change ¬ i - l.length < 1; omega)
      simp [h, he, hs]

private theorem drFold {α β : Type} (gs : List Gate)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
      g.inputs.length ≤ 2) (H : α → β → Bool → Prop)
    (w : List (α → Bool)) (l : β → List Bool) (k : ℕ) (hl : ∀ x, (l x).length = k)
    (r : ℕ → (α → Bool) × (α → Bool))
    (hr : ∀ i, drSpec H (r i) (fun x => (l x).getD i false))
    (mr : ∀ i, (r i).1 ∈ w ∧ (r i).2 ∈ w)
    (hf : (fun _ : α => false) ∈ w) (ht : (fun _ : α => true) ∈ w) :
    Build w (2 * gs.length) (fun w' => ∃ t : ℕ → (α → Bool) × (α → Bool),
      ∀ i, (t i).1 ∈ w' ∧ (t i).2 ∈ w' ∧ drSpec H (t i) (fun x =>
        (gs.foldl (fun a g => a ++ [g.op.eval (g.inputs.map fun j => a.getD j false)])
          (l x)).getD i false)) := by
  induction gs generalizing w l k r with
  | nil => exact buildPure ⟨r, fun i => ⟨(mr i).1, (mr i).2, hr i⟩⟩
  | cons g gs ih =>
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm (2 * gs.length) 2]
    refine buildBind (buildKeep (drGate H l r hr mr hf ht g (hg g (by simp)))) ?_
    rintro w' ⟨⟨t, mt₁, mt₂, hspec⟩, hkeep⟩
    apply ih (fun g' hg' => hg g' (by simp [hg'])) w'
      (fun x => l x ++ [g.op.eval (g.inputs.map fun j => (l x).getD j false)])
      (k + 1) (by simp [hl]) (fun i => if i = k then t else r i) ?_ ?_
      (hkeep _ hf) (hkeep _ ht)
    · intro i
      by_cases hi : i = k
      · simpa [drAppend, hl, hi] using hspec
      · simpa only [drAppend, hl, ite_eq_right hi] using hr i
    · intro i
      by_cases hi : i = k
      · simpa [hi] using And.intro mt₁ mt₂
      · simpa [hi] using And.intro (hkeep _ (mr i).1) (hkeep _ (mr i).2)

theorem buildDual {α : Type} {v : List (α → Bool)} {n : ℕ} (C : Circuit) (hC : FanInTwo C)
    (p q : Fin n → α → Bool) (hp : ∀ i, p i ∈ v) (hq : ∀ i, q i ∈ v)
    (hf : (fun _ : α => false) ∈ v) (ht : (fun _ : α => true) ∈ v) :
    Build v (2 * C.size) (fun w => ∃ h : α → Bool, h ∈ w ∧
      ∀ (z : α) (x : Fin n → Bool) (b : Bool), (∀ i, x i = b → p i z = b) →
        (∀ i, Bool.not (x i) = b → q i z = b) → C.eval (List.ofFn x) = b → h z = b) := by
  let H (z : α) (x : Fin n → Bool) (b : Bool) : Prop :=
    (∀ i, x i = b → p i z = b) ∧ (∀ i, Bool.not (x i) = b → q i z = b)
  let r (i : ℕ) : (α → Bool) × (α → Bool) :=
    if hi : i < n then (p ⟨i, hi⟩, q ⟨i, hi⟩) else (fun _ => false, fun _ => true)
  have hr (i : ℕ) : drSpec H (r i) (fun x => (List.ofFn x).getD i false) := by
    intro z x b hb
    by_cases hi : i < n
    · simpa [r, hi, List.getD_eq_getElem?_getD, List.getElem?_ofFn, drRel] using
        And.intro (hb.1 ⟨i, hi⟩) (hb.2 ⟨i, hi⟩)
    · simpa [r, hi, List.getD_eq_getElem?_getD, List.getElem?_ofFn] using
        drConst H false z x b hb
  have mr (i : ℕ) : (r i).1 ∈ v ∧ (r i).2 ∈ v := by
    by_cases hi : i < n
    · simpa [r, hi] using And.intro (hp ⟨i, hi⟩) (hq ⟨i, hi⟩)
    · simpa [r, hi] using And.intro hf ht
  refine buildMono (drFold C.gates hC H v List.ofFn n (by simp) r hr mr hf ht) ?_
  rintro w ⟨t, ht'⟩
  exact ⟨(t C.output).1, (ht' C.output).1, fun z x b h₁ h₂ hc =>
    ((ht' C.output).2.2 z x b ⟨h₁, h₂⟩).1 hc⟩

def weight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i => x i = true)).card

lemma weight_count {n : ℕ} (x : Fin n → Bool) : (List.ofFn x).count true = weight x := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    rw [List.ofFn_succ]
    unfold weight
    rw [Finset.card_filter, Fin.sum_univ_succ]
    have htail := ih (fun i => x i.succ)
    rw [weight, Finset.card_filter] at htail
    cases x 0 <;> simp [htail, Nat.add_comm]

def setBit {n : ℕ} {α : Type} (x : Fin n → α) (i : Fin n) (b : α) : Fin n → α :=
  fun j => if j = i then b else x j

lemma setBit_same {n : ℕ} {α : Type} (x : Fin n → α) (i : Fin n) (b : α)
    (h : x i = b) : setBit x i b = x := by
  funext j
  by_cases hji : j = i
  · subst j; simp [setBit, h]
  · simp [setBit, hji]

lemma weight_drop {n : ℕ} (x : Fin n → Bool) (i : Fin n) (h : x i = true) :
    weight (setBit x i false) + 1 = weight x := by
  have eq : Finset.univ.filter (fun j => setBit x i false j = true) =
      (Finset.univ.filter (fun j => x j = true)).erase i := by
    ext j
    by_cases hji : j = i
    · subst j; simp [setBit]
    · simp [Finset.mem_erase, setBit, hji]
  unfold weight
  rw [eq]
  apply Finset.card_erase_add_one
  simp [h]

lemma weight_rise {n : ℕ} (x : Fin n → Bool) (i : Fin n) (h : x i = false) :
    weight (setBit x i true) = weight x + 1 := by
  have hh : setBit x i true i = true := by simp [setBit]
  have drop := weight_drop (setBit x i true) i hh
  have eq : setBit (setBit x i true) i false = x := by
    funext j
    by_cases hji : j = i
    · subst j; simp [setBit, h]
    · simp [setBit, hji]
  rw [eq] at drop
  exact drop.symm

def realize {n : ℕ} {α : Type} (p : Fin n → α → Bool) (z : α) : Fin n → Bool :=
  fun i => p i z

lemma realize_set {n : ℕ} {α : Type} (p : Fin n → α → Bool) (z : α) (i : Fin n) (b : Bool) :
    realize (setBit p i (fun _ => b)) z = setBit (realize p z) i b := by
  funext j
  by_cases h : j = i <;> simp [realize, setBit, h]

lemma realize_count {n : ℕ} {α : Type} (p : Fin n → α → Bool) (z : α) :
    ((List.ofFn p).map (fun q => q z)).count true = weight (realize p z) := by
  rw [List.map_ofFn, weight_count]
  rfl

def IncreasingOnBand {n : ℕ} (k d : ℕ) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x y : Fin n → Bool, k ≤ weight x → weight x ≤ k + d → k ≤ weight y → weight y ≤ k + d →
    (∀ i, x i = true → y i = true) → f x = true → f y = true

def PositiveAt {n : ℕ} (k d r : ℕ) (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : Prop :=
  k ≤ weight x ∧ weight x ≤ k+d ∧ k+d ≤ weight x+r ∧ f x = true

def NegativeAt {n : ℕ} (k d : ℕ) (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : Prop :=
  k ≤ weight x ∧ weight x ≤ k+d ∧ f x = false

def GoodAt {n : ℕ} {α : Type} (k d r : ℕ) (f : (Fin n → Bool) → Bool)
    (p : Fin n → α → Bool) (h : α → Bool) : Prop :=
  (∀ z, k+d < weight (realize p z) ∨ PositiveAt k d r f (realize p z) → h z = true) ∧
    (∀ z, NegativeAt k d f (realize p z) → h z = false)

def GoodNeg {n : ℕ} {α : Type} (k d r : ℕ) (f : (Fin n → Bool) → Bool)
    (p : Fin n → α → Bool) (i : Fin n) (q : α → Bool) : Prop :=
  (∀ z, PositiveAt k d r f (realize p z) → p i z = false → q z = true) ∧
    (∀ z, NegativeAt k d f (realize p z) → p i z = true → q z = false)

lemma goodNeg_base {n : ℕ} {α : Type} (k d : ℕ) (f : (Fin n → Bool) → Bool)
    (p : Fin n → α → Bool) (i : Fin n) :
    GoodNeg k d 0 f p i (fun z => decide (k+d ≤ weight (setBit (realize p z) i false))) := by
  constructor
  · rintro z ⟨_, _, ht, _⟩ hi
    change decide (k+d ≤ weight (setBit (realize p z) i false)) = true
    rw [setBit_same (realize p z) i false hi]
    exact decide_eq_true (by simpa using ht)
  · rintro z ⟨_, hle, _⟩ hi
    have hh := weight_drop (realize p z) i hi
    exact decide_eq_false (by omega)

-- On a positive point with i absent, forcing i adds exactly one to its weight.
-- At a negative point with i present, the very same forcing operation changes nothing.
lemma goodNeg_succ {n : ℕ} {α : Type} (k d r : ℕ) (f : (Fin n → Bool) → Bool)
    (inc : IncreasingOnBand k d f) (p : Fin n → α → Bool) (i : Fin n) (q : α → Bool)
    (h : GoodAt k d r f (setBit p i (fun _ => true)) q) : GoodNeg k d (r+1) f p i q := by
  constructor
  · rintro z ⟨hlo, hhi, ht, hfx⟩ hi
    apply h.1 z
    rw [realize_set]
    have hw := weight_rise (realize p z) i hi
    by_cases htop : k+d < weight (setBit (realize p z) i true)
    · exact Or.inl htop
    · refine Or.inr ⟨by omega, by omega, by omega, ?_⟩
      apply inc (realize p z) (setBit (realize p z) i true) hlo hhi (by omega) (by omega) _ hfx
      intro j hj
      by_cases hji : j = i <;> simp [setBit, hji, hj]
  · intro z hz hi
    apply h.2 z
    rwa [realize_set, setBit_same _ _ _ hi]

lemma buildEach {α ι : Type} {v : List (α → Bool)} {a : ℕ} (is : List ι)
    (P : ι → List (α → Bool) → Prop)
    (mono : ∀ i w u, (∀ q ∈ w, q ∈ u) → P i w → P i u)
    (step : ∀ w, (∀ q ∈ v, q ∈ w) → ∀ i ∈ is, Build w a (P i)) :
    Build v (is.length * a) (fun w => ∀ i ∈ is, P i w) := by
  induction is generalizing v with
  | nil =>
    simpa only [List.length_nil, Nat.zero_mul] using
      (buildPure (v := v) (P := fun w => ∀ i ∈ ([] : List ι), P i w)
        (fun _ hi => (List.not_mem_nil hi).elim))
  | cons i is ih =>
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    refine buildBind (buildKeep (step v (fun _ h => h) i (by simp))) ?_
    intro w hw
    refine buildMono (buildKeep (ih (v := w) ?_)) ?_
    · intro u hu j hj
      exact step u (fun q hq => hu q (hw.2 q hq)) j (List.mem_cons_of_mem _ hj)
    · intro u hu j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact mono j w u hu.2 hw.1
      · exact hu.1 j hj

lemma setBit_mem {n : ℕ} {α : Type} {v : List (α → Bool)} (p : Fin n → α → Bool)
    (hp : ∀ i, p i ∈ v) (i : Fin n) (b : Bool) (hb : (fun _ : α => b) ∈ v) :
    ∀ j, setBit p i (fun _ => b) j ∈ v := by
  intro j
  by_cases h : j = i <;> simp [setBit, h, hb, hp]

def thresholdCost (n : ℕ) : ℕ := n * (n+1)

def combineCost (n s : ℕ) : ℕ := thresholdCost n + 2*s + 1

def leafCost (n s : ℕ) : ℕ := n * thresholdCost n + combineCost n s

lemma weightThreshold {n : ℕ} {α : Type} {v : List (α → Bool)} (p : Fin n → α → Bool)
    (hp : ∀ i, p i ∈ v) (hf : (fun _ : α => false) ∈ v) (ht : (fun _ : α => true) ∈ v) (t : ℕ) :
    Build v (thresholdCost n) (fun w => (fun z => decide (t ≤ weight (realize p z))) ∈ w) := by
  have H := buildThreshold (List.ofFn p) t (fun q hq => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    exact hp i) hf ht
  simpa only [List.length_ofFn, realize_count, thresholdCost] using H

lemma allNegRails {n : ℕ} {α : Type} {v : List (α → Bool)} {a k d r : ℕ}
    (f : (Fin n → Bool) → Bool) (p : Fin n → α → Bool)
    (step : ∀ w, (∀ q ∈ v, q ∈ w) → ∀ i,
      Build w a (fun u => ∃ q ∈ u, GoodNeg k d r f p i q)) :
    Build v (n*a) (fun w => ∃ q : Fin n → α → Bool,
      (∀ i, q i ∈ w) ∧ ∀ i, GoodNeg k d r f p i (q i)) := by
  classical
  let is := List.ofFn (fun i : Fin n => i)
  have all := buildEach (v := v) (a := a) is
    (fun i w => ∃ q ∈ w, GoodNeg k d r f p i q)
    (fun _ _ _ keep ⟨q, hq, good⟩ => ⟨q, keep q hq, good⟩)
    (fun w keep i _ => step w keep i)
  have len : is.length = n := List.length_ofFn
  rw [len] at all
  refine buildMono all ?_
  intro w hw
  have each : ∀ i : Fin n, ∃ q ∈ w, GoodNeg k d r f p i q := by
    intro i
    exact hw i (List.mem_ofFn.mpr ⟨i, rfl⟩)
  choose q hq ok using each
  exact ⟨q, hq, ok⟩

lemma combineRails {n : ℕ} {α : Type} {v : List (α → Bool)} {k d r : ℕ}
    (f : (Fin n → Bool) → Bool) (C : Circuit) (hC : FanInTwo C)
    (rep : ∀ x : Fin n → Bool, k ≤ weight x → weight x ≤ k+d → C.eval (List.ofFn x) = f x)
    (p q : Fin n → α → Bool) (hp : ∀ i, p i ∈ v) (hq : ∀ i, q i ∈ v)
    (hf : (fun _ : α => false) ∈ v) (ht : (fun _ : α => true) ∈ v)
    (ok : ∀ i, GoodNeg k d r f p i (q i)) :
    Build v (combineCost n C.size) (fun w => ∃ h ∈ w, GoodAt k d r f p h) := by
  let upper : α → Bool := fun z => decide (k+d+1 ≤ weight (realize p z))
  have hu : Build v (thresholdCost n) (fun w => upper ∈ w) := weightThreshold p hp hf ht _
  rw [combineCost, Nat.add_assoc]
  refine buildBind (buildKeep hu) ?_
  intro w ⟨hu, keep⟩
  refine buildBind (buildKeep (buildDual C hC p q (fun i => keep _ (hp i))
    (fun i => keep _ (hq i)) (keep _ hf) (keep _ ht))) ?_
  intro u ⟨⟨h, hh, how⟩, keepu⟩
  refine buildMono (buildBin upper h (keepu _ hu) hh true) ?_
  intro s hs
  change (fun z => upper z || h z) ∈ s at hs
  refine ⟨_, hs, ?_, ?_⟩
  · intro z hz
    rcases hz with habove | ⟨hlo, hhi, close, hyes⟩
    · have hup : upper z = true := decide_eq_true (by omega)
      simp [hup]
    · have hout : h z = true := by
        refine how z (realize p z) true (fun _ ha => ha) ?_ ((rep _ hlo hhi).trans hyes)
        intro i hi
        have hzero : p i z = false := by
          cases e : p i z <;> simp_all [realize]
        exact (ok i).1 z ⟨hlo, hhi, close, hyes⟩ hzero
      simp [hout]
  · rintro z ⟨hlo, hhi, hno⟩
    have hup : upper z = false := decide_eq_false (by omega)
    have hout : h z = false := by
      refine how z (realize p z) false (fun _ ha => ha) ?_ ((rep _ hlo hhi).trans hno)
      intro i hi
      have hone : p i z = true := by
        cases e : p i z <;> simp_all [realize]
      exact (ok i).2 z ⟨hlo, hhi, hno⟩ hone
    simp [hup, hout]

-- The recursive calls share a fuel bound. An absent literal consumes a unit of
-- fuel on positive inputs, while present literals leave negative inputs unchanged.
lemma buildBand {n : ℕ} {α : Type} (k d r : ℕ) (f : (Fin n → Bool) → Bool)
    (inc : IncreasingOnBand k d f) (C : Circuit) (hC : FanInTwo C)
    (rep : ∀ x : Fin n → Bool, k ≤ weight x → weight x ≤ k+d → C.eval (List.ofFn x) = f x)
    (v : List (α → Bool)) (p : Fin n → α → Bool) (hp : ∀ i, p i ∈ v)
    (hf : (fun _ : α => false) ∈ v) (ht : (fun _ : α => true) ∈ v) :
    Build v ((n+1)^r * leafCost n C.size) (fun w => ∃ h ∈ w, GoodAt k d r f p h) := by
  induction r generalizing v p with
  | zero =>
    rw [pow_zero, one_mul, leafCost]
    have hr := allNegRails (v := v) (a := thresholdCost n) (k := k) (d := d) (r := 0) f p
      (fun w keep i => by
        let p' := setBit p i (fun _ => false)
        have hp' := setBit_mem p (fun j => keep _ (hp j)) i false (keep _ hf)
        refine buildMono (weightThreshold p' hp' (keep _ hf) (keep _ ht) (k+d)) ?_
        intro u hu
        refine ⟨_, hu, ?_⟩
        simpa only [p', realize_set] using goodNeg_base k d f p i)
    refine buildBind (buildKeep hr) ?_
    rintro w ⟨⟨q, hq, ok⟩, keep⟩
    exact combineRails f C hC rep p q (fun i => keep _ (hp i)) hq (keep _ hf) (keep _ ht) ok
  | succ r ih =>
    let a := (n+1)^r * leafCost n C.size
    have hr := allNegRails (v := v) (a := a) (k := k) (d := d) (r := r+1) f p
      (fun w keep i => by
        let p' := setBit p i (fun _ => true)
        have hp' := setBit_mem p (fun j => keep _ (hp j)) i true (keep _ ht)
        refine buildMono (ih w p' hp' (keep _ hf) (keep _ ht)) ?_
        rintro u ⟨q, hq, good⟩
        exact ⟨q, hq, goodNeg_succ k d r f inc p i q good⟩)
    have H : Build v (n*a + combineCost n C.size) (fun w => ∃ h ∈ w, GoodAt k d (r+1) f p h) := by
      refine buildBind (buildKeep hr) ?_
      rintro w ⟨⟨q, hq, ok⟩, keep⟩
      exact combineRails f C hC rep p q (fun i => keep _ (hp i)) hq (keep _ hf) (keep _ ht) ok
    refine buildWeaken H ?_
    have ha : combineCost n C.size ≤ a := by
      calc
        combineCost n C.size ≤ leafCost n C.size := by simp [leafCost]
        _ = 1 * leafCost n C.size := (one_mul _).symm
        _ ≤ a := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (by positivity))
    calc
      n*a + combineCost n C.size ≤ n*a + a := Nat.add_le_add_left ha _
      _ = (n+1)^(r+1) * leafCost n C.size := by
        simp only [a, pow_succ]
        ring

lemma finishValue {n k d : ℕ} (f : (Fin n → Bool) → Bool) (h : (Fin n → Bool) → Bool)
    (good : GoodAt k d d f (fun i x => x i) h) (x : Fin n → Bool) :
    (decide (k ≤ weight x) && h x) =
      (decide (k+d < weight x) || (decide (k ≤ weight x) && f x)) := by
  change (∀ z, k+d < weight z ∨ PositiveAt k d d f z → h z = true) ∧
    (∀ z, NegativeAt k d f z → h z = false) at good
  by_cases hlo : k ≤ weight x
  · by_cases hhi : k+d < weight x
    · simp [hlo, hhi, good.1 x (Or.inl hhi)]
    · cases e : f x
      · have hh := good.2 x ⟨hlo, by omega, e⟩
        simp [hlo, hhi, hh]
      · have hh := good.1 x (Or.inr ⟨hlo, by omega, by omega, e⟩)
        simp [hlo, hhi, hh]
  · have hhi : ¬ (k+d < weight x) := by omega
    simp [hlo, hhi]

lemma bandCircuit {n k d g : ℕ} (f : (Fin n → Bool) → Bool) (inc : IncreasingOnBand k d f)
    (C : Circuit) (hC : FanInTwo C) (hc : C.size ≤ g)
    (rep : ∀ x : Fin n → Bool, k ≤ weight x → weight x ≤ k+d → C.eval (List.ofFn x) = f x) :
    ∃ D : Circuit, Monotone2 D ∧ D.size ≤ (n+1)^d * ((n+2)^3 + 2*(g+d+2)) ∧
      ∀ x : Fin n → Bool, D.eval (List.ofFn x) =
        (decide (k+d < weight x) || (decide (k ≤ weight x) && f x)) := by
  let α := Fin n → Bool
  let p : Fin n → α → Bool := fun i x => x i
  let v := List.ofFn p
  let lo : α → Bool := fun x => decide (k ≤ weight x)
  let target : α → Bool := fun x => decide (k+d < weight x) || (lo x && f x)
  have hp : ∀ i, p i ∈ v := fun i => List.mem_ofFn.mpr ⟨i, rfl⟩
  have init : Build v (1+1) (fun w => (fun _ : α => false) ∈ w ∧ (fun _ : α => true) ∈ w ∧
      ∀ i, p i ∈ w) := by
    refine buildBind (buildKeep (buildConst (v := v) false)) ?_
    rintro w ⟨hf, keep⟩
    refine buildMono (buildKeep (buildConst (v := w) true)) ?_
    rintro u ⟨ht, keepu⟩
    exact ⟨keepu _ hf, ht, fun i => keepu _ (keep _ (hp i))⟩
  have H : Build v ((1+1) + ((n+1)^d * leafCost n C.size + (thresholdCost n + 1)))
      (fun w => target ∈ w) := by
    refine buildBind init ?_
    rintro w ⟨hf, ht, hp⟩
    refine buildBind (buildKeep (buildBand k d d f inc C hC rep w p hp hf ht)) ?_
    rintro u ⟨⟨h, hh, good⟩, keep⟩
    have Hlo : Build u (thresholdCost n) (fun s => lo ∈ s) :=
      weightThreshold p (fun i => keep _ (hp i)) (keep _ hf) (keep _ ht) k
    refine buildBind (buildKeep Hlo) ?_
    rintro s ⟨hlo, keeps⟩
    refine buildMono (buildBin lo h hlo (keeps _ hh) false) ?_
    intro l hl
    change (fun x => lo x && h x) ∈ l at hl
    have eq : (fun x => lo x && h x) = target := funext (finishValue f h good)
    rwa [eq] at hl
  refine buildCircuit (p := target) (buildWeaken H ?_)
  have slack : thresholdCost n + 3 ≤ (n+1)^d * (thresholdCost n + 3) := by
    calc
      thresholdCost n + 3 = 1 * (thresholdCost n + 3) := (one_mul _).symm
      _ ≤ (n+1)^d * (thresholdCost n + 3) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (by positivity))
  have total : leafCost n C.size + (thresholdCost n + 3) ≤ (n+2)^3 + 2*(g+d+2) := by
    have h : n * thresholdCost n + 2 * thresholdCost n ≤ (n+2)^3 := by
      unfold thresholdCost
      nlinarith
    unfold leafCost combineCost
    omega
  calc
    (1+1) + ((n+1)^d * leafCost n C.size + (thresholdCost n + 1))
        = (n+1)^d * leafCost n C.size + (thresholdCost n + 3) := by omega
    _ ≤ (n+1)^d * leafCost n C.size + (n+1)^d * (thresholdCost n + 3) := Nat.add_le_add_left slack _
    _ = (n+1)^d * (leafCost n C.size + (thresholdCost n + 3)) := (Nat.mul_add _ _ _).symm
    _ ≤ (n+1)^d * ((n+2)^3 + 2*(g+d+2)) := Nat.mul_le_mul_left _ total

end PEqualNP.Outside.L_lib_3420_aux

theorem PEqualNP.Outside.L_lib_3420 :
    ∀ (n k d g : ℕ) (f : (Fin n → Bool) → Bool),
      (∀ x y : Fin n → Bool, k ≤ (Finset.univ.filter (fun i => x i = true)).card → (Finset.univ.filter (fun i => x i = true)).card ≤ k + d → k ≤ (Finset.univ.filter (fun i => y i = true)).card → (Finset.univ.filter (fun i => y i = true)).card ≤ k + d →
        (∀ i, x i = true → y i = true) → f x = true → f y = true) →
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ g ∧
        ∀ x : Fin n → Bool, k ≤ (Finset.univ.filter (fun i => x i = true)).card → (Finset.univ.filter (fun i => x i = true)).card ≤ k + d → C.eval (List.ofFn x) = f x) →
      ∃ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 D ∧
        D.size ≤ (n + 1) ^ d * ((n + 2) ^ 3 + 2 * (g + d + 2)) ∧
        ∀ x : Fin n → Bool, D.eval (List.ofFn x) = (decide (k + d < (Finset.univ.filter (fun i => x i = true)).card) || (decide (k ≤ (Finset.univ.filter (fun i => x i = true)).card) && f x)) := by
  rintro n k d g f inc ⟨C, hC, hc, rep⟩
  exact PEqualNP.Outside.L_lib_3420_aux.bandCircuit f inc C hC hc rep
