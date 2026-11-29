import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2054

open PEqualNP.CircuitLowerBounds Finset

section circ

variable {X : Type*} {n : ℕ} {inp : X → List Bool}

def val (inp : X → List Bool) (gs : List Gate) (A : X) (w : ℕ) : Bool :=
  ((Circuit.mk gs 0).wires (inp A)).getD w false

def Good (n : ℕ) (gs : List Gate) : Prop :=
  (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) ∧
  ∀ j < gs.length, ∀ i ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, i < n + j

def R (n : ℕ) (inp : X → List Bool) (gs : List Gate) (w : ℕ) (P : X → Prop) : Prop :=
  w < n + gs.length ∧ ∀ A, (val inp gs A w = true ↔ P A)

theorem wsnoc (gs : List Gate) (g : Gate) (x : List Bool) :
    (Circuit.mk (gs ++ [g]) 0).wires x = (Circuit.mk gs 0).wires x ++
      [g.op.eval (g.inputs.map fun i => ((Circuit.mk gs 0).wires x).getD i false)] := by
  simp [Circuit.wires, List.foldl_append]

theorem wlen (gs : List Gate) (x : List Bool) :
    ((Circuit.mk gs 0).wires x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [Circuit.wires]
  | append_singleton gs g ih => rw [wsnoc]; simp [ih]; omega

variable (hl : ∀ A, (inp A).length = n)
include hl

theorem vapp (gs : List Gate) (A : X) (w : ℕ) (hw : w < n + gs.length) :
    ∀ e, val inp (gs ++ e) A w = val inp gs A w := by
  intro e
  induction e using List.reverseRecOn with
  | nil => simp
  | append_singleton e g ih =>
    simp only [val] at ih ⊢
    rw [← List.append_assoc, wsnoc, List.getD_append _ _ _ _ (by rw [wlen, hl]; simp; omega)]
    exact ih

theorem vsnoc (gs : List Gate) (g : Gate) (A : X) :
    val inp (gs ++ [g]) A (n + gs.length) = g.op.eval (g.inputs.map fun i => val inp gs A i) := by
  simp only [val]
  rw [wsnoc, List.getD_append_right _ _ _ _ (by rw [wlen, hl])]
  simp [wlen, hl]

theorem rapp {gs : List Gate} {w : ℕ} {P : X → Prop} (h : R n inp gs w P) (e : List Gate) :
    R n inp (gs ++ e) w P :=
  ⟨by have := h.1; simp; omega, fun A => by rw [vapp hl gs A w h.1 e]; exact h.2 A⟩

omit hl in
theorem rcongr {gs : List Gate} {w : ℕ} {P P' : X → Prop} (h : R n inp gs w P)
    (e : ∀ A, P A ↔ P' A) : R n inp gs w P' :=
  ⟨h.1, fun A => (h.2 A).trans (e A)⟩

theorem rstep (gs : List Gate) (hG : Good n gs) (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (u v : ℕ) (P Q : X → Prop) (hu : R n inp gs u P) (hv : R n inp gs v Q) :
    Good n (gs ++ [⟨op, [u, v]⟩]) ∧ R n inp (gs ++ [⟨op, [u, v]⟩]) (n + gs.length)
      (fun A => op.eval [val inp gs A u, val inp gs A v] = true) := by
  refine ⟨⟨fun g' hg' => ?_, fun j hj i hi => ?_⟩, by simp, fun A => by rw [vsnoc hl]; rfl⟩
  · rcases List.mem_append.1 hg' with h | h
    · exact hG.1 g' h
    · rw [List.mem_singleton.1 h]
      exact ⟨by rcases hop with h | h <;> simp [h], by simp⟩
  · simp at hj
    rcases Nat.lt_or_ge j gs.length with h | h
    · rw [List.getD_append _ _ _ _ h] at hi; exact hG.2 j h i hi
    · have : j = gs.length := by omega
      subst this
      rw [List.getD_append_right _ _ _ _ le_rfl] at hi
      simp at hi
      rcases hi with rfl | rfl
      · exact hu.1
      · exact hv.1

theorem sp {β : Type*} (L : List β) (u v : β → ℕ) (f g : β → X → Prop) :
    ∀ (gs : List Gate) (z : ℕ) (Q0 : X → Prop), Good n gs → R n inp gs z Q0 →
    (∀ b, R n inp gs (u b) (f b)) → (∀ b, R n inp gs (v b) (g b)) →
    ∃ e : List Gate, e.length = 2 * L.length ∧ Good n (gs ++ e) ∧
      ∃ w, R n inp (gs ++ e) w (fun A => Q0 A ∨ ∃ b ∈ L, f b A ∧ g b A) := by
  induction L with
  | nil =>
    intro gs z Q0 hG hz _ _
    exact ⟨[], rfl, by simpa using hG, z, rcongr (by simpa using hz) (fun A => by simp)⟩
  | cons b L ih =>
    intro gs z Q0 hG hz hu hv
    obtain ⟨G1, R1⟩ := rstep hl gs hG GateOp.and (Or.inl rfl) (u b) (v b) _ _ (hu b) (hv b)
    obtain ⟨G2, R2⟩ := rstep hl _ G1 GateOp.or (Or.inr rfl) z (n + gs.length) _ _ (rapp hl hz _) R1
    have ee : ∀ e, gs ++ [⟨GateOp.and, [u b, v b]⟩] ++
        [⟨GateOp.or, [z, n + gs.length]⟩] ++ e =
        gs ++ (⟨GateOp.and, [u b, v b]⟩ :: ⟨GateOp.or, [z, n + gs.length]⟩ :: e) := by
      intro e; simp
    obtain ⟨e, he, G3, w, hw⟩ := ih _ _ (fun A => Q0 A ∨ (f b A ∧ g b A)) G2
      (rcongr R2 (fun A => by
        simp only [GateOp.eval, List.any_cons, List.any_nil, List.all_cons, List.all_nil, id,
          Bool.or_false, Bool.and_true, Bool.or_eq_true, Bool.and_eq_true]
        rw [vapp hl gs A z hz.1, (hz.2 A), (R1.2 A)]
        simp only [GateOp.eval, List.all_cons, List.all_nil, id, Bool.and_true, Bool.and_eq_true]
        rw [(hu b).2 A, (hv b).2 A]))
      (fun b' => rapp hl (rapp hl (hu b') _) _) (fun b' => rapp hl (rapp hl (hv b') _) _)
    rw [ee] at G3 hw
    refine ⟨_, by simp [he]; ring, G3, w, rcongr hw (fun A => ?_)⟩
    simp only [List.mem_cons, exists_eq_or_imp]
    tauto

theorem mt {κ β : Type*} (L : κ → List β) (u v : κ → β → ℕ) (f g : κ → β → X → Prop) (K : List κ) :
    ∀ (gs : List Gate) (z : ℕ), Good n gs → R n inp gs z (fun _ => False) →
    (∀ c b, R n inp gs (u c b) (f c b)) → (∀ c b, R n inp gs (v c b) (g c b)) →
    ∃ e : List Gate, e.length = (K.map fun c => 2 * (L c).length).sum ∧ Good n (gs ++ e) ∧
      ∀ c ∈ K, ∃ w, R n inp (gs ++ e) w (fun A => ∃ b ∈ L c, f c b A ∧ g c b A) := by
  induction K with
  | nil => intro gs z hG _ _ _; exact ⟨[], rfl, by simpa using hG, by simp⟩
  | cons c K ih =>
    intro gs z hG hz hu hv
    obtain ⟨e1, he1, G1, w, hw⟩ := sp hl (L c) (u c) (v c) (f c) (g c) gs z _ hG hz (hu c) (hv c)
    obtain ⟨e2, he2, G2, h2⟩ := ih (gs ++ e1) z G1 (rapp hl hz e1)
      (fun c b => rapp hl (hu c b) e1) (fun c b => rapp hl (hv c b) e1)
    refine ⟨e1 ++ e2, by simp [he1, he2], by simpa using G2, ?_⟩
    intro c' hc'
    rcases List.mem_cons.1 hc' with rfl | hc'
    · have := rapp hl hw e2
      rw [List.append_assoc] at this
      exact ⟨w, rcongr this (fun A => by simp)⟩
    · obtain ⟨w', hw'⟩ := h2 c' hc'
      exact ⟨w', by rw [← List.append_assoc]; exact hw'⟩

theorem lay {S β : Type*} [Fintype S] (gs0 : List Gate) (z : ℕ) (hG : Good n gs0)
    (hz : R n inp gs0 z (fun _ => False))
    (P : ℕ → S → X → Prop) (b0 : S → ℕ) (h0 : ∀ s, R n inp gs0 (b0 s) (P 0 s))
    (L : ℕ → S → List β) (π : ℕ → β → S) (G : ℕ → β → X → Prop) (γ : ℕ → β → ℕ) (m : ℕ)
    (hγ : ∀ t < m, ∀ b, R n inp gs0 (γ t b) (G t b))
    (hrec : ∀ t < m, ∀ s A, P (t+1) s A ↔ ∃ b ∈ L t s, P t (π t b) A ∧ G t b A) :
    ∃ e, Good n (gs0 ++ e) ∧ e.length = ∑ t ∈ range m, ∑ s, 2 * (L t s).length ∧
      ∃ Wf : ℕ → S → ℕ, ∀ t ≤ m, ∀ s, R n inp (gs0 ++ e) (Wf t s) (P t s) := by
  induction m with
  | zero =>
    refine ⟨[], by simpa using hG, by simp, fun _ => b0, fun t ht s => ?_⟩
    obtain rfl : t = 0 := by omega
    simpa using h0 s
  | succ m ih =>
    obtain ⟨e, G1, he, Wf, hW⟩ := ih (fun t ht => hγ t (by omega)) (fun t ht => hrec t (by omega))
    obtain ⟨e2, he2, G2, h2⟩ := mt hl (L m) (fun _ b => Wf m (π m b)) (fun _ b => γ m b)
      (fun _ b => P m (π m b)) (fun _ b => G m b) (univ : Finset S).toList (gs0 ++ e) z G1
      (rapp hl hz e) (fun _ b => hW m le_rfl _) (fun _ b => rapp hl (hγ m (by omega) b) e)
    choose W hW2 using fun s => h2 s (mem_toList.2 (mem_univ s))
    refine ⟨e ++ e2, by simpa using G2, ?_, fun t => if t = m+1 then W else Wf t, fun t ht s => ?_⟩
    · rw [List.length_append, he, he2, sum_range_succ, sum_map_toList]
    · by_cases htm : t = m+1
      · subst htm
        simp only [ite_true]
        rw [← List.append_assoc]
        exact rcongr (hW2 s) (fun A => (hrec m (by omega) s A).symm)
      · simp only [htm, ite_false]
        rw [← List.append_assoc]
        exact rapp hl (hW t (by omega) s) e2

end circ

section alg

variable {k h : ℕ} (H : Fin h → Fin k → Fin 3)

def ss (t : ℕ) (l : Bool) (x : Fin k → Fin 3) (j : Fin h) : Fin 3 :=
  ∑ i : Fin k, if decide (i.val < t) = l then H j i * x i else 0

def live (t : ℕ) : Finset (Fin h → Fin 3) :=
  (univ.image (ss H t true)) ∩ (univ.image (ss H t false))

def cm (t : ℕ) (a : Fin 3) (j : Fin h) : Fin 3 := ∑ i : Fin k, if i.val = t then H j i * a else 0

theorem sT (t : ℕ) (x : Fin k → Fin 3) (j : Fin h) :
    ss H t true x j = ∑ i, if i.val < t then H j i * x i else 0 := by simp [ss]

theorem sF (t : ℕ) (x : Fin k → Fin 3) (j : Fin h) :
    ss H t false x j = ∑ i, if i.val < t then 0 else H j i * x i := by
  simp only [ss]; congr 1; funext i; by_cases hi : i.val < t <;> simp [hi]

theorem sadd (t : ℕ) (x : Fin k → Fin 3) (j : Fin h) :
    ss H t true x j + ss H t false x j = ss H k true x j := by
  rw [sT, sF, sT, ← sum_add_distrib]; congr 1; funext i
  by_cases hi : i.val < t <;> simp [hi, i.isLt]

theorem locT (t : ℕ) {x y : Fin k → Fin 3} (hxy : ∀ i : Fin k, i.val < t → x i = y i) :
    ss H t true x = ss H t true y := by
  funext j; rw [sT, sT]; congr 1; funext i
  by_cases hi : i.val < t <;> simp [hi, hxy i]

theorem locF (t : ℕ) {x y : Fin k → Fin 3} (hxy : ∀ i : Fin k, t ≤ i.val → x i = y i) :
    ss H t false x = ss H t false y := by
  funext j; rw [sF, sF]; congr 1; funext i
  by_cases hi : i.val < t
  · simp [hi]
  · simp [hi, hxy i (by omega)]

theorem sucT (t : ℕ) (ht : t < k) (x : Fin k → Fin 3) (j : Fin h) :
    ss H (t+1) true x j = ss H t true x j + cm H t (x ⟨t, ht⟩) j := by
  simp only [sT, cm, ← sum_add_distrib]; congr 1; funext i
  by_cases h2 : i.val = t
  · have : i = ⟨t, ht⟩ := Fin.ext h2
    subst this; simp
  · by_cases h1 : i.val < t
    · simp [h1, h2, show i.val < t+1 by omega]
    · simp [h1, h2, show ¬ i.val < t+1 by omega]

theorem sucF (t : ℕ) (ht : t < k) (x : Fin k → Fin 3) (j : Fin h) :
    ss H t false x j = cm H t (x ⟨t, ht⟩) j + ss H (t+1) false x j := by
  simp only [sF, cm, ← sum_add_distrib]; congr 1; funext i
  by_cases h2 : i.val = t
  · have : i = ⟨t, ht⟩ := Fin.ext h2
    subst this; simp
  · by_cases h1 : i.val < t
    · simp [h1, h2, show i.val < t+1 by omega]
    · simp [h1, h2, show ¬ i.val < t+1 by omega]

theorem two (t : ℕ) (l : Bool) (x : Fin k → Fin 3) (j : Fin h) :
    ss H t l (fun i => 2 * x i) j = 2 * ss H t l x j := by
  simp only [ss, mul_sum]; refine sum_congr rfl fun i _ => ?_
  split_ifs
  · exact mul_left_comm _ _ _
  · simp

theorem f3a : ∀ p q : Fin 3, p + q = 0 → p = 2 * q := by decide

theorem f3b : ∀ p : Fin 3, p + 2 * p = 0 := by decide

theorem mem_live (t : ℕ) (s : Fin h → Fin 3) :
    s ∈ live H t ↔ (∃ x, ss H t true x = s) ∧ ∃ x, ss H t false x = s := by
  simp [live]

theorem zlive (t : ℕ) : (0 : Fin h → Fin 3) ∈ live H t := by
  rw [mem_live]; exact ⟨⟨0, by funext j; simp [ss]⟩, ⟨0, by funext j; simp [ss]⟩⟩

theorem L1 (t : ℕ) (x : Fin k → Fin 3) (hx : ∀ j, ss H k true x j = 0) :
    ss H t true x ∈ live H t := by
  rw [mem_live]; refine ⟨⟨x, rfl⟩, fun i => 2 * x i, ?_⟩
  funext j; rw [two]; exact (f3a _ _ (by rw [sadd]; exact hx j)).symm

theorem negL (t : ℕ) (s : Fin h → Fin 3) (hs : s ∈ live H t) :
    ∃ z, ∀ j, s j + ss H t false z j = 0 := by
  obtain ⟨-, z, rfl⟩ := (mem_live H t s).1 hs
  exact ⟨fun i => 2 * z i, fun j => by rw [two]; exact f3b _⟩

theorem L2 (t : ℕ) (s : Fin h → Fin 3) (hs : s ∈ live H t) (x : Fin k → Fin 3)
    (hx : ss H t true x = s) :
    ∃ y, (∀ j, ss H k true y j = 0) ∧ ∀ i : Fin k, i.val < t → y i = x i := by
  obtain ⟨z, hz⟩ := negL H t s hs
  refine ⟨fun i => if i.val < t then x i else z i, fun j => ?_, fun i hi => if_pos hi⟩
  rw [← sadd H t _ j, locT H t (y := x) (fun i hi => if_pos hi),
    locF H t (y := z) (fun i hi => if_neg (by omega)), hx]
  exact hz j

theorem L3 (t : ℕ) (s : Fin h → Fin 3) (hs : s ∈ live H t) (x : Fin k → Fin 3)
    (hx : ∀ j, s j + ss H t false x j = 0) :
    ∃ y, (∀ j, ss H k true y j = 0) ∧ ∀ i : Fin k, t ≤ i.val → y i = x i := by
  obtain ⟨⟨z, rfl⟩, -⟩ := (mem_live H t s).1 hs
  refine ⟨fun i => if i.val < t then z i else x i, fun j => ?_, fun i hi => if_neg (by omega)⟩
  rw [← sadd H t _ j, locT H t (y := z) (fun i hi => if_pos hi),
    locF H t (y := x) (fun i hi => if_neg (by omega))]
  exact hx j

def P (t : ℕ) (s : Fin h → Fin 3) (A : Fin k → Fin 3 → Bool) : Prop :=
  s ∈ live H t ∧ ∃ x, (∀ i : Fin k, i.val < t → A i (x i) = true) ∧ ss H t true x = s

def Q (t : ℕ) (s : Fin h → Fin 3) (A : Fin k → Fin 3 → Bool) : Prop :=
  s ∈ live H t ∧ ∃ x, (∀ i : Fin k, t ≤ i.val → A i (x i) = true) ∧ ∀ j, s j + ss H t false x j = 0

def T (t : ℕ) : Finset ((Fin h → Fin 3) × Fin 3) :=
  univ.filter (fun b => b.1 ∈ live H t ∧ b.1 + cm H t b.2 ∈ live H (t+1))

def G (t : ℕ) (b : (Fin h → Fin 3) × Fin 3) (A : Fin k → Fin 3 → Bool) : Prop :=
  ∃ ht : t < k, A ⟨t, ht⟩ b.2 = true

theorem fw (t : ℕ) (ht : t < k) (s : Fin h → Fin 3) (A : Fin k → Fin 3 → Bool) :
    P H (t+1) s A ↔ ∃ b ∈ ((T H t).filter (fun b => b.1 + cm H t b.2 = s)).toList,
      P H t b.1 A ∧ G t b A := by
  simp only [mem_toList, mem_filter, T, mem_univ, true_and]
  constructor
  · rintro ⟨hs, x, hfit, hx⟩
    obtain ⟨y, hy, hyx⟩ := L2 H _ s hs x hx
    have e1 : ss H t true x + cm H t (x ⟨t, ht⟩) = s := by
      rw [← hx]; funext j; rw [Pi.add_apply, sucT H t ht]
    have m1 : ss H t true x ∈ live H t := by
      rw [locT H t (y := y) (fun i hi => (hyx i (by omega)).symm)]; exact L1 H t y hy
    refine ⟨(ss H t true x, x ⟨t, ht⟩), ⟨⟨m1, by rw [e1]; exact hs⟩, e1⟩,
      ⟨m1, x, fun i hi => hfit i (by omega), rfl⟩, ht, hfit _ (by simp)⟩
  · rintro ⟨b, ⟨⟨-, hb2⟩, hb3⟩, ⟨-, x, hfit, hx⟩, _, ha⟩
    refine ⟨hb3 ▸ hb2, fun i => if i.val = t then b.2 else x i, fun i hi => ?_, ?_⟩
    · by_cases e : i.val = t
      · have : i = ⟨t, ht⟩ := Fin.ext e
        subst this; simpa using ha
      · simp only [e, if_false]; exact hfit i (by omega)
    · rw [← hb3, ← hx]; funext j
      rw [Pi.add_apply, sucT H t ht]
      simp only [if_pos]
      rw [locT H t (y := x) (fun i hi => if_neg (by omega))]

theorem bw (t : ℕ) (ht : t < k) (r : Fin h → Fin 3) (A : Fin k → Fin 3 → Bool) :
    Q H t r A ↔ ∃ b ∈ ((T H t).filter (fun b => b.1 = r)).toList,
      Q H (t+1) (b.1 + cm H t b.2) A ∧ G t b A := by
  simp only [mem_toList, mem_filter, T, mem_univ, true_and]
  constructor
  · rintro ⟨hr, x, hfit, hx⟩
    obtain ⟨y, hy, hyx⟩ := L3 H _ r hr x hx
    have e1 : ss H t true y = r := by
      funext j
      have a1 := sadd H t y j
      rw [hy j, locF H t (y := x) hyx] at a1
      have a2 := hx j
      exact add_right_cancel (a1.trans a2.symm)
    have m1 : r + cm H t (x ⟨t, ht⟩) ∈ live H (t+1) := by
      have : r + cm H t (x ⟨t, ht⟩) = ss H (t+1) true y := by
        funext j; rw [sucT H t ht, ← e1, hyx _ (by simp)]; rfl
      rw [this]; exact L1 H _ y hy
    refine ⟨(r, x ⟨t, ht⟩), ⟨⟨hr, m1⟩, rfl⟩, ⟨m1, x, fun i hi => hfit i (by omega), fun j => ?_⟩,
      ht, hfit _ (by simp)⟩
    rw [Pi.add_apply, add_assoc, ← sucF H t ht]; exact hx j
  · rintro ⟨b, ⟨⟨hb1, -⟩, rfl⟩, ⟨-, x, hfit, hx⟩, _, ha⟩
    refine ⟨hb1, fun i => if i.val = t then b.2 else x i, fun i hi => ?_, fun j => ?_⟩
    · by_cases e : i.val = t
      · have : i = ⟨t, ht⟩ := Fin.ext e
        subst this; simpa using ha
      · simp only [e, if_false]; exact hfit i (by omega)
    · rw [sucF H t ht, locF H (t+1) (y := x) (fun i hi => if_neg (by omega))]
      simp only [if_pos]
      rw [← add_assoc]; exact hx j

theorem pinL (i : Fin k) (a : Fin 3) (A : Fin k → Fin 3 → Bool) :
    (∃ x, (∀ j, ss H k true x j = 0) ∧ x i = a ∧ ∀ j, j ≠ i → A j (x j) = true) ↔
    ∃ b ∈ ((T H i.val).filter (fun b => b.2 = a)).toList,
      P H i.val b.1 A ∧ Q H (i.val+1) (b.1 + cm H i.val b.2) A := by
  simp only [mem_toList, mem_filter, T, mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, hxi, hfit⟩
    have e1 : ss H i.val true x + cm H i.val a = ss H (i.val+1) true x := by
      funext j; rw [Pi.add_apply, sucT H i.val i.isLt, ← hxi]
    refine ⟨(ss H i.val true x, a), ⟨⟨L1 H _ x hx, by rw [e1]; exact L1 H _ x hx⟩, rfl⟩,
      ⟨L1 H _ x hx, x, fun j hj => hfit j (fun e => by rw [e] at hj; omega), rfl⟩,
      by rw [e1]; exact L1 H _ x hx, x, fun j hj => hfit j (fun e => by rw [e] at hj; omega),
      fun j => by rw [e1, sadd]; exact hx j⟩
  · rintro ⟨b, ⟨-, rfl⟩, ⟨-, x, hfx, hx⟩, ⟨-, y, hfy, hy⟩⟩
    refine ⟨fun j => if j.val < i.val then x j else if j.val = i.val then b.2 else y j,
      fun j => ?_, by simp, fun j hj => ?_⟩
    · rw [← sadd H i.val _ j, sucF H i.val i.isLt, locT H i.val (y := x) (fun l hl => if_pos hl),
        locF H (i.val+1) (y := y) (fun l hl => by rw [if_neg (by omega), if_neg (by omega)]), hx]
      simp only [lt_irrefl, if_false, if_pos]
      rw [← add_assoc]; exact hy j
    · have : j.val ≠ i.val := fun e => hj (Fin.ext e)
      by_cases hj1 : j.val < i.val
      · simp only [hj1, if_true]; exact hfx j hj1
      · simp only [hj1, this, if_false]; exact hfy j (by omega)

theorem cutL (t : ℕ) (s : Fin h → Fin 3) (A : Fin k → Fin 3 → Bool) :
    (∃ x, (∀ j, ss H k true x j = 0) ∧ (∀ i, A i (x i) = true) ∧ ss H t true x = s) ↔
    ∃ b ∈ ((live H t).filter (fun b => b = s)).toList, P H t b A ∧ Q H t b A := by
  simp only [mem_toList, mem_filter]
  constructor
  · rintro ⟨x, hx, hfit, rfl⟩
    exact ⟨_, ⟨L1 H t x hx, rfl⟩, ⟨L1 H t x hx, x, fun i _ => hfit i, rfl⟩,
      ⟨L1 H t x hx, x, fun i _ => hfit i, fun j => by rw [sadd]; exact hx j⟩⟩
  · rintro ⟨b, ⟨-, rfl⟩, ⟨-, x, hfx, hx⟩, ⟨-, y, hfy, hy⟩⟩
    refine ⟨fun i => if i.val < t then x i else y i, fun j => ?_, fun i => ?_, ?_⟩
    · rw [← sadd H t _ j, locT H t (y := x) (fun l hl => if_pos hl),
        locF H t (y := y) (fun l hl => if_neg (by omega)), hx]
      exact hy j
    · by_cases hi : i.val < t
      · simp only [hi, if_true]; exact hfx i hi
      · simp only [hi, if_false]; exact hfy i (by omega)
    · rw [locT H t (y := x) (fun l hl => if_pos hl), hx]

theorem P0 (s : Fin h → Fin 3) (A : Fin k → Fin 3 → Bool) : P H 0 s A ↔ s = 0 := by
  constructor
  · rintro ⟨-, x, -, rfl⟩; funext j; simp [ss]
  · rintro rfl; exact ⟨zlive H 0, 0, fun i hi => absurd hi (by omega), by funext j; simp [ss]⟩

theorem Qk (s : Fin h → Fin 3) (A : Fin k → Fin 3 → Bool) : Q H k s A ↔ s = 0 := by
  have e : ∀ x j, ss H k false x j = 0 := fun x j => by simp [ss]
  constructor
  · rintro ⟨-, x, -, hx⟩; funext j; have := hx j; rw [e, add_zero] at this; exact this
  · rintro rfl; exact ⟨zlive H k, 0, fun i hi => absurd i.isLt (by omega), fun j => by simp [e]⟩

theorem cntT (t : ℕ) : (T H t).card ≤ 3 * min (live H t).card (live H (t+1)).card := by
  rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))]
  have : ∀ a : Fin 3, ((T H t).filter (fun b => b.2 = a)).card ≤
      min (live H t).card (live H (t+1)).card := by
    intro a
    apply le_min
    · apply card_le_card_of_injOn Prod.fst
      · intro b hb; simp only [mem_coe, mem_filter, T, mem_univ, true_and] at hb; exact hb.1.1
      · intro b hb b' hb' e
        simp only [mem_coe, mem_filter] at hb hb'
        exact Prod.ext e (hb.2.trans hb'.2.symm)
    · apply card_le_card_of_injOn (fun b => b.1 + cm H t b.2)
      · intro b hb; simp only [mem_coe, mem_filter, T, mem_univ, true_and] at hb; exact hb.1.2
      · intro b hb b' hb' e
        simp only [mem_coe, mem_filter] at hb hb'
        have e2 : b.2 = b'.2 := hb.2.trans hb'.2.symm
        simp only [e2] at e
        exact Prod.ext (add_right_cancel e) e2
  calc _ ≤ ∑ a : Fin 3, min (live H t).card (live H (t+1)).card := sum_le_sum fun a _ => this a
    _ = _ := by simp

end alg

section fin

variable {k h : ℕ} (H : Fin h → Fin k → Fin 3)

def inp (A : Fin k → Fin 3 → Bool) : List Bool :=
  ((List.finRange k).flatMap (fun i => List.ofFn (A i))) ++ [false, true]

theorem flen : ∀ (k : ℕ) (A : Fin k → Fin 3 → Bool),
    ((List.finRange k).flatMap (fun i => List.ofFn (A i))).length = 3 * k
  | 0, _ => rfl
  | k+1, A => by
    rw [List.finRange_succ, List.flatMap_cons, List.length_append, List.flatMap_map,
      flen k (fun i => A i.succ)]
    simp; ring

theorem fget : ∀ (k : ℕ) (A : Fin k → Fin 3 → Bool) (i : Fin k) (a : Fin 3),
    ((List.finRange k).flatMap (fun i => List.ofFn (A i))).getD (3 * i.val + a.val) false = A i a
  | 0, _, i, _ => i.elim0
  | k+1, A, i, a => by
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    cases i using Fin.cases with
    | zero => rw [List.getD_append _ _ _ _ (by simp)]; fin_cases a <;> rfl
    | succ i =>
      rw [List.getD_append_right _ _ _ _ (by simp; omega)]
      have := fget k (fun i => A i.succ) i a
      simp only [List.length_ofFn]
      rw [show 3 * (i.succ).val + a.val - 3 = 3 * i.val + a.val by simp; omega]
      exact this

theorem hl : ∀ A : Fin k → Fin 3 → Bool, (inp A).length = 3 * k + 2 := by
  intro A; simp [inp, flen]; omega

theorem v0 (A : Fin k → Fin 3 → Bool) (w : ℕ) : val inp [] A w = (inp A).getD w false := rfl

theorem rA (i : Fin k) (a : Fin 3) :
    R (3 * k + 2) inp [] (3 * i.val + a.val) (fun A => A i a = true) := by
  refine ⟨by have := i.isLt; have := a.isLt; simp; omega, fun A => ?_⟩
  rw [v0, inp, List.getD_append _ _ _ _ (by rw [flen]; have := i.isLt; have := a.isLt; omega), fget]

theorem rF : R (3 * k + 2) (inp (k := k)) [] (3 * k) (fun _ => False) := by
  refine ⟨by simp, fun A => ?_⟩
  rw [v0, inp, List.getD_append_right _ _ _ _ (by rw [flen]), flen]; simp

theorem rT : R (3 * k + 2) (inp (k := k)) [] (3 * k + 1) (fun _ => True) := by
  refine ⟨by simp, fun A => ?_⟩
  rw [v0, inp, List.getD_append_right _ _ _ _ (by rw [flen]; omega), flen]
  simp [show 3 * k + 1 - 3 * k = 1 by omega]

theorem cF (t : ℕ) : ∑ s, 2 * ((T H t).filter (fun b => b.1 + cm H t b.2 = s)).toList.length =
    2 * (T H t).card := by
  simp only [length_toList, ← mul_sum]
  rw [← card_eq_sum_card_fiberwise (fun _ _ => mem_coe.2 (mem_univ _))]

theorem cB (t : ℕ) : ∑ s, 2 * ((T H t).filter (fun b => b.1 = s)).toList.length =
    2 * (T H t).card := by
  simp only [length_toList, ← mul_sum]
  rw [← card_eq_sum_card_fiberwise (fun _ _ => mem_coe.2 (mem_univ _))]

theorem main : ∃ (C : Circuit) (pin : Fin k → Fin 3 → Nat)
    (cut : Fin (k+1) → (Fin h → Fin 3) → Nat),
    PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (3*k+2) C ∧
    C.size ≤ 20*(∑ i : Fin k, min (live H i.val).card (live H (i.val+1)).card) +
      2*(∑ t : Fin (k+1), (live H t.val).card) ∧ C.output < 3*k+2+C.size ∧
    (∀ i a, pin i a < 3*k+2+C.size) ∧ (∀ t s, cut t s < 3*k+2+C.size) ∧
    ∀ A : Fin k → Fin 3 → Bool,
      (((C.wires (((List.finRange k).flatMap (fun i => List.ofFn (A i))) ++ [false,true])).getD
          C.output false = true ↔ ∃ x, (∀ j, ss H k true x j = 0) ∧ ∀ i, A i (x i) = true) ∧
      (∀ i a, (C.wires (((List.finRange k).flatMap (fun i => List.ofFn (A i))) ++
          [false,true])).getD (pin i a) false = true ↔
        ∃ x, (∀ j, ss H k true x j = 0) ∧ x i = a ∧ ∀ j, j ≠ i → A j (x j) = true) ∧
      ∀ t s, (C.wires (((List.finRange k).flatMap (fun i => List.ofFn (A i))) ++
          [false,true])).getD (cut t s) false = true ↔
        ∃ x, (∀ j, ss H k true x j = 0) ∧ (∀ i, A i (x i) = true) ∧ ss H t.val true x = s) := by
  classical
  have hb : ∀ (Pr : (Fin h → Fin 3) → (Fin k → Fin 3 → Bool) → Prop), (∀ s A, Pr s A ↔ s = 0) →
      ∀ s, R (3*k+2) inp [] (if s = 0 then 3*k+1 else 3*k) (Pr s) := by
    intro Pr hPr s
    by_cases hs : s = 0
    · simp only [hs, if_true]; exact rcongr rT (fun A => by simp [hPr])
    · simp only [hs, if_false]; exact rcongr rF (fun A => by simp [hPr, hs])
  have hγ : ∀ t < k, ∀ b : (Fin h → Fin 3) × Fin 3, R (3*k+2) inp [] (3*t + b.2.val) (G t b) :=
    fun t ht b => rcongr (rA ⟨t, ht⟩ b.2) (fun A => ⟨fun h => ⟨ht, h⟩, fun ⟨_, h⟩ => h⟩)
  obtain ⟨e1, G1, he1, Fw, hFw⟩ := lay hl [] (3*k) ⟨by simp, by simp⟩ rF (P H) _ (hb _ (P0 H))
    (fun t s => ((T H t).filter (fun b => b.1 + cm H t b.2 = s)).toList) (fun _ b => b.1) G
    (fun t b => 3*t + b.2.val) k hγ (fun t ht s A => fw H t ht s A)
  obtain ⟨e2, G2, he2, Bw, hBw⟩ := lay hl ([] ++ e1) (3*k) G1 (rapp hl rF e1) (fun d => Q H (k-d)) _
    (fun s => rapp hl (hb _ (fun s A => by simp only [Nat.sub_zero]; exact Qk H s A) s) e1)
    (fun d r => ((T H (k-d-1)).filter (fun b => b.1 = r)).toList) (fun d b => b.1 + cm H (k-d-1) b.2)
    (fun d => G (k-d-1)) (fun d b => 3*(k-d-1) + b.2.val) k
    (fun d hd b => rapp hl (hγ _ (by omega) b) e1) (fun d hd r A => by
      have e : k - d = k - d - 1 + 1 := by omega
      have e' : k - (d+1) = k - d - 1 := by omega
      have := bw H (k-d-1) (by omega) r A
      rw [← e] at this
      try dsimp only
      rw [e']; exact this)
  obtain ⟨e3, he3, G3, h3⟩ := mt hl
    (fun c : Fin k × Fin 3 => ((T H c.1.val).filter (fun b => b.2 = c.2)).toList)
    (fun c b => Fw c.1.val b.1) (fun c b => Bw (k - (c.1.val+1)) (b.1 + cm H c.1.val b.2))
    (fun c b => P H c.1.val b.1) (fun c b => Q H (c.1.val+1) (b.1 + cm H c.1.val b.2))
    (univ : Finset (Fin k × Fin 3)).toList ([] ++ e1 ++ e2) (3*k) G2 (rapp hl (rapp hl rF e1) e2)
    (fun c b => rapp hl (hFw c.1.val (by have := c.1.isLt; omega) b.1) e2)
    (fun c b => by
      have := hBw (k - (c.1.val+1)) (by omega) (b.1 + cm H c.1.val b.2)
      try dsimp only at this
      rw [show k - (k - (c.1.val+1)) = c.1.val+1 by have := c.1.isLt; omega] at this
      exact this)
  obtain ⟨e4, he4, G4, h4⟩ := mt hl
    (fun c : Fin (k+1) × (Fin h → Fin 3) => ((live H c.1.val).filter (fun b => b = c.2)).toList)
    (fun c b => Fw c.1.val b) (fun c b => Bw (k - c.1.val) b)
    (fun c b => P H c.1.val b) (fun c b => Q H c.1.val b)
    (univ : Finset (Fin (k+1) × (Fin h → Fin 3))).toList ([] ++ e1 ++ e2 ++ e3) (3*k) G3
    (rapp hl (rapp hl (rapp hl rF e1) e2) e3)
    (fun c b => rapp hl (rapp hl (hFw c.1.val (by have := c.1.isLt; omega) b) e2) e3)
    (fun c b => by
      have := rapp hl (hBw (k - c.1.val) (by omega) b) e3
      try dsimp only at this
      rw [show k - (k - c.1.val) = c.1.val by have := c.1.isLt; omega] at this
      exact this)
  choose pw hpw using fun c => h3 c (mem_toList.2 (mem_univ c))
  choose cw hcw using fun c => h4 c (mem_toList.2 (mem_univ c))
  have S1 : e1.length = 2 * ∑ t ∈ range k, (T H t).card := by
    rw [he1, mul_sum]; exact sum_congr rfl fun t _ => cF H t
  have S2 : e2.length = 2 * ∑ t ∈ range k, (T H t).card := by
    rw [he2, mul_sum, ← sum_range_reflect (fun t => 2 * (T H t).card)]
    exact sum_congr rfl fun d _ => by rw [cB H, show k - d - 1 = k - 1 - d by omega]
  have S3 : e3.length = 2 * ∑ t ∈ range k, (T H t).card := by
    rw [he3, sum_map_toList, Fintype.sum_prod_type, mul_sum,
      ← Fin.sum_univ_eq_sum_range (fun t => 2 * (T H t).card)]
    refine sum_congr rfl fun i _ => ?_
    simp only [length_toList, ← mul_sum]
    rw [← card_eq_sum_card_fiberwise (fun _ _ => mem_coe.2 (mem_univ _))]
  have S4 : e4.length = 2 * ∑ t : Fin (k+1), (live H t.val).card := by
    rw [he4, sum_map_toList, Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    simp only [length_toList, ← mul_sum]
    exact congrArg _ (card_eq_sum_card_fiberwise (f := fun b => b)
      (fun _ _ => mem_coe.2 (mem_univ _))).symm
  have S5 : ∑ t ∈ range k, (T H t).card ≤
      3 * ∑ i : Fin k, min (live H i.val).card (live H (i.val+1)).card := by
    rw [mul_sum, ← Fin.sum_univ_eq_sum_range (fun t => (T H t).card)]
    exact sum_le_sum fun i _ => cntT H i.val
  refine ⟨⟨[] ++ e1 ++ e2 ++ e3 ++ e4, cw (Fin.last k, 0)⟩, fun i a => pw (i, a),
    fun t s => cw (t, s), G4.1, G4.2, ?_, (hcw _).1, fun i a => (rapp hl (hpw (i, a)) e4).1,
    fun t s => (hcw _).1, fun A => ⟨?_, fun i a => ?_, fun t s => ?_⟩⟩
  · show ([] ++ e1 ++ e2 ++ e3 ++ e4).length ≤ _
    simp only [List.length_append, List.length_nil, S1, S2, S3, S4]
    omega
  · refine ((hcw (Fin.last k, 0)).2 A).trans ((cutL H k 0 A).symm.trans ?_)
    exact ⟨fun ⟨x, a, b, _⟩ => ⟨x, a, b⟩, fun ⟨x, a, b⟩ => ⟨x, a, b, funext a⟩⟩
  · exact ((rapp hl (hpw (i, a)) e4).2 A).trans (pinL H i a A).symm
  · exact ((hcw (t, s)).2 A).trans (cutL H t.val s A).symm

end fin

theorem main0 :
∀ (k h : Nat) (H : Fin h → Fin k → Fin 3),
  let W := Fin k → Fin 3
  let sideSum := fun (t : Nat) (left : Bool) (x : W) (j : Fin h) =>
    ∑ i : Fin k, if decide (i.val < t) = left then H j i * x i else 0
  let live := fun (t : Nat) =>
    ((Finset.univ : Finset W).image (sideSum t true)) ∩
    ((Finset.univ : Finset W).image (sideSum t false))
  let I := 3*k+2
  let states := ∑ t : Fin (k+1), (live t.val).card
  let steps := ∑ i : Fin k, min (live i.val).card (live (i.val+1)).card
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (pin : Fin k → Fin 3 → Nat)
    (cut : Fin (k+1) → (Fin h → Fin 3) → Nat),
    PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack I C ∧
    C.size ≤ 20*steps+2*states ∧ C.output < I+C.size ∧
    (∀ i a, pin i a < I+C.size) ∧ (∀ t s, cut t s < I+C.size) ∧
    ∀ A : Fin k → Fin 3 → Bool,
      let ws := C.wires (((List.finRange k).flatMap (fun i => List.ofFn (A i))) ++ [false,true])
      let ok := fun x : W => ∀ j, sideSum k true x j = 0
      let fits := fun x : W => ∀ i, A i (x i) = true
      (ws.getD C.output false = true ↔ ∃ x, ok x ∧ fits x) ∧
      (∀ i a, ws.getD (pin i a) false = true ↔
        ∃ x, ok x ∧ x i = a ∧ ∀ j, j ≠ i → A j (x j) = true) ∧
      ∀ t s, ws.getD (cut t s) false = true ↔
        ∃ x, ok x ∧ fits x ∧ sideSum t.val true x = s := by
  intro k h H
  exact main H

end PEqualNP.Outside.L_lib_2054

theorem PEqualNP.Outside.L_lib_2054 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (k h : Nat) (H : Fin h → Fin k → Fin 3),
  let W := Fin k → Fin 3
  let sideSum := fun (t : Nat) (left : Bool) (x : W) (j : Fin h) =>
    ∑ i : Fin k, if decide (i.val < t) = left then H j i * x i else 0
  let live := fun (t : Nat) =>
    ((Finset.univ : Finset W).image (sideSum t true)) ∩
    ((Finset.univ : Finset W).image (sideSum t false))
  let I := 3*k+2
  let states := ∑ t : Fin (k+1), (live t.val).card
  let steps := ∑ i : Fin k, min (live i.val).card (live (i.val+1)).card
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (pin : Fin k → Fin 3 → Nat)
    (cut : Fin (k+1) → (Fin h → Fin 3) → Nat),
    PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack I C ∧
    C.size ≤ 20*steps+2*states ∧ C.output < I+C.size ∧
    (∀ i a, pin i a < I+C.size) ∧ (∀ t s, cut t s < I+C.size) ∧
    ∀ A : Fin k → Fin 3 → Bool,
      let ws := C.wires (((List.finRange k).flatMap (fun i => List.ofFn (A i))) ++ [false,true])
      let ok := fun x : W => ∀ j, sideSum k true x j = 0
      let fits := fun x : W => ∀ i, A i (x i) = true
      (ws.getD C.output false = true ↔ ∃ x, ok x ∧ fits x) ∧
      (∀ i a, ws.getD (pin i a) false = true ↔
        ∃ x, ok x ∧ x i = a ∧ ∀ j, j ≠ i → A j (x j) = true) ∧
      ∀ t s, ws.getD (cut t s) false = true ↔
        ∃ x, ok x ∧ fits x ∧ sideSum t.val true x = s := by
  intro k h H
  have := PEqualNP.Outside.L_lib_2054.main0 k h H
  dsimp only at this ⊢
  convert this
