import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1514

open PEqualNP.CircuitLowerBounds
open scoped BigOperators

noncomputable section


private def Cov {n : Nat} (G : Finset (Fin n × Fin n)) (C : Finset (Fin n)) : Prop :=
  ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C

private def Agree {n : Nat} (P : Finset (Fin n × Bool)) (C : Finset (Fin n)) : Prop :=
  ∀ a ∈ P, decide (a.1 ∈ C) = a.2

private def Branch {n : Nat} (G : Finset (Fin n × Fin n))
    (D T : Finset (Fin n)) (P : Finset (Fin n × Bool)) (C : Finset (Fin n)) : Prop :=
  Cov G C ∧ Agree P C ∧ ∀ v ∈ D, (v ∈ C ↔ v ∈ T)

private def Restrict {α : Type} {n : Nat} (v : α → Fin n) (b : α → Bool)
    (Q : Finset α) (C : Finset (Fin n)) : Prop :=
  ∀ a ∈ Q, decide (v a ∈ C) = b a

private def countAt {α : Type} {n : Nat} (Q : Finset α)
    (C : α → Finset (Fin n)) (v : Fin n) : Nat :=
  (Q.filter fun a => v ∈ C a).card

private def threshold {n : Nat} (S : Finset (Fin n)) (m : Nat)
    (c : Fin n → Nat) (j : Nat) : Finset (Fin n) :=
  Finset.univ.filter fun v => (if v ∈ S then j else m - 1 - j) < c v

private theorem mem_threshold {n : Nat} (S : Finset (Fin n)) (m : Nat)
    (c : Fin n → Nat) (j : Nat) (v : Fin n) :
    v ∈ threshold S m c j ↔ (if v ∈ S then j else m - 1 - j) < c v := by
  simp [threshold]

private theorem count_bound {α : Type} {n : Nat} (Q : Finset α)
    (C : α → Finset (Fin n)) (v : Fin n) : countAt Q C v ≤ Q.card :=
  Finset.card_filter_le _ _

private theorem count_all {α : Type} {n : Nat} (Q : Finset α)
    (C : α → Finset (Fin n)) (v : Fin n)
    (h : ∀ a ∈ Q, v ∈ C a) : countAt Q C v = Q.card := by
  unfold countAt
  rw [Finset.filter_eq_self.mpr h]

private theorem count_none {α : Type} {n : Nat} (Q : Finset α)
    (C : α → Finset (Fin n)) (v : Fin n)
    (h : ∀ a ∈ Q, v ∉ C a) : countAt Q C v = 0 := by
  unfold countAt
  rw [Finset.filter_eq_empty_iff.mpr h, Finset.card_empty]

private theorem threshold_const {α : Type} {n : Nat} (Q : Finset α)
    (C : α → Finset (Fin n)) (S : Finset (Fin n)) {j : Nat} (hj : j < Q.card)
    (v : Fin n) (B : Prop) (h : ∀ a ∈ Q, (v ∈ C a ↔ B)) :
    v ∈ threshold S Q.card (countAt Q C) j ↔ B := by
  rw [mem_threshold]
  by_cases hB : B
  · rw [count_all Q C v (fun a ha => (h a ha).2 hB)]
    simp only [hB, iff_true]
    split <;> omega
  · rw [count_none Q C v (fun a ha hv => hB ((h a ha).1 hv))]
    simp [hB]

private theorem threshold_branch {α : Type} {n : Nat} (Q : Finset α) (C : α → Finset (Fin n))
    (G : Finset (Fin n × Fin n)) (D T S : Finset (Fin n)) (P : Finset (Fin n × Bool))
    (hb : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S))
    (h : ∀ a ∈ Q, Branch G D T P (C a)) {j : Nat} (hj : j < Q.card) :
    Branch G D T P (threshold S Q.card (countAt Q C) j) := by
  let X := threshold S Q.card (countAt Q C) j
  have ht (v : Fin n) (hv : v ∈ D) : v ∈ X ↔ v ∈ T :=
    threshold_const Q C S hj v (v ∈ T) (fun a ha => (h a ha).2.2 v hv)
  have hc (v u : Fin n) (hu : ∀ a ∈ Q, v ∈ C a ∨ u ∈ C a) :
      Q.card ≤ countAt Q C v + countAt Q C u := by
    have hh := Finset.card_filter_add_card_filter_not (s := Q) (fun a => v ∈ C a)
    have hit : {a ∈ Q | v ∉ C a} ⊆ {a ∈ Q | u ∈ C a} := by
      intro a ha
      obtain ⟨ha, hv⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨ha, (hu a ha).resolve_left hv⟩
    have hh' := Finset.card_le_card hit
    unfold countAt
    omega
  refine ⟨?_, ?_, ht⟩
  · intro e he
    by_contra! hh
    have hcover : ∀ a ∈ Q, e.1 ∈ C a ∨ e.2 ∈ C a := fun a ha => (h a ha).1 e he
    have hleft : e.1 ∉ D := by
      intro hd
      have hno := fun a ha hva => hh.1 ((ht e.1 hd).2 (((h a ha).2.2 e.1 hd).1 hva))
      exact hh.2 ((threshold_const Q C S hj e.2 True
        (fun a ha => iff_true_intro ((hcover a ha).resolve_left (hno a ha)))).2 trivial)
    have hright : e.2 ∉ D := by
      intro hd
      have hno := fun a ha hva => hh.2 ((ht e.2 hd).2 (((h a ha).2.2 e.2 hd).1 hva))
      exact hh.1 ((threshold_const Q C S hj e.1 True
        (fun a ha => iff_true_intro ((hcover a ha).resolve_right (hno a ha)))).2 trivial)
    have hsum := hc e.1 e.2 hcover
    change e.1 ∉ X ∧ e.2 ∉ X at hh
    rcases hh with ⟨h1, h2⟩
    change e.1 ∉ threshold S Q.card (countAt Q C) j at h1
    change e.2 ∉ threshold S Q.card (countAt Q C) j at h2
    rw [mem_threshold] at h1 h2
    have hb' := hb e he hleft hright
    by_cases hs : e.1 ∈ S
    · have hs' := hb'.mp hs
      simp only [if_pos hs, if_neg hs'] at h1 h2
      omega
    · have hs' : e.2 ∈ S := by by_contra hn; exact hs (hb'.mpr hn)
      simp only [if_neg hs, if_pos hs'] at h1 h2
      omega
  · intro a ha
    have hp (i : α) (hi : i ∈ Q) := (h i hi).2.1 a ha
    cases hval : a.2
    · apply decide_eq_false_iff_not.mpr
      exact fun hx => (threshold_const Q C S hj a.1 False (fun i hi => by
        simpa [hval] using hp i hi)).mp hx
    · apply decide_eq_true_eq.mpr
      exact (threshold_const Q C S hj a.1 True (fun i hi => by
        simpa [hval] using hp i hi)).mpr trivial

private theorem threshold_restrict {α : Type} [DecidableEq α] {n : Nat}
    (Q : Finset α) (C : α → Finset (Fin n)) (S : Finset (Fin n))
    (v : α → Fin n) (b : α → Bool)
    (h : ∀ a ∈ Q, Restrict v b (Q.erase a) (C a))
    {j : Nat} (hj : 0 < j) (hj' : j + 1 < Q.card) :
    Restrict v b Q (threshold S Q.card (countAt Q C) j) := by
  intro a ha
  have hother (i : α) (hi : i ∈ Q.erase a) :
      decide (v a ∈ C i) = b a := by
    obtain ⟨hne, hi⟩ := Finset.mem_erase.mp hi
    exact h i hi a (Finset.mem_erase.mpr ⟨Ne.symm hne, ha⟩)
  have hcard := Finset.card_erase_of_mem ha
  cases hb : b a
  · apply decide_eq_false_iff_not.mpr
    rw [mem_threshold]
    have hh : {i ∈ Q | v a ∈ C i} ⊆ {a} := by
      intro i hi
      simp only [Finset.mem_singleton]
      by_contra hn
      have he := hother i (Finset.mem_erase.mpr ⟨hn, (Finset.mem_filter.mp hi).1⟩)
      simp [(Finset.mem_filter.mp hi).2, hb] at he
    have hh' := Finset.card_le_card hh
    simp only [Finset.card_singleton] at hh'
    change countAt Q C (v a) ≤ 1 at hh'
    split <;> omega
  · apply decide_eq_true_eq.mpr
    rw [mem_threshold]
    have hh : Q.erase a ⊆ {i ∈ Q | v a ∈ C i} := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hi).2,
        decide_eq_true_eq.mp ((hother i hi).trans hb)⟩
    have hh' := Finset.card_le_card hh
    change (Q.erase a).card ≤ countAt Q C (v a) at hh'
    split <;> omega

private theorem number_thresholds {n : Nat} (S : Finset (Fin n)) (m : Nat)
    (c : Fin n → Nat) (v : Fin n) (hc : c v ≤ m) :
    ((Finset.range m).filter fun j => v ∈ threshold S m c j).card = c v := by
  by_cases hs : v ∈ S
  · have hset : ((Finset.range m).filter fun j => v ∈ threshold S m c j) =
        Finset.range (c v) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, mem_threshold, if_pos hs]
      omega
    rw [hset, Finset.card_range]
  · have hset : ((Finset.range m).filter fun j => v ∈ threshold S m c j) =
        Finset.range m \ Finset.range (m - c v) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, mem_threshold, if_neg hs, Finset.mem_sdiff]
      omega
    rw [hset, Finset.card_sdiff_of_subset]
    · simp; omega
    · intro x hx
      rw [Finset.mem_range] at hx ⊢
      omega

-- Each vertex occurs in exactly as many thresholds as it does in the original covers.
private theorem sum_threshold {α : Type} {n : Nat} (Q : Finset α) (C : α → Finset (Fin n))
    (S : Finset (Fin n)) (w : Fin n → Nat) :
    ∑ j ∈ Finset.range Q.card, (threshold S Q.card (countAt Q C) j).sum w =
      ∑ a ∈ Q, (C a).sum w := by
  classical
  have hf (U : Finset (Fin n)) : U.sum w = ∑ v : Fin n, if v ∈ U then w v else 0 := by
    rw [← Finset.sum_filter]; congr 1; ext; simp
  simp only [hf]
  rw [Finset.sum_comm, Finset.sum_comm (s := Q)]
  apply Finset.sum_congr rfl
  intro v _
  let K := fun j => v ∈ threshold S Q.card (countAt Q C) j
  change (∑ j ∈ Finset.range Q.card, if K j then w v else 0) =
    ∑ a ∈ Q, if v ∈ C a then w v else 0
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [number_thresholds S Q.card (countAt Q C) v (count_bound Q C v)]
  rfl

-- The middle thresholds obey every pin. The two extreme thresholds still cover the graph.
private theorem small_obstruction {α : Type} [DecidableEq α] {n : Nat}
    (G : Finset (Fin n × Fin n)) (w : Fin n → Nat)
    (D T S : Finset (Fin n)) (P : Finset (Fin n × Bool)) (z j : Nat)
    (hb : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S))
    (hz : ∀ C, Cov G C → z ≤ C.sum w)
    (v : α → Fin n) (b : α → Bool) (U : Finset α)
    (hu : ¬ ∃ C, Branch G D T P C ∧ Restrict v b U C ∧ C.sum w ≤ z+j) :
    ∃ Q ⊆ U, Q.card ≤ 2*(j+1) ∧
      ¬ ∃ C, Branch G D T P C ∧ Restrict v b Q C ∧ C.sum w ≤ z+j := by
  classical
  let bad := fun Q => ¬ ∃ C, Branch G D T P C ∧ Restrict v b Q C ∧ C.sum w ≤ z+j
  let A := U.powerset.filter bad
  obtain ⟨Q, hQ, hmin⟩ := Finset.exists_min_image A Finset.card
    ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl U), hu⟩⟩
  obtain ⟨hsub, hbad⟩ := Finset.mem_filter.mp hQ
  have hsub := Finset.mem_powerset.mp hsub
  refine ⟨Q, hsub, ?_, hbad⟩
  by_contra! hbig
  have hdel (a : α) (ha : a ∈ Q) :
      ∃ C, Branch G D T P C ∧ Restrict v b (Q.erase a) C ∧ C.sum w ≤ z+j := by
    by_contra hn
    have hh := hmin (Q.erase a) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset a Q).trans hsub), hn⟩)
    rw [Finset.card_erase_of_mem ha] at hh
    omega
  choose C hc using fun a : Q => hdel a.val a.property
  let Y : α → Finset (Fin n) := fun a => if ha : a ∈ Q then C ⟨a, ha⟩ else ∅
  have hy (a : α) (ha : a ∈ Q) :
      Branch G D T P (Y a) ∧ Restrict v b (Q.erase a) (Y a) ∧ (Y a).sum w ≤ z+j := by
    simpa [Y, ha] using hc ⟨a, ha⟩
  let X := threshold S Q.card (countAt Q Y)
  have hbranch (i : Nat) (hi : i < Q.card) : Branch G D T P (X i) :=
    threshold_branch Q Y G D T S P hb (fun a ha => (hy a ha).1) hi
  have hmid (i : Nat) (hi : 0 < i) (hi' : i+1 < Q.card) : z+(j+1) ≤ (X i).sum w := by
    have hp := threshold_restrict Q Y S v b (fun a ha => (hy a ha).2.1) hi hi'
    by_contra! hw
    exact hbad ⟨X i, hbranch i (by omega), hp, by omega⟩
  have hlo : Q.card*z + (Q.card-2)*(j+1) ≤ ∑ i ∈ Finset.range Q.card, (X i).sum w := by
    let M := Finset.range Q.card \ ({0, Q.card-1} : Finset Nat)
    have hcard : M.card = Q.card-2 := by
      have hne : 0 ≠ Q.card-1 := by omega
      have hends : ({0, Q.card-1} : Finset Nat) ⊆ Finset.range Q.card := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rw [Finset.mem_range]
        rcases hi with rfl | hi
        · omega
        · omega
      rw [Finset.card_sdiff_of_subset hends]
      simp [hne]
    have hle (i : Nat) (hi : i ∈ Finset.range Q.card) :
        z + (if i ∈ M then j+1 else 0) ≤ (X i).sum w := by
      have hi' := Finset.mem_range.mp hi
      split
      · rename_i hm
        have hh := (Finset.mem_sdiff.mp hm).2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hh
        exact hmid i (by omega) (by omega)
      · simpa using hz (X i) (hbranch i hi').1
    calc
      _ = ∑ i ∈ Finset.range Q.card, (z + if i ∈ M then j+1 else 0) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        have hm : (Finset.range Q.card).filter (fun i => i ∈ M) = M := by
          ext i
          simp only [Finset.mem_filter]
          exact ⟨And.right, fun h => ⟨(Finset.mem_sdiff.mp h).1, h⟩⟩
        simp [hm, hcard]
      _ ≤ _ := Finset.sum_le_sum hle
  have hhi : (∑ a ∈ Q, (Y a).sum w) ≤ Q.card*(z+j) := by
    simpa using Finset.sum_le_sum (s := Q) (fun a ha => (hy a ha).2.2)
  change Q.card*z + (Q.card-2)*(j+1) ≤
    ∑ i ∈ Finset.range Q.card, (threshold S Q.card (countAt Q Y) i).sum w at hlo
  rw [sum_threshold] at hlo
  have hmul : (Q.card-2)*(j+1) ≤ Q.card*j := by
    rw [Nat.mul_add] at hhi
    omega
  have he : Q.card*j = (Q.card-2)*j + 2*j := by
    conv_lhs => rw [show Q.card = (Q.card-2)+2 by omega]
    exact Nat.add_mul _ _ _
  rw [he, Nat.mul_succ] at hmul
  omega


private def run (g : List Gate) (x : List Bool) : List Bool := (⟨g, 0⟩ : Circuit).wires x

private def Well (n : Nat) (g : List Gate) : Prop :=
  (∀ a ∈ g, (a.op = .and ∨ a.op = .or) ∧ a.inputs.length ≤ 2) ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack n ⟨g, 0⟩

private def Input (n : Nat) (x : List Bool) : Prop :=
  x.length = n ∧ x.getD (n-2) false = false ∧ x.getD (n-1) false = true

private def W (n : Nat) (g : List Gate) (i : Nat) (f : List Bool → Prop) : Prop :=
  i < n+g.length ∧ ∀ x, Input n x → ((run g x).getD i false = true ↔ f x)

private def Ext (n : Nat) (g g' : List Gate) (c : Nat) : Prop :=
  (∃ t, g' = g ++ t ∧ t.length ≤ c) ∧ Well n g'

private theorem Ext.refl {n : Nat} {g : List Gate} (h : Well n g) : Ext n g g 0 :=
  ⟨⟨[], by simp⟩, h⟩

private theorem Ext.trans {n : Nat} {g g' g'' : List Gate} {a b : Nat}
    (h : Ext n g g' a) (h' : Ext n g' g'' b) : Ext n g g'' (a+b) := by
  obtain ⟨⟨t, rfl, ht⟩, _⟩ := h
  obtain ⟨⟨t', rfl, ht'⟩, hw⟩ := h'
  refine ⟨⟨t ++ t', by simp [List.append_assoc], ?_⟩, hw⟩
  simp only [List.length_append]
  omega

private theorem Ext.mono {n : Nat} {g g' : List Gate} {a b : Nat}
    (h : Ext n g g' a) (hle : a ≤ b) : Ext n g g' b := by
  obtain ⟨⟨t, ht, hc⟩, hw⟩ := h
  exact ⟨⟨t, ht, hc.trans hle⟩, hw⟩

private theorem run_append (g t : List Gate) (x : List Bool) :
    run (g++t) x = run t (run g x) := by simp [run, Circuit.wires, List.foldl_append]

private theorem run_length (g : List Gate) (x : List Bool) :
    (run g x).length = x.length + g.length := by
  induction g generalizing x with
  | nil => simp [run, Circuit.wires]
  | cons a g ih =>
    change (run g (x ++ [a.op.eval (a.inputs.map fun i => x.getD i false)])).length = _
    rw [ih]
    simp only [List.length_append, List.length_singleton, List.length_cons, List.length_nil]
    omega

private theorem run_read (t : List Gate) (x : List Bool) (i : Nat) (hi : i < x.length) :
    (run t x).getD i false = x.getD i false := by
  induction t generalizing x with
  | nil => rfl
  | cons a t ih =>
    let y := x ++ [a.op.eval (a.inputs.map fun i => x.getD i false)]
    change (run t y).getD i false = _
    rw [ih y (by simp [y]; omega), List.getD_append _ _ _ _ hi]

private theorem W.lift {n : Nat} {g g' : List Gate} {a i : Nat} {f : List Bool → Prop}
    (hf : W n g i f) (hh : Ext n g g' a) : W n g' i f := by
  obtain ⟨⟨t, rfl, _⟩, _⟩ := hh
  refine ⟨by simp only [List.length_append]; have := hf.1; omega, ?_⟩
  intro x hx
  rw [run_append, run_read _ _ _ (by rw [run_length, hx.1]; exact hf.1)]
  exact hf.2 x hx

private theorem W.conv {n : Nat} {g : List Gate} {i : Nat} {f h : List Bool → Prop}
    (hf : W n g i f) (hh : ∀ x, Input n x → (f x ↔ h x)) : W n g i h :=
  ⟨hf.1, fun x hx => (hf.2 x hx).trans (hh x hx)⟩

private theorem W.input {n : Nat} (g : List Gate) {i : Nat} (hi : i < n) :
    W n g i (fun x => x.getD i false = true) :=
  ⟨by omega, fun x hx => by rw [run_read _ _ _ (hx.1 ▸ hi)]⟩

private theorem W.true {n : Nat} (g : List Gate) (hn : 2 ≤ n) :
    W n g (n-1) (fun _ => True) :=
  (W.input g (by omega)).conv (fun x hx => by change (x.getD (n-1) Bool.false = Bool.true) ↔ True; exact iff_true_intro hx.2.2)

private theorem W.false {n : Nat} (g : List Gate) (hn : 2 ≤ n) :
    W n g (n-2) (fun _ => False) :=
  (W.input g (by omega)).conv (fun x hx => by change (x.getD (n-2) Bool.false = Bool.true) ↔ False; rw [hx.2.1]; decide)

private theorem makeGate {n : Nat} {g : List Gate} (hg : Well n g)
    (andOp : Bool) {i j : Nat} {f h : List Bool → Prop}
    (hi : W n g i f) (hj : W n g j h) :
    ∃ g' u, Ext n g g' 1 ∧ W n g' u
        (fun x => if andOp then f x ∧ h x else f x ∨ h x) := by
  let a : Gate := ⟨if andOp then .and else .or, [i,j]⟩
  let g' := g ++ [a]
  have hop : a.op = .and ∨ a.op = .or := by cases andOp <;> simp [a]
  refine ⟨g', n+g.length, ⟨⟨[a], rfl, by simp⟩, ?_⟩, ?_, ?_⟩
  · constructor
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact hg.1 b hb
      · have he : b = a := by simpa using hb
        subst b
        exact ⟨hop, by simp [a]⟩
    · intro l hl q hq
      change q ∈ ((g ++ [a]).getD l ⟨.or, []⟩).inputs at hq
      by_cases hlt : l < g.length
      · rw [List.getD_append _ _ _ _ hlt] at hq
        exact hg.2 l hlt q hq
      · have he : l = g.length := by
          change l < (g ++ [a]).length at hl
          simp only [List.length_append, List.length_singleton] at hl
          omega
        subst l
        have ha : (g ++ [a]).getD g.length ⟨.or, []⟩ = a := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]
        rw [ha] at hq
        have hm : q = i ∨ q = j := by simpa [a] using hq
        rcases hm with rfl | rfl
        · exact hi.1
        · exact hj.1
  · change n+g.length < n+(g ++ [a]).length
    simp
  · intro x hx
    rw [show run g' x = run [a] (run g x) from run_append _ _ _]
    have hl : (run g x).length = n + g.length := by rw [run_length, hx.1]
    rw [← hl]
    change (((run g x) ++ [a.op.eval (a.inputs.map fun l => (run g x).getD l false)]).getD
      (run g x).length false = true ↔ _)
    have hget (s : List Bool) (z : Bool) : (s ++ [z]).getD s.length false = z := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]
    rw [hget]
    have hi' := hi.2 x hx
    have hj' := hj.2 x hx
    simp only [List.getD_eq_getElem?_getD] at hi' hj'
    cases andOp <;> simp [a, GateOp.eval, hi', hj']

private theorem table {α : Type} [DecidableEq α] {n : Nat}
    (T : Finset α) (c : α → Nat) (f : α → List Bool → Prop) (g : List Gate) (hg : Well n g)
    (h : ∀ a ∈ T, ∀ s, ∀ d, Ext n g s d → ∃ s' i, Ext n s s' (c a) ∧ W n s' i (f a)) :
    ∃ (g' : List Gate) (o : α → Nat), Ext n g g' (∑ a ∈ T, c a) ∧ ∀ a ∈ T, W n g' (o a) (f a) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨g, fun _ => 0, by simpa using Ext.refl hg, by simp⟩
  | @insert a T ha ih =>
    obtain ⟨g', o, he, hw⟩ := ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
    obtain ⟨g'', i, he', hw'⟩ := h a (Finset.mem_insert_self _ _) g' _ he
    refine ⟨g'', fun b => if b = a then i else o b, ?_, ?_⟩
    · simpa [Finset.sum_insert ha, Nat.add_comm] using he.trans he'
    · intro b hb
      by_cases hh : b = a
      · subst b
        simpa using hw'
      · simp only [if_neg hh]
        exact (hw b ((Finset.mem_insert.mp hb).resolve_left hh)).lift he'

private def Coll {α : Type} (a : Bool) (T : Finset α) (f : α → List Bool → Prop)
    (x : List Bool) : Prop :=
  if a then ∀ b ∈ T, f b x else ∃ b ∈ T, f b x

private theorem collect {α : Type} [DecidableEq α] {n d : Nat} {s g : List Gate}
    (hn : 2 ≤ n) (he : Ext n s g d) (op : Bool) (T : Finset α)
    (f : α → List Bool → Prop) (o : α → Nat) (h : ∀ a ∈ T, W n s (o a) (f a)) :
    ∃ g' i, Ext n g g' T.card ∧ W n g' i (Coll op T f) := by
  induction T using Finset.induction_on generalizing d g with
  | empty =>
    refine ⟨g, if op then n-1 else n-2, by simpa using Ext.refl he.2, ?_⟩
    cases op
    · exact (W.false g hn).conv (by simp [Coll])
    · exact (W.true g hn).conv (by simp [Coll])
  | @insert a T ha ih =>
    obtain ⟨g', i, hi, hwi⟩ := ih he (fun b hb => h b (Finset.mem_insert_of_mem hb))
    have hau := (h a (Finset.mem_insert_self _ _)).lift (he.trans hi)
    obtain ⟨g'', j, hj, hwj⟩ := makeGate hi.2 op hau hwi
    refine ⟨g'', j, by simpa [Finset.card_insert_of_notMem ha] using hi.trans hj, ?_⟩
    apply hwj.conv
    intro x _
    cases op <;> simp [Coll]

private theorem Well.nil (n : Nat) : Well n [] := by
  constructor
  · simp
  · intro i hi
    simp at hi


-- Appending gates in dependency order preserves all earlier wire values.
private theorem rankedTable {α : Type} [DecidableEq α] {n : Nat}
    (rank : α → Nat) (dep : α → Finset α) (f : α → List Bool → Prop)
    (T : Finset α) (g : List Gate) (hg : Well n g)
    (hsmall : ∀ a, ∀ b ∈ dep a, rank b < rank a)
    (hclosed : ∀ a ∈ T, dep a ⊆ T)
    (h : ∀ a ∈ T, ∀ s, ∀ d, Ext n g s d → ∀ o : α → Nat,
      (∀ b ∈ dep a, W n s (o b) (f b)) →
      ∃ s' i, Ext n s s' 1 ∧ W n s' i (f a)) :
    ∃ (g' : List Gate) (o : α → Nat), Ext n g g' T.card ∧ ∀ a ∈ T, W n g' (o a) (f a) := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases hT : T.Nonempty
    · obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image T rank hT
      have hs : T.erase a ⊆ T := Finset.erase_subset _ _
      have hcl (b : α) (hb : b ∈ T.erase a) : dep b ⊆ T.erase a := by
        intro d hd
        have hd' := hclosed b (hs hb) hd
        refine Finset.mem_erase.mpr ⟨?_, hd'⟩
        intro he
        have hu := hsmall b d hd
        rw [he] at hu
        exact (Nat.not_lt_of_ge (hmax b (hs hb))) hu
      obtain ⟨s, o, he, hw⟩ := ih (T.erase a) (Finset.erase_ssubset ha) hcl
        (fun b hb => h b (hs hb))
      have hda (b : α) (hb : b ∈ dep a) : b ∈ T.erase a := by
        refine Finset.mem_erase.mpr ⟨?_, hclosed a ha hb⟩
        intro hh
        have hu := hsmall a b hb
        rw [hh] at hu
        omega
      obtain ⟨s', i, he', hw'⟩ := h a ha s _ he o (fun b hb => hw b (hda b hb))
      refine ⟨s', fun b => if b = a then i else o b, ?_, ?_⟩
      · have hpos := Finset.card_pos.mpr hT
        have hh := he.trans he'
        rw [Finset.card_erase_of_mem ha, Nat.sub_add_cancel hpos] at hh
        exact hh
      · intro b hb
        by_cases hh : b = a
        · subst b
          simpa using hw'
        · simp only [if_neg hh]
          exact (hw b (Finset.mem_erase.mpr ⟨hh, hb⟩)).lift he'
    · have he := Finset.not_nonempty_iff_eq_empty.mp hT
      subst T
      exact ⟨g, fun _ => 0, by simpa using Ext.refl hg, by simp⟩

private def smallSets (m d : Nat) : Finset (Finset (Fin m)) :=
  Finset.univ.powerset.filter fun Q => Q.card ≤ d

private theorem mem_smallSets {m d : Nat} {Q : Finset (Fin m)} :
    Q ∈ smallSets m d ↔ Q.card ≤ d := by simp [smallSets]

private theorem card_smallSets (m d : Nat) :
    (smallSets m d).card = (Finset.range (min m d+1)).sum (fun j => m.choose j) := by
  classical
  have he : smallSets m d =
      (Finset.range (min m d+1)).biUnion (fun j => Finset.univ.powersetCard j) := by
    ext Q
    simp only [mem_smallSets, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    have h := Finset.card_le_univ Q
    simp only [Fintype.card_fin] at h
    constructor
    · intro hd
      exact ⟨Q.card, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      omega
  rw [he, Finset.card_biUnion]
  · simp [Finset.card_powersetCard]
  · intro i hi j hj hij
    refine Finset.disjoint_left.mpr ?_
    intro Q hQi hQj
    exact hij ((Finset.mem_powersetCard.mp hQi).2.symm.trans (Finset.mem_powersetCard.mp hQj).2)

private def permitted {m : Nat} (a : Fin m) (x : List Bool) : Prop := x.getD a.val false = true

private def Clause {m : Nat} (Q : Finset (Fin m)) (x : List Bool) : Prop :=
  ∃ a ∈ Q, permitted a x

-- Removing one permission reuses the wire for a smaller set from the same bank.
private theorem clauseBank (m d : Nat) (g : List Gate) (hg : Well (m+2) g) :
    ∃ (g' : List Gate) (o : Finset (Fin m) → Nat), Ext (m+2) g g' (smallSets m d).card ∧
      ∀ Q ∈ smallSets m d, W (m+2) g' (o Q) (Clause Q) := by
  classical
  let dep (Q : Finset (Fin m)) : Finset (Finset (Fin m)) :=
    if h : Q.Nonempty then {Q.erase (Q.min' h)} else ∅
  have hsmall (Q : Finset (Fin m)) (B : Finset (Fin m)) (hB : B ∈ dep Q) :
      B.card < Q.card := by
    unfold dep at hB
    split at hB
    · rename_i h
      rw [Finset.mem_singleton] at hB
      rw [hB, Finset.card_erase_of_mem (Finset.min'_mem Q h)]
      have := Finset.card_pos.mpr h
      omega
    · simp at hB
  apply rankedTable Finset.card dep Clause (smallSets m d) g hg hsmall
  · intro Q hQ B hB
    exact mem_smallSets.mpr ((hsmall Q B hB).le.trans (mem_smallSets.mp hQ))
  · intro Q hQ s _ hs o hw
    by_cases h : Q.Nonempty
    · let a := Q.min' h
      have ha : a ∈ Q := Finset.min'_mem Q h
      have hd : Q.erase a ∈ dep Q := by simp [dep, h, a]
      have hwire : W (m+2) s a.val (permitted a) := W.input s (by have := a.isLt; omega)
      obtain ⟨s', i, he, hi⟩ := makeGate hs.2 false hwire (hw _ hd)
      refine ⟨s', i, he, hi.conv ?_⟩
      intro x _
      change (permitted a x ∨ Clause (Q.erase a) x) ↔ Clause Q x
      constructor
      · rintro (hx | ⟨b, hb, hx⟩)
        · exact ⟨a, ha, hx⟩
        · exact ⟨b, (Finset.mem_erase.mp hb).2, hx⟩
      · rintro ⟨b, hb, hx⟩
        by_cases he : b = a
        · exact Or.inl (he ▸ hx)
        · exact Or.inr ⟨b, Finset.mem_erase.mpr ⟨he, hb⟩, hx⟩
    · have he := Finset.not_nonempty_iff_eq_empty.mp h
      refine ⟨s, m+2-2, (Ext.refl hs.2).mono (by decide), (W.false s (by omega)).conv ?_⟩
      intro x _
      simp [Clause, he]

private def Uses {m : Nat} (u : Option (Fin m)) (Q : Finset (Fin m)) : Prop :=
  match u with
  | none => True
  | some a => a ∈ Q

private def trim {m : Nat} (u : Option (Fin m)) (Q : Finset (Fin m)) : Finset (Fin m) :=
  match u with
  | none => Q
  | some a => Q.erase a

private theorem trim_small {m d : Nat} {Q : Finset (Fin m)} (h : Q ∈ smallSets m d)
    (u : Option (Fin m)) : trim u Q ∈ smallSets m d := by
  cases u with
  | none => exact h
  | some a =>
    exact mem_smallSets.mpr ((Finset.card_le_card (Finset.erase_subset a Q)).trans (mem_smallSets.mp h))

private abbrev Channel (m r : Nat) := Fin (r+1) × Option (Fin m)

private def bucket {m r : Nat} (d : Nat) (life : Finset (Fin m) → Nat) (a : Channel m r) :
    Finset (Finset (Fin m)) := by
  classical
  exact (smallSets m d).filter fun Q => life Q = a.1.val+1 ∧ Uses a.2 Q

private def Tail {m r : Nat} (d : Nat) (life : Finset (Fin m) → Nat)
    (a : Channel m r) (x : List Bool) : Prop :=
  ∀ Q ∈ smallSets m d, a.1.val < life Q → Uses a.2 Q → Clause (trim a.2 Q) x

private def Output {m r : Nat} (d : Nat) (life : Finset (Fin m) → Nat)
    (a : Channel m r) (x : List Bool) : Prop :=
  Tail d life (a.1, none) x ∧ Tail d life a x


private theorem channelCard (m r : Nat) :
    (Finset.univ : Finset (Channel m r)).card = (r+1)*(m+1) := by
  simp [Channel, Nat.add_comm]

-- A core contributes to the unmodified channel and once for each permission it contains.
private theorem bucketBound {m r : Nat} (d : Nat) (life : Finset (Fin m) → Nat) :
    (∑ a : Channel m r, (bucket d life a).card) ≤ (smallSets m d).card*(d+1) := by
  classical
  let F := fun (a : Channel m r) (Q : Finset (Fin m)) =>
    life Q = a.1.val+1 ∧ Uses a.2 Q
  have he (a : Channel m r) : (bucket d life a).card =
      ∑ Q ∈ smallSets m d, if F a Q then 1 else 0 := by
    unfold bucket
    rw [← Finset.sum_filter]
    simp [F]
  simp only [he]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ Q ∈ smallSets m d, (d+1) := by
      apply Finset.sum_le_sum
      intro Q hQ
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      let U := insert none (Q.map ⟨some, Option.some_injective _⟩)
      have hh :
          ((Finset.univ : Finset (Channel m r)).filter fun a => F a Q).card ≤ U.card := by
        apply Finset.card_le_card_of_injOn (fun a : Channel m r => a.2)
        · intro a ha
          have hF := (Finset.mem_filter.mp ha).2
          change life Q = a.1.val+1 ∧ Uses a.2 Q at hF
          cases ho : a.2 with
          | none => simp [U, ho]
          | some b => simpa [U, ho, Uses] using hF.2
        · intro a ha b hb hh
          have ha' : life Q = a.1.val+1 := (Finset.mem_filter.mp ha).2.1
          have hb' : life Q = b.1.val+1 := (Finset.mem_filter.mp hb).2.1
          exact Prod.ext (Fin.ext (by omega)) hh
      have hc : U.card = Q.card+1 := by simp [U, Finset.card_insert_of_notMem]
      rw [hc] at hh
      exact hh.trans (Nat.add_le_add_right (mem_smallSets.mp hQ) 1)
    _ = _ := by simp


-- Each bucket is combined with the already computed suffix for the next budget.
private theorem suffixBank {m r : Nat} (d : Nat) (life : Finset (Fin m) → Nat)
    (hbound : ∀ Q, life Q ≤ r+1) (g : List Gate) (hg : Well (m+2) g)
    (u : Channel m r → Nat)
    (hu : ∀ a, W (m+2) g (u a)
      (Coll true (bucket d life a) (fun Q => Clause (trim a.2 Q)))) :
    ∃ (g' : List Gate) (o : Channel m r → Nat), Ext (m+2) g g' ((r+1)*(m+1)) ∧
      ∀ a, W (m+2) g' (o a) (Tail d life a) := by
  classical
  let dep (a : Channel m r) : Finset (Channel m r) :=
    if h : a.1.val+1 < r+1 then { (⟨a.1.val+1, h⟩, a.2) } else ∅
  have hsmall (a : Channel m r) (b : Channel m r) (hb : b ∈ dep a) :
      r-b.1.val < r-a.1.val := by
    unfold dep at hb
    split at hb
    · rename_i h
      rw [Finset.mem_singleton] at hb
      subst b
      simp only
      omega
    · simp at hb
  suffices hstep : ∀ a ∈ (Finset.univ : Finset (Channel m r)), ∀ t c,
      Ext (m+2) g t c → ∀ o : Channel m r → Nat,
      (∀ b ∈ dep a, W (m+2) t (o b) (Tail d life b)) →
      ∃ t' i, Ext (m+2) t t' 1 ∧ W (m+2) t' i (Tail d life a) by
    obtain ⟨g', o, hx, hw⟩ := rankedTable (fun a : Channel m r => r-a.1.val)
      dep (Tail d life) Finset.univ g hg hsmall (fun _ _ => Finset.subset_univ _) hstep
    rw [channelCard] at hx
    exact ⟨g', o, hx, fun a => hw a (Finset.mem_univ _)⟩
  intro a _ t _ ht o ho
  have hb := (hu a).lift ht
  by_cases h : a.1.val+1 < r+1
  · let b : Channel m r := (⟨a.1.val+1, h⟩, a.2)
    have hd : b ∈ dep a := by rw [show dep a = {b} by exact dif_pos h]; simp
    obtain ⟨t', i, he, hi⟩ := makeGate ht.2 true hb (ho b hd)
    refine ⟨t', i, he, hi.conv ?_⟩
    intro x _
    change (Coll true (bucket d life a) (fun Q => Clause (trim a.2 Q)) x ∧
      Tail d life b x) ↔ Tail d life a x
    constructor
    · intro H Q hQ hj huQ
      by_cases hQ' : life Q = a.1.val+1
      · exact H.1 Q (Finset.mem_filter.mpr ⟨hQ, hQ', huQ⟩)
      · exact H.2 Q hQ (show a.1.val+1 < life Q by omega) huQ
    · intro H
      constructor
      · intro Q hQ
        obtain ⟨hA, hL, hU⟩ := Finset.mem_filter.mp hQ
        exact H Q hA (by omega) hU
      · intro Q hQ hL hU
        change a.1.val+1 < life Q at hL
        exact H Q hQ (by omega) hU
  · refine ⟨t, u a, (Ext.refl ht.2).mono (by decide), hb.conv ?_⟩
    intro x _
    constructor
    · intro H Q hQ hL hU
      have := hbound Q
      exact H Q (Finset.mem_filter.mpr ⟨hQ, by omega, hU⟩)
    · intro H Q hQ
      obtain ⟨hA, hL, hU⟩ := Finset.mem_filter.mp hQ
      exact H Q hA (by omega) hU

private theorem branchBank (m r d : Nat) (life : Finset (Fin m) → Nat)
    (hbound : ∀ Q, life Q ≤ r+1) (g : List Gate) (hg : Well (m+2) g) :
    ∃ (g' : List Gate) (o : Channel m r → Nat), Ext (m+2) g g'
      ((smallSets m d).card*(d+2) + 2*((r+1)*(m+1))) ∧
      ∀ a, W (m+2) g' (o a) (Output d life a) := by
  classical
  obtain ⟨s, u, he, hu⟩ := clauseBank m d g hg
  let f (a : Channel m r) := Coll true (bucket d life a) (fun Q => Clause (trim a.2 Q))
  obtain ⟨t, v, ht, hv⟩ := table Finset.univ (fun a : Channel m r => (bucket d life a).card)
    f s he.2 (fun a _ z _ hz => collect (by omega) hz true (bucket d life a)
      (fun Q => Clause (trim a.2 Q)) (fun Q => u (trim a.2 Q))
      (fun Q hQ => hu _ (trim_small (Finset.mem_filter.mp hQ).1 a.2)))
  obtain ⟨l, o, hl, ho⟩ := suffixBank d life hbound t ht.2 v (fun a => hv a (Finset.mem_univ _))
  obtain ⟨l', o', hf, hof⟩ := table Finset.univ (fun _ : Channel m r => 1)
    (Output d life) l hl.2 (fun a _ z _ hz =>
      makeGate hz.2 true ((ho (a.1, none)).lift hz) ((ho a).lift hz))
  have h := ((he.trans ht).trans hl).trans hf
  have hc := bucketBound (r := r) d life
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, channelCard] at h
  refine ⟨l', o', h.mono ?_, fun a => hof a (Finset.mem_univ _)⟩
  set K := (r+1)*(m+1)
  set L := (smallSets m d).card
  change L + (∑ a : Channel m r, (bucket d life a).card) + K + K ≤ L*(d+2) + 2*K
  rw [show d+2 = (d+1)+1 by omega, Nat.mul_add, Nat.mul_one, Nat.two_mul]
  exact (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left hc L) K) K).trans
    (le_of_eq (by ac_rfl))


private theorem allBranches {α : Type} [DecidableEq α] (m r d : Nat)
    (A : Finset α) (life : α → Finset (Fin m) → Nat)
    (hbound : ∀ a Q, life a Q ≤ r+1) (g : List Gate) (hg : Well (m+2) g) :
    ∃ (g' : List Gate) (o : Channel m r → Nat), Ext (m+2) g g'
      (A.card*((smallSets m d).card*(d+2)+3*((r+1)*(m+1)))) ∧
      ∀ j, W (m+2) g' (o j) (fun x => ∃ a ∈ A, Output d (life a) j x) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨g, fun _ => m+2-2, by simpa using Ext.refl hg, fun _ => ?_⟩
    exact (W.false g (by omega)).conv (by simp)
  | @insert a A ha ih =>
    obtain ⟨s, u, hs, hu⟩ := ih
    obtain ⟨t, v, ht, hv⟩ := branchBank m r d (life a) (hbound a) s hs.2
    let f (j : Channel m r) (x : List Bool) := ∃ b ∈ insert a A, Output d (life b) j x
    obtain ⟨l, o, hl, ho⟩ := table Finset.univ (fun _ : Channel m r => 1) f t ht.2
      (fun j _ z _ hz => by
        obtain ⟨z', i, hi, hw⟩ := makeGate hz.2 false ((hv j).lift hz) ((hu j).lift (ht.trans hz))
        refine ⟨z', i, hi, hw.conv ?_⟩
        intro x _
        change (Output d (life a) j x ∨ ∃ b ∈ A, Output d (life b) j x) ↔
          ∃ b ∈ insert a A, Output d (life b) j x
        simp)
    have h := (hs.trans ht).trans hl
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, channelCard] at h
    refine ⟨l, o, h.mono ?_, fun j => ho j (Finset.mem_univ _)⟩
    set K := (r+1)*(m+1)
    set L := (smallSets m d).card*(d+2)
    change A.card*(L+3*K)+(L+2*K)+K ≤ (insert a A).card*(L+3*K)
    rw [Finset.card_insert_of_notMem ha, Nat.add_mul, Nat.one_mul]
    have hk : 3*K = 2*K+K := by rw [show 3 = 2+1 by decide, Nat.add_mul, Nat.one_mul]
    rw [hk]
    exact le_of_eq (by ac_rfl)

private def Can {m n : Nat} (G : Finset (Fin n × Fin n)) (w : Fin n → Nat)
    (D T : Finset (Fin n)) (P : Finset (Fin n × Bool)) (z : Nat)
    (v : Fin m → Fin n) (b : Fin m → Bool) (Q : Finset (Fin m)) (j : Nat) : Prop :=
  ∃ C, Branch G D T P C ∧ Restrict v b Q C ∧ C.sum w ≤ z+j

private noncomputable def lifetime (r : Nat) (F : Nat → Prop) : Nat :=
  @Nat.find (fun j => r+1 ≤ j ∨ F j) (fun _ => Classical.propDecidable _)
    ⟨r+1, Or.inl (Nat.le_refl _)⟩

private theorem lifetime_bound (r : Nat) (F : Nat → Prop) : lifetime r F ≤ r+1 := by
  classical
  unfold lifetime
  exact @Nat.find_min' (fun j => r+1 ≤ j ∨ F j) (fun _ => Classical.propDecidable _) _ _ (Or.inl (Nat.le_refl _))

private theorem lifetime_iff (r : Nat) (F : Nat → Prop) (hm : Monotone F)
    (j : Fin (r+1)) : j.val < lifetime r F ↔ ¬ F j.val := by
  classical
  constructor
  · intro h hf
    exact Nat.not_le_of_lt h (show lifetime r F ≤ j.val from @Nat.find_min' (fun j => r+1 ≤ j ∨ F j) (fun _ => Classical.propDecidable _) _ _ (Or.inr hf))
  · intro h
    by_contra! hh
    have hs : r+1 ≤ lifetime r F ∨ F (lifetime r F) := @Nat.find_spec (fun j => r+1 ≤ j ∨ F j) (fun _ => Classical.propDecidable _) _
    rcases hs with hs | hs
    · have := j.isLt
      omega
    · exact h (hm hh hs)

private def banned {m : Nat} (u : Option (Fin m)) (x : List Bool) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun a => ¬permitted a x ∨ u = some a

private theorem mem_banned {m : Nat} (u : Option (Fin m)) (x : List Bool) (a : Fin m) :
    a ∈ banned u x ↔ ¬permitted a x ∨ u = some a := by simp [banned]

private theorem output_iff {m r : Nat} (d : Nat) (life : Finset (Fin m) → Nat)
    (j : Fin (r+1)) (u : Option (Fin m)) (x : List Bool) :
    Output d life (j,u) x ↔
      ∀ Q ∈ smallSets m d, Q ⊆ banned u x → ¬ j.val < life Q := by
  classical
  constructor
  · intro ho Q hQ hsub hj
    by_cases hU : Uses u Q
    · obtain ⟨a, ha, hp⟩ := ho.2 Q hQ hj hU
      cases u with
      | none => simpa [mem_banned, hp] using hsub ha
      | some b =>
        obtain ⟨hne, ha⟩ := Finset.mem_erase.mp ha
        simpa [mem_banned, hp, Ne.symm hne] using hsub ha
    · obtain ⟨a, ha, hp⟩ := ho.1 Q hQ hj trivial
      have hu := (mem_banned u x a).mp (hsub ha)
      have he := hu.resolve_left (not_not_intro hp)
      subst u
      exact hU ha
  · intro h
    have hcl (t : Option (Fin m)) (hsub : banned t x ⊆ banned u x)
        (Q : Finset (Fin m)) (hQ : Q ∈ smallSets m d) (hj : j.val < life Q) :
        Clause (trim t Q) x := by
      by_contra hn
      apply h Q hQ _ hj
      intro a ha
      apply hsub
      rw [mem_banned]
      cases t with
      | none => exact Or.inl (fun hp => hn ⟨a, ha, hp⟩)
      | some b =>
        by_cases he : a = b
        · exact Or.inr (congrArg some he.symm)
        · exact Or.inl (fun hp => hn ⟨a, Finset.mem_erase.mpr ⟨he, ha⟩, hp⟩)
    refine ⟨fun Q hQ hj _ => hcl none ?_ Q hQ hj, fun Q hQ hj _ => hcl u (fun _ h => h) Q hQ hj⟩
    intro a ha
    have hh := (mem_banned none x a).mp ha
    exact (mem_banned u x a).mpr (Or.inl (by simpa using hh))

private theorem branch_correct {m n r : Nat} (G : Finset (Fin n × Fin n)) (w : Fin n → Nat)
    (D T S : Finset (Fin n)) (P : Finset (Fin n × Bool)) (z : Nat)
    (hb : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S))
    (hz : ∀ C, Cov G C → z ≤ C.sum w)
    (v : Fin m → Fin n) (b : Fin m → Bool) (j : Fin (r+1)) (u : Option (Fin m))
    (x : List Bool) :
    Output (2*(r+1)) (fun Q => lifetime r (Can G w D T P z v b Q)) (j,u) x ↔
      Can G w D T P z v b (banned u x) j.val := by
  rw [output_iff]
  have hm (Q : Finset (Fin m)) : Monotone (Can G w D T P z v b Q) := by
    intro i l hi
    rintro ⟨C, hC, hQ, hcost⟩
    exact ⟨C, hC, hQ, hcost.trans (Nat.add_le_add_left hi _)⟩
  constructor
  · intro h
    by_contra hn
    obtain ⟨Q, hsub, hcard, hbad⟩ := small_obstruction G w D T S P z j.val hb hz v b (banned u x) hn
    have hcard' : Q ∈ smallSets m (2*(r+1)) :=
      mem_smallSets.mpr (hcard.trans (by have := j.isLt; omega))
    exact h Q hcard' hsub ((lifetime_iff r _ (hm Q) j).mpr hbad)
  · rintro ⟨C, hC, hQ, hcost⟩ Q _ hsub hh
    exact (lifetime_iff r _ (hm Q) j).mp hh ⟨C, hC, fun a ha => hQ a (hsub ha), hcost⟩

private def lit {k : Nat} (i : Fin k) (b : Bool) : Fin (2*k) :=
  ⟨if b then i.val else k+i.val, by have := i.isLt; split <;> omega⟩

private def port {k : Nat} (a : Fin (2*k)) : Fin k :=
  ⟨if a.val < k then a.val else a.val-k, by have := a.isLt; split <;> omega⟩

private def value {k : Nat} (a : Fin (2*k)) : Bool := decide (a.val < k)

private theorem port_lit {k : Nat} (i : Fin k) (b : Bool) : port (lit i b) = i := by
  apply Fin.ext
  have hi := i.isLt
  cases b <;> simp [port, lit, hi]

private theorem value_lit {k : Nat} (i : Fin k) (b : Bool) : value (lit i b) = b := by
  have hi := i.isLt
  cases b <;> simp [value, lit, hi]

private theorem lit_port {k : Nat} (a : Fin (2*k)) : lit (port a) (value a) = a := by
  apply Fin.ext
  by_cases ha : a.val < k <;> simp [lit, port, value, ha] <;> omega

private def wordBits {k : Nat} (I O : Finset (Fin k)) : List Bool :=
  List.ofFn (fun j : Fin k => decide (j ∈ I)) ++
  List.ofFn (fun j : Fin k => decide (j ∈ O)) ++ [false,true]

private theorem word_input {k : Nat} (I O : Finset (Fin k)) :
    Input (2*k+2) (wordBits I O) := by
  let x := List.ofFn (fun j : Fin k => decide (j ∈ I)) ++
    List.ofFn (fun j : Fin k => decide (j ∈ O))
  have hl : x.length = 2*k := by simp [x]; omega
  change (x ++ [false, true]).length = 2*k+2 ∧ _
  constructor
  · rw [List.length_append, hl]
    rfl
  · change (x ++ [false,true]).getD (2*k+2-2) false = false ∧
      (x ++ [false,true]).getD (2*k+2-1) false = true
    constructor
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
      simp [hl]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
      simp [hl, show 2*k+2-1-2*k = 1 by omega]

private theorem word_permitted {k : Nat} (I O : Finset (Fin k)) (i : Fin k) (b : Bool) :
    permitted (lit i b) (wordBits I O) ↔ i ∈ (if b then I else O) := by
  have hi : i.val < k := i.isLt
  have hl : (List.ofFn (fun j : Fin k => decide (j ∈ I)) ++
    List.ofFn (fun j : Fin k => decide (j ∈ O))).length = 2*k := by simp; omega
  unfold permitted wordBits
  rw [List.getD_append _ _ _ _ (by rw [hl]; exact (lit i b).isLt)]
  cases b with
  | true =>
    simp only [lit, if_true]
    rw [List.getD_append _ _ _ _ (by simpa using hi)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi]
  | false =>
    simp only [lit, Bool.false_eq_true, if_false]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, List.getElem?_ofFn, hi]

private def Fits {k n : Nat} (p : Fin k → Fin n) (C : Finset (Fin n))
    (I O : Finset (Fin k)) : Prop :=
  (Finset.univ.filter (fun i => p i ∈ C)) ⊆ I ∧
    Finset.univ \ (Finset.univ.filter (fun i => p i ∈ C)) ⊆ O

private def Forced {k n : Nat} (p : Fin k → Fin n) (C : Finset (Fin n))
    (u : Option (Fin (2*k))) : Prop :=
  ∀ a, u = some a → decide (p (port a) ∈ C) ≠ value a

private theorem restrict_word {k n : Nat} (p : Fin k → Fin n) (C : Finset (Fin n))
    (I O : Finset (Fin k)) (u : Option (Fin (2*k))) :
    Restrict (p ∘ port) (fun a => !value a) (banned u (wordBits I O)) C ↔
      Fits p C I O ∧ Forced p C u := by
  have hbool (b d : Bool) : d = !b ↔ d ≠ b := by cases b <;> cases d <;> decide
  constructor
  · intro h
    have hn (i : Fin k) (b : Bool) (hd : decide (p i ∈ C) = b) :
        i ∈ (if b then I else O) := by
      by_contra hi
      have hh := h (lit i b)
        ((mem_banned _ _ _).mpr (Or.inl (fun hp => hi ((word_permitted I O i b).mp hp))))
      change decide (p (port (lit i b)) ∈ C) = !(value (lit i b)) at hh
      rw [port_lit, value_lit] at hh
      exact ((hbool _ _).mp hh) hd
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i hi
      exact hn i true (by simpa using (Finset.mem_filter.mp hi).2)
    · intro i hi
      have he : p i ∉ C := by simpa using (Finset.mem_sdiff.mp hi).2
      exact hn i false (by simp [he])
    · intro a ha
      exact (hbool _ _).mp (h a ((mem_banned _ _ _).mpr (Or.inr ha)))
  · rintro ⟨hfit, hforced⟩ a ha
    apply (hbool _ _).mpr
    rcases (mem_banned _ _ _).mp ha with hn | he
    · intro hh
      apply hn
      rw [← lit_port a]
      apply (word_permitted I O (port a) (value a)).mpr
      cases hb : value a with
      | false =>
        have hno : p (port a) ∉ C := decide_eq_false_iff_not.mp (hh.trans hb)
        exact hfit.2 (by simp [hno])
      | true =>
        have hyes : p (port a) ∈ C := decide_eq_true_eq.mp (hh.trans hb)
        exact hfit.1 (by simp [hyes])
    · exact hforced a he


private theorem positive_gates {n : Nat} {g : List Gate} (h : Well n g) (o : Nat) :
    PEqualNP.MetaComplexity.FanInTwo ⟨g, o⟩ ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack n ⟨g, o⟩ ∧
    PEqualNP.NotBracket.notCount ⟨g, o⟩ = 0 := by
  refine ⟨?_, h.2, ?_⟩
  · intro a ha
    obtain ⟨hop, hlen⟩ := h.1 a ha
    refine ⟨?_, hlen⟩
    rcases hop with hop | hop <;> simp [hop]
  · letI : DecidableEq GateOp := PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq
    unfold PEqualNP.NotBracket.notCount
    change (g.filter fun a => decide (a.op = .not)).length = 0
    apply List.length_eq_zero_iff.mpr
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    rcases (h.1 a ha).1 with hop | hop <;> simp [hop]

private theorem branch_union {k n r : Nat} (G : Finset (Fin n × Fin n)) (w : Fin n → Nat)
    (p : Fin k → Fin n) (D S : Finset (Fin n)) (P : Finset (Fin n × Bool)) (z : Nat)
    (hb : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S))
    (hz : ∀ C, Cov G C → z ≤ C.sum w)
    (j : Fin (r+1)) (u : Option (Fin (2*k))) (I O : Finset (Fin k)) :
    (∃ T ∈ D.powerset,
      Output (2*(r+1)) (fun Q => lifetime r (Can G w D T P z (p ∘ port) (fun a => !value a) Q))
        (j,u) (wordBits I O)) ↔
      ∃ C, Cov G C ∧ Agree P C ∧ C.sum w ≤ z+j.val ∧ Fits p C I O ∧ Forced p C u := by
  constructor
  · rintro ⟨T, hT, h⟩
    obtain ⟨C, hc, hr, hw⟩ :=
      (branch_correct G w D T S P z hb hz (p ∘ port) (fun a => !value a) j u (wordBits I O)).mp h
    have hf := (restrict_word p C I O u).mp hr
    exact ⟨C, hc.1, hc.2.1, hw, hf.1, hf.2⟩
  · rintro ⟨C, hc, hp, hw, hf, hval⟩
    let T := C ∩ D
    have hT : T ∈ D.powerset := Finset.mem_powerset.mpr Finset.inter_subset_right
    refine ⟨T, hT, (branch_correct G w D T S P z hb hz (p ∘ port) (fun a => !value a)
      j u (wordBits I O)).mpr ?_⟩
    refine ⟨C, ⟨hc, hp, ?_⟩, (restrict_word p C I O u).mpr ⟨hf, hval⟩, hw⟩
    intro v hv
    simp [T, hv]

end

end PEqualNP.Outside.L_lib_1514

open PEqualNP.Outside.L_lib_1514 PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_lib_1514 : letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
let valid := fun (h : Nat) (D : PEqualNP.CircuitLowerBounds.Circuit) => PEqualNP.MetaComplexity.FanInTwo D ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack (h+2) D ∧ D.output < h+2+D.size
let pos := fun (h : Nat) (D : PEqualNP.CircuitLowerBounds.Circuit) => valid h D ∧ PEqualNP.NotBracket.notCount D=0
let cover := fun {N : Nat} (G : Finset (Fin N × Fin N)) (C : Finset (Fin N)) =>
  ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
let opt := fun {N : Nat} (G : Finset (Fin N × Fin N)) (w : Fin N → Nat) (C : Finset (Fin N)) =>
  cover G C ∧ ∀ B, cover G B → C.sum w ≤ B.sum w
let bip := fun {N : Nat} (G : Finset (Fin N × Fin N)) (D S : Finset (Fin N)) =>
  ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)
let view := fun {k N : Nat} (p : Fin k → Fin N) (C : Finset (Fin N)) =>
  Finset.univ.filter (fun i => p i ∈ C)
let word := fun {k : Nat} (ones zeros : Finset (Fin k)) =>
  List.ofFn (fun j : Fin k => decide (j ∈ ones)) ++
  List.ofFn (fun j : Fin k => decide (j ∈ zeros)) ++ [false,true]
let fits := fun {k : Nat} (X I O : Finset (Fin k)) => X ⊆ I ∧ Finset.univ \ X ⊆ O
let pins := fun {n : Nat} (Q : Finset (Fin n × Bool)) (C : Finset (Fin n)) =>
  ∀ a ∈ Q, decide (a.1 ∈ C)=a.2
∀ (k n r : Nat) (G : Finset (Fin n × Fin n)) (w : Fin n → Nat) (p : Fin k → Fin n)
  (D S C0 : Finset (Fin n)) (P : Finset (Fin n × Bool)), bip G D S → opt G w C0 →
let L := (Finset.range (min (2*k) (2*(r+1))+1)).sum (fun j => (2*k).choose j)
∃ (E : PEqualNP.CircuitLowerBounds.Circuit) (out : Fin (r+1) → Nat) (tap : Fin (r+1) → Fin k → Bool → Nat),
  pos (2*k) E ∧ E.size ≤ 2^D.card * ((2*r+5)*L+(6*k+5)*(r+1)) ∧
  E.output=out (Fin.last r) ∧ ∀ j : Fin (r+1), out j < 2*k+2+E.size ∧
   (∀ i b, tap j i b < 2*k+2+E.size) ∧
   ∀ I O : Finset (Fin k),
    let ws := E.wires (word I O)
    let good := fun C => cover G C ∧ pins P C ∧ C.sum w ≤ C0.sum w+j.val ∧ fits (view p C) I O
    (ws.getD (out j) false=true ↔ ∃ C, good C) ∧
    ∀ i b, (ws.getD (tap j i b) false=true ↔ ∃ C, good C ∧ decide (p i ∈ C)=b) := by

  dsimp only
  intro k n r G w p D S C0 P hb hopt
  classical
  let life (T : Finset (Fin n)) (Q : Finset (Fin (2*k))) :=
    lifetime r (Can G w D T P (C0.sum w) (p ∘ port) (fun a => !value a) Q)
  obtain ⟨g, o, he, ho⟩ :=
    allBranches (2*k) r (2*(r+1)) D.powerset life
      (fun _ _ => lifetime_bound _ _) [] (Well.nil _)
  let out (j : Fin (r+1)) := o (j, none)
  let tap (j : Fin (r+1)) (i : Fin k) (b : Bool) := o (j, some (lit i (!b)))
  let E : Circuit := ⟨g, out (Fin.last r)⟩
  have hpos := positive_gates he.2 (out (Fin.last r))
  have hlen : g.length ≤ 2^D.card * ((2*r+5)*(smallSets (2*k) (2*(r+1))).card+
      (6*k+5)*(r+1)) := by
    obtain ⟨t, ht, hc⟩ := he.1
    simp only [List.nil_append] at ht
    rw [ht]
    apply hc.trans
    rw [Finset.card_powerset]
    apply Nat.mul_le_mul_left
    have hc' : (smallSets (2*k) (2*(r+1))).card*(2*(r+1)+2) ≤
        (2*r+5)*(smallSets (2*k) (2*(r+1))).card := by
      rw [Nat.mul_comm (2*r+5)]
      exact Nat.mul_le_mul_left _ (by omega)
    have hh : 3*((r+1)*(2*k+1)) ≤ (6*k+5)*(r+1) := by
      rw [Nat.mul_comm (r+1), ← Nat.mul_assoc, Nat.mul_comm 3]
      apply Nat.mul_le_mul_right
      omega
    exact Nat.add_le_add hc' hh
  have hcorrect (j : Fin (r+1)) (u : Option (Fin (2*k))) (I O : Finset (Fin k)) :
      ((E.wires (wordBits I O)).getD (o (j,u)) false = true) ↔
      ∃ C, Cov G C ∧ Agree P C ∧ C.sum w ≤ C0.sum w+j.val ∧ Fits p C I O ∧ Forced p C u :=
    ((ho (j,u)).2 _ (word_input I O)).trans
      (branch_union G w p D S P (C0.sum w) hb hopt.2 j u I O)
  refine ⟨E, out, tap, ⟨⟨hpos.1, hpos.2.1, (ho _).1⟩, hpos.2.2⟩, ?_, rfl, ?_⟩
  · rw [← card_smallSets]
    exact hlen
  · intro j
    refine ⟨(ho _).1, fun i b => (ho _).1, ?_⟩
    intro I O
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    let word' := List.ofFn (fun i : Fin k => decide (i ∈ I)) ++
      List.ofFn (fun i : Fin k => decide (i ∈ O)) ++ [false,true]
    have hword : word' = wordBits I O := by
      unfold word' wordBits
      apply congrArg (fun x : List Bool => x ++ [false,true])
      exact congrArg₂ List.append
        (congrArg List.ofFn (funext fun _ => decide_eq_decide.mpr Iff.rfl))
        (congrArg List.ofFn (funext fun _ => decide_eq_decide.mpr Iff.rfl))
    let view' (C : Finset (Fin n)) := Finset.univ.filter (fun i => p i ∈ C)
    let good (C : Finset (Fin n)) :=
      Cov G C ∧ (∀ a ∈ P, decide (a.1 ∈ C)=a.2) ∧ C.sum w ≤ C0.sum w+j.val ∧
        view' C ⊆ I ∧ Finset.univ \ view' C ⊆ O
    have hgood (C : Finset (Fin n)) :
        good C ↔ Cov G C ∧ Agree P C ∧ C.sum w ≤ C0.sum w+j.val ∧ Fits p C I O := by
      have hp : (∀ a ∈ P, decide (a.1 ∈ C)=a.2) ↔ Agree P C := by
        constructor <;> intro h a ha
        · exact (decide_eq_decide.mpr Iff.rfl).trans (h a ha)
        · exact (decide_eq_decide.mpr Iff.rfl).trans (h a ha)
      have hf : (view' C ⊆ I ∧ Finset.univ \ view' C ⊆ O) ↔ Fits p C I O := by
        simp only [Fits, view', Finset.subset_iff, Finset.mem_sdiff,
          Finset.mem_filter, Finset.mem_univ, true_and]
      change (Cov G C ∧ (∀ a ∈ P, decide (a.1 ∈ C)=a.2) ∧
        C.sum w ≤ C0.sum w+j.val ∧ (view' C ⊆ I ∧ Finset.univ \ view' C ⊆ O)) ↔ _
      rw [hp, hf]
    constructor
    · change ((E.wires word').getD (o (j,none)) false = true) ↔ ∃ C, good C
      rw [hword, hcorrect j none I O]
      exact exists_congr fun C => by
        have hnone : Forced p C none ↔ True := by simp [Forced]
        rw [hnone, and_true]
        exact (hgood C).symm
    · intro i b
      change ((E.wires word').getD (o (j,some (lit i (!b)))) false = true) ↔
        ∃ C, good C ∧ decide (p i ∈ C)=b
      rw [hword, hcorrect j (some (lit i (!b))) I O]
      exact exists_congr fun C => by
        have hval : Forced p C (some (lit i (!b))) ↔ decide (p i ∈ C)=b := by
          have hbool (a b : Bool) : a ≠ !b ↔ a = b := by cases a <;> cases b <;> simp
          simp only [Forced, Option.some.injEq, forall_eq', port_lit, value_lit, hbool] <;>
            (constructor <;> intro h <;> exact (decide_eq_decide.mpr Iff.rfl).trans h)
        rw [hval, hgood C] <;> simp only [and_assoc]
