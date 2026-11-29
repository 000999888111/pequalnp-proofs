import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1540

open PEqualNP.CircuitLowerBounds
open scoped BigOperators

noncomputable section

private def Cov {n : Nat} (G : Finset (Fin n × Fin n)) (C : Finset (Fin n)) : Prop :=
  ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C

private def Agree {n : Nat} (P : Finset (Fin n × Bool)) (C : Finset (Fin n)) : Prop :=
  ∀ a ∈ P, decide (a.1 ∈ C) = a.2

private def Restrict {α : Type} {n : Nat} (v : α → Fin n) (b : α → Bool)
    (Q : Finset α) (C : Finset (Fin n)) : Prop :=
  ∀ a ∈ Q, decide (v a ∈ C) = b a

private def countAt {α : Type} {n : Nat} (Q : Finset α)
    (C : α → Finset (Fin n)) (v : Fin n) : Nat :=
  (Q.filter fun a => v ∈ C a).card

-- Pair thresholds from opposite ends of the frequency range.
private def layer (m c t : Nat) : Nat :=
  (if t < c then 1 else 0) + (if m-1-t < c then 1 else 0)

private theorem layer_le (m c t : Nat) : layer m c t < 3 := by
  unfold layer
  split <;> split <;> omega

private theorem covers_layer {m c d t : Nat} (ht : t < m) (h : m ≤ c+d) :
    2 ≤ layer m c t + layer m d t := by
  unfold layer
  split <;> split <;> split <;> split <;> omega

private theorem layer_symm {m c t : Nat} (ht : t < m) :
    layer m c (m-1-t) = layer m c t := by
  unfold layer
  rw [show m-1-(m-1-t) = t by omega, Nat.add_comm]

private theorem sum_layer {m c t : Nat} (hc : c ≤ m) (ht : t ≤ m) :
    ∑ s ∈ Finset.range t, layer m c s = min t c + (t-(m-c)) := by
  classical
  have hleft : (Finset.range t).filter (fun s => s < c) = Finset.range (min t c) := by
    ext s
    simp [Finset.mem_filter, Nat.lt_min]
  have hright : (Finset.range t).filter (fun s => m-1-s < c) =
      Finset.range t \ Finset.range (min t (m-c)) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff, Nat.lt_min]
    omega
  unfold layer
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, hleft, hright]
  have hsub : Finset.range (min t (m-c)) ⊆ Finset.range t :=
    Finset.range_mono (Nat.min_le_left _ _)
  simp only [Finset.sum_const, nsmul_eq_mul, Nat.mul_one, Finset.card_sdiff_of_subset hsub,
    Finset.card_range]
  change min t c + (t - min t (m-c)) = _
  omega

private abbrev proj (m c t : Nat) (z : Prop) : Prop :=
  layer m c t = 2 ∨ (layer m c t = 1 ∧ z)

private theorem project_count {α : Type} (Q : Finset α) (P : α → Prop)
    [DecidablePred P] {t : Nat} (ht : 2*t < Q.card) :
    let m := Q.card
    let c := (Q.filter P).card
    (Q.filter (fun a => proj m c t (P a))).card +
      (∑ s ∈ Finset.range t, layer m c s) = c + t * layer m c t := by
  classical
  dsimp
  let m := Q.card
  let c := (Q.filter P).card
  change 2*t < m at ht
  change (Q.filter (fun a => proj m c t (P a))).card + _ = c + t * layer m c t
  have hc : c ≤ m := Finset.card_filter_le _ _
  rw [sum_layer hc (by omega : t ≤ m)]
  by_cases hl : c ≤ t
  · have h0 : layer m c t = 0 := by
      unfold layer
      split <;> split <;> omega
    have hf : Q.filter (fun a => proj m c t (P a)) = ∅ := by ext; simp [proj, h0]
    rw [hf, h0, Finset.card_empty]
    omega
  · by_cases hh : m-t ≤ c
    · have h2 : layer m c t = 2 := by
        unfold layer
        split <;> split <;> omega
      have hf : Q.filter (fun a => proj m c t (P a)) = Q := by ext; simp [proj, h2]
      rw [hf, h2]
      change m + _ = _
      omega
    · have h1 : layer m c t = 1 := by
        unfold layer
        split <;> split <;> omega
      have hf : Q.filter (fun a => proj m c t (P a)) = Q.filter P := by ext; simp [proj, h1]
      rw [hf, h1]
      change c + _ = _
      omega

private theorem cov_count {α : Type} {n : Nat} (Q : Finset α) (C : α → Finset (Fin n))
    (G : Finset (Fin n × Fin n)) (hC : ∀ a ∈ Q, Cov G (C a)) {e : Fin n × Fin n} (he : e ∈ G) :
    Q.card ≤ countAt Q C e.1 + countAt Q C e.2 := by
  have h := Finset.card_filter_add_card_filter_not (s := Q) (fun a => e.1 ∈ C a)
  have hsub : {a ∈ Q | e.1 ∉ C a} ⊆ {a ∈ Q | e.2 ∈ C a} := by
    intro a ha
    obtain ⟨ha, hva⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨ha, (hC a ha e he).resolve_left hva⟩
  have hle := Finset.card_le_card hsub
  unfold countAt
  omega

private theorem cost_sum {α : Type} {n : Nat} (Q : Finset α) (C : α → Finset (Fin n))
    (w : Fin n → Nat) :
    ∑ a ∈ Q, (C a).sum w = ∑ v : Fin n, w v * countAt Q C v := by
  classical
  have hf (U : Finset (Fin n)) : U.sum w = ∑ v : Fin n, if v ∈ U then w v else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext
    simp
  simp only [hf]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  rw [← Finset.sum_filter]
  simp [countAt, Finset.sum_const, nsmul_eq_mul, Nat.mul_comm]

private def project {n : Nat} (m : Nat) (c : Fin n → Nat) (t : Nat)
    (C : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun v => proj m (c v) t (v ∈ C)

private theorem mem_project {n : Nat} (m : Nat) (c : Fin n → Nat) (t : Nat)
    (C : Finset (Fin n)) (v : Fin n) :
    v ∈ project m c t C ↔ proj m (c v) t (v ∈ C) := by
  simp [project]

private theorem layer_cost_balance {α : Type} {n : Nat} (Q : Finset α)
    (C : α → Finset (Fin n)) (w : Fin n → Nat) {t : Nat} (ht : 2*t < Q.card) :
    let m := Q.card
    let c := countAt Q C
    let f := fun s => ∑ v : Fin n, w v * layer m (c v) s
    (∑ a ∈ Q, (project m c t (C a)).sum w) + (∑ s ∈ Finset.range t, f s) =
      (∑ a ∈ Q, (C a).sum w) + t*f t := by
  dsimp
  rw [cost_sum, cost_sum, Finset.sum_comm]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]

  apply Finset.sum_congr rfl
  intro v _
  rw [← Finset.mul_sum, Nat.mul_comm t (w v * _), Nat.mul_assoc, Nat.mul_comm (layer _ _ _) t,
    ← Nat.mul_add, ← Nat.mul_add]
  congr 1
  unfold countAt
  simp only [mem_project]
  exact project_count Q (fun a => v ∈ C a) ht

private theorem layer_cost_total {α : Type} {n : Nat} (Q : Finset α)
    (C : α → Finset (Fin n)) (w : Fin n → Nat) :
    (∑ t ∈ Finset.range Q.card, ∑ v : Fin n, w v * layer Q.card (countAt Q C v) t) =
      2 * ∑ a ∈ Q, (C a).sum w := by
  rw [cost_sum, Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  have hc : countAt Q C v ≤ Q.card := Finset.card_filter_le _ _
  rw [← Finset.mul_sum, sum_layer hc le_rfl]
  rw [Nat.min_eq_right hc, show Q.card - (Q.card - countAt Q C v) = countAt Q C v by omega]
  ring

private theorem small_obstruction {α : Type} [DecidableEq α] {n : Nat}
    (G : Finset (Fin n × Fin n)) (w : Fin n → Nat)
    (P : Finset (Fin n × Bool)) (z g j : Nat)
    (hs : ∀ y : Fin n → Fin 3, (∀ e ∈ G, 2 ≤ (y e.1).val + (y e.2).val) →
      2*z ≤ (∑ v : Fin n, w v * (y v).val) + g)
    (v : α → Fin n) (b : α → Bool) (U : Finset α)
    (hu : ¬ ∃ C, Cov G C ∧ Agree P C ∧ C.sum w ≤ z+j ∧ Restrict v b U C) :
    ∃ Q ⊆ U, Q.card ≤ g+2*(j+1) ∧
      ¬ ∃ C, Cov G C ∧ Agree P C ∧ C.sum w ≤ z+j ∧ Restrict v b Q C := by
  classical
  let bad := fun Q => ¬ ∃ C, Cov G C ∧ Agree P C ∧ C.sum w ≤ z+j ∧ Restrict v b Q C
  let A := U.powerset.filter bad
  obtain ⟨Q, hQ, hmin⟩ := Finset.exists_min_image A Finset.card
    ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl U), hu⟩⟩
  obtain ⟨hsub, hbad⟩ := Finset.mem_filter.mp hQ
  have hsub := Finset.mem_powerset.mp hsub
  refine ⟨Q, hsub, ?_, hbad⟩
  by_contra! hbig
  have hdel (a : α) (ha : a ∈ Q) :
      ∃ C, Cov G C ∧ Agree P C ∧ C.sum w ≤ z+j ∧ Restrict v b (Q.erase a) C := by
    by_contra hn
    have hh := hmin (Q.erase a) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset a Q).trans hsub), hn⟩)
    rw [Finset.card_erase_of_mem ha] at hh
    omega
  choose Y hY using fun a : Q => hdel a.val a.property
  let C : α → Finset (Fin n) := fun a => if ha : a ∈ Q then Y ⟨a, ha⟩ else ∅
  have hC (a : α) (ha : a ∈ Q) :
      Cov G (C a) ∧ Agree P (C a) ∧ (C a).sum w ≤ z+j ∧ Restrict v b (Q.erase a) (C a) := by
    simpa [C, ha] using hY ⟨a, ha⟩
  let m := Q.card
  have hm : 2 < m := by dsimp [m]; omega
  let c := countAt Q C
  let f := fun t => ∑ x : Fin n, w x * layer m (c x) t
  have hfeas (t : Nat) (ht : t < m) (e : Fin n × Fin n) (he : e ∈ G) :
      2 ≤ layer m (c e.1) t + layer m (c e.2) t :=
    covers_layer ht (cov_count Q C G (fun a ha => (hC a ha).1) he)
  have hbase : 2*z ≤ f 0 + g :=
    hs (fun x => ⟨layer m (c x) 0, layer_le _ _ _⟩) (hfeas 0 (by omega))
  have forced (t : Nat) (ht : 0 < t) (ht' : 2*t < m) (a : α) (x : Fin n) (d : Bool)
      (he : ∀ i ∈ Q, i ≠ a → decide (x ∈ C i) = d) (i : α) :
      decide (x ∈ project m c t (C i)) = d := by
    have hcard (s : Finset α) (hh : Q.erase a ⊆ s) : m-1 ≤ s.card := by
      have h := Finset.card_le_card hh
      by_cases ha : a ∈ Q
      · rwa [Finset.card_erase_of_mem ha] at h
      · rw [Finset.erase_eq_of_notMem ha] at h
        omega
    have hle : c x ≤ m := Finset.card_filter_le _ _
    cases d
    · have hl : c x ≤ 1 := by
        have h := hcard (Q.filter fun i => x ∉ C i) (by
          intro l hl
          obtain ⟨hne, hl⟩ := Finset.mem_erase.mp hl
          exact Finset.mem_filter.mpr ⟨hl, decide_eq_false_iff_not.mp (he l hl hne)⟩)
        have hadd := Finset.card_filter_add_card_filter_not (s := Q) (fun i => x ∈ C i)
        change c x + _ = m at hadd
        omega
      have h0 : layer m (c x) t = 0 := by
        unfold layer
        split <;> split <;> omega
      apply decide_eq_false_iff_not.mpr
      simp [mem_project, proj, h0]
    · have hl : m-1 ≤ c x := hcard (Q.filter fun i => x ∈ C i) (by
        intro l hl
        obtain ⟨hne, hl⟩ := Finset.mem_erase.mp hl
        exact Finset.mem_filter.mpr ⟨hl, decide_eq_true_eq.mp (he l hl hne)⟩)
      have h2 : layer m (c x) t = 2 := by
        unfold layer
        split <;> split <;> omega
      apply decide_eq_true_eq.mpr
      simp [mem_project, proj, h2]
  have hstrict (t : Nat) (ht : 0 < t) (ht' : 2*t < m) (a : α) (ha : a ∈ Q) :
      (C a).sum w + 1 ≤ (project m c t (C a)).sum w := by
    let B := project m c t (C a)
    have hcov : Cov G B := by
      intro e he
      have hs := hfeas t (by omega) e he
      have hl := layer_le m (c e.1) t
      have hr := layer_le m (c e.2) t
      change e.1 ∈ project m c t (C a) ∨ e.2 ∈ project m c t (C a)
      rw [mem_project, mem_project]
      unfold proj
      rcases (hC a ha).1 e he with h | h
      · by_cases h1 : layer m (c e.1) t = 1
        · exact Or.inl (Or.inr ⟨h1, h⟩)
        · by_cases h2 : layer m (c e.1) t = 2
          · exact Or.inl (Or.inl h2)
          · exact Or.inr (Or.inl (by omega))
      · by_cases h1 : layer m (c e.2) t = 1
        · exact Or.inr (Or.inr ⟨h1, h⟩)
        · by_cases h2 : layer m (c e.2) t = 2
          · exact Or.inr (Or.inl h2)
          · exact Or.inl (Or.inl (by omega))
    have hp : Agree P B := by
      intro x hx
      exact forced t ht ht' a x.1 x.2 (fun i hi _ => (hC i hi).2.1 x hx) a
    have hpin : Restrict v b Q B := by
      intro l hl
      exact forced t ht ht' l (v l) (b l) (fun i hi hn =>
        (hC i hi).2.2.2 l (Finset.mem_erase.mpr ⟨Ne.symm hn, hl⟩)) a
    have hbudget : ¬ B.sum w ≤ z+j := fun hb => hbad ⟨B, hcov, hp, hb, hpin⟩
    have hle := (hC a ha).2.2.1
    change _ ≤ B.sum w
    omega
  -- Each interior pair costs at least one unit per leave-one-out cover above the first pair.
  have hinner (t : Nat) (ht : 0 < t) (ht' : 2*t < m) : f 0 + m ≤ f t := by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      have hsum := Finset.sum_le_sum (s := Q) (fun a ha => hstrict t ht ht' a ha)
      rw [Finset.sum_add_distrib] at hsum
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.mul_one] at hsum
      have hbal := layer_cost_balance Q C w ht'
      change (∑ a ∈ Q, (project m c t (C a)).sum w) + (∑ s ∈ Finset.range t, f s) =
        (∑ a ∈ Q, (C a).sum w) + t*f t at hbal
      have hlow : f 0 + (t-1)*(f 0+m) ≤ ∑ s ∈ Finset.range t, f s := by
        have hle : ∑ s ∈ Finset.range t, (f 0 + if s ≠ 0 then m else 0) ≤
            ∑ s ∈ Finset.range t, f s :=
          Finset.sum_le_sum fun s hs => by
            by_cases hzero : s = 0
            · simp [hzero]
            · have hst := Finset.mem_range.mp hs
              simpa [hzero] using ih s hst (by omega) (by omega)
        rw [Finset.sum_add_distrib, ← Finset.sum_filter] at hle
        have hfilter : (Finset.range t).filter (fun s => s ≠ 0) = (Finset.range t).erase 0 := by
          ext s
          simp [and_comm]
        have hz : 0 ∈ Finset.range t := Finset.mem_range.mpr ht
        rw [hfilter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
          Finset.card_range, Finset.card_erase_of_mem hz, Finset.card_range] at hle
        have hc : t-1+1 = t := by omega
        nlinarith
      change _ + m ≤ _ at hsum
      have hh : t*(f 0+m) ≤ t*f t := by
        have hc : t-1+1 = t := by omega
        nlinarith
      exact Nat.le_of_mul_le_mul_left hh ht
  let M := (Finset.range m) \ ({0, m-1} : Finset Nat)
  have hcard : M.card = m-2 := by
    have hne : 0 ≠ m-1 := by omega
    have hsub' : ({0, m-1} : Finset Nat) ⊆ Finset.range m := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_range]
      rcases hx with rfl | rfl <;> omega
    simp [M, Finset.card_sdiff_of_subset hsub', hne]
  have hsy (t : Nat) (ht : t < m) : f (m-1-t) = f t := by
    apply Finset.sum_congr rfl
    intro x _
    rw [layer_symm ht]
  have hlow : m*f 0 + (m-2)*m ≤ ∑ t ∈ Finset.range m, f t := by
    have hle : ∑ t ∈ Finset.range m, (f 0 + if t ∈ M then m else 0) ≤
        ∑ t ∈ Finset.range m, f t := by
      apply Finset.sum_le_sum
      intro t ht
      have ht' := Finset.mem_range.mp ht
      by_cases hM : t ∈ M
      · have hh := (Finset.mem_sdiff.mp hM).2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hh
        simp only [if_pos hM]
        by_cases hhalf : 2*t < m
        · exact hinner t (by omega) hhalf
        · rw [← hsy t ht']
          exact hinner (m-1-t) (by omega) (by omega)
      · simp only [if_neg hM, Nat.add_zero]
        have hh : t ∈ ({0, m-1} : Finset Nat) := by
          by_contra hn
          exact hM (Finset.mem_sdiff.mpr ⟨ht, hn⟩)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hh
        rcases hh with rfl | rfl
        · rfl
        · exact (hsy 0 (by omega)).ge
    rw [Finset.sum_add_distrib, ← Finset.sum_filter] at hle
    have hf : (Finset.range m).filter (fun t => t ∈ M) = M := by
      ext t
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun h => ⟨(Finset.mem_sdiff.mp h).1, h⟩⟩
    simpa [hf, hcard, Finset.sum_const, nsmul_eq_mul] using hle
  have htot := layer_cost_total Q C w
  change (∑ t ∈ Finset.range m, f t) = _ at htot
  rw [htot] at hlow
  have hhi : (∑ a ∈ Q, (C a).sum w) ≤ m*(z+j) := by
    simpa [m] using Finset.sum_le_sum (s := Q) (fun a ha => (hC a ha).2.2.1)
  have hh : m*(m-2) ≤ m*(g+2*j) := by
    have hl := Nat.mul_le_mul_left m hbase
    have hu := Nat.mul_le_mul_left 2 hhi
    nlinarith
  have hh' := Nat.le_of_mul_le_mul_left hh (by omega : 0 < m)
  change g+2*(j+1) < m at hbig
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

private theorem W.one {n : Nat} (g : List Gate) (hn : 2 ≤ n) :
    W n g (n-1) (fun _ => True) :=
  (W.input g (by omega)).conv (fun x hx => by change (x.getD (n-1) false = true) ↔ True; exact iff_true_intro hx.2.2)

private theorem W.zero {n : Nat} (g : List Gate) (hn : 2 ≤ n) :
    W n g (n-2) (fun _ => False) :=
  (W.input g (by omega)).conv (fun x hx => by change (x.getD (n-2) false = true) ↔ False; rw [hx.2.1]; decide)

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
    have hix := hi.2 x hx
    have hjx := hj.2 x hx
    simp only [List.getD_eq_getElem?_getD] at hix hjx
    cases andOp <;> simp [a, GateOp.eval, hix, hjx]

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
    · exact (W.zero g hn).conv (by simp [Coll])
    · exact (W.one g hn).conv (by simp [Coll])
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

-- A clause extends a smaller clause by one permission, sharing the shorter wire.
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
      refine ⟨s, m+2-2, (Ext.refl hs.2).mono (by decide), (W.zero s (by omega)).conv ?_⟩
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

-- A clause belongs to one budget, and it is shortened once for each of its permissions.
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
      exact hh.trans (Nat.succ_le_succ (mem_smallSets.mp hQ))
    _ = _ := by simp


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
  have hh := rankedTable (fun a : Channel m r => r-a.1.val) dep (Tail d life)
    Finset.univ g hg hsmall (fun _ _ => Finset.subset_univ _)
  rw [channelCard] at hh
  obtain ⟨g', o, hx, hw⟩ := hh (by
    intro a _ t _ ht o ho
    have hb := (hu a).lift ht
    by_cases h : a.1.val+1 < r+1
    · let b : Channel m r := (⟨a.1.val+1, h⟩, a.2)
      have hd : b ∈ dep a := by
        unfold dep
        rw [dif_pos h]
        exact Finset.mem_singleton_self _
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
        exact H Q hA (by omega) hU)
  exact ⟨g', o, hx, fun a => hw a (Finset.mem_univ _)⟩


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
  let L := (smallSets m d).card
  let C := (r+1)*(m+1)
  have hL : L + ∑ a : Channel m r, (bucket d life a).card ≤ L*(d+2) := by
    calc
      _ ≤ L + L*(d+1) := Nat.add_le_add_left hc _
      _ = _ := by ring
  change L + (∑ a : Channel m r, (bucket d life a).card) + C + C ≤ L*(d+2) + 2*C
  rw [Nat.add_assoc (L + _), Nat.two_mul]
  exact Nat.add_le_add_right hL _



private theorem lifeExists (r : Nat) (F : Nat → Prop) : ∃ j, r+1 ≤ j ∨ F j :=
  ⟨r+1, Or.inl le_rfl⟩

private noncomputable def lifetime (r : Nat) (F : Nat → Prop) : Nat :=
  @Nat.find (fun j => r+1 ≤ j ∨ F j) (fun _ => Classical.propDecidable _) (lifeExists r F)

private theorem lifetime_bound (r : Nat) (F : Nat → Prop) : lifetime r F ≤ r+1 :=
  @Nat.find_min' (fun j => r+1 ≤ j ∨ F j) (fun _ => Classical.propDecidable _)
    (lifeExists r F) _ (Or.inl le_rfl)

private theorem lifetime_iff (r : Nat) (F : Nat → Prop) (hm : Monotone F)
    (j : Fin (r+1)) : j.val < lifetime r F ↔ ¬ F j.val := by
  constructor
  · intro h hf
    exact @Nat.find_min (fun j => r+1 ≤ j ∨ F j) (fun _ => Classical.propDecidable _)
      (lifeExists r F) _ h (Or.inr hf)
  · intro h
    by_contra! hh
    have hs : r+1 ≤ lifetime r F ∨ F (lifetime r F) :=
      @Nat.find_spec (fun j => r+1 ≤ j ∨ F j) (fun _ => Classical.propDecidable _) (lifeExists r F)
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


private def Can {m n : Nat} (G : Finset (Fin n × Fin n)) (w : Fin n → Nat)
    (P : Finset (Fin n × Bool)) (z : Nat)
    (v : Fin m → Fin n) (b : Fin m → Bool) (Q : Finset (Fin m)) (j : Nat) : Prop :=
  ∃ C, Cov G C ∧ Agree P C ∧ C.sum w ≤ z+j ∧ Restrict v b Q C

private theorem bank_correct {m n r : Nat} (G : Finset (Fin n × Fin n)) (w : Fin n → Nat)
    (P : Finset (Fin n × Bool)) (z g : Nat)
    (hs : ∀ y : Fin n → Fin 3, (∀ e ∈ G, 2 ≤ (y e.1).val + (y e.2).val) →
      2*z ≤ (∑ v : Fin n, w v * (y v).val) + g)
    (v : Fin m → Fin n) (b : Fin m → Bool) (j : Fin (r+1)) (u : Option (Fin m))
    (x : List Bool) :
    Output (min m (g+2*(r+1))) (fun Q => lifetime r (Can G w P z v b Q)) (j,u) x ↔
      Can G w P z v b (banned u x) j.val := by
  rw [output_iff]
  have hm (Q : Finset (Fin m)) : Monotone (Can G w P z v b Q) := by
    intro i l hi
    rintro ⟨C, hc, hp, hcost, hQ⟩
    exact ⟨C, hc, hp, hcost.trans (Nat.add_le_add_left hi _), hQ⟩
  constructor
  · intro h
    by_contra hn
    obtain ⟨Q, hsub, hcard, hbad⟩ := small_obstruction G w P z g j.val hs v b (banned u x) hn
    have hcard' : Q ∈ smallSets m (min m (g+2*(r+1))) := by
      have hcardm : Q.card ≤ m := by simpa using Finset.card_le_univ Q
      exact mem_smallSets.mpr (Nat.le_min.mpr ⟨hcardm, hcard.trans (by have := j.isLt; omega)⟩)
    exact h Q hcard' hsub ((lifetime_iff r _ (hm Q) j).mpr hbad)
  · rintro ⟨C, hc, hp, hcost, hQ⟩ Q _ hsub hh
    exact (lifetime_iff r _ (hm Q) j).mp hh ⟨C, hc, hp, hcost, fun a ha => hQ a (hsub ha)⟩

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
  let bits := List.ofFn (fun j : Fin k => decide (j ∈ I)) ++
    List.ofFn (fun j : Fin k => decide (j ∈ O))
  have hl : bits.length = 2*k := by simp [bits]; omega
  change Input (2*k+2) (bits ++ [false, true])
  refine ⟨by simp [hl], ?_, ?_⟩
  · rw [List.getD_append_right _ _ _ _ (by omega), hl]
    simp
  · rw [List.getD_append_right _ _ _ _ (by omega), hl]
    rw [show 2*k+2-1-2*k = 1 by omega]
    rfl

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
      change decide (p (port (lit i b)) ∈ C) = !value (lit i b) at hh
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
  · unfold PEqualNP.NotBracket.notCount
    apply List.length_eq_zero_iff.mpr
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    rcases (h.1 a ha).1 with hop | hop <;> simp [hop]



end
end PEqualNP.Outside.L_lib_1540

open PEqualNP.Outside.L_lib_1540

theorem PEqualNP.Outside.L_lib_1540 : letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
let valid := fun (h : Nat) (D : PEqualNP.CircuitLowerBounds.Circuit) => PEqualNP.MetaComplexity.FanInTwo D ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack (h+2) D ∧ D.output < h+2+D.size
let pos := fun (h : Nat) (D : PEqualNP.CircuitLowerBounds.Circuit) => valid h D ∧ PEqualNP.NotBracket.notCount D=0
let cover := fun {N : Nat} (G : Finset (Fin N × Fin N)) (C : Finset (Fin N)) =>
  ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
let opt := fun {N : Nat} (G : Finset (Fin N × Fin N)) (w : Fin N → Nat) (C : Finset (Fin N)) =>
  cover G C ∧ ∀ B, cover G B → C.sum w ≤ B.sum w
let view := fun {k N : Nat} (p : Fin k → Fin N) (C : Finset (Fin N)) =>
  Finset.univ.filter (fun i => p i ∈ C)
let word := fun {k : Nat} (ones zeros : Finset (Fin k)) =>
  List.ofFn (fun j : Fin k => decide (j ∈ ones)) ++
  List.ofFn (fun j : Fin k => decide (j ∈ zeros)) ++ [false,true]
let fits := fun {k : Nat} (X I O : Finset (Fin k)) => X ⊆ I ∧ Finset.univ \ X ⊆ O
let pins := fun {n : Nat} (Q : Finset (Fin n × Bool)) (C : Finset (Fin n)) =>
  ∀ a ∈ Q, decide (a.1 ∈ C)=a.2
let slack := fun {n : Nat} (G : Finset (Fin n × Fin n)) (w : Fin n → Nat)
  (C0 : Finset (Fin n)) (g : Nat) =>
  ∀ y : Fin n → Fin 3, (∀ e ∈ G, 2 ≤ (y e.1).val + (y e.2).val) →
    2*C0.sum w ≤ (∑ v : Fin n, w v * (y v).val) + g
∀ (k n r g : Nat) (G : Finset (Fin n × Fin n)) (w : Fin n → Nat) (p : Fin k → Fin n)
  (C0 : Finset (Fin n)) (P : Finset (Fin n × Bool)),
 (∀ e ∈ G, e.1 < e.2) → opt G w C0 → slack G w C0 g →
let h := min (2*k) (g+2*(r+1))
let L := (Finset.range (h+1)).sum (fun j => (2*k).choose j)
∃ (E : PEqualNP.CircuitLowerBounds.Circuit) (out : Fin (r+1) → Nat) (tap : Fin (r+1) → Fin k → Bool → Nat),
  pos (2*k) E ∧ E.size ≤ (h+2)*L+(4*k+3)*(r+1) ∧
  E.output=out (Fin.last r) ∧ ∀ j : Fin (r+1), out j < 2*k+2+E.size ∧
   (∀ i b, tap j i b < 2*k+2+E.size) ∧
   ∀ I O : Finset (Fin k),
    let ws := E.wires (word I O)
    let good := fun C => cover G C ∧ pins P C ∧ C.sum w ≤ C0.sum w+j.val ∧ fits (view p C) I O
    (ws.getD (out j) false=true ↔ ∃ C, good C) ∧
    ∀ i b, (ws.getD (tap j i b) false=true ↔ ∃ C, good C ∧ decide (p i ∈ C)=b) := by
  dsimp only
  intro k n r g G w p C0 P _ _ hs
  classical
  let h := min (2*k) (g+2*(r+1))
  let life (Q : Finset (Fin (2*k))) :=
    lifetime r (Can G w P (C0.sum w) (p ∘ port) (fun a => !value a) Q)
  obtain ⟨gs, o, he, ho⟩ :=
    branchBank (2*k) r h life (fun _ => lifetime_bound _ _) [] (Well.nil _)
  let out (j : Fin (r+1)) := o (j, none)
  let tap (j : Fin (r+1)) (i : Fin k) (b : Bool) := o (j, some (lit i (!b)))
  let E : PEqualNP.CircuitLowerBounds.Circuit := ⟨gs, out (Fin.last r)⟩
  have hpos := positive_gates he.2 (out (Fin.last r))
  have hcard : (smallSets (2*k) h).card = (Finset.range (h+1)).sum (fun j => (2*k).choose j) := by
    rw [card_smallSets, Nat.min_eq_right]
    exact Nat.min_le_left _ _
  have hlen : gs.length ≤ (h+2)*(smallSets (2*k) h).card+(4*k+3)*(r+1) := by
    obtain ⟨t, ht, hc⟩ := he.1
    simp only [List.nil_append] at ht
    rw [ht]
    apply hc.trans
    rw [Nat.mul_comm (smallSets (2*k) h).card (h+2)]
    apply Nat.add_le_add_left
    rw [Nat.mul_comm (r+1), ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have hcorrect (j : Fin (r+1)) (u : Option (Fin (2*k))) (I O : Finset (Fin k)) :
      ((E.wires (wordBits I O)).getD (o (j,u)) false = true) ↔
      ∃ C, Cov G C ∧ Agree P C ∧ C.sum w ≤ C0.sum w+j.val ∧ Fits p C I O ∧ Forced p C u := by
    refine ((ho (j,u)).2 _ (word_input I O)).trans
      ((bank_correct G w P (C0.sum w) g hs (p ∘ port) (fun a => !value a)
        j u (wordBits I O)).trans ?_)
    unfold Can
    simp only [restrict_word, and_assoc]
  refine ⟨E, out, tap, ⟨⟨hpos.1, hpos.2.1, (ho _).1⟩, hpos.2.2⟩, ?_, rfl, ?_⟩
  · exact hcard ▸ hlen
  · intro j
    refine ⟨(ho _).1, fun i b => (ho _).1, ?_⟩
    intro I O
    have hi : (List.ofFn fun i : Fin k => @decide (i ∈ I) (Classical.propDecidable _)) =
        List.ofFn (fun i : Fin k => decide (i ∈ I)) :=
      congrArg List.ofFn (funext fun _ => decide_eq_decide.mpr Iff.rfl)
    have hz : (List.ofFn fun i : Fin k => @decide (i ∈ O) (Classical.propDecidable _)) =
        List.ofFn (fun i : Fin k => decide (i ∈ O)) :=
      congrArg List.ofFn (funext fun _ => decide_eq_decide.mpr Iff.rfl)
    have hmem (i : Fin n) (C : Finset (Fin n)) :
        @decide (i ∈ C) (Classical.propDecidable _) = decide (i ∈ C) :=
      decide_eq_decide.mpr Iff.rfl
    rw [hi, hz]
    simp only [hmem]
    constructor
    · change (E.wires (wordBits I O)).getD (o (j, none)) false = true ↔ _
      rw [hcorrect j none I O]
      simp only [Forced, reduceCtorEq, false_implies, implies_true, and_true, Cov, Agree,
        Fits, Finset.subset_iff, Finset.mem_sdiff, Finset.mem_filter]
    · intro i b
      change (E.wires (wordBits I O)).getD (o (j, some (lit i (!b)))) false = true ↔ _
      rw [hcorrect j (some (lit i (!b))) I O]
      simp only [Forced, Option.some.injEq, forall_eq', port_lit, value_lit]
      have hbool (a b : Bool) : a ≠ !b ↔ a = b := by cases a <;> cases b <;> decide
      simp only [hbool, and_assoc, Cov, Agree, Fits, Finset.subset_iff,
        Finset.mem_sdiff, Finset.mem_filter]
