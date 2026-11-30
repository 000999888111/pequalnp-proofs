import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_77447

section Finite

variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]
variable (adj : V → V → Prop) (z : V → I)

def row (i : I) : Finset V := Finset.univ.filter fun v => z v = i

noncomputable def misses (v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun u => z u ≠ z v ∧ ¬ adj v u

def Independent (s : Finset V) : Prop :=
  ∀ v ∈ s, ∀ u ∈ s, ¬ adj v u

omit [DecidableEq V] in
lemma mem_row {v : V} {i : I} : v ∈ row z i ↔ z v = i := by
  simp [row]

omit [DecidableEq V] in
lemma mem_misses {v u : V} : u ∈ misses adj z v ↔ z u ≠ z v ∧ ¬ adj v u := by
  classical
  simp [misses]

lemma mixed_card_bound {s : Finset V} {h : Nat}
    (degree : ∀ v, (misses adj z v).card ≤ h)
    (ind : Independent adj s) {v w : V} (hv : v ∈ s) (hw : w ∈ s)
    (diff : z v ≠ z w) :
    (s \ row z (z v)).card ≤ h ∧ (s ∩ row z (z v)).card ≤ h := by
  constructor
  · refine (Finset.card_le_card (t := misses adj z v) ?_).trans (degree v)
    intro u hu
    simp only [Finset.mem_sdiff, mem_row] at hu
    exact (mem_misses adj z).2 ⟨hu.2, ind v hv u hu.1⟩
  · refine (Finset.card_le_card (t := misses adj z w) ?_).trans (degree w)
    intro u hu
    simp only [Finset.mem_inter, mem_row] at hu
    exact (mem_misses adj z).2 ⟨hu.2.trans_ne diff, ind w hw u hu.1⟩

lemma mixed_forced {s : Finset V} {h : Nat}
    (degree : ∀ v, (misses adj z v).card ≤ h)
    (ind : Independent adj s) (large : 2 * h ≤ s.card)
    {v w : V} (hv : v ∈ s) (hw : w ∈ s) (diff : z v ≠ z w) :
    s = misses adj z v ∪ misses adj z w := by
  obtain ⟨out, inside⟩ := mixed_card_bound adj z degree ind hv hw diff
  have decomp := Finset.card_sdiff_add_card_inter s (row z (z v))
  have outEq : (s \ row z (z v)).card = h := by omega
  have inEq : (s ∩ row z (z v)).card = h := by omega
  have outSet : s \ row z (z v) = misses adj z v := by
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [outEq]; exact degree v)
    intro u hu
    simp only [Finset.mem_sdiff, mem_row] at hu
    exact (mem_misses adj z).2 ⟨hu.2, ind v hv u hu.1⟩
  have inSet : s ∩ row z (z v) = misses adj z w := by
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [inEq]; exact degree w)
    intro u hu
    simp only [Finset.mem_inter, mem_row] at hu
    exact (mem_misses adj z).2 ⟨hu.2.trans_ne diff, ind w hw u hu.1⟩
  rw [← outSet, ← inSet]
  ext u
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
  tauto

lemma mixed_unique {s t : Finset V} {h : Nat}
    (degree : ∀ v, (misses adj z v).card ≤ h)
    (indS : Independent adj s) (indT : Independent adj t)
    (largeS : 2 * h ≤ s.card) (largeT : 2 * h ≤ t.card)
    {v a b : V} (hvs : v ∈ s) (hvt : v ∈ t)
    (ha : a ∈ s) (hb : b ∈ t) (da : z v ≠ z a) (db : z v ≠ z b) :
    s = t := by
  have he : t = misses adj z v ∪ misses adj z b :=
    mixed_forced adj z degree indT largeT hvt hb db
  have hat : a ∈ t := by
    rw [he]
    exact Finset.mem_union_left _ ((mem_misses adj z).2 ⟨da.symm, indS v hvs a ha⟩)
  exact (mixed_forced adj z degree indS largeS hvs ha da).trans
    (mixed_forced adj z degree indT largeT hvt hat da).symm

noncomputable def common (a b : V) : Finset V := by
  classical
  exact Finset.univ.filter fun u => ¬ adj a u ∧ ¬ adj b u

noncomputable def hits (s : Finset V) (u : V) : Finset V := by
  classical
  exact s.filter fun v => adj u v

noncomputable def trim (h : Nat) (s : Finset V) : Finset V := by
  classical
  exact s.filter fun u => (hits adj s u).card < h

omit [DecidableEq V] in
lemma mem_common {a b u : V} : u ∈ common adj a b ↔ ¬ adj a u ∧ ¬ adj b u := by
  classical
  simp [common]

omit [Fintype V] [DecidableEq V] in
lemma mem_hits {s : Finset V} {u v : V} :
    v ∈ hits adj s u ↔ v ∈ s ∧ adj u v := by
  classical
  simp [hits]

omit [Fintype V] [DecidableEq V] in
lemma mem_trim {h : Nat} {s : Finset V} {u : V} :
    u ∈ trim adj h s ↔ u ∈ s ∧ (hits adj s u).card < h := by
  classical
  simp [trim]

lemma row_pair {h : Nat} (pos : 0 < h)
    (sym : ∀ u v, adj u v → adj v u)
    (degree : ∀ v, (misses adj z v).card ≤ h)
    {i : I} (large : 2 * h ≤ (row z i).card) :
    ∃ a ∈ row z i, ∃ b ∈ row z i,
      (misses adj z a ∩ misses adj z b).card < h := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (row z i).card)
  by_contra! contra
  have both (b : V) (hb : b ∈ row z i) :
      misses adj z a ∩ misses adj z b = misses adj z a ∧
        misses adj z a ∩ misses adj z b = misses adj z b := by
    have bound := contra a ha b hb
    exact ⟨Finset.eq_of_subset_of_card_le Finset.inter_subset_left ((degree a).trans bound),
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right ((degree b).trans bound)⟩
  have nonempty : 0 < (misses adj z a).card := by
    have bound := contra a ha a ha
    simpa using pos.trans_le bound
  obtain ⟨u, hu⟩ := Finset.card_pos.mp nonempty
  have sub : row z i ⊆ misses adj z u := by
    intro b hb
    obtain ⟨eqA, eqB⟩ := both b hb
    have hub := (mem_misses adj z).1 ((eqA.symm.trans eqB) ▸ hu)
    exact (mem_misses adj z).2 ⟨hub.1.symm, fun e => hub.2 (sym _ _ e)⟩
  have := (Finset.card_le_card sub).trans (degree u)
  omega

lemma trim_of_row {h : Nat} (pos : 0 < h)
    (sym : ∀ u v, adj u v → adj v u)
    (degree : ∀ v, (misses adj z v).card ≤ h)
    {i : I} (large : 2 * h ≤ (row z i).card) (ind : Independent adj (row z i)) :
    ∃ a ∈ row z i, ∃ b ∈ row z i, trim adj h (common adj a b) = row z i := by
  classical
  obtain ⟨a, ha, b, hb, few⟩ := row_pair adj z pos sym degree large
  refine ⟨a, ha, b, hb, ?_⟩
  have sub : row z i ⊆ common adj a b := by
    intro u hu
    exact (mem_common adj).2 ⟨ind a ha u hu, ind b hb u hu⟩
  ext u
  rw [mem_trim]
  constructor
  · rintro ⟨_, low⟩
    by_contra hu
    have dis : Disjoint (row z i ∩ misses adj z u) (hits adj (common adj a b) u) := by
      rw [Finset.disjoint_left]
      intro v hv he
      exact ((mem_misses adj z).1 (Finset.mem_inter.1 hv).2).2 ((mem_hits adj).1 he).2
    have cover : row z i ⊆ (row z i ∩ misses adj z u) ∪ hits adj (common adj a b) u := by
      intro v hv
      by_cases e : adj u v
      · exact Finset.mem_union_right _ ((mem_hits adj).2 ⟨sub hv, e⟩)
      · exact Finset.mem_union_left _ (Finset.mem_inter.2
          ⟨hv, (mem_misses adj z).2 ⟨((mem_row z).1 hv).trans_ne (Ne.symm ((mem_row z).not.1 hu)), e⟩⟩)
    have := Finset.card_le_card cover
    rw [Finset.card_union_of_disjoint dis] at this
    have := (Finset.card_le_card
      (Finset.inter_subset_right : row z i ∩ misses adj z u ⊆ misses adj z u)).trans (degree u)
    omega
  · intro hu
    refine ⟨sub hu, (Finset.card_le_card (t := misses adj z a ∩ misses adj z b) ?_).trans_lt few⟩
    intro v hv
    obtain ⟨hc, e⟩ := (mem_hits adj).1 hv
    have out : z v ≠ i := fun eq => ind u hu v ((mem_row z).2 eq) e
    obtain ⟨av, bv⟩ := (mem_common adj).1 hc
    exact Finset.mem_inter.2 ⟨(mem_misses adj z).2 ⟨out.trans_eq ((mem_row z).1 ha).symm, av⟩,
      (mem_misses adj z).2 ⟨out.trans_eq ((mem_row z).1 hb).symm, bv⟩⟩

lemma mixed_size_le {s : Finset V} {h : Nat}
    (degree : ∀ v, (misses adj z v).card ≤ h)
    (ind : Independent adj s) {v w : V} (hv : v ∈ s) (hw : w ∈ s)
    (diff : z v ≠ z w) : s.card ≤ 2 * h := by
  obtain ⟨out, inside⟩ := mixed_card_bound adj z degree ind hv hw diff
  have eq := Finset.card_sdiff_add_card_inter s (row z (z v))
  omega

lemma nonpure_card {f : V → I} {h : Nat} {j : I}
    (degree : ∀ v, (misses adj z v).card ≤ h)
    (ind : Independent adj (row f j))
    (np : ¬ ∃ i, (row f j).Nonempty ∧ row f j ⊆ row z i) :
    (row f j).card ≤ 2 * h := by
  rcases (row f j).eq_empty_or_nonempty with empty | ne
  · simp [empty]
  · obtain ⟨v, hv⟩ := ne
    have nd : ¬ row f j ⊆ row z (z v) := fun sub => np ⟨_, ⟨v, hv⟩, sub⟩
    obtain ⟨w, hw, diff⟩ := Finset.not_subset.1 nd
    exact mixed_size_le adj z degree ind hv hw (Ne.symm ((mem_row z).not.1 diff))

lemma partition_transfer {f : V → I} [Fintype I] {h : Nat}
    (degree : ∀ v, (misses adj z v).card ≤ h)
    (size : ∀ i, max 1 (2 * h) ≤ (row z i).card)
    (ind : ∀ j, Independent adj (row f j)) :
    (∀ j, max 1 (2 * h) ≤ (row f j).card) ∧
      (∀ v, (misses adj f v).card ≤ h) := by
  classical
  let pure (j : I) := ∃ i, (row f j).Nonempty ∧ row f j ⊆ row z i
  let label (j : I) := if hj : pure j then Classical.choose hj else j
  have label_spec {j : I} (hj : pure j) :
      (row f j).Nonempty ∧ row f j ⊆ row z (label j) := by
    simpa only [label, dite_eq_left hj] using Classical.choose_spec hj
  let P := Finset.univ.filter pure
  let R := P.image label
  let M := Finset.univ \ P
  let U := Finset.univ \ R
  let A : Finset V := Finset.univ.filter fun v => z v ∈ U
  let B : Finset V := Finset.univ.filter fun v => f v ∈ M
  let m := max 1 (2 * h)
  have mpos : 0 < m := by omega
  have countM : M.card ≤ U.card := by
    have pR : R.card ≤ P.card := Finset.card_image_le
    simp only [M, U, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    omega
  have sub : A ⊆ B := by
    intro v hv
    have hu : z v ∉ R := by simpa [A, U] using hv
    simp only [B, M, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    intro hp
    have vF : v ∈ row f (f v) := (mem_row f).2 rfl
    exact hu ((mem_row z).1 ((label_spec ((Finset.mem_filter.1 hp).2)).2 vF) ▸
      Finset.mem_image_of_mem label hp)
  have sumA : (∑ i ∈ U, (row z i).card) = A.card :=
    Finset.sum_card_fiberwise_eq_card_filter Finset.univ U z
  have sumB : (∑ j ∈ M, (row f j).card) = B.card :=
    Finset.sum_card_fiberwise_eq_card_filter Finset.univ M f
  have alo : U.card * m ≤ A.card := by
    rw [← sumA, ← Finset.sum_const_nat (fun _ _ => (rfl : m = m))]
    exact Finset.sum_le_sum (fun i _ => size i)
  have upper {j : I} (hj : j ∈ M) : (row f j).card ≤ m := by
    have np : ¬ pure j := by simpa [M, P] using hj
    exact (nonpure_card adj z degree (ind j) np).trans (le_max_right _ _)
  have bup : B.card ≤ M.card * m := by
    rw [← sumB, ← Finset.sum_const_nat (fun _ _ => (rfl : m = m))]
    exact Finset.sum_le_sum (fun j hj => upper hj)
  have mulEq : U.card * m = M.card * m :=
    le_antisymm (alo.trans ((Finset.card_le_card sub).trans bup))
      (Nat.mul_le_mul_right _ countM)
  have same : U.card = M.card := Nat.eq_of_mul_eq_mul_right mpos mulEq
  have AeqB : A = B := by
    refine Finset.eq_of_subset_of_card_le sub ?_
    exact bup.trans (mulEq.symm.le.trans alo)
  have cardR : R.card = P.card := by
    simp only [U, M, Finset.card_sdiff_of_subset (Finset.subset_univ _)] at same
    have hb : R.card ≤ (Finset.univ : Finset I).card :=
      Finset.card_le_card (Finset.subset_univ _)
    have hp : P.card ≤ (Finset.univ : Finset I).card :=
      Finset.card_le_card (Finset.subset_univ _)
    omega
  have inj : Set.InjOn label (P : Set I) :=
    Finset.card_image_iff.mp cardR
  have pure_eq {j : I} (hj : pure j) : row f j = row z (label j) := by
    refine Finset.Subset.antisymm (label_spec hj).2 ?_
    intro v hv
    have memj : j ∈ P := Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩
    have vr : z v ∈ R := (mem_row z).1 hv ▸ Finset.mem_image_of_mem label memj
    have hp : f v ∈ P := by
      by_contra hn
      have vb : v ∈ B := by simp [B, M, hn]
      have va : v ∈ A := AeqB.symm ▸ vb
      simp [A, U, vr] at va
    have vf : v ∈ row f (f v) := (mem_row f).2 rfl
    have hz := (mem_row z).1 ((label_spec ((Finset.mem_filter.1 hp).2)).2 vf)
    exact (mem_row f).2 (inj hp memj (hz.symm.trans ((mem_row z).1 hv)))
  have mixed_eq {j : I} (hj : j ∈ M) : (row f j).card = m := by
    by_contra hn
    have lt : (row f j).card < m := lt_of_le_of_ne (upper hj) hn
    have : (∑ j ∈ M, (row f j).card) < ∑ _ ∈ M, m :=
      Finset.sum_lt_sum (fun i hi => upper hi) ⟨j, hj, lt⟩
    rw [sumB, Finset.sum_const_nat (fun _ _ => (rfl : m = m))] at this
    exact this.not_ge ((mulEq.symm.le.trans alo).trans (Finset.card_le_card sub))
  have small_row {i : I} (hi : i ∈ U) : (row z i).card = m := by
    by_contra hn
    have lt : m < (row z i).card := lt_of_le_of_ne (size i) (Ne.symm hn)
    have : (∑ _ ∈ U, m) < ∑ i ∈ U, (row z i).card :=
      Finset.sum_lt_sum (fun j _ => size j) ⟨i, hi, lt⟩
    rw [sumA, Finset.sum_const_nat (fun _ _ => (rfl : m = m))] at this
    exact this.not_ge ((Finset.card_le_card sub).trans (bup.trans mulEq.symm.le))
  constructor
  · intro j
    by_cases hj : pure j
    · exact (pure_eq hj).symm ▸ size (label j)
    · exact (mixed_eq (by simpa [M, P] using hj)).ge
  · intro v
    by_cases hj : pure (f v)
    · have eq := pure_eq hj
      have hz : z v = label (f v) := (mem_row z).1 (eq ▸ (mem_row f).2 rfl)
      have ident : misses adj f v = misses adj z v := by
        ext u
        simp only [mem_misses]
        have he : f u = f v ↔ z u = z v := by
          rw [← (mem_row f), eq, mem_row, hz]
        simp only [ne_eq, he]
      rw [ident]
      exact degree v
    · have hM : f v ∈ M := by simpa [M, P] using hj
      have hv : v ∈ row f (f v) := (mem_row f).2 rfl
      have zvU : z v ∈ U := by
        have vb : v ∈ B := by simp [B, hM]
        have va : v ∈ A := AeqB.symm ▸ vb
        simpa [A] using va
      have nd : ¬ row f (f v) ⊆ row z (z v) := fun sub =>
        hj ⟨_, ⟨v, hv⟩, sub⟩
      obtain ⟨w, hw, diff⟩ := Finset.not_subset.1 nd
      have dz : z v ≠ z w := Ne.symm ((mem_row z).not.1 diff)
      have fig := mixed_forced adj z degree (ind (f v))
        (by rw [mixed_eq hM]; exact le_max_right _ _) hv hw dz
      have sameRow : (row z (z v)).card = 2 * h := by
        rw [small_row zvU]
        have bound := mixed_size_le adj z degree (ind (f v)) hv hw dz
        rw [mixed_eq hM] at bound
        exact le_antisymm bound (le_max_right _ _)
      have half : (row f (f v) ∩ row z (z v)).card = h := by
        obtain ⟨a,b⟩ := mixed_card_bound adj z degree (ind (f v)) hv hw dz
        have eq := Finset.card_sdiff_add_card_inter (row f (f v)) (row z (z v))
        have lg : 2 * h ≤ (row f (f v)).card := by rw [mixed_eq hM]; exact le_max_right _ _
        omega
      have cap : (row z (z v) \ row f (f v)).card = h := by
        have eq := Finset.card_sdiff_add_card_inter (row z (z v)) (row f (f v))
        rw [Finset.inter_comm, half, sameRow] at eq
        omega
      rw [← cap]
      apply Finset.card_le_card
      intro u hu
      obtain ⟨fu, e⟩ := (mem_misses adj f).1 hu
      apply Finset.mem_sdiff.2
      refine ⟨(mem_row z).2 ?_, (mem_row f).not.2 fu⟩
      by_contra different
      have hm := (mem_misses adj z).2 ⟨different, e⟩
      exact fu ((mem_row f).1 (fig.symm ▸ Finset.mem_union_left _ hm))

omit [DecidableEq V] in
lemma row_blocked {h : Nat}
    (degree : ∀ v, (misses adj z v).card ≤ h)
    {i : I} (large : max 1 (2 * h) ≤ (row z i).card) :
    ∀ v ∉ row z i, ∃ u ∈ row z i, adj v u := by
  intro v hv
  by_contra! no
  have sub : row z i ⊆ misses adj z v := by
    intro u hu
    exact (mem_misses adj z).2
      ⟨((mem_row z).1 hu).trans_ne (Ne.symm ((mem_row z).not.1 hv)), no u hu⟩
  have := (Finset.card_le_card sub).trans (degree v)
  omega

noncomputable def candidates (h : Nat) : Finset (Finset V) := by
  classical
  let raw := (Finset.univ : Finset (V × V)).image fun p =>
    if h = 0 then common adj p.1 p.1 else trim adj h (common adj p.1 p.2)
  exact raw.filter fun s => max 1 (2 * h) ≤ s.card ∧ Independent adj s ∧
    ∀ v ∉ s, ∃ u ∈ s, adj v u

lemma candidate_iff (adj : V → V → Prop) (h : Nat) (s : Finset V) :
    s ∈ candidates adj h ↔
      (∃ a b, (if h = 0 then common adj a a else trim adj h (common adj a b)) = s) ∧
      max 1 (2*h) ≤ s.card ∧ Independent adj s ∧ ∀ v ∉ s, ∃ u ∈ s, adj v u := by
  classical
  unfold candidates
  rw [Finset.mem_filter]
  apply and_congr _ Iff.rfl
  exact ⟨fun he => by
    obtain ⟨⟨a,b⟩, _, heq⟩ := Finset.mem_image.1 he
    exact ⟨a,b,heq⟩,
    fun ⟨a,b,he⟩ => Finset.mem_image.2 ⟨(a,b), Finset.mem_univ _, he⟩⟩

lemma candidate_has_properties {h : Nat} {s : Finset V} (hs : s ∈ candidates adj h) :
    max 1 (2 * h) ≤ s.card ∧ Independent adj s ∧ ∀ v ∉ s, ∃ u ∈ s, adj v u := by
  classical
  exact (Finset.mem_filter.1 hs).2

lemma row_is_candidate {h : Nat}
    (sym : ∀ u v, adj u v → adj v u)
    (degree : ∀ v, (misses adj z v).card ≤ h)
    {i : I} (size : max 1 (2 * h) ≤ (row z i).card)
    (ind : Independent adj (row z i)) : row z i ∈ candidates adj h := by
  classical
  apply Finset.mem_filter.2
  refine ⟨?_, size, ind, row_blocked adj z degree size⟩
  apply Finset.mem_image.2
  by_cases hh : h = 0
  · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (row z i).card)
    refine ⟨(a, a), Finset.mem_univ _, ?_⟩
    simp only [hh, ite_true]
    ext u
    rw [mem_common, and_self]
    refine ⟨fun no => ?_, ind a ha u⟩
    by_contra hu
    have m : u ∈ misses adj z a := (mem_misses adj z).2
      ⟨Ne.trans_eq (((mem_row z).not.1 hu)) ((mem_row z).1 ha).symm, no⟩
    have hc := Finset.card_pos.mpr ⟨u, m⟩
    have hd := degree a
    omega
  · obtain ⟨a, _, b, _, eq⟩ := trim_of_row adj z (Nat.pos_of_ne_zero hh) sym degree
      ((le_max_right _ _).trans size) ind
    exact ⟨(a, b), Finset.mem_univ _, by simpa only [ite_eq_right hh] using eq⟩

lemma pure_candidate_eq {h : Nat} {s : Finset V}
    (hs : s ∈ candidates adj h) (rowInd : ∀ i, Independent adj (row z i))
    {i : I} (sub : s ⊆ row z i) : s = row z i := by
  apply Finset.Subset.antisymm sub
  intro v hv
  by_contra out
  obtain ⟨u, hu, e⟩ := (candidate_has_properties adj hs).2.2 v out
  exact rowInd i v hv u (sub hu) e

lemma candidate_incidence {h : Nat} {v : V}
    (degree : ∀ v, (misses adj z v).card ≤ h)
    (rowInd : ∀ i, Independent adj (row z i)) :
    ∀ s ∈ candidates adj h, ∀ t ∈ candidates adj h,
      v ∈ s → v ∈ t → s = row z (z v) ∨ t = row z (z v) ∨ s = t := by
  intro s hs t ht hvs hvt
  by_cases ss : s ⊆ row z (z v)
  · exact Or.inl (pure_candidate_eq adj z hs rowInd ss)
  by_cases tt : t ⊆ row z (z v)
  · exact Or.inr (Or.inl (pure_candidate_eq adj z ht rowInd tt))
  obtain ⟨a, ha, da⟩ := Finset.not_subset.1 ss
  obtain ⟨b, hb, db⟩ := Finset.not_subset.1 tt
  obtain ⟨ls, is, _⟩ := candidate_has_properties adj hs
  obtain ⟨lt, it, _⟩ := candidate_has_properties adj ht
  exact Or.inr (Or.inr (mixed_unique adj z degree is it ((le_max_right _ _).trans ls)
    ((le_max_right _ _).trans lt) hvs hvt ha hb
    (Ne.symm ((mem_row z).not.1 da)) (Ne.symm ((mem_row z).not.1 db))))

def Proper (f : V → I) : Prop := ∀ v u, adj v u → f v ≠ f u

omit [DecidableEq V] in
lemma proper_iff_rows {f : V → I} : Proper adj f ↔ ∀ i, Independent adj (row f i) := by
  constructor
  · intro good i v hv u hu e
    exact good v u e (((mem_row f).1 hv).trans ((mem_row f).1 hu).symm)
  · intro good v u e eq
    exact good (f v) v ((mem_row f).2 rfl) u ((mem_row f).2 eq.symm) e

lemma promised_colourings_as_sparse_covers [Fintype I] {h : Nat}
    (sym : ∀ u v, adj u v → adj v u)
    (degree : ∀ v, (misses adj z v).card ≤ h)
    (size : ∀ i, max 1 (2 * h) ≤ (row z i).card) :
    (∀ f : V → I, Proper adj f ↔ ∀ i, row f i ∈ candidates adj h) ∧
      ((∃ f : V → I, Proper adj f) →
        ∀ v : V, ∀ a ∈ candidates adj h, ∀ b ∈ candidates adj h, ∀ c ∈ candidates adj h,
          v ∈ a → v ∈ b → v ∈ c → a = b ∨ a = c ∨ b = c) := by
  constructor
  · intro f
    rw [proper_iff_rows]
    refine ⟨fun fit => ?_, fun fit i => (candidate_has_properties adj (fit i)).2.1⟩
    have ⟨nsize, ndegree⟩ := partition_transfer adj z degree size fit
    exact fun i => row_is_candidate adj f sym ndegree (nsize i) (fit i)
  · rintro ⟨f, good⟩ v a ha b hb c hc va vb vc
    have ind := (proper_iff_rows adj).1 good
    have ⟨_, nd⟩ := partition_transfer adj z degree size ind
    have inc := candidate_incidence adj f (v := v) nd ind
    rcases inc a ha b hb va vb with ea | eb | eab
    · rcases inc b hb c hc vb vc with eb | ec | ebc
      · exact Or.inl (ea.trans eb.symm)
      · exact Or.inr (Or.inl (ea.trans ec.symm))
      · exact Or.inr (Or.inr ebc)
    · rcases inc a ha c hc va vc with ea | ec | eac
      · exact Or.inl (ea.trans eb.symm)
      · exact Or.inr (Or.inr (eb.trans ec.symm))
      · exact Or.inr (Or.inl eac)
    · exact Or.inl eab

end Finite

section Covers

variable {V : Type*} [Fintype V] [DecidableEq V]

def Exact (F : Finset (Finset V)) : Prop :=
  ∀ v : V, ∃! s : Finset V, s ∈ F ∧ v ∈ s

abbrev Covers (K : Finset (Finset V)) (q : Nat) :=
  {F : Finset (Finset V) // F ⊆ K ∧ F.card = q ∧ Exact F}

abbrev Labelings (K : Finset (Finset V)) (q : Nat) :=
  {f : V → Fin q // ∀ i, row f i ∈ K}

noncomputable def coverOf {K : Finset (Finset V)} {q : Nat}
    (nonempty : ∀ s ∈ K, s.Nonempty) (f : Labelings K q) : Covers K q := by
  classical
  have inj : Function.Injective (row f.val) := by
    intro i j e
    obtain ⟨v, hv⟩ := nonempty _ (f.property i)
    exact ((mem_row f.val).1 hv).symm.trans ((mem_row f.val).1 (e ▸ hv))
  refine ⟨Finset.univ.image (row f.val), ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hs
    exact f.property i
  · rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]
  · intro v
    refine ⟨row f.val (f.val v), ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
      (mem_row f.val).2 rfl⟩, ?_⟩
    intro s hs
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hs.1
    rw [(mem_row f.val).1 hs.2]

noncomputable def labelOf {K : Finset (Finset V)} {q : Nat}
    (F : Covers K q) (e : Fin q ≃ ↥F.val) : Labelings K q := by
  classical
  let cell (v : V) : ↥F.val :=
    ⟨Classical.choose (F.property.2.2 v), (Classical.choose_spec (F.property.2.2 v)).1.1⟩
  let f (v : V) := e.symm (cell v)
  have cell_iff (v : V) (s : ↥F.val) : cell v = s ↔ v ∈ s.val := by
    constructor
    · rintro rfl
      exact (Classical.choose_spec (F.property.2.2 v)).1.2
    · intro hv
      apply Subtype.ext
      exact ((Classical.choose_spec (F.property.2.2 v)).2 _ ⟨s.property, hv⟩).symm
  have eq (i : Fin q) : row f i = (e i).val := by
    ext v
    rw [mem_row, ← cell_iff]
    exact e.symm_apply_eq
  exact ⟨f, fun i => eq i ▸ F.property.1 (e i).property⟩

omit [DecidableEq V] in
lemma labelOf_row {K : Finset (Finset V)} {q : Nat}
    (F : Covers K q) (e : Fin q ≃ ↥F.val) (i : Fin q) :
    row (labelOf F e).val i = (e i).val := by
  classical
  ext v
  rw [mem_row]
  change e.symm _ = i ↔ _
  rw [Equiv.symm_apply_eq, Subtype.ext_iff]
  exact ⟨fun eq => eq ▸ (Classical.choose_spec (F.property.2.2 v)).1.2,
    fun hv => ((Classical.choose_spec (F.property.2.2 v)).2 _
      ⟨(e i).property, hv⟩).symm⟩

omit [Fintype V] [DecidableEq V] in
private lemma label_heq {s t : Finset (Finset V)} {q : Nat} (eq : s = t)
    (e : Fin q ≃ ↥s) (f : Fin q ≃ ↥t) (h : ∀ i, (e i).val = (f i).val) :
    HEq e f := by
  subst t
  apply heq_of_eq
  apply Equiv.ext
  intro i
  exact Subtype.ext (h i)

noncomputable def labelsEquiv {K : Finset (Finset V)} {q : Nat}
    (nonempty : ∀ s ∈ K, s.Nonempty) :
    Labelings K q ≃ (Σ F : Covers K q, Fin q ≃ ↥F.val) := by
  classical
  have row_mem (f : Labelings K q) (i : Fin q) : row f.val i ∈ (coverOf nonempty f).val :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  let lab (f : Labelings K q) (i : Fin q) : ↥(coverOf nonempty f).val :=
    ⟨row f.val i, row_mem f i⟩
  have bij (f : Labelings K q) : Function.Bijective (lab f) := by
    constructor
    · intro i j eq
      have he := congrArg Subtype.val eq
      change row f.val i = row f.val j at he
      obtain ⟨v, hv⟩ := nonempty _ (f.property i)
      exact ((mem_row f.val).1 hv).symm.trans ((mem_row f.val).1 (he ▸ hv))
    · intro s
      obtain ⟨i, _, eq⟩ := Finset.mem_image.1 s.property
      exact ⟨i, Subtype.ext eq⟩
  refine
    { toFun := fun f => ⟨coverOf nonempty f, Equiv.ofBijective (lab f) (bij f)⟩
      invFun := fun t => labelOf t.1 t.2
      left_inv := ?_
      right_inv := ?_ }
  · intro f
    apply Subtype.ext
    funext v
    have m : v ∈ row f.val (f.val v) := (mem_row f.val).2 rfl
    have eq := labelOf_row (coverOf nonempty f) (Equiv.ofBijective (lab f) (bij f)) (f.val v)
    exact (mem_row _).1 (eq.symm ▸ m)
  · rintro ⟨F, e⟩
    have eq : coverOf nonempty (labelOf F e) = F := by
      apply Subtype.ext
      change Finset.univ.image (row (labelOf F e).val) = F.val
      ext s
      constructor
      · intro hs
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hs
        exact labelOf_row F e i ▸ (e i).property
      · intro hs
        obtain ⟨i, he⟩ := e.surjective ⟨s, hs⟩
        refine Finset.mem_image.2 ⟨i, Finset.mem_univ _, ?_⟩
        exact (labelOf_row F e i).trans (congrArg Subtype.val he)
    apply Sigma.ext eq
    change HEq (Equiv.ofBijective (lab (labelOf F e)) (bij _)) e
    apply label_heq (congrArg Subtype.val eq)
    intro i
    exact labelOf_row F e i

noncomputable def countCovers (K : Finset (Finset V)) (q : Nat) : Nat := by
  classical
  exact Fintype.card (Covers K q)

noncomputable def labelCount (K : Finset (Finset V)) (q : Nat) : Nat := by
  classical
  exact ((Finset.univ : Finset (V → Fin q)).filter fun f => ∀ i, row f i ∈ K).card

noncomputable def properCount (adj : V → V → Prop) (q : Nat) : Nat := by
  classical
  exact ((Finset.univ : Finset (V → Fin q)).filter fun f => Proper adj f).card

lemma count_labelings (K : Finset (Finset V)) (q : Nat)
    (nonempty : ∀ s ∈ K, s.Nonempty) :
    labelCount K q = countCovers K q * q.factorial := by
  classical
  trans Fintype.card (Labelings K q)
  · unfold labelCount
    symm
    apply Fintype.card_of_subtype
    intro f
    simp
  rw [Fintype.card_congr (labelsEquiv nonempty), Fintype.card_sigma]
  have eq (F : Covers K q) : Fintype.card (Fin q ≃ ↥F.val) = q.factorial := by
    have hc : Fintype.card ↥F.val = q :=
      (Fintype.card_coe F.val).trans F.property.2.1
    simpa using (Fintype.card_equiv (Fintype.equivFinOfCardEq hc).symm)
  simp_rw [eq]
  simp [countCovers]

lemma no_smaller_cover (adj : V → V → Prop) {q h : Nat} (z : V → Fin q)
    (degree : ∀ v, (misses adj z v).card ≤ h)
    (size : ∀ i, max 1 (2 * h) ≤ (row z i).card)
    {F : Finset (Finset V)} (sub : F ⊆ candidates adj h) (exactCover : Exact F) :
    q ≤ F.card := by
  by_contra! small
  let Fcov : Covers (candidates adj h) F.card := ⟨F, sub, rfl, exactCover⟩
  let lab : Fin F.card ≃ ↥Fcov.val := by
    exact (Fintype.equivFinOfCardEq (Fintype.card_coe Fcov.val)).symm
  let g := (labelOf Fcov lab).val
  let f := fun v => Fin.castLE small.le (g v)
  have gp : Proper adj g := (proper_iff_rows adj).2
    (fun i => (candidate_has_properties adj ((labelOf Fcov lab).property i)).2.1)
  have fp : Proper adj f := by
    intro u v e eq
    exact gp u v e (Fin.ext (congrArg (fun i : Fin q => i.val) eq))
  have all := (partition_transfer adj z degree size ((proper_iff_rows adj).1 fp)).1
  let i : Fin q := ⟨F.card, small⟩
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by have := all i; omega : 0 < (row f i).card)
  have e := congrArg Fin.val ((mem_row f).1 hv)
  exact (g v).isLt.ne e

end Covers

section Choices

variable {A C : Type*} [Fintype A] [Fintype C]
variable (edge : A → A → Prop) (pin : A → Option Bool)
variable (root : A → C) (base : A → Bool)

def Valid (b : A → Bool) : Prop :=
  (∀ a r, pin a = some r → b a = r) ∧ (∀ a b', edge a b' → b a ≠ b b')

def atSide (flags : C → Bool) (a : A) : Bool :=
  if flags (root a) then !(base a) else base a

def CanFlip (c : C) : Prop := ∀ a, root a = c → pin a = none

noncomputable def cost (c : C) (r : Bool) : Nat := by
  classical
  exact (Finset.univ.filter fun a => root a = c ∧ (if r then !(base a) else base a) = true).card

noncomputable def minimum (c : C) : Nat := by
  classical
  exact if CanFlip pin root c then min (cost root base c false) (cost root base c true)
      else cost root base c false

noncomputable def optimal (c : C) : Finset Bool := by
  classical
  exact Finset.univ.filter fun r => (r = true → CanFlip pin root c) ∧
    cost root base c r = minimum pin root base c

lemma flag_valid (initial : Valid edge pin base)
    (edgeRoot : ∀ a b, edge a b → root a = root b)
    (flags : C → Bool) (permitted : ∀ c, flags c = true → CanFlip pin root c) :
    Valid edge pin (atSide root base flags) := by
  constructor
  · intro a r hr
    cases h : flags (root a)
    · simp [atSide, h, initial.1 a r hr]
    · have := permitted (root a) h a rfl
      simp [hr] at this
  · intro a b he
    unfold atSide
    rw [edgeRoot a b he]
    have diff := initial.2 a b he
    cases flags (root b) <;> simpa

lemma xor_const {a b : A} (initial : Valid edge pin base) {f : A → Bool}
    (ok : Valid edge pin f) (linked : Relation.EqvGen edge a b) :
    (f a != base a) = (f b != base b) := by
  induction linked with
  | rel a b e =>
    have ab := initial.2 a b e
    have fb := ok.2 a b e
    cases ha : base a <;> cases hb : base b <;> cases hfa : f a <;> cases hfb : f b <;>
      simp_all
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

noncomputable def chooseFlags (onto : Function.Surjective root) (f : A → Bool) : C → Bool :=
  fun c => let a := Classical.choose (onto c); f a != base a

lemma chooseFlags_spec (onto : Function.Surjective root)
    (rootLink : ∀ a b, root a = root b ↔ Relation.EqvGen edge a b)
    (initial : Valid edge pin base) {f : A → Bool} (ok : Valid edge pin f)
    (a : A) :
    chooseFlags root base onto f (root a) = (f a != base a) := by
  apply xor_const edge pin base initial ok
  exact (rootLink _ _).1 (Classical.choose_spec (onto (root a)))

lemma atSide_chooseFlags (onto : Function.Surjective root)
    (rootLink : ∀ a b, root a = root b ↔ Relation.EqvGen edge a b)
    (initial : Valid edge pin base) {f : A → Bool} (ok : Valid edge pin f) :
    atSide root base (chooseFlags root base onto f) = f := by
  funext a
  simp only [atSide, chooseFlags_spec edge pin root base onto rootLink initial ok]
  cases f a <;> cases base a <;> rfl

lemma chooseFlags_permitted (onto : Function.Surjective root)
    (rootLink : ∀ a b, root a = root b ↔ Relation.EqvGen edge a b)
    (initial : Valid edge pin base) {f : A → Bool} (ok : Valid edge pin f)
    (c : C) (fl : chooseFlags root base onto f c = true) :
    CanFlip pin root c := by
  intro a ha
  cases hp : pin a with
  | none => rfl
  | some r =>
    rw [← ha, chooseFlags_spec edge pin root base onto rootLink initial ok,
      initial.1 a r hp, ok.1 a r hp] at fl
    simp at fl

lemma atSide_inj (onto : Function.Surjective root) :
    Function.Injective (atSide root base) := by
  intro flags flags' eq
  funext c
  obtain ⟨a, ha⟩ := onto c
  have he := congrFun eq a
  simp only [atSide, ha] at he
  cases hf : flags c <;> cases hf' : flags' c <;> cases hb : base a <;> simp_all

noncomputable def weight (f : A → Bool) : Nat := by
  classical
  exact (Finset.univ.filter fun a => f a = true).card

lemma side_weight (flags : C → Bool) :
    weight (atSide root base flags) = ∑ c, cost root base c (flags c) := by
  classical
  unfold weight
  rw [Finset.card_eq_sum_card_fiberwise (f := root) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro c _
  unfold cost
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, atSide]
  constructor
  · rintro ⟨hv, hc⟩
    exact ⟨hc, hc ▸ (Finset.mem_filter.1 hv).2⟩
  · rintro ⟨hc, hv⟩
    exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hc.symm ▸ hv⟩, hc⟩

lemma minimum_le (c : C) (r : Bool) (good : r = true → CanFlip pin root c) :
    minimum pin root base c ≤ cost root base c r := by
  classical
  unfold minimum
  cases r
  · split <;> simp
  · simp [good rfl]

lemma optimal_spec (c : C) (r : Bool) :
    r ∈ optimal pin root base c ↔
      (r = true → CanFlip pin root c) ∧ cost root base c r = minimum pin root base c := by
  classical
  simp [optimal]

def Tied (c : C) : Prop :=
  CanFlip pin root c ∧ cost root base c false = cost root base c true

noncomputable def tieCount : Nat := by
  classical
  exact (Finset.univ.filter (Tied pin root base)).card

open Classical in
lemma optimal_card (c : C) : (optimal pin root base c).card =
    (if Tied pin root base c then 2 else 1) := by
  classical
  unfold Tied
  by_cases can : CanFlip pin root c
  · rcases lt_trichotomy (cost root base c false) (cost root base c true) with lt | eq | gt
    · have hs : optimal pin root base c = {false} := by
        ext r
        cases r <;> simp [optimal_spec, minimum, can, Nat.min_eq_left lt.le, lt.ne.symm]
      simp [hs, can, lt.ne]
    · have hs : optimal pin root base c = Finset.univ := by
        ext r
        cases r <;> simp [optimal_spec, minimum, can, eq]
      simp [hs, can, eq]
    · have hs : optimal pin root base c = {true} := by
        ext r
        cases r <;> simp [optimal_spec, minimum, can, Nat.min_eq_right gt.le, gt.ne.symm]
      simp [hs, can, gt.ne.symm]
  · have hs : optimal pin root base c = {false} := by
      ext r
      cases r <;> simp [optimal_spec, minimum, can]
    simp [hs, can]

lemma min_valid_weight
    (onto : Function.Surjective root)
    (rootLink : ∀ a b, root a = root b ↔ Relation.EqvGen edge a b)
    (initial : Valid edge pin base) {f : A → Bool} (ok : Valid edge pin f) :
    (∑ c, minimum pin root base c) ≤ weight f := by
  rw [← atSide_chooseFlags edge pin root base onto rootLink initial ok, side_weight]
  exact Finset.sum_le_sum fun c _ => minimum_le pin root base c _
    (chooseFlags_permitted edge pin root base onto rootLink initial ok c)

noncomputable def countOptimal (expected : Nat) : Nat := by
  classical
  exact (Finset.univ.filter fun f => Valid edge pin f ∧ weight f = expected).card

lemma count_minimizers
    (onto : Function.Surjective root)
    (rootLink : ∀ a b, root a = root b ↔ Relation.EqvGen edge a b)
    (initial : Valid edge pin base) :
    countOptimal edge pin (∑ c, minimum pin root base c) =
      ∏ c, (optimal pin root base c).card := by
  classical
  let t := Fintype.piFinset (optimal pin root base)
  have eq : (Finset.univ.filter fun f =>
      Valid edge pin f ∧ weight f = ∑ c, minimum pin root base c) =
      t.image (atSide root base) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, t,
      Fintype.mem_piFinset]
    constructor
    · rintro ⟨ok, wt⟩
      let flags := chooseFlags root base onto f
      have fe : atSide root base flags = f :=
        atSide_chooseFlags edge pin root base onto rootLink initial ok
      refine ⟨flags, ?_, fe⟩
      intro c
      rw [optimal_spec]
      have perm (d : C) : flags d = true → CanFlip pin root d :=
        chooseFlags_permitted edge pin root base onto rootLink initial ok d
      refine ⟨perm c, le_antisymm ?_ (minimum_le pin root base c _ (perm c))⟩
      by_contra! less
      have gt := Finset.sum_lt_sum
        (fun d _ => minimum_le pin root base d _ (perm d))
        ⟨c, Finset.mem_univ _, less⟩
      rw [← side_weight, fe, wt] at gt
      exact (lt_irrefl _ gt)
    · rintro ⟨flags, prop, rfl⟩
      refine ⟨flag_valid edge pin root base initial (fun a b e =>
        (rootLink a b).2 (.rel _ _ e)) flags (fun c =>
          ((optimal_spec pin root base c (flags c)).1 (prop c)).1), ?_⟩
      rw [side_weight]
      exact Finset.sum_congr rfl (fun c _ =>
        ((optimal_spec pin root base c (flags c)).1 (prop c)).2)
  unfold countOptimal
  rw [eq, Finset.card_image_of_injective _ (atSide_inj root base onto)]
  exact Fintype.card_piFinset _

end Choices

section Incidence

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (K : Finset (Finset V))

def Sparse : Prop :=
  ∀ v : V, ∀ a b c : ↥K, v ∈ a.val → v ∈ b.val → v ∈ c.val →
    a = b ∨ a = c ∨ b = c

def EveryVertex : Prop := ∀ v : V, ∃ a : ↥K, v ∈ a.val

def conflict (a b : ↥K) : Prop :=
  a ≠ b ∧ ∃ v : V, v ∈ a.val ∧ v ∈ b.val

noncomputable def forced (a : ↥K) : Option Bool := by
  classical
  exact if ∃ v ∈ a.val, ∀ b : ↥K, v ∈ b.val → b = a then some true else none

lemma forced_iff (a : ↥K) :
    forced K a = some true ↔ ∃ v ∈ a.val, ∀ b : ↥K, v ∈ b.val → b = a := by
  unfold forced
  split <;> simp_all

lemma forced_cases (a : ↥K) : forced K a = none ∨ forced K a = some true := by
  unfold forced
  split <;> simp

noncomputable def selected (f : ↥K → Bool) : Finset (Finset V) := by
  classical
  exact (Finset.univ.filter fun a => f a = true).map (Function.Embedding.subtype _)

lemma mem_selected {f : ↥K → Bool} {a : Finset V} :
    a ∈ selected K f ↔ ∃ m : a ∈ K, f ⟨a, m⟩ = true := by
  classical
  unfold selected
  constructor
  · intro ha
    obtain ⟨s, hs, eq⟩ := Finset.mem_map.1 ha
    cases s with
    | mk s sm =>
      change s = a at eq
      subst a
      exact ⟨sm, (Finset.mem_filter.1 hs).2⟩
  · rintro ⟨hk, ha⟩
    exact Finset.mem_map.2 ⟨⟨a, hk⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩, rfl⟩

lemma selected_card (f : ↥K → Bool) : (selected K f).card = weight f := by
  simp [selected, weight]

lemma valid_cover (sparse : Sparse K) (coverable : EveryVertex K) (f : ↥K → Bool) :
    Valid (conflict K) (forced K) f ↔ Exact (selected K f) := by
  classical
  constructor
  · intro valid v
    obtain ⟨a, va⟩ := coverable v
    have existsTrue : ∃ b : ↥K, v ∈ b.val ∧ f b = true := by
      by_cases unit : ∀ b : ↥K, v ∈ b.val → b = a
      · have hp : forced K a = some true := by
          unfold forced
          exact if_pos ⟨v, va, unit⟩
        exact ⟨a, va, valid.1 a true hp⟩
      · push Not at unit
        obtain ⟨b, vb, hb⟩ := unit
        have diff := valid.2 a b ⟨Ne.symm hb, v, va, vb⟩
        by_cases ha : f a = true
        · exact ⟨a, va, ha⟩
        · by_cases hb' : f b = true
          · exact ⟨b, vb, hb'⟩
          · exact (diff ((Bool.eq_false_iff.2 ha).trans (Bool.eq_false_iff.2 hb').symm)).elim
    obtain ⟨b, vb, hb⟩ := existsTrue
    refine ⟨b.val, ⟨(mem_selected K).2 ⟨b.property, hb⟩, vb⟩, ?_⟩
    rintro s ⟨hs, vs⟩
    obtain ⟨hk, active⟩ := (mem_selected K).1 hs
    by_contra different
    exact valid.2 ⟨s, hk⟩ b ⟨fun e => different (congrArg Subtype.val e), v, vs, vb⟩
      (active.trans hb.symm)
  · intro exactSet
    constructor
    · intro a r hr
      by_cases unit : ∃ v ∈ a.val, ∀ b : ↥K, v ∈ b.val → b = a
      · have rt : r = true := by
          rw [forced, if_pos unit] at hr
          exact Option.some.inj hr.symm
        subst r
        obtain ⟨v, va, hv⟩ := unit
        obtain ⟨s, ⟨hs, vs⟩, _⟩ := exactSet v
        obtain ⟨hk, hs'⟩ := (mem_selected K).1 hs
        exact hv ⟨s, hk⟩ vs ▸ hs'
      · rw [forced, if_neg unit] at hr
        cases hr
    · rintro a b ⟨ab, v, va, vb⟩ hval
      obtain ⟨t, ht, unique⟩ := exactSet v
      obtain ⟨tk, active⟩ := (mem_selected K).1 ht.1
      have one : a = (⟨t, tk⟩ : ↥K) ∨ b = (⟨t, tk⟩ : ↥K) :=
        (sparse v a b ⟨t, tk⟩ va vb ht.2).resolve_left ab
      have ha : f a = true := by
        rcases one with he | he
        · exact he.symm ▸ active
        · exact hval.trans (he.symm ▸ active)
      have hb : f b = true := hval.symm.trans ha
      have e1 := unique a.val ⟨(mem_selected K).2 ⟨a.property, ha⟩, va⟩
      have e2 := unique b.val ⟨(mem_selected K).2 ⟨b.property, hb⟩, vb⟩
      exact ab (Subtype.ext (e1.trans e2.symm))

noncomputable def selection (F : Finset (Finset V)) : ↥K → Bool := by
  classical
  exact fun a => decide (a.val ∈ F)

lemma selected_selection {F : Finset (Finset V)} (sub : F ⊆ K) :
    selected K (selection K F) = F := by
  classical
  ext s
  rw [mem_selected]
  simp only [selection, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun hs => ⟨sub hs, hs⟩⟩

lemma selection_selected (f : ↥K → Bool) : selection K (selected K f) = f := by
  classical
  funext a
  cases a with
  | mk s m =>
    apply Bool.eq_iff_iff.2
    simp [selection, mem_selected, m]

lemma count_matches_covers (sparse : Sparse K) (coverable : EveryVertex K) (q : Nat) :
    countOptimal (conflict K) (forced K) q = countCovers K q := by
  classical
  have eqv : {f : ↥K → Bool // Valid (conflict K) (forced K) f ∧ weight f = q} ≃ Covers K q :=
    { toFun := fun f => ⟨selected K f.val,
        fun _ hs => ((mem_selected K).1 hs).1,
        (selected_card K _).trans f.property.2,
        (valid_cover K sparse coverable _).1 f.property.1⟩
      invFun := fun F => ⟨selection K F.val,
        (valid_cover K sparse coverable _).2 (by
          rw [selected_selection K F.property.1]
          exact F.property.2.2),
        by rw [← selected_card K, selected_selection K F.property.1, F.property.2.1]⟩
      left_inv := fun f => Subtype.ext (selection_selected K f.val)
      right_inv := fun F => Subtype.ext (selected_selection K F.property.1) }
  unfold countCovers countOptimal
  rw [← Fintype.card_congr eqv]
  symm
  apply Fintype.card_of_subtype
  intro f
  simp

end Incidence

section Components

variable {A : Type*} [Fintype A] [DecidableEq A]

noncomputable def expand (G : SimpleGraph A) (s : Finset A) : Finset A := by
  classical
  exact s ∪ Finset.univ.filter fun v => ∃ u ∈ s, G.Adj u v

noncomputable def afterSteps (G : SimpleGraph A) (a : A) (k : Nat) : Finset A :=
  (expand G)^[k] {a}

lemma expand_step (G : SimpleGraph A) {s : Finset A} {a b : A}
    (ha : a ∈ s) (e : G.Adj a b) : b ∈ expand G s := by
  classical
  exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, a, ha, e⟩)

lemma afterSteps_mono (G : SimpleGraph A) (a : A) : Monotone (afterSteps G a) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [afterSteps, afterSteps, Function.iterate_succ_apply']
  intro b hb
  exact Finset.mem_union_left _ hb

lemma afterSteps_sound (G : SimpleGraph A) {a b : A} {k : Nat}
    (h : b ∈ afterSteps G a k) : G.Reachable a b := by
  classical
  induction k generalizing b with
  | zero =>
    have eq : b = a := Finset.mem_singleton.1 h
    subst b
    exact SimpleGraph.Reachable.refl _
  | succ k ih =>
    rw [afterSteps, Function.iterate_succ_apply', ← afterSteps, expand] at h
    rcases Finset.mem_union.1 h with old | new
    · exact ih old
    · obtain ⟨u, hu, e⟩ := (Finset.mem_filter.1 new).2
      exact (ih hu).trans e.reachable

lemma afterSteps_walk (G : SimpleGraph A) {a b : A} (w : G.Walk a b) :
    b ∈ afterSteps G a w.length := by
  induction w using SimpleGraph.Walk.concatRec with
  | Hnil => simp [afterSteps]
  | Hconcat w e ih =>
    rw [SimpleGraph.Walk.length_concat, afterSteps, Function.iterate_succ_apply', ← afterSteps]
    exact expand_step G ih e

lemma reach_bounded (G : SimpleGraph A) (a b : A) :
    b ∈ afterSteps G a (Fintype.card A) ↔ G.Reachable a b := by
  refine ⟨afterSteps_sound G, fun reach => ?_⟩
  obtain ⟨w, hp⟩ := reach.exists_isPath
  exact afterSteps_mono G a (by simpa using hp.length_lt_natCard.le) (afterSteps_walk G w)

lemma linked_iff (G : SimpleGraph A) (a b : A) :
    Relation.EqvGen G.Adj a b ↔ G.Reachable a b := by
  constructor
  · intro link
    induction link with
    | rel _ _ e => exact e.reachable
    | refl _ => exact SimpleGraph.Reachable.refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
  · rw [G.reachable_iff_reflTransGen]
    intro link
    induction link with
    | refl => exact .refl _
    | tail _ e ih => exact .trans _ _ _ ih (.rel _ _ e)

variable [LinearOrder A]

noncomputable def rep (G : SimpleGraph A) (a : A) : A :=
  (afterSteps G a (Fintype.card A)).min' (by
    exact ⟨a, (reach_bounded G a a).2 (SimpleGraph.Reachable.refl _)⟩)

lemma reaches_rep (G : SimpleGraph A) (a : A) : G.Reachable a (rep G a) :=
  (reach_bounded _ _ _).1 (Finset.min'_mem _ _)

lemma rep_eq_iff (G : SimpleGraph A) (a b : A) : rep G a = rep G b ↔ G.Reachable a b := by
  constructor
  · intro h
    have hb := reaches_rep G b
    rw [← h] at hb
    exact (reaches_rep G a).trans hb.symm
  · intro h
    have e : afterSteps G a (Fintype.card A) = afterSteps G b (Fintype.card A) := by
      ext u
      rw [reach_bounded, reach_bounded]
      exact ⟨h.symm.trans, h.trans⟩
    have ha : rep G a ∈ afterSteps G a (Fintype.card A) := Finset.min'_mem _ _
    have hb : rep G b ∈ afterSteps G b (Fintype.card A) := Finset.min'_mem _ _
    exact le_antisymm (Finset.min'_le _ _ (e.symm ▸ hb)) (Finset.min'_le _ _ (e ▸ ha))

abbrev Reps (G : SimpleGraph A) := ↥((Finset.univ : Finset A).image (rep G))

noncomputable def componentOf (G : SimpleGraph A) (a : A) : Reps G :=
  ⟨rep G a, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

lemma component_onto (G : SimpleGraph A) : Function.Surjective (componentOf G) := by
  intro r
  obtain ⟨a, _, eq⟩ := Finset.mem_image.1 r.property
  exact ⟨a, Subtype.ext eq⟩

lemma component_link (G : SimpleGraph A) (a b : A) :
    componentOf G a = componentOf G b ↔ Relation.EqvGen G.Adj a b := by
  rw [linked_iff, ← rep_eq_iff]
  exact Subtype.ext_iff

def lifted (G : SimpleGraph A) : SimpleGraph (A × Bool) where
  Adj a b := G.Adj a.1 b.1 ∧ a.2 ≠ b.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

lemma lift_reach (G : SimpleGraph A) (b : A → Bool)
    (hb : ∀ a c, G.Adj a c → b a ≠ b c) {a c : A} (h : G.Reachable a c)
    (r : Bool) : (lifted G).Reachable (a, b a != r) (c, b c != r) := by
  rw [G.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact SimpleGraph.Reachable.refl _
  | @tail v w _ e ih =>
    refine ih.trans (SimpleGraph.Adj.reachable (G := lifted G) ?_)
    refine ⟨e, ?_⟩
    have ne := hb v w e
    cases r <;> cases hv : b v <;> cases hw : b w <;> simp_all

lemma lift_invariant (G : SimpleGraph A) (b : A → Bool)
    (hb : ∀ a c, G.Adj a c → b a ≠ b c) {a c : A × Bool}
    (h : (lifted G).Reachable a c) : (b a.1 != a.2) = (b c.1 != c.2) := by
  rw [(lifted G).reachable_iff_reflTransGen] at h
  induction h with
  | refl => rfl
  | @tail v w _ e ih =>
    apply ih.trans
    have d := hb _ _ e.1
    have d' := e.2
    cases hv : b v.1 <;> cases hw : b w.1 <;>
      cases pv : v.2 <;> cases pw : w.2 <;> simp_all

noncomputable def parity (G : SimpleGraph A) (a : A) : Bool := by
  classical
  exact decide ((a, true) ∈ afterSteps (lifted G) (rep G a, false) (Fintype.card (A × Bool)))

lemma parity_spec (G : SimpleGraph A) (b : A → Bool)
    (hb : ∀ a c, G.Adj a c → b a ≠ b c) (a : A) :
    parity G a = (b a != b (rep G a)) := by
  unfold parity
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, reach_bounded]
  constructor
  · intro h
    have e := lift_invariant G b hb h
    cases ha : b a <;> cases hr : b (rep G a) <;> simp_all
  · intro h
    have step := lift_reach G b hb (reaches_rep G a).symm (b (rep G a))
    simpa [h] using step

noncomputable def orient (G : SimpleGraph A) (pin : A → Option Bool) (a : A) : Bool := by
  classical
  let flip := decide (∃ u r, rep G u = rep G a ∧ pin u = some r ∧ parity G u ≠ r)
  exact parity G a != flip

lemma orient_valid (G : SimpleGraph A) (pin : A → Option Bool) {b : A → Bool}
    (good : Valid G.Adj pin b) : Valid G.Adj pin (orient G pin) := by
  classical
  constructor
  · intro a r pa
    unfold orient
    by_cases same : parity G a = r
    · have no : ¬ ∃ u r', rep G u = rep G a ∧ pin u = some r' ∧ parity G u ≠ r' := by
        rintro ⟨u, r', eq, pu, ne⟩
        have rv : b (rep G a) = false := by
          rw [parity_spec G b good.2, good.1 a r pa] at same
          cases r <;> cases h : b (rep G a) <;> simp_all
        apply ne
        simp [parity_spec G b good.2, good.1 u r' pu, eq, rv]
      simp only [no, decide_false]
      cases h : parity G a <;> simpa [h] using same
    · have yes : ∃ u r', rep G u = rep G a ∧ pin u = some r' ∧ parity G u ≠ r' :=
        ⟨a, r, rfl, pa, same⟩
      simp only [yes, decide_true]
      cases h : parity G a <;> cases r <;> simp_all
  · intro a c e
    have hr : rep G a = rep G c := (rep_eq_iff G _ _).2 e.reachable
    unfold orient
    rw [hr]
    have diff : parity G a ≠ parity G c := by
      rw [parity_spec G b good.2, parity_spec G b good.2, hr]
      have ne := good.2 a c e
      cases h : b (rep G c) <;> cases hv : b a <;> cases hw : b c <;> simp_all
    cases h : parity G a <;> cases hc : parity G c <;> simp_all

end Components

section Tally

variable {V : Type*} [Fintype V] [DecidableEq V]

def conflicts (K : Finset (Finset V)) : SimpleGraph ↥K where
  Adj := conflict K
  symm := ⟨by
    rintro a b ⟨ab, v, va, vb⟩
    exact ⟨ab.symm, v, vb, va⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def fromTally (q t : Nat) : Nat :=
  if t = 0 then 0 else 2 ^ (t - 1) * q.factorial

lemma fromTally_mono (q : Nat) : Monotone (fromTally q) := by
  intro a b le
  by_cases e : a = 0
  · simp [fromTally, e]
  have bne : b ≠ 0 := by omega
  simp only [fromTally, if_neg e, if_neg bne]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

end Tally

def adjacency (n : Nat) (x : List Bool) (u v : Fin n) : Prop :=
  let a := min u.val v.val
  let b := max u.val v.val
  u ≠ v ∧ x.getD (a * (2 * n - a - 1) / 2 + (b - a - 1)) false = true

lemma adjacency_sym (n : Nat) (x : List Bool) (u v : Fin n) :
    adjacency n x u v → adjacency n x v u := by
  rintro ⟨ne, bit⟩
  exact ⟨ne.symm, by simpa only [min_comm v.val u.val, max_comm v.val u.val] using bit⟩

lemma chosen_filter_eq {A : Type*} (p : A → Prop) (d e : DecidablePred p) (i j : Fintype A) :
    @Finset.filter A p d (@Finset.univ A i) = @Finset.filter A p e (@Finset.univ A j) := by
  ext a
  exact ⟨fun ha => (@Finset.mem_filter _ p e _ a).2
    ⟨@Finset.mem_univ _ j a, (@Finset.mem_filter _ p d _ a).1 ha |>.2⟩,
    fun ha => (@Finset.mem_filter _ p d _ a).2
    ⟨@Finset.mem_univ _ i a, (@Finset.mem_filter _ p e _ a).1 ha |>.2⟩⟩

namespace MachineCode

-- The bounded word and binary arithmetic primitives come from L_lib_1018.


-- The machine toolkit and fixed-width arithmetic below come from
-- e01c7200bf1eeecfb2739fd2504543e799a6d8e7:lean/PEqualNP/Outside/L_meta_32050.lean.
-- The reusable toolkit has the original names; the arithmetic sits in MachineBits.
namespace Lib
abbrev CPTs (f:List Bool → List Bool):Prop:=PEqualNP.Library.ComputableInPolyTime (fun x:List Bool=>x) (fun x:List Bool=>x) f
end Lib
section
namespace Lib.Machines
open Turing
theorem d43 {σ : Type} (f : σ → Option σ) (n:ℕ) :
    (flip bind f)^[n] none=none:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [Function.iterate_succ_apply];exact ih
theorem d59 {σ τ : Type} (f : σ → Option σ) (g : τ → Option τ) (emb : σ → τ)
    (h:∀ c c',f c=some c' → g (emb c)=some (emb c')) :
    ∀ (n:ℕ) (a b : σ),(flip bind f)^[n] (some a)=some b →
      (flip bind g)^[n] (some (emb a))=some (emb b):=by
  intro n
  induction n with
  | zero =>
    intro a b hab
    have:a=b:=Option.some.inj hab
    rw [this];rfl
  | succ n ih =>
    intro a b hab
    rw [Function.iterate_succ_apply] at hab ⊢
    cases hfa:f a with
    | none =>
      have e:flip bind f (some a)=none:=hfa
      rw [e,d43] at hab
      exact absurd hab (by simp)
    | some c =>
      have e:flip bind f (some a)=some c:=hfa
      have e':flip bind g (some (emb a))=some (emb c):=h a c hfa
      rw [e] at hab
      rw [e']
      exact ih c b hab
section pushes
variable {K:Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
def pushes:TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q=>pushes q+1
  | .peek _ _ q=>pushes q
  | .pop _ _ q=>pushes q
  | .load _ q=>pushes q
  | .branch _ q₁ q₂=>max (pushes q₁) (pushes q₂)
  | .goto _=>0
  | .halt=>0
theorem d58 (q:TM2.Stmt Γ Λ σ) (v : σ) (S:∀ k,List (Γ k)) (k:K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length+pushes q:=by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux,pushes]
    refine (ih _ _).trans ?_
    by_cases h:k=k'
    · subst h
      rw [Function.update_self,List.length_cons];omega
    · rw [Function.update_of_ne h];omega
  | peek k' f q ih=>exact ih _ _
  | pop k' f q ih =>
    simp only [TM2.stepAux,pushes]
    refine (ih _ _).trans ?_
    by_cases h:k=k'
    · subst h
      rw [Function.update_self,List.length_tail];omega
    · rw [Function.update_of_ne h]
  | load a q ih=>exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux,pushes]
    cases f v
    · exact (ih₂ v S).trans (by have:=le_max_right (pushes q₁) (pushes q₂);omega)
    · exact (ih₁ v S).trans (by have:=le_max_left (pushes q₁) (pushes q₂);omega)
  | goto f=>simp [TM2.stepAux,pushes]
  | halt=>simp [TM2.stepAux,pushes]
end pushes
noncomputable def maxPush (tm:FinTM2):ℕ :=
  (@Finset.univ tm.Λ tm.ΛFin).sup fun l=>pushes (tm.m l)
theorem d86 (tm:FinTM2) (c c':TM2.Cfg tm.Γ tm.Λ tm.σ)
    (h:TM2.step tm.m c=some c') (k:tm.K) :
    (c'.stk k).length ≤ (c.stk k).length+maxPush tm:=by
  obtain ⟨l,v,S⟩:=c
  cases l with
  | none=>simp [TM2.step] at h
  | some l =>
    simp only [TM2.step,Option.some.injEq] at h
    subst h
    refine (d58 _ _ _ _).trans ?_
    have:pushes (tm.m l) ≤ maxPush tm :=
      Finset.le_sup (f:=fun l=>pushes (tm.m l)) (@Finset.mem_univ tm.Λ tm.ΛFin l)
    simpa using this
theorem d67 (tm:FinTM2) (k:tm.K) :
    ∀ (n:ℕ) (a b:TM2.Cfg tm.Γ tm.Λ tm.σ),
      (flip bind (TM2.step tm.m))^[n] (some a)=some b →
      (b.stk k).length ≤ (a.stk k).length+maxPush tm * n:=by
  intro n
  induction n with
  | zero =>
    intro a b hab
    have:a=b:=Option.some.inj hab
    rw [this];simp
  | succ n ih =>
    intro a b hab
    rw [Function.iterate_succ_apply] at hab
    cases hfa:TM2.step tm.m a with
    | none =>
      have e:flip bind (TM2.step tm.m) (some a)=none:=hfa
      rw [e,d43] at hab
      exact absurd hab (by simp)
    | some c =>
      have e:flip bind (TM2.step tm.m) (some a)=some c:=hfa
      rw [e] at hab
      have h1:=ih c b hab
      have h2:=d86 tm a c hfa k
      rw [Nat.mul_succ];omega
theorem d4 (tm:FinTM2) (s:List (tm.Γ tm.k₀)) :
    initList tm s =
      (⟨some tm.main,tm.initialState,Function.update (fun _=>[]) tm.k₀ s⟩ :
        TM2.Cfg tm.Γ tm.Λ tm.σ):=by
  unfold initList
  congr 1
  funext k
  by_cases h:k=tm.k₀
  · subst h;simp
  · simp [h]
theorem d5 (tm:FinTM2) (s:List (tm.Γ tm.k₁)) :
    haltList tm s =
      (⟨none,tm.initialState,Function.update (fun _=>[]) tm.k₁ s⟩ :
        TM2.Cfg tm.Γ tm.Λ tm.σ):=by
  unfold haltList
  congr 1
  funext k
  by_cases h:k=tm.k₁
  · subst h;simp
  · simp [h]
theorem d37 (p:Polynomial ℕ) {x y:ℕ} (h:x ≤ y):p.eval x ≤ p.eval y:=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval_add,Polynomial.eval_add];exact add_le_add hp hq
  | monomial d c =>
    rw [Polynomial.eval_monomial,Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
end Lib.Machines
end
section
namespace Lib.Machines
open Turing
def d60:List Bool → TM2.Stmt (fun _:Unit=>Bool) Unit Bool
  | [] => .halt
  | a :: l => .push () (fun _=>a) (d60 l)
def d3 (l:List Bool):Unit → TM2.Stmt (fun _:Unit=>Bool) Unit Bool :=
  fun _ => .pop () (fun _ o=>o.isSome)
    (.branch (fun s=>s)
      (.load (fun _=>false) (.goto fun _=>()))
      (d60 l.reverse))
def d20 (l:List Bool):FinTM2 where
  K:=Unit
  k₀:=()
  k₁:=()
  Γ _:=Bool
  Λ := Unit
  main:=()
  σ := Bool
  initialState:=false
  m:=d3 l
abbrev CLCfg:Type:=TM2.Cfg (fun _:Unit=>Bool) Unit Bool
theorem d17 (S T:List Bool) :
    Function.update (fun _:Unit=>S) () T=fun _=>T:=by
  funext k
  simp
theorem d42 (l:List Bool) (v:Bool) (S:List Bool) :
    TM2.stepAux (d60 l) v (fun _:Unit=>S) =
      (⟨none,v,fun _=>l.reverse++S⟩:CLCfg):=by
  induction l generalizing S with
  | nil=>rfl
  | cons a l ih =>
    simp only [d60,TM2.stepAux]
    rw [d17,ih]
    simp
theorem d64 (l:List Bool) (x:Bool) (a:List Bool) :
    TM2.step (d3 l) (⟨some (),false,fun _=>x :: a⟩:CLCfg) =
      some ⟨some (),false,fun _=>a⟩:=by
  simp only [TM2.step,d3,TM2.stepAux]
  rw [d17]
  simp
theorem d76 (l:List Bool) :
    TM2.step (d3 l) (⟨some (),false,fun _=>[]⟩:CLCfg) =
      some ⟨none,false,fun _=>l⟩:=by
  simp only [TM2.step,d3,TM2.stepAux]
  rw [d17]
  simp only [List.head?_nil,Option.isSome_none,Bool.cond_false,List.tail_nil]
  rw [d42]
  simp
theorem d63 (l:List Bool) (a:List Bool) :
    (flip bind (TM2.step (d3 l)))^[a.length+1]
        (some (⟨some (),false,fun _=>a⟩:CLCfg)) =
      some ⟨none,false,fun _=>l⟩:=by
  induction a with
  | nil=>exact d76 l
  | cons x a ih =>
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:flip bind (TM2.step (d3 l))
        (some (⟨some (),false,fun _=>x :: a⟩:CLCfg)) =
        some ⟨some (),false,fun _=>a⟩:=d64 l x a
    rw [e,ih]
theorem d75 (l:List Bool) (a:List Bool) :
    (flip bind (TM2.step (d3 l)))^[a.length+1]
        (some (initList (d20 l) a))=some (haltList (d20 l) l):=by
  refine (congrArg (fun c=>(flip bind (TM2.step (d3 l)))^[a.length+1]
    (some c)) (d4 (d20 l) a)).trans
    (Eq.trans ?_ (congrArg some (d5 (d20 l) l)).symm)
  show (flip bind (TM2.step (d3 l)))^[a.length+1]
    (some (⟨some (),false,Function.update (fun _=>[]) () a⟩:CLCfg)) =
    some (⟨none,false,Function.update (fun _=>[]) () l⟩:CLCfg)
  rw [d17,d17]
  exact d63 l a
theorem d11 (l:List Bool) :
    Nonempty (Turing.TM2ComputableInPolyTime (fun x:List Bool=>x)
      (fun x:List Bool=>x) (fun _:List Bool=>l)) :=
  ⟨{
    tm:=d20 l
    inputAlphabet:=Equiv.refl _
    outputAlphabet:=Equiv.refl _
    time:=Polynomial.X+1
    outputsFun:=fun a =>
      { steps:=a.length+1
        evals_in_steps:=by
          have hm:∀ l:List Bool,List.map (Equiv.refl Bool).invFun l=l:=fun l=>by simp
          exact (congrArg (fun x=>(flip bind (TM2.step (d3 l)))^[a.length+1]
            (some (initList (d20 l) x))) (hm a)).trans
            ((d75 l a).trans
              (congrArg (fun x=>some (haltList (d20 l) x)) (hm l).symm))
        steps_le_m:=by simp } }⟩
end Lib.Machines
end
section
namespace Lib.Machines
open Turing
section update
variable {ι : Type} [DecidableEq ι] {β : ι → Type}
theorem d51 (E:∀ i,β i) {a b c : ι} (hab:a≠b) (hac:a≠c)
    (x x' : β a) (y : β b) (z : β c) :
    Function.update (Function.update (Function.update (Function.update E a x) b y) c z) a x' =
      Function.update (Function.update (Function.update E a x') b y) c z:=by
  rw [Function.update_comm hac.symm,Function.update_comm hab.symm,Function.update_idem]
theorem d50 (E:∀ i,β i) {a b c : ι} (hbc:b≠c)
    (x : β a) (y y' : β b) (z : β c) :
    Function.update (Function.update (Function.update (Function.update E a x) b y) c z) b y' =
      Function.update (Function.update (Function.update E a x) b y') c z:=by
  rw [Function.update_comm hbc.symm,Function.update_idem]
end update
variable (M1 M2:FinTM2)
abbrev CK:Type:=Option (M1.K ⊕ M2.K)
abbrev CΓ : CK M1 M2 → Type
  | none=>M2.Γ M2.k₀
  | some (Sum.inl k)=>M1.Γ k
  | some (Sum.inr k)=>M2.Γ k
abbrev CΛ : Type:=M1.Λ ⊕ M2.Λ ⊕ Bool
abbrev Cσ : Type:=M1.σ × M2.σ × Option (M2.Γ M2.k₀)
variable {M1 M2}
def tr1:TM2.Stmt M1.Γ M1.Λ M1.σ → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | .push k f q => .push (some (Sum.inl k)) (fun s=>f s.1) (tr1 q)
  | .peek k f q => .peek (some (Sum.inl k)) (fun s o=>(f s.1 o,s.2)) (tr1 q)
  | .pop k f q => .pop (some (Sum.inl k)) (fun s o=>(f s.1 o,s.2)) (tr1 q)
  | .load a q => .load (fun s=>(a s.1,s.2)) (tr1 q)
  | .branch f q₁ q₂ => .branch (fun s=>f s.1) (tr1 q₁) (tr1 q₂)
  | .goto f => .goto (fun s=>Sum.inl (f s.1))
  | .halt => .goto (fun _=>Sum.inr (Sum.inr false))
def tr2:TM2.Stmt M2.Γ M2.Λ M2.σ → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | .push k f q => .push (some (Sum.inr k)) (fun s=>f s.2.1) (tr2 q)
  | .peek k f q => .peek (some (Sum.inr k)) (fun s o=>(s.1,f s.2.1 o,s.2.2)) (tr2 q)
  | .pop k f q => .pop (some (Sum.inr k)) (fun s o=>(s.1,f s.2.1 o,s.2.2)) (tr2 q)
  | .load a q => .load (fun s=>(s.1,a s.2.1,s.2.2)) (tr2 q)
  | .branch f q₁ q₂ => .branch (fun s=>f s.2.1) (tr2 q₁) (tr2 q₂)
  | .goto f => .goto (fun s=>Sum.inr (Sum.inl (f s.2.1)))
  | .halt => .halt
variable (M1 M2)
def tA (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀) :
    Option (M2.Γ M2.k₀) → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | none => .goto (fun _=>Sum.inr (Sum.inl M2.main))
  | some d =>
    .pop (some (Sum.inl M1.k₁)) (fun s o=>(s.1,s.2.1,o.map φ))
      (.branch (fun s=>s.2.2.isSome)
        (.push none (fun s=>s.2.2.getD d) (.goto fun _=>Sum.inr (Sum.inr false)))
        (.goto fun _=>Sum.inr (Sum.inr true)))
def tB:Option (M2.Γ M2.k₀) → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | none => .goto (fun _=>Sum.inr (Sum.inl M2.main))
  | some d =>
    .pop none (fun s o=>(s.1,s.2.1,o))
      (.branch (fun s=>s.2.2.isSome)
        (.push (some (Sum.inr M2.k₀)) (fun s=>s.2.2.getD d)
          (.goto fun _=>Sum.inr (Sum.inr true)))
        (.goto fun _=>Sum.inr (Sum.inl M2.main)))
def prog (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀) (d:Option (M2.Γ M2.k₀)) :
    CΛ M1 M2 → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | Sum.inl l=>tr1 (M1.m l)
  | Sum.inr (Sum.inl l)=>tr2 (M2.m l)
  | Sum.inr (Sum.inr false)=>tA M1 M2 φ d
  | Sum.inr (Sum.inr true)=>tB M1 M2 d
def comp (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀) (d:Option (M2.Γ M2.k₀)):FinTM2 :=
  haveI:=M1.kFin
  haveI:=M2.kFin
  haveI:=M1.ΛFin
  haveI:=M2.ΛFin
  haveI:=M1.σFin
  haveI:=M2.σFin
  haveI:=M2.Γk₀Fin
  { K:=CK M1 M2
    k₀:=some (Sum.inl M1.k₀)
    k₁:=some (Sum.inr M2.k₁)
    Γ := CΓ M1 M2
    Λ := CΛ M1 M2
    main:=Sum.inl M1.main
    σ := Cσ M1 M2
    initialState:=(M1.initialState,M2.initialState,none)
    Γk₀Fin:=M1.Γk₀Fin
    m:=prog M1 M2 φ d }
variable {M1 M2}
def d49 (S:∀ k,List (M1.Γ k)):∀ k,List (CΓ M1 M2 k)
  | none=>[]
  | some (Sum.inl k)=>S k
  | some (Sum.inr _)=>[]
def d48 (S:∀ k,List (M2.Γ k)):∀ k,List (CΓ M1 M2 k)
  | none=>[]
  | some (Sum.inl _)=>[]
  | some (Sum.inr k)=>S k
theorem d13 (S:∀ k,List (M1.Γ k)) (k:M1.K) (x:List (M1.Γ k)) :
    (d49 (Function.update S k x):∀ k,List (CΓ M1 M2 k)) =
      Function.update (d49 S) (some (Sum.inl k)) x:=by
  funext j
  rcases j with _ | j | j
  · rw [Function.update_of_ne (by simp)];rfl
  · by_cases h:j=k
    · subst h
      rw [Function.update_self]
      show Function.update S j x j=x
      rw [Function.update_self]
    · rw [Function.update_of_ne (by simpa using h)]
      show Function.update S k x j=S j
      rw [Function.update_of_ne h]
  · rw [Function.update_of_ne (by simp)];rfl
theorem d12 (S:∀ k,List (M2.Γ k)) (k:M2.K) (x:List (M2.Γ k)) :
    (d48 (Function.update S k x):∀ k,List (CΓ M1 M2 k)) =
      Function.update (d48 S) (some (Sum.inr k)) x:=by
  funext j
  rcases j with _ | j | j
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · by_cases h:j=k
    · subst h
      rw [Function.update_self]
      show Function.update S j x j=x
      rw [Function.update_self]
    · rw [Function.update_of_ne (by simpa using h)]
      show Function.update S k x j=S j
      rw [Function.update_of_ne h]
theorem d56 :
    (d49 (fun _=>[]):∀ k,List (CΓ M1 M2 k))=fun _=>[]:=by
  funext j;rcases j with _ | j | j <;> rfl
theorem d55 :
    (d48 (fun _=>[]):∀ k,List (CΓ M1 M2 k))=fun _=>[]:=by
  funext j;rcases j with _ | j | j <;> rfl
def emb1 (w:M2.σ × Option (M2.Γ M2.k₀)) (c:TM2.Cfg M1.Γ M1.Λ M1.σ) :
    TM2.Cfg (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2) :=
  ⟨some (c.l.elim (Sum.inr (Sum.inr false)) Sum.inl),(c.var,w),d49 c.stk⟩
def emb2 (u:M1.σ) (b:Option (M2.Γ M2.k₀)) (c:TM2.Cfg M2.Γ M2.Λ M2.σ) :
    TM2.Cfg (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2) :=
  ⟨c.l.map (fun l=>Sum.inr (Sum.inl l)),(u,c.var,b),d48 c.stk⟩
theorem sim1 (w:M2.σ × Option (M2.Γ M2.k₀)) (q:TM2.Stmt M1.Γ M1.Λ M1.σ) (v:M1.σ)
    (S:∀ k,List (M1.Γ k)) :
    TM2.stepAux (tr1 q) ((v,w):Cσ M1 M2) (d49 S)=emb1 w (TM2.stepAux q v S):=by
  induction q generalizing v S with
  | push k f q ih =>
    have:=ih v (Function.update S k (f v :: S k))
    rw [d13] at this
    exact this
  | peek k f q ih=>exact ih _ _
  | pop k f q ih =>
    have:=ih (f v (S k).head?) (Function.update S k (S k).tail)
    rw [d13] at this
    exact this
  | load a q ih=>exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [tr1,TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f=>rfl
  | halt=>rfl
theorem sim2 (u:M1.σ) (b:Option (M2.Γ M2.k₀)) (q:TM2.Stmt M2.Γ M2.Λ M2.σ) (v:M2.σ)
    (S:∀ k,List (M2.Γ k)) :
    TM2.stepAux (tr2 q) ((u,v,b):Cσ M1 M2) (d48 S)=emb2 u b (TM2.stepAux q v S):=by
  induction q generalizing v S with
  | push k f q ih =>
    have:=ih v (Function.update S k (f v :: S k))
    rw [d12] at this
    exact this
  | peek k f q ih=>exact ih _ _
  | pop k f q ih =>
    have:=ih (f v (S k).head?) (Function.update S k (S k).tail)
    rw [d12] at this
    exact this
  | load a q ih=>exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [tr2,TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f=>rfl
  | halt=>rfl
variable (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀) (d:Option (M2.Γ M2.k₀))
theorem step1 (w:M2.σ × Option (M2.Γ M2.k₀)) (c c':TM2.Cfg M1.Γ M1.Λ M1.σ)
    (h:TM2.step M1.m c=some c') :
    TM2.step (prog M1 M2 φ d) (emb1 w c)=some (emb1 w c'):=by
  obtain ⟨l,v,S⟩:=c
  cases l with
  | none=>simp [TM2.step] at h
  | some l =>
    simp only [TM2.step,Option.some.injEq] at h
    subst h
    exact congrArg some (sim1 w (M1.m l) v S)
theorem step2 (u:M1.σ) (b:Option (M2.Γ M2.k₀)) (c c':TM2.Cfg M2.Γ M2.Λ M2.σ)
    (h:TM2.step M2.m c=some c') :
    TM2.step (prog M1 M2 φ d) (emb2 u b c)=some (emb2 u b c'):=by
  obtain ⟨l,v,S⟩:=c
  cases l with
  | none=>simp [TM2.step] at h
  | some l =>
    simp only [TM2.step,Option.some.injEq] at h
    subst h
    exact congrArg some (sim2 u b (M2.m l) v S)
def st (l:List (M1.Γ M1.k₁)) (t u:List (M2.Γ M2.k₀)):∀ k,List (CΓ M1 M2 k) :=
  Function.update (Function.update (Function.update (fun _=>[])
    (some (Sum.inl M1.k₁)) l) none t) (some (Sum.inr M2.k₀)) u
theorem st_fst (l:List (M1.Γ M1.k₁)) (t u:List (M2.Γ M2.k₀)) :
    (st l t u:∀ k,List (CΓ M1 M2 k)) (some (Sum.inl M1.k₁))=l:=by
  unfold st
  rw [Function.update_of_ne (by simp),Function.update_of_ne (by simp),Function.update_self]
theorem st_snd (l:List (M1.Γ M1.k₁)) (t u:List (M2.Γ M2.k₀)) :
    (st l t u:∀ k,List (CΓ M1 M2 k)) none=t:=by
  unfold st
  rw [Function.update_of_ne (by simp),Function.update_self]
theorem st_thd (l:List (M1.Γ M1.k₁)) (t u:List (M2.Γ M2.k₀)) :
    (st l t u:∀ k,List (CΓ M1 M2 k)) (some (Sum.inr M2.k₀))=u:=by
  unfold st
  rw [Function.update_self]
theorem d66 (l l':List (M1.Γ M1.k₁)) (t u:List (M2.Γ M2.k₀)) :
    Function.update (st l t u:∀ k,List (CΓ M1 M2 k)) (some (Sum.inl M1.k₁)) l'=st l' t u :=
  d51 _ (by simp) (by simp) _ _ _ _
theorem d41 (l:List (M1.Γ M1.k₁)) (t t' u:List (M2.Γ M2.k₀)) :
    Function.update (st l t u:∀ k,List (CΓ M1 M2 k)) none t'=st l t' u :=
  d50 _ (by simp) _ _ _ _
theorem d90 (l:List (M1.Γ M1.k₁)) (t u u':List (M2.Γ M2.k₀)) :
    Function.update (st l t u:∀ k,List (CΓ M1 M2 k)) (some (Sum.inr M2.k₀)) u'=st l t u' :=
  Function.update_idem _ _ _
theorem d79 (l:List (M1.Γ M1.k₁)) :
    (st l [] []:∀ k,List (CΓ M1 M2 k)) =
      Function.update (fun _=>[]:∀ k,List (CΓ M1 M2 k)) (some (Sum.inl M1.k₁)) l:=by
  unfold st
  rw [Function.update_eq_self_iff.mpr,Function.update_eq_self_iff.mpr]
  · rw [Function.update_of_ne (by simp)]
  · rw [Function.update_of_ne (by simp),Function.update_of_ne (by simp)]
theorem st_end (u:List (M2.Γ M2.k₀)) :
    (st [] [] u:∀ k,List (CΓ M1 M2 k)) =
      Function.update (fun _=>[]:∀ k,List (CΓ M1 M2 k)) (some (Sum.inr M2.k₀)) u:=by
  unfold st
  congr 1
  rw [Function.update_eq_self_iff.mpr,Function.update_eq_self_iff.mpr]
  · rfl
  · rw [Function.update_of_ne (by simp)]
end Lib.Machines
end
section
namespace Lib.Machines
open Turing
variable {M1 M2:FinTM2} (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀)
abbrev CCfg (M1 M2:FinTM2):Type:=TM2.Cfg (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
theorem d89 (dd:M2.Γ M2.k₀) (v1:M1.σ) (v2:M2.σ) (b:Option (M2.Γ M2.k₀))
    (x:M1.Γ M1.k₁) (l:List (M1.Γ M1.k₁)) (t u:List (M2.Γ M2.k₀)) :
    TM2.step (prog M1 M2 φ (some dd))
        (⟨some (Sum.inr (Sum.inr false)),(v1,v2,b),st (x :: l) t u⟩:CCfg M1 M2) =
      some ⟨some (Sum.inr (Sum.inr false)),(v1,v2,some (φ x)),st l (φ x :: t) u⟩:=by
  simp only [TM2.step,prog,tA,TM2.stepAux]
  rw [st_fst]
  simp only [List.head?_cons,List.tail_cons,Option.map_some,Option.isSome_some,Bool.cond_true,
    Option.getD_some]
  rw [d66,st_snd,d41]
theorem d105 (dd:M2.Γ M2.k₀) (v1:M1.σ) (v2:M2.σ) (b:Option (M2.Γ M2.k₀))
    (t u:List (M2.Γ M2.k₀)) :
    TM2.step (prog M1 M2 φ (some dd))
        (⟨some (Sum.inr (Sum.inr false)),(v1,v2,b),st [] t u⟩:CCfg M1 M2) =
      some ⟨some (Sum.inr (Sum.inr true)),(v1,v2,none),st [] t u⟩:=by
  simp only [TM2.step,prog,tA,TM2.stepAux]
  rw [st_fst]
  simp only [List.head?_nil,List.tail_nil,Option.map_none,Option.isSome_none,Bool.cond_false]
  rw [d66]
theorem d88 (dd:M2.Γ M2.k₀) (v1:M1.σ) (v2:M2.σ) (b:Option (M2.Γ M2.k₀))
    (x:M2.Γ M2.k₀) (t u:List (M2.Γ M2.k₀)) :
    TM2.step (prog M1 M2 φ (some dd))
        (⟨some (Sum.inr (Sum.inr true)),(v1,v2,b),st [] (x :: t) u⟩:CCfg M1 M2) =
      some ⟨some (Sum.inr (Sum.inr true)),(v1,v2,some x),st [] t (x :: u)⟩:=by
  simp only [TM2.step,prog,tB,TM2.stepAux]
  rw [st_snd]
  simp only [List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,Option.getD_some]
  rw [d41,st_thd,d90]
theorem d104 (dd:M2.Γ M2.k₀) (v1:M1.σ) (v2:M2.σ) (b:Option (M2.Γ M2.k₀))
    (u:List (M2.Γ M2.k₀)) :
    TM2.step (prog M1 M2 φ (some dd))
        (⟨some (Sum.inr (Sum.inr true)),(v1,v2,b),st [] [] u⟩:CCfg M1 M2) =
      some ⟨some (Sum.inr (Sum.inl M2.main)),(v1,v2,none),st [] [] u⟩:=by
  simp only [TM2.step,prog,tB,TM2.stepAux]
  rw [st_snd]
  simp only [List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false]
  rw [d41]
theorem loopA (dd:M2.Γ M2.k₀) (v1:M1.σ) (v2:M2.σ) (u:List (M2.Γ M2.k₀)) :
    ∀ (l:List (M1.Γ M1.k₁)) (t:List (M2.Γ M2.k₀)) (b:Option (M2.Γ M2.k₀)),
      (flip bind (TM2.step (prog M1 M2 φ (some dd))))^[l.length+1]
          (some (⟨some (Sum.inr (Sum.inr false)),(v1,v2,b),st l t u⟩:CCfg M1 M2)) =
        some ⟨some (Sum.inr (Sum.inr true)),(v1,v2,none),st [] ((l.map φ).reverse++t) u⟩:=by
  intro l
  induction l with
  | nil=>intro t b;exact d105 φ dd v1 v2 b t u
  | cons x l ih =>
    intro t b
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:flip bind (TM2.step (prog M1 M2 φ (some dd)))
        (some (⟨some (Sum.inr (Sum.inr false)),(v1,v2,b),st (x :: l) t u⟩:CCfg M1 M2)) =
        some ⟨some (Sum.inr (Sum.inr false)),(v1,v2,some (φ x)),st l (φ x :: t) u⟩ :=
      d89 φ dd v1 v2 b x l t u
    rw [e,ih]
    simp
theorem loopB (dd:M2.Γ M2.k₀) (v1:M1.σ) (v2:M2.σ) :
    ∀ (t u:List (M2.Γ M2.k₀)) (b:Option (M2.Γ M2.k₀)),
      (flip bind (TM2.step (prog M1 M2 φ (some dd))))^[t.length+1]
          (some (⟨some (Sum.inr (Sum.inr true)),(v1,v2,b),st [] t u⟩:CCfg M1 M2)) =
        some ⟨some (Sum.inr (Sum.inl M2.main)),(v1,v2,none),st [] [] (t.reverse++u)⟩:=by
  intro t
  induction t with
  | nil=>intro u b;exact d104 φ dd v1 v2 b u
  | cons x t ih =>
    intro u b
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:flip bind (TM2.step (prog M1 M2 φ (some dd)))
        (some (⟨some (Sum.inr (Sum.inr true)),(v1,v2,b),st [] (x :: t) u⟩:CCfg M1 M2)) =
        some ⟨some (Sum.inr (Sum.inr true)),(v1,v2,some x),st [] t (x :: u)⟩ :=
      d88 φ dd v1 v2 b x t u
    rw [e,ih]
    simp
theorem d120 (d:Option (M2.Γ M2.k₀)) (hd:d=none → IsEmpty (M2.Γ M2.k₀))
    (v1:M1.σ) (v2:M2.σ) (o:List (M1.Γ M1.k₁)) :
    ∃ n,n ≤ 2 * o.length+2 ∧
      (flip bind (TM2.step (prog M1 M2 φ d)))^[n]
          (some (⟨some (Sum.inr (Sum.inr false)),(v1,v2,none),
            Function.update (fun _=>[]:∀ k,List (CΓ M1 M2 k)) (some (Sum.inl M1.k₁)) o⟩ :
            CCfg M1 M2)) =
        some ⟨some (Sum.inr (Sum.inl M2.main)),(v1,v2,none),
          Function.update (fun _=>[]:∀ k,List (CΓ M1 M2 k)) (some (Sum.inr M2.k₀))
            (o.map φ)⟩:=by
  cases d with
  | none =>
    have:=hd rfl
    have ho:o=[]:=by
      cases o with
      | nil=>rfl
      | cons x _=>exact (IsEmpty.false (φ x)).elim
    subst ho
    refine ⟨1,by omega,?_⟩
    show some _=some _
    simp only [prog,tA,TM2.stepAux,List.map_nil]
    rw [Function.update_eq_self_iff.mpr rfl,Function.update_eq_self_iff.mpr rfl]
  | some dd =>
    refine ⟨((o.map φ).reverse++[]).length+1+(o.length+1),by simp;omega,?_⟩
    rw [Function.iterate_add_apply,← d79,loopA,loopB,← st_end]
    simp
theorem d114 (d:Option (M2.Γ M2.k₀)) (i:List (M1.Γ M1.k₀)) :
    emb1 (M2.initialState,none) (initList M1 i)=initList (comp M1 M2 φ d) i:=by
  rw [d4]
  refine Eq.trans ?_ (d4 (comp M1 M2 φ d) i).symm
  show (⟨_,_,d49 _⟩:CCfg M1 M2)=_
  rw [d13,d56]
  rfl
theorem d115 (w:M2.σ × Option (M2.Γ M2.k₀)) (o:List (M1.Γ M1.k₁)) :
    emb1 w (haltList M1 o) =
      (⟨some (Sum.inr (Sum.inr false)),(M1.initialState,w),
        Function.update (fun _=>[]:∀ k,List (CΓ M1 M2 k)) (some (Sum.inl M1.k₁)) o⟩ :
        CCfg M1 M2):=by
  rw [d5]
  show (⟨_,_,d49 _⟩:CCfg M1 M2)=_
  rw [d13,d56]
  rfl
theorem d112 (u:M1.σ) (i:List (M2.Γ M2.k₀)) :
    emb2 u none (initList M2 i) =
      (⟨some (Sum.inr (Sum.inl M2.main)),(u,M2.initialState,none),
        Function.update (fun _=>[]:∀ k,List (CΓ M1 M2 k)) (some (Sum.inr M2.k₀)) i⟩ :
        CCfg M1 M2):=by
  rw [d4]
  show (⟨_,_,d48 _⟩:CCfg M1 M2)=_
  rw [d12,d55]
  rfl
theorem d113 (d:Option (M2.Γ M2.k₀)) (o:List (M2.Γ M2.k₁)) :
    emb2 M1.initialState none (haltList M2 o)=haltList (comp M1 M2 φ d) o:=by
  rw [d5]
  refine Eq.trans ?_ (d5 (comp M1 M2 φ d) o).symm
  show (⟨_,_,d48 _⟩:CCfg M1 M2)=_
  rw [d12,d55]
  rfl
theorem d136 (d:Option (M2.Γ M2.k₀)) (hd:d=none → IsEmpty (M2.Γ M2.k₀))
    (i:List (M1.Γ M1.k₀)) (o1:List (M1.Γ M1.k₁)) (o2:List (M2.Γ M2.k₁)) (s1 s2:ℕ)
    (h1:(flip bind (TM2.step M1.m))^[s1] (some (initList M1 i))=some (haltList M1 o1))
    (h2:(flip bind (TM2.step M2.m))^[s2] (some (initList M2 (o1.map φ))) =
      some (haltList M2 o2)) :
    ∃ n,n ≤ s1+(2 * o1.length+2)+s2∧o1.length ≤ i.length+maxPush M1 * s1 ∧
      (flip bind (TM2.step (prog M1 M2 φ d)))^[n] (some (initList (comp M1 M2 φ d) i)) =
        some (haltList (comp M1 M2 φ d) o2):=by
  have p1:=d59 (TM2.step M1.m) (TM2.step (prog M1 M2 φ d))
    (emb1 (M2.initialState,none)) (step1 φ d _) s1 _ _ h1
  rw [d114 φ d,d115] at p1
  obtain ⟨nt,hnt,pt⟩:=d120 φ d hd M1.initialState M2.initialState o1
  have p2:=d59 (TM2.step M2.m) (TM2.step (prog M1 M2 φ d))
    (emb2 M1.initialState none) (step2 φ d _ _) s2 _ _ h2
  rw [d112,d113 φ d] at p2
  refine ⟨s2+(nt+s1),by omega,?_,?_⟩
  · have:=d67 M1 M1.k₁ s1 _ _ h1
    rw [d5,d4] at this
    simp only [Function.update_self] at this
    refine this.trans (Nat.add_le_add_right ?_ _)
    by_cases h:M1.k₁=M1.k₀
    · rw [h,Function.update_self]
    · rw [Function.update_of_ne h];simp
  · rw [Function.iterate_add_apply,Function.iterate_add_apply,p1,pt,p2]
    rfl
theorem d77 {α β γ αΓ βΓ γΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (ec : γ → List γΓ) (f : α → β) (g : β → γ) (c1:TM2ComputableInPolyTime ea eb f)
    (c2:TM2ComputableInPolyTime eb ec g) :
    Nonempty (TM2ComputableInPolyTime ea ec (fun a=>g (f a))):=by
  classical
  let φ : c1.tm.Γ c1.tm.k₁ → c2.tm.Γ c2.tm.k₀ :=
    fun x=>c2.inputAlphabet.invFun (c1.outputAlphabet x)
  let d:Option (c2.tm.Γ c2.tm.k₀) :=
    if h:Nonempty (c2.tm.Γ c2.tm.k₀) then some (Classical.choice h) else none
  have hd:d=none → IsEmpty (c2.tm.Γ c2.tm.k₀):=by
    intro h
    by_cases hn:Nonempty (c2.tm.Γ c2.tm.k₀)
    · simp [d,hn] at h
    · exact not_nonempty_iff.mp hn
  let T:Polynomial ℕ :=
    c1.time+(Polynomial.C 2 * (Polynomial.X+Polynomial.C (maxPush c1.tm) * c1.time) +
      Polynomial.C 2) +
      c2.time.comp (Polynomial.X+Polynomial.C (maxPush c1.tm) * c1.time)
  have key:∀ a,∃ n,n ≤ T.eval (ea a).length ∧
      (flip bind (TM2.step (prog c1.tm c2.tm φ d)))^[n]
          (some (initList (comp c1.tm c2.tm φ d) (List.map c1.inputAlphabet.invFun (ea a)))) =
        some (haltList (comp c1.tm c2.tm φ d)
          (List.map c2.outputAlphabet.invFun (ec (g (f a))))):=by
    intro a
    have r1:=c1.outputsFun a
    have r2:=c2.outputsFun (f a)
    have hφ : (List.map c1.outputAlphabet.invFun (eb (f a))).map φ =
        List.map c2.inputAlphabet.invFun (eb (f a)):=by
      rw [List.map_map]
      refine List.map_congr_left fun y _ => ?_
      show c2.inputAlphabet.invFun (c1.outputAlphabet (c1.outputAlphabet.invFun y))=_
      exact congrArg _ (c1.outputAlphabet.right_inv y)
    have h2:(flip bind (TM2.step c2.tm.m))^[r2.steps]
        (some (initList c2.tm ((List.map c1.outputAlphabet.invFun (eb (f a))).map φ))) =
        some (haltList c2.tm (List.map c2.outputAlphabet.invFun (ec (g (f a))))):=by
      rw [hφ];exact r2.evals_in_steps
    obtain ⟨n,hn,hlen,hrun⟩:=d136 φ d hd _ _ _ r1.steps r2.steps r1.evals_in_steps h2
    refine ⟨n,hn.trans ?_,hrun⟩
    have b1:=r1.steps_le_m
    have b2:=r2.steps_le_m
    simp only [List.length_map] at hlen
    have hmul:maxPush c1.tm * r1.steps ≤
        maxPush c1.tm * Polynomial.eval (ea a).length c1.time:=Nat.mul_le_mul_left _ b1
    have b3:Polynomial.eval (eb (f a)).length c2.time ≤
        Polynomial.eval ((ea a).length+maxPush c1.tm * Polynomial.eval (ea a).length c1.time)
          c2.time:=d37 _ (by omega)
    simp only [T,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,Polynomial.eval_comp,List.length_map]
    omega
  exact ⟨{
    tm:=comp c1.tm c2.tm φ d
    inputAlphabet:=c1.inputAlphabet
    outputAlphabet:=c2.outputAlphabet
    time:=T
    outputsFun:=fun a =>
      ⟨⟨Classical.choose (key a),(Classical.choose_spec (key a)).2⟩,
        (Classical.choose_spec (key a)).1⟩ }⟩
end Lib.Machines
end
section
namespace Lib.Machines
open Turing
variable {Γ₀ Γ₁:Type}
abbrev FΓ (Γ₀ Γ₁:Type):Option Bool → Type
  | some false => Γ₀
  | none=>Option Γ₀
  | some true => Γ₁
def fmProg (φ : Γ₀ → Option Γ₁) (d:Option Γ₁):Bool → TM2.Stmt (FΓ Γ₀ Γ₁) Bool (Option Γ₀)
  | false =>
    .pop (some false) (fun _ o=>o)
      (.branch (fun s=>s.isSome)
        (.push none (fun s=>s) (.goto fun _=>false))
        (.goto fun _=>true))
  | true =>
    .pop none (fun _ o=>o.join)
      (.branch (fun s=>s.isSome)
        (.branch (fun s=>(s.bind φ).isSome)
          (match d with
            | some dd => .push (some true) (fun s=>(s.bind φ).getD dd) (.goto fun _=>true)
            | none => .goto fun _=>true)
          (.goto fun _=>true))
        .halt)
def fm [Fintype Γ₀] (φ : Γ₀ → Option Γ₁) (d:Option Γ₁):FinTM2 where
  K:=Option Bool
  k₀:=some false
  k₁:=some true
  Γ := FΓ Γ₀ Γ₁
  Λ := Bool
  main:=false
  σ := Option Γ₀
  initialState:=none
  Γk₀Fin:=inferInstanceAs (Fintype Γ₀)
  m:=fmProg φ d
def fst3 (l:List Γ₀) (t:List (Option Γ₀)) (u:List Γ₁):∀ k,List (FΓ Γ₀ Γ₁ k) :=
  Function.update (Function.update (Function.update (fun _=>[])
    (some false) l) none t) (some true) u
theorem d99 (l:List Γ₀) (t:List (Option Γ₀)) (u:List Γ₁) :
    fst3 l t u (some false)=l:=by
  unfold fst3
  rw [Function.update_of_ne (by simp),Function.update_of_ne (by simp),Function.update_self]
theorem d81 (l:List Γ₀) (t:List (Option Γ₀)) (u:List Γ₁) :
    fst3 l t u none=t:=by
  unfold fst3
  rw [Function.update_of_ne (by simp),Function.update_self]
theorem d131 (l:List Γ₀) (t:List (Option Γ₀)) (u:List Γ₁) :
    fst3 l t u (some true)=u:=by
  unfold fst3
  rw [Function.update_self]
theorem d47 (l l':List Γ₀) (t:List (Option Γ₀)) (u:List Γ₁) :
    Function.update (fst3 l t u) (some false) l'=fst3 l' t u :=
  d51 _ (by simp) (by simp) _ _ _ _
theorem d27 (l:List Γ₀) (t t':List (Option Γ₀)) (u:List Γ₁) :
    Function.update (fst3 l t u) none t'=fst3 l t' u :=
  d50 _ (by simp) _ _ _ _
theorem d82 (l:List Γ₀) (t:List (Option Γ₀)) (u u':List Γ₁) :
    Function.update (fst3 l t u) (some true) u'=fst3 l t u' :=
  Function.update_idem _ _ _
theorem d98 (l:List Γ₀) :
    (fst3 l [] []:∀ k,List (FΓ Γ₀ Γ₁ k)) =
      Function.update (fun _=>[]:∀ k,List (FΓ Γ₀ Γ₁ k)) (some false) l:=by
  unfold fst3
  rw [Function.update_eq_self_iff.mpr,Function.update_eq_self_iff.mpr]
  · rw [Function.update_of_ne (by simp)]
  · rw [Function.update_of_ne (by simp),Function.update_of_ne (by simp)]
theorem d132 (u:List Γ₁) :
    (fst3 [] [] u:∀ k,List (FΓ Γ₀ Γ₁ k)) =
      Function.update (fun _=>[]:∀ k,List (FΓ Γ₀ Γ₁ k)) (some true) u:=by
  unfold fst3
  congr 1
  rw [Function.update_eq_self_iff.mpr,Function.update_eq_self_iff.mpr]
  · rfl
  · rw [Function.update_of_ne (by simp)]
abbrev FCfg (Γ₀ Γ₁:Type):Type:=TM2.Cfg (FΓ Γ₀ Γ₁) Bool (Option Γ₀)
variable (φ : Γ₀ → Option Γ₁) (d:Option Γ₁)
theorem d134 (b:Option Γ₀) (x : Γ₀) (l:List Γ₀) (t:List (Option Γ₀)) (u:List Γ₁) :
    TM2.step (fmProg φ d) (⟨some false,b,fst3 (x :: l) t u⟩:FCfg Γ₀ Γ₁) =
      some ⟨some false,some x,fst3 l (some x :: t) u⟩:=by
  simp only [TM2.step,fmProg,TM2.stepAux]
  rw [d99]
  simp only [List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true]
  rw [d47,d81,d27]
theorem d164 (b:Option Γ₀) (t:List (Option Γ₀)) (u:List Γ₁) :
    TM2.step (fmProg φ d) (⟨some false,b,fst3 [] t u⟩:FCfg Γ₀ Γ₁) =
      some ⟨some true,none,fst3 [] t u⟩:=by
  simp only [TM2.step,fmProg,TM2.stepAux]
  rw [d99]
  simp only [List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false]
  rw [d47]
theorem d133 (hd:d=none → ∀ x,φ x=none) (b:Option Γ₀) (x : Γ₀)
    (t:List (Option Γ₀)) (u:List Γ₁) :
    TM2.step (fmProg φ d) (⟨some true,b,fst3 [] (some x :: t) u⟩:FCfg Γ₀ Γ₁) =
      some ⟨some true,some x,fst3 [] t ((φ x).toList++u)⟩:=by
  simp only [TM2.step,fmProg,TM2.stepAux]
  rw [d81]
  simp only [List.head?_cons,List.tail_cons,Option.join_some,Option.isSome_some,
    Bool.cond_true,Option.bind_some]
  rw [d27]
  cases hφ : φ x with
  | none=>simp
  | some y =>
    cases d with
    | none=>rw [hd rfl x] at hφ;exact absurd hφ (by simp)
    | some dd =>
      simp only [Option.isSome_some,Bool.cond_true,TM2.stepAux,
        Option.toList_some,List.singleton_append]
      rw [d131,d82]
      simp [hφ]
theorem d163 (b:Option Γ₀) (u:List Γ₁) :
    TM2.step (fmProg φ d) (⟨some true,b,fst3 [] [] u⟩:FCfg Γ₀ Γ₁) =
      some ⟨none,none,fst3 [] [] u⟩:=by
  simp only [TM2.step,fmProg,TM2.stepAux]
  rw [d81]
  simp only [List.head?_nil,List.tail_nil,Option.join_none,Option.isSome_none,
    Bool.cond_false]
  rw [d27]
theorem d162 (u:List Γ₁) :
    ∀ (l:List Γ₀) (t:List (Option Γ₀)) (b:Option Γ₀),
      (flip bind (TM2.step (fmProg φ d)))^[l.length+1]
          (some (⟨some false,b,fst3 l t u⟩:FCfg Γ₀ Γ₁)) =
        some ⟨some true,none,fst3 [] (l.reverse.map some++t) u⟩:=by
  intro l
  induction l with
  | nil=>intro t b;exact d164 φ d b t u
  | cons x l ih =>
    intro t b
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:flip bind (TM2.step (fmProg φ d))
        (some (⟨some false,b,fst3 (x :: l) t u⟩:FCfg Γ₀ Γ₁)) =
        some ⟨some false,some x,fst3 l (some x :: t) u⟩:=d134 φ d b x l t u
    rw [e,ih]
    simp
theorem d161 (hd:d=none → ∀ x,φ x=none) :
    ∀ (t:List Γ₀) (u:List Γ₁) (b:Option Γ₀),
      (flip bind (TM2.step (fmProg φ d)))^[t.length+1]
          (some (⟨some true,b,fst3 [] (t.map some) u⟩:FCfg Γ₀ Γ₁)) =
        some ⟨none,none,fst3 [] [] ((t.filterMap φ).reverse++u)⟩:=by
  intro t
  induction t with
  | nil=>intro u b;exact d163 φ d b u
  | cons x t ih =>
    intro u b
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:flip bind (TM2.step (fmProg φ d))
        (some (⟨some true,b,fst3 [] ((x :: t).map some) u⟩:FCfg Γ₀ Γ₁)) =
        some ⟨some true,some x,fst3 [] (t.map some) ((φ x).toList++u)⟩ :=
      d133 φ d hd b x (t.map some) u
    rw [e,ih]
    cases hφ : φ x <;> simp [hφ]
theorem fm_run [Fintype Γ₀] (hd:d=none → ∀ x,φ x=none) (l:List Γ₀) :
    (flip bind (TM2.step (fmProg φ d)))^[l.length+1+(l.length+1)]
        (some (initList (fm φ d) l))=some (haltList (fm φ d) (l.filterMap φ)):=by
  refine (congrArg (fun c=>(flip bind (TM2.step (fmProg φ d)))^[l.length+1+(l.length+1)]
    (some c)) (d4 (fm φ d) l)).trans
    (Eq.trans ?_ (congrArg some (d5 (fm φ d) (l.filterMap φ))).symm)
  show (flip bind (TM2.step (fmProg φ d)))^[l.length+1+(l.length+1)]
    (some (⟨some false,none,Function.update (fun _=>[]) (some false) l⟩:FCfg Γ₀ Γ₁)) =
    some (⟨none,none,Function.update (fun _=>[]) (some true) (l.filterMap φ)⟩:FCfg Γ₀ Γ₁)
  rw [Function.iterate_add_apply,← d98,d162,← d132]
  have:=d161 φ d hd l.reverse [] none
  rw [List.length_reverse] at this
  simpa [List.filterMap_reverse] using this
theorem d7 {α β αΓ βΓ : Type} [Fintype αΓ] (ea : α → List αΓ)
    (eb : β → List βΓ) (f : α → β) (φ : αΓ → Option βΓ)
    (h:∀ a,eb (f a)=(ea a).filterMap φ) :
    Nonempty (TM2ComputableInPolyTime ea eb f):=by
  classical
  let d:Option βΓ := if h:Nonempty βΓ then some (Classical.choice h) else none
  have hd:d=none → ∀ x,φ x=none:=by
    intro hdn x
    by_cases hn:Nonempty βΓ
    · simp [d,hn] at hdn
    · cases hφ : φ x with
      | none=>rfl
      | some y=>exact absurd ⟨y⟩ hn
  exact ⟨{
    tm:=fm φ d
    inputAlphabet:=Equiv.refl _
    outputAlphabet:=Equiv.refl _
    time:=Polynomial.C 2 * Polynomial.X+Polynomial.C 2
    outputsFun:=fun a =>
      { steps:=(ea a).length+1+((ea a).length+1)
        evals_in_steps:=by
          have hm:∀ (γ : Type) (l:List γ),List.map (Equiv.refl γ).invFun l=l :=
            fun γ l=>by simp
          have:=fm_run φ d hd (ea a)
          exact (congrArg (fun l=>(flip bind (TM2.step (fmProg φ d)))^[(ea a).length+1 +
            ((ea a).length+1)] (some (initList (fm φ d) l))) (hm αΓ (ea a))).trans
            (this.trans (congrArg (fun l=>some (haltList (fm φ d) l)) ((h a).symm.trans (hm βΓ (eb (f a))).symm)))
        steps_le_m:=by
          simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
            Polynomial.eval_X]
          omega } }⟩
end Lib.Machines
end
section
namespace Lib.Machines
open Turing
inductive TPK:Type
  | inp | t1 | t2 | t3 | out
  deriving DecidableEq
instance:Fintype TPK :=
  Fintype.ofList [.inp,.t1,.t2,.t3,.out] (fun x=>by cases x <;> simp)
inductive TPL:Type
  | a | b | c | e
  deriving DecidableEq
instance:Fintype TPL :=
  Fintype.ofList [.a,.b,.c,.e] (fun x=>by cases x <;> simp)
variable {Γ₀ Γ₁:Type}
abbrev TPΓ (Γ₀ Γ₁:Type):TPK → Type
  | .inp => Γ₀
  | .t1=>Option Γ₀
  | .t2=>Option Γ₀
  | .t3=>Option Γ₀
  | .out => Γ₁
def d52 (φ : Γ₀ → Option Γ₁) (d:Option Γ₁) (lbl:TPL) :
    TM2.Stmt (TPΓ Γ₀ Γ₁) TPL (Option Γ₀) :=
  .branch (fun s=>(s.bind φ).isSome)
    (match d with
      | some dd => .push .out (fun s=>(s.bind φ).getD dd) (.goto fun _=>lbl)
      | none => .goto fun _=>lbl)
    (.goto fun _=>lbl)
def tpProg (φ₁ φ₂ : Γ₀ → Option Γ₁) (d:Option Γ₁) :
    TPL → TM2.Stmt (TPΓ Γ₀ Γ₁) TPL (Option Γ₀)
  | .a =>
    .pop .inp (fun _ o=>o)
      (.branch (fun s=>s.isSome)
        (.push .t1 (fun s=>s) (.goto fun _ => .a))
        (.goto fun _ => .b))
  | .b =>
    .pop .t1 (fun _ o=>o.join)
      (.branch (fun s=>s.isSome)
        (.push .t2 (fun s=>s) (d52 φ₂ d .b))
        (.goto fun _ => .c))
  | .c =>
    .pop .t2 (fun _ o=>o.join)
      (.branch (fun s=>s.isSome)
        (.push .t3 (fun s=>s) (.goto fun _ => .c))
        (.goto fun _ => .e))
  | .e =>
    .pop .t3 (fun _ o=>o.join)
      (.branch (fun s=>s.isSome)
        (d52 φ₁ d .e)
        .halt)
def tp [Fintype Γ₀] (φ₁ φ₂ : Γ₀ → Option Γ₁) (d:Option Γ₁):FinTM2 where
  K:=TPK
  k₀ := .inp
  k₁ := .out
  Γ := TPΓ Γ₀ Γ₁
  Λ := TPL
  main := .a
  σ := Option Γ₀
  initialState:=none
  Γk₀Fin:=inferInstanceAs (Fintype Γ₀)
  m:=tpProg φ₁ φ₂ d
def st5 (l:List Γ₀) (a b c:List (Option Γ₀)) (u:List Γ₁):∀ k,List (TPΓ Γ₀ Γ₁ k)
  | .inp=>l
  | .t1=>a
  | .t2=>b
  | .t3=>c
  | .out=>u
theorem d54 (l l':List Γ₀) (a b c:List (Option Γ₀)) (u:List Γ₁) :
    Function.update (st5 l a b c u) .inp l'=st5 l' a b c u:=by
  funext k;cases k <;> simp [st5]
theorem d31 (l:List Γ₀) (a a' b c:List (Option Γ₀)) (u:List Γ₁) :
    Function.update (st5 l a b c u) .t1 a'=st5 l a' b c u:=by
  funext k;cases k <;> simp [st5]
theorem d30 (l:List Γ₀) (a b b' c:List (Option Γ₀)) (u:List Γ₁) :
    Function.update (st5 l a b c u) .t2 b'=st5 l a b' c u:=by
  funext k;cases k <;> simp [st5]
theorem d29 (l:List Γ₀) (a b c c':List (Option Γ₀)) (u:List Γ₁) :
    Function.update (st5 l a b c u) .t3 c'=st5 l a b c' u:=by
  funext k;cases k <;> simp [st5]
theorem d53 (l:List Γ₀) (a b c:List (Option Γ₀)) (u u':List Γ₁) :
    Function.update (st5 l a b c u) .out u'=st5 l a b c u':=by
  funext k;cases k <;> simp [st5]
theorem d106 (l:List Γ₀) :
    (st5 l [] [] [] []:∀ k,List (TPΓ Γ₀ Γ₁ k)) =
      Function.update (fun _=>[]:∀ k,List (TPΓ Γ₀ Γ₁ k)) .inp l:=by
  funext k;cases k <;> simp [st5]
theorem d151 (u:List Γ₁) :
    (st5 [] [] [] [] u:∀ k,List (TPΓ Γ₀ Γ₁ k)) =
      Function.update (fun _=>[]:∀ k,List (TPΓ Γ₀ Γ₁ k)) .out u:=by
  funext k;cases k <;> simp [st5]
abbrev TPCfg (Γ₀ Γ₁:Type):Type:=TM2.Cfg (TPΓ Γ₀ Γ₁) TPL (Option Γ₀)
variable (φ₁ φ₂ : Γ₀ → Option Γ₁) (d:Option Γ₁)
theorem d127 (s:Option Γ₀) (x : Γ₀) (l:List Γ₀) (a b c:List (Option Γ₀))
    (u:List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .a,s,st5 (x :: l) a b c u⟩:TPCfg Γ₀ Γ₁) =
      some ⟨some .a,some x,st5 l (some x :: a) b c u⟩:=by
  simp [TM2.step,tpProg,TM2.stepAux,st5,d54,d31]
theorem d150 (s:Option Γ₀) (a b c:List (Option Γ₀)) (u:List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .a,s,st5 [] a b c u⟩:TPCfg Γ₀ Γ₁) =
      some ⟨some .b,none,st5 [] a b c u⟩:=by
  simp [TM2.step,tpProg,TM2.stepAux,st5,d54]
theorem d126 (hd:d=none → ∀ x,φ₂ x=none) (s:Option Γ₀) (x : Γ₀)
    (a b c:List (Option Γ₀)) (u:List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .b,s,st5 [] (some x :: a) b c u⟩:TPCfg Γ₀ Γ₁) =
      some ⟨some .b,some x,st5 [] a (some x :: b) c ((φ₂ x).toList++u)⟩:=by
  cases hφ : φ₂ x with
  | none =>
    cases d <;>
      simp [TM2.step,tpProg,d52,TM2.stepAux,st5,d31,d30,hφ]
  | some y =>
    cases d with
    | none=>rw [hd rfl x] at hφ;exact absurd hφ (by simp)
    | some dd =>
      simp [TM2.step,tpProg,d52,TM2.stepAux,st5,d31,d30,
        d53,hφ]
theorem d149 (s:Option Γ₀) (b c:List (Option Γ₀)) (u:List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .b,s,st5 [] [] b c u⟩:TPCfg Γ₀ Γ₁) =
      some ⟨some .c,none,st5 [] [] b c u⟩:=by
  simp [TM2.step,tpProg,TM2.stepAux,st5,d31]
theorem d125 (s:Option Γ₀) (x : Γ₀) (b c:List (Option Γ₀)) (u:List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .c,s,st5 [] [] (some x :: b) c u⟩:TPCfg Γ₀ Γ₁) =
      some ⟨some .c,some x,st5 [] [] b (some x :: c) u⟩:=by
  simp [TM2.step,tpProg,TM2.stepAux,st5,d30,d29]
theorem d148 (s:Option Γ₀) (c:List (Option Γ₀)) (u:List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .c,s,st5 [] [] [] c u⟩:TPCfg Γ₀ Γ₁) =
      some ⟨some .e,none,st5 [] [] [] c u⟩:=by
  simp [TM2.step,tpProg,TM2.stepAux,st5,d30]
theorem d124 (hd:d=none → ∀ x,φ₁ x=none) (s:Option Γ₀) (x : Γ₀)
    (c:List (Option Γ₀)) (u:List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .e,s,st5 [] [] [] (some x :: c) u⟩:TPCfg Γ₀ Γ₁) =
      some ⟨some .e,some x,st5 [] [] [] c ((φ₁ x).toList++u)⟩:=by
  cases hφ : φ₁ x with
  | none =>
    cases d <;>
      simp [TM2.step,tpProg,d52,TM2.stepAux,st5,d29,hφ]
  | some y =>
    cases d with
    | none=>rw [hd rfl x] at hφ;exact absurd hφ (by simp)
    | some dd =>
      simp [TM2.step,tpProg,d52,TM2.stepAux,st5,d29,d53,hφ]
theorem d147 (s:Option Γ₀) (u:List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .e,s,st5 [] [] [] [] u⟩:TPCfg Γ₀ Γ₁) =
      some ⟨none,none,st5 [] [] [] [] u⟩:=by
  simp [TM2.step,tpProg,TM2.stepAux,st5,d29]
theorem d146 (b c:List (Option Γ₀)) (u:List Γ₁) :
    ∀ (l:List Γ₀) (a:List (Option Γ₀)) (s:Option Γ₀),
      (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length+1]
          (some (⟨some .a,s,st5 l a b c u⟩:TPCfg Γ₀ Γ₁)) =
        some ⟨some .b,none,st5 [] (l.reverse.map some++a) b c u⟩:=by
  intro l
  induction l with
  | nil=>intro a s;exact d150 φ₁ φ₂ d s a b c u
  | cons x l ih =>
    intro a s
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:flip bind (TM2.step (tpProg φ₁ φ₂ d))
        (some (⟨some .a,s,st5 (x :: l) a b c u⟩:TPCfg Γ₀ Γ₁)) =
        some ⟨some .a,some x,st5 l (some x :: a) b c u⟩:=d127 φ₁ φ₂ d s x l a b c u
    rw [e,ih]
    simp
theorem d145 (hd:d=none → ∀ x,φ₂ x=none) (c:List (Option Γ₀)) :
    ∀ (t:List Γ₀) (b:List (Option Γ₀)) (u:List Γ₁) (s:Option Γ₀),
      (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[t.length+1]
          (some (⟨some .b,s,st5 [] (t.map some) b c u⟩:TPCfg Γ₀ Γ₁)) =
        some ⟨some .c,none,
          st5 [] [] (t.reverse.map some++b) c ((t.filterMap φ₂).reverse++u)⟩:=by
  intro t
  induction t with
  | nil=>intro b u s;exact d149 φ₁ φ₂ d s b c u
  | cons x t ih =>
    intro b u s
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:flip bind (TM2.step (tpProg φ₁ φ₂ d))
        (some (⟨some .b,s,st5 [] ((x :: t).map some) b c u⟩:TPCfg Γ₀ Γ₁)) =
        some ⟨some .b,some x,st5 [] (t.map some) (some x :: b) c ((φ₂ x).toList++u)⟩ :=
      d126 φ₁ φ₂ d hd s x (t.map some) b c u
    rw [e,ih]
    cases hφ : φ₂ x <;> simp [hφ]
theorem d144 (u:List Γ₁) :
    ∀ (t:List Γ₀) (c:List (Option Γ₀)) (s:Option Γ₀),
      (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[t.length+1]
          (some (⟨some .c,s,st5 [] [] (t.map some) c u⟩:TPCfg Γ₀ Γ₁)) =
        some ⟨some .e,none,st5 [] [] [] (t.reverse.map some++c) u⟩:=by
  intro t
  induction t with
  | nil=>intro c s;exact d148 φ₁ φ₂ d s c u
  | cons x t ih =>
    intro c s
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:flip bind (TM2.step (tpProg φ₁ φ₂ d))
        (some (⟨some .c,s,st5 [] [] ((x :: t).map some) c u⟩:TPCfg Γ₀ Γ₁)) =
        some ⟨some .c,some x,st5 [] [] (t.map some) (some x :: c) u⟩ :=
      d125 φ₁ φ₂ d s x (t.map some) c u
    rw [e,ih]
    simp
theorem d143 (hd:d=none → ∀ x,φ₁ x=none) :
    ∀ (t:List Γ₀) (u:List Γ₁) (s:Option Γ₀),
      (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[t.length+1]
          (some (⟨some .e,s,st5 [] [] [] (t.map some) u⟩:TPCfg Γ₀ Γ₁)) =
        some ⟨none,none,st5 [] [] [] [] ((t.filterMap φ₁).reverse++u)⟩:=by
  intro t
  induction t with
  | nil=>intro u s;exact d147 φ₁ φ₂ d s u
  | cons x t ih =>
    intro u s
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:flip bind (TM2.step (tpProg φ₁ φ₂ d))
        (some (⟨some .e,s,st5 [] [] [] ((x :: t).map some) u⟩:TPCfg Γ₀ Γ₁)) =
        some ⟨some .e,some x,st5 [] [] [] (t.map some) ((φ₁ x).toList++u)⟩ :=
      d124 φ₁ φ₂ d hd s x (t.map some) u
    rw [e,ih]
    cases hφ : φ₁ x <;> simp [hφ]
theorem tp_run [Fintype Γ₀] (hd₁:d=none → ∀ x,φ₁ x=none)
    (hd₂:d=none → ∀ x,φ₂ x=none) (l:List Γ₀) :
    (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length+1+(l.length+1)+(l.length+1) +
        (l.length+1)]
        (some (initList (tp φ₁ φ₂ d) l)) =
      some (haltList (tp φ₁ φ₂ d) (l.filterMap φ₁++l.filterMap φ₂)):=by
  refine (congrArg (fun c=>(flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length+1 +
    (l.length+1)+(l.length+1)+(l.length+1)]
    (some c)) (d4 (tp φ₁ φ₂ d) l)).trans
    (Eq.trans ?_ (congrArg some
      (d5 (tp φ₁ φ₂ d) (l.filterMap φ₁++l.filterMap φ₂))).symm)
  show (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length+1+(l.length+1)+(l.length+1) +
      (l.length+1)]
    (some (⟨some .a,none,Function.update (fun _=>[]) .inp l⟩:TPCfg Γ₀ Γ₁)) =
    some (⟨none,none,Function.update (fun _=>[]) .out
      (l.filterMap φ₁++l.filterMap φ₂)⟩:TPCfg Γ₀ Γ₁)
  have hA:(flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length+1]
      (some (⟨some .a,none,st5 l [] [] [] []⟩:TPCfg Γ₀ Γ₁)) =
      some ⟨some .b,none,st5 [] (l.reverse.map some) [] [] []⟩:=by
    simpa using d146 φ₁ φ₂ d [] [] [] l [] none
  have hB:(flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length+1]
      (some (⟨some .b,none,st5 [] (l.reverse.map some) [] [] []⟩:TPCfg Γ₀ Γ₁)) =
      some ⟨some .c,none,st5 [] [] (l.map some) [] (l.filterMap φ₂)⟩:=by
    have:=d145 φ₁ φ₂ d hd₂ [] l.reverse [] [] none
    rw [List.length_reverse] at this
    simpa [List.filterMap_reverse] using this
  have hC:(flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length+1]
      (some (⟨some .c,none,st5 [] [] (l.map some) [] (l.filterMap φ₂)⟩:TPCfg Γ₀ Γ₁)) =
      some ⟨some .e,none,st5 [] [] [] (l.reverse.map some) (l.filterMap φ₂)⟩:=by
    simpa using d144 φ₁ φ₂ d (l.filterMap φ₂) l [] none
  have hE:(flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length+1]
      (some (⟨some .e,none,st5 [] [] [] (l.reverse.map some) (l.filterMap φ₂)⟩ :
        TPCfg Γ₀ Γ₁)) =
      some ⟨none,none,st5 [] [] [] [] (l.filterMap φ₁++l.filterMap φ₂)⟩:=by
    have:=d143 φ₁ φ₂ d hd₁ l.reverse (l.filterMap φ₂) none
    rw [List.length_reverse] at this
    simpa [List.filterMap_reverse] using this
  rw [Function.iterate_add_apply,Function.iterate_add_apply,Function.iterate_add_apply,
    ← d106,hA,hB,hC,hE,d151]
theorem d10 {α β αΓ βΓ : Type} [Fintype αΓ] (ea : α → List αΓ)
    (eb : β → List βΓ) (f : α → β) (φ₁ φ₂ : αΓ → Option βΓ)
    (h:∀ a,eb (f a)=(ea a).filterMap φ₁++(ea a).filterMap φ₂) :
    Nonempty (Turing.TM2ComputableInPolyTime ea eb f):=by
  classical
  let d:Option βΓ := if h:Nonempty βΓ then some (Classical.choice h) else none
  have hd:∀ φ : αΓ → Option βΓ,d=none → ∀ x,φ x=none:=by
    intro φ hdn x
    by_cases hn:Nonempty βΓ
    · simp [d,hn] at hdn
    · cases hφ : φ x with
      | none=>rfl
      | some y=>exact absurd ⟨y⟩ hn
  exact ⟨{
    tm:=tp φ₁ φ₂ d
    inputAlphabet:=Equiv.refl _
    outputAlphabet:=Equiv.refl _
    time:=Polynomial.C 4 * Polynomial.X+Polynomial.C 4
    outputsFun:=fun a =>
      { steps:=(ea a).length+1+((ea a).length+1)+((ea a).length+1) +
          ((ea a).length+1)
        evals_in_steps:=by
          have hm:∀ (γ : Type) (l:List γ),List.map (Equiv.refl γ).invFun l=l :=
            fun γ l=>by simp
          have:=tp_run φ₁ φ₂ d (hd φ₁) (hd φ₂) (ea a)
          exact (congrArg (fun l=>(flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[(ea a).length+1 +
            ((ea a).length+1)+((ea a).length+1)+((ea a).length+1)]
            (some (initList (tp φ₁ φ₂ d) l))) (hm αΓ (ea a))).trans
            (this.trans (congrArg (fun l=>some (haltList (tp φ₁ φ₂ d) l))
              ((h a).symm.trans (hm βΓ (eb (f a))).symm)))
        steps_le_m:=by
          simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
            Polynomial.eval_X]
          omega } }⟩
end Lib.Machines
end
section
namespace Lib.Machines
open Turing
inductive FX
  | I | W | T | O
  deriving DecidableEq
instance:Fintype FX :=
  Fintype.ofList [FX.I,FX.W,FX.T,FX.O] (fun x=>by cases x <;> simp)
inductive FL
  | l1 | l2 | l3 | l4 | l5
  deriving DecidableEq
instance:Fintype FL :=
  Fintype.ofList [FL.l1,FL.l2,FL.l3,FL.l4,FL.l5] (fun x=>by cases x <;> simp)
variable (M:FinTM2)
abbrev FstΓ : M.K ⊕ FX → Type
  | Sum.inl k=>M.Γ k
  | Sum.inr FX.I=>Bool ⊕ Bool
  | Sum.inr FX.W=>Bool
  | Sum.inr FX.T=>Bool
  | Sum.inr FX.O=>Bool ⊕ Bool
abbrev FstΛ : Type:=M.Λ ⊕ FL
abbrev Fstσ : Type:=M.σ × Option (Bool ⊕ Bool)
def bit:Option (Bool ⊕ Bool) → Bool
  | none=>false
  | some (Sum.inl b)=>b
  | some (Sum.inr b)=>b
def isFst:Option (Bool ⊕ Bool) → Bool
  | some (Sum.inl _)=>true
  | _=>false
variable {M}
def trF:TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (FstΓ M) (FstΛ M) (Fstσ M)
  | .push k f q => .push (Sum.inl k) (fun s=>f s.1) (trF q)
  | .peek k f q => .peek (Sum.inl k) (fun s o=>(f s.1 o,s.2)) (trF q)
  | .pop k f q => .pop (Sum.inl k) (fun s o=>(f s.1 o,s.2)) (trF q)
  | .load a q => .load (fun s=>(a s.1,s.2)) (trF q)
  | .branch f q₁ q₂ => .branch (fun s=>f s.1) (trF q₁) (trF q₂)
  | .goto f => .goto (fun s=>Sum.inl (f s.1))
  | .halt => .goto (fun _=>Sum.inr FL.l3)
variable (M)
def d0 (e₀:Bool → M.Γ M.k₀) (e₁:M.Γ M.k₁ → Bool) :
    FstΛ M → TM2.Stmt (FstΓ M) (FstΛ M) (Fstσ M)
  | Sum.inl l=>trF (M.m l)
  | Sum.inr FL.l1 =>
    .pop (Sum.inr FX.I) (fun s o=>(s.1,o))
      (.branch (fun s=>s.2.isSome)
        (.branch (fun s=>isFst s.2)
          (.push (Sum.inr FX.T) (fun s=>bit s.2) (.goto fun _=>Sum.inr FL.l1))
          (.push (Sum.inr FX.W) (fun s=>bit s.2) (.goto fun _=>Sum.inr FL.l1)))
        (.goto fun _=>Sum.inr FL.l2))
  | Sum.inr FL.l2 =>
    .pop (Sum.inr FX.T) (fun s o=>(s.1,o.map Sum.inl))
      (.branch (fun s=>s.2.isSome)
        (.push (Sum.inl M.k₀) (fun s=>e₀ (bit s.2)) (.goto fun _=>Sum.inr FL.l2))
        (.goto fun _=>Sum.inl M.main))
  | Sum.inr FL.l3 =>
    .pop (Sum.inr FX.W) (fun s o=>(s.1,o.map Sum.inl))
      (.branch (fun s=>s.2.isSome)
        (.push (Sum.inr FX.O) (fun s=>Sum.inr (bit s.2)) (.goto fun _=>Sum.inr FL.l3))
        (.goto fun _=>Sum.inr FL.l4))
  | Sum.inr FL.l4 =>
    .pop (Sum.inl M.k₁) (fun s o=>(s.1,o.map fun y=>Sum.inl (e₁ y)))
      (.branch (fun s=>s.2.isSome)
        (.push (Sum.inr FX.T) (fun s=>bit s.2) (.goto fun _=>Sum.inr FL.l4))
        (.goto fun _=>Sum.inr FL.l5))
  | Sum.inr FL.l5 =>
    .pop (Sum.inr FX.T) (fun s o=>(s.1,o.map Sum.inl))
      (.branch (fun s=>s.2.isSome)
        (.push (Sum.inr FX.O) (fun s=>Sum.inl (bit s.2)) (.goto fun _=>Sum.inr FL.l5))
        .halt)
def firstM (e₀:Bool → M.Γ M.k₀) (e₁:M.Γ M.k₁ → Bool):FinTM2 :=
  haveI:=M.kFin
  haveI:=M.ΛFin
  haveI:=M.σFin
  { K:=M.K ⊕ FX
    k₀:=Sum.inr FX.I
    k₁:=Sum.inr FX.O
    Γ := FstΓ M
    Λ := FstΛ M
    main:=Sum.inr FL.l1
    σ := Fstσ M
    initialState:=(M.initialState,none)
    Γk₀Fin:=inferInstanceAs (Fintype (Bool ⊕ Bool))
    m:=d0 M e₀ e₁ }
variable {M}
def fstk (S:∀ k,List (M.Γ k)) (i:List (Bool ⊕ Bool)) (w t:List Bool)
    (o:List (Bool ⊕ Bool)):∀ k,List (FstΓ M k)
  | Sum.inl k=>S k
  | Sum.inr FX.I=>i
  | Sum.inr FX.W=>w
  | Sum.inr FX.T=>t
  | Sum.inr FX.O=>o
section fstk
variable (S:∀ k,List (M.Γ k)) (i:List (Bool ⊕ Bool)) (w t:List Bool)
  (o:List (Bool ⊕ Bool))
theorem d23 (k:M.K) (x:List (M.Γ k)) :
    Function.update (fstk S i w t o) (Sum.inl k) x=fstk (Function.update S k x) i w t o:=by
  funext j
  rcases j with j | j
  · by_cases h:j=k
    · subst h
      rw [Function.update_self]
      show x=Function.update S j x j
      rw [Function.update_self]
    · rw [Function.update_of_ne (by simpa using h)]
      show S j=Function.update S k x j
      rw [Function.update_of_ne h]
  · rw [Function.update_of_ne (by simp)];cases j <;> rfl
theorem d33 (i':List (Bool ⊕ Bool)) :
    Function.update (fstk S i w t o) (Sum.inr FX.I) i'=fstk S i' w t o:=by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_self];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
theorem d45 (w':List Bool) :
    Function.update (fstk S i w t o) (Sum.inr FX.W) w'=fstk S i w' t o:=by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_self];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
theorem d18 (t':List Bool) :
    Function.update (fstk S i w t o) (Sum.inr FX.T) t'=fstk S i w t' o:=by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_self];rfl
  · rw [Function.update_of_ne (by simp)];rfl
theorem d46 (o':List (Bool ⊕ Bool)) :
    Function.update (fstk S i w t o) (Sum.inr FX.O) o'=fstk S i w t o':=by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_self];rfl
end fstk
abbrev FCfg1 (M:FinTM2):Type:=TM2.Cfg (FstΓ M) (FstΛ M) (Fstσ M)
def embF (b:Option (Bool ⊕ Bool)) (i:List (Bool ⊕ Bool)) (w t:List Bool)
    (o:List (Bool ⊕ Bool)) (c:TM2.Cfg M.Γ M.Λ M.σ):FCfg1 M :=
  ⟨some (c.l.elim (Sum.inr FL.l3) Sum.inl),(c.var,b),fstk c.stk i w t o⟩
theorem simF (b:Option (Bool ⊕ Bool)) (i:List (Bool ⊕ Bool)) (w t:List Bool)
    (o:List (Bool ⊕ Bool)) (q:TM2.Stmt M.Γ M.Λ M.σ) (v:M.σ) (S:∀ k,List (M.Γ k)) :
    TM2.stepAux (trF q) ((v,b):Fstσ M) (fstk S i w t o) =
      embF b i w t o (TM2.stepAux q v S):=by
  induction q generalizing v S with
  | push k f q ih =>
    have:=ih v (Function.update S k (f v :: S k))
    rw [← d23] at this
    exact this
  | peek k f q ih=>exact ih _ _
  | pop k f q ih =>
    have:=ih (f v (S k).head?) (Function.update S k (S k).tail)
    rw [← d23] at this
    exact this
  | load a q ih=>exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [trF,TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f=>rfl
  | halt=>rfl
theorem stepF (e₀:Bool → M.Γ M.k₀) (e₁:M.Γ M.k₁ → Bool) (b:Option (Bool ⊕ Bool))
    (i:List (Bool ⊕ Bool)) (w t:List Bool) (o:List (Bool ⊕ Bool))
    (c c':TM2.Cfg M.Γ M.Λ M.σ) (h:TM2.step M.m c=some c') :
    TM2.step (d0 M e₀ e₁) (embF b i w t o c)=some (embF b i w t o c'):=by
  obtain ⟨l,v,S⟩:=c
  cases l with
  | none=>simp [TM2.step] at h
  | some l =>
    simp only [TM2.step,Option.some.injEq] at h
    subst h
    exact congrArg some (simF b i w t o (M.m l) v S)
end Lib.Machines
end
section
namespace Lib.Machines
open Turing
theorem d6 {σ : Type} (f : σ → Option σ) {a b:ℕ} {x y z : σ}
    (h₁:(flip bind f)^[a] (some x)=some y) (h₂:(flip bind f)^[b] (some y)=some z) :
    (flip bind f)^[b+a] (some x)=some z:=by
  rw [Function.iterate_add_apply,h₁,h₂]
variable {M:FinTM2} (e₀:Bool → M.Γ M.k₀) (e₁:M.Γ M.k₁ → Bool)
section fstk
variable (S:∀ k,List (M.Γ k)) (i:List (Bool ⊕ Bool)) (w t:List Bool)
  (o:List (Bool ⊕ Bool))
@[simp] theorem fstk_M (k:M.K):fstk S i w t o (Sum.inl k)=S k:=rfl
@[simp] theorem fstk_I:fstk S i w t o (Sum.inr FX.I)=i:=rfl
@[simp] theorem fstk_W:fstk S i w t o (Sum.inr FX.W)=w:=rfl
@[simp] theorem fstk_T:fstk S i w t o (Sum.inr FX.T)=t:=rfl
@[simp] theorem fstk_O:fstk S i w t o (Sum.inr FX.O)=o:=rfl
end fstk
variable (v:M.σ) (S:∀ k,List (M.Γ k)) (w:List Bool) (o:List (Bool ⊕ Bool))
theorem f1_inl (b:Option (Bool ⊕ Bool)) (a:Bool) (i:List (Bool ⊕ Bool)) (t:List Bool) :
    TM2.step (d0 M e₀ e₁)
        (⟨some (Sum.inr FL.l1),(v,b),fstk S (Sum.inl a :: i) w t o⟩:FCfg1 M) =
      some ⟨some (Sum.inr FL.l1),(v,some (Sum.inl a)),fstk S i w (a :: t) o⟩:=by
  simp [TM2.step,d0,TM2.stepAux,d33,d18,isFst,bit]
theorem f1_inr (b:Option (Bool ⊕ Bool)) (a:Bool) (i:List (Bool ⊕ Bool)) (t:List Bool) :
    TM2.step (d0 M e₀ e₁)
        (⟨some (Sum.inr FL.l1),(v,b),fstk S (Sum.inr a :: i) w t o⟩:FCfg1 M) =
      some ⟨some (Sum.inr FL.l1),(v,some (Sum.inr a)),fstk S i (a :: w) t o⟩:=by
  simp [TM2.step,d0,TM2.stepAux,d33,d45,isFst,bit]
theorem f1_nil (b:Option (Bool ⊕ Bool)) (t:List Bool) :
    TM2.step (d0 M e₀ e₁)
        (⟨some (Sum.inr FL.l1),(v,b),fstk S [] w t o⟩:FCfg1 M) =
      some ⟨some (Sum.inr FL.l2),(v,none),fstk S [] w t o⟩:=by
  simp [TM2.step,d0,TM2.stepAux,d33]
theorem loop1:∀ (i:List (Bool ⊕ Bool)) (w t:List Bool) (b:Option (Bool ⊕ Bool)),
    (flip bind (TM2.step (d0 M e₀ e₁)))^[i.length+1]
        (some (⟨some (Sum.inr FL.l1),(v,b),fstk S i w t o⟩:FCfg1 M)) =
      some ⟨some (Sum.inr FL.l2),(v,none),
        fstk S [] ((i.filterMap Sum.getRight?).reverse++w)
          ((i.filterMap Sum.getLeft?).reverse++t) o⟩:=by
  intro i
  induction i with
  | nil=>intro w t b;exact f1_nil e₀ e₁ v S w o b t
  | cons x i ih =>
    intro w t b
    rw [List.length_cons,Function.iterate_succ_apply]
    cases x with
    | inl a =>
      have e:flip bind (TM2.step (d0 M e₀ e₁))
          (some (⟨some (Sum.inr FL.l1),(v,b),fstk S (Sum.inl a :: i) w t o⟩:FCfg1 M)) =
          some ⟨some (Sum.inr FL.l1),(v,some (Sum.inl a)),fstk S i w (a :: t) o⟩ :=
        f1_inl e₀ e₁ v S w o b a i t
      rw [e,ih];simp [List.filterMap_cons]
    | inr a =>
      have e:flip bind (TM2.step (d0 M e₀ e₁))
          (some (⟨some (Sum.inr FL.l1),(v,b),fstk S (Sum.inr a :: i) w t o⟩:FCfg1 M)) =
          some ⟨some (Sum.inr FL.l1),(v,some (Sum.inr a)),fstk S i (a :: w) t o⟩ :=
        f1_inr e₀ e₁ v S w o b a i t
      rw [e,ih];simp [List.filterMap_cons]
theorem d168 (b:Option (Bool ⊕ Bool)) (a:Bool) (t:List Bool) :
    TM2.step (d0 M e₀ e₁)
        (⟨some (Sum.inr FL.l2),(v,b),fstk S [] w (a :: t) o⟩:FCfg1 M) =
      some ⟨some (Sum.inr FL.l2),(v,some (Sum.inl a)),
        fstk (Function.update S M.k₀ (e₀ a :: S M.k₀)) [] w t o⟩:=by
  simp [TM2.step,d0,TM2.stepAux,d18,d23,bit]
theorem f2_nil (b:Option (Bool ⊕ Bool)) :
    TM2.step (d0 M e₀ e₁)
        (⟨some (Sum.inr FL.l2),(v,b),fstk S [] w [] o⟩:FCfg1 M) =
      some ⟨some (Sum.inl M.main),(v,none),fstk S [] w [] o⟩:=by
  simp [TM2.step,d0,TM2.stepAux,d18]
theorem loop2:∀ (t:List Bool) (S:∀ k,List (M.Γ k)) (b:Option (Bool ⊕ Bool)),
    (flip bind (TM2.step (d0 M e₀ e₁)))^[t.length+1]
        (some (⟨some (Sum.inr FL.l2),(v,b),fstk S [] w t o⟩:FCfg1 M)) =
      some ⟨some (Sum.inl M.main),(v,none),
        fstk (Function.update S M.k₀ (t.reverse.map e₀++S M.k₀)) [] w [] o⟩:=by
  intro t
  induction t with
  | nil =>
    intro S b
    have:Function.update S M.k₀ (([]:List Bool).reverse.map e₀++S M.k₀)=S:=by simp
    rw [this]
    exact f2_nil e₀ e₁ v S w o b
  | cons a t ih =>
    intro S b
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:flip bind (TM2.step (d0 M e₀ e₁))
        (some (⟨some (Sum.inr FL.l2),(v,b),fstk S [] w (a :: t) o⟩:FCfg1 M)) =
        some ⟨some (Sum.inr FL.l2),(v,some (Sum.inl a)),
          fstk (Function.update S M.k₀ (e₀ a :: S M.k₀)) [] w t o⟩:=d168 e₀ e₁ v S w o b a t
    rw [e,ih];simp
theorem d167 (b:Option (Bool ⊕ Bool)) (a:Bool) (w:List Bool) :
    TM2.step (d0 M e₀ e₁)
        (⟨some (Sum.inr FL.l3),(v,b),fstk S [] (a :: w) [] o⟩:FCfg1 M) =
      some ⟨some (Sum.inr FL.l3),(v,some (Sum.inl a)),fstk S [] w [] (Sum.inr a :: o)⟩:=by
  simp [TM2.step,d0,TM2.stepAux,d45,d46,bit]
theorem f3_nil (b:Option (Bool ⊕ Bool)) :
    TM2.step (d0 M e₀ e₁)
        (⟨some (Sum.inr FL.l3),(v,b),fstk S [] [] [] o⟩:FCfg1 M) =
      some ⟨some (Sum.inr FL.l4),(v,none),fstk S [] [] [] o⟩:=by
  simp [TM2.step,d0,TM2.stepAux,d45]
theorem loop3:∀ (w:List Bool) (o:List (Bool ⊕ Bool)) (b:Option (Bool ⊕ Bool)),
    (flip bind (TM2.step (d0 M e₀ e₁)))^[w.length+1]
        (some (⟨some (Sum.inr FL.l3),(v,b),fstk S [] w [] o⟩:FCfg1 M)) =
      some ⟨some (Sum.inr FL.l4),(v,none),fstk S [] [] [] (w.reverse.map Sum.inr++o)⟩:=by
  intro w
  induction w with
  | nil=>intro o b;exact f3_nil e₀ e₁ v S o b
  | cons a w ih =>
    intro o b
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:flip bind (TM2.step (d0 M e₀ e₁))
        (some (⟨some (Sum.inr FL.l3),(v,b),fstk S [] (a :: w) [] o⟩:FCfg1 M)) =
        some ⟨some (Sum.inr FL.l3),(v,some (Sum.inl a)),fstk S [] w [] (Sum.inr a :: o)⟩ :=
      d167 e₀ e₁ v S o b a w
    rw [e,ih];simp
theorem d166 (b:Option (Bool ⊕ Bool)) (y:M.Γ M.k₁) (m:List (M.Γ M.k₁)) (t:List Bool) :
    TM2.step (d0 M e₀ e₁)
        (⟨some (Sum.inr FL.l4),(v,b),fstk (Function.update S M.k₁ (y :: m)) [] [] t o⟩ :
          FCfg1 M) =
      some ⟨some (Sum.inr FL.l4),(v,some (Sum.inl (e₁ y))),
        fstk (Function.update S M.k₁ m) [] [] (e₁ y :: t) o⟩:=by
  simp [TM2.step,d0,TM2.stepAux,d18,d23,bit]
theorem f4_nil (b:Option (Bool ⊕ Bool)) (t:List Bool) :
    TM2.step (d0 M e₀ e₁)
        (⟨some (Sum.inr FL.l4),(v,b),fstk (Function.update S M.k₁ []) [] [] t o⟩:FCfg1 M) =
      some ⟨some (Sum.inr FL.l5),(v,none),fstk (Function.update S M.k₁ []) [] [] t o⟩:=by
  simp [TM2.step,d0,TM2.stepAux,d23]
theorem loop4:∀ (m:List (M.Γ M.k₁)) (t:List Bool) (b:Option (Bool ⊕ Bool)),
    (flip bind (TM2.step (d0 M e₀ e₁)))^[m.length+1]
        (some (⟨some (Sum.inr FL.l4),(v,b),fstk (Function.update S M.k₁ m) [] [] t o⟩ :
          FCfg1 M)) =
      some ⟨some (Sum.inr FL.l5),(v,none),
        fstk (Function.update S M.k₁ []) [] [] (m.reverse.map e₁++t) o⟩:=by
  intro m
  induction m with
  | nil=>intro t b;exact f4_nil e₀ e₁ v S o b t
  | cons y m ih =>
    intro t b
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:flip bind (TM2.step (d0 M e₀ e₁))
        (some (⟨some (Sum.inr FL.l4),(v,b),fstk (Function.update S M.k₁ (y :: m)) [] [] t o⟩ :
          FCfg1 M)) =
        some ⟨some (Sum.inr FL.l4),(v,some (Sum.inl (e₁ y))),
          fstk (Function.update S M.k₁ m) [] [] (e₁ y :: t) o⟩:=d166 e₀ e₁ v S o b y m t
    rw [e,ih];simp
theorem d165 (b:Option (Bool ⊕ Bool)) (a:Bool) (t:List Bool) :
    TM2.step (d0 M e₀ e₁)
        (⟨some (Sum.inr FL.l5),(v,b),fstk S [] [] (a :: t) o⟩:FCfg1 M) =
      some ⟨some (Sum.inr FL.l5),(v,some (Sum.inl a)),fstk S [] [] t (Sum.inl a :: o)⟩:=by
  simp [TM2.step,d0,TM2.stepAux,d18,d46,bit]
theorem f5_nil (b:Option (Bool ⊕ Bool)) :
    TM2.step (d0 M e₀ e₁)
        (⟨some (Sum.inr FL.l5),(v,b),fstk S [] [] [] o⟩:FCfg1 M) =
      some ⟨none,(v,none),fstk S [] [] [] o⟩:=by
  simp [TM2.step,d0,TM2.stepAux,d18]
theorem loop5:∀ (t:List Bool) (o:List (Bool ⊕ Bool)) (b:Option (Bool ⊕ Bool)),
    (flip bind (TM2.step (d0 M e₀ e₁)))^[t.length+1]
        (some (⟨some (Sum.inr FL.l5),(v,b),fstk S [] [] t o⟩:FCfg1 M)) =
      some ⟨none,(v,none),fstk S [] [] [] (t.reverse.map Sum.inl++o)⟩:=by
  intro t
  induction t with
  | nil=>intro o b;exact f5_nil e₀ e₁ v S o b
  | cons a t ih =>
    intro o b
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:flip bind (TM2.step (d0 M e₀ e₁))
        (some (⟨some (Sum.inr FL.l5),(v,b),fstk S [] [] (a :: t) o⟩:FCfg1 M)) =
        some ⟨some (Sum.inr FL.l5),(v,some (Sum.inl a)),fstk S [] [] t (Sum.inl a :: o)⟩ :=
      d165 e₀ e₁ v S o b a t
    rw [e,ih];simp
end Lib.Machines
end
section
namespace Lib.Machines
open Turing PEqualNP.Library
variable {M:FinTM2} (e₀:Bool → M.Γ M.k₀) (e₁:M.Γ M.k₁ → Bool)
theorem d97:(fstk (fun _=>[]) [] [] [] []:∀ k,List (FstΓ M k))=fun _=>[]:=by
  funext j;rcases j with j | (_ | _ | _ | _) <;> rfl
theorem d96 (i:List (Bool ⊕ Bool)) :
    (fstk (fun _=>[]) i [] [] []:∀ k,List (FstΓ M k)) =
      Function.update (fun _=>[]:∀ k,List (FstΓ M k)) (Sum.inr FX.I) i :=
  (d33 (fun _=>[]) [] [] [] [] i).symm.trans (by rw [d97])
theorem d95 (o:List (Bool ⊕ Bool)) :
    (fstk (fun _=>[]) [] [] [] o:∀ k,List (FstΓ M k)) =
      Function.update (fun _=>[]:∀ k,List (FstΓ M k)) (Sum.inr FX.O) o :=
  (d46 (fun _=>[]) [] [] [] [] o).symm.trans (by rw [d97])
theorem d110 (b:Option (Bool ⊕ Bool)) (i:List (Bool ⊕ Bool)) (w t:List Bool)
    (o:List (Bool ⊕ Bool)) (l:List (M.Γ M.k₀)) :
    embF b i w t o (initList M l) =
      (⟨some (Sum.inl M.main),(M.initialState,b),
        fstk (Function.update (fun _=>[]) M.k₀ l) i w t o⟩:FCfg1 M):=by
  rw [d4];rfl
theorem d111 (b:Option (Bool ⊕ Bool)) (i:List (Bool ⊕ Bool)) (w t:List Bool)
    (o:List (Bool ⊕ Bool)) (m:List (M.Γ M.k₁)) :
    embF b i w t o (haltList M m) =
      (⟨some (Sum.inr FL.l3),(M.initialState,b),
        fstk (Function.update (fun _=>[]) M.k₁ m) i w t o⟩:FCfg1 M):=by
  rw [d5];rfl
theorem d16 {γ δ : Type} (l:List γ) :
    l.filterMap (fun _=>(none:Option δ))=[]:=by
  induction l with
  | nil=>rfl
  | cons a l ih=>simp
theorem d26 (x w:List Bool) :
    (encodePair (x,w)).filterMap Sum.getLeft? = x:=by
  have h1:(Sum.getLeft? ∘ (Sum.inl:Bool → Bool ⊕ Bool):Bool → Option Bool)=some:=rfl
  have h2:(Sum.getLeft? ∘ (Sum.inr:Bool → Bool ⊕ Bool):Bool → Option Bool)=fun _=>none:=rfl
  simp only [encodePair,List.filterMap_append,List.filterMap_map,h1,h2,
    List.filterMap_some,d16,List.append_nil]
theorem d24 (x w:List Bool) :
    (encodePair (x,w)).filterMap Sum.getRight? = w:=by
  have h1:(Sum.getRight? ∘ (Sum.inl:Bool → Bool ⊕ Bool):Bool → Option Bool)=fun _=>none:=rfl
  have h2:(Sum.getRight? ∘ (Sum.inr:Bool → Bool ⊕ Bool):Bool → Option Bool)=some:=rfl
  simp only [encodePair,List.filterMap_append,List.filterMap_map,h1,h2,
    List.filterMap_some,d16,List.nil_append]
theorem d9 (x w:List Bool) :
    (encodePair (x,w)).length=x.length+w.length:=by
  simp [encodePair]
theorem d107 (x w0:List Bool) (m:List (M.Γ M.k₁)) (s:ℕ)
    (h:(flip bind (TM2.step M.m))^[s] (some (initList M (x.map e₀)))=some (haltList M m)) :
    ∃ n,n ≤ s+2 * x.length+2 * w0.length+2 * m.length+5 ∧
      (flip bind (TM2.step (d0 M e₀ e₁)))^[n]
          (some (initList (firstM M e₀ e₁) (encodePair (x,w0)))) =
        some (haltList (firstM M e₀ e₁) (encodePair (m.map e₁,w0))):=by
  have q1:(flip bind (TM2.step (d0 M e₀ e₁)))^[(encodePair (x,w0)).length+1]
      (some (initList (firstM M e₀ e₁) (encodePair (x,w0)))) =
      some (⟨some (Sum.inr FL.l2),(M.initialState,none),
        fstk (fun _=>[]) [] w0.reverse x.reverse []⟩:FCfg1 M):=by
    have:=loop1 e₀ e₁ M.initialState (fun _=>[]) [] (encodePair (x,w0)) [] [] none
    rw [d26,d24,List.append_nil,List.append_nil,d96] at this
    exact (congrArg (fun c=>(flip bind (TM2.step (d0 M e₀ e₁)))^[
      (encodePair (x,w0)).length+1] (some c))
      (d4 (firstM M e₀ e₁) (encodePair (x,w0)))).trans this
  have q2:(flip bind (TM2.step (d0 M e₀ e₁)))^[x.reverse.length+1]
      (some (⟨some (Sum.inr FL.l2),(M.initialState,none),
        fstk (fun _=>[]) [] w0.reverse x.reverse []⟩:FCfg1 M)) =
      some (embF none [] w0.reverse [] [] (initList M (x.map e₀))):=by
    have:=loop2 e₀ e₁ M.initialState w0.reverse [] x.reverse (fun _=>[]) none
    rw [d110]
    simpa using this
  have q3:=d59 (TM2.step M.m) (TM2.step (d0 M e₀ e₁))
    (embF none [] w0.reverse [] []) (stepF e₀ e₁ none [] w0.reverse [] []) s _ _ h
  rw [d111] at q3
  have q4:(flip bind (TM2.step (d0 M e₀ e₁)))^[w0.reverse.length+1]
      (some (⟨some (Sum.inr FL.l3),(M.initialState,none),
        fstk (Function.update (fun _=>[]) M.k₁ m) [] w0.reverse [] []⟩:FCfg1 M)) =
      some (⟨some (Sum.inr FL.l4),(M.initialState,none),
        fstk (Function.update (fun _=>[]) M.k₁ m) [] [] [] (w0.map Sum.inr)⟩:FCfg1 M):=by
    have:=loop3 e₀ e₁ M.initialState (Function.update (fun _=>[]) M.k₁ m) w0.reverse [] none
    simpa using this
  have q5:(flip bind (TM2.step (d0 M e₀ e₁)))^[m.length+1]
      (some (⟨some (Sum.inr FL.l4),(M.initialState,none),
        fstk (Function.update (fun _=>[]) M.k₁ m) [] [] [] (w0.map Sum.inr)⟩:FCfg1 M)) =
      some (⟨some (Sum.inr FL.l5),(M.initialState,none),
        fstk (fun _=>[]) [] [] (m.reverse.map e₁) (w0.map Sum.inr)⟩:FCfg1 M):=by
    have:=loop4 e₀ e₁ M.initialState (fun _=>[]) (w0.map Sum.inr) m [] none
    simpa using this
  have q6:(flip bind (TM2.step (d0 M e₀ e₁)))^[(m.reverse.map e₁).length+1]
      (some (⟨some (Sum.inr FL.l5),(M.initialState,none),
        fstk (fun _=>[]) [] [] (m.reverse.map e₁) (w0.map Sum.inr)⟩:FCfg1 M)) =
      some (haltList (firstM M e₀ e₁) (encodePair (m.map e₁,w0))):=by
    have:=loop5 e₀ e₁ M.initialState (fun _=>[]) (m.reverse.map e₁) (w0.map Sum.inr) none
    rw [d95] at this
    refine this.trans (Eq.trans ?_
      (congrArg some (d5 (firstM M e₀ e₁) (encodePair (m.map e₁,w0)))).symm)
    simp [encodePair]
    rfl
  refine ⟨_,?_,d6 _ (d6 _ (d6 _ (d6 _ (d6 _ q1 q2) q3)
    q4) q5) q6⟩
  simp only [d9,List.length_reverse,List.length_map]
  omega
theorem d61 (f:List Bool → List Bool)
    (c:TM2ComputableInPolyTime (fun x:List Bool=>x) (fun x:List Bool=>x) f) :
    Nonempty (TM2ComputableInPolyTime encodePair encodePair
      (fun p:List Bool × List Bool=>(f p.1,p.2))):=by
  let e₀:Bool → c.tm.Γ c.tm.k₀:=c.inputAlphabet.invFun
  let e₁:c.tm.Γ c.tm.k₁ → Bool:=c.outputAlphabet
  let T:Polynomial ℕ :=
    c.time+Polynomial.C 2 * (Polynomial.X+Polynomial.C (maxPush c.tm) * c.time) +
      Polynomial.C 2 * Polynomial.X+Polynomial.C 5
  have key:∀ p:List Bool × List Bool,∃ n,n ≤ T.eval (encodePair p).length ∧
      (flip bind (TM2.step (d0 c.tm e₀ e₁)))^[n]
          (some (initList (firstM c.tm e₀ e₁) (encodePair p))) =
        some (haltList (firstM c.tm e₀ e₁) (encodePair (f p.1,p.2))):=by
    rintro ⟨x,w⟩
    have hs:∃ s,s ≤ Polynomial.eval x.length c.time ∧
        (flip bind (TM2.step c.tm.m))^[s] (some (initList c.tm (x.map e₀))) =
          some (haltList c.tm (List.map c.outputAlphabet.invFun (f x))) :=
      ⟨(c.outputsFun x).steps,(c.outputsFun x).steps_le_m,(c.outputsFun x).evals_in_steps⟩
    obtain ⟨s,b1,h⟩:=hs
    obtain ⟨n,hn,hrun⟩:=d107 e₀ e₁ x w _ s h
    have hm:(List.map c.outputAlphabet.invFun (f x)).map e₁=f x:=by
      rw [List.map_map]
      conv_rhs=>rw [← List.map_id (f x)]
      exact List.map_congr_left fun y _=>c.outputAlphabet.right_inv y
    rw [hm] at hrun
    refine ⟨n,hn.trans ?_,hrun⟩
    have h':=h
    rw [d5,d4] at h'
    have hlen:=d67 c.tm c.tm.k₁ s _ _ h'
    simp only [Function.update_self,List.length_map] at hlen
    have hin:((Function.update (fun _=>[]:∀ k,List (c.tm.Γ k)) c.tm.k₀ (x.map e₀))
        c.tm.k₁).length ≤ x.length:=by
      by_cases hk:c.tm.k₁=c.tm.k₀
      · rw [hk,Function.update_self,List.length_map]
      · rw [Function.update_of_ne hk];simp
    have b2:Polynomial.eval x.length c.time ≤ Polynomial.eval (x.length+w.length) c.time :=
      d37 _ (by omega)
    have hmul:maxPush c.tm * s ≤
        maxPush c.tm * Polynomial.eval (x.length+w.length) c.time :=
      Nat.mul_le_mul_left _ (b1.trans b2)
    simp only [T,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,d9,List.length_map]
    omega
  exact ⟨{
    tm:=firstM c.tm e₀ e₁
    inputAlphabet:=Equiv.refl _
    outputAlphabet:=Equiv.refl _
    time:=T
    outputsFun:=fun p =>
      { steps:=Classical.choose (key p)
        evals_in_steps:=by
          have hm:∀ (γ : Type) (l:List γ),List.map (Equiv.refl γ).invFun l=l :=
            fun γ l=>by simp
          exact (congrArg (fun l=>(flip bind (TM2.step (d0 c.tm e₀ e₁)))^[
            Classical.choose (key p)] (some (initList (firstM c.tm e₀ e₁) l)))
            (hm _ (encodePair p))).trans ((Classical.choose_spec (key p)).2.trans
            (congrArg (fun l=>some (haltList (firstM c.tm e₀ e₁) l))
              (hm _ (encodePair (f p.1,p.2))).symm))
        steps_le_m:=(Classical.choose_spec (key p)).1 } }⟩
end Lib.Machines
end
section
namespace Lib.Machines.Iter
open Turing
inductive IX
  | I | C | T | O
  deriving DecidableEq
instance:Fintype IX :=
  Fintype.ofList [IX.I,IX.C,IX.T,IX.O] (fun x=>by cases x <;> simp)
inductive IL
  | l1 | l2 | l3 | l4 | l5 | l6
  deriving DecidableEq
instance:Fintype IL :=
  Fintype.ofList [IL.l1,IL.l2,IL.l3,IL.l4,IL.l5,IL.l6] (fun x=>by cases x <;> simp)
variable (M:FinTM2)
abbrev ItΓ : M.K ⊕ IX → Type
  | Sum.inl k=>M.Γ k
  | Sum.inr IX.I=>Bool ⊕ Bool
  | Sum.inr IX.C=>Bool
  | Sum.inr IX.T=>Bool
  | Sum.inr IX.O=>Bool
abbrev ItΛ : Type:=M.Λ ⊕ IL
abbrev Itσ : Type:=M.σ × Option (Bool ⊕ Bool)
variable {M}
def trI:TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (ItΓ M) (ItΛ M) (Itσ M)
  | .push k f q => .push (Sum.inl k) (fun s=>f s.1) (trI q)
  | .peek k f q => .peek (Sum.inl k) (fun s o=>(f s.1 o,s.2)) (trI q)
  | .pop k f q => .pop (Sum.inl k) (fun s o=>(f s.1 o,s.2)) (trI q)
  | .load a q => .load (fun s=>(a s.1,s.2)) (trI q)
  | .branch f q₁ q₂ => .branch (fun s=>f s.1) (trI q₁) (trI q₂)
  | .goto f => .goto (fun s=>Sum.inl (f s.1))
  | .halt => .goto (fun _=>Sum.inr IL.l4)
variable (M)
def d1 (e₀:Bool → M.Γ M.k₀) (d₀:M.Γ M.k₀ → Bool) (e₁:M.Γ M.k₁ → Bool) :
    ItΛ M → TM2.Stmt (ItΓ M) (ItΛ M) (Itσ M)
  | Sum.inl l=>trI (M.m l)
  | Sum.inr IL.l1 =>
    .pop (Sum.inr IX.I) (fun s o=>(s.1,o))
      (.branch (fun s=>s.2.isSome)
        (.branch (fun s=>isFst s.2)
          (.push (Sum.inr IX.T) (fun s=>bit s.2) (.goto fun _=>Sum.inr IL.l1))
          (.push (Sum.inr IX.C) (fun s=>bit s.2) (.goto fun _=>Sum.inr IL.l1)))
        (.goto fun _=>Sum.inr IL.l2))
  | Sum.inr IL.l2 =>
    .pop (Sum.inr IX.T) (fun s o=>(s.1,o.map Sum.inl))
      (.branch (fun s=>s.2.isSome)
        (.push (Sum.inl M.k₀) (fun s=>e₀ (bit s.2)) (.goto fun _=>Sum.inr IL.l2))
        (.goto fun _=>Sum.inr IL.l3))
  | Sum.inr IL.l3 =>
    .pop (Sum.inr IX.C) (fun s o=>(s.1,o.map Sum.inl))
      (.branch (fun s=>s.2.isSome)
        (.goto fun _=>Sum.inl M.main)
        (.goto fun _=>Sum.inr IL.l5))
  | Sum.inr IL.l4 =>
    .pop (Sum.inl M.k₁) (fun s o=>(s.1,o.map fun y=>Sum.inl (e₁ y)))
      (.branch (fun s=>s.2.isSome)
        (.push (Sum.inr IX.T) (fun s=>bit s.2) (.goto fun _=>Sum.inr IL.l4))
        (.goto fun _=>Sum.inr IL.l2))
  | Sum.inr IL.l5 =>
    .pop (Sum.inl M.k₀) (fun s o=>(s.1,o.map fun y=>Sum.inl (d₀ y)))
      (.branch (fun s=>s.2.isSome)
        (.push (Sum.inr IX.T) (fun s=>bit s.2) (.goto fun _=>Sum.inr IL.l5))
        (.goto fun _=>Sum.inr IL.l6))
  | Sum.inr IL.l6 =>
    .pop (Sum.inr IX.T) (fun s o=>(s.1,o.map Sum.inl))
      (.branch (fun s=>s.2.isSome)
        (.push (Sum.inr IX.O) (fun s=>bit s.2) (.goto fun _=>Sum.inr IL.l6))
        .halt)
def iterM (e₀:Bool → M.Γ M.k₀) (d₀:M.Γ M.k₀ → Bool) (e₁:M.Γ M.k₁ → Bool):FinTM2 :=
  haveI:=M.kFin
  haveI:=M.ΛFin
  haveI:=M.σFin
  { K:=M.K ⊕ IX
    k₀:=Sum.inr IX.I
    k₁:=Sum.inr IX.O
    Γ := ItΓ M
    Λ := ItΛ M
    main:=Sum.inr IL.l1
    σ := Itσ M
    initialState:=(M.initialState,none)
    Γk₀Fin:=inferInstanceAs (Fintype (Bool ⊕ Bool))
    m:=d1 M e₀ d₀ e₁ }
variable {M}
def istk (S:∀ k,List (M.Γ k)) (i:List (Bool ⊕ Bool)) (cn t o:List Bool) :
    ∀ k,List (ItΓ M k)
  | Sum.inl k=>S k
  | Sum.inr IX.I=>i
  | Sum.inr IX.C=>cn
  | Sum.inr IX.T=>t
  | Sum.inr IX.O=>o
section istk
variable (S:∀ k,List (M.Γ k)) (i:List (Bool ⊕ Bool)) (cn t o:List Bool)
@[simp] theorem istk_M (k:M.K):istk S i cn t o (Sum.inl k)=S k:=rfl
@[simp] theorem istk_I:istk S i cn t o (Sum.inr IX.I)=i:=rfl
@[simp] theorem istk_C:istk S i cn t o (Sum.inr IX.C)=cn:=rfl
@[simp] theorem istk_T:istk S i cn t o (Sum.inr IX.T)=t:=rfl
@[simp] theorem istk_O:istk S i cn t o (Sum.inr IX.O)=o:=rfl
theorem d15 (k:M.K) (x:List (M.Γ k)) :
    Function.update (istk S i cn t o) (Sum.inl k) x=istk (Function.update S k x) i cn t o:=by
  funext j
  rcases j with j | j
  · by_cases h:j=k
    · subst h
      rw [Function.update_self]
      show x=Function.update S j x j
      rw [Function.update_self]
    · rw [Function.update_of_ne (by simpa using h)]
      show S j=Function.update S k x j
      rw [Function.update_of_ne h]
  · rw [Function.update_of_ne (by simp)];cases j <;> rfl
theorem d32 (i':List (Bool ⊕ Bool)) :
    Function.update (istk S i cn t o) (Sum.inr IX.I) i'=istk S i' cn t o:=by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_self];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
theorem d44 (cn':List Bool) :
    Function.update (istk S i cn t o) (Sum.inr IX.C) cn'=istk S i cn' t o:=by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_self];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
theorem d14 (t':List Bool) :
    Function.update (istk S i cn t o) (Sum.inr IX.T) t'=istk S i cn t' o:=by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_self];rfl
  · rw [Function.update_of_ne (by simp)];rfl
theorem d72 (o':List Bool) :
    Function.update (istk S i cn t o) (Sum.inr IX.O) o'=istk S i cn t o':=by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_self];rfl
end istk
abbrev ICfg (M:FinTM2):Type:=TM2.Cfg (ItΓ M) (ItΛ M) (Itσ M)
def embI (b:Option (Bool ⊕ Bool)) (i:List (Bool ⊕ Bool)) (cn t o:List Bool)
    (c:TM2.Cfg M.Γ M.Λ M.σ):ICfg M :=
  ⟨some (c.l.elim (Sum.inr IL.l4) Sum.inl),(c.var,b),istk c.stk i cn t o⟩
theorem simI (b:Option (Bool ⊕ Bool)) (i:List (Bool ⊕ Bool)) (cn t o:List Bool)
    (q:TM2.Stmt M.Γ M.Λ M.σ) (v:M.σ) (S:∀ k,List (M.Γ k)) :
    TM2.stepAux (trI q) ((v,b):Itσ M) (istk S i cn t o) =
      embI b i cn t o (TM2.stepAux q v S):=by
  induction q generalizing v S with
  | push k f q ih =>
    have:=ih v (Function.update S k (f v :: S k))
    rw [← d15] at this
    exact this
  | peek k f q ih=>exact ih _ _
  | pop k f q ih =>
    have:=ih (f v (S k).head?) (Function.update S k (S k).tail)
    rw [← d15] at this
    exact this
  | load a q ih=>exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [trI,TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f=>rfl
  | halt=>rfl
theorem stepI (e₀:Bool → M.Γ M.k₀) (d₀:M.Γ M.k₀ → Bool) (e₁:M.Γ M.k₁ → Bool)
    (b:Option (Bool ⊕ Bool)) (i:List (Bool ⊕ Bool)) (cn t o:List Bool)
    (c c':TM2.Cfg M.Γ M.Λ M.σ) (h:TM2.step M.m c=some c') :
    TM2.step (d1 M e₀ d₀ e₁) (embI b i cn t o c)=some (embI b i cn t o c'):=by
  obtain ⟨l,v,S⟩:=c
  cases l with
  | none=>simp [TM2.step] at h
  | some l =>
    simp only [TM2.step,Option.some.injEq] at h
    subst h
    exact congrArg some (simI b i cn t o (M.m l) v S)
theorem d108 (b:Option (Bool ⊕ Bool)) (i:List (Bool ⊕ Bool)) (cn t o:List Bool)
    (l:List (M.Γ M.k₀)) :
    embI b i cn t o (initList M l) =
      (⟨some (Sum.inl M.main),(M.initialState,b),
        istk (Function.update (fun _=>[]) M.k₀ l) i cn t o⟩:ICfg M):=by
  rw [d4];rfl
theorem d109 (b:Option (Bool ⊕ Bool)) (i:List (Bool ⊕ Bool)) (cn t o:List Bool)
    (m:List (M.Γ M.k₁)) :
    embI b i cn t o (haltList M m) =
      (⟨some (Sum.inr IL.l4),(M.initialState,b),
        istk (Function.update (fun _=>[]) M.k₁ m) i cn t o⟩:ICfg M):=by
  rw [d5];rfl
theorem d94:(istk (fun _=>[]) [] [] [] []:∀ k,List (ItΓ M k))=fun _=>[]:=by
  funext j;rcases j with j | (_ | _ | _ | _) <;> rfl
theorem d93 (i:List (Bool ⊕ Bool)) :
    (istk (fun _=>[]) i [] [] []:∀ k,List (ItΓ M k)) =
      Function.update (fun _=>[]:∀ k,List (ItΓ M k)) (Sum.inr IX.I) i :=
  (d32 (fun _=>[]) [] [] [] [] i).symm.trans (by rw [d94])
theorem d92 (o:List Bool) :
    (istk (fun _=>[]) [] [] [] o:∀ k,List (ItΓ M k)) =
      Function.update (fun _=>[]:∀ k,List (ItΓ M k)) (Sum.inr IX.O) o :=
  (d72 (fun _=>[]) [] [] [] [] o).symm.trans (by rw [d94])
end Lib.Machines.Iter
end
section
namespace Lib.Machines.Iter
open Turing PEqualNP.Library
variable {M:FinTM2} (e₀:Bool → M.Γ M.k₀) (d₀:M.Γ M.k₀ → Bool) (e₁:M.Γ M.k₁ → Bool)
variable (v:M.σ) (S:∀ k,List (M.Γ k))
theorem i1_inl (b:Option (Bool ⊕ Bool)) (a:Bool) (i:List (Bool ⊕ Bool))
    (cn t o:List Bool) :
    TM2.step (d1 M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l1),(v,b),istk S (Sum.inl a :: i) cn t o⟩:ICfg M) =
      some ⟨some (Sum.inr IL.l1),(v,some (Sum.inl a)),istk S i cn (a :: t) o⟩:=by
  simp [TM2.step,d1,TM2.stepAux,d32,d14,isFst,bit]
theorem i1_inr (b:Option (Bool ⊕ Bool)) (a:Bool) (i:List (Bool ⊕ Bool))
    (cn t o:List Bool) :
    TM2.step (d1 M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l1),(v,b),istk S (Sum.inr a :: i) cn t o⟩:ICfg M) =
      some ⟨some (Sum.inr IL.l1),(v,some (Sum.inr a)),istk S i (a :: cn) t o⟩:=by
  simp [TM2.step,d1,TM2.stepAux,d32,d44,isFst,bit]
theorem i1_nil (b:Option (Bool ⊕ Bool)) (cn t o:List Bool) :
    TM2.step (d1 M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l1),(v,b),istk S [] cn t o⟩:ICfg M) =
      some ⟨some (Sum.inr IL.l2),(v,none),istk S [] cn t o⟩:=by
  simp [TM2.step,d1,TM2.stepAux,d32]
theorem iloop1 (o:List Bool) :
    ∀ (i:List (Bool ⊕ Bool)) (cn t:List Bool) (b:Option (Bool ⊕ Bool)),
    ((flip bind (TM2.step (d1 M e₀ d₀ e₁))))^[i.length+1]
        (some (⟨some (Sum.inr IL.l1),(v,b),istk S i cn t o⟩:ICfg M)) =
      some ⟨some (Sum.inr IL.l2),(v,none),
        istk S [] ((i.filterMap Sum.getRight?).reverse++cn)
          ((i.filterMap Sum.getLeft?).reverse++t) o⟩:=by
  intro i
  induction i with
  | nil=>intro cn t b;exact i1_nil e₀ d₀ e₁ v S b cn t o
  | cons x i ih =>
    intro cn t b
    rw [List.length_cons,Function.iterate_succ_apply]
    cases x with
    | inl a =>
      have e:(flip bind (TM2.step (d1 M e₀ d₀ e₁)))
          (some (⟨some (Sum.inr IL.l1),(v,b),istk S (Sum.inl a :: i) cn t o⟩:ICfg M)) =
          some ⟨some (Sum.inr IL.l1),(v,some (Sum.inl a)),istk S i cn (a :: t) o⟩ :=
        i1_inl e₀ d₀ e₁ v S b a i cn t o
      rw [e,ih];simp [List.filterMap_cons]
    | inr a =>
      have e:(flip bind (TM2.step (d1 M e₀ d₀ e₁)))
          (some (⟨some (Sum.inr IL.l1),(v,b),istk S (Sum.inr a :: i) cn t o⟩:ICfg M)) =
          some ⟨some (Sum.inr IL.l1),(v,some (Sum.inr a)),istk S i (a :: cn) t o⟩ :=
        i1_inr e₀ d₀ e₁ v S b a i cn t o
      rw [e,ih];simp [List.filterMap_cons]
theorem d158 (b:Option (Bool ⊕ Bool)) (a:Bool) (i:List (Bool ⊕ Bool))
    (cn t o:List Bool) :
    TM2.step (d1 M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l2),(v,b),istk S i cn (a :: t) o⟩:ICfg M) =
      some ⟨some (Sum.inr IL.l2),(v,some (Sum.inl a)),
        istk (Function.update S M.k₀ (e₀ a :: S M.k₀)) i cn t o⟩:=by
  simp [TM2.step,d1,TM2.stepAux,d14,d15,bit]
theorem i2_nil (b:Option (Bool ⊕ Bool)) (i:List (Bool ⊕ Bool)) (cn o:List Bool) :
    TM2.step (d1 M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l2),(v,b),istk S i cn [] o⟩:ICfg M) =
      some ⟨some (Sum.inr IL.l3),(v,none),istk S i cn [] o⟩:=by
  simp [TM2.step,d1,TM2.stepAux,d14]
theorem iloop2 (i:List (Bool ⊕ Bool)) (cn o:List Bool) :
    ∀ (t:List Bool) (S:∀ k,List (M.Γ k)) (b:Option (Bool ⊕ Bool)),
    ((flip bind (TM2.step (d1 M e₀ d₀ e₁))))^[t.length+1]
        (some (⟨some (Sum.inr IL.l2),(v,b),istk S i cn t o⟩:ICfg M)) =
      some ⟨some (Sum.inr IL.l3),(v,none),
        istk (Function.update S M.k₀ (t.reverse.map e₀++S M.k₀)) i cn [] o⟩:=by
  intro t
  induction t with
  | nil =>
    intro S b
    have:Function.update S M.k₀ (([]:List Bool).reverse.map e₀++S M.k₀)=S:=by simp
    rw [this]
    exact i2_nil e₀ d₀ e₁ v S b i cn o
  | cons a t ih =>
    intro S b
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:(flip bind (TM2.step (d1 M e₀ d₀ e₁)))
        (some (⟨some (Sum.inr IL.l2),(v,b),istk S i cn (a :: t) o⟩:ICfg M)) =
        some ⟨some (Sum.inr IL.l2),(v,some (Sum.inl a)),
          istk (Function.update S M.k₀ (e₀ a :: S M.k₀)) i cn t o⟩ :=
      d158 e₀ d₀ e₁ v S b a i cn t o
    rw [e,ih];simp
theorem d157 (b:Option (Bool ⊕ Bool)) (a:Bool) (i:List (Bool ⊕ Bool))
    (cn t o:List Bool) :
    TM2.step (d1 M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l3),(v,b),istk S i (a :: cn) t o⟩:ICfg M) =
      some ⟨some (Sum.inl M.main),(v,some (Sum.inl a)),istk S i cn t o⟩:=by
  simp [TM2.step,d1,TM2.stepAux,d44]
theorem i3_nil (b:Option (Bool ⊕ Bool)) (i:List (Bool ⊕ Bool)) (t o:List Bool) :
    TM2.step (d1 M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l3),(v,b),istk S i [] t o⟩:ICfg M) =
      some ⟨some (Sum.inr IL.l5),(v,none),istk S i [] t o⟩:=by
  simp [TM2.step,d1,TM2.stepAux,d44]
theorem d156 (b:Option (Bool ⊕ Bool)) (y:M.Γ M.k₁) (m:List (M.Γ M.k₁))
    (i:List (Bool ⊕ Bool)) (cn t o:List Bool) :
    TM2.step (d1 M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l4),(v,b),istk (Function.update S M.k₁ (y :: m)) i cn t o⟩ :
          ICfg M) =
      some ⟨some (Sum.inr IL.l4),(v,some (Sum.inl (e₁ y))),
        istk (Function.update S M.k₁ m) i cn (e₁ y :: t) o⟩:=by
  simp [TM2.step,d1,TM2.stepAux,d14,d15,bit]
theorem i4_nil (b:Option (Bool ⊕ Bool)) (i:List (Bool ⊕ Bool)) (cn t o:List Bool) :
    TM2.step (d1 M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l4),(v,b),istk (Function.update S M.k₁ []) i cn t o⟩:ICfg M) =
      some ⟨some (Sum.inr IL.l2),(v,none),istk (Function.update S M.k₁ []) i cn t o⟩:=by
  simp [TM2.step,d1,TM2.stepAux,d15]
theorem iloop4 (i:List (Bool ⊕ Bool)) (cn o:List Bool) :
    ∀ (m:List (M.Γ M.k₁)) (t:List Bool) (b:Option (Bool ⊕ Bool)),
    ((flip bind (TM2.step (d1 M e₀ d₀ e₁))))^[m.length+1]
        (some (⟨some (Sum.inr IL.l4),(v,b),istk (Function.update S M.k₁ m) i cn t o⟩ :
          ICfg M)) =
      some ⟨some (Sum.inr IL.l2),(v,none),
        istk (Function.update S M.k₁ []) i cn (m.reverse.map e₁++t) o⟩:=by
  intro m
  induction m with
  | nil=>intro t b;exact i4_nil e₀ d₀ e₁ v S b i cn t o
  | cons y m ih =>
    intro t b
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:(flip bind (TM2.step (d1 M e₀ d₀ e₁)))
        (some (⟨some (Sum.inr IL.l4),(v,b),
          istk (Function.update S M.k₁ (y :: m)) i cn t o⟩:ICfg M)) =
        some ⟨some (Sum.inr IL.l4),(v,some (Sum.inl (e₁ y))),
          istk (Function.update S M.k₁ m) i cn (e₁ y :: t) o⟩ :=
      d156 e₀ d₀ e₁ v S b y m i cn t o
    rw [e,ih];simp
theorem d155 (b:Option (Bool ⊕ Bool)) (y:M.Γ M.k₀) (m:List (M.Γ M.k₀))
    (i:List (Bool ⊕ Bool)) (cn t o:List Bool) :
    TM2.step (d1 M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l5),(v,b),istk (Function.update S M.k₀ (y :: m)) i cn t o⟩ :
          ICfg M) =
      some ⟨some (Sum.inr IL.l5),(v,some (Sum.inl (d₀ y))),
        istk (Function.update S M.k₀ m) i cn (d₀ y :: t) o⟩:=by
  simp [TM2.step,d1,TM2.stepAux,d14,d15,bit]
theorem i5_nil (b:Option (Bool ⊕ Bool)) (i:List (Bool ⊕ Bool)) (cn t o:List Bool) :
    TM2.step (d1 M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l5),(v,b),istk (Function.update S M.k₀ []) i cn t o⟩:ICfg M) =
      some ⟨some (Sum.inr IL.l6),(v,none),istk (Function.update S M.k₀ []) i cn t o⟩:=by
  simp [TM2.step,d1,TM2.stepAux,d15]
theorem iloop5 (i:List (Bool ⊕ Bool)) (cn o:List Bool) :
    ∀ (m:List (M.Γ M.k₀)) (t:List Bool) (b:Option (Bool ⊕ Bool)),
    ((flip bind (TM2.step (d1 M e₀ d₀ e₁))))^[m.length+1]
        (some (⟨some (Sum.inr IL.l5),(v,b),istk (Function.update S M.k₀ m) i cn t o⟩ :
          ICfg M)) =
      some ⟨some (Sum.inr IL.l6),(v,none),
        istk (Function.update S M.k₀ []) i cn (m.reverse.map d₀++t) o⟩:=by
  intro m
  induction m with
  | nil=>intro t b;exact i5_nil e₀ d₀ e₁ v S b i cn t o
  | cons y m ih =>
    intro t b
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:(flip bind (TM2.step (d1 M e₀ d₀ e₁)))
        (some (⟨some (Sum.inr IL.l5),(v,b),
          istk (Function.update S M.k₀ (y :: m)) i cn t o⟩:ICfg M)) =
        some ⟨some (Sum.inr IL.l5),(v,some (Sum.inl (d₀ y))),
          istk (Function.update S M.k₀ m) i cn (d₀ y :: t) o⟩ :=
      d155 e₀ d₀ e₁ v S b y m i cn t o
    rw [e,ih];simp
theorem d154 (b:Option (Bool ⊕ Bool)) (a:Bool) (i:List (Bool ⊕ Bool))
    (cn t o:List Bool) :
    TM2.step (d1 M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l6),(v,b),istk S i cn (a :: t) o⟩:ICfg M) =
      some ⟨some (Sum.inr IL.l6),(v,some (Sum.inl a)),istk S i cn t (a :: o)⟩:=by
  simp [TM2.step,d1,TM2.stepAux,d14,d72,bit]
theorem i6_nil (b:Option (Bool ⊕ Bool)) (i:List (Bool ⊕ Bool)) (cn o:List Bool) :
    TM2.step (d1 M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l6),(v,b),istk S i cn [] o⟩:ICfg M) =
      some ⟨none,(v,none),istk S i cn [] o⟩:=by
  simp [TM2.step,d1,TM2.stepAux,d14]
theorem iloop6 (i:List (Bool ⊕ Bool)) (cn:List Bool) :
    ∀ (t o:List Bool) (b:Option (Bool ⊕ Bool)),
    ((flip bind (TM2.step (d1 M e₀ d₀ e₁))))^[t.length+1]
        (some (⟨some (Sum.inr IL.l6),(v,b),istk S i cn t o⟩:ICfg M)) =
      some ⟨none,(v,none),istk S i cn [] (t.reverse++o)⟩:=by
  intro t
  induction t with
  | nil=>intro o b;exact i6_nil e₀ d₀ e₁ v S b i cn o
  | cons a t ih =>
    intro o b
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:(flip bind (TM2.step (d1 M e₀ d₀ e₁)))
        (some (⟨some (Sum.inr IL.l6),(v,b),istk S i cn (a :: t) o⟩:ICfg M)) =
        some ⟨some (Sum.inr IL.l6),(v,some (Sum.inl a)),istk S i cn t (a :: o)⟩ :=
      d154 e₀ d₀ e₁ v S b a i cn t o
    rw [e,ih];simp
theorem d28 (k:M.K) :
    Function.update (fun _=>[]:∀ k,List (M.Γ k)) k []=fun _=>[] :=
  Function.update_eq_self k (fun _=>[]:∀ k,List (M.Γ k))
end Lib.Machines.Iter
end
section
namespace Lib.Machines.Iter
open Turing PEqualNP.Library
variable {M:FinTM2} (e₀:Bool → M.Γ M.k₀) (d₀:M.Γ M.k₀ → Bool) (e₁:M.Γ M.k₁ → Bool)
theorem d71 (g:List Bool → List Bool) (p:Polynomial ℕ)
    (hd:∀ a,d₀ (e₀ a)=a)
    (hrun:∀ z:List Bool,∃ (s:ℕ) (m:List (M.Γ M.k₁)),s ≤ p.eval z.length ∧
      (flip bind (TM2.step M.m))^[s] (some (initList M (z.map e₀)))=some (haltList M m) ∧
        m.map e₁=g z) :
    ∀ (cn z:List Bool) (L:ℕ) (b:Option (Bool ⊕ Bool)),
      (∀ j ≤ cn.length,(g^[j] z).length ≤ L) →
      ∃ n,n ≤ cn.length * (p.eval L+2 * L+3)+2 * L+3 ∧
        ((flip bind (TM2.step (d1 M e₀ d₀ e₁))))^[n]
            (some (⟨some (Sum.inr IL.l3),(M.initialState,b),
              istk (Function.update (fun _=>[]) M.k₀ (z.map e₀)) [] cn [] []⟩:ICfg M)) =
          some ⟨none,(M.initialState,none),
            istk (fun _=>[]) [] [] [] (g^[cn.length] z)⟩:=by
  intro cn
  induction cn with
  | nil =>
    intro z L b hL
    have hz:((z.map e₀).reverse.map d₀).reverse=z:=by
      rw [List.map_reverse,List.reverse_reverse,List.map_map]
      conv_rhs=>rw [← List.map_id z]
      exact List.map_congr_left fun a _=>hd a
    have q1:((flip bind (TM2.step (d1 M e₀ d₀ e₁))))^[1]
        (some (⟨some (Sum.inr IL.l3),(M.initialState,b),
          istk (Function.update (fun _=>[]) M.k₀ (z.map e₀)) [] [] [] []⟩:ICfg M)) =
        some ⟨some (Sum.inr IL.l5),(M.initialState,none),
          istk (Function.update (fun _=>[]) M.k₀ (z.map e₀)) [] [] [] []⟩ :=
      i3_nil e₀ d₀ e₁ M.initialState _ b [] [] []
    have q2:=iloop5 e₀ d₀ e₁ M.initialState (fun _=>[]) [] [] [] (z.map e₀) [] none
    rw [d28,List.append_nil] at q2
    have q3:=iloop6 e₀ d₀ e₁ M.initialState (fun _=>[]) [] []
      ((z.map e₀).reverse.map d₀) [] none
    rw [List.append_nil,hz] at q3
    refine ⟨_,?_,d6 _ (d6 _ q1 q2) q3⟩
    have hz0:z.length ≤ L:=hL 0 (Nat.zero_le _)
    simp only [List.length_reverse,List.length_map,List.length_nil] at hz0 ⊢
    omega
  | cons a cn ih =>
    intro z L b hL
    obtain ⟨s,m,hs,hm,hmg⟩:=hrun z
    rw [List.length_cons] at hL
    have hz0:z.length ≤ L:=hL 0 (Nat.zero_le _)
    have hgz:(g z).length ≤ L:=hL 1 (by omega)
    have hml:m.length=(g z).length:=by rw [← hmg,List.length_map]
    have q1:((flip bind (TM2.step (d1 M e₀ d₀ e₁))))^[1]
        (some (⟨some (Sum.inr IL.l3),(M.initialState,b),
          istk (Function.update (fun _=>[]) M.k₀ (z.map e₀)) [] (a :: cn) [] []⟩:ICfg M)) =
        some (embI (some (Sum.inl a)) [] cn [] [] (initList M (z.map e₀))):=by
      rw [d108]
      exact d157 e₀ d₀ e₁ M.initialState _ b a [] cn [] []
    have q2:=d59 (TM2.step M.m) (TM2.step (d1 M e₀ d₀ e₁))
      (embI (some (Sum.inl a)) [] cn [] []) (stepI e₀ d₀ e₁ (some (Sum.inl a)) [] cn [] [])
      s _ _ hm
    rw [d109] at q2
    have q3:=iloop4 e₀ d₀ e₁ M.initialState (fun _=>[]) [] cn [] m [] (some (Sum.inl a))
    rw [d28,List.append_nil,List.map_reverse,hmg] at q3
    have q4:=iloop2 e₀ d₀ e₁ M.initialState [] cn [] (g z).reverse (fun _=>[]) none
    rw [List.append_nil,List.reverse_reverse] at q4
    obtain ⟨n,hn,q5⟩:=ih (g z) L none (fun j hj=>by
      have:=hL (j+1) (by omega)
      rwa [Function.iterate_succ_apply] at this)
    have e:g^[(a :: cn).length] z=g^[cn.length] (g z):=Function.iterate_succ_apply g _ z
    rw [e]
    refine ⟨_,?_,d6 _ (d6 _ (d6 _ (d6 _ q1 q2) q3) q4) q5⟩
    have hp:p.eval z.length ≤ p.eval L:=d37 p (by omega)
    rw [List.length_reverse,List.length_cons,Nat.succ_mul]
    generalize cn.length * (p.eval L+2 * L+3)=A at hn ⊢
    omega
theorem d80 (g:List Bool → List Bool) (p:Polynomial ℕ)
    (hd:∀ a,d₀ (e₀ a)=a)
    (hrun:∀ z:List Bool,∃ (s:ℕ) (m:List (M.Γ M.k₁)),s ≤ p.eval z.length ∧
      (flip bind (TM2.step M.m))^[s] (some (initList M (z.map e₀)))=some (haltList M m) ∧
        m.map e₁=g z)
    (y u:List Bool) (L:ℕ) (hL:∀ j ≤ u.length,(g^[j] y).length ≤ L) :
    ∃ n,n ≤ u.length * (p.eval L+2 * L+3)+2 * L+2 * y.length+u.length+5 ∧
      ((flip bind (TM2.step (d1 M e₀ d₀ e₁))))^[n] (some (initList (iterM M e₀ d₀ e₁) (encodePair (y,u)))) =
        some (haltList (iterM M e₀ d₀ e₁) (g^[u.length] y)):=by
  have q1:((flip bind (TM2.step (d1 M e₀ d₀ e₁))))^[(encodePair (y,u)).length+1]
      (some (initList (iterM M e₀ d₀ e₁) (encodePair (y,u)))) =
      some (⟨some (Sum.inr IL.l2),(M.initialState,none),
        istk (fun _=>[]) [] u.reverse y.reverse []⟩:ICfg M):=by
    have:=iloop1 e₀ d₀ e₁ M.initialState (fun _=>[]) [] (encodePair (y,u)) [] [] none
    rw [d26,d24,List.append_nil,List.append_nil,d93] at this
    exact (congrArg (fun c=>((flip bind (TM2.step (d1 M e₀ d₀ e₁))))^[(encodePair (y,u)).length+1] (some c))
      (d4 (iterM M e₀ d₀ e₁) (encodePair (y,u)))).trans this
  have q2:=iloop2 e₀ d₀ e₁ M.initialState [] u.reverse [] y.reverse (fun _=>[]) none
  rw [List.append_nil,List.reverse_reverse] at q2
  obtain ⟨n,hn,q3⟩:=d71 e₀ d₀ e₁ g p hd hrun u.reverse y L none
    (by rw [List.length_reverse];exact hL)
  rw [List.length_reverse] at hn q3
  rw [d92] at q3
  have q3':((flip bind (TM2.step (d1 M e₀ d₀ e₁))))^[n]
      (some (⟨some (Sum.inr IL.l3),(M.initialState,none),
        istk (Function.update (fun _=>[]) M.k₀ (y.map e₀)) [] u.reverse [] []⟩:ICfg M)) =
      some (haltList (iterM M e₀ d₀ e₁) (g^[u.length] y)) :=
    q3.trans (congrArg some (d5 (iterM M e₀ d₀ e₁) (g^[u.length] y))).symm
  refine ⟨_,?_,d6 _ (d6 _ q1 q2) q3'⟩
  rw [d9,List.length_reverse]
  omega
theorem d22 (g:List Bool → List Bool) (m:List Bool → ℕ)
    (hm:∀ y:List Bool,m (g y) ≤ m y)
    (hg:∀ y:List Bool,(g y).length ≤ y.length+m y) (y:List Bool) :
    ∀ j:ℕ,m (g^[j] y) ≤ m y∧(g^[j] y).length ≤ y.length+j * m y:=by
  intro j
  induction j with
  | zero=>simp
  | succ j ih =>
    rw [Function.iterate_succ_apply',Nat.succ_mul]
    have h1:=hm (g^[j] y)
    have h2:=hg (g^[j] y)
    obtain ⟨i1,i2⟩:=ih
    generalize j * m y=A at i2 ⊢
    exact ⟨by omega,by omega⟩
theorem d70 (A B L V y u:ℕ) (hLV:L ≤ V) (hAB:A ≤ B) :
    A+2 * L+2 * y+u+5 ≤ B+2 * V+3 * (y+u)+5:=by
  omega
theorem iter_polyTime_measure (g:List Bool → List Bool)
    (c:Turing.TM2ComputableInPolyTime (fun x:List Bool=>x) (fun x:List Bool=>x) g)
    (m:List Bool → ℕ) (a:ℕ)
    (hm:∀ y:List Bool,m (g y) ≤ m y)
    (hg:∀ y:List Bool,(g y).length ≤ y.length+m y)
    (ha:∀ y:List Bool,m y ≤ a * y.length+a) :
    Nonempty (Turing.TM2ComputableInPolyTime PEqualNP.Library.encodePair
      (fun x:List Bool=>x) (fun p:List Bool × List Bool=>g^[p.2.length] p.1)):=by
  let e₀:Bool → c.tm.Γ c.tm.k₀:=c.inputAlphabet.invFun
  let d₀:c.tm.Γ c.tm.k₀ → Bool:=c.inputAlphabet
  let e₁:c.tm.Γ c.tm.k₁ → Bool:=c.outputAlphabet
  let W:Polynomial ℕ :=
    Polynomial.X+Polynomial.X * (Polynomial.C a * Polynomial.X+Polynomial.C a)
  let T:Polynomial ℕ :=
    Polynomial.X * (c.time.comp W+Polynomial.C 2 * W+Polynomial.C 3) +
      Polynomial.C 2 * W+Polynomial.C 3 * Polynomial.X+Polynomial.C 5
  have hd:∀ a,d₀ (e₀ a)=a:=fun a=>c.inputAlphabet.right_inv a
  have hrun:∀ z:List Bool,∃ (s:ℕ) (m:List (c.tm.Γ c.tm.k₁)),
      s ≤ c.time.eval z.length ∧
      (flip bind (TM2.step c.tm.m))^[s] (some (initList c.tm (z.map e₀))) =
        some (haltList c.tm m)∧m.map e₁=g z:=by
    intro z
    refine ⟨(c.outputsFun z).steps,List.map c.outputAlphabet.invFun (g z),
      (c.outputsFun z).steps_le_m,(c.outputsFun z).evals_in_steps,?_⟩
    rw [List.map_map]
    conv_rhs=>rw [← List.map_id (g z)]
    exact List.map_congr_left fun y _=>c.outputAlphabet.right_inv y
  have key:∀ q:List Bool × List Bool,∃ n,n ≤ T.eval (encodePair q).length ∧
      (flip bind (TM2.step (d1 c.tm e₀ d₀ e₁)))^[n]
          (some (initList (iterM c.tm e₀ d₀ e₁) (encodePair q))) =
        some (haltList (iterM c.tm e₀ d₀ e₁) (g^[q.2.length] q.1)):=by
    rintro ⟨y,u⟩
    have hL:∀ j ≤ u.length,
        (g^[j] y).length ≤ y.length+u.length * (a * y.length+a):=by
      intro j hj
      have h1:=(d22 g m hm hg y j).2
      have h2:j * m y ≤ u.length * (a * y.length+a):=Nat.mul_le_mul hj (ha y)
      omega
    obtain ⟨n,hn,hr⟩:=d80 e₀ d₀ e₁ g c.time hd hrun y u
      (y.length+u.length * (a * y.length+a)) hL
    have hLV:y.length+u.length * (a * y.length+a) ≤
        (y.length+u.length)+(y.length+u.length) * (a * (y.length+u.length)+a) :=
      Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega)
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _))
    have hp:=d37 c.time hLV
    have hmul:u.length * (Polynomial.eval (y.length+u.length * (a * y.length+a)) c.time +
          2 * (y.length+u.length * (a * y.length+a))+3) ≤
        (y.length+u.length) * (Polynomial.eval
          ((y.length+u.length)+(y.length+u.length) * (a * (y.length+u.length)+a))
            c.time +
            2 * ((y.length+u.length) +
              (y.length+u.length) * (a * (y.length+u.length)+a))+3) :=
      Nat.mul_le_mul (by omega) (by omega)
    refine ⟨n,hn.trans ?_,hr⟩
    simp only [T,W,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,Polynomial.eval_comp,d9]
    exact d70 _ _ _ _ _ _ hLV hmul
  exact ⟨{
    tm:=iterM c.tm e₀ d₀ e₁
    inputAlphabet:=Equiv.refl _
    outputAlphabet:=Equiv.refl _
    time:=T
    outputsFun:=fun q =>
      { steps:=Classical.choose (key q)
        evals_in_steps:=by
          have hm:∀ (γ : Type) (l:List γ),List.map (Equiv.refl γ).invFun l=l :=
            fun γ l=>by simp
          exact (congrArg (fun l=>(flip bind (TM2.step (d1 c.tm e₀ d₀ e₁)))^[
            Classical.choose (key q)] (some (initList (iterM c.tm e₀ d₀ e₁) l)))
            (hm _ (encodePair q))).trans ((Classical.choose_spec (key q)).2.trans
            (congrArg (fun l=>some (haltList (iterM c.tm e₀ d₀ e₁) l))
              (hm _ (g^[q.2.length] q.1)).symm))
        steps_le_m:=(Classical.choose_spec (key q)).1 } }⟩
theorem iter_polyTime (g:List Bool → List Bool)
    (c:TM2ComputableInPolyTime (fun x:List Bool=>x) (fun x:List Bool=>x) g)
    (k:ℕ) (hk:∀ y:List Bool,(g y).length ≤ y.length+k) :
    ComputableInPolyTime encodePair (fun x:List Bool=>x)
      (fun p:List Bool × List Bool=>g^[p.2.length] p.1) :=
  iter_polyTime_measure g c (fun _=>k) k (fun _=>le_rfl) hk (fun _=>Nat.le_add_left k _)
end Lib.Machines.Iter
end
section
namespace Lib.Machines
open PEqualNP.Library
private theorem d2 {α β γ : Type} (h : α → β) (φ : β → Option γ) (g : α → γ)
    (hφ : ∀ a,φ (h a)=some (g a)) (l:List α):(l.map h).filterMap φ = l.map g:=by
  induction l with
  | nil=>rfl
  | cons a l ih=>simp [hφ,ih]
private theorem d8 {α β γ : Type} (h : α → β) (φ : β → Option γ)
    (hφ : ∀ a,φ (h a)=none) (l:List α):(l.map h).filterMap φ = []:=by
  induction l with
  | nil=>rfl
  | cons a l ih=>simp [hφ,ih]
theorem cpt_comp {α β γ αΓ βΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {ec : γ → List γΓ} {f : α → β} {g : β → γ}
    (hf:PEqualNP.Library.ComputableInPolyTime ea eb f)
    (hg:PEqualNP.Library.ComputableInPolyTime eb ec g) :
    PEqualNP.Library.ComputableInPolyTime ea ec (fun a=>g (f a)):=by
  obtain ⟨c1⟩:=hf
  obtain ⟨c2⟩:=hg
  exact d77 ea eb ec f g c1 c2
theorem d84 :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      PEqualNP.Library.encodePair (fun p:List Bool × List Bool=>(p.2,p.1)):=by
  refine d10 _ _ _
    (fun s:Bool ⊕ Bool=>Sum.elim (fun _=>none) (fun b=>some (Sum.inl b)) s)
    (fun s:Bool ⊕ Bool=>Sum.elim (fun b=>some (Sum.inr b)) (fun _=>none) s) ?_
  rintro ⟨x,w⟩
  simp only [encodePair,List.filterMap_append]
  rw [d8 Sum.inl _ (fun _=>rfl) x,
    d2 Sum.inr _ Sum.inl (fun _=>rfl) w,
    d2 Sum.inl _ Sum.inr (fun _=>rfl) x,
    d8 Sum.inr _ (fun _=>rfl) w]
  simp
theorem d171 :
    PEqualNP.Library.ComputableInPolyTime (fun x:List Bool=>x)
      PEqualNP.Library.encodePair (fun x:List Bool=>(x,x)):=by
  refine d10 _ _ _
    (fun b:Bool=>some (Sum.inl b)) (fun b:Bool=>some (Sum.inr b)) ?_
  intro x
  have h1:=d2 (fun b:Bool=>b) (fun b:Bool=>some (Sum.inl (β := Bool) b))
    Sum.inl (fun _=>rfl) x
  have h2:=d2 (fun b:Bool=>b) (fun b:Bool=>some (Sum.inr (α := Bool) b))
    Sum.inr (fun _=>rfl) x
  simp only [List.map_id'] at h1 h2
  simp only [encodePair,h1,h2]
theorem d170 :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      (fun x:List Bool=>x) (fun p:List Bool × List Bool=>p.1):=by
  refine d7 _ _ _
    (fun s:Bool ⊕ Bool=>Sum.elim (fun b=>some b) (fun _=>none) s) ?_
  rintro ⟨x,w⟩
  simp only [encodePair,List.filterMap_append]
  rw [d2 Sum.inl _ (fun b=>b) (fun _=>rfl) x,
    d8 Sum.inr _ (fun _=>rfl) w]
  simp
theorem d169 :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      (fun x:List Bool=>x) (fun p:List Bool × List Bool=>p.2):=by
  refine d7 _ _ _
    (fun s:Bool ⊕ Bool=>Sum.elim (fun _=>none) (fun b=>some b) s) ?_
  rintro ⟨x,w⟩
  simp only [encodePair,List.filterMap_append]
  rw [d8 Sum.inl _ (fun _=>rfl) x,
    d2 Sum.inr _ (fun b=>b) (fun _=>rfl) w]
  simp
theorem d74 :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      (fun x:List Bool=>x) (fun p:List Bool × List Bool=>p.1++p.2):=by
  refine d7 _ _ _
    (fun s:Bool ⊕ Bool=>Sum.elim (fun b=>some b) (fun b=>some b) s) ?_
  rintro ⟨x,w⟩
  simp only [encodePair,List.filterMap_append]
  rw [d2 Sum.inl _ (fun b=>b) (fun _=>rfl) x,
    d2 Sum.inr _ (fun b=>b) (fun _=>rfl) w]
  simp
theorem d38 {f:List Bool → List Bool}
    (hf:Lib.CPTs f) :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      PEqualNP.Library.encodePair (fun p:List Bool × List Bool=>(f p.1,p.2)):=by
  obtain ⟨c⟩:=hf
  exact d61 f c
theorem d101 {g:List Bool → List Bool}
    (hg:Lib.CPTs g) :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      PEqualNP.Library.encodePair (fun p:List Bool × List Bool=>(p.1,g p.2)) :=
  cpt_comp (cpt_comp d84 (d38 hg)) d84
theorem cpt_pair {f g:List Bool → List Bool}
    (hf:Lib.CPTs f)
    (hg:Lib.CPTs g) :
    PEqualNP.Library.ComputableInPolyTime (fun x:List Bool=>x)
      PEqualNP.Library.encodePair (fun x:List Bool=>(f x,g x)) :=
  cpt_comp (cpt_comp d171 (d101 hg)) (d38 hf)
theorem cpt_id :
    Lib.CPTs (fun x:List Bool=>x):=by
  refine d7 _ _ _ (fun b:Bool=>some b) ?_
  intro x
  have h:=d2 (fun b:Bool=>b) (fun b:Bool=>some b) (fun b=>b)
    (fun _=>rfl) x
  simp only [List.map_id'] at h
  exact h.symm
end Lib.Machines
end
section
namespace Lib.Machines
open Turing
def fstRun {Γ₀ Γ₁ Q:Type} (δ : Q → Γ₀ → Q × Option Γ₁) (fin:Q → Option Γ₁) :
    Q → List Γ₀ → List Γ₁
  | q,[]=>(fin q).toList
  | q,a :: l=>(δ q a).2.toList++fstRun δ fin (δ q a).1 l
def fstRun2 {Γ₀ Γ₁ Q:Type} (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin:Q → Option Γ₁) :
    Q → List Γ₀ → List Γ₁
  | q,[]=>(fin q).toList
  | q,a :: l=>(δ q a).2.1.toList++(δ q a).2.2.toList++fstRun2 δ fin (δ q a).1 l
theorem d36 {Γ₀ Γ₁ Q:Type} (δ : Q → Γ₀ → Q × Option Γ₁) (fin:Q → Option Γ₁)
    (q:Q) (l:List Γ₀) :
    fstRun δ fin q l=fstRun2 (fun q a=>((δ q a).1,(δ q a).2,none)) fin q l:=by
  induction l generalizing q with
  | nil=>rfl
  | cons a l ih=>simp [fstRun,fstRun2,ih]
inductive TrK:Type
  | inp | tmp | out
  deriving DecidableEq
instance:Fintype TrK :=
  Fintype.ofList [.inp,.tmp,.out] (fun x=>by cases x <;> simp)
variable {Γ₀ Γ₁ Q:Type}
abbrev TrΓ (Γ₀ Γ₁ Q:Type):TrK → Type
  | .inp => Γ₀
  | .tmp=>Q × Option Γ₀
  | .out => Γ₁
abbrev TrS (Γ₀ Q:Type):Type:=Q × Option Γ₀ × Bool
def trO1 (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin:Q → Option Γ₁) :
    Q × Option Γ₀ → Option Γ₁
  | (q,some a)=>(δ q a).2.1
  | (q,none)=>fin q
def trO2 (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁):Q × Option Γ₀ → Option Γ₁
  | (q,some a)=>(δ q a).2.2
  | (_,none)=>none
def trOut (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin:Q → Option Γ₁)
    (e:Q × Option Γ₀):List Γ₁ :=
  (trO1 δ fin e).toList++(trO2 δ e).toList
def d21 (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁):Q → List Γ₀ → List (Q × Option Γ₀)
  | q,[]=>[(q,none)]
  | q,a :: l=>(q,some a) :: d21 δ (δ q a).1 l
theorem d57 (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (q:Q) (l:List Γ₀) :
    (d21 δ q l).length=l.length+1:=by
  induction l generalizing q with
  | nil=>rfl
  | cons a l ih=>simp [d21,ih]
theorem d85 (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin:Q → Option Γ₁) (q:Q)
    (l:List Γ₀):(d21 δ q l).flatMap (trOut δ fin)=fstRun2 δ fin q l:=by
  induction l generalizing q with
  | nil=>simp [d21,trOut,trO1,trO2,fstRun2]
  | cons a l ih=>simp [d21,trOut,trO1,trO2,fstRun2,ih]
def d65 (o:TrS Γ₀ Q → Option Γ₁) (d:Option Γ₁)
    (next:TM2.Stmt (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q)) :
    TM2.Stmt (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q) :=
  .branch (fun s=>(o s).isSome)
    (match d with
      | some dd => .push .out (fun s=>(o s).getD dd) next
      | none=>next)
    next
def trProg (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin:Q → Option Γ₁) (q₀:Q)
    (d:Option Γ₁):Bool → TM2.Stmt (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q)
  | false =>
    .pop .inp (fun s o=>(s.1,o,o.isSome))
      (.branch (fun s=>s.2.2)
        (.push .tmp (fun s=>(s.1,s.2.1))
          (.load (fun s=>(match s.2.1 with
              | some a=>(δ s.1 a).1
              | none=>s.1,none,false))
            (.goto fun _=>false)))
        (.push .tmp (fun s=>(s.1,none))
          (.load (fun _=>(q₀,none,false)) (.goto fun _=>true))))
  | true =>
    .pop .tmp (fun _ o=>match o with
        | some e=>(e.1,e.2,true)
        | none=>(q₀,none,false))
      (.branch (fun s=>s.2.2)
        (d65 (fun s=>trO2 δ (s.1,s.2.1)) d
          (d65 (fun s=>trO1 δ fin (s.1,s.2.1)) d (.goto fun _=>true)))
        .halt)
def trM [Fintype Γ₀] [Fintype Q] (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁)
    (fin:Q → Option Γ₁) (q₀:Q) (d:Option Γ₁):FinTM2 where
  K:=TrK
  k₀ := .inp
  k₁ := .out
  Γ := TrΓ Γ₀ Γ₁ Q
  Λ := Bool
  main:=false
  σ := TrS Γ₀ Q
  initialState:=(q₀,none,false)
  Γk₀Fin:=inferInstanceAs (Fintype Γ₀)
  m:=trProg δ fin q₀ d
def trSt (l:List Γ₀) (t:List (Q × Option Γ₀)) (u:List Γ₁):∀ k,List (TrΓ Γ₀ Γ₁ Q k)
  | .inp=>l
  | .tmp=>t
  | .out=>u
theorem d40 (l l':List Γ₀) (t:List (Q × Option Γ₀)) (u:List Γ₁) :
    Function.update (trSt l t u) .inp l'=trSt l' t u:=by
  funext k;cases k <;> simp [trSt]
theorem d19 (l:List Γ₀) (t t':List (Q × Option Γ₀)) (u:List Γ₁) :
    Function.update (trSt l t u) .tmp t'=trSt l t' u:=by
  funext k;cases k <;> simp [trSt]
theorem d78 (l:List Γ₀) (t:List (Q × Option Γ₀)) (u u':List Γ₁) :
    Function.update (trSt l t u) .out u'=trSt l t u':=by
  funext k;cases k <;> simp [trSt]
theorem d87 (l:List Γ₀) :
    (trSt l [] []:∀ k,List (TrΓ Γ₀ Γ₁ Q k)) =
      Function.update (fun _=>[]:∀ k,List (TrΓ Γ₀ Γ₁ Q k)) .inp l:=by
  funext k;cases k <;> simp [trSt]
theorem d121 (u:List Γ₁) :
    (trSt [] [] u:∀ k,List (TrΓ Γ₀ Γ₁ Q k)) =
      Function.update (fun _=>[]:∀ k,List (TrΓ Γ₀ Γ₁ Q k)) .out u:=by
  funext k;cases k <;> simp [trSt]
abbrev TrCfg (Γ₀ Γ₁ Q:Type):Type:=TM2.Cfg (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q)
theorem d25 (o:TrS Γ₀ Q → Option Γ₁) (d:Option Γ₁) (hd:∀ _ : Γ₁,d≠none)
    (next:TM2.Stmt (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q)) (s:TrS Γ₀ Q) (l:List Γ₀)
    (t:List (Q × Option Γ₀)) (u:List Γ₁) :
    TM2.stepAux (d65 o d next) s (trSt l t u) =
      TM2.stepAux next s (trSt l t ((o s).toList++u)):=by
  cases ho:o s with
  | none=>cases d <;> simp [d65,TM2.stepAux,ho]
  | some y =>
    cases d with
    | none=>exact absurd rfl (hd y)
    | some dd=>simp [d65,TM2.stepAux,ho,trSt,d78]
variable (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin:Q → Option Γ₁) (q₀:Q)
  (d:Option Γ₁)
theorem d123 (s:TrS Γ₀ Q) (a : Γ₀) (l:List Γ₀) (t:List (Q × Option Γ₀))
    (u:List Γ₁) :
    TM2.step (trProg δ fin q₀ d) (⟨some false,s,trSt (a :: l) t u⟩:TrCfg Γ₀ Γ₁ Q) =
      some ⟨some false,((δ s.1 a).1,none,false),trSt l ((s.1,some a) :: t) u⟩:=by
  simp [TM2.step,trProg,TM2.stepAux,trSt,d40,d19]
theorem d142 (s:TrS Γ₀ Q) (t:List (Q × Option Γ₀)) (u:List Γ₁) :
    TM2.step (trProg δ fin q₀ d) (⟨some false,s,trSt [] t u⟩:TrCfg Γ₀ Γ₁ Q) =
      some ⟨some true,(q₀,none,false),trSt [] ((s.1,none) :: t) u⟩:=by
  simp [TM2.step,trProg,TM2.stepAux,trSt,d40,d19]
theorem d122 (hd:∀ _ : Γ₁,d≠none) (s:TrS Γ₀ Q) (e:Q × Option Γ₀)
    (t:List (Q × Option Γ₀)) (u:List Γ₁) :
    TM2.step (trProg δ fin q₀ d) (⟨some true,s,trSt [] (e :: t) u⟩:TrCfg Γ₀ Γ₁ Q) =
      some ⟨some true,(e.1,e.2,true),trSt [] t (trOut δ fin e++u)⟩:=by
  simp only [TM2.step,trProg,TM2.stepAux]
  have e1:(trSt [] (e :: t) u:∀ k,List (TrΓ Γ₀ Γ₁ Q k)) .tmp=e :: t:=rfl
  rw [e1]
  simp only [List.head?_cons,List.tail_cons,Bool.cond_true]
  rw [d19,d25 _ _ hd,d25 _ _ hd]
  simp [TM2.stepAux,trOut]
theorem d141 (s:TrS Γ₀ Q) (u:List Γ₁) :
    TM2.step (trProg δ fin q₀ d) (⟨some true,s,trSt [] [] u⟩:TrCfg Γ₀ Γ₁ Q) =
      some ⟨none,(q₀,none,false),trSt [] [] u⟩:=by
  simp [TM2.step,trProg,TM2.stepAux,trSt,d19]
theorem d140 (u:List Γ₁) :
    ∀ (l:List Γ₀) (t:List (Q × Option Γ₀)) (s:TrS Γ₀ Q),
      (flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length+1]
          (some (⟨some false,s,trSt l t u⟩:TrCfg Γ₀ Γ₁ Q)) =
        some ⟨some true,(q₀,none,false),trSt [] ((d21 δ s.1 l).reverse++t) u⟩:=by
  intro l
  induction l with
  | nil=>intro t s;exact d142 δ fin q₀ d s t u
  | cons a l ih =>
    intro t s
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:flip bind (TM2.step (trProg δ fin q₀ d))
        (some (⟨some false,s,trSt (a :: l) t u⟩:TrCfg Γ₀ Γ₁ Q)) =
        some ⟨some false,((δ s.1 a).1,none,false),trSt l ((s.1,some a) :: t) u⟩ :=
      d123 δ fin q₀ d s a l t u
    rw [e,ih]
    simp [d21]
theorem d139 (hd:∀ _ : Γ₁,d≠none) :
    ∀ (t:List (Q × Option Γ₀)) (u:List Γ₁) (s:TrS Γ₀ Q),
      (flip bind (TM2.step (trProg δ fin q₀ d)))^[t.length+1]
          (some (⟨some true,s,trSt [] t u⟩:TrCfg Γ₀ Γ₁ Q)) =
        some ⟨none,(q₀,none,false),trSt [] [] (t.reverse.flatMap (trOut δ fin)++u)⟩:=by
  intro t
  induction t with
  | nil=>intro u s;exact d141 δ fin q₀ d s u
  | cons e t ih =>
    intro u s
    rw [List.length_cons,Function.iterate_succ_apply]
    have e':flip bind (TM2.step (trProg δ fin q₀ d))
        (some (⟨some true,s,trSt [] (e :: t) u⟩:TrCfg Γ₀ Γ₁ Q)) =
        some ⟨some true,(e.1,e.2,true),trSt [] t (trOut δ fin e++u)⟩ :=
      d122 δ fin q₀ d hd s e t u
    rw [e',ih]
    simp [List.flatMap_append]
theorem d138 [Fintype Γ₀] [Fintype Q] (hd:∀ _ : Γ₁,d≠none) (l:List Γ₀) :
    (flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length+1+1+(l.length+1)]
        (some (initList (trM δ fin q₀ d) l)) =
      some (haltList (trM δ fin q₀ d) (fstRun2 δ fin q₀ l)):=by
  refine (congrArg (fun c=>(flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length+1+1 +
    (l.length+1)] (some c)) (d4 (trM δ fin q₀ d) l)).trans
    (Eq.trans ?_ (congrArg some (d5 (trM δ fin q₀ d) (fstRun2 δ fin q₀ l))).symm)
  show (flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length+1+1+(l.length+1)]
    (some (⟨some false,(q₀,none,false),Function.update (fun _=>[]) .inp l⟩ :
      TrCfg Γ₀ Γ₁ Q)) =
    some (⟨none,(q₀,none,false),Function.update (fun _=>[]) .out (fstRun2 δ fin q₀ l)⟩ :
      TrCfg Γ₀ Γ₁ Q)
  have hA:(flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length+1]
      (some (⟨some false,(q₀,none,false),trSt l [] []⟩:TrCfg Γ₀ Γ₁ Q)) =
      some ⟨some true,(q₀,none,false),trSt [] (d21 δ q₀ l).reverse []⟩:=by
    have:=d140 δ fin q₀ d [] l [] (q₀,none,false)
    rw [List.append_nil] at this
    exact this
  have hB:(flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length+1+1]
      (some (⟨some true,(q₀,none,false),trSt [] (d21 δ q₀ l).reverse []⟩ :
        TrCfg Γ₀ Γ₁ Q)) =
      some ⟨none,(q₀,none,false),trSt [] [] (fstRun2 δ fin q₀ l)⟩:=by
    have:=d139 δ fin q₀ d hd (d21 δ q₀ l).reverse [] (q₀,none,false)
    rw [List.length_reverse,d57,List.reverse_reverse,d85,
      List.append_nil] at this
    exact this
  rw [Function.iterate_add_apply,← d87,hA,hB,d121]
theorem fst2_polyTime {α β αΓ βΓ Q:Type} [Fintype αΓ] [Fintype Q] (ea : α → List αΓ)
    (eb : β → List βΓ) (f : α → β) (δ : Q → αΓ → Q × Option βΓ × Option βΓ)
    (fin:Q → Option βΓ) (q₀:Q) (h:∀ a,eb (f a)=fstRun2 δ fin q₀ (ea a)) :
    Nonempty (Turing.TM2ComputableInPolyTime ea eb f):=by
  classical
  let d:Option βΓ := if h:Nonempty βΓ then some (Classical.choice h) else none
  have hd:∀ _ : βΓ,d≠none:=by
    intro y
    have hn:Nonempty βΓ := ⟨y⟩
    simp [d,hn]
  exact ⟨{
    tm:=trM δ fin q₀ d
    inputAlphabet:=Equiv.refl _
    outputAlphabet:=Equiv.refl _
    time:=Polynomial.C 2 * Polynomial.X+Polynomial.C 3
    outputsFun:=fun a =>
      { steps:=(ea a).length+1+1+((ea a).length+1)
        evals_in_steps:=by
          have hm:∀ (γ : Type) (l:List γ),List.map (Equiv.refl γ).invFun l=l :=
            fun γ l=>by simp
          have:=d138 δ fin q₀ d hd (ea a)
          exact (congrArg (fun l=>(flip bind (TM2.step (trProg δ fin q₀ d)))^[(ea a).length +
            1+1+((ea a).length+1)] (some (initList (trM δ fin q₀ d) l)))
            (hm αΓ (ea a))).trans
            (this.trans (congrArg (fun l=>some (haltList (trM δ fin q₀ d) l))
              ((h a).symm.trans (hm βΓ (eb (f a))).symm)))
        steps_le_m:=by
          simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
            Polynomial.eval_X]
          omega } }⟩
theorem fst_polyTime {α β αΓ βΓ Q:Type} [Fintype αΓ] [Fintype Q] (ea : α → List αΓ)
    (eb : β → List βΓ) (f : α → β) (δ : Q → αΓ → Q × Option βΓ) (fin:Q → Option βΓ) (q₀:Q)
    (h:∀ a,eb (f a)=fstRun δ fin q₀ (ea a)) :
    Nonempty (Turing.TM2ComputableInPolyTime ea eb f) :=
  fst2_polyTime ea eb f (fun q a=>((δ q a).1,(δ q a).2,none)) fin q₀
    (fun a=>(h a).trans (d36 δ fin q₀ (ea a)))
end Lib.Machines
end
section
namespace Lib.Machines.Rev
open Turing PEqualNP.Library Lib.Machines
def prog:Unit → TM2.Stmt (fun _:Bool=>Bool) Unit (Option Bool)
  | () =>
    .pop false (fun _ o=>o)
      (.branch (fun s=>s.isSome)
        (.push true (fun s=>s.getD false) (.load (fun _=>none) (.goto fun _=>())))
        .halt)
def tm:FinTM2 where
  K:=Bool
  k₀:=false
  k₁:=true
  Γ _:=Bool
  Λ := Unit
  main:=()
  σ := Option Bool
  initialState:=none
  m:=prog
abbrev RCfg:Type:=TM2.Cfg (fun _:Bool=>Bool) Unit (Option Bool)
def st (l u:List Bool):Bool → List Bool:=fun k=>cond k u l
theorem d79 (l:List Bool) :
    st l []=Function.update (fun _=>([]:List Bool)) false l:=by
  funext k;cases k <;> simp [st]
theorem st_end (u:List Bool) :
    st [] u=Function.update (fun _=>([]:List Bool)) true u:=by
  funext k;cases k <;> simp [st]
theorem d103 (x:Bool) (l u:List Bool) :
    TM2.step prog (⟨some (),none,st (x :: l) u⟩:RCfg) =
      some ⟨some (),none,st l (x :: u)⟩:=by
  simp only [TM2.step,prog,TM2.stepAux]
  simp only [st,Bool.cond_false,List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,
    Option.getD_some,Option.some.injEq,TM2.Cfg.mk.injEq,true_and]
  funext k;cases k <;> simp [st]
theorem d129 (u:List Bool) :
    TM2.step prog (⟨some (),none,st [] u⟩:RCfg)=some ⟨none,none,st [] u⟩:=by
  simp only [TM2.step,prog,TM2.stepAux]
  simp only [st,Bool.cond_false,List.head?_nil,List.tail_nil,Option.isSome_none,
    Option.some.injEq,TM2.Cfg.mk.injEq,true_and]
  funext k;cases k <;> simp [st]
theorem loop:∀ (l u:List Bool),
    (flip bind (TM2.step prog))^[l.length+1] (some (⟨some (),none,st l u⟩:RCfg)) =
      some ⟨none,none,st [] (l.reverse++u)⟩:=by
  intro l
  induction l with
  | nil=>intro u;exact d129 u
  | cons x l ih =>
    intro u
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:flip bind (TM2.step prog) (some (⟨some (),none,st (x :: l) u⟩:RCfg)) =
        some ⟨some (),none,st l (x :: u)⟩:=d103 x l u
    rw [e,ih]
    simp
theorem run (l:List Bool) :
    (flip bind (TM2.step prog))^[l.length+1] (some (initList tm l)) =
      some (haltList tm l.reverse):=by
  refine (congrArg (fun c=>(flip bind (TM2.step prog))^[l.length+1] (some c))
    (d4 tm l)).trans (Eq.trans ?_ (congrArg some (d5 tm l.reverse)).symm)
  show (flip bind (TM2.step prog))^[l.length+1]
    (some (⟨some (),none,Function.update (fun _=>[]) false l⟩:RCfg)) =
    some (⟨none,none,Function.update (fun _=>[]) true l.reverse⟩:RCfg)
  rw [← d79,loop,← st_end]
  simp
noncomputable def reverseComputable :
    TM2ComputableInPolyTime (fun x:List Bool=>x) (fun x:List Bool=>x)
      (fun x:List Bool=>x.reverse) where
  tm:=tm
  inputAlphabet:=Equiv.refl _
  outputAlphabet:=Equiv.refl _
  time:=Polynomial.X+1
  outputsFun a :=
    { steps:=a.length+1
      evals_in_steps:=by
        have hm:∀ l:List Bool,List.map (Equiv.refl Bool).invFun l=l:=fun l=>by simp
        exact (congrArg (fun l=>(flip bind (TM2.step prog))^[a.length+1]
          (some (initList tm l))) (hm a)).trans
          ((run a).trans (congrArg (fun l=>some (haltList tm l)) (hm a.reverse).symm))
      steps_le_m:=by simp }
end Lib.Machines.Rev
end
section
namespace Lib.Universal
def un (n:ℕ):List Bool:=List.replicate n true
def pairB (a b:List Bool):List Bool:=un a.length++false :: (a++b)
def unpairB (s:List Bool):List Bool × List Bool :=
  (((s.dropWhile id).tail).take (s.takeWhile id).length,
   ((s.dropWhile id).tail).drop (s.takeWhile id).length)
theorem unpairB_pairB (a b:List Bool):unpairB (pairB a b)=(a,b):=by
  have h1:(pairB a b).takeWhile id=un a.length:=by
    simp [pairB,un]
  have h2:(pairB a b).dropWhile id=false :: (a++b):=by
    simp [pairB,un]
  simp [unpairB,h1,h2,un]
end Lib.Universal
end
section
namespace Lib.Universal
def bflag (b:Bool):List Bool:=if b then [true] else []
@[simp] theorem un_zero:un 0=[]:=rfl
@[simp] theorem un_length (n:ℕ):(un n).length=n:=List.length_replicate
theorem un_succ (n:ℕ):un (n+1)=true :: un n:=rfl
theorem un_inj {a b:ℕ} (h:un a=un b):a=b:=by
  have:=congrArg List.length h
  simpa [un] using this
def hd (s:List Bool):List Bool:=s.takeWhile id
def dropN (s:List Bool):List Bool:=(s.dropWhile id).tail
def sel (f a b:List Bool):List Bool:=if f=[] then a else b
def mulU (u v:List Bool):List Bool:=un (u.length * v.length)
def spread (s:List Bool):List Bool:=s.flatMap fun b=>if b then [true,false] else [false]
def blank (s:List Bool):List Bool:=s.map fun _=>false
theorem sel_append_left (f p a b:List Bool):sel f (p++a) (p++b)=p++sel f a b:=by
  unfold sel;split_ifs <;> rfl
theorem hd_length (s:List Bool):(hd s).length ≤ s.length :=
  List.IsPrefix.length_le (List.takeWhile_prefix id)
theorem dropN_length (s:List Bool):(dropN s).length ≤ s.length:=by
  have h1:=List.IsSuffix.length_le (List.dropWhile_suffix (p:=id) (l:=s))
  simp only [dropN,List.length_tail]
  omega
theorem iter_length (g:List Bool → List Bool) (hg:∀ s,(g s).length ≤ s.length) (k:ℕ) :
    ∀ s,(g^[k] s).length ≤ s.length:=by
  induction k with
  | zero=>intro s;exact le_rfl
  | succ k ih=>intro s;rw [Function.iterate_succ_apply];exact (ih _).trans (hg s)
theorem sel_length (f a b:List Bool) (N:ℕ) (ha:a.length ≤ N) (hb:b.length ≤ N) :
    (sel f a b).length ≤ N:=by
  unfold sel;split_ifs <;> assumption
theorem unpairB_length (s:List Bool) :
    2 * (unpairB s).1.length+(unpairB s).2.length ≤ s.length:=by
  have h:=congrArg List.length (List.takeWhile_append_dropWhile (p:=id) (l:=s))
  simp only [List.length_append] at h
  simp only [unpairB,List.length_take,List.length_drop,List.length_tail]
  omega
theorem pairB_length (a b:List Bool):(pairB a b).length=2 * a.length+b.length+1:=by
  simp [pairB];omega
end Lib.Universal
end
section
namespace Lib.Universal
open PEqualNP.Library Lib.Machines
private theorem d39 {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f f' : α → β} (h:ComputableInPolyTime ea eb f) (e:∀ a,f a=f' a) :
    ComputableInPolyTime ea eb f':=by
  obtain rfl:f=f':=funext e
  exact h
private theorem d119 {A B C:Type} (φl:A → Option C) (φr:B → Option C) (x:List A)
    (w:List B) :
    (x.map Sum.inl++w.map Sum.inr).filterMap (Sum.elim φl φr) =
      x.filterMap φl++w.filterMap φr:=by
  have h1:∀ x:List A,(x.map Sum.inl).filterMap (Sum.elim φl φr)=x.filterMap φl:=by
    intro x;induction x with
    | nil=>rfl
    | cons a l ih=>simp [List.filterMap_cons,ih]
  have h2:∀ w:List B,(w.map Sum.inr).filterMap (Sum.elim φl φr)=w.filterMap φr:=by
    intro w;induction w with
    | nil=>rfl
    | cons a l ih=>simp [List.filterMap_cons,ih]
  rw [List.filterMap_append,h1,h2]
private theorem d100 {A C:Type} (g:A → C) (l:List A) :
    l.filterMap (fun a=>some (g a))=l.map g:=by
  induction l with
  | nil=>rfl
  | cons a l ih=>simp [ih]
private theorem d160 {A C:Type} (l:List A) :
    l.filterMap (fun _:A=>(none:Option C))=[]:=by
  induction l with
  | nil=>rfl
  | cons a l ih=>simp
theorem d117 :
    ComputableInPolyTime encodePair (fun x:List Bool=>x)
      (fun p:List Bool × List Bool=>pairB p.1 p.2):=by
  have hA:ComputableInPolyTime encodePair encodePair
      (fun p:List Bool × List Bool=>(p.1,p.1++p.2)):=by
    refine d10 _ _ _
      (Sum.elim (fun b:Bool=>some (Sum.inl b)) (fun _:Bool=>none))
      (Sum.elim (fun b:Bool=>some (Sum.inr b)) (fun b:Bool=>some (Sum.inr b))) ?_
    rintro ⟨x,w⟩
    simp only [encodePair]
    rw [d119,d119,d100,d100,d100,d160]
    simp
  have hU:Lib.CPTs
      (fun a:List Bool=>a.map (fun _=>true)++[false]):=by
    refine fst_polyTime _ _ _ (fun (_:Unit) (_:Bool)=>((),some true))
      (fun _=>some false) () ?_
    intro a
    induction a with
    | nil=>rfl
    | cons b l ih =>
      simp only [fstRun,List.map_cons,List.cons_append,Option.toList_some] at ih ⊢
      rw [← ih];rfl
  refine d39 (cpt_comp (cpt_comp hA (d38 hU)) d74) ?_
  rintro ⟨x,w⟩
  simp [pairB,un]
theorem d35 :
    ComputableInPolyTime encodePair (fun x:List Bool=>x)
      (fun p:List Bool × List Bool=>if p.1=[] then p.2 else []):=by
  obtain ⟨c⟩:=d11 []
  have hI:=Iter.iter_polyTime (fun _:List Bool=>([]:List Bool)) c 0 (by simp)
  refine d39 (cpt_comp d84 hI) ?_
  rintro ⟨x,w⟩
  cases x with
  | nil=>simp
  | cons b l=>simp [Function.iterate_succ_apply']
theorem d62 :
    ComputableInPolyTime encodePair (fun x:List Bool=>x)
      (fun p:List Bool × List Bool=>if p.1=[] then [] else p.2):=by
  have hneg:Lib.CPTs
      (fun x:List Bool=>if x=[] then [true] else []) :=
    cpt_comp (cpt_pair cpt_id (d11 [true])) d35
  refine d39 (cpt_comp (d38 hneg) d35) ?_
  rintro ⟨x,w⟩
  cases x with
  | nil=>simp
  | cons b l=>simp
theorem cpt_bitFlag {α αΓ : Type} {ea : α → List αΓ} {f : α → Bool}
    (hf:ComputableInPolyTime ea Computability.encodeBool f) :
    ComputableInPolyTime ea (fun x:List Bool=>x) (fun a=>if f a then [true] else []):=by
  have h:ComputableInPolyTime Computability.encodeBool (fun x:List Bool=>x)
      (fun b:Bool=>if b then [true] else []):=by
    refine d7 _ _ _ (fun b:Bool=>if b then some true else none) ?_
    intro b
    cases b <;> simp [Computability.encodeBool]
  exact cpt_comp hf h
private def encT (u:List Bool):List Bool:=u.flatMap (fun b=>[true,b])
private def encF (v:List Bool):List Bool:=v.flatMap (fun b=>[false,b])
private def twD:Bool → Bool → Bool × Option Bool
  | true,true=>(true,some true)
  | _,_=>(false,none)
private theorem d137 (l:List Bool) :
    fstRun twD (fun _=>none) false l=[] ∧
      fstRun twD (fun _=>none) true l=l.takeWhile id:=by
  induction l with
  | nil=>exact ⟨rfl,rfl⟩
  | cons b l ih=>cases b <;> simp [fstRun,twD,ih.1,ih.2]
private def e0D:Bool → Bool → Bool × Option Bool × Option Bool
  | false,true=>(false,none,none)
  | false,false=>(true,none,none)
  | true,b=>(true,some false,some b)
private theorem d83 (l:List Bool) :
    fstRun2 e0D (fun _=>none) true l=encF l:=by
  induction l with
  | nil=>rfl
  | cons b l ih=>simp [fstRun2,e0D,encF,ih]
private theorem d73 (l:List Bool) :
    fstRun2 e0D (fun _=>none) false l=encF (l.dropWhile id).tail:=by
  induction l with
  | nil=>rfl
  | cons b l ih=>cases b <;> simp [fstRun2,e0D,ih,d83]
private def mkD:Bool × Bool → Bool → (Bool × Bool) × Option Bool
  | (d,false),t=>((d || !t,true),some (t || !d))
  | (d,true),b=>((d,false),some b)
private def mk (l:List Bool):List Bool:=fstRun mkD (fun _=>none) (false,false) l
private theorem d91 (q:Bool × Bool) (l:List Bool) :
    (fstRun mkD (fun _=>none) q l).length=l.length:=by
  induction l generalizing q with
  | nil=>rfl
  | cons b l ih=>obtain ⟨d,ph⟩:=q;cases ph <;> simp [fstRun,mkD,ih]
private theorem d130 (v:List Bool) :
    fstRun mkD (fun _=>none) (true,false) (encF v)=encF v:=by
  induction v with
  | nil=>rfl
  | cons b v ih=>simp [fstRun,mkD,encF] at ih ⊢;exact ih
private theorem d69 (u r:List Bool) :
    fstRun mkD (fun _=>none) (false,false) (encT u++r) =
      encT u++fstRun mkD (fun _=>none) (false,false) r:=by
  induction u with
  | nil=>rfl
  | cons b u ih=>simp [fstRun,mkD,encT] at ih ⊢;exact ih
private theorem mk_nil (u:List Bool):mk (encT u++encF [])=encT u++encF []:=by
  unfold mk;rw [d69];rfl
private theorem d153 (u:List Bool) (b:Bool) (v:List Bool) :
    mk (encT u++encF (b :: v))=encT (u++[b])++encF v:=by
  unfold mk
  rw [d69]
  have h:fstRun mkD (fun _=>none) (false,false) (encF (b :: v)) =
      true :: b :: encF v:=by
    have h':=d130 v
    simp [fstRun,mkD,encF] at h' ⊢
    exact h'
  rw [h]
  simp [encT]
private theorem d152 (k:ℕ):∀ u t:List Bool,
    mk^[k] (encT u++encF t)=encT (u++t.take k)++encF (t.drop k):=by
  induction k with
  | zero=>intro u t;simp
  | succ k ih =>
    intro u t
    rw [Function.iterate_succ_apply]
    cases t with
    | nil=>rw [mk_nil,ih];simp
    | cons b t=>rw [d153,ih];simp
private def dcD:Option Bool → Bool → Option Bool × Option (Bool ⊕ Bool)
  | none,t=>(some t,none)
  | some t,b=>(none,some (if t then Sum.inl b else Sum.inr b))
private theorem dcD_F (v:List Bool) :
    fstRun dcD (fun _=>none) none (encF v)=v.map Sum.inr:=by
  induction v with
  | nil=>rfl
  | cons b v ih=>simp [fstRun,dcD,encF] at ih ⊢;exact ih
private theorem dcD_T (u r:List Bool) :
    fstRun dcD (fun _=>none) none (encT u++r) =
      u.map Sum.inl++fstRun dcD (fun _=>none) none r:=by
  induction u with
  | nil=>rfl
  | cons b u ih=>simp [fstRun,dcD,encT] at ih ⊢;exact ih
private def rawDec (l:List (Bool ⊕ Bool)):List Bool × List Bool :=
  (l.filterMap Sum.getLeft?,l.filterMap Sum.getRight?)
private theorem d68 (u v:List Bool) :
    rawDec (u.map Sum.inl++v.map Sum.inr)=(u,v):=by
  have h1:∀ x:List Bool,(x.map (Sum.inl (β := Bool))).filterMap Sum.getLeft? = x:=by
    intro x;induction x with
    | nil=>rfl
    | cons a l ih=>exact congrArg (a :: ·) ih
  have h2:∀ x:List Bool,(x.map (Sum.inr (α := Bool))).filterMap Sum.getLeft? = []:=by
    intro x;induction x with
    | nil=>rfl
    | cons a l ih=>exact ih
  have h3:∀ x:List Bool,(x.map (Sum.inl (β := Bool))).filterMap Sum.getRight? = []:=by
    intro x;induction x with
    | nil=>rfl
    | cons a l ih=>exact ih
  have h4:∀ x:List Bool,(x.map (Sum.inr (α := Bool))).filterMap Sum.getRight? = x:=by
    intro x;induction x with
    | nil=>rfl
    | cons a l ih=>exact congrArg (a :: ·) ih
  simp only [rawDec,List.filterMap_append,h1,h2,h3,h4,List.append_nil,List.nil_append]
theorem d34 :
    ComputableInPolyTime (fun x:List Bool=>x) encodePair unpairB:=by
  have hTw:Lib.CPTs
      (fun s:List Bool=>s.takeWhile id) :=
    fst_polyTime _ _ _ twD (fun _=>none) true (fun s=>(d137 s).2.symm)
  have hE0:Lib.CPTs
      (fun s:List Bool=>encF (s.dropWhile id).tail) :=
    fst2_polyTime _ _ _ e0D (fun _=>none) false (fun s=>(d73 s).symm)
  have hMk:Lib.CPTs mk :=
    fst_polyTime _ _ _ mkD (fun _=>none) (false,false) (fun _=>rfl)
  obtain ⟨cMk⟩:=hMk
  have hIt:=Iter.iter_polyTime mk cMk 0 (fun y=>by simp [mk,d91])
  have hDc:ComputableInPolyTime (fun x:List Bool=>x) (fun l:List (Bool ⊕ Bool)=>l)
      (fun l:List Bool=>fstRun dcD (fun _=>none) none l) :=
    fst_polyTime _ _ _ dcD (fun _=>none) none (fun _=>rfl)
  have hRaw:ComputableInPolyTime (fun l:List (Bool ⊕ Bool)=>l) encodePair rawDec:=by
    refine d10 _ _ _
      (fun s:Bool ⊕ Bool=>(Sum.getLeft? s).map Sum.inl)
      (fun s:Bool ⊕ Bool=>(Sum.getRight? s).map Sum.inr) ?_
    intro l
    simp only [rawDec,encodePair,List.map_filterMap]
  refine d39 (cpt_comp (cpt_comp (cpt_comp (cpt_pair hE0 hTw) hIt) hDc) hRaw) ?_
  intro s
  have h:=d152 (s.takeWhile id).length [] (s.dropWhile id).tail
  have e:encT []++encF (s.dropWhile id).tail=encF (s.dropWhile id).tail:=rfl
  rw [e] at h
  simp only [h,List.nil_append]
  rw [dcD_T,dcD_F,d68]
  rfl
theorem cpt_iterB (g:List Bool → List Bool)
    (hg:Lib.CPTs g)
    (m:List Bool → ℕ) (a:ℕ)
    (hm:∀ y,m (g y) ≤ m y) (hgl:∀ y,(g y).length ≤ y.length+m y)
    (ha:∀ y,m y ≤ a * y.length+a) :
    Lib.CPTs
      (fun s:List Bool=>g^[(unpairB s).2.length] (unpairB s).1):=by
  obtain ⟨c⟩:=hg
  exact cpt_comp d34 (Iter.iter_polyTime_measure g c m a hm hgl ha)
end Lib.Universal
end
section
namespace Lib.Universal
open PEqualNP.Library Lib.Machines
private theorem cptc {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f f' : α → β} (h:ComputableInPolyTime ea eb f) (e:∀ a,f a=f' a) :
    ComputableInPolyTime ea eb f':=by
  obtain rfl:f=f':=funext e
  exact h
private def hdD:Bool → Bool → Bool × Option Bool
  | true,true=>(true,some true)
  | _,_=>(false,none)
private theorem d159 (l:List Bool) :
    fstRun hdD (fun _=>none) false l=[] ∧
      fstRun hdD (fun _=>none) true l=l.takeWhile id:=by
  induction l with
  | nil=>exact ⟨rfl,rfl⟩
  | cons b l ih=>cases b <;> simp [fstRun,hdD,ih.1,ih.2]
theorem cpt_hd :
    Lib.CPTs hd :=
  fst_polyTime _ _ _ hdD (fun _=>none) true (fun s=>(d159 s).2.symm)
private def dnD:Bool → Bool → Bool × Option Bool
  | false,true=>(false,none)
  | false,false=>(true,none)
  | true,b=>(true,some b)
private theorem d135 (l:List Bool):fstRun dnD (fun _=>none) true l=l:=by
  induction l with
  | nil=>rfl
  | cons b l ih=>simp [fstRun,dnD,ih]
private theorem d116 (l:List Bool) :
    fstRun dnD (fun _=>none) false l=(l.dropWhile id).tail:=by
  induction l with
  | nil=>rfl
  | cons b l ih=>cases b <;> simp [fstRun,dnD,ih,d135]
theorem cpt_dropN :
    Lib.CPTs dropN :=
  fst_polyTime _ _ _ dnD (fun _=>none) false (fun s=>(d116 s).symm)
private def tlD:Bool → Bool → Bool × Option Bool
  | false,_=>(true,none)
  | true,b=>(true,some b)
private theorem d128 (l:List Bool):fstRun tlD (fun _=>none) true l=l:=by
  induction l with
  | nil=>rfl
  | cons b l ih=>simp [fstRun,tlD,ih]
private theorem d102 (l:List Bool):fstRun tlD (fun _=>none) false l=l.tail:=by
  cases l with
  | nil=>rfl
  | cons b l=>simp [fstRun,tlD,d128]
theorem cpt_tail :
    Lib.CPTs
      (fun s:List Bool=>s.tail) :=
  fst_polyTime _ _ _ tlD (fun _=>none) false (fun s=>(d102 s).symm)
private theorem d118 (l:List Bool) :
    fstRun (fun (_:Unit) (_:Bool)=>((),some false)) (fun _=>none) () l=blank l:=by
  induction l with
  | nil=>rfl
  | cons b l ih=>simp [fstRun,blank] at ih ⊢;exact ih
theorem cpt_blank :
    Lib.CPTs blank :=
  fst_polyTime _ _ _ (fun (_:Unit) (_:Bool)=>((),some false)) (fun _=>none) ()
    (fun s=>(d118 s).symm)
theorem cpt_const (l:List Bool) :
    Lib.CPTs
      (fun _:List Bool=>l) :=
  d11 l
theorem cpt_unpairB1 :
    Lib.CPTs
      (fun s:List Bool=>(unpairB s).1) :=
  cptc (cpt_comp d34 d170) (fun _=>rfl)
theorem cpt_unpairB2 :
    Lib.CPTs
      (fun s:List Bool=>(unpairB s).2) :=
  cptc (cpt_comp d34 d169) (fun _=>rfl)
theorem cpt_app2 {u v:List Bool → List Bool}
    (hu:Lib.CPTs u)
    (hv:Lib.CPTs v) :
    Lib.CPTs
      (fun s=>u s++v s) :=
  cptc (cpt_comp (cpt_pair hu hv) d74) (fun _=>rfl)
theorem cpt_pairB2 {u v:List Bool → List Bool}
    (hu:Lib.CPTs u)
    (hv:Lib.CPTs v) :
    Lib.CPTs
      (fun s=>pairB (u s) (v s)) :=
  cptc (cpt_comp (cpt_pair hu hv) d117) (fun _=>rfl)
theorem cpt_sel {f a b:List Bool → List Bool}
    (hf:Lib.CPTs f)
    (ha:Lib.CPTs a)
    (hb:Lib.CPTs b) :
    Lib.CPTs
      (fun s=>sel (f s) (a s) (b s)):=by
  have h1:=cpt_comp (cpt_pair hf ha) d35
  have h2:=cpt_comp (cpt_pair hf hb) d62
  refine cptc (cpt_app2 h1 h2) ?_
  intro s
  by_cases h:f s=[] <;> simp [sel,h]
theorem cpt_iterLen {g cnt arg:List Bool → List Bool}
    (hg:Lib.CPTs g)
    (hgl:∀ s,(g s).length ≤ s.length)
    (hcnt:Lib.CPTs cnt)
    (harg:Lib.CPTs arg) :
    Lib.CPTs
      (fun s=>g^[(cnt s).length] (arg s)):=by
  obtain ⟨c⟩:=hg
  have hI:ComputableInPolyTime encodePair (fun x:List Bool=>x)
      (fun p:List Bool × List Bool=>g^[p.2.length] p.1) :=
    Iter.iter_polyTime g c 0 (fun y=>by simpa using hgl y)
  exact cptc (cpt_comp (cpt_pair harg hcnt) hI) (fun _=>rfl)
end Lib.Universal
end

namespace MachineBits
open PEqualNP.Library Lib Lib.Universal Lib.Machines
lemma q39 {f g:List Bool → List Bool} (hf:CPTs f) (h:∀ x,f x=g x):CPTs g:=by
  have:f=g:=funext h
  rwa [← this]
lemma q157:CPTs (fun s:List Bool=>s.reverse):=⟨Rev.reverseComputable⟩
lemma q121 {g cnt arg:List Bool → List Bool} (k:ℕ)
    (hg:CPTs g) (hgl:∀ s,(g s).length ≤ s.length+k)
    (hcnt:CPTs cnt) (harg:CPTs arg) :
    CPTs (fun s=>g^[(cnt s).length] (arg s)):=by
  obtain ⟨c⟩:=hg
  have hI:ComputableInPolyTime encodePair (fun x:List Bool=>x)
      (fun p:List Bool × List Bool=>g^[p.2.length] p.1) :=
    Iter.iter_polyTime g c k hgl
  exact q39 (cpt_comp (cpt_pair harg hcnt) hI) (fun _=>rfl)
lemma q213 {g cnt arg:List Bool → List Bool}
    (m:List Bool → ℕ) (a:ℕ)
    (hg:CPTs g)
    (hm:∀ y,m (g y) ≤ m y)
    (hgl:∀ y,(g y).length ≤ y.length+m y)
    (ha:∀ y,m y ≤ a * y.length+a)
    (hcnt:CPTs cnt) (harg:CPTs arg) :
    CPTs (fun s=>g^[(cnt s).length] (arg s)):=by
  obtain ⟨c⟩:=hg
  have hI:ComputableInPolyTime encodePair (fun x:List Bool=>x)
      (fun p:List Bool × List Bool=>g^[p.2.length] p.1) :=
    Iter.iter_polyTime_measure g c m a hm hgl ha
  exact q39 (cpt_comp (cpt_pair harg hcnt) hI) (fun _=>rfl)
lemma q7 (a b:List Bool):(pairB a b).length=2 * a.length+b.length+1:=by
  simp [pairB,un];omega
lemma q0 (y:List Bool) :
    2 * (unpairB y).1.length+(unpairB y).2.length ≤ y.length:=by
  dsimp only [unpairB]
  have hsplit:y=y.takeWhile id++y.dropWhile id:=(List.takeWhile_append_dropWhile (p:=id) (l:=y)).symm
  have hylen:y.length=(y.takeWhile id).length+(y.dropWhile id).length:=by
    conv_lhs=>rw [hsplit]
    exact List.length_append
  set a:=(y.takeWhile id).length
  set t:=(y.dropWhile id).tail
  have htlen:t.length ≤ (y.dropWhile id).length:=by
    dsimp only [t];cases y.dropWhile id <;> simp
  have htake:(t.take a).length=min a t.length:=List.length_take
  have hdrop:(t.drop a).length=t.length - a:=List.length_drop
  omega
lemma q18 {g cnt arg:List Bool → List Bool} (c:ℕ)
    (hg:CPTs g)
    (hw:∀ y,(unpairB (g y)).1=(unpairB y).1)
    (hgl:∀ y,(g y).length ≤ y.length+c * (unpairB y).1.length+c)
    (hcnt:CPTs cnt) (harg:CPTs arg) :
    CPTs (fun s=>g^[(cnt s).length] (arg s)):=by
  refine q213 (fun y=>c * (unpairB y).1.length+c) c hg
    (fun y=>by rw [hw y])
    (fun y=>by have:=hgl y;omega)
    (fun y=>by
      have h1:(unpairB y).1.length ≤ y.length:=by have:=q0 y;omega
      have h2:=Nat.mul_le_mul_left c h1
      omega)
    hcnt harg
def q47 (s:List Bool):List Bool:=List.replicate s.length true
lemma q152 (s:List Bool):(q47 s).length=s.length:=List.length_replicate
lemma q89:CPTs q47 :=
  fst_polyTime _ _ _ (fun (_:Unit) (_:Bool)=>((),some true)) (fun _=>none) () (fun s=>by
    induction s with
    | nil=>rfl
    | cons b l ih=>simp only [fstRun,q47,List.length_cons,List.replicate_succ];exact congrArg (true :: ·) ih)
def q79 (s:List Bool):List Bool :=
  pairB (unpairB s).1 ((unpairB s).2++(unpairB s).1)
lemma q169:CPTs q79 :=
  cpt_pairB2 cpt_unpairB1 (cpt_app2 cpt_unpairB2 cpt_unpairB1)
lemma q99 (a:List Bool):∀ k b,q79^[k] (pairB (q47 a) b)=pairB (q47 a) (b++un (k * a.length))
  | 0,b=>by simp [un]
  | k+1,b=>by
    rw [Function.iterate_succ_apply,q79,unpairB_pairB,q99 a k (b++q47 a)]
    congr 1
    simp [q47,un,List.append_assoc,← List.replicate_add,Nat.succ_mul,Nat.add_comm]
lemma q42 {u v:List Bool → List Bool} (hu:CPTs u) (hv:CPTs v) :
    CPTs (fun s=>mulU (u s) (v s)):=by
  have h1:CPTs (fun s=>q79^[(u s).length] (pairB (q47 (v s)) [])) :=
    q18 1 q169 (fun y=>by rw [q79,unpairB_pairB])
      (fun y=>by
        rw [q79,q7,List.length_append]
        have:=q0 y
        omega)
      hu (cpt_pairB2 (cpt_comp hv q89) (cpt_const []))
  have h2:=cpt_comp h1 cpt_unpairB2
  have heq:(fun s=>(unpairB (q79^[(u s).length] (pairB (q47 (v s)) []))).2)=(fun s=>mulU (u s) (v s)):=by
    funext s
    rw [q99,unpairB_pairB,List.nil_append];rfl
  rwa [heq] at h2
def q17 (s:List Bool):List Bool :=
  match s with
  | true :: _=>[true]
  | _=>[]
lemma q35:CPTs q17 :=
  fst_polyTime _ _ _
    (fun (st:Bool) (b:Bool)=>if st then (false,if b then some true else none) else (false,none))
    (fun _=>none) true (fun s=>by
      have hfalse:∀ l,fstRun (fun (st:Bool) (b:Bool) =>
          if st then (false,if b then some true else none) else (false,none))
          (fun _=>none) false l=[]:=by
        intro l;induction l with | nil=>rfl | cons b l ih=>simp [fstRun,ih]
      cases s with
      | nil=>rfl
      | cons b l=>cases b <;> simp [fstRun,q17,hfalse])
def q133 (s:List Bool):List Bool:=sel s [true] []
lemma q138:CPTs q133 :=
  cpt_sel cpt_id (cpt_const [true]) (cpt_const [])
def takeN (lenU xs:List Bool):List Bool :=
  (unpairB (q47 lenU++false :: xs)).1
def dropN' (lenU xs:List Bool):List Bool :=
  (unpairB (q47 lenU++false :: xs)).2
lemma q12 (lenU xs:List Bool):takeN lenU xs=xs.take lenU.length:=by
  have h1:(q47 lenU++false :: xs).takeWhile id=q47 lenU:=by
    simp [q47]
  have h2:(q47 lenU++false :: xs).dropWhile id=false :: xs:=by
    simp [q47]
  simp [takeN,unpairB,h1,h2,q152]
lemma q40 (lenU xs:List Bool):dropN' lenU xs=xs.drop lenU.length:=by
  have h1:(q47 lenU++false :: xs).takeWhile id=q47 lenU:=by
    simp [q47]
  have h2:(q47 lenU++false :: xs).dropWhile id=false :: xs:=by
    simp [q47]
  simp [dropN',unpairB,h1,h2,q152]
lemma q24 {u v:List Bool → List Bool} (hu:CPTs u) (hv:CPTs v) :
    CPTs (fun s=>takeN (u s) (v s)) :=
  q39 (cpt_comp (cpt_app2 (cpt_comp hu q89) (cpt_app2 (cpt_const [false]) hv)) cpt_unpairB1) (fun _=>rfl)
lemma cpt_dropN' {u v:List Bool → List Bool} (hu:CPTs u) (hv:CPTs v) :
    CPTs (fun s=>dropN' (u s) (v s)) :=
  q39 (cpt_comp (cpt_app2 (cpt_comp hu q89) (cpt_app2 (cpt_const [false]) hv)) cpt_unpairB2) (fun _=>rfl)
def q23 (xs:List Bool):List Bool :=
  xs.flatMap (fun b=>[true,b])++[false]
lemma q171:CPTs q23 :=
  fst2_polyTime _ _ _ (fun (_:Unit) (b:Bool)=>((),some true,some b))
    (fun _=>some false) () (fun s=>by
      induction s with
      | nil=>rfl
      | cons b l ih=>simp [fstRun2,q23] at ih ⊢;exact ih)
def q15:Option Bool → List Bool → List Bool
  | none,_=>[]
  | some false,true :: r=>q15 (some true) r
  | some false,false :: _=>[]
  | some false,[]=>[]
  | some true,b :: r=>b :: q15 (some false) r
  | some true,[]=>[]
def q75 (s:List Bool):List Bool:=q15 (some false) s
def q10:Option Bool → List Bool → List Bool
  | none,r=>r
  | some false,true :: r=>q10 (some true) r
  | some false,false :: r=>r
  | some false,[]=>[]
  | some true,_ :: r=>q10 (some false) r
  | some true,[]=>[]
def q43 (s:List Bool):List Bool:=q10 (some false) s
lemma q101 (xs rest:List Bool) :
    q75 (q23 xs++rest)=xs:=by
  dsimp only [q75,q23]
  induction xs with
  | nil=>rfl
  | cons b l ih=>simp only [List.flatMap_cons,List.cons_append,List.nil_append,q15];exact congrArg (b :: ·) ih
lemma q100 (xs rest:List Bool) :
    q43 (q23 xs++rest)=rest:=by
  dsimp only [q43,q23]
  induction xs with
  | nil=>rfl
  | cons b l ih=>simp only [List.flatMap_cons,List.cons_append,List.nil_append,q10];exact ih
lemma q91 (s:List Bool):(q43 s).length ≤ s.length:=by
  have h:∀ st l,(q10 st l).length ≤ l.length:=by
    intro st l
    induction l generalizing st with
    | nil =>
      cases st with
      | none=>simp [q10]
      | some f=>cases f <;> simp [q10]
    | cons b r ih =>
      cases st with
      | none=>simp [q10]
      | some f =>
        cases f with
        | false =>
          cases b <;> simp only [q10,List.length_cons]
          · omega
          · have:=ih (some true);omega
        | true =>
          simp only [q10,List.length_cons]
          have:=ih (some false);omega
  exact h (some false) s
lemma q129:CPTs q75:=by
  let δ : Option Bool → Bool → Option Bool × Option Bool:=fun st b =>
    match st,b with
    | none,_=>(none,none)
    | some false,true=>(some true,none)
    | some false,false=>(none,none)
    | some true,b=>(some false,some b)
  refine fst_polyTime _ _ _ δ (fun _=>none) (some false) fun s => ?_
  have hnone:∀ l,fstRun δ (fun _=>none) none l=[]:=by
    intro l;induction l with | nil=>rfl | cons b l ih=>simp [fstRun,δ,ih]
  have haux:∀ st l,fstRun δ (fun _=>none) st l=q15 st l:=by
    intro st l
    induction l generalizing st with
    | nil=>cases st with | none=>rfl | some f=>cases f <;> rfl
    | cons b r ih =>
      cases st with
      | none=>simp [fstRun,δ,hnone,q15]
      | some f =>
        cases f with
        | false=>cases b <;> simp [fstRun,δ,q15,ih]
        | true=>simp [fstRun,δ,q15,ih]
  exact (haux (some false) s).symm
lemma q128:CPTs q43:=by
  let δ : Option Bool → Bool → Option Bool × Option Bool:=fun st b =>
    match st,b with
    | none,b=>(none,some b)
    | some false,true=>(some true,none)
    | some false,false=>(none,none)
    | some true,_=>(some false,none)
  refine fst_polyTime _ _ _ δ (fun _=>none) (some false) fun s => ?_
  have hnone:∀ l,fstRun δ (fun _=>none) none l=l:=by
    intro l;induction l with | nil=>rfl | cons b l ih=>simp [fstRun,δ,ih]
  have haux:∀ st l,fstRun δ (fun _=>none) st l=q10 st l:=by
    intro st l
    induction l generalizing st with
    | nil=>cases st with | none=>rfl | some f=>cases f <;> rfl
    | cons b r ih =>
      cases st with
      | none=>simp [fstRun,δ,hnone,q10]
      | some f =>
        cases f with
        | false=>cases b <;> simp [fstRun,δ,q10,ih]
        | true=>simp [fstRun,δ,q10,ih]
  exact (haux (some false) s).symm
def val:List Bool → ℕ
  | []=>0
  | b :: l=>b.toNat+2 * val l
lemma q124 (l:List Bool):val l < 2 ^ l.length:=by
  induction l with
  | nil=>simp [val]
  | cons b l ih =>
    simp only [val,List.length_cons,pow_succ]
    cases b <;> simp <;> omega
lemma q58 (a b:List Bool):val (a++b)=val a+2 ^ a.length * val b:=by
  induction a with
  | nil=>simp [val]
  | cons x l ih =>
    simp only [List.cons_append,val,List.length_cons,pow_succ,ih]
    ring
lemma q52 (k:ℕ):val (List.replicate k false)=0:=by
  induction k with
  | zero=>rfl
  | succ k ih=>simp [List.replicate_succ,val,ih]
lemma q37 (l:List Bool):val (blank l)=0:=by
  have h:blank l=List.replicate l.length false:=by
    induction l with
    | nil=>rfl
    | cons _ r ih=>simp [blank,List.replicate_succ,ih]
  rw [h,q52]
lemma q33 (l:List Bool):(blank l).length=l.length:=by
  induction l with
  | nil=>rfl
  | cons _ r ih=>simp [blank,ih]
lemma q140 (k:ℕ) (l:List Bool):val (l.take k)=val l % 2 ^ k:=by
  induction k generalizing l with
  | zero=>simp [val,Nat.mod_one]
  | succ k ih =>
    cases l with
    | nil=>simp [val]
    | cons b r =>
      simp only [List.take_succ_cons,val,ih,pow_succ']
      have hlt:b.toNat < 2:=by cases b <;> decide
      have hdiv:(b.toNat+2 * val r) % (2 * 2 ^ k)=b.toNat+2 * (val r % 2 ^ k):=by
        have h1:=Nat.div_add_mod (val r) (2 ^ k)
        have h2:val r % 2 ^ k < 2 ^ k:=Nat.mod_lt _ (by positivity)
        have h3:b.toNat+2 * val r=(2 * 2 ^ k) * (val r / 2 ^ k)+(b.toNat+2 * (val r % 2 ^ k)):=by
          linarith
        rw [h3,Nat.mul_add_mod]
        exact Nat.mod_eq_of_lt (by omega)
      exact hdiv.symm
lemma q194 (n:ℕ):val n.bits=n:=by
  induction n using Nat.binaryRec with
  | zero=>simp [val]
  | bit b m ih =>
    by_cases h:b=false∧m=0
    · rcases h with ⟨rfl,rfl⟩;simp [val]
    · rw [Nat.bits_append_bit m b (fun hm=>by subst hm;cases b <;> simp_all)]
      simp only [val,ih,Nat.bit]
      cases b <;> simp <;> omega
lemma q175 (k:ℕ) (hk:0 < k):k.bits.length=k.log2+1:=by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases h2:k < 2
    · have hk1:k=1:=by omega
      subst hk1;decide
    · have hdiv_pos:0 < k / 2:=by omega
      have hdiv_lt:k / 2 < k:=Nat.div_lt_self hk (by omega)
      have hlog:k.log2=(k / 2).log2+1:=by
        rw [Nat.log2_def];simp [show 2 ≤ k by omega]
      have hbits:k.bits=(decide (k % 2=1)) :: (k / 2).bits:=by
        have hdecomp:k=Nat.bit (decide (k % 2=1)) (k / 2):=by
          cases hmod:k % 2 with
          | zero=>simp [Nat.bit];omega
          | succ r =>
            have hr:r=0:=by omega
            subst hr;simp [Nat.bit];omega
        conv_lhs=>rw [hdecomp]
        rw [Nat.bits_append_bit (k / 2) (decide (k % 2=1)) (fun h0=>by omega)]
      rw [hbits,List.length_cons,ih (k / 2) hdiv_lt hdiv_pos,hlog]
lemma q78 (z h:ℕ):z.testBit h=z.bits.getD h false:=by
  induction h generalizing z with
  | zero =>
    by_cases hz:z=0
    · subst hz;simp
    · have hdecomp:z=Nat.bit (decide (z % 2=1)) (z / 2):=by
        cases hmod:z % 2 with
        | zero=>simp [Nat.bit];omega
        | succ r =>
          have hr:r=0:=by omega
          subst hr;simp [Nat.bit];omega
      have hbits:z.bits=(decide (z % 2=1)) :: (z / 2).bits:=by
        conv_lhs=>rw [hdecomp]
        refine Nat.bits_append_bit (z / 2) (decide (z % 2=1)) fun h0 => ?_
        have hmod1:z % 2=1:=by omega
        simp [hmod1]
      rw [hbits]
      simp [Nat.testBit_zero]
  | succ h ih =>
    by_cases hz:z=0
    · subst hz;simp
    · have hdecomp:z=Nat.bit (decide (z % 2=1)) (z / 2):=by
        cases hmod:z % 2 with
        | zero=>simp [Nat.bit];omega
        | succ r =>
          have hr:r=0:=by omega
          subst hr;simp [Nat.bit];omega
      have hbits:z.bits=(decide (z % 2=1)) :: (z / 2).bits:=by
        conv_lhs=>rw [hdecomp]
        refine Nat.bits_append_bit (z / 2) (decide (z % 2=1)) fun h0 => ?_
        have hmod1:z % 2=1:=by omega
        simp [hmod1]
      rw [hbits,List.getD_cons_succ,← ih (z / 2),Nat.testBit_succ]
def q28:List Bool → List Bool
  | []=>[true]
  | false :: l=>true :: l
  | true :: l=>false :: q28 l
lemma q182 (l:List Bool):val (q28 l)=val l+1:=by
  induction l with
  | nil=>simp [q28,val]
  | cons b l ih=>cases b <;> simp [q28,val,ih] <;> omega
lemma q183 (l:List Bool):(q28 l).length ≤ l.length+1:=by
  induction l with
  | nil=>simp [q28]
  | cons b l ih=>cases b <;> simp [q28] <;> omega
lemma q163 (n:ℕ):q28 n.bits=(n+1).bits:=by
  induction n using Nat.binaryRec with
  | zero=>decide
  | bit b m ih =>
    cases b with
    | false =>
      by_cases hm:m=0
      · subst hm;decide
      · have h1:(Nat.bit false m).bits=false :: m.bits :=
          Nat.bits_append_bit m false (fun h=>(hm h).elim)
        have h2:Nat.bit false m+1=Nat.bit true m:=by simp [Nat.bit]
        have h3:(Nat.bit true m).bits=true :: m.bits :=
          Nat.bits_append_bit m true (fun _=>by simp)
        rw [h1,h2,h3,q28]
    | true =>
      have h1:(Nat.bit true m).bits=true :: m.bits :=
        Nat.bits_append_bit m true (fun _=>by simp)
      have h2:Nat.bit true m+1=Nat.bit false (m+1):=by simp [Nat.bit];omega
      have h3:(Nat.bit false (m+1)).bits=false :: (m+1).bits :=
        Nat.bits_append_bit (m+1) false (fun h=>by omega)
      rw [h1,h2,h3,q28,ih]
lemma q139:CPTs q28:=by
  let δ : Bool → Bool → Bool × Option Bool:=fun c b =>
    match c,b with
    | false,b=>(false,some b)
    | true,false=>(false,some true)
    | true,true=>(true,some false)
  let fin:Bool → Option Bool:=fun c=>if c then some true else none
  refine fst_polyTime _ _ _ δ fin true fun s => ?_
  have hfalse:∀ l,fstRun δ fin false l=l:=by
    intro l;induction l with | nil=>rfl | cons b r ih=>simp [fstRun,δ,fin,ih]
  have htrue:∀ l,fstRun δ fin true l=q28 l:=by
    intro l
    induction l with
    | nil=>rfl
    | cons b r ih=>cases b <;> simp [fstRun,δ,fin,q28,hfalse,ih]
  exact (htrue s).symm
def q48 (u:List Bool):List Bool:=q28^[u.length] []
lemma q71 (u:List Bool):q48 u=u.length.bits:=by
  dsimp only [q48]
  have h:∀ k,q28^[k] []=k.bits:=by
    intro k
    induction k with
    | zero=>rfl
    | succ k ih=>rw [Function.iterate_succ_apply',ih,q163]
  exact h u.length
lemma q41:CPTs q48 :=
  q121 1 q139 q183 cpt_id (cpt_const [])
def q165 (kU zU:List Bool):List Bool :=
  takeN (q48 kU) (q48 zU++blank (q48 kU))
lemma q61 {uk uz:List Bool → List Bool} (hk:CPTs uk) (hz:CPTs uz) :
    CPTs (fun s=>q165 (uk s) (uz s)) :=
  q24 (cpt_comp hk q41)
    (cpt_app2 (cpt_comp hz q41) (cpt_comp (cpt_comp hk q41) cpt_blank))
lemma q86 (k z:ℕ) (hk:0 < k) :
    q165 (un k) (un z)=(List.range (k.log2+1)).map (fun h=>z.testBit h):=by
  dsimp only [q165]
  rw [q12,q71,q71,un_length,un_length]
  have hlen:k.bits.length=k.log2+1:=q175 k hk
  apply List.ext_getElem
  · rw [List.length_take,List.length_append,q33,hlen,List.length_map,List.length_range]
    omega
  · intro h hh1 hh2
    rw [List.length_map,List.length_range] at hh2
    rw [List.getElem_take,List.getElem_map,List.getElem_range,q78]
    by_cases hlt:h < z.bits.length
    · rw [List.getElem_append_left hlt,List.getD_eq_getElem _ _ hlt]
    · rw [List.getElem_append_right (by omega)]
      have hbl:∀ (l:List Bool) (i:ℕ) (hi:i < (blank l).length),(blank l)[i]=false:=by
        intro l
        induction l with
        | nil=>intro i hi;simp [blank] at hi
        | cons _ r ih =>
          intro i hi
          cases i with
          | zero=>rfl
          | succ i=>exact ih i (by simpa [blank] using hi)
      rw [hbl,List.getD_eq_default _ _ (by omega)]
def padW (wU x:List Bool):List Bool:=takeN wU (x++blank wU)
lemma q19 (wU x:List Bool):(padW wU x).length=wU.length:=by
  dsimp only [padW]
  rw [q12,List.length_take,List.length_append,q33]
  omega
lemma q26 (wU x:List Bool):val (padW wU x)=val x % 2 ^ wU.length:=by
  dsimp only [padW]
  rw [q12,q140,q58,q37,mul_zero,add_zero]
lemma q30 (wU x:List Bool) (h:x.length ≤ wU.length):val (padW wU x)=val x:=by
  rw [q26]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (q124 x) (Nat.pow_le_pow_right (by omega) h))
lemma q13 {uw ux:List Bool → List Bool} (hw:CPTs uw) (hx:CPTs ux) :
    CPTs (fun s=>padW (uw s) (ux s)) :=
  q24 hw (cpt_app2 hx (cpt_comp hw cpt_blank))
def natW (wU u:List Bool):List Bool:=padW wU (q48 u)
lemma q54 (wU u:List Bool):(natW wU u).length=wU.length:=q19 wU _
lemma q114 (wU u:List Bool):val (natW wU u)=u.length % 2 ^ wU.length:=by
  dsimp only [natW];rw [q26,q71,q194]
lemma q70 (wU u:List Bool) :
    ((val (natW wU u):ℤ) ≡ (u.length:ℤ) [ZMOD (2:ℤ) ^ wU.length]):=by
  rw [q114]
  exact_mod_cast (Nat.mod_modEq u.length (2 ^ wU.length))
lemma q50 {uw uu:List Bool → List Bool} (hw:CPTs uw) (hu:CPTs uu) :
    CPTs (fun s=>natW (uw s) (uu s)) :=
  q13 hw (cpt_comp hu q41)
def q77 (x:List Bool):List Bool:=x.map (!·)
lemma bitNot_len (x:List Bool):(q77 x).length=x.length:=by simp [q77]
lemma q195 (x:List Bool):val (q77 x)+val x+1=2 ^ x.length:=by
  induction x with
  | nil=>simp [q77,val]
  | cons b l ih =>
    simp only [q77,List.map_cons,val,List.length_cons,pow_succ] at ih ⊢
    cases b <;> simp <;> omega
lemma q204:CPTs q77 :=
  fst_polyTime _ _ _ (fun (_:Unit) (b:Bool)=>((),some (!b))) (fun _=>none) () fun s=>by
    induction s with
    | nil=>rfl
    | cons b l ih=>simp only [fstRun,q77,List.map_cons];exact congrArg ((!b) :: ·) ih
def incW (wU x:List Bool):List Bool:=takeN wU (q28 (padW wU x))
lemma q215 (wU x:List Bool):(incW wU x).length=wU.length:=by
  dsimp only [incW];rw [q12,List.length_take]
  have h1:(padW wU x).length ≤ (q28 (padW wU x)).length:=by
    have:∀ l,l.length ≤ (q28 l).length:=by
      intro l;induction l with | nil=>simp [q28] | cons b r ih=>cases b <;> simp [q28] <;> omega
    exact this _
  rw [q19] at h1;omega
lemma q214 (wU x:List Bool):val (incW wU x)=(val x+1) % 2 ^ wU.length:=by
  dsimp only [incW]
  rw [q12,q140,q182,q26,Nat.mod_add_mod]
lemma q218 {uw ux:List Bool → List Bool} (hw:CPTs uw) (hx:CPTs ux) :
    CPTs (fun s=>incW (uw s) (ux s)) :=
  q24 hw (cpt_comp (q13 hw hx) q139)
def negW (wU x:List Bool):List Bool:=incW wU (q77 (padW wU x))
lemma q197 (wU x:List Bool):(negW wU x).length=wU.length:=q215 wU _
lemma q113 (wU x:List Bool) :
    ((val (negW wU x):ℤ) ≡ -(val x:ℤ) [ZMOD (2:ℤ) ^ wU.length]):=by
  dsimp only [negW]
  rw [q214]
  have hnot:=q195 (padW wU x)
  rw [q19] at hnot
  have h1:val (q77 (padW wU x))+1=2 ^ wU.length - val (padW wU x):=by omega
  have h2:((val (q77 (padW wU x))+1) % 2 ^ wU.length:ℤ) ≡
      ((val (q77 (padW wU x))+1:ℕ):ℤ) [ZMOD (2:ℤ) ^ wU.length]:=by
    exact_mod_cast (Nat.mod_modEq (val (q77 (padW wU x))+1) (2 ^ wU.length))
  have h3:((val (q77 (padW wU x))+1:ℕ):ℤ)+(val (padW wU x):ℤ)=(2:ℤ) ^ wU.length:=by
    exact_mod_cast (by omega:val (q77 (padW wU x))+1+val (padW wU x)=2 ^ wU.length)
  have h4:((val (padW wU x):ℕ):ℤ) ≡ (val x:ℤ) [ZMOD (2:ℤ) ^ wU.length]:=by
    rw [q26];exact_mod_cast (Nat.mod_modEq (val x) (2 ^ wU.length))
  have h5:((val (q77 (padW wU x))+1:ℕ):ℤ) ≡ -(val (padW wU x):ℤ) [ZMOD (2:ℤ) ^ wU.length]:=by
    rw [Int.modEq_iff_dvd]
    have : -(val (padW wU x):ℤ) - ((val (q77 (padW wU x))+1:ℕ):ℤ) = -((2:ℤ) ^ wU.length):=by linarith
    rw [this];exact dvd_neg.2 (dvd_refl _)
  exact h2.trans (h5.trans h4.neg)
lemma q120 {uw ux:List Bool → List Bool} (hw:CPTs uw) (hx:CPTs ux) :
    CPTs (fun s=>negW (uw s) (ux s)) :=
  q218 hw (cpt_comp (q13 hw hx) q204)
def shl1W (wU x:List Bool):List Bool:=takeN wU (false :: padW wU x)
lemma q176 (wU x:List Bool):(shl1W wU x).length=wU.length:=by
  dsimp only [shl1W];rw [q12,List.length_take,List.length_cons,q19];omega
lemma q206 (wU x:List Bool):val (shl1W wU x)=(2 * val x) % 2 ^ wU.length:=by
  dsimp only [shl1W]
  rw [q12,q140,val,Bool.toNat_false,zero_add,q26,Nat.mul_mod_mod]
lemma q210 {uw ux:List Bool → List Bool} (hw:CPTs uw) (hx:CPTs ux) :
    CPTs (fun s=>shl1W (uw s) (ux s)) :=
  q24 hw (cpt_app2 (cpt_const [false]) (q13 hw hx))
def q16 (f:List Bool):List Bool:=sel f [false] [true]
lemma q73 {uf:List Bool → List Bool} (hf:CPTs uf) :
    CPTs (fun s=>q16 (uf s)) :=
  cpt_sel hf (cpt_const [false]) (cpt_const [true])
def xorF (a b:List Bool):List Bool:=sel a (sel b [] [true]) (sel b [true] [])
def majF (a b c:List Bool):List Bool :=
  sel a (sel b [] (sel c [] [true])) (sel b (sel c [] [true]) [true])
lemma q200 {ua ub:List Bool → List Bool} (ha:CPTs ua) (hb:CPTs ub) :
    CPTs (fun s=>xorF (ua s) (ub s)) :=
  cpt_sel ha (cpt_sel hb (cpt_const []) (cpt_const [true])) (cpt_sel hb (cpt_const [true]) (cpt_const []))
lemma q217 {ua ub uc:List Bool → List Bool} (ha:CPTs ua) (hb:CPTs ub) (hc:CPTs uc) :
    CPTs (fun s=>majF (ua s) (ub s) (uc s)) :=
  cpt_sel ha (cpt_sel hb (cpt_const []) (cpt_sel hc (cpt_const []) (cpt_const [true])))
    (cpt_sel hb (cpt_sel hc (cpt_const []) (cpt_const [true])) (cpt_const [true]))
def q123 (y:List Bool):List Bool :=
  let a:=(unpairB y).1
  let r1:=(unpairB y).2
  let b:=(unpairB r1).1
  let r2:=(unpairB r1).2
  let c:=(unpairB r2).1
  let acc:=(unpairB r2).2
  let ba:=q17 a
  let bb:=q17 b
  let bc:=q17 c
  let sBit:=q16 (xorF (xorF ba bb) bc)
  let c':=majF ba bb bc
  pairB a.tail (pairB b.tail (pairB c' (sBit++acc)))
lemma q193 (y:List Bool):(q123 y).length ≤ y.length+6:=by
  dsimp only [q123]
  have h1:=q0 y
  have h2:=q0 (unpairB y).2
  have h3:=q0 (unpairB (unpairB y).2).2
  rw [q7,q7,q7,List.length_append]
  have ha:(unpairB y).1.tail.length ≤ (unpairB y).1.length:=by cases (unpairB y).1 <;> simp
  have hb:(unpairB (unpairB y).2).1.tail.length ≤ (unpairB (unpairB y).2).1.length:=by
    cases (unpairB (unpairB y).2).1 <;> simp
  have hs:(q16 (xorF (xorF (q17 (unpairB y).1) (q17 (unpairB (unpairB y).2).1))
      (q17 (unpairB (unpairB (unpairB y).2).2).1))).length=1:=by
    unfold q16 sel;split_ifs <;> rfl
  have hc:(majF (q17 (unpairB y).1) (q17 (unpairB (unpairB y).2).1)
      (q17 (unpairB (unpairB (unpairB y).2).2).1)).length ≤ 1:=by
    unfold majF sel;split_ifs <;> simp
  omega
lemma q192:CPTs q123:=by
  have hA:CPTs (fun y=>(unpairB y).1):=cpt_unpairB1
  have hR1:CPTs (fun y=>(unpairB y).2):=cpt_unpairB2
  have hB:CPTs (fun y=>(unpairB (unpairB y).2).1):=q39 (cpt_comp hR1 cpt_unpairB1) (fun _=>rfl)
  have hR2:CPTs (fun y=>(unpairB (unpairB y).2).2):=q39 (cpt_comp hR1 cpt_unpairB2) (fun _=>rfl)
  have hC:CPTs (fun y=>(unpairB (unpairB (unpairB y).2).2).1):=q39 (cpt_comp hR2 cpt_unpairB1) (fun _=>rfl)
  have hAcc:CPTs (fun y=>(unpairB (unpairB (unpairB y).2).2).2):=q39 (cpt_comp hR2 cpt_unpairB2) (fun _=>rfl)
  have hba:=cpt_comp hA q35
  have hbb:=cpt_comp hB q35
  have hbc:=cpt_comp hC q35
  have hs:=q73 (q200 (q200 hba hbb) hbc)
  have hc':=q217 hba hbb hbc
  exact q39 (cpt_pairB2 (cpt_comp hA cpt_tail)
    (cpt_pairB2 (cpt_comp hB cpt_tail) (cpt_pairB2 hc' (cpt_app2 hs hAcc)))) (fun _=>rfl)
def addW (wU a b:List Bool):List Bool :=
  let fin:=q123^[wU.length] (pairB (padW wU a) (pairB (padW wU b) (pairB [] [])))
  (unpairB (unpairB (unpairB fin).2).2).2.reverse
lemma q108 (k:ℕ):∀ (a b:List Bool) (c:Bool) (acc:List Bool),
    a.length=k → b.length=k →
    ∃ (acc':List Bool) (c':Bool),
      q123^[k] (pairB a (pairB b (pairB (if c then [true] else []) acc))) =
        pairB [] (pairB [] (pairB (if c' then [true] else []) (acc'.reverse++acc))) ∧
      acc'.length=k ∧
      val acc'+2 ^ k * c'.toNat=val a+val b+c.toNat:=by
  induction k with
  | zero =>
    intro a b c acc ha hb
    cases a;cases b
    · exact ⟨[],c,by simp,rfl,by simp [val]⟩
    · simp at hb
    · simp at ha
  | succ k ih =>
    intro a b c acc ha hb
    cases a with
    | nil=>simp at ha
    | cons ba ar =>
      cases b with
      | nil=>simp at hb
      | cons bb br =>
        rw [Function.iterate_succ_apply]
        have hstep:q123 (pairB (ba :: ar) (pairB (bb :: br) (pairB (if c then [true] else []) acc))) =
            pairB ar (pairB br (pairB (if ((ba && bb) || (c && (ba || bb))) then [true] else [])
              (((xor (xor ba bb) c) :: acc)))):=by
          dsimp only [q123]
          simp only [unpairB_pairB,List.tail_cons]
          cases ba <;> cases bb <;> cases c <;> rfl
        rw [hstep]
        obtain ⟨acc',c',hiter,hlen,hval⟩:=ih ar br ((ba && bb) || (c && (ba || bb)))
          ((xor (xor ba bb) c) :: acc) (by simpa using ha) (by simpa using hb)
        refine ⟨(xor (xor ba bb) c) :: acc',c',?_,by simp [hlen],?_⟩
        · rw [hiter];simp
        · simp only [val,pow_succ']
          have hbit:(xor (xor ba bb) c).toNat+2 * ((ba && bb) || (c && (ba || bb))).toNat =
              ba.toNat+bb.toNat+c.toNat:=by
            cases ba <;> cases bb <;> cases c <;> decide
          linarith
lemma q180 (wU a b:List Bool) :
    (addW wU a b).length=wU.length∧val (addW wU a b)=(val a+val b) % 2 ^ wU.length:=by
  dsimp only [addW]
  obtain ⟨acc',c',hiter,hlen,hval⟩ :=
    q108 wU.length (padW wU a) (padW wU b) false [] (q19 wU a) (q19 wU b)
  simp only [Bool.false_eq_true,↓reduceIte,List.append_nil,Bool.toNat_false,add_zero] at hiter hval
  rw [hiter]
  simp only [unpairB_pairB,List.reverse_reverse]
  refine ⟨hlen,?_⟩
  have hlt:val acc' < 2 ^ wU.length:=by rw [← hlen];exact q124 acc'
  have hmod1:val acc'=(val (padW wU a)+val (padW wU b)) % 2 ^ wU.length:=by
    have:val (padW wU a)+val (padW wU b)=2 ^ wU.length * c'.toNat+val acc':=by linarith
    rw [this,Nat.mul_add_mod,Nat.mod_eq_of_lt hlt]
  rw [hmod1,q26,q26,Nat.mod_add_mod,Nat.add_mod_mod]
lemma q36 (wU a b:List Bool):(addW wU a b).length=wU.length:=(q180 wU a b).1
lemma q205 (wU a b:List Bool):val (addW wU a b)=(val a+val b) % 2 ^ wU.length :=
  (q180 wU a b).2
lemma q98 (wU a b:List Bool) :
    ((val (addW wU a b):ℤ) ≡ (val a:ℤ)+(val b:ℤ) [ZMOD (2:ℤ) ^ wU.length]):=by
  rw [q205];exact_mod_cast (Nat.mod_modEq (val a+val b) (2 ^ wU.length))
lemma q82 {uw ua ub:List Bool → List Bool} (hw:CPTs uw) (ha:CPTs ua) (hb:CPTs ub) :
    CPTs (fun s=>addW (uw s) (ua s) (ub s)):=by
  have hfin:=q121 6 q192 q193 hw
    (cpt_pairB2 (q13 hw ha) (cpt_pairB2 (q13 hw hb) (cpt_const (pairB [] []))))
  exact cpt_comp (cpt_comp (cpt_comp (cpt_comp hfin cpt_unpairB2) cpt_unpairB2) cpt_unpairB2) q157
def subW (wU a b:List Bool):List Bool:=addW wU a (negW wU b)
lemma q63 (wU a b:List Bool):(subW wU a b).length=wU.length:=q36 wU _ _
lemma q142 (wU a b:List Bool) :
    ((val (subW wU a b):ℤ) ≡ (val a:ℤ) - (val b:ℤ) [ZMOD (2:ℤ) ^ wU.length]):=by
  dsimp only [subW]
  have h1:=q98 wU a (negW wU b)
  have h2:=q113 wU b
  simpa only [sub_eq_add_neg] using h1.trans (Int.ModEq.add_left _ h2)
lemma q83 (wU a b:List Bool) (ha:val a < 2 ^ wU.length) (hge:val b ≤ val a) :
    val (subW wU a b)=val a - val b:=by
  have hmod:=q142 wU a b
  have hlt1:val (subW wU a b) < 2 ^ wU.length:=by rw [← q63 wU a b];exact q124 _
  have hlt2:val a - val b < 2 ^ wU.length:=by omega
  have hcast:((val a - val b:ℕ):ℤ)=(val a:ℤ) - (val b:ℤ):=by omega
  rw [← hcast] at hmod
  have hnat:val (subW wU a b) ≡ val a - val b [MOD 2 ^ wU.length]:=by exact_mod_cast hmod
  rw [Nat.ModEq,Nat.mod_eq_of_lt hlt1,Nat.mod_eq_of_lt hlt2] at hnat
  exact hnat
lemma q148 {uw ua ub:List Bool → List Bool} (hw:CPTs uw) (ha:CPTs ua) (hb:CPTs ub) :
    CPTs (fun s=>subW (uw s) (ua s) (ub s)) :=
  q82 hw ha (q120 hw hb)
def q116 (y:List Bool):List Bool :=
  let wU:=(unpairB y).1
  let r1:=(unpairB y).2
  let bRem:=(unpairB r1).1
  let r2:=(unpairB r1).2
  let aSh:=(unpairB r2).1
  let acc:=(unpairB r2).2
  let acc':=sel (q17 bRem) (padW wU acc) (addW wU acc aSh)
  let aSh':=shl1W wU aSh
  pairB wU (pairB bRem.tail (pairB aSh' acc'))
lemma q186:CPTs q116:=by
  have hw:=cpt_unpairB1
  have hr1:=cpt_unpairB2
  have hb:=cpt_comp hr1 cpt_unpairB1
  have hr2:=cpt_comp hr1 cpt_unpairB2
  have ha:=cpt_comp hr2 cpt_unpairB1
  have hacc:=cpt_comp hr2 cpt_unpairB2
  have hacc':=cpt_sel (cpt_comp hb q35) (q13 hw hacc) (q82 hw hacc ha)
  have ha':=q210 hw ha
  exact cpt_pairB2 hw (cpt_pairB2 (cpt_comp hb cpt_tail) (cpt_pairB2 ha' hacc'))
def mulW (wU a b:List Bool):List Bool :=
  let fin:=q116^[wU.length] (pairB wU (pairB (padW wU b) (pairB (padW wU a) (blank wU))))
  (unpairB (unpairB (unpairB fin).2).2).2
lemma q32 {uw ua ub:List Bool → List Bool} (hw:CPTs uw) (ha:CPTs ua) (hb:CPTs ub) :
    CPTs (fun s=>mulW (uw s) (ua s) (ub s)):=by
  have hfin:=q18 4 q186
    (fun y=>by dsimp only [q116];rw [unpairB_pairB])
    (fun y=>by
      dsimp only [q116]
      set wU:=(unpairB y).1;set r1:=(unpairB y).2
      set bRem:=(unpairB r1).1;set r2:=(unpairB r1).2
      set aSh:=(unpairB r2).1;set acc:=(unpairB r2).2
      have h1:2 * wU.length+r1.length ≤ y.length:=q0 y
      have h2:2 * bRem.length+r2.length ≤ r1.length:=q0 r1
      have h3:2 * aSh.length+acc.length ≤ r2.length:=q0 r2
      rw [q7,q7,q7,q176]
      have hbt:bRem.tail.length ≤ bRem.length:=by cases bRem <;> simp
      have hacc:(sel (q17 bRem) (padW wU acc) (addW wU acc aSh)).length=wU.length:=by
        unfold sel;split_ifs
        · exact q19 _ _
        · exact q36 _ _ _
      omega)
    hw (cpt_pairB2 hw (cpt_pairB2 (q13 hw hb) (cpt_pairB2 (q13 hw ha) (cpt_comp hw cpt_blank))))
  exact q39 (cpt_comp (cpt_comp (cpt_comp hfin cpt_unpairB2) cpt_unpairB2) cpt_unpairB2) (fun _=>rfl)
lemma q102 (wU:List Bool) (k:ℕ):∀ (bRem aSh acc:List Bool),
    bRem.length=k → aSh.length=wU.length → acc.length=wU.length →
    ∃ aSh' acc',
      q116^[k] (pairB wU (pairB bRem (pairB aSh acc))) =
        pairB wU (pairB [] (pairB aSh' acc')) ∧
      acc'.length=wU.length ∧
      val acc' % 2 ^ wU.length=(val acc+val aSh * val bRem) % 2 ^ wU.length:=by
  induction k with
  | zero =>
    intro bRem aSh acc hb _ hacc
    cases bRem
    · exact ⟨aSh,acc,rfl,hacc,by simp [val]⟩
    · simp at hb
  | succ k ih =>
    intro bRem aSh acc hb ha hacc
    cases bRem with
    | nil=>simp at hb
    | cons bb br =>
      rw [Function.iterate_succ_apply]
      have hstep:q116 (pairB wU (pairB (bb :: br) (pairB aSh acc))) =
          pairB wU (pairB br (pairB (shl1W wU aSh) (if bb then addW wU acc aSh else padW wU acc))):=by
        dsimp only [q116]
        simp only [unpairB_pairB,List.tail_cons]
        cases bb <;> rfl
      rw [hstep]
      have hacc1_len:(if bb then addW wU acc aSh else padW wU acc).length=wU.length:=by
        cases bb <;> simp [q36,q19]
      obtain ⟨aSh',acc',hiter,hlen',hval'⟩ :=
        ih br (shl1W wU aSh) (if bb then addW wU acc aSh else padW wU acc)
          (by simpa using hb) (q176 wU aSh) hacc1_len
      refine ⟨aSh',acc',hiter,hlen',?_⟩
      rw [hval',q206]
      have hmod1:val (if bb then addW wU acc aSh else padW wU acc) ≡
          val acc+val aSh * bb.toNat [MOD 2 ^ wU.length]:=by
        cases bb with
        | false =>
          simp only [Bool.false_eq_true,↓reduceIte,Bool.toNat_false,mul_zero,add_zero,q26]
          exact Nat.mod_modEq _ _
        | true =>
          simp only [↓reduceIte,Bool.toNat_true,mul_one,q205]
          exact Nat.mod_modEq _ _
      have hmod2:((2 * val aSh) % 2 ^ wU.length) * val br ≡ (2 * val aSh) * val br [MOD 2 ^ wU.length] :=
        (Nat.mod_modEq _ _).mul_right _
      have hcomb:=hmod1.add hmod2
      have hrew:val acc+val aSh * bb.toNat+2 * val aSh * val br =
          val acc+val aSh * (bb.toNat+2 * val br):=by ring
      rw [hrew] at hcomb
      simpa only [Nat.ModEq,val] using hcomb
lemma q179 (wU a b:List Bool) :
    (mulW wU a b).length=wU.length∧val (mulW wU a b)=(val a * val b) % 2 ^ wU.length:=by
  dsimp only [mulW]
  obtain ⟨aSh',acc',hiter,hlen,hval⟩ :=
    q102 wU wU.length (padW wU b) (padW wU a) (blank wU)
      (q19 wU b) (q19 wU a) (q33 wU)
  rw [hiter]
  simp only [unpairB_pairB]
  refine ⟨hlen,?_⟩
  rw [q37,zero_add,q26,q26] at hval
  have hlt:val acc' < 2 ^ wU.length:=by rw [← hlen];exact q124 acc'
  rw [Nat.mod_eq_of_lt hlt] at hval
  rw [hval,Nat.mod_mul_mod,Nat.mul_mod_mod]
lemma q93 (wU a b:List Bool):(mulW wU a b).length=wU.length:=(q179 wU a b).1
lemma q115 (wU a b:List Bool):val (mulW wU a b)=(val a * val b) % 2 ^ wU.length :=
  (q179 wU a b).2
lemma q55 (wU a b:List Bool) :
    ((val (mulW wU a b):ℤ) ≡ (val a:ℤ) * (val b:ℤ) [ZMOD (2:ℤ) ^ wU.length]):=by
  rw [q115];exact_mod_cast (Nat.mod_modEq (val a * val b) (2 ^ wU.length))
def q87 (l:List Bool):List Bool:=l.dropWhile (fun b => !b)
lemma q159:CPTs q87:=by
  let δ : Bool → Bool → Bool × Option Bool:=fun st b =>
    match st,b with
    | true,b=>(true,some b)
    | false,false=>(false,none)
    | false,true=>(true,some true)
  refine fst_polyTime _ _ _ δ (fun _=>none) false fun s => ?_
  have htrue:∀ l,fstRun δ (fun _=>none) true l=l:=by
    intro l;induction l with | nil=>rfl | cons b r ih=>simp [fstRun,δ,ih]
  have hfalse:∀ l,fstRun δ (fun _=>none) false l=q87 l:=by
    intro l
    induction l with
    | nil=>rfl
    | cons b r ih=>cases b <;> simp [fstRun,δ,q87,htrue,ih]
  exact (hfalse s).symm
def q141 (x:List Bool):List Bool:=(q87 x.reverse).reverse
lemma q167:CPTs q141 :=
  q39 (cpt_comp (cpt_comp q157 q159) q157) (fun _=>rfl)
lemma q109 (x:List Bool):q141 x=(val x).bits:=by
  induction x using List.reverseRecOn with
  | nil=>rfl
  | append_singleton l b ih =>
    dsimp only [q141,q87] at ih ⊢
    rw [List.reverse_append,List.reverse_singleton,List.singleton_append]
    cases b with
    | false =>
      simp only [List.dropWhile_cons,Bool.not_false,↓reduceIte]
      rw [ih,q58]
      simp [val]
    | true =>
      simp only [List.dropWhile_cons,Bool.not_true,Bool.false_eq_true,↓reduceIte,
        List.reverse_cons,List.reverse_reverse]
      have hpos:∀ r:List Bool,(val (r++[true])).bits=r++[true]:=by
        intro r
        induction r with
        | nil=>decide
        | cons c r ihr =>
          have hval:val ((c :: r)++[true])=Nat.bit c (val (r++[true])):=by
            simp only [List.cons_append,val,Nat.bit]
            cases c <;> simp <;> omega
          have hne:val (r++[true])≠0:=by
            rw [q58];simp [val]
          rw [hval,Nat.bits_append_bit _ c (fun h0=>(hne h0).elim),ihr]
          rfl
      exact (hpos l).symm
def q49 (s:List Bool):List Bool:=s.filter id
lemma q150:CPTs q49 :=
  fst_polyTime _ _ _ (fun (_:Unit) (b:Bool)=>((),if b then some true else none))
    (fun _=>none) () fun s=>by
      induction s with
      | nil=>rfl
      | cons b r ih=>cases b <;> simp [fstRun,q49] at ih ⊢ <;> exact ih
def q112 (u:List Bool):List Bool:=if u.length % 2=1 then [true] else []
lemma q137:CPTs q112:=by
  let δ : Bool → Bool → Bool × Option Bool:=fun st _=>(!st,none)
  let fin:Bool → Option Bool:=fun st=>if st then some true else none
  refine fst_polyTime _ _ _ δ fin false fun s => ?_
  have hrun:∀ (st:Bool) (l:List Bool),
      fstRun δ fin st l=if (xor st (decide (l.length % 2=1))) then [true] else []:=by
    intro st l
    induction l generalizing st with
    | nil=>cases st <;> rfl
    | cons _ r ih =>
      simp only [fstRun,δ,List.length_cons,ih]
      cases st <;> by_cases h:r.length % 2=1 <;> simp [h] <;> omega
  simpa [q112] using (hrun false s).symm
def q132 (y:List Bool):List Bool :=
  let wU:=(unpairB y).1
  let r1:=(unpairB y).2
  let base:=(unpairB r1).1
  let acc:=(unpairB r1).2
  pairB wU (pairB base (mulW wU acc base))
lemma q185:CPTs q132:=by
  have hw:=cpt_unpairB1
  have hr1:=cpt_unpairB2
  have hb:=cpt_comp hr1 cpt_unpairB1
  have hacc:=cpt_comp hr1 cpt_unpairB2
  exact cpt_pairB2 hw (cpt_pairB2 hb (q32 hw hacc hb))
def powW (wU baseW eU:List Bool):List Bool :=
  let fin:=q132^[eU.length] (pairB wU (pairB (padW wU baseW) (natW wU [true])))
  (unpairB (unpairB fin).2).2
lemma q202 {uw ub ue:List Bool → List Bool} (hw:CPTs uw) (hb:CPTs ub) (he:CPTs ue) :
    CPTs (fun s=>powW (uw s) (ub s) (ue s)):=by
  have hfin:=q18 6 q185
    (fun y=>by dsimp only [q132];rw [unpairB_pairB])
    (fun y=>by
      dsimp only [q132]
      have h1:=q0 y
      have h2:=q0 (unpairB y).2
      rw [q7,q7,q93]
      omega)
    he (cpt_pairB2 hw (cpt_pairB2 (q13 hw hb) (q50 hw (cpt_const [true]))))
  exact q39 (cpt_comp (cpt_comp hfin cpt_unpairB2) cpt_unpairB2) (fun _=>rfl)
lemma q178 (wU baseW eU:List Bool) :
    (powW wU baseW eU).length=wU.length∧val (powW wU baseW eU)=(val baseW) ^ eU.length % 2 ^ wU.length:=by
  dsimp only [powW]
  have hiter:∀ k,
      ∃ acc,q132^[k] (pairB wU (pairB (padW wU baseW) (natW wU [true]))) =
          pairB wU (pairB (padW wU baseW) acc) ∧
        acc.length=wU.length∧val acc=(val baseW) ^ k % 2 ^ wU.length:=by
    intro k
    induction k with
    | zero =>
      refine ⟨natW wU [true],rfl,q54 _ _,by simp [q114]⟩
    | succ k ih =>
      obtain ⟨acc,h1,hlen,hval⟩:=ih
      rw [Function.iterate_succ_apply',h1]
      dsimp only [q132]
      simp only [unpairB_pairB]
      refine ⟨mulW wU acc (padW wU baseW),rfl,q93 _ _ _,?_⟩
      rw [q115,hval,q26,Nat.mod_mul_mod,Nat.mul_mod_mod,pow_succ]
  obtain ⟨acc,h1,hlen,hval⟩:=hiter eU.length
  rw [h1];simp only [unpairB_pairB];exact ⟨hlen,hval⟩
end MachineBits

open MachineBits

namespace Packed
open PEqualNP.Library Lib.Machines Lib.Universal

-- Indexed loops are adapted from the indexed list loop in
-- e01c7200bf1eeecfb2739fd2504543e799a6d8e7:lean/PEqualNP/Outside/L_lib_1025.lean.
-- The shared arithmetic operations use the corresponding pinned L_meta_32050 helpers.

def left (s : List Bool) : List Bool := (unpairB s).1

def right (s : List Bool) : List Bool := (unpairB s).2

lemma cpLeft {f : List Bool → List Bool} (h : Lib.CPTs f) :
    Lib.CPTs (fun s => left (f s)) := cpt_comp h cpt_unpairB1

lemma cpRight {f : List Bool → List Bool} (h : Lib.CPTs f) :
    Lib.CPTs (fun s => right (f s)) := cpt_comp h cpt_unpairB2

lemma cpCons (b : Bool) {f : List Bool → List Bool} (h : Lib.CPTs f) :
    Lib.CPTs (fun s => b :: f s) := cpt_app2 (cpt_const [b]) h

lemma cpTail {f : List Bool → List Bool} (h : Lib.CPTs f) :
    Lib.CPTs (fun s => (f s).tail) := cpt_comp h cpt_tail

lemma cpTake {f g : List Bool → List Bool} (h : Lib.CPTs f) (hg : Lib.CPTs g) :
    Lib.CPTs (fun s => (g s).take (f s).length) :=
  q39 (q24 h hg) (fun s => q12 (f s) (g s))

lemma cpDrop {f g : List Bool → List Bool} (h : Lib.CPTs f) (hg : Lib.CPTs g) :
    Lib.CPTs (fun s => (g s).drop (f s).length) :=
  q39 (cpt_dropN' h hg) (fun s => q40 (f s) (g s))

def indexed (join : List Bool → List Bool → List Bool → List Bool)
    (f : List Bool → List Bool) (y : List Bool) : List Bool :=
  let cap := left y
  let count := (left (right y)).tail
  let args := left (right (right y))
  let acc := right (right (right y))
  pairB cap (pairB count (pairB args (join cap (f (pairB count (pairB args acc))) acc)))

lemma cpIndexed {join : List Bool → List Bool → List Bool → List Bool}
    (hjoin : ∀ {u v w : List Bool → List Bool}, Lib.CPTs u → Lib.CPTs v → Lib.CPTs w →
      Lib.CPTs (fun s => join (u s) (v s) (w s))) {f : List Bool → List Bool} (hf : Lib.CPTs f) :
    Lib.CPTs (indexed join f) := by
  have hcap := cpLeft cpt_id
  have hcount := cpTail (cpLeft (cpRight cpt_id))
  have hargs := cpLeft (cpRight (cpRight cpt_id))
  have hacc := cpRight (cpRight (cpRight cpt_id))
  exact cpt_pairB2 hcap (cpt_pairB2 hcount (cpt_pairB2 hargs
    (hjoin hcap (cpt_comp (cpt_pairB2 hcount (cpt_pairB2 hargs hacc)) hf) hacc)))

lemma indexed_length {join : List Bool → List Bool → List Bool → List Bool}
    (hjoin : ∀ cap val acc, (join cap val acc).length ≤ cap.length + acc.length)
    (f : List Bool → List Bool) (y : List Bool) :
    (indexed join f y).length ≤ y.length + 3 * (left y).length + 3 := by
  have h1 := unpairB_length y
  have h2 := unpairB_length (right y)
  have h3 := unpairB_length (right (right y))
  have h4 := hjoin (left y)
    (f (pairB (left (right y)).tail (pairB (left (right (right y))) (right (right (right y))))))
    (right (right (right y)))
  have h5 : (left (right y)).tail.length ≤ (left (right y)).length := by simp
  change 2 * (left y).length + (right y).length ≤ y.length at h1
  change 2 * (left (right y)).length + (right (right y)).length ≤ (right y).length at h2
  change 2 * (left (right (right y))).length + (right (right (right y))).length ≤
    (right (right y)).length at h3
  simp only [indexed, pairB_length]
  omega

def runIndexed (join : List Bool → List Bool → List Bool → List Bool)
    (f : List Bool → List Bool) (cap count args acc : List Bool) : List Bool :=
  right (right (right ((indexed join f)^[count.length]
    (pairB cap (pairB (un count.length) (pairB args acc))))))

lemma cpRunIndexed {join : List Bool → List Bool → List Bool → List Bool}
    (hjoin : ∀ {u v w : List Bool → List Bool}, Lib.CPTs u → Lib.CPTs v → Lib.CPTs w →
      Lib.CPTs (fun s => join (u s) (v s) (w s)))
    (hlen : ∀ cap val acc, (join cap val acc).length ≤ cap.length + acc.length)
    {f cap count args acc : List Bool → List Bool}
    (hf : Lib.CPTs f) (hcap : Lib.CPTs cap) (hcount : Lib.CPTs count)
    (hargs : Lib.CPTs args) (hacc : Lib.CPTs acc) :
    Lib.CPTs (fun s => runIndexed join f (cap s) (count s) (args s) (acc s)) := by
  have hinit := cpt_pairB2 hcap (cpt_pairB2 (cpt_comp hcount q89) (cpt_pairB2 hargs hacc))
  have hrun := q18 3 (cpIndexed hjoin hf)
    (fun y => by simp only [indexed, unpairB_pairB, left])
    (indexed_length hlen f) hcount hinit
  exact cpRight (cpRight (cpRight hrun))

lemma indexed_iter (join : List Bool → List Bool → List Bool → List Bool)
    (f : List Bool → List Bool) (cap args : List Bool) (n : ℕ) (acc : List Bool) :
    (indexed join f)^[n] (pairB cap (pairB (un n) (pairB args acc))) =
      pairB cap (pairB [] (pairB args ((List.range n).foldr
        (fun i x => join cap (f (pairB (un i) (pairB args x))) x) acc))) := by
  induction n generalizing acc with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, List.range_succ, List.foldr_append]
    simp only [indexed, left, right, unpairB_pairB, un_succ, List.tail_cons, List.foldr_cons, List.foldr_nil]
    exact ih _

lemma runIndexed_eq (join : List Bool → List Bool → List Bool → List Bool)
    (f : List Bool → List Bool) (cap count args acc : List Bool) :
    runIndexed join f cap count args acc = (List.range count.length).foldr
      (fun i x => join cap (f (pairB (un i) (pairB args x))) x) acc := by
  simp only [runIndexed, indexed_iter, right, unpairB_pairB]

def appendBound (cap val acc : List Bool) : List Bool := val.take cap.length ++ acc

def replaceBound (cap val _ : List Bool) : List Bool := val.take cap.length

lemma appendBound_cpt {u v w : List Bool → List Bool} (hu : Lib.CPTs u) (hv : Lib.CPTs v)
    (hw : Lib.CPTs w) : Lib.CPTs (fun s => appendBound (u s) (v s) (w s)) :=
  cpt_app2 (cpTake hu hv) hw

lemma replaceBound_cpt {u v w : List Bool → List Bool} (hu : Lib.CPTs u) (hv : Lib.CPTs v)
    (_ : Lib.CPTs w) : Lib.CPTs (fun s => replaceBound (u s) (v s) (w s)) := cpTake hu hv

lemma appendBound_length (cap val acc : List Bool) :
    (appendBound cap val acc).length ≤ cap.length + acc.length := by simp [appendBound]

lemma replaceBound_length (cap val acc : List Bool) :
    (replaceBound cap val acc).length ≤ cap.length + acc.length := by simp [replaceBound]

def mapRange (f : List Bool → List Bool) (cap count args : List Bool) : List Bool :=
  runIndexed appendBound (fun s => f (pairB (left s) (left (right s)))) cap count args []

lemma cpMapRange {f cap count args : List Bool → List Bool} (hf : Lib.CPTs f)
    (hcap : Lib.CPTs cap) (hc : Lib.CPTs count) (ha : Lib.CPTs args) :
    Lib.CPTs (fun s => mapRange f (cap s) (count s) (args s)) :=
  cpRunIndexed appendBound_cpt appendBound_length
    (cpt_comp (cpt_pairB2 (cpLeft cpt_id) (cpLeft (cpRight cpt_id))) hf) hcap hc ha (cpt_const [])

lemma mapRange_eq (f : List Bool → List Bool) (cap count args : List Bool)
    (h : ∀ i < count.length, (f (pairB (un i) args)).length ≤ cap.length) :
    mapRange f cap count args = (List.range count.length).flatMap (fun i => f (pairB (un i) args)) := by
  simp only [mapRange, runIndexed_eq, left, right, unpairB_pairB, appendBound]
  have hg (L : List ℕ) (hL : ∀ i ∈ L, i < count.length) :
      L.foldr (fun i x => (f (pairB (un i) args)).take cap.length ++ x) [] =
        L.flatMap (fun i => f (pairB (un i) args)) := by
    induction L with
    | nil => rfl
    | cons i L ih =>
      simp [List.take_of_length_le (h i (hL i (by simp))), ih (fun j hj => hL j (by simp [hj]))]
  exact hg _ (fun i hi => List.mem_range.mp hi)

end Packed


namespace Packed
open PEqualNP.Library Lib.Machines Lib.Universal

def slot (word idx stream : List Bool) : List Bool :=
  (stream.drop (word.length * idx.length)).take word.length

lemma cpSlot {w i s : List Bool → List Bool} (hw : Lib.CPTs w) (hi : Lib.CPTs i) (hs : Lib.CPTs s) :
    Lib.CPTs (fun x => slot (w x) (i x) (s x)) :=
  q39 (cpTake hw (cpDrop (q42 hw hi) hs)) (fun x => by simp [slot, mulU])

lemma slot_flatMap {α : Type*} (L : List α) (f : α → List Bool) (w : List Bool) (i : ℕ)
    (hi : i < L.length) (hw : ∀ a ∈ L, (f a).length = w.length) :
    slot w (un i) (L.flatMap f) = f L[i] := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a L ih =>
    have ha := hw a (by simp)
    have hL : ∀ b ∈ L, (f b).length = w.length := fun b hb => hw b (by simp [hb])
    cases i with
    | zero =>
      simp only [slot, un_length, Nat.mul_zero, List.drop_zero, List.flatMap_cons,
        List.getElem_cons_zero]
      rw [← ha, List.take_left]
    | succ i =>
      simp only [slot, un_length, List.flatMap_cons, List.getElem_cons_succ]
      rw [Nat.mul_succ, Nat.add_comm, ← ha, List.drop_length_add_append, ha]
      simpa only [slot, un_length] using ih i (by simp at hi; omega) hL

def doubleStep (s : List Bool) : List Bool :=
  (right (right s)) ++ (right (right s))

def powerTwo (cap exp : List Bool) : List Bool :=
  runIndexed replaceBound doubleStep cap exp [] (un 1)

lemma powerTwo_cpt {u v : List Bool → List Bool} (hu : Lib.CPTs u) (hv : Lib.CPTs v) :
    Lib.CPTs (fun s => powerTwo (u s) (v s)) := by
  have h := cpRight (cpRight cpt_id)
  exact cpRunIndexed replaceBound_cpt replaceBound_length (cpt_app2 h h) hu hv
    (cpt_const []) (cpt_const [true])

lemma runIndexed_ofListFold (join : List Bool → List Bool → List Bool → List Bool)
    (f : List Bool → List Bool) (cap count args acc : List Bool) {α : Type*}
    (spec : List Bool → α → Prop) (step : ℕ → α → α) (initial : α)
    (hinit : spec acc initial)
    (hstep : ∀ i < count.length, ∀ x a, spec x a →
      spec (join cap (f (pairB (un i) (pairB args x))) x) (step i a)) :
    spec (runIndexed join f cap count args acc) ((List.range count.length).foldr step initial) := by
  rw [runIndexed_eq]
  generalize hL : List.range count.length = L
  have hs : ∀ i ∈ L, i < count.length := by simp [← hL]
  clear hL
  induction L with
  | nil => exact hinit
  | cons i L ih =>
    simp only [List.foldr_cons]
    exact hstep i (hs i (by simp)) _ _ (ih (fun j hj => hs j (by simp [hj])))

lemma powerTwo_eq (cap exp : List Bool) (h : 2 ^ exp.length ≤ cap.length) :
    powerTwo cap exp = un (2 ^ exp.length) := by
  rw [powerTwo, runIndexed_eq]
  generalize hv : List.range exp.length = L
  have hlen : L.length = exp.length := by simp [← hv]
  have hL : L.length ≤ exp.length := hlen.le
  have goal : L.foldr (fun i x => replaceBound cap (doubleStep (pairB (un i) (pairB [] x))) x)
      (un 1) = un (2 ^ L.length) := by
    clear hv hlen
    induction L with
    | nil => rfl
    | cons i L ih =>
      have ht : L.length ≤ exp.length := by simp at hL; omega
      rw [List.foldr_cons, ih ht]
      simp only [doubleStep, right, unpairB_pairB, replaceBound, List.length_cons]
      have he : un (2 ^ L.length) ++ un (2 ^ L.length) = un (2 ^ (L.length+1)) := by
        simp only [un, pow_succ, Nat.mul_two, List.replicate_add]
      rw [he, List.take_of_length_le]
      simpa using (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hL).trans h
  exact goal.trans (congrArg (fun l : ℕ => un (2^l)) hlen)

def joinAdd (w v a : List Bool) : List Bool := addW w v a

lemma cpJoinAdd {u v w : List Bool → List Bool} (hu : Lib.CPTs u) (hv : Lib.CPTs v)
    (hw : Lib.CPTs w) : Lib.CPTs (fun s => joinAdd (u s) (v s) (w s)) := q82 hu hv hw

lemma joinAdd_length (w v a : List Bool) : (joinAdd w v a).length ≤ w.length + a.length := by
  rw [joinAdd, q36]; omega

def sumRange (f : List Bool → List Bool) (w count args : List Bool) : List Bool :=
  runIndexed joinAdd (fun s => f (pairB (left s) (left (right s)))) w count args (blank w)

lemma cpSumRange {f w c a : List Bool → List Bool} (hf : Lib.CPTs f) (hw : Lib.CPTs w)
    (hc : Lib.CPTs c) (ha : Lib.CPTs a) : Lib.CPTs (fun s => sumRange f (w s) (c s) (a s)) :=
  cpRunIndexed cpJoinAdd joinAdd_length
    (cpt_comp (cpt_pairB2 (cpLeft cpt_id) (cpLeft (cpRight cpt_id))) hf) hw hc ha (cpt_comp hw cpt_blank)

lemma sumRange_length (f : List Bool → List Bool) (w count args : List Bool) :
    (sumRange f w count args).length = w.length := by
  simp only [sumRange, runIndexed_eq]
  cases List.range count.length with
  | nil => exact q33 w
  | cons i L => exact q36 _ _ _

def rep (w b : List Bool) (z : ℤ) : Prop := (val b : ℤ) ≡ z [ZMOD (2:ℤ)^w.length]

lemma rep_zero (w : List Bool) : rep w (blank w) 0 := by simp [rep, q37]

lemma rep_nat (w u : List Bool) : rep w (natW w u) (u.length : ℤ) := by
  rw [rep, q114]
  exact_mod_cast (Nat.mod_modEq u.length (2 ^ w.length))

lemma rep_add {w a b : List Bool} {x y : ℤ} (hx : rep w a x) (hy : rep w b y) :
    rep w (addW w a b) (x + y) := (q98 w a b).trans (hx.add hy)

lemma rep_mul {w a b : List Bool} {x y : ℤ} (hx : rep w a x) (hy : rep w b y) :
    rep w (mulW w a b) (x * y) := (q55 w a b).trans (hx.mul hy)

lemma rep_neg {w a : List Bool} {x : ℤ} (hx : rep w a x) :
    rep w (negW w a) (-x) := (q113 w a).trans hx.neg

lemma rep_pow {w a : List Bool} {x : ℤ} (hx : rep w a x) (e : List Bool) :
    rep w (powW w a e) (x ^ e.length) := by
  have h : (val (powW w a e) : ℤ) ≡ (val a : ℤ)^e.length [ZMOD (2:ℤ)^w.length] := by
    rw [(q178 w a e).2]
    exact_mod_cast (Nat.mod_modEq ((val a)^e.length) (2 ^ w.length))
  exact h.trans (hx.pow _)

lemma sumRange_rep (f : List Bool → List Bool) (w count args : List Bool) (z : ℕ → ℤ)
    (h : ∀ i < count.length, rep w (f (pairB (un i) args)) (z i)) :
    rep w (sumRange f w count args) ((List.range count.length).map z).sum := by
  simp only [sumRange, runIndexed_eq, left, right, unpairB_pairB, joinAdd]
  generalize hr : List.range count.length = L
  have hL : ∀ i ∈ L, i < count.length := by simp [← hr]
  clear hr
  induction L with
  | nil => exact rep_zero w
  | cons i L ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    exact rep_add (h i (hL i (by simp))) (ih (fun j hj => hL j (by simp [hj])))

lemma val_eq_of_rep {w b : List Bool} {z : ℕ} (hlen : b.length = w.length)
    (hb : rep w b (z : ℤ)) (hz : z < 2 ^ w.length) : val b = z := by
  have hx : val b < 2 ^ w.length := hlen ▸ q124 b
  have hx' : (val b : ℤ) < (2:ℤ)^w.length := by exact_mod_cast hx
  have hz' : (z : ℤ) < (2:ℤ)^w.length := by exact_mod_cast hz
  unfold rep Int.ModEq at hb
  rw [Int.emod_eq_of_lt (by positivity) hx', Int.emod_eq_of_lt (by positivity) hz'] at hb
  exact_mod_cast hb

def bitFlagAt (i x : List Bool) : List Bool := q17 (x.drop i.length)

lemma cpBitFlagAt {i x : List Bool → List Bool} (hi : Lib.CPTs i) (hx : Lib.CPTs x) :
    Lib.CPTs (fun s => bitFlagAt (i s) (x s)) := cpt_comp (cpDrop hi hx) q35

lemma bitFlagAt_eq (i x : List Bool) : bitFlagAt i x = bflag (x.getD i.length false) := by
  unfold bitFlagAt
  generalize i.length = j
  induction j generalizing x with
  | zero => cases x with | nil => rfl | cons b l => cases b <;> rfl
  | succ j ih => cases x with | nil => rfl | cons b l => exact ih l

end Packed

namespace WordCode

open Lib Lib.Machines Lib.Universal MachineBits Packed

abbrev Word := List Bool

def W {A : Type} (e : A → Word) (out : A → Word) : Prop :=
  ∃ f, CPTs f ∧ ∀ a, f (e a) = out a

abbrev N {A : Type} (e : A → Word) (out : A → Nat) : Prop := W e (un ∘ out)
abbrev B {A : Type} (e : A → Word) (out : A → Bool) : Prop := W e (bflag ∘ out)

lemma ident {A} (e : A → Word) : W e e := ⟨id, cpt_id, fun _ => rfl⟩

lemma const {A} (e : A → Word) (s : Word) : W e (fun _ => s) :=
  ⟨fun _ => s, cpt_const s, fun _ => rfl⟩

lemma eq {A} {e : A → Word} {f g : A → Word} (h : W e f) (he : ∀ a, f a = g a) :
    W e g := by
  obtain ⟨m, hm, hs⟩ := h
  exact ⟨m, hm, fun a => (hs a).trans (he a)⟩

lemma applyWord {A} {e : A → Word} {f : A → Word} {g : Word → Word}
    (h : W e f) (hg : CPTs g) : W e (fun a => g (f a)) := by
  obtain ⟨m, hm, hs⟩ := h
  exact ⟨fun x => g (m x), cpt_comp hm hg, fun a => congrArg g (hs a)⟩

lemma pre {A D} {e : A → Word} {d : D → Word} {p : D → A} {f : A → Word}
    (hp : W d (e ∘ p)) (h : W e f) : W d (f ∘ p) := by
  obtain ⟨m, hm, hs⟩ := h
  exact eq (applyWord hp hm) (fun a => hs (p a))

lemma pair {A} {e : A → Word} {f g : A → Word}
    (hf : W e f) (hg : W e g) : W e (fun a => pairB (f a) (g a)) := by
  obtain ⟨m, hm, me⟩ := hf
  obtain ⟨n, hn, ne⟩ := hg
  exact ⟨_, cpt_pairB2 hm hn, fun a => by rw [me, ne]⟩

lemma app {A} {e : A → Word} {f g : A → Word}
    (hf : W e f) (hg : W e g) : W e (fun a => f a ++ g a) := by
  obtain ⟨m, hm, me⟩ := hf
  obtain ⟨n, hn, ne⟩ := hg
  exact ⟨_, cpt_app2 hm hn, fun a => by rw [me, ne]⟩

lemma cond {A} {e : A → Word} {b : A → Bool} {f g : A → Word}
    (hb : B e b) (hf : W e f) (hg : W e g) : W e (fun a => if b a then f a else g a) := by
  obtain ⟨m, hm, me⟩ := hb
  obtain ⟨n, hn, ne⟩ := hf
  obtain ⟨p, hp, pe⟩ := hg
  refine ⟨_, cpt_sel hm hp hn, fun a => ?_⟩
  rw [me, ne, pe]
  cases h : b a <;> simp [Function.comp_apply, bflag, sel, h]

lemma nonempty {A} {e : A → Word} {f : A → Word}
    (hf : W e f) : B e (fun a => !(f a).isEmpty) := by
  obtain ⟨m, hm, me⟩ := hf
  refine ⟨_, cpt_sel hm (cpt_const []) (cpt_const [true]), fun a => ?_⟩
  rw [me]
  cases h : f a <;> simp [Function.comp_apply, bflag, sel, h]

lemma bit {A} {e : A → Word} {f : A → Word} {i : A → Nat}
    (hf : W e f) (hi : N e i) : B e (fun a => (f a).getD (i a) false) := by
  obtain ⟨m, hm, me⟩ := hf
  obtain ⟨n, hn, ne⟩ := hi
  refine ⟨_, cpBitFlagAt hn hm, fun a => ?_⟩
  rw [bitFlagAt_eq, me, ne]
  simp [un]

lemma nat {A} (e : A → Word) (n : Nat) : N e (fun _ => n) := const e (un n)

lemma flag {A} (e : A → Word) (b : Bool) : B e (fun _ => b) := const e (bflag b)

lemma len {A} {e : A → Word} {f : A → Word} (hf : W e f) :
    N e (fun a => (f a).length) := applyWord hf q89

lemma plus {A} {e : A → Word} {f g : A → Nat} (hf : N e f) (hg : N e g) :
    N e (fun a => f a + g a) := by
  apply eq (app hf hg)
  intro a
  exact (List.replicate_add _ _ _).symm

lemma times {A} {e : A → Word} {f g : A → Nat} (hf : N e f) (hg : N e g) :
    N e (fun a => f a * g a) := by
  obtain ⟨m, hm, me⟩ := hf
  obtain ⟨n, hn, ne⟩ := hg
  exact ⟨_, q42 hm hn, fun a => by simp [mulU, me, ne, un]⟩

lemma minus {A} {e : A → Word} {f g : A → Nat} (hf : N e f) (hg : N e g) :
    N e (fun a => f a - g a) := by
  obtain ⟨m, hm, me⟩ := hf
  obtain ⟨n, hn, ne⟩ := hg
  exact ⟨_, cpDrop hn hm, fun a => by simp [me, ne, un]⟩

lemma lt {A} {e : A → Word} {f g : A → Nat} (hf : N e f) (hg : N e g) :
    B e (fun a => decide (f a < g a)) := by
  apply eq (nonempty (minus hg hf))
  intro a
  change bflag (!(un (g a - f a)).isEmpty) = bflag _
  by_cases h : f a < g a
  · have ne : g a - f a ≠ 0 := by omega
    simp [un, h, ne]
  · simp [un, h, Nat.sub_eq_zero_of_le (Nat.le_of_not_gt h)]

lemma not {A} {e : A → Word} {f : A → Bool} (hf : B e f) :
    B e (fun a => !(f a)) := by
  exact eq (cond hf (const e []) (const e [true])) (fun a => by cases h : f a <;> simp [Function.comp_apply, bflag, h])

lemma and {A} {e : A → Word} {f g : A → Bool} (hf : B e f) (hg : B e g) :
    B e (fun a => f a && g a) := by
  exact eq (cond hf hg (const e [])) (fun a => by cases h : f a <;> simp [Function.comp_apply, bflag, h])

lemma or {A} {e : A → Word} {f g : A → Bool} (hf : B e f) (hg : B e g) :
    B e (fun a => f a || g a) := by
  exact eq (cond hf (const e [true]) hg) (fun a => by cases h : f a <;> simp [Function.comp_apply, bflag, h])

def withIdx {A} (e : A → Word) (p : Nat × A) : Word := pairB (un p.1) (e p.2)

lemma inputIdx {A} (e : A → Word) : N (withIdx e) (Prod.fst : Nat × A → Nat) := by
  exact eq (applyWord (ident _) cpt_unpairB1) (fun a => by simp [withIdx, unpairB_pairB])

lemma inputRest {A} (e : A → Word) : W (withIdx e) (e ∘ Prod.snd) := by
  exact eq (applyWord (ident _) cpt_unpairB2) (fun a => by simp [withIdx, unpairB_pairB])

lemma tabulate {A} {e : A → Word} {n cap : A → Nat} {f : Nat × A → Word}
    (hn : N e n) (hc : N e cap) (hf : W (withIdx e) f)
    (bounded : ∀ a i, i < n a → (f (i, a)).length ≤ cap a) :
    W e (fun a => (List.range (n a)).flatMap (fun i => f (i, a))) := by
  obtain ⟨mn, hmn, en⟩ := hn
  obtain ⟨mc, hmc, ec⟩ := hc
  obtain ⟨mf, hmf, ef⟩ := hf
  refine ⟨_, cpMapRange hmf hmc hmn cpt_id, fun a => ?_⟩
  rw [en, ec, mapRange_eq]
  · simp only [Function.comp_apply, un_length]
    exact congrArg List.flatten (List.map_congr_left (fun i _ => ef (i, a)))
  · intro i hi
    simp only [Function.comp_apply, un_length] at hi ⊢
    exact (congrArg List.length (ef (i, a))).trans_le (bounded a i hi)

lemma existsIdx {A} {e : A → Word} {n : A → Nat} {p : Nat × A → Bool}
    (hn : N e n) (hp : B (withIdx e) p) :
    B e (fun a => (List.range (n a)).any (fun i => p (i, a))) := by
  apply eq (nonempty (tabulate hn (nat e 1) hp (fun a i _ => by cases h : p (i,a) <;> simp [Function.comp_apply, bflag, h])))
  intro a
  simp only [Function.comp_apply]
  generalize List.range (n a) = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases hi : p (i, a)
    · simpa [hi, bflag] using ih
    · simp [hi, bflag]

lemma liftWord {A} {e : A → Word} {f : A → Word} (hf : W e f) :
    W (withIdx e) (fun a : Nat × A => f a.2) := pre (inputRest e) hf

lemma liftN {A} {e : A → Word} {f : A → Nat} (hf : N e f) :
    N (withIdx e) (fun a : Nat × A => f a.2) := liftWord hf

lemma liftB {A} {e : A → Word} {f : A → Bool} (hf : B e f) :
    B (withIdx e) (fun a : Nat × A => f a.2) := liftWord hf

lemma unary_ofB {A} {e : A → Word} {f : A → Bool} (hf : B e f) :
    N e (fun a => (f a).toNat) := by
  exact eq hf (fun a => by cases h : f a <;> simp [Function.comp_apply, h, bflag, un])

lemma boolWord {A} {e : A → Word} {b : A → Bool} (hb : B e b) :
    W e (fun a => [b a]) := by
  exact eq (cond hb (const e [true]) (const e [false]))
    (fun a => by cases h : b a <;> simp [h])

def vector (n : Nat) (f : Nat → Bool) : Word := (List.range n).map f

lemma vector_length (n : Nat) (f : Nat → Bool) : (vector n f).length = n := by
  simp [vector]

lemma vector_bit (n : Nat) (f : Nat → Bool) {i : Nat} (hi : i < n) :
    (vector n f).getD i false = f i := by
  unfold vector List.getD
  rw [List.getElem?_map, List.getElem?_eq_getElem (by simpa only [List.length_range] using hi)]
  simp

lemma vectorCode {A} {e : A → Word} {n : A → Nat} {f : Nat × A → Bool}
    (hn : N e n) (hf : B (withIdx e) f) :
    W e (fun a => vector (n a) (fun i => f (i, a))) := by
  apply eq (tabulate hn (nat e 1) (boolWord hf) (fun _ _ _ => by simp))
  intro a
  unfold vector
  induction List.range (n a) with
  | nil => rfl
  | cons i l ih => simp [ih]

lemma countCode {A} {e : A → Word} {n : A → Nat} {f : Nat × A → Bool}
    (hn : N e n) (hf : B (withIdx e) f) :
    N e (fun a => ((List.range (n a)).filter (fun i => f (i, a))).length) := by
  apply eq (tabulate hn (nat e 1) hf
    (fun a i _ => by cases h : f (i,a) <;> simp [Function.comp_apply, bflag, h]))
  intro a
  simp only [Function.comp_apply]
  generalize List.range (n a) = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.flatMap_cons, List.filter_cons]
    cases h : f (i,a)
    · simpa only [h, bflag, Bool.false_eq_true, if_false, List.nil_append] using ih
    · simpa only [h, bflag, if_true, List.singleton_append, List.length_cons, un_succ] using
        congrArg (List.cons true) ih

def withWord {A} (e : A → Word) (p : A × Word) : Word := pairB (e p.1) p.2

lemma wordArg {A} (e : A → Word) : W (withWord e) (e ∘ Prod.fst) :=
  eq (applyWord (ident _) cpt_unpairB1) (fun a => by simp [withWord, unpairB_pairB])

lemma wordState {A} (e : A → Word) : W (withWord e) (Prod.snd : A × Word → Word) :=
  eq (applyWord (ident _) cpt_unpairB2) (fun a => by simp [withWord, unpairB_pairB])

lemma timesRun {A} {e : A → Word} {n cap : A → Nat} {start : A → Word}
    {next : Nat × (A × Word) → Word}
    (hn : N e n) (hc : N e cap) (hs : W e start)
    (ht : W (withIdx (withWord e)) next) :
    W e (fun a => (List.range (n a)).foldr (fun i s => (next (i, a, s)).take (cap a)) (start a)) := by
  obtain ⟨mn, hmn, en⟩ := hn
  obtain ⟨mc, hmc, ec⟩ := hc
  obtain ⟨ms, hms, es⟩ := hs
  obtain ⟨mt, hmt, et⟩ := ht
  refine ⟨_, cpRunIndexed replaceBound_cpt replaceBound_length hmt hmc hmn cpt_id hms,
    fun a => ?_⟩
  rw [en, ec, es, runIndexed_eq]
  simp only [Function.comp_apply, un_length, replaceBound]
  generalize List.range (n a) = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldr_cons, ih]
    rw [show pairB (un i) (pairB (e a) (List.foldr
      (fun i s => (next (i, a, s)).take (cap a)) (start a) l)) =
      withIdx (withWord e) (i, a, List.foldr
        (fun i s => (next (i, a, s)).take (cap a)) (start a) l) from rfl, et]

lemma equalNat {A} {e : A → Word} {f g : A → Nat} (hf : N e f) (hg : N e g) :
    B e (fun a => decide (f a = g a)) := by
  apply eq (not (or (lt hf hg) (lt hg hf)))
  intro a
  change bflag (!(decide (f a < g a) || decide (g a < f a))) = bflag (decide (f a = g a))
  rcases lt_trichotomy (f a) (g a) with h | h | h
  · simp [h, h.ne, h.asymm]
  · simp [h]
  · simp [h, h.ne.symm, h.asymm]

lemma ifNat {A} {e : A → Word} {b : A → Bool} {f g : A → Nat}
    (hb : B e b) (hf : N e f) (hg : N e g) :
    N e (fun a => if b a then f a else g a) := by
  apply eq (cond hb hf hg)
  intro a
  by_cases h : b a = true <;> simp [Function.comp_apply, h]

lemma minNat {A} {e : A → Word} {f g : A → Nat} (hf : N e f) (hg : N e g) :
    N e (fun a => min (f a) (g a)) := by
  apply eq (ifNat (lt hf hg) hf hg)
  intro a
  by_cases h : f a < g a
  · simp [h, min_eq_left h.le]
  · simp [h, min_eq_right (Nat.le_of_not_gt h)]

def access (width : Nat) (data : Word) (i j : Nat) : Bool :=
  data.getD (width * i + j) false

lemma accessCode {A} {e : A → Word} {w : A → Nat} {s : A → Word} {i j : A → Nat}
    (hw : N e w) (hs : W e s) (hi : N e i) (hj : N e j) :
    B e (fun a => access (w a) (s a) (i a) (j a)) :=
  bit hs (plus (times hw hi) hj)

def growWord (n : Nat) (edges old : Word) : Word :=
  vector n fun v => old.getD v false ||
    (List.range n).any (fun u => old.getD u false && access n edges u v)

lemma growWord_length (n : Nat) (edges old : Word) :
    (growWord n edges old).length = n := vector_length _ _

lemma growCode {A} {e : A → Word} {n : A → Nat} {edges old : A → Word}
    (hn : N e n) (he : W e edges) (ho : W e old) :
    W e (fun a => growWord (n a) (edges a) (old a)) := by
  unfold growWord
  apply vectorCode (f := fun p => (old p.2).getD p.1 false ||
    (List.range (n p.2)).any (fun u => (old p.2).getD u false && access (n p.2) (edges p.2) u p.1)) hn
  apply or (bit (liftWord ho) (inputIdx e))
  apply existsIdx (p := fun p => (old p.2.2).getD p.1 false &&
    access (n p.2.2) (edges p.2.2) p.1 p.2.1) (liftN hn)
  exact and
    (bit (liftWord (liftWord ho)) (inputIdx _))
    (accessCode (liftN (liftN hn)) (liftWord (liftWord he))
      (inputIdx _) (liftN (inputIdx _)))

def reachWord (n u : Nat) (edges : Word) : Word :=
  (growWord n edges)^[n] (vector n fun i => decide (i = u))

lemma reachCode {A} {e : A → Word} {n u : A → Nat} {edges : A → Word}
    (hn : N e n) (hu : N e u) (he : W e edges) :
    W e (fun a => reachWord (n a) (u a) (edges a)) := by
  have start := vectorCode hn (equalNat (inputIdx e) (liftN hu))
  have wn : N (withWord e) (fun p : A × Word => n p.1) := pre (f := un ∘ n) (wordArg e) hn
  have we : W (withWord e) (fun p : A × Word => edges p.1) := pre (wordArg e) he
  have step := liftWord (growCode wn we (wordState e))
  apply eq (timesRun hn hn start step)
  intro a
  unfold reachWord
  simp only [Function.comp_apply]
  let init := vector (n a) (fun i => decide (i = u a))
  have go (L : List Nat) : L.foldr (fun _ s => (growWord (n a) (edges a) s).take (n a)) init =
      (growWord (n a) (edges a))^[L.length] init := by
    induction L with
    | nil => rfl
    | cons i L ih =>
      rw [List.foldr_cons, List.length_cons, Function.iterate_succ_apply', ih]
      exact List.take_of_length_le (growWord_length _ _ _).le
  simpa using go (List.range (n a))

lemma reachWord_correct {n : Nat} (G : SimpleGraph (Fin n)) (edgeBits : Word)
    (hbits : ∀ u v : Fin n, access n edgeBits u.val v.val = true ↔ G.Adj u v)
    (u v : Fin n) :
    (reachWord n u.val edgeBits).getD v.val false = true ↔ G.Reachable u v := by
  classical
  have step (k : Nat) (a : Fin n) :
      ((growWord n edgeBits)^[k] (vector n fun i => decide (i = u.val))).getD a.val false =
        true ↔ a ∈ afterSteps G u k := by
    induction k generalizing a with
    | zero =>
      simp only [Function.iterate_zero, id_eq, vector_bit _ _ a.isLt, decide_eq_true_eq]
      exact ⟨fun e => Finset.mem_singleton.2 (Fin.ext e), fun e =>
        congrArg Fin.val (Finset.mem_singleton.1 e)⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply', growWord, vector_bit _ _ a.isLt]
      rw [afterSteps, Function.iterate_succ_apply', ← afterSteps, expand]
      simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.mem_range,
        Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, ih]
      apply or_congr Iff.rfl
      constructor
      · rintro ⟨i, hi, old, e⟩
        let b : Fin n := ⟨i, hi⟩
        exact ⟨b, (ih b).1 old, (hbits b a).1 e⟩
      · rintro ⟨b, hb, e⟩
        exact ⟨b.val, b.isLt, (ih b).2 hb, (hbits b a).2 e⟩
  exact (step n v).trans (by simpa using reach_bounded G u v)

def readStep (after : Bool) (q : Fin 3) (b : Bool) : Fin 3 × Option Bool :=
  if q = 0 then (if b then 1 else 2, none)
  else if q = 1 then (0, if after then none else some b)
  else (2, if after then some b else none)

def readField (after : Bool) (s : Word) : Word :=
  fstRun (readStep after) (fun _ => none) 0 s

lemma readField_cpt (after : Bool) : CPTs (readField after) := by
  exact fst_polyTime _ _ _ (readStep after) (fun _ => none) 0 (fun _ => rfl)

lemma readField_done (after : Bool) (s : Word) :
    fstRun (readStep after) (fun _ => none) 2 s = if after then s else [] := by
  induction s with
  | nil => cases after <;> rfl
  | cons b s ih => cases after <;> simp [fstRun, readStep] at ih ⊢ <;> exact ih

lemma readField_header (after : Bool) (bits body : Word) :
    readField after (bits.flatMap (fun b => [true, b]) ++ false :: body) =
      if after then body else bits := by
  induction bits with
  | nil =>
    change fstRun (readStep after) (fun _ => none) 2 body = _
    exact readField_done _ _
  | cons b rest ih =>
    change (if after then (none : Option Bool) else some b).toList ++ readField after
      (rest.flatMap (fun b => [true,b]) ++ false :: body) = _
    rw [ih]
    cases after <;> rfl

lemma read_nat (after : Bool) (n : Nat) (s : Word) :
    readField after (PEqualNP.CircuitLowerBounds.encodeNat n ++ s) =
      if after then s else n.bits := by
  simp only [PEqualNP.CircuitLowerBounds.encodeNat, List.append_assoc, List.singleton_append]
  exact readField_header _ _ _

lemma tagWord {A} {e : A → Word} {bits : A → Word} (hb : W e bits) :
    W e (fun a => (bits a).flatMap (fun b => [true, b]) ++ [false]) := by
  apply app _ (const e [false])
  have row : W (withIdx e) (fun p : Nat × A => [true, (bits p.2).getD p.1 false]) :=
    app (const _ [true]) (boolWord (bit (liftWord hb) (inputIdx _)))
  apply eq (tabulate (len hb) (nat e 2) row (fun _ _ _ => by simp))
  intro a
  have he : vector (bits a).length (fun i => (bits a).getD i false) = bits a := by
    apply List.ext_getElem
    · exact vector_length _ _
    · intro i hi hbits
      have eq := vector_bit (bits a).length (fun j => (bits a).getD j false) hbits
      change (vector (bits a).length (fun j => (bits a).getD j false))[i]?.getD false =
        (bits a)[i]?.getD false at eq
      rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hbits] at eq
      exact eq
  calc
    _ = (vector (bits a).length (fun i => (bits a).getD i false)).flatMap (fun b => [true, b]) := by
      rw [vector, List.flatMap_map]
    _ = _ := congrArg (List.flatMap (fun b => [true,b])) he


lemma allIdx {A} {e : A → Word} {n : A → Nat} {p : Nat × A → Bool}
    (hn : N e n) (hp : B (withIdx e) p) :
    B e (fun a => (List.range (n a)).all (fun i => p (i, a))) := by
  apply eq (not (existsIdx hn (not hp)))
  intro a
  simp only [Function.comp_apply]
  induction List.range (n a) with
  | nil => rfl
  | cons i l ih =>
    cases h : p (i,a) <;> simp [h, bflag] at ih ⊢ <;> exact ih

lemma maxNat {A} {e : A → Word} {f g : A → Nat} (hf : N e f) (hg : N e g) :
    N e (fun a => max (f a) (g a)) := by
  apply eq (ifNat (lt hf hg) hg hf)
  intro a
  by_cases h : f a < g a
  · simp [h, max_eq_right h.le]
  · simp [h, max_eq_left (Nat.le_of_not_gt h)]

lemma eqBool {A} {e : A → Word} {f g : A → Bool} (hf : B e f) (hg : B e g) :
    B e (fun a => f a == g a) := by
  apply eq (or (and hf hg) (and (not hf) (not hg)))
  intro a
  cases h : f a <;> cases hg' : g a <;> simp [Function.comp_apply, h, hg']

lemma matrixCode {A} {e : A → Word} {n m : A → Nat} {f : Nat × (Nat × A) → Bool}
    (hn : N e n) (hm : N e m) (hf : B (withIdx (withIdx e)) f) :
    W e (fun a => (List.range (n a)).flatMap
      (fun i => vector (m a) (fun j => f (j, i, a)))) := by
  exact tabulate hn hm (vectorCode (liftN hm) hf) (fun _ _ _ => by simp [vector])

lemma range_filter_length (n k : Nat) :
    ((List.range n).filter (fun i => decide (i < k))).length = min n k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : n < k
    · simp [h, min_eq_left (Nat.le_of_lt h), min_eq_left (Nat.succ_le_of_lt h)]
    · simp [h, min_eq_right (by omega : k ≤ n), min_eq_right (by omega : k ≤ n+1)]

lemma divide {A} {e : A → Word} {f g : A → Nat} (hf : N e f) (hg : N e g) :
    N e (fun a => f a / g a) := by
  let p (i : Nat) (a : A) := decide (0 < g a) && !(decide (f a < (i + 1) * g a))
  have bp : B (withIdx e) (fun i => p i.1 i.2) := by
    apply and (lt (nat _ 0) (liftN hg))
    exact not (lt (liftN hf) (times (plus (inputIdx _) (nat _ 1)) (liftN hg)))
  apply eq (countCode hf bp)
  intro a
  apply congrArg un
  by_cases z : g a = 0
  · simp [p, z]
  · have hp : ∀ i, p i a = decide (i < f a / g a) := by
      intro i
      have ne : 0 < g a := Nat.pos_of_ne_zero z
      apply Bool.eq_iff_iff.2
      simp only [p, ne, decide_true, Bool.true_and, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq, Nat.not_lt]
      rw [← Nat.le_div_iff_mul_le ne]
      exact Nat.succ_le_iff
    simpa only [hp, range_filter_length, min_eq_right (Nat.div_le_self _ _)]


lemma closureCode {A} {e : A → Word} {n : A → Nat} {edges : A → Word}
    (hn : N e n) (he : W e edges) :
    W e (fun a => (List.range (n a)).flatMap (fun u => reachWord (n a) u (edges a))) := by
  apply tabulate hn hn (reachCode (liftN hn) (inputIdx _) (liftWord he))
  intro a i _
  unfold reachWord
  cases h : n a with
  | zero => simp [vector, h]
  | succ k => rw [Function.iterate_succ_apply', growWord_length]

lemma closure_bit {n : Nat} (G : SimpleGraph (Fin n)) (edgeBits : Word)
    (hbits : ∀ u v : Fin n, access n edgeBits u.val v.val = true ↔ G.Adj u v)
    (u v : Fin n) :
    access n ((List.range n).flatMap (fun i => reachWord n i edgeBits)) u.val v.val = true ↔
      G.Reachable u v := by
  have size (i : Nat) : (reachWord n i edgeBits).length = n := by
    unfold reachWord
    cases n with
    | zero => rfl
    | succ k => rw [Function.iterate_succ_apply', growWord_length]
  have eq := slot_flatMap (List.range n) (fun i => reachWord n i edgeBits) (un n)
    u.val (by simpa using u.isLt) (fun i _ => by rw [size, un_length])
  simp only [List.getElem_range] at eq
  have get := congrArg (fun s : Word => s.getD v.val false) eq
  rw [slot, un_length, un_length, List.getD, List.getElem?_take_of_lt v.isLt,
    List.getElem?_drop] at get
  rw [access, List.getD, get]
  exact reachWord_correct G edgeBits hbits u v

def graphMatrix (n : Nat) (x : Word) : Word :=
  (List.range n).flatMap fun u => vector n fun v =>
    let a := min u v
    let b := max u v
    !decide (u = v) && x.getD (a * (2 * n - a - 1) / 2 + (b - a - 1)) false

lemma graphMatrixCode {A} {e : A → Word} {n : A → Nat} {x : A → Word}
    (hn : N e n) (hx : W e x) : W e (fun p => graphMatrix (n p) (x p)) := by
  let bnd := withIdx (withIdx e)
  have hu : N bnd (fun p : Nat × Nat × A => p.2.1) := liftN (inputIdx e)
  have hv : N bnd (fun p : Nat × Nat × A => p.1) := inputIdx _
  have nn := liftN (liftN hn)
  have xx := liftWord (liftWord hx)
  have lo := minNat hu hv
  have hi := maxNat hu hv
  have idx := plus (divide (times lo (minus (minus (times (nat bnd 2) nn) lo) (nat bnd 1)))
    (nat bnd 2)) (minus (minus hi lo) (nat bnd 1))
  unfold graphMatrix
  apply matrixCode (f := fun p : Nat × Nat × A =>
    let a := min p.2.1 p.1
    let b := max p.2.1 p.1
    !decide (p.2.1 = p.1) && (x p.2.2).getD (a * (2 * n p.2.2 - a - 1) / 2 + (b - a - 1)) false) hn hn
  exact and (not (equalNat hu hv)) (bit xx idx)

def commonMask (n : Nat) (graph : Word) (a b : Nat) : Word :=
  vector n (fun u => !(access n graph a u) && !(access n graph b u))

lemma commonMaskCode {A} {e : A → Word} {n a b : A → Nat} {g : A → Word}
    (nn : N e n) (gg : W e g) (aa : N e a) (bb : N e b) :
    W e (fun p => commonMask (n p) (g p) (a p) (b p)) := by
  unfold commonMask
  apply vectorCode (f := fun p : Nat × A => !(access (n p.2) (g p.2) (a p.2) p.1) &&
    !(access (n p.2) (g p.2) (b p.2) p.1)) nn
  exact and (not (accessCode (liftN nn) (liftWord gg) (liftN aa) (inputIdx e)))
    (not (accessCode (liftN nn) (liftWord gg) (liftN bb) (inputIdx e)))

def maskDegree (n : Nat) (graph set : Word) (u : Nat) : Nat :=
  ((List.range n).filter (fun v => set.getD v false && access n graph u v)).length

lemma maskDegreeCode {A} {e : A → Word} {n u : A → Nat} {g s : A → Word}
    (nn : N e n) (gg : W e g) (ss : W e s) (uu : N e u) :
    N e (fun p => maskDegree (n p) (g p) (s p) (u p)) := by
  unfold maskDegree
  exact countCode (f := fun p : Nat × A => (s p.2).getD p.1 false &&
    access (n p.2) (g p.2) (u p.2) p.1) nn
    (and (bit (liftWord ss) (inputIdx e))
      (accessCode (liftN nn) (liftWord gg) (liftN uu) (inputIdx e)))

def trimMask (n h : Nat) (graph set : Word) : Word :=
  vector n fun u => set.getD u false && decide (maskDegree n graph set u < h)

lemma trimMaskCode {A} {e : A → Word} {n h : A → Nat} {g s : A → Word}
    (nn : N e n) (hh : N e h) (gg : W e g) (ss : W e s) :
    W e (fun p => trimMask (n p) (h p) (g p) (s p)) := by
  unfold trimMask
  apply vectorCode (f := fun p : Nat × A => (s p.2).getD p.1 false &&
    decide (maskDegree (n p.2) (g p.2) (s p.2) p.1 < h p.2)) nn
  exact and (bit (liftWord ss) (inputIdx e))
    (lt (maskDegreeCode (liftN nn) (liftWord gg) (liftWord ss) (inputIdx e)) (liftN hh))

def candidateMask (n h : Nat) (graph : Word) (a b : Nat) : Word :=
  if h = 0 then commonMask n graph a a else trimMask n h graph (commonMask n graph a b)

lemma candidateMaskCode {A} {e : A → Word} {n h a b : A → Nat} {g : A → Word}
    (nn : N e n) (hh : N e h) (gg : W e g) (aa : N e a) (bb : N e b) :
    W e (fun p => candidateMask (n p) (h p) (g p) (a p) (b p)) := by
  apply eq (cond (equalNat hh (nat e 0)) (commonMaskCode nn gg aa aa)
    (trimMaskCode nn hh gg (commonMaskCode nn gg aa bb)))
  intro p
  simp [candidateMask]

def maskCard (n : Nat) (s : Word) : Nat :=
  ((List.range n).filter fun u => s.getD u false).length

lemma maskCardCode {A} {e : A → Word} {n : A → Nat} {s : A → Word}
    (nn : N e n) (ss : W e s) : N e (fun p => maskCard (n p) (s p)) :=
  countCode (f := fun p : Nat × A => (s p.2).getD p.1 false) nn (bit (liftWord ss) (inputIdx e))

def goodMask (n h : Nat) (g s : Word) : Bool :=
  decide (max 1 (2 * h) ≤ maskCard n s) &&
    (List.range n).all (fun u => if s.getD u false then decide (maskDegree n g s u = 0)
      else decide (0 < maskDegree n g s u))

lemma goodMaskCode {A} {e : A → Word} {n h : A → Nat} {g s : A → Word}
    (nn : N e n) (hh : N e h) (gg : W e g) (ss : W e s) :
    B e (fun p => goodMask (n p) (h p) (g p) (s p)) := by
  unfold goodMask
  have enough := not (lt (maskCardCode nn ss) (maxNat (nat e 1) (times (nat e 2) hh)))
  have en : B e (fun p => decide (max 1 (2 * h p) ≤ maskCard (n p) (s p))) := by
    apply eq enough
    intro p
    change bflag (!decide (maskCard (n p) (s p) < max 1 (2 * h p))) = _
    apply congrArg bflag
    apply Bool.eq_iff_iff.2
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt, decide_eq_true_eq]
  apply and en
  apply allIdx (p := fun p : Nat × A => if (s p.2).getD p.1 false then
    decide (maskDegree (n p.2) (g p.2) (s p.2) p.1 = 0)
    else decide (0 < maskDegree (n p.2) (g p.2) (s p.2) p.1)) nn
  have dd := maskDegreeCode (liftN nn) (liftWord gg) (liftWord ss) (inputIdx e)
  apply eq (cond (bit (liftWord ss) (inputIdx e)) (equalNat dd (nat _ 0)) (lt (nat _ 0) dd))
  intro p
  simp only [Function.comp_apply]
  cases b : (s p.2).getD p.1 false <;> simp [b]

lemma binaryNat {A} {e : A → Word} {n : A → Nat} (hn : N e n) :
    W e (fun a => (n a).bits) := by
  apply eq (applyWord hn q41)
  intro a
  rw [q71]
  simp [un]

lemma binaryMul {A} {e : A → Word} {cap : A → Nat} {f g : A → Word}
    (hc : N e cap) (hf : W e f) (hg : W e g) :
    W e (fun a => mulW (un (cap a)) (f a) (g a)) := by
  obtain ⟨m, hm, me⟩ := hc
  obtain ⟨l, hl, le⟩ := hf
  obtain ⟨r, hr, re⟩ := hg
  exact ⟨_, q32 hm hl hr, fun a => by rw [me, le, re]; rfl⟩

def factorialWord (w q : Nat) : Word :=
  (List.range q).foldr (fun i s => mulW (un w) (i+1).bits s) [true]

lemma factorialWordCode {A} {e : A → Word} {w q : A → Nat} (hw : N e w) (hq : N e q) :
    W e (fun a => factorialWord (w a) (q a)) := by
  have ww : N (withWord e) (fun p : A × Word => w p.1) :=
    pre (f := un ∘ w) (wordArg e) hw
  have step := binaryMul (liftN ww) (binaryNat (plus (inputIdx _) (nat _ 1)))
    (liftWord (wordState e))
  apply eq (timesRun hq hw (const e [true]) step)
  intro a
  unfold factorialWord
  induction List.range (q a) with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldr_cons, List.foldr_cons, ih, List.take_of_length_le]
    simp [q93, un]

lemma factorialWord_val (w q : Nat) (hw : 0 < w) :
    val (factorialWord w q) = q.factorial % (2 ^ w) := by
  have fold (l : List Nat) (s : Word) :
      val (l.foldr (fun i a => mulW (un w) (i+1).bits a) s) =
        ((l.map fun i => i+1).prod * val s) % 2 ^ w
      ∨ l = [] := by
    induction l with
    | nil => exact Or.inr rfl
    | cons i l ih =>
      left
      rw [List.foldr_cons, q115, q194, un_length, List.map_cons, List.prod_cons]
      rcases ih with hv | he
      · rw [hv, Nat.mul_mod_mod, Nat.mul_assoc]
      · simp [he]
  have pr (n : Nat) : ((List.range n).map fun i => i + 1).prod = n.factorial := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.prod_append, ih, Nat.factorial_succ]
      simp [Nat.mul_comm]
  unfold factorialWord
  rcases fold (List.range q) [true] with he | he
  · rw [he, pr]
    simp [val]
  · have eq : q = 0 := by simpa using congrArg List.length he
    have lt : 1 < 2 ^ w := one_lt_pow₀ (by decide) hw.ne'
    simp [eq, val, Nat.mod_eq_of_lt lt]

lemma factorialWord_correct (q : Nat) :
    val (factorialWord (q*q+1) q) = q.factorial := by
  rw [factorialWord_val _ _ (by omega)]
  refine Nat.mod_eq_of_lt ((Nat.factorial_le_pow q).trans_lt ?_)
  have b : q ^ q ≤ (2 ^ q) ^ q :=
    Nat.pow_le_pow_left ((show q < 2 ^ q from Nat.lt_two_pow_self)).le _
  rw [← pow_mul] at b
  exact b.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))

def tallyBits (q t : Nat) : Word :=
  if t = 0 then [] else blank (un (t-1)) ++ factorialWord (q*q+1) q

lemma tallyBits_val (q t : Nat) : val (tallyBits q t) = fromTally q t := by
  unfold tallyBits fromTally
  split
  · rfl
  · rw [q58, q37, q33, un_length, zero_add, factorialWord_correct]

lemma tallyOutputCode {A} {e : A → Word} {q t : A → Nat}
    (hq : N e q) (ht : N e t) :
    W e (fun a => PEqualNP.CircuitLowerBounds.encodeNat (fromTally (q a) (t a))) := by
  have factorial := factorialWordCode (plus (times hq hq) (nat e 1)) hq
  have shift := applyWord (minus ht (nat e 1)) cpt_blank
  have bits : W e (fun a => tallyBits (q a) (t a)) := by
    apply eq (cond (equalNat ht (nat e 0)) (const e []) (app shift factorial))
    intro a
    simp [tallyBits]
  exact eq (tagWord (applyWord bits q167)) (fun a => by
    rw [q109, tallyBits_val]
    rfl)

def sameWord (a b : Word) : Bool :=
  decide (a.length = b.length) &&
    (List.range a.length).all (fun i => a.getD i false == b.getD i false)

lemma sameWordCode {A} {e : A → Word} {a b : A → Word} (ha : W e a) (hb : W e b) :
    B e (fun p => sameWord (a p) (b p)) := by
  unfold sameWord
  apply and (equalNat (len ha) (len hb))
  exact allIdx (p := fun p : Nat × A => (a p.2).getD p.1 false == (b p.2).getD p.1 false)
    (len ha) (eqBool (bit (liftWord ha) (inputIdx e)) (bit (liftWord hb) (inputIdx e)))

lemma sameWord_eq (a b : Word) : sameWord a b = true ↔ a = b := by
  unfold sameWord
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨sz, data⟩
    apply List.ext_getElem sz
    intro i hi hj
    have he := data i hi
    simpa only [List.getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
      Option.getD_some] using he
  · rintro rfl
    simp

lemma modCode {A} {e : A → Word} {i n : A → Nat} (hi : N e i) (hn : N e n) :
    N e (fun p => i p % n p) := by
  apply eq (minus hi (times hn (divide hi hn)))
  intro p
  apply congrArg un
  change i p - n p * (i p / n p) = i p % n p
  have he := Nat.mod_add_div (i p) (n p)
  omega

def rawMask (n h : Nat) (g : Word) (i : Nat) : Word :=
  candidateMask n h g (i / n) (i % n)

lemma rawMaskCode {A} {e : A → Word} {n h i : A → Nat} {g : A → Word}
    (nn : N e n) (hh : N e h) (gg : W e g) (ii : N e i) :
    W e (fun p => rawMask (n p) (h p) (g p) (i p)) :=
  candidateMaskCode nn hh gg (divide ii nn) (modCode ii nn)

def keepMask (n h : Nat) (g : Word) (i : Nat) : Bool :=
  goodMask n h g (rawMask n h g i) &&
    !(List.range i).any (fun j => sameWord (rawMask n h g j) (rawMask n h g i))

lemma keepMaskCode {A} {e : A → Word} {n h i : A → Nat} {g : A → Word}
    (nn : N e n) (hh : N e h) (gg : W e g) (ii : N e i) :
    B e (fun p => keepMask (n p) (h p) (g p) (i p)) := by
  unfold keepMask
  have raw := rawMaskCode nn hh gg ii
  apply and (goodMaskCode nn hh gg raw)
  apply not
  exact existsIdx (p := fun p : Nat × A => sameWord (rawMask (n p.2) (h p.2) (g p.2) p.1)
    (rawMask (n p.2) (h p.2) (g p.2) (i p.2))) ii
    (sameWordCode (rawMaskCode (liftN nn) (liftN hh) (liftWord gg) (inputIdx e)) (liftWord raw))

def packedCandidates (n h : Nat) (g : Word) : Word :=
  (List.range (n*n)).flatMap fun i =>
    if keepMask n h g i then rawMask n h g i else []

lemma candidateMask_length (n h : Nat) (g : Word) (a b : Nat) :
    (candidateMask n h g a b).length = n := by
  unfold candidateMask
  split <;> simp only [commonMask, trimMask, vector_length]

lemma packedCandidatesCode {A} {e : A → Word} {n h : A → Nat} {g : A → Word}
    (nn : N e n) (hh : N e h) (gg : W e g) :
    W e (fun p => packedCandidates (n p) (h p) (g p)) := by
  unfold packedCandidates
  apply tabulate (f := fun p : Nat × A => if keepMask (n p.2) (h p.2) (g p.2) p.1
    then rawMask (n p.2) (h p.2) (g p.2) p.1 else []) (times nn nn) nn
  · exact cond (keepMaskCode (liftN nn) (liftN hh) (liftWord gg) (inputIdx e))
      (rawMaskCode (liftN nn) (liftN hh) (liftWord gg) (inputIdx e)) (const _ [])
  · intro p i _
    split <;> simp [rawMask, candidateMask_length]

def candidateRows (n h : Nat) (g : Word) : List Word :=
  ((List.range (n*n)).filter (keepMask n h g)).map (rawMask n h g)

lemma packedCandidates_rows (n h : Nat) (g : Word) :
    packedCandidates n h g = (candidateRows n h g).flatten := by
  unfold packedCandidates candidateRows
  induction List.range (n*n) with
  | nil => rfl
  | cons i l ih =>
    cases hh : keepMask n h g i <;> simp [hh, ih]

lemma candidateRows_nodup (n h : Nat) (g : Word) : (candidateRows n h g).Nodup := by
  unfold candidateRows
  apply List.Nodup.map_on
  · intro i hi j hj e
    rcases lt_trichotomy i j with lt | eq | gt
    · have no := (List.mem_filter.1 hj).2
      simp only [keepMask, Bool.and_eq_true, Bool.not_eq_true'] at no
      have yes : (List.range j).any (fun k => sameWord (rawMask n h g k) (rawMask n h g j)) = true :=
        List.any_eq_true.2 ⟨i, List.mem_range.2 lt, (sameWord_eq _ _).2 e⟩
      simp [yes] at no
    · exact eq
    · have no := (List.mem_filter.1 hi).2
      simp only [keepMask, Bool.and_eq_true, Bool.not_eq_true'] at no
      have yes : (List.range i).any (fun k => sameWord (rawMask n h g k) (rawMask n h g i)) = true :=
        List.any_eq_true.2 ⟨j, List.mem_range.2 gt, (sameWord_eq _ _).2 e.symm⟩
      simp [yes] at no
  · exact List.nodup_range.filter _

lemma candidateRows_mem (n h : Nat) (g : Word) (s : Word) :
    s ∈ candidateRows n h g ↔ ∃ i < n*n, rawMask n h g i = s ∧ goodMask n h g s = true := by
  unfold candidateRows
  constructor
  · intro mem
    obtain ⟨i, hi, eq⟩ := List.mem_map.1 mem
    obtain ⟨hi', pass⟩ := List.mem_filter.1 hi
    have good : goodMask n h g (rawMask n h g i) = true := by
      simpa only [keepMask, Bool.and_eq_true] using (show goodMask n h g (rawMask n h g i) = true from
        by simp only [keepMask, Bool.and_eq_true] at pass; exact pass.1)
    exact ⟨i, List.mem_range.1 hi', eq, eq ▸ good⟩
  · rintro ⟨i, hi, eq, ok⟩
    have existsAny : ∃ j, rawMask n h g j = s := ⟨i, eq⟩
    let j := Nat.find existsAny
    have jm : rawMask n h g j = s := Nat.find_spec existsAny
    have jl : j ≤ i := Nat.find_min' existsAny eq
    apply List.mem_map.2
    refine ⟨j, List.mem_filter.2 ⟨List.mem_range.2 (jl.trans_lt hi), ?_⟩, jm⟩
    unfold keepMask
    rw [jm, ok, Bool.true_and, Bool.not_eq_true']
    by_contra! any
    have yes : (List.range j).any (fun k => sameWord (rawMask n h g k) s) = true := by
      cases e : (List.range j).any (fun k => sameWord (rawMask n h g k) s) <;> simp_all
    obtain ⟨k, hk, he⟩ := List.any_eq_true.1 yes
    exact Nat.find_min existsAny (List.mem_range.1 hk) ((sameWord_eq _ _).1 he)

def readMask (n : Nat) (s : Word) : Finset (Fin n) :=
  Finset.univ.filter fun v => s.getD v.val false = true

lemma mem_readMask {n : Nat} {s : Word} {v : Fin n} :
    v ∈ readMask n s ↔ s.getD v.val false = true := by simp [readMask]

lemma matrix_bit (n m : Nat) (f : Nat → Nat → Bool) {u v : Nat} (hu : u < n) (hv : v < m) :
    access m ((List.range n).flatMap fun i => vector m (f i)) u v = f u v := by
  have eq := slot_flatMap (List.range n) (fun i => vector m (f i)) (un m)
    u (by simpa using hu) (fun i _ => by rw [vector_length, un_length])
  simp only [List.getElem_range] at eq
  have get := congrArg (fun s : Word => s.getD v false) eq
  rw [slot, un_length, un_length, List.getD, List.getElem?_take_of_lt hv, List.getElem?_drop] at get
  rw [access, List.getD, get]
  exact vector_bit _ _ hv

lemma graphMatrix_bit (n : Nat) (x : Word) (u v : Fin n) :
    access n (graphMatrix n x) u.val v.val = true ↔ adjacency n x u v := by
  unfold graphMatrix
  rw [matrix_bit _ _ _ u.isLt v.isLt]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, adjacency]
  exact and_congr (not_congr Fin.ext_iff.symm) Iff.rfl

lemma read_common (n : Nat) (x : Word) (a b : Fin n) :
    readMask n (commonMask n (graphMatrix n x) a.val b.val) =
      common (adjacency n x) a b := by
  ext u
  rw [mem_readMask, commonMask, vector_bit _ _ u.isLt, mem_common]
  simp only [Bool.and_eq_true, Bool.not_eq_true']
  have ea := graphMatrix_bit n x a u
  have eb := graphMatrix_bit n x b u
  cases xa : access n (graphMatrix n x) a.val u.val <;>
    cases xb : access n (graphMatrix n x) b.val u.val <;> simp_all

lemma count_finite (n : Nat) (f : Nat → Bool) :
    ((List.range n).filter f).length =
      ((Finset.univ : Finset (Fin n)).filter fun u => f u.val = true).card := by
  have nodup : ((List.range n).filter f).Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup nodup]
  apply Finset.card_bij
    (fun u hu => (⟨u, List.mem_range.1 (List.mem_filter.1 (List.mem_toFinset.1 hu)).1⟩ : Fin n))
  · intro u hu
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (List.mem_filter.1 (List.mem_toFinset.1 hu)).2⟩
  · intro u _ v _ he
    exact congrArg Fin.val he
  · intro v hv
    exact ⟨v.val, List.mem_toFinset.2
      (List.mem_filter.2 ⟨List.mem_range.2 v.isLt, (Finset.mem_filter.1 hv).2⟩), rfl⟩

lemma read_degree (n : Nat) (x s : Word) (u : Fin n) :
    maskDegree n (graphMatrix n x) s u.val =
      (hits (adjacency n x) (readMask n s) u).card := by
  unfold maskDegree
  rw [count_finite]
  congr 1
  ext v
  simp only [mem_hits, mem_readMask, Finset.mem_filter, Finset.mem_univ, true_and,
    Bool.and_eq_true, graphMatrix_bit]

lemma read_trim (n h : Nat) (x s : Word) :
    readMask n (trimMask n h (graphMatrix n x) s) =
      trim (adjacency n x) h (readMask n s) := by
  ext v
  rw [mem_readMask, trimMask, vector_bit _ _ v.isLt, mem_trim]
  simp only [Bool.and_eq_true, decide_eq_true_eq, mem_readMask, read_degree]

lemma read_candidate (n h : Nat) (x : Word) (a b : Fin n) :
    readMask n (candidateMask n h (graphMatrix n x) a.val b.val) =
      if h = 0 then common (adjacency n x) a a
      else trim (adjacency n x) h (common (adjacency n x) a b) := by
  unfold candidateMask
  split <;> simp only [read_common, read_trim]

lemma read_good (n h : Nat) (x s : Word) :
    goodMask n h (graphMatrix n x) s = true ↔
    max 1 (2*h) ≤ (readMask n s).card ∧ Independent (adjacency n x) (readMask n s) ∧
      ∀ v ∉ readMask n s, ∃ u ∈ readMask n s, adjacency n x v u := by
  unfold goodMask maskCard
  rw [count_finite]
  change (decide (max 1 (2*h) ≤ (readMask n s).card) &&
    (List.range n).all _) = true ↔ _
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  apply and_congr Iff.rfl
  constructor
  · intro test
    constructor
    · intro v hv u hu adj
      have t := test v.val v.isLt
      rw [if_pos (mem_readMask.1 hv), decide_eq_true_eq, read_degree] at t
      exact (Finset.card_pos.2 ⟨u, (mem_hits _).2 ⟨hu, adj⟩⟩).ne' t
    · intro v hv
      have t := test v.val v.isLt
      rw [if_neg (fun e => hv (mem_readMask.2 e)), decide_eq_true_eq, read_degree] at t
      obtain ⟨u, hu⟩ := Finset.card_pos.1 t
      exact ⟨u, (mem_hits _).1 hu⟩
  · rintro ⟨ind, extend⟩ i hi
    let v : Fin n := ⟨i, hi⟩
    by_cases t : s.getD i false = true
    · rw [if_pos t, decide_eq_true_eq, show maskDegree n (graphMatrix n x) s i =
          (hits (adjacency n x) (readMask n s) v).card from read_degree _ _ _ v]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro u hu
      exact ind v (mem_readMask.2 t) u (mem_hits _ |>.1 hu).1 (mem_hits _ |>.1 hu).2
    · rw [if_neg t, decide_eq_true_eq, show maskDegree n (graphMatrix n x) s i =
          (hits (adjacency n x) (readMask n s) v).card from read_degree _ _ _ v]
      obtain ⟨u, hu, e⟩ := extend v (fun m => t (mem_readMask.1 m))
      exact Finset.card_pos.2 ⟨u, (mem_hits _).2 ⟨hu, e⟩⟩

lemma candidateRows_covers (n h : Nat) (x : Word) :
    (((candidateRows n h (graphMatrix n x)).map (readMask n)).toFinset) =
      candidates (adjacency n x) h := by
  classical
  ext s
  constructor
  · intro hs
    obtain ⟨w, hw, eq⟩ := List.mem_map.1 (List.mem_toFinset.1 hs)
    obtain ⟨i, hi, er, ok⟩ := (candidateRows_mem _ _ _ _).1 hw
    have npos : 0 < n := by cases n <;> simp_all
    let a : Fin n := ⟨i / n, (Nat.div_lt_iff_lt_mul npos).2 (by simpa [Nat.mul_comm] using hi)⟩
    let b : Fin n := ⟨i % n, Nat.mod_lt _ npos⟩
    have mask : readMask n w = if h = 0 then common (adjacency n x) a a
        else trim (adjacency n x) h (common (adjacency n x) a b) := by
      rw [← er]
      exact read_candidate n h x a b
    exact (candidate_iff _ _ _).2 ⟨⟨a,b,mask.symm.trans eq⟩, eq ▸ (read_good n h x w).1 ok⟩
  · intro hs
    obtain ⟨⟨a,b,eq⟩, ok⟩ := (candidate_iff _ _ _).1 hs
    let j := a.val * n + b.val
    have jlt : j < n*n := by
      have bound := Nat.mul_le_mul_right n (show a.val+1 ≤ n by omega)
      dsimp [j]
      rw [Nat.add_mul, one_mul] at bound
      omega
    have q : j / n = a.val := by
      have pos : 0 < n := by omega
      simp [j, Nat.add_comm, Nat.mul_comm a.val n, Nat.add_mul_div_left _ _ pos,
        Nat.div_eq_of_lt b.isLt]
    have r : j % n = b.val := by simp [j, Nat.mul_comm a.val n, Nat.mod_eq_of_lt b.isLt]
    have same : readMask n (rawMask n h (graphMatrix n x) j) = s := by
      rw [rawMask, q, r]
      exact (read_candidate n h x a b).trans eq
    apply List.mem_toFinset.2
    apply List.mem_map.2
    refine ⟨_, (candidateRows_mem _ _ _ _).2 ⟨j, jlt, rfl, (read_good _ _ _ _).2 ?_⟩, same⟩
    exact same.symm ▸ ok

def gridWord (n m : Nat) (f : Nat → Nat → Bool) : Word :=
  (List.range n).flatMap fun i => vector m (f i)

lemma gridCode {A} {e : A → Word} {n m : A → Nat} {f : A → Nat → Nat → Bool}
    (hn : N e n) (hm : N e m)
    (hf : B (withIdx (withIdx e)) (fun p => f p.2.2 p.2.1 p.1)) :
    W e (fun p => gridWord (n p) (m p) (f p)) :=
  matrixCode (f := fun p => f p.2.2 p.2.1 p.1) hn hm hf

def countAt (n m : Nat) (cells : Word) (v : Nat) : Nat :=
  ((List.range m).filter fun i => access n cells i v).length

lemma countAtCode {A} {e : A → Word} {n m v : A → Nat} {cells : A → Word}
    (nn : N e n) (mm : N e m) (cc : W e cells) (vv : N e v) :
    N e (fun p => countAt (n p) (m p) (cells p) (v p)) :=
  countCode (f := fun p => access (n p.2) (cells p.2) p.1 (v p.2)) mm
    (accessCode (liftN nn) (liftWord cc) (inputIdx _) (liftN vv))

def validIncidence (n m : Nat) (cells : Word) : Bool :=
  (List.range n).all fun v => decide (0 < countAt n m cells v) && decide (countAt n m cells v < 3)

lemma validIncidenceCode {A} {e : A → Word} {n m : A → Nat} {cells : A → Word}
    (nn : N e n) (mm : N e m) (cc : W e cells) :
    B e (fun p => validIncidence (n p) (m p) (cells p)) := by
  unfold validIncidence
  have c := countAtCode (liftN nn) (liftN mm) (liftWord cc) (inputIdx e)
  exact allIdx (p := fun p => decide (0 < countAt (n p.2) (m p.2) (cells p.2) p.1) &&
    decide (countAt (n p.2) (m p.2) (cells p.2) p.1 < 3)) nn
    (and (lt (nat _ 0) c) (lt c (nat _ 3)))

def pinned (n m : Nat) (cells : Word) (i : Nat) : Bool :=
  (List.range n).any fun v => access n cells i v && decide (countAt n m cells v = 1)

lemma pinnedCode {A} {e : A → Word} {n m i : A → Nat} {cells : A → Word}
    (nn : N e n) (mm : N e m) (cc : W e cells) (ii : N e i) :
    B e (fun p => pinned (n p) (m p) (cells p) (i p)) :=
  existsIdx (p := fun p => access (n p.2) (cells p.2) (i p.2) p.1 &&
    decide (countAt (n p.2) (m p.2) (cells p.2) p.1 = 1)) nn
    (and (accessCode (liftN nn) (liftWord cc) (liftN ii) (inputIdx e))
       (equalNat (countAtCode (liftN nn) (liftN mm) (liftWord cc) (inputIdx e)) (nat _ 1)))

def conflictBits (n m : Nat) (cells : Word) : Word :=
  gridWord m m fun i j => !decide (i = j) &&
    (List.range n).any (fun v => access n cells i v && access n cells j v)

lemma conflictBitsCode {A} {e : A → Word} {n m : A → Nat} {cells : A → Word}
    (nn : N e n) (mm : N e m) (cc : W e cells) :
    W e (fun p => conflictBits (n p) (m p) (cells p)) := by
  unfold conflictBits
  apply gridCode (f := fun p i j => !decide (i = j) &&
    (List.range (n p)).any (fun v => access (n p) (cells p) i v && access (n p) (cells p) j v)) mm mm
  let f := withIdx (withIdx e)
  have i := liftN (inputIdx e)
  have j := inputIdx (withIdx e)
  apply and (not (equalNat i j))
  let check := fun p : Nat × Nat × Nat × A =>
    access (n p.2.2.2) (cells p.2.2.2) p.2.2.1 p.1 &&
    access (n p.2.2.2) (cells p.2.2.2) p.2.1 p.1
  apply existsIdx (p := check) (liftN (liftN nn))
  have nnn := liftN (liftN (liftN nn))
  have ccc := liftWord (liftWord (liftWord cc))
  exact and (accessCode nnn ccc (liftN i) (inputIdx f))
    (accessCode nnn ccc (liftN j) (inputIdx f))

def rootIndex (m : Nat) (closed : Word) (i : Nat) : Nat :=
  ((List.range m).filter fun j =>
    !(List.range (j+1)).any (fun k => access m closed i k)).length

lemma rootIndexCode {A} {e : A → Word} {m i : A → Nat} {closed : A → Word}
    (mm : N e m) (cc : W e closed) (ii : N e i) :
    N e (fun p => rootIndex (m p) (closed p) (i p)) := by
  apply countCode (f := fun p : Nat × A =>
    !(List.range (p.1+1)).any (fun k => access (m p.2) (closed p.2) (i p.2) k)) mm
  apply not
  exact existsIdx (p := fun p => access (m p.2.2) (closed p.2.2) (i p.2.2) p.1)
    (plus (inputIdx e) (nat _ 1))
    (accessCode (liftN (liftN mm)) (liftWord (liftWord cc)) (liftN (liftN ii)) (inputIdx _))

def signedBits (m : Nat) (edges : Word) : Word :=
  gridWord (m*2) (m*2) fun i j =>
    access m edges (i/2) (j/2) && !decide (i%2 = j%2)

lemma signedBitsCode {A} {e : A → Word} {m : A → Nat} {edges : A → Word}
    (mm : N e m) (ee : W e edges) : W e (fun p => signedBits (m p) (edges p)) := by
  let f := withIdx (withIdx e)
  let two := nat f 2
  have hw := times mm (nat e 2)
  unfold signedBits
  apply gridCode (f := fun p i j => access (m p) (edges p) (i/2) (j/2) && !decide (i%2 = j%2)) hw hw
  have i := liftN (inputIdx e)
  have j := inputIdx (withIdx e)
  exact and (accessCode (liftN (liftN mm)) (liftWord (liftWord ee)) (divide i two) (divide j two))
    (not (equalNat (modCode i two) (modCode j two)))

def closureWord (m : Nat) (edges : Word) : Word :=
  (List.range m).flatMap (fun i => reachWord m i edges)

def parityBits (m : Nat) (edges realClosed : Word) : Word :=
  let signsClosed := closureWord (m*2) (signedBits m edges)
  vector m (fun i => access (m*2) signsClosed (rootIndex m realClosed i * 2) (i*2+1))

lemma parityBitsCode {A} {e : A → Word} {m : A → Nat} {edges realClosed : A → Word}
    (mm : N e m) (ee : W e edges) (rr : W e realClosed) :
    W e (fun p => parityBits (m p) (edges p) (realClosed p)) := by
  have double := times mm (nat e 2)
  let c := fun p => closureWord (m p*2) (signedBits (m p) (edges p))
  have cc : W e c := closureCode double (signedBitsCode mm ee)
  unfold parityBits
  apply vectorCode (f := fun p : Nat × A => access (m p.2*2) (c p.2)
    (rootIndex (m p.2) (realClosed p.2) p.1 * 2) (p.1*2+1)) mm
  exact accessCode (liftN double) (liftWord cc)
    (times (rootIndexCode (liftN mm) (liftWord rr) (inputIdx e)) (nat _ 2))
    (plus (times (inputIdx e) (nat _ 2)) (nat _ 1))

def sameRoot (m : Nat) (closed : Word) (i j : Nat) : Bool :=
  decide (rootIndex m closed i = rootIndex m closed j)

lemma sameRootCode {A} {e : A → Word} {m i j : A → Nat} {closed : A → Word}
    (mm : N e m) (cc : W e closed) (ii : N e i) (jj : N e j) :
    B e (fun p => sameRoot (m p) (closed p) (i p) (j p)) :=
  equalNat (rootIndexCode mm cc ii) (rootIndexCode mm cc jj)

def orientationBits (m : Nat) (closed parity pins : Word) : Word :=
  vector m fun i => parity.getD i false !=
    (List.range m).any (fun j => sameRoot m closed i j &&
      (pins.getD j false && !(parity.getD j false)))

lemma orientationBitsCode {A} {e : A → Word} {m : A → Nat} {closed parity pins : A → Word}
    (mm : N e m) (rr : W e closed) (pp : W e parity) (uu : W e pins) :
    W e (fun p => orientationBits (m p) (closed p) (parity p) (pins p)) := by
  unfold orientationBits
  let pr := fun p : Nat × A => (List.range (m p.2)).any
    (fun j => sameRoot (m p.2) (closed p.2) p.1 j &&
      ((pins p.2).getD j false && !((parity p.2).getD j false)))
  have flip : B (withIdx e) pr := by
    apply existsIdx (p := fun p => sameRoot (m p.2.2) (closed p.2.2) p.2.1 p.1 &&
      ((pins p.2.2).getD p.1 false && !((parity p.2.2).getD p.1 false))) (liftN mm)
    exact and (sameRootCode (liftN (liftN mm)) (liftWord (liftWord rr))
      (liftN (inputIdx e)) (inputIdx _))
      (and (bit (liftWord (liftWord uu)) (inputIdx _))
        (not (bit (liftWord (liftWord pp)) (inputIdx _))))
  exact vectorCode (f := fun p => (parity p.2).getD p.1 false != pr p) mm
    (not (eqBool (bit (liftWord pp) (inputIdx e)) flip))

def verifyBits (m : Nat) (edges pins side : Word) : Bool :=
  (List.range m).all fun i =>
    (!(pins.getD i false) || side.getD i false) &&
    (List.range m).all (fun j => !(access m edges i j) ||
      (side.getD i false != side.getD j false))

lemma verifyBitsCode {A} {e : A → Word} {m : A → Nat} {edges pins side : A → Word}
    (mm : N e m) (ee : W e edges) (pp : W e pins) (ss : W e side) :
    B e (fun p => verifyBits (m p) (edges p) (pins p) (side p)) := by
  unfold verifyBits
  apply allIdx (p := fun p => (!(pins p.2).getD p.1 false || (side p.2).getD p.1 false) &&
    (List.range (m p.2)).all (fun j => !(access (m p.2) (edges p.2) p.1 j) ||
      ((side p.2).getD p.1 false != (side p.2).getD j false))) mm
  have s := bit (liftWord ss) (inputIdx e)
  apply and (or (not (bit (liftWord pp) (inputIdx e))) s)
  apply allIdx (p := fun p => !(access (m p.2.2) (edges p.2.2) p.2.1 p.1) ||
    ((side p.2.2).getD p.2.1 false != (side p.2.2).getD p.1 false)) (liftN mm)
  exact or (not (accessCode (liftN (liftN mm)) (liftWord (liftWord ee))
    (liftN (inputIdx e)) (inputIdx _)))
    (not (eqBool (liftB s) (bit (liftWord (liftWord ss)) (inputIdx _))))

def sideCost (m : Nat) (closed side : Word) (i : Nat) (b : Bool) : Nat :=
  ((List.range m).filter fun j => sameRoot m closed i j && (side.getD j false == b)).length

lemma sideCostCode {A} {e : A → Word} {m i : A → Nat} {closed side : A → Word}
    (mm : N e m) (rr : W e closed) (ss : W e side) (ii : N e i) (b : Bool) :
    N e (fun p => sideCost (m p) (closed p) (side p) (i p) b) :=
  countCode (f := fun p => sameRoot (m p.2) (closed p.2) (i p.2) p.1 &&
    ((side p.2).getD p.1 false == b)) mm
    (and (sameRootCode (liftN mm) (liftWord rr) (liftN ii) (inputIdx e))
      (eqBool (bit (liftWord ss) (inputIdx e)) (flag _ b)))

def freeRoot (m : Nat) (closed pins : Word) (i : Nat) : Bool :=
  !(List.range m).any (fun j => sameRoot m closed i j && pins.getD j false)

lemma freeRootCode {A} {e : A → Word} {m i : A → Nat} {closed pins : A → Word}
    (mm : N e m) (rr : W e closed) (pp : W e pins) (ii : N e i) :
    B e (fun p => freeRoot (m p) (closed p) (pins p) (i p)) :=
  not (existsIdx (p := fun p => sameRoot (m p.2) (closed p.2) (i p.2) p.1 &&
    (pins p.2).getD p.1 false) mm
    (and (sameRootCode (liftN mm) (liftWord rr) (liftN ii) (inputIdx e))
      (bit (liftWord pp) (inputIdx e))))

def minWeightBits (m : Nat) (closed pins side : Word) : Nat :=
  ((List.range m).filter fun i => side.getD i false !=
    (freeRoot m closed pins i && decide (sideCost m closed side i false < sideCost m closed side i true))).length

lemma minWeightBitsCode {A} {e : A → Word} {m : A → Nat} {closed pins side : A → Word}
    (mm : N e m) (rr : W e closed) (pp : W e pins) (ss : W e side) :
    N e (fun p => minWeightBits (m p) (closed p) (pins p) (side p)) := by
  unfold minWeightBits
  let f := withIdx e
  let ff := freeRootCode (liftN mm) (liftWord rr) (liftWord pp) (inputIdx e)
  let c := sideCostCode (liftN mm) (liftWord rr) (liftWord ss) (inputIdx e)
  exact countCode (f := fun p => (side p.2).getD p.1 false !=
    (freeRoot (m p.2) (closed p.2) (pins p.2) p.1 &&
      decide (sideCost (m p.2) (closed p.2) (side p.2) p.1 false <
        sideCost (m p.2) (closed p.2) (side p.2) p.1 true))) mm
    (not (eqBool (bit (liftWord ss) (inputIdx e)) (and ff (lt (c false) (c true)))))

def tiesBits (m : Nat) (closed pins side : Word) : Nat :=
  ((List.range m).filter fun i => decide (rootIndex m closed i = i) &&
    (freeRoot m closed pins i && decide (sideCost m closed side i false = sideCost m closed side i true))).length

lemma tiesBitsCode {A} {e : A → Word} {m : A → Nat} {closed pins side : A → Word}
    (mm : N e m) (rr : W e closed) (pp : W e pins) (ss : W e side) :
    N e (fun p => tiesBits (m p) (closed p) (pins p) (side p)) := by
  unfold tiesBits
  let ff := freeRootCode (liftN mm) (liftWord rr) (liftWord pp) (inputIdx e)
  let c := sideCostCode (liftN mm) (liftWord rr) (liftWord ss) (inputIdx e)
  exact countCode (f := fun p => decide (rootIndex (m p.2) (closed p.2) p.1 = p.1) &&
    (freeRoot (m p.2) (closed p.2) (pins p.2) p.1 &&
      decide (sideCost (m p.2) (closed p.2) (side p.2) p.1 false =
        sideCost (m p.2) (closed p.2) (side p.2) p.1 true))) mm
    (and (equalNat (rootIndexCode (liftN mm) (liftWord rr) (inputIdx e)) (inputIdx e))
      (and ff (equalNat (c false) (c true))))

def inputTally (n q h : Nat) (x : Word) : Nat :=
  let cells := packedCandidates n h (graphMatrix n x)
  let m := cells.length / n
  let edges := conflictBits n m cells
  let closed := closureWord m edges
  let pins := vector m (pinned n m cells)
  let parity := parityBits m edges closed
  let side := orientationBits m closed parity pins
  if validIncidence n m cells && (verifyBits m edges pins side &&
      decide (minWeightBits m closed pins side = q)) then 1 + tiesBits m closed pins side else 0

lemma inputTallyCode {A} {e : A → Word} {n q h : A → Nat} {x : A → Word}
    (nn : N e n) (qq : N e q) (hh : N e h) (xx : W e x) :
    N e (fun p => inputTally (n p) (q p) (h p) (x p)) := by
  have cells := packedCandidatesCode nn hh (graphMatrixCode nn xx)
  have m := divide (len cells) nn
  have edges := conflictBitsCode nn m cells
  have cl := closureCode m edges
  have pins := vectorCode (f := fun p => pinned (n p.2)
    ((packedCandidates (n p.2) (h p.2) (graphMatrix (n p.2) (x p.2))).length / n p.2)
    (packedCandidates (n p.2) (h p.2) (graphMatrix (n p.2) (x p.2))) p.1)
    m (pinnedCode (liftN nn) (liftN m) (liftWord cells) (inputIdx _))
  have parity := parityBitsCode m edges cl
  have side := orientationBitsCode m cl parity pins
  have good := and (validIncidenceCode nn m cells)
    (and (verifyBitsCode m edges pins side) (equalNat (minWeightBitsCode m cl pins side) qq))
  exact ifNat good (plus (nat e 1) (tiesBitsCode m cl pins side)) (nat e 0)

section WordGraph

variable {m : Nat} (G : SimpleGraph (Fin m)) (edges : Word)
variable (he : ∀ u v : Fin m, access m edges u.val v.val = true ↔ G.Adj u v)

include he

lemma rootIndex_val (i : Fin m) :
    rootIndex m (closureWord m edges) i.val = (rep G i).val := by
  unfold rootIndex
  have pred (j : Nat) (hj : j ∈ List.range m) :
      Bool.not ((List.range (j+1)).any (fun k => access m (closureWord m edges) i.val k)) =
        decide (j < (rep G i).val) := by
    have lj := List.mem_range.1 hj
    have e : (List.range (j+1)).any (fun k => access m (closureWord m edges) i.val k) = true ↔
        (rep G i).val ≤ j := by
      constructor
      · intro hex
        obtain ⟨k, hk, yes⟩ := List.any_eq_true.1 hex
        have le : k ≤ j := by have := List.mem_range.1 hk; omega
        let v : Fin m := ⟨k, le.trans_lt lj⟩
        have reach := (closure_bit G edges he i v).1 yes
        have low : rep G i ≤ v :=
          Finset.min'_le _ _ ((reach_bounded G i v).2 reach)
        exact Nat.le_trans low le
      · intro le
        exact List.any_eq_true.2 ⟨(rep G i).val, List.mem_range.2 (by omega),
          (closure_bit G edges he i (rep G i)).2 (reaches_rep G i)⟩
    by_cases yes : (List.range (j+1)).any (fun k => access m (closureWord m edges) i.val k) = true
    · simp [yes, Nat.not_lt_of_le (e.1 yes)]
    · have low : j < (rep G i).val := Nat.lt_of_not_ge fun le => yes (e.2 le)
      simp [Bool.eq_false_iff.2 yes, low]
  rw [List.filter_congr pred, range_filter_length, min_eq_right (rep G i).isLt.le]

lemma sameRoot_true (i j : Fin m) :
    sameRoot m (closureWord m edges) i.val j.val = true ↔
      componentOf G i = componentOf G j := by
  simp only [sameRoot, decide_eq_true_eq, rootIndex_val G edges he, Subtype.ext_iff,
    componentOf, Fin.ext_iff]

def signedEquiv (m : Nat) : (Fin m × Bool) ≃ Fin (m*2) where
  toFun p := ⟨p.1.val*2 + p.2.toNat, by
    have h := p.1.isLt
    cases p.2 <;> simp <;> omega⟩
  invFun i := (⟨i.val / 2, by have h := i.isLt; omega⟩, decide (i.val % 2 = 1))
  left_inv := by
    rintro ⟨i,b⟩
    have h : b.toNat ≤ 1 := by cases b <;> decide
    apply Prod.ext
    · apply Fin.ext
      change (i.val * 2 + b.toNat) / 2 = i.val
      omega
    · change decide ((i.val * 2 + b.toNat) % 2 = 1) = b
      cases b <;> simp <;> omega
  right_inv := by
    intro i
    apply Fin.ext
    change i.val / 2 * 2 + (decide (i.val % 2 = 1)).toNat = i.val
    by_cases h : i.val % 2 = 1 <;> simp [h] <;> omega

lemma signed_adj (u v : Fin (m*2)) :
    access (m*2) (signedBits m edges) u.val v.val = true ↔
      ((lifted G).comap (signedEquiv m).symm).Adj u v := by
  unfold signedBits gridWord
  rw [matrix_bit _ _ _ u.isLt v.isLt]
  have un : u.val % 2 < 2 := Nat.mod_lt _ (by decide)
  have vn : v.val % 2 < 2 := Nat.mod_lt _ (by decide)
  change (access m edges (u.val / 2) (v.val / 2) && !decide (u.val % 2 = v.val % 2)) = true ↔
    G.Adj ⟨u.val/2, by have := u.isLt; omega⟩ ⟨v.val/2, by have := v.isLt; omega⟩ ∧
      decide (u.val % 2 = 1) ≠ decide (v.val % 2 = 1)
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  refine and_congr (he ⟨u.val/2, by have := u.isLt; omega⟩ ⟨v.val/2, by have := v.isLt; omega⟩) ?_
  by_cases a : u.val % 2 = 1 <;> by_cases b : v.val % 2 = 1 <;> simp [a,b] <;> omega

lemma parityBits_spec (i : Fin m) :
    (parityBits m edges (closureWord m edges)).getD i.val false = parity G i := by
  unfold parityBits parity
  rw [vector_bit _ _ i.isLt, rootIndex_val G edges he]
  let u := signedEquiv m (rep G i, false)
  let v := signedEquiv m (i, true)
  apply Bool.eq_iff_iff.2
  change access (m*2) (closureWord (m*2) (signedBits m edges)) u.val v.val = true ↔ _
  unfold closureWord
  rw [closure_bit ((lifted G).comap (signedEquiv m).symm) _ (signed_adj G edges he) u v,
    decide_eq_true_eq, reach_bounded]
  have hz := (SimpleGraph.Iso.comap (signedEquiv m).symm (lifted G)).reachable_iff (u := u) (v := v)
  change (lifted G).Reachable ((signedEquiv m).symm u) ((signedEquiv m).symm v) ↔ _ at hz
  simpa only [u, v, Equiv.symm_apply_apply] using hz.symm

def boolPin (pins : Word) (i : Fin m) : Option Bool :=
  if pins.getD i.val false then some true else none

lemma orientationBits_spec (pins : Word) (i : Fin m) :
    (orientationBits m (closureWord m edges)
      (parityBits m edges (closureWord m edges)) pins).getD i.val false =
        orient G (boolPin pins) i := by
  classical
  unfold orientationBits orient
  rw [vector_bit _ _ i.isLt, parityBits_spec G edges he]
  congr 1
  apply Bool.eq_iff_iff.2
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj, eq, hit, ph⟩
    let k : Fin m := ⟨j, hj⟩
    have co := (sameRoot_true G edges he i k).1 eq
    refine ⟨k, true, ?_, ?_, ?_⟩
    · exact (congrArg Subtype.val co).symm
    · simp only [boolPin, show pins.getD k.val false = true from hit, if_true]
    · rw [parityBits_spec G edges he k] at ph
      exact Bool.eq_false_iff.1 ph
  · rintro ⟨j,r,eq,pin,nev⟩
    have root : componentOf G i = componentOf G j := Subtype.ext eq.symm
    have hpin : pins.getD j.val false = true := by
      unfold boolPin at pin
      split at pin <;> simp_all
    have r' : r = true := by
      unfold boolPin at pin
      rw [if_pos hpin] at pin
      exact (Option.some.inj pin).symm
    subst r
    exact ⟨j.val, j.isLt, (sameRoot_true G edges he i j).2 root, hpin,
      by rw [parityBits_spec G edges he]; exact Bool.eq_false_iff.2 nev⟩

lemma verifyBits_spec (pins side : Word) :
    verifyBits m edges pins side = true ↔
      Valid G.Adj (boolPin pins) (fun i => side.getD i.val false) := by
  unfold verifyBits
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, bne_iff_ne, Valid]
  constructor
  · intro verify
    constructor
    · intro i r pr
      unfold boolPin at pr
      split at pr
      · rename_i is
        exact (Option.some.inj pr).symm ▸ ((verify i.val i.isLt).1.resolve_left (fun h => h is))
      · cases pr
    · intro i j e
      exact ((verify i.val i.isLt).2 j.val j.isLt).resolve_left (fun h => h ((he i j).2 e))
  · intro hv i hi
    let vi : Fin m := ⟨i, hi⟩
    constructor
    · by_cases p : pins.getD i false = true
      · exact Or.inr (hv.1 vi true (if_pos p))
      · exact Or.inl p
    · intro j hj
      let vj : Fin m := ⟨j, hj⟩
      by_cases adj : access m edges i j = true
      · exact Or.inr (hv.2 vi vj ((he vi vj).1 adj))
      · exact Or.inl adj

end WordGraph

section WordStats

variable {m : Nat} (G : SimpleGraph (Fin m)) (edges : Word)
variable (he : ∀ u v : Fin m, access m edges u.val v.val = true ↔ G.Adj u v)

lemma rep_idem (i : Fin m) : rep G (rep G i) = rep G i :=
  (rep_eq_iff G _ _).2 (reaches_rep G i).symm

lemma repFixed (r : Reps G) : rep G r.val = r.val := by
  obtain ⟨i, hi⟩ := component_onto G r
  have e : rep G i = r.val := congrArg Subtype.val hi
  rw [← e, rep_idem G]

include he

lemma freeRoot_spec (pins : Word) (i : Fin m) :
    freeRoot m (closureWord m edges) pins i.val = true ↔
      CanFlip (boolPin pins) (componentOf G) (componentOf G i) := by
  unfold freeRoot CanFlip
  simp only [Bool.not_eq_true', Bool.eq_false_iff, List.any_eq_true, List.mem_range, Bool.and_eq_true]
  constructor
  · intro no a eq
    have absent : ¬ pins.getD a.val false = true := fun h => no (List.any_eq_true.2
      ⟨a.val, List.mem_range.2 a.isLt, by exact (Bool.and_eq_true _ _).mpr ⟨(sameRoot_true G edges he i a).2 eq.symm, h⟩⟩)
    exact if_neg absent
  · intro all hex
    obtain ⟨j, hj, hit⟩ := List.any_eq_true.1 hex
    rw [Bool.and_eq_true] at hit
    obtain ⟨root,pin⟩ := hit
    have hj := List.mem_range.1 hj
    let a : Fin m := ⟨j, hj⟩
    have heq := all a ((sameRoot_true G edges he i a).1 root).symm
    unfold boolPin at heq
    rw [if_pos (show pins.getD a.val false = true from pin)] at heq
    cases heq

lemma sideCost_spec (side : Word) (i : Fin m) (b : Bool) :
    sideCost m (closureWord m edges) side i.val b =
      cost (componentOf G) (fun j => side.getD j.val false) (componentOf G i) (!b) := by
  classical
  unfold sideCost cost
  rw [count_finite]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, bne_iff_ne,
    beq_iff_eq, sameRoot_true G edges he]
  rw [eq_comm (a := componentOf G i)]
  cases b <;> simp

lemma minWeightBits_spec (pins side : Word) :
    minWeightBits m (closureWord m edges) pins side =
      ∑ c, minimum (boolPin pins) (componentOf G) (fun j => side.getD j.val false) c := by
  classical
  let base := fun j : Fin m => side.getD j.val false
  let flags : Reps G → Bool := fun c =>
    decide (CanFlip (boolPin pins) (componentOf G) c ∧
      cost (componentOf G) base c true < cost (componentOf G) base c false)
  have selected : minWeightBits m (closureWord m edges) pins side =
      weight (atSide (componentOf G) base flags) := by
    unfold minWeightBits weight
    rw [count_finite]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have flip : (freeRoot m (closureWord m edges) pins j.val &&
      decide (sideCost m (closureWord m edges) side j.val false <
        sideCost m (closureWord m edges) side j.val true)) = flags (componentOf G j) := by
      apply Bool.eq_iff_iff.2
      simp only [flags, Bool.and_eq_true, decide_eq_true_eq, freeRoot_spec G edges he,
        sideCost_spec G edges he, Bool.not_false, Bool.not_true, base]
    rw [flip]
    unfold atSide base
    cases ee : flags (componentOf G j) <;> cases ev : side.getD j.val false <;> simp [ee, ev]
  rw [selected, side_weight]
  apply Finset.sum_congr rfl
  intro c _
  unfold flags minimum
  by_cases can : CanFlip (boolPin pins) (componentOf G) c
  · by_cases lo : cost (componentOf G) base c true < cost (componentOf G) base c false
    · rw [if_pos can, min_eq_right lo.le]
      exact congrArg (cost (componentOf G) base c) (decide_eq_true ⟨can,lo⟩)
    · rw [if_pos can, min_eq_left (Nat.le_of_not_gt lo)]
      exact congrArg (cost (componentOf G) base c) (decide_eq_false (fun h => lo h.2))
  · rw [if_neg can]
    exact congrArg (cost (componentOf G) base c) (decide_eq_false (fun h => can h.1))

lemma tiesBits_spec (pins side : Word) :
    tiesBits m (closureWord m edges) pins side =
      tieCount (boolPin pins) (componentOf G) (fun j => side.getD j.val false) := by
  classical
  unfold tiesBits tieCount
  rw [count_finite]
  have iffMem (j : Fin m) :
      j ∈ (Finset.univ.filter fun i : Fin m =>
        (decide (rootIndex m (closureWord m edges) i.val = i.val) &&
          (freeRoot m (closureWord m edges) pins i.val &&
            decide (sideCost m (closureWord m edges) side i.val false =
              sideCost m (closureWord m edges) side i.val true))) = true) ↔
        rep G j = j ∧ Tied (boolPin pins) (componentOf G) (fun i => side.getD i.val false)
          (componentOf G j) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, decide_eq_true_eq,
      rootIndex_val G edges he, freeRoot_spec G edges he, sideCost_spec G edges he,
      Bool.not_false, Bool.not_true, Tied, Fin.ext_iff]
    exact and_congr Iff.rfl (and_congr Iff.rfl eq_comm)
  apply Finset.card_bij (fun i _ => componentOf G i)
  · intro a ha
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (iffMem a).1 ha |>.2⟩
  · intro a ha b hb eq
    exact ((iffMem a).1 ha).1.symm.trans
      ((congrArg Subtype.val eq).trans ((iffMem b).1 hb).1)
  · intro r hr
    have eq : componentOf G r.val = r := Subtype.ext (repFixed G r)
    refine ⟨r.val, (iffMem r.val).2 ⟨repFixed G r, eq.symm ▸ (Finset.mem_filter.1 hr).2⟩, eq⟩

end WordStats

lemma candidateRows_width (n h : Nat) (g : Word) {s : Word} (hs : s ∈ candidateRows n h g) :
    s.length = n := by
  obtain ⟨i, _, eq, _⟩ := (candidateRows_mem _ _ _ _).1 hs
  rw [← eq]
  exact candidateMask_length _ _ _ _ _

lemma packedCandidates_length (n h : Nat) (g : Word) :
    (packedCandidates n h g).length = (candidateRows n h g).length * n := by
  rw [packedCandidates_rows]
  have aux (L : List Word) (hw : ∀ s ∈ L, s.length = n) :
      L.flatten.length = L.length * n := by
    induction L with
    | nil => simp
    | cons s L ih =>
      rw [List.flatten_cons, List.length_append, hw s (by simp), ih (fun t ht => hw t (by simp [ht])),
        List.length_cons, Nat.add_mul, one_mul, Nat.add_comm]
  exact aux _ (fun s hs => candidateRows_width _ _ _ hs)

lemma inputTally_bound (n q h : Nat) (x : Word) : inputTally n q h x ≤ n*n+1 := by
  unfold inputTally
  dsimp only
  split
  · unfold tiesBits
    have hm : (packedCandidates n h (graphMatrix n x)).length / n ≤ n*n := by
      rw [packedCandidates_length]
      cases n with
      | zero => simp
      | succ n =>
        rw [Nat.mul_div_cancel _ (Nat.succ_pos _)]
        unfold candidateRows
        simp only [List.length_map]
        simpa only [List.length_range] using
          (List.length_filter_le (keepMask (n+1) h (graphMatrix (n+1) x)) (List.range ((n+1)*(n+1))))
    have ht (m : Nat) (r p s : Word) : ((List.range m).filter (fun i =>
        decide (rootIndex m r i = i) && (freeRoot m r p i &&
          decide (sideCost m r s i false = sideCost m r s i true)))).length ≤ m := by
      simpa only [List.length_range] using List.length_filter_le _ (List.range m)
    simpa only [Nat.add_comm] using Nat.add_le_add_left ((ht _ _ _ _).trans hm) 1
  · omega

def maxInputTally (n q : Nat) (x : Word) : Nat :=
  (List.range (n+1)).foldr (fun h t => max (inputTally n q h x) t) 0

lemma maxInputTallyCode {A} {e : A → Word} {n q : A → Nat} {x : A → Word}
    (nn : N e n) (qq : N e q) (xx : W e x) :
    N e (fun p => maxInputTally (n p) (q p) (x p)) := by
  have nw : N (withWord e) (fun p : A × Word => n p.1) := pre (f := un ∘ n) (wordArg e) nn
  have qw : N (withWord e) (fun p : A × Word => q p.1) := pre (f := un ∘ q) (wordArg e) qq
  have xw : W (withWord e) (fun p : A × Word => x p.1) := pre (wordArg e) xx
  have st := maxNat (inputTallyCode (liftN nw) (liftN qw) (inputIdx _) (liftWord xw))
    (len (liftWord (wordState e)))
  apply eq (timesRun (plus nn (nat e 1)) (plus (times nn nn) (nat e 1)) (const e []) st)
  intro a
  unfold maxInputTally
  simp only [Function.comp_apply]
  have go (L : List Nat) :
      L.foldr (fun i s => (un (max (inputTally (n a) (q a) i (x a)) s.length)).take
        (n a*n a+1)) [] = un (L.foldr (fun i t => max (inputTally (n a) (q a) i (x a)) t) 0) ∧
      L.foldr (fun i t => max (inputTally (n a) (q a) i (x a)) t) 0 ≤ n a*n a+1 := by
    induction L with
    | nil => exact ⟨rfl, Nat.zero_le _⟩
    | cons i L ih =>
      simp only [List.foldr_cons, ih.1, un_length]
      have h := max_le (inputTally_bound (n a) (q a) i (x a)) ih.2
      exact ⟨List.take_of_length_le (by simpa only [un_length] using h), h⟩
  exact (go _).1

def decodeSmall (cap : Nat) (bits : Word) : Nat :=
  ((List.range (cap+1)).flatMap fun i => if sameWord i.bits bits then un i else []).length

lemma decodeSmallCode {A} {e : A → Word} {cap : A → Nat} {bits : A → Word}
    (cc : N e cap) (bb : W e bits) : N e (fun p => decodeSmall (cap p) (bits p)) := by
  unfold decodeSmall
  apply len
  apply tabulate (f := fun p => if sameWord p.1.bits (bits p.2) then un p.1 else [])
    (plus cc (nat e 1)) cc
  · exact cond (sameWordCode (binaryNat (inputIdx _)) (liftWord bb)) (inputIdx _) (const _ [])
  · intro a i hi
    split <;> simp [un] <;> omega

lemma decodeSmall_exact (cap k : Nat) :
    decodeSmall cap k.bits = if k ≤ cap then k else 0 := by
  have test (i : Nat) : sameWord i.bits k.bits = true ↔ i = k := by
    rw [sameWord_eq]
    exact ⟨fun e => by simpa only [q194] using congrArg val e, fun e => e ▸ rfl⟩
  unfold decodeSmall
  have aux (L : List Nat) (nd : L.Nodup) :
      (L.flatMap fun i => if sameWord i.bits k.bits then un i else []).length =
        if k ∈ L then k else 0 := by
    induction L with
    | nil => simp
    | cons i L ih =>
      have h := List.nodup_cons.1 nd
      rw [List.flatMap_cons, List.length_append, ih h.2]
      by_cases eq : i = k
      · subst i
        simp [test, h.1, un]
      · have hne : k ≠ i := Ne.symm eq
        simp [test, eq, hne]
  rw [aux _ List.nodup_range]
  simp only [List.mem_range, Nat.lt_succ_iff]

def encInput (p : Nat × Nat × Word) : Word :=
  PEqualNP.CircuitLowerBounds.encodeNat p.1 ++ PEqualNP.CircuitLowerBounds.encodeNat p.2.1 ++ p.2.2

def inputSize (w : Word) : Nat := decodeSmall (w.length+2) (readField false w)

def inputColours (w : Word) : Nat := decodeSmall (w.length+2) (readField false (readField true w))

def inputPayload (w : Word) : Word := readField true (readField true w)

def runCount (w : Word) : Nat :=
  if 2 ≤ inputColours w ∧ inputColours w ≤ inputSize w then
    fromTally (inputColours w) (maxInputTally (inputSize w) (inputColours w) (inputPayload w))
  else 0

lemma machineOfCode {A B : Type} {ea : A → Word} {eb : B → Word} {f : A → B}
    (h : W ea (eb ∘ f)) : PEqualNP.Library.ComputableInPolyTime ea eb f := by
  obtain ⟨g, ⟨machine⟩, spec⟩ := h
  refine ⟨⟨machine.toTM2ComputableAux, machine.time, fun a => ?_⟩⟩
  have t := machine.outputsFun (ea a)
  rw [spec a] at t
  exact t

set_option maxHeartbeats 400000 in
lemma runCount_machine :
    PEqualNP.Library.ComputableInPolyTime encInput PEqualNP.CircuitLowerBounds.encodeNat
      (runCount ∘ encInput) := by
  let e := (id : Word → Word)
  have ww := ident e
  have wcap := plus (len ww) (nat e 2)
  have nn : N e inputSize := decodeSmallCode wcap (applyWord ww (readField_cpt false))
  have tail : W e (readField true) := applyWord ww (readField_cpt true)
  have qq : N e inputColours := decodeSmallCode wcap (applyWord (f := readField true) tail (readField_cpt false))
  have xx : W e inputPayload := applyWord (f := readField true) tail (readField_cpt true)
  have hb := and (not (lt qq (nat e 2))) (not (lt nn qq))
  have hw := tallyOutputCode qq (maxInputTallyCode nn qq xx)
  have out := cond hb hw (const e (PEqualNP.CircuitLowerBounds.encodeNat 0))
  have correct : W e (fun w => PEqualNP.CircuitLowerBounds.encodeNat (runCount w)) := by
    apply eq out
    intro w
    have test : ((!decide (inputColours w < 2)) && (!decide (inputSize w < inputColours w))) = true ↔
        2 ≤ inputColours w ∧ inputColours w ≤ inputSize w := by
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    by_cases good : 2 ≤ inputColours w ∧ inputColours w ≤ inputSize w
    · rw [runCount, if_pos good, if_pos (test.2 good)]
    · rw [runCount, if_neg good, if_neg (fun yes => good (test.1 yes))]
  apply machineOfCode
  obtain ⟨g, hg, done⟩ := correct
  exact ⟨g, hg, fun p => done (encInput p)⟩

lemma packed_cell (n h : Nat) (g : Word) (i : Fin (candidateRows n h g).length) (v : Fin n) :
    access n (packedCandidates n h g) i.val v.val = ((candidateRows n h g).get i).getD v.val false := by
  rw [packedCandidates_rows]
  have e := slot_flatMap (candidateRows n h g) id (un n) i.val i.isLt
    (fun w hw => by simpa only [id_eq, un_length] using candidateRows_width n h g hw)
  simp only [List.flatMap_id, id_eq] at e
  have bit := congrArg (fun s : Word => s.getD v.val false) e
  rw [slot, un_length, un_length, List.getD, List.getElem?_take_of_lt v.isLt, List.getElem?_drop] at bit
  rw [access, List.getD, bit]
  rfl

noncomputable def maskEquiv (n h : Nat) (x : Word) :
    Fin (candidateRows n h (graphMatrix n x)).length ≃ ↥(candidates (adjacency n x) h) := by
  classical
  let L := candidateRows n h (graphMatrix n x)
  let cell (i : Fin L.length) := readMask n (L.get i)
  have mem (i : Fin L.length) : cell i ∈ candidates (adjacency n x) h := by
    rw [← candidateRows_covers]
    exact List.mem_toFinset.2 (List.mem_map_of_mem (f := readMask n) (List.get_mem _ _))
  apply Equiv.ofBijective (fun i => ⟨cell i, mem i⟩)
  constructor
  · intro i j eq
    apply (candidateRows_nodup n h (graphMatrix n x)).injective_get
    have hi := candidateRows_width n h (graphMatrix n x) (List.get_mem L i)
    have hj := candidateRows_width n h (graphMatrix n x) (List.get_mem L j)
    apply List.ext_getElem (hi.trans hj.symm)
    intro a ha hb
    let v : Fin n := ⟨a, hi ▸ ha⟩
    have e : cell i = cell j := congrArg Subtype.val eq
    have be : (L.get i).getD v.val false = (L.get j).getD v.val false := by
      apply Bool.eq_iff_iff.2
      rw [← mem_readMask, ← mem_readMask]
      exact iff_of_eq (congrArg (fun z : Finset (Fin n) => v ∈ z) e)
    change (L.get i)[a]?.getD false = (L.get j)[a]?.getD false at be
    rw [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb] at be
    exact be
  · intro s
    let v := s.val
    have hs : v ∈ candidates (adjacency n x) h := s.property
    rw [← candidateRows_covers] at hs
    obtain ⟨w, wm, we⟩ := List.mem_map.1 (List.mem_toFinset.1 hs)
    obtain ⟨i, eq⟩ := List.get_of_mem wm
    exact ⟨i, Subtype.ext (congrArg (readMask n) eq |>.trans we)⟩

section MatrixSpec

variable {n m : Nat} {K : Finset (Finset (Fin n))}
variable (e : Fin m ≃ ↥K) (cells : Word)
variable (cell : ∀ (i : Fin m) (v : Fin n), access n cells i.val v.val = true ↔ v ∈ (e i).val)
include cell

lemma countAt_spec (v : Fin n) :
    countAt n m cells v.val = (Finset.univ.filter fun i : ↥K => v ∈ i.val).card := by
  unfold countAt
  rw [count_finite]
  apply Finset.card_bij (fun i _ => e i)
  · intro i h
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (cell i v).1 (Finset.mem_filter.1 h).2⟩
  · intro i _ j _ eq
    exact e.injective eq
  · intro a ha
    refine ⟨e.symm a, Finset.mem_filter.2 ⟨Finset.mem_univ _, (cell _ v).2 ?_⟩, e.apply_symm_apply a⟩
    rw [e.apply_symm_apply]
    exact (Finset.mem_filter.1 ha).2

lemma validIncidence_spec : validIncidence n m cells = true ↔ Sparse K ∧ EveryVertex K := by
  unfold validIncidence
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    have cnt (v : Fin n) := h v.val v.isLt
    refine ⟨?_, ?_⟩
    · intro v a b c ha hb hc
      by_contra! bad
      have big : 2 < (Finset.univ.filter fun i : ↥K => v ∈ i.val).card := Finset.two_lt_card.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩,
        b, Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩, c, Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩, bad⟩
      rw [← countAt_spec e cells cell v] at big
      exact (cnt v).2.not_ge (by omega)
    · intro v
      have p := (cnt v).1
      rw [countAt_spec e cells cell v] at p
      obtain ⟨a, ha⟩ := Finset.card_pos.1 p
      exact ⟨a, (Finset.mem_filter.1 ha).2⟩
  · rintro ⟨sp, cover⟩ v hv
    let u : Fin n := ⟨v, hv⟩
    rw [show countAt n m cells v = _ from countAt_spec e cells cell u]
    constructor
    · obtain ⟨a, ha⟩ := cover u
      exact Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩⟩
    · by_contra! ge
      obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := Finset.two_lt_card.1 (show 2 <
        (Finset.univ.filter fun i : ↥K => u ∈ i.val).card by omega)
      exact (sp u a b c (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2
        (Finset.mem_filter.1 hc).2).elim hab (fun p => p.elim hac hbc)

lemma conflictBits_spec (i j : Fin m) :
    access m (conflictBits n m cells) i.val j.val = true ↔ conflict K (e i) (e j) := by
  unfold conflictBits gridWord conflict
  rw [matrix_bit _ _ _ i.isLt j.isLt]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true, List.mem_range]
  apply and_congr (not_congr (Fin.ext_iff.symm.trans e.injective.eq_iff.symm)) _
  constructor
  · rintro ⟨v,hv,ha,hb⟩
    exact ⟨⟨v,hv⟩, (cell i ⟨v,hv⟩).1 ha, (cell j ⟨v,hv⟩).1 hb⟩
  · rintro ⟨v,ha,hb⟩
    exact ⟨v.val,v.isLt,(cell i v).2 ha,(cell j v).2 hb⟩

lemma pinned_prop (i : Fin m) :
    pinned n m cells i.val = true ↔ ∃ v ∈ (e i).val, ∀ b : ↥K, v ∈ b.val → b = e i := by
  classical
  unfold pinned
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨v,hv,hit,one⟩
    let u : Fin n := ⟨v,hv⟩
    have is : u ∈ (e i).val := (cell i u).1 hit
    rw [show countAt n m cells v = _ from countAt_spec e cells cell u,
      Finset.card_eq_one_iff_existsUnique] at one
    obtain ⟨a, ha, uniq⟩ := one
    refine ⟨u,is,fun b hb => (uniq b (Finset.mem_filter.2 ⟨Finset.mem_univ _,hb⟩)).trans ?_⟩
    exact (uniq (e i) (Finset.mem_filter.2 ⟨Finset.mem_univ _,is⟩)).symm
  · rintro ⟨v,hv,uniq⟩
    refine ⟨v.val,v.isLt,(cell i v).2 hv,?_⟩
    rw [countAt_spec e cells cell v,Finset.card_eq_one_iff_existsUnique]
    exact ⟨e i,Finset.mem_filter.2 ⟨Finset.mem_univ _,hv⟩,fun b hb => uniq b (Finset.mem_filter.1 hb).2⟩

lemma pinned_spec (i : Fin m) :
    boolPin (vector m (pinned n m cells)) i = forced K (e i) := by
  classical
  unfold boolPin
  rw [vector_bit _ _ i.isLt]
  split
  · exact (forced_iff K (e i)).2 ((pinned_prop e cells cell i).1 (by assumption)) |>.symm
  · rename_i no
    rcases forced_cases K (e i) with hn | ht
    · exact hn.symm
    · exact (no ((pinned_prop e cells cell i).2 ((forced_iff K (e i)).1 ht))).elim

end MatrixSpec

lemma weight_equiv {A C : Type*} [Fintype A] [Fintype C] (e : A ≃ C) (f : C → Bool) :
    weight (f ∘ e) = weight f := by
  classical
  unfold weight
  apply Finset.card_bij (fun i _ => e i)
  · simp
  · exact fun _ _ _ _ eq => e.injective eq
  · intro c hc
    exact ⟨e.symm c, by simpa using hc, e.apply_symm_apply c⟩

lemma countEquiv {A C : Type*} [Fintype A] [Fintype C] (e : A ≃ C)
    (G : SimpleGraph C) (pin : C → Option Bool) (q : Nat) :
    countOptimal (G.comap e).Adj (pin ∘ e) q = countOptimal G.Adj pin q := by
  classical
  unfold countOptimal
  apply Finset.card_bij (fun f _ => f ∘ e.symm)
  · intro f hf
    obtain ⟨v,w⟩ := (Finset.mem_filter.1 hf).2
    have h : (f ∘ e.symm) ∘ e = f := by funext i; simp
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨?_, ?_⟩, ?_⟩
    · intro i b pin
      exact v.1 (e.symm i) b (by simpa using pin)
    · intro i j edge
      exact v.2 (e.symm i) (e.symm j) (by simpa using edge)
    · rwa [← weight_equiv e, h]
  · intro f _ g _ eq
    funext i
    simpa using congrFun eq (e i)
  · intro f hf
    obtain ⟨v,w⟩ := (Finset.mem_filter.1 hf).2
    refine ⟨f ∘ e, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      ⟨⟨fun i b h => v.1 (e i) b h, fun i j h => v.2 (e i) (e j) h⟩,
        (weight_equiv e f).trans w⟩⟩, ?_⟩
    funext i
    simp

set_option maxHeartbeats 1200000 in
lemma inputTally_characterize {n h q : Nat} (x : Word) (pos : 0 < n) :
    let K := candidates (adjacency n x) h
    (fromTally q (inputTally n q h x) = 0 ∨
      fromTally q (inputTally n q h x) = countCovers K q * q.factorial) ∧
    (Sparse K → EveryVertex K → Nonempty (Covers K q) →
      (∀ j < q, IsEmpty (Covers K j)) →
      fromTally q (inputTally n q h x) = countCovers K q * q.factorial) := by
  classical
  let K := candidates (adjacency n x) h
  let L := candidateRows n h (graphMatrix n x)
  let m := L.length
  let cells := packedCandidates n h (graphMatrix n x)
  let edges := conflictBits n m cells
  let cl := closureWord m edges
  let pins := vector m (pinned n m cells)
  let side := orientationBits m cl (parityBits m edges cl) pins
  let e : Fin m ≃ ↥K := maskEquiv n h x
  let G := (conflicts K).comap e
  let base : Fin m → Bool := fun i => side.getD i.val false
  have cell (i : Fin m) (v : Fin n) : access n cells i.val v.val = true ↔ v ∈ (e i).val := by
    exact (congrArg (fun b => b = true) (packed_cell n h (graphMatrix n x) i v)).to_iff.trans mem_readMask.symm
  have adjMatch (i j : Fin m) : access m edges i.val j.val = true ↔ G.Adj i j :=
    conflictBits_spec e cells cell i j
  have pinMatch : boolPin pins = forced K ∘ e := funext (pinned_spec e cells cell)
  have dom := validIncidence_spec e cells cell
  have vb := verifyBits_spec G edges adjMatch pins side
  have mv := minWeightBits_spec G edges adjMatch pins side
  have tib := tiesBits_spec G edges adjMatch pins side
  have run : inputTally n q h x =
      if validIncidence n m cells && (verifyBits m edges pins side &&
        decide (minWeightBits m cl pins side = q)) then 1 + tiesBits m cl pins side else 0 := by
    unfold inputTally
    dsimp only
    rw [packedCandidates_length, Nat.mul_div_cancel _ pos]
  have countMatch (sp : Sparse K) (ev : EveryVertex K) (j : Nat) :
      countOptimal G.Adj (boolPin pins) j = countCovers K j := by
    rw [pinMatch]
    exact (countEquiv e (conflicts K) (forced K) j).trans (count_matches_covers K sp ev j)
  have eval (sp : Sparse K) (ev : EveryVertex K) (ok : Valid G.Adj (boolPin pins) base)
      (w : minWeightBits m cl pins side = q) :
      fromTally q (inputTally n q h x) = countCovers K q * q.factorial := by
    have pass : (validIncidence n m cells && (verifyBits m edges pins side &&
        decide (minWeightBits m cl pins side = q))) = true :=
      (Bool.and_eq_true _ _).mpr ⟨dom.2 ⟨sp,ev⟩,
        (Bool.and_eq_true _ _).mpr ⟨vb.2 ok, decide_eq_true w⟩⟩
    rw [run, if_pos pass, fromTally, if_neg (by omega), Nat.add_sub_cancel_left, tib]
    have prod := count_minimizers G.Adj (boolPin pins) (componentOf G) base
      (component_onto G) (component_link G) ok
    have ws : (∑ c, minimum (boolPin pins) (componentOf G) base c) = q := mv.symm.trans w
    rw [ws, countMatch sp ev] at prod
    have pow : countCovers K q = 2 ^ tieCount (boolPin pins) (componentOf G) base := by
      rw [prod]
      simp only [optimal_card, tieCount]
      rw [Finset.prod_ite, Finset.prod_const]
      simp
    rw [pow]
  constructor
  · by_cases pass : (validIncidence n m cells && (verifyBits m edges pins side &&
        decide (minWeightBits m cl pins side = q))) = true
    · have hp := (Bool.and_eq_true _ _).mp pass
      have ht := (Bool.and_eq_true _ _).mp hp.2
      obtain ⟨sp,ev⟩ := dom.1 hp.1
      exact Or.inr (eval sp ev (vb.1 ht.1) (of_decide_eq_true ht.2))
    · exact Or.inl (by rw [run, if_neg pass]; rfl)
  · intro sp ev existsCover small
    obtain ⟨F⟩ := existsCover
    have vf : Valid (conflict K) (forced K) (selection K F.val) := by
      apply (valid_cover K sp ev _).2
      rw [selected_selection K F.property.1]
      exact F.property.2.2
    have existsValid : Valid G.Adj (boolPin pins) (selection K F.val ∘ e) := by
      rw [pinMatch]
      exact ⟨fun i r p => vf.1 (e i) r p, fun i j adj => vf.2 (e i) (e j) adj⟩
    have baseEq : base = orient G (boolPin pins) := funext (orientationBits_spec G edges adjMatch pins)
    have ok : Valid G.Adj (boolPin pins) base := baseEq.symm ▸ orient_valid G _ existsValid
    have hle := min_valid_weight G.Adj (boolPin pins) (componentOf G) base
      (component_onto G) (component_link G) ok existsValid
    rw [weight_equiv e, ← selected_card K, selected_selection K F.property.1, F.property.2.1] at hle
    let w := ∑ c, minimum (boolPin pins) (componentOf G) base c
    have hge : q ≤ w := by
      by_contra! neq
      have cardPos : 0 < countCovers K w := by
        rw [← countMatch sp ev, count_minimizers G.Adj (boolPin pins) (componentOf G) base
          (component_onto G) (component_link G) ok]
        apply Finset.prod_pos
        intro c _
        rw [optimal_card]
        split <;> omega
      unfold countCovers at cardPos
      exact (Fintype.card_pos_iff.mp cardPos).elim (fun s => (small w neq).false s)
    exact eval sp ev ok (mv.trans (le_antisymm hle hge))

lemma localCount_le {n : Nat} (x : Word) (h q : Nat) (pos : 0 < n) :
    fromTally q (inputTally n q h x) ≤ properCount (adjacency n x) q := by
  classical
  rcases (inputTally_characterize (h := h) (q := q) x pos).1 with zero | count
  · rw [zero]
    exact Nat.zero_le _
  · rw [count]
    let K := candidates (adjacency n x) h
    have nonempty : ∀ s ∈ K, s.Nonempty := fun s hs =>
      Finset.card_pos.mp ((by decide : 0 < 1).trans_le
        ((le_max_left _ _).trans (candidate_has_properties (adjacency n x) hs).1))
    rw [← count_labelings K q nonempty]
    unfold labelCount properCount
    apply Finset.card_le_card
    intro f hf
    apply Finset.mem_filter.2
    exact ⟨Finset.mem_univ _, (proper_iff_rows (adjacency n x)).2
      (fun i => (candidate_has_properties (adjacency n x) ((Finset.mem_filter.1 hf).2 i)).2.1)⟩

lemma localCount_eq {n h q : Nat} (x : Word) (pos : 0 < n)
    (z : Fin n → Fin q) (size : ∀ i, max 1 (2*h) ≤ (row z i).card)
    (degree : ∀ v, (misses (adjacency n x) z v).card ≤ h) :
    fromTally q (inputTally n q h x) = properCount (adjacency n x) q := by
  classical
  apply le_antisymm (localCount_le x h q pos)
  let adj := adjacency n x
  by_cases sat : ∃ f : Fin n → Fin q, Proper adj f
  · obtain ⟨f,hf⟩ := sat
    let K := candidates adj h
    have spec := promised_colourings_as_sparse_covers adj z (adjacency_sym n x) degree size
    have ev : EveryVertex K := fun v => ⟨⟨row f (f v),(spec.1 f).1 hf _⟩,(mem_row f).2 rfl⟩
    have sp : Sparse K := by
      intro v a b c va vb vc
      simpa only [Subtype.ext_iff] using
        spec.2 ⟨f,hf⟩ v a.val a.property b.val b.property c.val c.property va vb vc
    have nonempty : ∀ s ∈ K, s.Nonempty := fun s hs =>
      Finset.card_pos.mp ((by decide : 0 < 1).trans_le
        ((le_max_left _ _).trans (candidate_has_properties adj hs).1))
    have noSmall (j : Nat) (hj : j < q) : IsEmpty (Covers K j) :=
      ⟨fun F => hj.not_ge (F.property.2.1 ▸ no_smaller_cover adj z degree size F.property.1 F.property.2.2)⟩
    have got := (inputTally_characterize (n := n) (h := h) (q := q) x pos).2 sp ev
      ⟨coverOf nonempty (⟨f, (spec.1 f).1 hf⟩ : Labelings K q)⟩ noSmall
    rw [got, ← count_labelings K q nonempty]
    unfold properCount labelCount
    apply Finset.card_le_card
    intro f hf
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (spec.1 f).1 (Finset.mem_filter.1 hf).2⟩
  · unfold properCount
    have nil : (Finset.univ.filter fun f : Fin n → Fin q => Proper adj f) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.2 fun f hf => sat ⟨f, (Finset.mem_filter.1 hf).2⟩
    change (Finset.univ.filter fun f : Fin n → Fin q => Proper adj f).card ≤ _
    rw [nil]
    exact Nat.zero_le _

lemma maxInputTally_le {n : Nat} (x : Word) (q : Nat) (pos : 0 < n) :
    fromTally q (maxInputTally n q x) ≤ properCount (adjacency n x) q := by
  unfold maxInputTally
  induction List.range (n+1) with
  | nil => exact Nat.zero_le _
  | cons h L ih =>
    simp only [List.foldr_cons]
    rcases le_total (inputTally n q h x) (L.foldr (fun h t => max (inputTally n q h x) t) 0) with le | ge
    · simpa only [max_eq_right le] using ih
    · simpa only [max_eq_left ge] using localCount_le x h q pos

lemma maxInputTally_ge {n h : Nat} (x : Word) (q : Nat) (hi : h ≤ n) :
    inputTally n q h x ≤ maxInputTally n q x := by
  unfold maxInputTally
  have aux (L : List Nat) (hm : h ∈ L) :
      inputTally n q h x ≤ L.foldr (fun i t => max (inputTally n q i x) t) 0 := by
    induction L with
    | nil => simp at hm
    | cons i L ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.1 hm with he | ht
      · subst i
        exact le_max_left _ _
      · exact (ih ht).trans (le_max_right _ _)
  exact aux _ (List.mem_range.2 (by omega))


lemma size_le_choose (n : Nat) : n ≤ n.choose 2 + 2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    omega

lemma input_read (n q : Nat) (x : Word) (len : x.length = n.choose 2) :
    let w := encInput (n,q,x)
    inputSize w = n ∧
      inputColours w = (if q ≤ w.length+2 then q else 0) ∧ inputPayload w = x := by
  let w := encInput (n,q,x)
  change inputSize w = n ∧ inputColours w = (if q ≤ w.length+2 then q else 0) ∧ inputPayload w = x
  have tail : readField true w = PEqualNP.CircuitLowerBounds.encodeNat q ++ x := by
    unfold w encInput
    rw [List.append_assoc, read_nat]
    rfl
  have first : readField false w = n.bits := by
    unfold w encInput
    rw [List.append_assoc, read_nat]
    rfl
  have size : n ≤ w.length + 2 := by
    have h := size_le_choose n
    dsimp only [w, encInput]
    simp only [List.length_append]
    omega
  refine ⟨?_, ?_, ?_⟩
  · unfold inputSize
    rw [first, decodeSmall_exact, if_pos size]
  · unfold inputColours
    rw [tail, read_nat]
    exact decodeSmall_exact _ _
  · unfold inputPayload
    rw [tail, read_nat]
    rfl


lemma runCount_spec (n q : Nat) (x : Word) (hq : 2 ≤ q) (len : x.length = n.choose 2) :
    let adj := adjacency n x
    let answer := runCount (encInput (n,q,x))
    answer ≤ properCount adj q ∧
      ∀ h (z : Fin n → Fin q), (∀ i, max 1 (2*h) ≤ (row z i).card) →
        (∀ v, (misses adj z v).card ≤ h) → answer = properCount adj q := by
  dsimp only
  obtain ⟨ns, qs, xs⟩ := input_read n q x len
  unfold runCount
  rw [ns, qs, xs]
  by_cases qn : q ≤ n
  · have fits : q ≤ (encInput (n,q,x)).length+2 := by
      have h := size_le_choose n
      simp only [encInput, List.length_append]
      omega
    rw [if_pos fits, if_pos ⟨hq,qn⟩]
    have pos : 0 < n := by omega
    refine ⟨maxInputTally_le x q pos, fun h z size degree => ?_⟩
    apply le_antisymm (maxInputTally_le x q pos)
    have lo := size (⟨0, by omega⟩ : Fin q)
    have cap := Finset.card_le_univ (row z (⟨0, by omega⟩ : Fin q))
    simp only [Fintype.card_fin] at cap
    rw [← localCount_eq x pos z size degree]
    exact fromTally_mono q (maxInputTally_ge x q (by omega))
  · have zero :
        ¬(2 ≤ (if q ≤ (encInput (n,q,x)).length+2 then q else 0) ∧
         (if q ≤ (encInput (n,q,x)).length+2 then q else 0) ≤ n) := by
      split <;> omega
    rw [if_neg zero]
    refine ⟨Nat.zero_le _, fun h z size _ => ?_⟩
    have onto : Function.Surjective z := fun i => by
      obtain ⟨v,hv⟩ := Finset.card_pos.1 (show 0 < (row z i).card from (by have := size i; omega))
      exact ⟨v,(mem_row z).1 hv⟩
    exact (qn (by simpa using Fintype.card_le_of_surjective z onto)).elim

lemma runCorrect :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ (n q : Nat) (x : List Bool), 2 ≤ q → x.length = Nat.choose n 2 →
      let sites := (Finset.univ : Finset (Fin n))
      let adj := fun (u v : Fin n) =>
        let a := min u.val v.val
        let b := max u.val v.val
        u ≠ v ∧ x.getD (a*(2*n-a-1)/2 + (b-a-1)) false = true
      let count := ((Finset.univ : Finset (Fin n → Fin q)).filter
        (fun f => ∀ u v, adj u v → f u ≠ f v)).card
      runCount (encInput (n,q,x)) ≤ count ∧
      ∀ (h : Nat) (z : Fin n → Fin q),
        (∀ i, max 1 (2*h) ≤ (sites.filter (fun v => z v = i)).card) →
        (∀ v, (sites.filter (fun u => z u ≠ z v ∧ ¬adj u v)).card ≤ h) →
        runCount (encInput (n,q,x)) = count := by
  intro n q x hq len
  obtain ⟨bound, exactness⟩ := runCount_spec n q x hq len
  have eqCount :
      properCount (adjacency n x) q =
      (@Finset.filter (Fin n → Fin q)
        (fun f => ∀ u v, adjacency n x u v → f u ≠ f v)
        (fun _ => Classical.propDecidable _)
        (@Finset.univ _ (@Pi.instFintype (Fin n) (fun _ => Fin q)
          (fun _ _ => Classical.propDecidable _) (Fin.fintype n) (fun _ => Fin.fintype q)))).card := by
    unfold properCount
    apply congrArg Finset.card
    exact chosen_filter_eq (fun f => Proper (adjacency n x) f) _ _ _ _
  have bound' := bound.trans_eq eqCount
  refine ⟨bound', fun h z size degree => ?_⟩
  change runCount (encInput (n,q,x)) = _
  refine (exactness h z ?_ ?_).trans eqCount
  · intro i
    have eq : row z i = @Finset.filter (Fin n) (fun v => z v = i)
        (fun _ => Classical.propDecidable _) Finset.univ := by
      ext v
      simp only [mem_row, Finset.mem_filter, Finset.mem_univ, true_and]
    exact eq.symm ▸ size i
  · intro v
    have eq : misses (adjacency n x) z v =
        @Finset.filter (Fin n) (fun u => z u ≠ z v ∧ ¬ adjacency n x u v)
          (fun _ => Classical.propDecidable _) Finset.univ := by
      ext u
      simp only [mem_misses, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [show adjacency n x v u ↔ adjacency n x u v from
        ⟨adjacency_sym n x v u, adjacency_sym n x u v⟩]
    exact eq.symm ▸ degree v

end WordCode

end MachineCode

end PEqualNP.Outside.L_meta_77447

set_option maxHeartbeats 800000 in
theorem PEqualNP.Outside.L_meta_77447 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
let code := PEqualNP.CircuitLowerBounds.encodeNat
let enc := fun p : Nat × Nat × List Bool => code p.1 ++ code p.2.1 ++ p.2.2
∃ solve : Nat × Nat × List Bool → Nat,
  PEqualNP.Library.ComputableInPolyTime enc code solve ∧
  ∀ (n q : Nat) (x : List Bool), 2 ≤ q → x.length = Nat.choose n 2 →
    let sites := (Finset.univ : Finset (Fin n))
    let adj := fun (u v : Fin n) =>
      let a := min u.val v.val
      let b := max u.val v.val
      u ≠ v ∧ x.getD (a*(2*n-a-1)/2 + (b-a-1)) false = true
    let count := ((Finset.univ : Finset (Fin n → Fin q)).filter
      (fun f => ∀ u v, adj u v → f u ≠ f v)).card
    solve (n,q,x) ≤ count ∧
    ∀ (h : Nat) (z : Fin n → Fin q),
      (∀ i, max 1 (2*h) ≤ (sites.filter (fun v => z v = i)).card) →
      (∀ v, (sites.filter (fun u => z u ≠ z v ∧ ¬adj u v)).card ≤ h) →
      solve (n,q,x) = count) := by
  exact ⟨PEqualNP.Outside.L_meta_77447.MachineCode.WordCode.runCount ∘
    PEqualNP.Outside.L_meta_77447.MachineCode.WordCode.encInput,
    PEqualNP.Outside.L_meta_77447.MachineCode.WordCode.runCount_machine,
    PEqualNP.Outside.L_meta_77447.MachineCode.WordCode.runCorrect⟩
