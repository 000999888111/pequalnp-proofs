import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1752_aux

lemma conn {α : Type*} [DecidableEq α] (B : Finset α) :
    ∀ (X : Finset (Finset α)) (g : Finset α → Bool), (X.card < B.card ∨ X = ∅) →
    (∀ u ⊆ B, ∀ j ∈ B, j ∉ u → u ∉ X → insert j u ∉ X → g u = g (insert j u)) →
    ∀ u ⊆ B, ∀ v ⊆ B, u ∉ X → v ∉ X → g u = g v := by
  induction B using Finset.induction_on with
  | empty =>
    intro X g _ _ u hu v hv _ _
    rw [Finset.subset_empty] at hu hv
    rw [hu, hv]
  | @insert a B haB ih =>
    intro X g hX hadj
    set X0 := X.filter (fun w => a ∉ w) with hX0
    set X1 := (X.filter (fun w => a ∈ w)).image (fun w => w.erase a) with hX1
    have mem0 : ∀ u ⊆ B, (u ∈ X ↔ u ∈ X0) := by
      intro u hu
      have : a ∉ u := fun h => haB (hu h)
      simp [hX0, this]
    have mem1 : ∀ u ⊆ B, (insert a u ∈ X ↔ u ∈ X1) := by
      intro u hu
      have hau : a ∉ u := fun h => haB (hu h)
      simp only [hX1, Finset.mem_image, Finset.mem_filter]
      constructor
      · intro h
        exact ⟨insert a u, ⟨h, Finset.mem_insert_self _ _⟩, Finset.erase_insert hau⟩
      · rintro ⟨w, ⟨hw, haw⟩, rfl⟩
        rwa [Finset.insert_erase haw]
    have hcard : X0.card + X1.card ≤ X.card := by
      have h1 : X1.card ≤ (X.filter (fun w => a ∈ w)).card := Finset.card_image_le
      have h2 := Finset.card_filter_add_card_filter_not (s := X) (fun w => a ∈ w)
      simp only [hX0] at *
      omega
    have hBc : (insert a B).card = B.card + 1 := Finset.card_insert_of_notMem haB

    have adj0 : ∀ u ⊆ B, ∀ j ∈ B, j ∉ u → u ∉ X0 → insert j u ∉ X0 → g u = g (insert j u) := by
      intro u hu j hj hju h1 h2
      have hiu : insert j u ⊆ B := Finset.insert_subset hj hu
      exact hadj u (hu.trans (Finset.subset_insert _ _)) j (Finset.mem_insert_of_mem hj) hju
        ((mem0 u hu).not.mpr h1) ((mem0 _ hiu).not.mpr h2)
    have adj1 : ∀ u ⊆ B, ∀ j ∈ B, j ∉ u → u ∉ X1 → insert j u ∉ X1 →
        g (insert a u) = g (insert a (insert j u)) := by
      intro u hu j hj hju h1 h2
      have hiu : insert j u ⊆ B := Finset.insert_subset hj hu
      have hja : j ≠ a := fun h => haB (h ▸ hj)
      have e : insert a (insert j u) = insert j (insert a u) := Finset.insert_comm _ _ _
      rw [e]
      refine hadj (insert a u) (Finset.insert_subset_insert _ hu) j (Finset.mem_insert_of_mem hj) ?_
        ((mem1 u hu).not.mpr h1) ?_
      · simp [hja, hju]
      · rw [← e]; exact (mem1 _ hiu).not.mpr h2
    have cross : ∀ u ⊆ B, u ∉ X0 → u ∉ X1 → g u = g (insert a u) := by
      intro u hu h0 h1
      have hau : a ∉ u := fun h => haB (hu h)
      exact hadj u (hu.trans (Finset.subset_insert _ _)) a (Finset.mem_insert_self _ _) hau
        ((mem0 u hu).not.mpr h0) ((mem1 u hu).not.mpr h1)

    have split : ∀ u ⊆ insert a B, (a ∉ u ∧ u ⊆ B) ∨ (a ∈ u ∧ u.erase a ⊆ B ∧ u = insert a (u.erase a)) := by
      intro u hu
      by_cases h : a ∈ u
      · right
        refine ⟨h, ?_, (Finset.insert_erase h).symm⟩
        intro x hx
        have hx' := Finset.mem_erase.mp hx
        rcases Finset.mem_insert.mp (hu hx'.2) with h' | h'
        · exact absurd h' hx'.1
        · exact h'
      · left
        refine ⟨h, ?_⟩
        intro x hx
        rcases Finset.mem_insert.mp (hu hx) with h' | h'
        · exact absurd (h' ▸ hx) h
        · exact h'

    suffices hc : ∃ c, ∀ u ⊆ insert a B, u ∉ X → g u = c by
      obtain ⟨c, hc⟩ := hc
      intro u hu v hv hu' hv'
      rw [hc u hu hu', hc v hv hv']
    have hXle : X0.card + X1.card ≤ B.card := by
      rcases hX with h | h
      · omega
      · subst h; simp [hX0, hX1]
    obtain ⟨w, hwB, hw0, hw1⟩ : ∃ w ⊆ B, w ∉ X0 ∧ w ∉ X1 := by
      by_contra hne
      push Not at hne
      have hsub : B.powerset ⊆ X0 ∪ X1 := by
        intro w hw
        rw [Finset.mem_powerset] at hw
        by_cases h0 : w ∈ X0
        · exact Finset.mem_union_left _ h0
        · exact Finset.mem_union_right _ (hne w hw h0)
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le X0 X1
      rw [Finset.card_powerset] at h1
      have h3 : B.card < 2 ^ B.card := Nat.lt_two_pow_self
      omega
    have f0 : (X0.card < B.card ∨ X0 = ∅) → ∀ u ⊆ B, u ∉ X0 → g u = g w :=
      fun hA u hu hu0 => ih X0 g hA adj0 u hu w hwB hu0 hw0
    have f1 : (X1.card < B.card ∨ X1 = ∅) → ∀ u ⊆ B, u ∉ X1 → g (insert a u) = g w := by
      intro hB u hu hu1
      rw [cross w hwB hw0 hw1]
      exact ih X1 (fun v => g (insert a v)) hB adj1 u hu w hwB hu1 hw1
    have nA : ¬ (X0.card < B.card ∨ X0 = ∅) → X1 = ∅ := by
      intro h; push Not at h
      apply Finset.card_eq_zero.mp; omega
    have nB : ¬ (X1.card < B.card ∨ X1 = ∅) → X0 = ∅ := by
      intro h; push Not at h
      apply Finset.card_eq_zero.mp; omega
    have face0 : ∀ u ⊆ B, u ∉ X0 → g u = g w := by
      by_cases hA : X0.card < B.card ∨ X0 = ∅
      · exact f0 hA
      · have e := nA hA
        intro u hu hu0
        have hu1 : u ∉ X1 := by rw [e]; simp
        rw [cross u hu hu0 hu1]
        exact f1 (Or.inr e) u hu hu1
    have face1 : ∀ u ⊆ B, u ∉ X1 → g (insert a u) = g w := by
      by_cases hB : X1.card < B.card ∨ X1 = ∅
      · exact f1 hB
      · have e := nB hB
        intro u hu hu1
        have hu0 : u ∉ X0 := by rw [e]; simp
        rw [← cross u hu hu0 hu1]
        exact face0 u hu hu0
    refine ⟨g w, fun u hu huX => ?_⟩
    rcases split u hu with ⟨hau, huB⟩ | ⟨hau, heB, he⟩
    · exact face0 u huB ((mem0 u huB).not.mp huX)
    · rw [he] at huX ⊢
      exact face1 _ heB ((mem1 _ heB).not.mp huX)

lemma parity {k : ℕ} (C : Finset (Finset (Fin k))) (x0 : Fin k)
    (hcode : ∀ c ∈ C, ∀ j, j ∉ c → insert j c ∉ C)
    (hk : 2 ≤ k) (hbig : 2 ^ (k - 1) < C.card + (k - 1)) (h0 : ∅ ∈ C) :
    ∀ c ∈ C, c.card % 2 = 0 := by
  classical
  set B : Finset (Fin k) := Finset.univ.erase x0 with hB
  have hBc : B.card = k - 1 := by
    rw [hB, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have x0B : x0 ∉ B := by simp [hB]
  have subB : ∀ u : Finset (Fin k), x0 ∉ u → u ⊆ B := by
    intro u hu y hy
    simp only [hB, Finset.mem_erase, Finset.mem_univ, and_true]
    rintro rfl; exact hu hy
  have inj : Set.InjOn (fun c : Finset (Fin k) => c.erase x0) C := by
    intro c hc c' hc' he
    simp only at he
    by_cases h1 : x0 ∈ c <;> by_cases h2 : x0 ∈ c'
    · rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, he]
    · exfalso
      rw [Finset.erase_eq_of_notMem h2] at he
      have : c = insert x0 c' := by rw [← he, Finset.insert_erase h1]
      exact hcode c' hc' x0 h2 (this ▸ hc)
    · exfalso
      rw [Finset.erase_eq_of_notMem h1] at he
      have : c' = insert x0 c := by rw [he, Finset.insert_erase h2]
      exact hcode c hc x0 h1 (this ▸ hc')
    · rwa [Finset.erase_eq_of_notMem h1, Finset.erase_eq_of_notMem h2] at he
  set P := C.image (fun c : Finset (Fin k) => c.erase x0) with hP
  have hPc : P.card = C.card := Finset.card_image_of_injOn inj
  have hPsub : P ⊆ B.powerset := by
    intro u hu
    rw [hP, Finset.mem_image] at hu
    obtain ⟨c, _, rfl⟩ := hu
    rw [Finset.mem_powerset]
    exact subB _ (Finset.notMem_erase _ _)
  set X := B.powerset \ P with hX
  have hXc : X.card < B.card := by
    rw [hX, Finset.card_sdiff, Finset.inter_eq_left.mpr hPsub, Finset.card_powerset, hBc]
    exact (by rw [hPc]; omega : 2 ^ (k - 1) - P.card < k - 1)
  let lift : Finset (Fin k) → Finset (Fin k) := fun u => if u ∈ C then u else insert x0 u
  let g : Finset (Fin k) → Bool := fun u => decide ((lift u).card % 2 = 0)
  have notX : ∀ u ⊆ B, u ∉ X → ∃ c ∈ C, c.erase x0 = u := by
    intro u hu hX'
    have : u ∈ P := by
      by_contra hn
      exact hX' (by rw [hX, Finset.mem_sdiff, Finset.mem_powerset]; exact ⟨hu, hn⟩)
    rw [hP, Finset.mem_image] at this
    exact this
  have x0u : ∀ u ⊆ B, x0 ∉ u := fun u hu h => x0B (hu h)
  have surv : ∀ u ⊆ B, u ∉ X → (u ∉ C → insert x0 u ∈ C) := by
    intro u hu hX' huC
    obtain ⟨c, hc, rfl⟩ := notX u hu hX'
    by_cases h : x0 ∈ c
    · rwa [Finset.insert_erase h]
    · rw [Finset.erase_eq_of_notMem h] at huC; exact absurd hc huC
  have adj : ∀ u ⊆ B, ∀ j ∈ B, j ∉ u → u ∉ X → insert j u ∉ X → g u = g (insert j u) := by
    intro u hu j hj hju h1 h2
    have hjx : j ≠ x0 := fun h => x0B (h ▸ hj)
    have hx0u := x0u u hu
    have hx0ju : x0 ∉ insert j u := by simp [Ne.symm hjx, hx0u]
    simp only [g, lift]
    by_cases hC1 : u ∈ C <;> by_cases hC2 : insert j u ∈ C
    · exact absurd hC2 (hcode u hC1 j hju)
    · have h3 := surv _ (Finset.insert_subset hj hu) h2 hC2
      simp only [hC1, hC2, ite_true, ite_false]
      rw [Finset.card_insert_of_notMem hx0ju, Finset.card_insert_of_notMem hju]
      simp; omega
    · simp only [hC1, hC2, ite_true, ite_false]
      rw [Finset.card_insert_of_notMem hx0u, Finset.card_insert_of_notMem hju]
    · exfalso
      have h3 := surv _ (Finset.insert_subset hj hu) h2 hC2
      have h4 := surv u hu h1 hC1
      have hj' : j ∉ insert x0 u := by simp [hjx, hju]
      rw [Finset.insert_comm] at h3
      exact hcode _ h4 j hj' h3
  have hcon := conn B X g (Or.inl hXc) adj
  have e0 : (∅ : Finset (Fin k)) ∉ X := by
    intro h
    rw [hX, Finset.mem_sdiff] at h
    apply h.2
    rw [hP, Finset.mem_image]
    exact ⟨∅, h0, Finset.erase_empty _⟩
  have g0 : g ∅ = true := by simp [g, lift, h0]
  intro c hc
  have hu : c.erase x0 ⊆ B := subB _ (Finset.notMem_erase _ _)
  have huX : c.erase x0 ∉ X := by
    intro h
    rw [hX, Finset.mem_sdiff] at h
    apply h.2
    rw [hP, Finset.mem_image]
    exact ⟨c, hc, rfl⟩
  have hg := hcon _ hu ∅ (Finset.empty_subset _) huX e0
  rw [g0] at hg
  have hl : lift (c.erase x0) = c := by
    simp only [lift]
    by_cases h : x0 ∈ c
    · have : c.erase x0 ∉ C := by
        intro h'
        have := hcode _ h' x0 (Finset.notMem_erase _ _)
        rw [Finset.insert_erase h] at this
        exact this hc
      rw [ite_cond_eq_false _ _ (eq_false this), Finset.insert_erase h]
    · rw [Finset.erase_eq_of_notMem h, ite_cond_eq_true _ _ (eq_true hc)]
  simp only [g] at hg
  rw [hl] at hg
  simpa using hg

lemma dist_par {α : Type*} [DecidableEq α] (x y : Finset α) :
    (x \ y).card + (y \ x).card + 2 * (x ∩ y).card = x.card + y.card := by
  have h1 := Finset.card_sdiff_add_card_inter x y
  have h2 := Finset.card_sdiff_add_card_inter y x
  rw [Finset.inter_comm] at h2
  omega

lemma dist_zero {α : Type*} [DecidableEq α] (x y : Finset α)
    (h : (x \ y).card + (y \ x).card = 0) : x = y := by
  have h1 : (x \ y) = ∅ := Finset.card_eq_zero.mp (by omega)
  have h2 : (y \ x) = ∅ := Finset.card_eq_zero.mp (by omega)
  rw [Finset.sdiff_eq_empty_iff_subset] at h1 h2
  exact Finset.Subset.antisymm h1 h2

lemma dist_even {α : Type*} [DecidableEq α] (x y : Finset α) (hxy : x ≠ y)
    (hx : x.card % 2 = 0) (hy : y.card % 2 = 0) : 2 ≤ (x \ y).card + (y \ x).card := by
  have h := dist_par x y
  have h0 : (x \ y).card + (y \ x).card ≠ 0 := fun h' => hxy (dist_zero x y h')
  omega

lemma dist_disj {α : Type*} [DecidableEq α] (x y : Finset α) (h : Disjoint x y) :
    (x \ y).card + (y \ x).card = x.card + y.card := by
  rw [Finset.sdiff_eq_self_of_disjoint h, Finset.sdiff_eq_self_of_disjoint h.symm]

lemma dist_ins {α : Type*} [DecidableEq α] (x : Finset α) (j : α) (h : j ∉ x) :
    (x \ insert j x).card + (insert j x \ x).card = 1 := by
  have e1 : x \ insert j x = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_insert _ _)
  have e2 : insert j x \ x = {j} := by
    ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact h1
      · exact absurd h1 h2
    · rintro rfl; exact ⟨Or.inl rfl, h⟩
  rw [e1, e2]; simp

lemma dist_univ {k : ℕ} (x : Finset (Fin k)) :
    (x \ Finset.univ).card + (Finset.univ \ x).card = k - x.card := by
  rw [Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _), Finset.card_sdiff,
    Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  simp

lemma evens_split {k : ℕ} (hk : 2 ≤ k) (x : Fin k) :
    (((Finset.univ : Finset (Finset (Fin k))).filter (fun s => s.card % 2 = 0)).filter
        (fun s => x ∈ s)).card =
    (((Finset.univ : Finset (Finset (Fin k))).filter (fun s => s.card % 2 = 0)).filter
        (fun s => x ∉ s)).card := by
  obtain ⟨y, hy⟩ : ∃ y : Fin k, y ≠ x := by
    by_cases h : x.val = 0
    · exact ⟨⟨1, by omega⟩, fun h' => by simp [Fin.ext_iff] at h'; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h' => by simp [Fin.ext_iff] at h'; omega⟩
  set t : Finset (Fin k) := {x, y} with ht
  have tc : t.card = 2 := by rw [ht, Finset.card_pair hy.symm]
  have cardsd : ∀ s : Finset (Fin k), (symmDiff s t).card % 2 = s.card % 2 := by
    intro s
    have e : (symmDiff s t).card = (s \ t).card + (t \ s).card := by
      rw [symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
    have := dist_par s t
    omega
  have memx : ∀ s : Finset (Fin k), (x ∈ symmDiff s t ↔ x ∉ s) := by
    intro s; simp [Finset.mem_symmDiff, ht]
  apply Finset.card_nbij' (fun s => symmDiff s t) (fun s => symmDiff s t)
  · intro s hs
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hs ⊢
    refine ⟨?_, ?_⟩
    · rw [cardsd]; exact hs.1
    · rw [memx]; exact not_not.mpr hs.2
  · intro s hs
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hs ⊢
    refine ⟨?_, ?_⟩
    · rw [cardsd]; exact hs.1
    · rw [memx]; exact hs.2
  · intro s _; exact symmDiff_symmDiff_cancel_right t s
  · intro s _; exact symmDiff_symmDiff_cancel_right t s

lemma main (k n : ℕ) (hk2 : 2 ≤ k) (hke : k % 2 = 0) :
  2^(k-1) < 2*n+2+(k-1) → ∀ a : Fin n × Bool → Finset (Fin k),
    (∀ i : Fin n, Disjoint (a (i,false)) (a (i,true))) →
    let U := fun i : Fin n => a (i,false) ∪ a (i,true)
    let dist := fun (x y : Finset (Fin k)) => (x \ y).card + (y \ x).card
    let allWords := (Finset.univ : Finset (Fin n × Bool)).image a
    let evenWords := (Finset.univ : Finset (Finset (Fin k))).filter (fun x => x.card % 2 = 0)
    let holes := evenWords \ (insert ∅ (insert Finset.univ allWords))
    ((∀ v, 2 ≤ (a v).card) ∧
      (∀ v i, 2 ≤ dist (a v) (U i)) ∧
      (∀ v z : Fin n × Bool, v.1 ≠ z.1 → 2 ≤ dist (a v) (a z)) ↔
      Function.Injective a ∧
      (∀ v, a v ∈ evenWords ∧ a v ≠ ∅ ∧ a v ≠ Finset.univ) ∧
      (∀ i, U i = Finset.univ ∨ U i ∈ holes) ∧
      ∀ x : Fin k,
        2*(holes.filter (fun h => x ∈ h)).card =
          holes.card + 2*((Finset.univ : Finset (Fin n)).filter (fun i => x ∉ U i)).card) := by
  intro hclose a hdisj U dist allWords evenWords holes
  have memE : ∀ s : Finset (Fin k), s ∈ evenWords ↔ s.card % 2 = 0 := by
    intro s; simp [evenWords]
  have univc : (Finset.univ : Finset (Fin k)).card = k := by simp
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hd : ∀ x y : Finset (Fin k), dist x y = (x \ y).card + (y \ x).card := fun _ _ => rfl
    have hUd : ∀ i, U i = a (i,false) ∪ a (i,true) := fun _ => rfl
    have hcl : 2^(k-1) < 2*n+2+(k-1) := hclose
    have partner : ∀ v : Fin n × Bool, Disjoint (a v) (a (v.1, !v.2)) := by
      rintro ⟨i, b⟩; cases b
      · exact hdisj i
      · exact (hdisj i).symm
    have hsmall : ∀ v, (a v).card + 2 ≤ k := by
      intro v
      have h := Finset.card_union_of_disjoint (partner v)
      have hle := Finset.card_le_univ (a v ∪ a (v.1, !v.2))
      rw [Fintype.card_fin] at hle
      have := h1 (v.1, !v.2)
      omega
    have hne : ∀ v z, v ≠ z → 2 ≤ dist (a v) (a z) := by
      intro v z hvz
      by_cases h : v.1 = z.1
      · have hz : z = (v.1, !v.2) := by
          obtain ⟨i, b⟩ := v; obtain ⟨j, c⟩ := z
          simp only at h ⊢; subst h
          cases b <;> cases c <;> simp_all
        rw [hd, dist_disj _ _ (hz ▸ partner v)]
        have := h1 v; omega
      · exact h3 v z h
    have hinj : Function.Injective a := by
      intro v z he
      by_contra hvz
      have := hne v z hvz
      rw [hd, he] at this; simp at this
    set C := insert (∅ : Finset (Fin k)) (insert Finset.univ allWords) with hC
    have memA : ∀ c, c ∈ allWords ↔ ∃ v, a v = c := by
      intro c; simp [allWords]
    have memC : ∀ c, c ∈ C ↔ c = ∅ ∨ c = Finset.univ ∨ ∃ v, a v = c := by
      intro c; rw [hC, Finset.mem_insert, Finset.mem_insert, memA]
    have e_ne_u : (∅ : Finset (Fin k)) ≠ Finset.univ := by
      intro h; have := congrArg Finset.card h; rw [univc] at this; simp at this; omega
    have av_ne_e : ∀ v, a v ≠ ∅ := fun v h => by have := h1 v; rw [h, Finset.card_empty] at this; omega
    have av_ne_u : ∀ v, a v ≠ Finset.univ := fun v h => by
      have := hsmall v; rw [h, univc] at this; omega
    have key : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → 2 ≤ (c \ c').card + (c' \ c).card := by
      have symm : ∀ c c' : Finset (Fin k),
          (c \ c').card + (c' \ c).card = (c' \ c).card + (c \ c').card := fun _ _ => add_comm _ _
      have de : ∀ v, 2 ≤ (a v \ ∅).card + (∅ \ a v).card := fun v => by simpa using h1 v
      have du : ∀ v, 2 ≤ (a v \ Finset.univ).card + (Finset.univ \ a v).card := fun v => by
        rw [dist_univ]; have := hsmall v; omega
      have deu : 2 ≤ ((∅ : Finset (Fin k)) \ Finset.univ).card + ((Finset.univ : Finset (Fin k)) \ ∅).card := by
        simp only [Finset.empty_sdiff, Finset.sdiff_empty, Finset.card_empty, univc]; omega
      intro c hc c' hc' hcc
      rw [memC] at hc hc'
      rcases hc with rfl | rfl | ⟨v, rfl⟩ <;> rcases hc' with rfl | rfl | ⟨z, rfl⟩
      · exact absurd rfl hcc
      · exact deu
      · rw [symm]; exact de z
      · rw [symm]; exact deu
      · exact absurd rfl hcc
      · rw [symm]; exact du z
      · exact de v
      · exact du v
      · exact hne v z (fun h => hcc (by rw [h]))
    have hcode : ∀ c ∈ C, ∀ j, j ∉ c → insert j c ∉ C := by
      intro c hc j hj hi
      have := key c hc _ hi (fun h => hj (by rw [h]; exact Finset.mem_insert_self j c))
      rw [dist_ins c j hj] at this; omega
    have hAc : allWords.card = 2*n := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_bool]; ring
    have e1 : Finset.univ ∉ allWords := by
      rw [memA]; rintro ⟨v, hv⟩; exact av_ne_u v hv
    have e2 : (∅ : Finset (Fin k)) ∉ insert Finset.univ allWords := by
      rw [Finset.mem_insert, memA]
      rintro (h | ⟨v, hv⟩)
      · exact e_ne_u h
      · exact av_ne_e v hv
    have hCc : C.card = 2*n+2 := by
      rw [hC, Finset.card_insert_of_notMem e2, Finset.card_insert_of_notMem e1, hAc]
    have hpar := parity C ⟨0, by omega⟩ hcode hk2 (by rw [hCc]; omega)
      ((memC _).mpr (Or.inl rfl))
    have avC : ∀ v, a v ∈ C := fun v => (memC _).mpr (Or.inr (Or.inr ⟨v, rfl⟩))
    have ev : ∀ v, (a v).card % 2 = 0 := fun v => hpar _ (avC v)
    have hH : holes = evenWords \ C := rfl
    refine ⟨hinj, fun v => ⟨(memE _).mpr (ev v), av_ne_e v, av_ne_u v⟩, fun i => ?_, fun x => ?_⟩
    · by_cases hu : U i = Finset.univ
      · left; exact hu
      · right
        rw [hH, Finset.mem_sdiff, memE, memC]
        refine ⟨?_, ?_⟩
        · rw [hUd, Finset.card_union_of_disjoint (hdisj i)]
          have := ev (i,false); have := ev (i,true); omega
        · rintro (h | h | ⟨v, hv⟩)
          · have hs : a (i,false) ⊆ U i := Finset.subset_union_left
            rw [h, Finset.subset_empty] at hs
            exact av_ne_e _ hs
          · exact hu h
          · have := h2 v i; rw [hd, hv] at this; simp at this
    · have hCE : C ⊆ evenWords := fun c hc => (memE c).mpr (hpar c hc)
      have sp : ∀ p : Finset (Fin k) → Prop, ∀ _ : DecidablePred p,
          (holes.filter p).card + (C.filter p).card = (evenWords.filter p).card := by
        intro p _
        have : (evenWords \ C).filter p = evenWords.filter p \ C.filter p := by
          ext s; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
        rw [hH, this]
        exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset_filter _ hCE)
      have sin := sp (fun s => x ∈ s) inferInstance
      have sout := sp (fun s => x ∉ s) inferInstance
      have hHc := Finset.card_filter_add_card_filter_not (s := holes) (fun s => x ∈ s)
      have hEs : (evenWords.filter (fun s => x ∈ s)).card =
          (evenWords.filter (fun s => x ∉ s)).card := evens_split hk2 x
      have fi : ∀ p : Finset (Fin k) → Prop, ∀ _ : DecidablePred p,
          (allWords.filter p).card = ((Finset.univ : Finset (Fin n × Bool)).filter
            (fun v => p (a v))).card := by
        intro p _
        rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
      have hCin : (C.filter (fun s => x ∈ s)).card = 1 + (allWords.filter (fun s => x ∈ s)).card := by
        rw [hC, Finset.filter_insert, Finset.filter_insert]
        simp only [Finset.notMem_empty, Finset.mem_univ, ite_true, ite_false]
        rw [Finset.card_insert_of_notMem]
        · omega
        · rw [Finset.mem_filter]; exact fun h => e1 h.1
      have hCout : (C.filter (fun s => x ∉ s)).card = 1 + (allWords.filter (fun s => x ∉ s)).card := by
        rw [hC, Finset.filter_insert, Finset.filter_insert]
        simp only [Finset.notMem_empty, Finset.mem_univ, not_true_eq_false, not_false_eq_true,
          ite_true, ite_false]
        rw [Finset.card_insert_of_notMem]
        · omega
        · rw [Finset.mem_filter]; exact fun h => e2 (Finset.mem_insert_of_mem h.1)
      have vin := fi (fun s => x ∈ s) inferInstance
      have vout := fi (fun s => x ∉ s) inferInstance
      have hio := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n × Bool))) (fun v => x ∈ a v)
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hio
      have hNi := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n))) (fun i => x ∈ U i)
      rw [Finset.card_univ, Fintype.card_fin] at hNi
      have hin : ((Finset.univ : Finset (Fin n × Bool)).filter (fun v => x ∈ a v)).card =
          ((Finset.univ : Finset (Fin n)).filter (fun i => x ∈ U i)).card := by
        apply Finset.card_nbij' (fun v => v.1) (fun i => (i, decide (x ∈ a (i,true))))
        · rintro ⟨i, b⟩ hv
          simp only [Finset.coe_filter, Finset.mem_univ, true_and,
            Set.mem_ofPred_eq] at hv ⊢
          rw [hUd, Finset.mem_union]
          cases b
          · exact Or.inl hv
          · exact Or.inr hv
        · intro i hi
          simp only [Finset.coe_filter, Finset.mem_univ, true_and,
            Set.mem_ofPred_eq] at hi ⊢
          rw [hUd, Finset.mem_union] at hi
          by_cases h : x ∈ a (i,true)
          · simp [h]
          · simp only [h, decide_false]; tauto
        · rintro ⟨i, b⟩ hv
          simp only [Finset.coe_filter, Finset.mem_univ, true_and,
            Set.mem_ofPred_eq] at hv
          cases b
          · have : x ∉ a (i,true) := Finset.disjoint_left.mp (hdisj i) hv
            simp [this]
          · simp [hv]
        · intro i _; rfl
      omega
  · rintro ⟨hinj, hw, hU, -⟩
    have ev : ∀ v, (a v).card % 2 = 0 := fun v => (memE _).mp (hw v).1
    refine ⟨fun v => ?_, fun v i => ?_, fun v z hvz => ?_⟩
    · have : (a v).card ≠ 0 := fun h => (hw v).2.1 (Finset.card_eq_zero.mp h)
      have := ev v
      omega
    · have hne : a v ≠ U i := by
        intro he
        rcases hU i with h | h
        · exact (hw v).2.2 (he.trans h)
        · simp only [holes, Finset.mem_sdiff, Finset.mem_insert, not_or] at h
          exact h.2.2.2 (by rw [← he]; exact Finset.mem_image_of_mem a (Finset.mem_univ v))
      have hUe : (U i).card % 2 = 0 := by
        rcases hU i with h | h
        · rw [h, univc]; exact hke
        · exact (memE _).mp (Finset.mem_sdiff.mp h).1
      exact dist_even _ _ hne (ev v) hUe
    · have hne : a v ≠ a z := fun he => hvz (by rw [hinj he])
      exact dist_even _ _ hne (ev v) (ev z)

end PEqualNP.Outside.L_lib_1752_aux

theorem PEqualNP.Outside.L_lib_1752 : (∀ (m n : Nat),
  let k := 2*m+6
  let I := Fin n
  let T := Fin k
  let W := Finset T
  let closeEnough := 2^(k-1) < 2*n+2+(k-1)
  closeEnough → ∀ a : I × Bool → W,
    (∀ i : I, Disjoint (a (i,false)) (a (i,true))) →
    let U := fun i : I => a (i,false) ∪ a (i,true)
    let dist := fun (x y : W) => (x \ y).card + (y \ x).card
    let allWords := (Finset.univ : Finset (I × Bool)).image a
    let evenWords := (Finset.univ : Finset W).filter (fun x => x.card % 2 = 0)
    let holes := evenWords \ (insert ∅ (insert Finset.univ allWords))
    ((∀ v, 2 ≤ (a v).card) ∧
      (∀ v i, 2 ≤ dist (a v) (U i)) ∧
      (∀ v z : I × Bool, v.1 ≠ z.1 → 2 ≤ dist (a v) (a z)) ↔
      Function.Injective a ∧
      (∀ v, a v ∈ evenWords ∧ a v ≠ ∅ ∧ a v ≠ Finset.univ) ∧
      (∀ i, U i = Finset.univ ∨ U i ∈ holes) ∧
      ∀ x : T,
        2*(holes.filter (fun h => x ∈ h)).card =
          holes.card + 2*((Finset.univ : Finset I).filter (fun i => x ∉ U i)).card)) := by
  intro m n
  exact PEqualNP.Outside.L_lib_1752_aux.main (2*m+6) n (by omega) (by omega)
