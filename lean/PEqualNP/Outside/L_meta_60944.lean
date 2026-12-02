import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60944

open PEqualNP.CircuitLowerBounds

theorem ar2 (K a m Q : ℕ) (hK : 2 ≤ K) (ha : 2 ≤ a) (h : a + m ≤ Q + 1) : a + m * K ≤ K * Q := by
  obtain ⟨K', rfl⟩ := Nat.exists_eq_add_of_le hK
  obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le ha
  have h1 : (2 + K') * (2 + a' + m) ≤ (2 + K') * (Q + 1) := Nat.mul_le_mul_left _ h
  nlinarith

theorem cover_core {k n q : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q) (B W0 : Finset (Fin k → Fin n))
    (x : Fin k → Finset (Fin n)) (hBx : ∀ b ∈ B, ∀ i, b i ∈ x i)
    (hcl : ∀ t ∈ W0, (∀ i, t i ∈ x i) → t ∈ B) (hcard : W0.card ≤ q)
    (hcov : ∀ b ∈ B, ∀ i, ∃ t ∈ W0, t i = b i) :
    ∃ W : Finset (Fin k → Fin n), W ⊆ B ∧ W.card ≤ (k - 1) * (q - 1) ∧
      ∀ b ∈ B, ∀ i, ∃ t ∈ W, t i = b i := by
  classical
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  obtain ⟨Q, rfl⟩ : ∃ Q, q = Q + 1 := ⟨q - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hK : 2 ≤ K := by omega
  have hQ : 1 ≤ Q := by omega
  have hpick : ∀ l : Fin (K + 1) × Fin n, ∃ b : Fin (K + 1) → Fin n,
      (∃ b' ∈ B, b' l.1 = l.2) → (b ∈ B ∧ b l.1 = l.2) := by
    intro l
    by_cases h : ∃ b' ∈ B, b' l.1 = l.2
    · obtain ⟨b', hb', e⟩ := h
      exact ⟨b', fun _ => ⟨hb', e⟩⟩
    · exact ⟨fun _ => l.2, fun h' => absurd h' h⟩
  choose pick hpk using hpick
  obtain ⟨Win, hWin⟩ : ∃ Win : Finset (Fin (K + 1) → Fin n), Win = W0.filter (fun t => t ∈ B) := ⟨_, rfl⟩
  obtain ⟨Wout, hWout⟩ : ∃ Wout : Finset (Fin (K + 1) → Fin n), Wout = W0.filter (fun t => ¬ t ∈ B) :=
    ⟨_, rfl⟩
  have hsplit : Win.card + Wout.card = W0.card := by
    rw [hWin, hWout]
    exact Finset.card_filter_add_card_filter_not _
  have hWinB : Win ⊆ B := by
    intro t ht
    rw [hWin] at ht
    exact (Finset.mem_filter.mp ht).2
  have hex : ∀ t : Fin (K + 1) → Fin n, ∃ c : Fin (K + 1), t ∈ Wout → t c ∉ x c := by
    intro t
    by_cases h : t ∈ Wout
    · rw [hWout] at h
      obtain ⟨h0, h1⟩ := Finset.mem_filter.mp h
      by_cases h2 : ∀ i, t i ∈ x i
      · exact absurd (hcl t h0 h2) h1
      · push Not at h2
        obtain ⟨c, hc⟩ := h2
        exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose cx hcx using hex
  obtain ⟨NS, hNS⟩ : ∃ NS : Finset (Fin (K + 1) → Fin n) → Finset (Fin (K + 1) × Fin n),
      ∀ S l, l ∈ NS S ↔ ((∃ b' ∈ B, b' l.1 = l.2) ∧ ¬ ∃ t ∈ S, t l.1 = l.2) :=
    ⟨fun S => Finset.univ.filter (fun l => (∃ b' ∈ B, b' l.1 = l.2) ∧ ¬ ∃ t ∈ S, t l.1 = l.2), by
      intro S l
      simp⟩
  have hA : ∀ S : Finset (Fin (K + 1) → Fin n), S ⊆ B →
      (S ∪ (NS S).image pick ⊆ B) ∧ (∀ b ∈ B, ∀ i, ∃ t ∈ S ∪ (NS S).image pick, t i = b i) ∧
        (S ∪ (NS S).image pick).card ≤ S.card + (NS S).card := by
    intro S hS
    refine ⟨?_, ?_, ?_⟩
    · apply Finset.union_subset hS
      intro t ht
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp ht
      exact (hpk l ((hNS S l).mp hl).1).1
    · intro b hb i
      by_cases hc : ∃ t ∈ S, t i = b i
      · obtain ⟨t, ht, e⟩ := hc
        exact ⟨t, Finset.mem_union_left _ ht, e⟩
      · have hl : (i, b i) ∈ NS S := (hNS S (i, b i)).mpr ⟨⟨b, hb, rfl⟩, hc⟩
        exact ⟨pick (i, b i), Finset.mem_union_right _ (Finset.mem_image_of_mem _ hl),
          (hpk (i, b i) ⟨b, hb, rfl⟩).2⟩
    · exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
  have hfrom : ∀ l ∈ NS Win, ∃ t ∈ Wout, t l.1 = l.2 ∧ cx t ≠ l.1 := by
    intro l hl
    obtain ⟨⟨b', hb', e⟩, hno⟩ := (hNS Win l).mp hl
    obtain ⟨t, ht, e2⟩ := hcov b' hb' l.1
    have htB : t ∉ B := by
      intro htB
      exact hno ⟨t, by rw [hWin]; exact Finset.mem_filter.mpr ⟨ht, htB⟩, e2.trans e⟩
    have htO : t ∈ Wout := by rw [hWout]; exact Finset.mem_filter.mpr ⟨ht, htB⟩
    refine ⟨t, htO, e2.trans e, ?_⟩
    intro hc
    have h1 := hcx t htO
    rw [hc, e2] at h1
    exact h1 (hBx b' hb' l.1)
  have hcount1 : (NS Win).card ≤ Wout.card * K := by
    have hsub : NS Win ⊆ Wout.biUnion (fun t => (Finset.univ.erase (cx t)).image (fun i => (i, t i))) := by
      intro l hl
      obtain ⟨t, htO, e, hc⟩ := hfrom l hl
      refine Finset.mem_biUnion.mpr ⟨t, htO, Finset.mem_image.mpr ⟨l.1, ?_, ?_⟩⟩
      · exact Finset.mem_erase.mpr ⟨fun h => hc h.symm, Finset.mem_univ _⟩
      · rw [e]
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    have : ∀ t ∈ Wout, ((Finset.univ.erase (cx t)).image (fun i => (i, t i))).card ≤ K := by
      intro t _
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    simpa [smul_eq_mul] using Finset.sum_le_card_nsmul _ _ _ this
  have hcount2 : ∀ i' : Fin (K + 1), (∀ l ∈ NS Win, l.1 = i') → (NS Win).card ≤ Wout.card := by
    intro i' hall
    have hsub : NS Win ⊆ Wout.image (fun t => (i', t i')) := by
      intro l hl
      obtain ⟨t, htO, e, -⟩ := hfrom l hl
      refine Finset.mem_image.mpr ⟨t, htO, ?_⟩
      have h1 := hall l hl
      rw [← h1, e]
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hKQ : Wout.card * K ≤ (Q + 1 - Win.card) * K := Nat.mul_le_mul_right _ (by omega)
  by_cases h2 : 2 ≤ Win.card
  · obtain ⟨h1, h3, h4⟩ := hA Win hWinB
    refine ⟨_, h1, ?_, h3⟩
    have := ar2 K Win.card Wout.card Q hK h2 (by omega)
    omega
  rcases Nat.lt_or_ge Win.card 1 with h0 | h1
  · have hWe : Win = ∅ := Finset.card_eq_zero.mp (by omega)
    by_cases hBe : B = ∅
    · exact ⟨∅, by simp, by simp, by simp [hBe]⟩
    obtain ⟨b0, hb0⟩ := Finset.nonempty_iff_ne_empty.mpr hBe
    obtain ⟨h1, h3, h4⟩ := hA {b0} (Finset.singleton_subset_iff.mpr hb0)
    refine ⟨_, h1, ?_, h3⟩
    have hL : (Finset.univ.image (fun i : Fin (K + 1) => (i, b0 i))).card = K + 1 := by
      rw [Finset.card_image_of_injective _ (fun i j h => (Prod.ext_iff.mp h).1), Finset.card_univ,
        Fintype.card_fin]
    have hdis : Disjoint (NS {b0}) (Finset.univ.image (fun i : Fin (K + 1) => (i, b0 i))) := by
      rw [Finset.disjoint_left]
      intro l hl hl2
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hl2
      exact ((hNS {b0} (i, b0 i)).mp hl).2 ⟨b0, Finset.mem_singleton_self _, rfl⟩
    have hsub : NS {b0} ∪ Finset.univ.image (fun i : Fin (K + 1) => (i, b0 i)) ⊆ NS Win := by
      intro l hl
      rw [hNS, hWe]
      rcases Finset.mem_union.mp hl with h | h
      · exact ⟨((hNS {b0} l).mp h).1, by simp⟩
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h
        exact ⟨⟨b0, hb0, rfl⟩, by simp⟩
    have h5 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdis, hL] at h5
    have h6 : Wout.card * K ≤ (Q + 1) * K := Nat.mul_le_mul_right _ (by omega)
    have h7 : (Q + 1) * K = K * Q + K := by ring
    rw [Finset.card_singleton] at h4
    omega
  have ha1 : Win.card = 1 := by omega
  obtain ⟨t0, ht0⟩ := Finset.card_eq_one.mp ha1
  have hm : Wout.card ≤ Q := by omega
  have hmK : Wout.card * K ≤ K * Q := by rw [Nat.mul_comm K Q]; exact Nat.mul_le_mul_right _ hm
  by_cases hii : ∃ l ∈ NS Win, ∃ l' ∈ NS Win, l' ≠ l ∧ pick l l'.1 = l'.2
  · obtain ⟨l, hl, l', hl', hne, hp⟩ := hii
    refine ⟨Win ∪ ((NS Win).erase l').image pick, ?_, ?_, ?_⟩
    · apply Finset.union_subset hWinB
      intro t ht
      obtain ⟨l2, hl2, rfl⟩ := Finset.mem_image.mp ht
      exact (hpk l2 ((hNS Win l2).mp (Finset.mem_of_mem_erase hl2)).1).1
    · refine (Finset.card_union_le _ _).trans ?_
      have h5 : (((NS Win).erase l').image pick).card ≤ (NS Win).card - 1 := by
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_erase_of_mem hl']
      have h6 : 1 ≤ (NS Win).card := Finset.card_pos.mpr ⟨l', hl'⟩
      omega
    · intro b hb i
      by_cases hc : ∃ t ∈ Win, t i = b i
      · obtain ⟨t, ht, e⟩ := hc
        exact ⟨t, Finset.mem_union_left _ ht, e⟩
      · have hl0 : (i, b i) ∈ NS Win := (hNS Win (i, b i)).mpr ⟨⟨b, hb, rfl⟩, hc⟩
        by_cases he : (i, b i) = l'
        · refine ⟨pick l, Finset.mem_union_right _ (Finset.mem_image_of_mem _
            (Finset.mem_erase.mpr ⟨fun h => hne h.symm, hl⟩)), ?_⟩
          rw [← he] at hp
          exact hp
        · exact ⟨pick (i, b i), Finset.mem_union_right _ (Finset.mem_image_of_mem _
            (Finset.mem_erase.mpr ⟨he, hl0⟩)), (hpk (i, b i) ⟨b, hb, rfl⟩).2⟩
  by_cases hone : ∃ i' : Fin (K + 1), ∀ l ∈ NS Win, l.1 = i'
  · obtain ⟨i', hall⟩ := hone
    obtain ⟨h1', h3, h4⟩ := hA Win hWinB
    refine ⟨_, h1', ?_, h3⟩
    have h5 := hcount2 i' hall
    have h6 : Q + Q ≤ K * Q := by nlinarith
    omega
  push Not at hone
  refine ⟨(NS Win).image pick, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨l2, hl2, rfl⟩ := Finset.mem_image.mp ht
    exact (hpk l2 ((hNS Win l2).mp hl2).1).1
  · exact Finset.card_image_le.trans (hcount1.trans hmK)
  · intro b hb i
    by_cases hl0 : (i, b i) ∈ NS Win
    · exact ⟨pick (i, b i), Finset.mem_image_of_mem _ hl0, (hpk (i, b i) ⟨b, hb, rfl⟩).2⟩
    · have hc : ∃ t ∈ Win, t i = b i := by
        by_contra hc
        exact hl0 ((hNS Win (i, b i)).mpr ⟨⟨b, hb, rfl⟩, hc⟩)
      obtain ⟨t, ht, e⟩ := hc
      rw [ht0, Finset.mem_singleton] at ht
      subst ht
      obtain ⟨l, hl, hli⟩ := hone i
      have hpl := hpk l ((hNS Win l).mp hl).1
      refine ⟨pick l, Finset.mem_image_of_mem _ hl, ?_⟩
      rw [← e]
      by_contra hne
      have hl' : (i, pick l i) ∈ NS Win := by
        refine (hNS Win (i, pick l i)).mpr ⟨⟨pick l, hpl.1, rfl⟩, ?_⟩
        rintro ⟨t', ht', e'⟩
        rw [ht0, Finset.mem_singleton] at ht'
        subst ht'
        exact hne e'.symm
      exact hii ⟨l, hl, (i, pick l i), hl', fun h => hli (by rw [← h]), rfl⟩

def W (gs : List Gate) (x : List Bool) : List Bool := Circuit.wires ⟨gs, 0⟩ x

theorem W_nil (x : List Bool) : W [] x = x := rfl

theorem W_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    W (gs ++ [g]) x = W gs x ++ [g.op.eval (g.inputs.map fun i => (W gs x).getD i false)] := by
  simp [W, Circuit.wires, List.foldl_append]

theorem W_length (gs : List Gate) (x : List Bool) : (W gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [W_nil]
  | append_singleton gs g ih => rw [W_snoc]; simp [ih]; omega

theorem W_prefix (gs ex : List Gate) (x : List Bool) : ∃ t, W (gs ++ ex) x = W gs x ++ t := by
  induction ex using List.reverseRecOn with
  | nil => exact ⟨[], by simp⟩
  | append_singleton ex g ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t ++ [g.op.eval (g.inputs.map fun i => (W (gs ++ ex) x).getD i false)], ?_⟩
    rw [← List.append_assoc, W_snoc, ht, List.append_assoc]

theorem W_stable (gs ex : List Gate) (x : List Bool) (j : ℕ) (hj : j < x.length + gs.length) :
    (W (gs ++ ex) x).getD j false = (W gs x).getD j false := by
  obtain ⟨t, ht⟩ := W_prefix gs ex x
  rw [ht, List.getD_append _ _ _ _ (by rw [W_length]; exact hj)]

theorem W_input (ex : List Gate) (x : List Bool) (b : ℕ) (hb : b < x.length) :
    (W ex x).getD b false = x.getD b false := by
  simpa [W_nil] using W_stable [] ex x b (by simpa using hb)

theorem top_val (gs : List Gate) (g : Gate) (x : List Bool) :
    (W (gs ++ [g]) x).getD (x.length + gs.length) false =
      g.op.eval (g.inputs.map fun i => (W gs x).getD i false) := by
  rw [W_snoc, List.getD_append_right _ _ _ _ (by rw [W_length])]
  have e0 : x.length + gs.length - (W gs x).length = 0 := by rw [W_length]; omega
  rw [e0, List.getD_cons_zero]

theorem W_append (pre gs : List Gate) (x : List Bool) : W (pre ++ gs) x = W gs (W pre x) := by
  simp [W, Circuit.wires, List.foldl_append]

def OK (N : ℕ) (gs : List Gate) : Prop :=
  ∀ j (h : j < gs.length), (gs[j].op = GateOp.and ∨ gs[j].op = GateOp.or) ∧ gs[j].inputs.length ≤ 2 ∧
    ∀ i ∈ gs[j].inputs, i < N + j

theorem OK_nil (N : ℕ) : OK N [] := by
  intro j h
  simp at h

theorem OK_snoc (N : ℕ) (gs : List Gate) (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (u v : ℕ)
    (hok : OK N gs) (hu : u < N + gs.length) (hv : v < N + gs.length) : OK N (gs ++ [⟨op, [u, v]⟩]) := by
  intro j h
  by_cases hj : j < gs.length
  · rw [List.getElem_append_left hj]
    exact hok j hj
  · have e : j = gs.length := by
      rw [List.length_append, List.length_singleton] at h
      omega
    subst e
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    refine ⟨hop, by simp, ?_⟩
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact hu
    · exact hv

theorem OK_ops (N : ℕ) (gs : List Gate) (hok : OK N gs) : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧
    g.inputs.length ≤ 2 := by
  intro g hg
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
  exact ⟨(hok j hj).1, (hok j hj).2.1⟩

theorem and_eval (l : List Bool) : GateOp.and.eval l = true ↔ ∀ b ∈ l, b = true := by
  simp [GateOp.eval]

theorem or_eval (l : List Bool) : GateOp.or.eval l = true ↔ ∃ b ∈ l, b = true := by
  simp [GateOp.eval]

theorem eval_step (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (a b : Bool) (r : List Bool) :
    op.eval (op.eval [a, b] :: r) = op.eval (a :: b :: r) := by
  rcases hop with rfl | rfl
  · simp [GateOp.eval, Bool.and_assoc]
  · simp [GateOp.eval, Bool.or_assoc]

theorem chain (N : ℕ) (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) :
    ∀ (l : List ℕ) (gs : List Gate) (w0 : ℕ), OK N gs → w0 < N + gs.length →
      (∀ t ∈ l, t < N + gs.length) →
      ∃ (ext : List Gate) (w : ℕ), OK N (gs ++ ext) ∧ ext.length = l.length ∧ w < N + gs.length + ext.length ∧
        ∀ x : List Bool, x.length = N →
          (W (gs ++ ext) x).getD w false = op.eval ((w0 :: l).map fun t => (W gs x).getD t false) := by
  intro l
  induction l with
  | nil =>
    intro gs w0 hok hw0 _
    refine ⟨[], w0, by simpa using hok, rfl, by simpa using hw0, ?_⟩
    intro x _
    rcases hop with rfl | rfl <;> simp [GateOp.eval]
  | cons t l ih =>
    intro gs w0 hok hw0 hl
    have ht : t < N + gs.length := hl t (by simp)
    obtain ⟨ext, w, hok', hlen, hw, hv⟩ := ih (gs ++ [⟨op, [w0, t]⟩]) (N + gs.length)
      (OK_snoc N gs op hop w0 t hok hw0 ht) (by simp)
      (fun t' ht' => by
        have := hl t' (List.mem_cons_of_mem _ ht')
        rw [List.length_append, List.length_singleton]
        omega)
    have eapp : gs ++ [⟨op, [w0, t]⟩] ++ ext = gs ++ (⟨op, [w0, t]⟩ :: ext) := by simp
    refine ⟨⟨op, [w0, t]⟩ :: ext, w, by rw [← eapp]; exact hok', by simp [hlen], ?_, ?_⟩
    · rw [List.length_append, List.length_singleton] at hw
      rw [List.length_cons]
      omega
    · intro x hx
      rw [← eapp, hv x hx]
      have htop := top_val gs ⟨op, [w0, t]⟩ x
      rw [hx] at htop
      have hmap : (l.map fun t' => (W (gs ++ [⟨op, [w0, t]⟩]) x).getD t' false) =
          l.map fun t' => (W gs x).getD t' false := by
        apply List.map_congr_left
        intro t' ht'
        exact W_stable gs _ x t' (by rw [hx]; exact hl t' (List.mem_cons_of_mem _ ht'))
      rw [List.map_cons, htop, hmap]
      simp only [List.map_cons, List.map_nil]
      exact eval_step op hop _ _ _

theorem multi (N : ℕ) (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) {ι : Type} [DecidableEq ι]
    (L : ι → List ℕ) : ∀ (T : Finset ι) (gs : List Gate) (c0 : ℕ), OK N gs → c0 < N + gs.length →
      (∀ a ∈ T, ∀ t ∈ L a, t < N + gs.length) →
      ∃ (ext : List Gate) (wire : ι → ℕ), OK N (gs ++ ext) ∧ ext.length = ∑ a ∈ T, (L a).length ∧
        ∀ a ∈ T, wire a < N + gs.length + ext.length ∧ ∀ x : List Bool, x.length = N →
          (W (gs ++ ext) x).getD (wire a) false = op.eval ((c0 :: L a).map fun t => (W gs x).getD t false) := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro gs c0 hok _ _
    exact ⟨[], fun _ => 0, by simpa using hok, by simp, by simp⟩
  | insert a T ha ih =>
    intro gs c0 hok hc hL
    obtain ⟨ext, wire, hok1, hlen1, hw1⟩ := ih gs c0 hok hc
      (fun a' ha' => hL a' (Finset.mem_insert_of_mem ha'))
    obtain ⟨ext2, w, hok2, hlen2, hw, hv⟩ := chain N op hop (L a) (gs ++ ext) c0 hok1
      (by rw [List.length_append]; omega)
      (fun t ht => by
        have := hL a (Finset.mem_insert_self a T) t ht
        rw [List.length_append]
        omega)
    refine ⟨ext ++ ext2, Function.update wire a w, by rw [← List.append_assoc]; exact hok2, ?_, ?_⟩
    · rw [Finset.sum_insert ha, List.length_append, hlen1, hlen2]
      omega
    · intro a' ha'
      by_cases e : a' = a
      · subst e
        rw [Function.update_self]
        refine ⟨by rw [List.length_append] at hw ⊢; omega, ?_⟩
        intro x hx
        rw [← List.append_assoc, hv x hx]
        congr 1
        apply List.map_congr_left
        intro t ht
        refine W_stable gs ext x t ?_
        rw [hx]
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hc
        · exact hL a' (Finset.mem_insert_self a' T) t ht
      · rw [Function.update_of_ne e]
        obtain ⟨hb, hv'⟩ := hw1 a' (Finset.mem_of_mem_insert_of_ne ha' e)
        refine ⟨by rw [List.length_append]; omega, ?_⟩
        intro x hx
        rw [← List.append_assoc, W_stable (gs ++ ext) ext2 x (wire a') (by
          rw [hx, List.length_append]
          omega), hv' x hx]

theorem wmono : ∀ gs : List Gate, (∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) →
    ∀ x y : List Bool, x.length = y.length → (∀ t, x.getD t false = true → y.getD t false = true) →
    ∀ t, (W gs x).getD t false = true → (W gs y).getD t false = true := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro _ x y _ hxy t
    simpa [W_nil] using hxy t
  | append_singleton gs g ih =>
    intro hops x y hlen hxy t
    have ih' := ih (fun g' hg' => hops g' (List.mem_append_left _ hg')) x y hlen hxy
    have hl : (W gs x).length = (W gs y).length := by rw [W_length, W_length, hlen]
    rw [W_snoc, W_snoc]
    by_cases ht : t < (W gs x).length
    · rw [List.getD_append _ _ _ _ ht, List.getD_append _ _ _ _ (hl ▸ ht)]
      exact ih' t
    · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega), hl]
      by_cases h0 : t - (W gs y).length = 0
      · rw [h0, List.getD_cons_zero, List.getD_cons_zero]
        rcases hops g (by simp) with hg | hg
        · rw [hg, and_eval, and_eval]
          intro h b hb
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
          exact ih' i (h _ (List.mem_map.mpr ⟨i, hi, rfl⟩))
        · rw [hg, or_eval, or_eval]
          rintro ⟨b, hb, hbt⟩
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
          exact ⟨_, List.mem_map.mpr ⟨i, hi, rfl⟩, ih' i hbt⟩
      · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero h0
        rw [hd]
        simp

theorem flat_len (n : ℕ) : ∀ (k : ℕ) (f : Fin k → Fin n → Bool),
    (List.ofFn (fun i => List.ofFn (fun j => f i j))).flatten.length = k * n := by
  intro k
  induction k with
  | zero => intro f; simp
  | succ k ih =>
    intro f
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, List.length_ofFn, ih]
    ring

theorem flat_get (n : ℕ) : ∀ (k : ℕ) (f : Fin k → Fin n → Bool) (i : Fin k) (j : Fin n),
    (List.ofFn (fun i => List.ofFn (fun j => f i j))).flatten.getD (i.val * n + j.val) false = f i j := by
  intro k
  induction k with
  | zero => intro f i; exact i.elim0
  | succ k ih =>
    intro f i j
    rw [List.ofFn_succ, List.flatten_cons]
    induction i using Fin.cases with
    | zero =>
      rw [List.getD_append _ _ _ _ (by simp)]
      simp
    | succ i =>
      rw [List.getD_append_right _ _ _ _ (by
        rw [List.length_ofFn, Fin.val_succ]
        nlinarith)]
      have e : (i.succ.val * n + j.val) - (List.ofFn (fun j => f 0 j)).length = i.val * n + j.val := by
        rw [List.length_ofFn, Fin.val_succ, Nat.add_mul, Nat.one_mul]
        omega
      rw [e]
      exact ih (fun i j => f i.succ j) i j

def inp (k n : ℕ) (x : Fin k → Finset (Fin n)) : List Bool :=
  (List.ofFn (fun i => List.ofFn (fun j => decide (j ∈ x i)))).flatten ++ [false, true]

theorem inp_len (k n : ℕ) (x : Fin k → Finset (Fin n)) : (inp k n x).length = k * n + 2 := by
  rw [inp, List.length_append, flat_len]
  rfl

theorem idx_lt {k n : ℕ} (i : Fin k) (j : Fin n) : i.val * n + j.val < k * n := by
  have h1 : (i.val + 1) * n ≤ k * n := Nat.mul_le_mul_right n i.2
  have h2 := j.2
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

theorem inp_lab (k n : ℕ) (x : Fin k → Finset (Fin n)) (i : Fin k) (j : Fin n) :
    (inp k n x).getD (i.val * n + j.val) false = decide (j ∈ x i) := by
  rw [inp, List.getD_append _ _ _ _ (by rw [flat_len]; exact idx_lt i j)]
  exact flat_get n k (fun i j => decide (j ∈ x i)) i j

theorem inp_false (k n : ℕ) (x : Fin k → Finset (Fin n)) : (inp k n x).getD (k * n) false = false := by
  rw [inp, List.getD_append_right _ _ _ _ (by rw [flat_len]), flat_len]
  simp

theorem inp_true (k n : ℕ) (x : Fin k → Finset (Fin n)) : (inp k n x).getD (k * n + 1) false = true := by
  rw [inp, List.getD_append_right _ _ _ _ (by rw [flat_len]; omega), flat_len]
  simp

theorem inp_mono (k n : ℕ) (x y : Fin k → Finset (Fin n)) (hxy : ∀ i, x i ⊆ y i) :
    ∀ t, (inp k n x).getD t false = true → (inp k n y).getD t false = true := by
  intro t
  by_cases ht : t < k * n
  · have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        simp at ht
      · exact h
    have hi : t / n < k := by
      rw [Nat.div_lt_iff_lt_mul hn]
      exact ht
    have e : t = (⟨t / n, hi⟩ : Fin k).val * n + (⟨t % n, Nat.mod_lt t hn⟩ : Fin n).val := by
      show t = t / n * n + t % n
      rw [Nat.mul_comm]
      exact (Nat.div_add_mod t n).symm
    rw [e, inp_lab, inp_lab]
    intro h
    exact decide_eq_true (hxy _ (of_decide_eq_true h))
  · rw [inp, inp, List.getD_append_right _ _ _ _ (by rw [flat_len]; omega),
      List.getD_append_right _ _ _ _ (by rw [flat_len]; omega), flat_len, flat_len]
    exact id

theorem fiber_count {k n : ℕ} (F : Finset (Fin k → Fin n)) :
    ∑ ij : Fin k × Fin n, (F.filter (fun a => a ij.1 = ij.2)).card = k * F.card := by
  classical
  rw [Fintype.sum_prod_type]
  have h : ∀ i : Fin k, ∑ j : Fin n, (F.filter (fun a => a i = j)).card = F.card := by
    intro i
    exact (Finset.card_eq_sum_card_fiberwise (s := F) (f := fun a : Fin k → Fin n => a i) (t := Finset.univ)
      (fun a _ => Finset.mem_univ _)).symm
  simp [h]

theorem mono_cover {k n w : ℕ} (F : Finset (Fin k → Fin n)) (gs : List Gate)
    (hops : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) (tap : Fin k → Fin n → ℕ)
    (hrep : ∀ x : Fin k → Finset (Fin n), ∃ V : Finset (Fin k → Fin n),
      (∀ a ∈ V, a ∈ F ∧ ∀ i, a i ∈ x i) ∧ V.card ≤ w ∧ ((∃ a ∈ F, ∀ i, a i ∈ x i) → V.Nonempty) ∧
      ∀ i j, ((W gs (inp k n x)).getD (tap i j) false = true ↔ ∃ a ∈ V, a i = j)) :
    ∀ x : Fin k → Finset (Fin n), ∃ V : Finset (Fin k → Fin n),
      (∀ a ∈ V, a ∈ F ∧ ∀ i, a i ∈ x i) ∧ V.card ≤ w ∧
      ∀ a ∈ F, (∀ i, a i ∈ x i) → ∀ i, ∃ t ∈ V, t i = a i := by
  intro x
  obtain ⟨Wx, h1, h2, -, h4⟩ := hrep x
  refine ⟨Wx, h1, h2, ?_⟩
  intro a haF hax i
  obtain ⟨Wa, g1, -, g3, g4⟩ := hrep (fun i => {a i})
  obtain ⟨a', ha'⟩ := g3 ⟨a, haF, fun i => Finset.mem_singleton_self _⟩
  have ea : a' = a := funext (fun i => Finset.mem_singleton.mp ((g1 a' ha').2 i))
  subst ea
  have hs := (g4 i (a' i)).mpr ⟨a', ha', rfl⟩
  have hb := wmono gs hops _ _ (by rw [inp_len, inp_len])
    (inp_mono k n (fun i => {a' i}) x (fun i => Finset.singleton_subset_iff.mpr (hax i))) _ hs
  exact (h4 i (a' i)).mp hb

theorem construct {k n : ℕ} (F : Finset (Fin k → Fin n)) :
    ∃ (gs : List Gate) (out : ℕ) (tap : Fin k → Fin n → ℕ), OK (k * n + 2) gs ∧
      gs.length = (2 * k + 1) * F.card ∧ out < k * n + 2 + gs.length ∧
      (∀ i j, tap i j < k * n + 2 + gs.length) ∧
      ∀ x : Fin k → Finset (Fin n),
        ((W gs (inp k n x)).getD out false = true ↔ ∃ a ∈ F, ∀ i, a i ∈ x i) ∧
        ∀ i j, ((W gs (inp k n x)).getD (tap i j) false = true ↔ ∃ a ∈ F, (∀ i, a i ∈ x i) ∧ a i = j) := by
  classical
  obtain ⟨g1, w1, hok1, hlen1, hw1⟩ := multi (k * n + 2) GateOp.and (Or.inl rfl)
    (fun a : Fin k → Fin n => List.ofFn (fun i : Fin k => i.val * n + (a i).val)) F [] (k * n + 1)
    (OK_nil _) (by simp) (by
      intro a _ t ht
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp ht
      have := idx_lt i (a i)
      simp only [List.length_nil]
      omega)
  simp only [List.nil_append, List.length_nil, Nat.add_zero] at hok1 hw1
  have hT : ∀ a ∈ F, ∀ x : Fin k → Finset (Fin n),
      ((W g1 (inp k n x)).getD (w1 a) false = true ↔ ∀ i, a i ∈ x i) := by
    intro a ha x
    rw [(hw1 a ha).2 _ (inp_len k n x), and_eval]
    constructor
    · intro h i
      have h1 := h _ (List.mem_map.mpr ⟨i.val * n + (a i).val,
        List.mem_cons_of_mem _ ((List.mem_ofFn' _ _).mpr ⟨i, rfl⟩), rfl⟩)
      rw [W_nil, inp_lab] at h1
      exact of_decide_eq_true h1
    · intro h b hb
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
      rcases List.mem_cons.mp ht with rfl | ht
      · rw [W_nil, inp_true]
      · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp ht
        rw [W_nil, inp_lab]
        exact decide_eq_true (h i)
  obtain ⟨g2, w2, hok2, hlen2, hw2⟩ := multi (k * n + 2) GateOp.or (Or.inr rfl)
    (fun o : Option (Fin k × Fin n) =>
      ((o.elim F (fun ij => F.filter (fun a => a ij.1 = ij.2))).toList.map w1)) Finset.univ g1 (k * n) hok1
    (by omega) (by
      intro o _ t ht
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
      rw [Finset.mem_toList] at ha
      have haF : a ∈ F := by
        cases o with
        | none => exact ha
        | some ij => exact (Finset.mem_filter.mp ha).1
      exact (hw1 a haF).1)
  have hval : ∀ (o : Option (Fin k × Fin n)) (x : Fin k → Finset (Fin n)),
      ((W (g1 ++ g2) (inp k n x)).getD (w2 o) false = true ↔
        ∃ a ∈ o.elim F (fun ij => F.filter (fun a => a ij.1 = ij.2)), ∀ i, a i ∈ x i) := by
    intro o x
    have hsub : ∀ a ∈ o.elim F (fun ij => F.filter (fun a => a ij.1 = ij.2)), a ∈ F := by
      intro a ha
      cases o with
      | none => exact ha
      | some ij => exact (Finset.mem_filter.mp ha).1
    rw [(hw2 o (Finset.mem_univ _)).2 _ (inp_len k n x), or_eval]
    constructor
    · rintro ⟨b, hb, hbt⟩
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
      rcases List.mem_cons.mp ht with rfl | ht
      · rw [W_input g1 _ _ (by rw [inp_len]; omega), inp_false] at hbt
        exact absurd hbt (by simp)
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
        rw [Finset.mem_toList] at ha
        exact ⟨a, ha, (hT a (hsub a ha) x).mp hbt⟩
    · rintro ⟨a, ha, hax⟩
      exact ⟨_, List.mem_map.mpr ⟨w1 a, List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨a, Finset.mem_toList.mpr ha, rfl⟩), rfl⟩, (hT a (hsub a ha) x).mpr hax⟩
  refine ⟨g1 ++ g2, w2 none, fun i j => w2 (some (i, j)), hok2, ?_, ?_, ?_, ?_⟩
  · rw [List.length_append, hlen1, hlen2, Fintype.sum_option]
    simp only [List.length_ofFn, Finset.sum_const, smul_eq_mul, List.length_map, Finset.length_toList,
      Option.elim_none, Option.elim_some]
    rw [fiber_count]
    ring
  · rw [List.length_append]
    have := (hw2 none (Finset.mem_univ _)).1
    omega
  · intro i j
    show w2 (some (i, j)) < _
    rw [List.length_append]
    have := (hw2 (some (i, j)) (Finset.mem_univ _)).1
    omega
  · intro x
    refine ⟨by simpa using hval none x, ?_⟩
    intro i j
    rw [hval (some (i, j)) x]
    simp only [Option.elim_some, Finset.mem_filter]
    constructor
    · rintro ⟨a, ⟨h1, h2⟩, h3⟩
      exact ⟨a, h1, h3, h2⟩
    · rintro ⟨a, h1, h3, h2⟩
      exact ⟨a, ⟨h1, h2⟩, h3⟩

theorem witness {k q : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q) :
    ∃ (F : Finset (Fin k → Fin q)) (i0 : Fin k) (j0 : Fin q),
      (∃ V : Finset (Fin k → Fin q), V ⊆ F ∧ V.card ≤ q ∧ ∀ a ∈ F, ∀ i, ∃ t ∈ V, t i = a i) ∧
      (∀ V : Finset (Fin k → Fin q), (∀ a ∈ F, ∀ i, ∃ t ∈ V, t i = a i) → q ≤ V.card) ∧
      (∃ V : Finset (Fin k → Fin q), (∀ t ∈ V, t ∈ F ∧ t i0 ≠ j0) ∧ V.card ≤ (k - 1) * (q - 1) ∧
        ∀ a ∈ F, a i0 ≠ j0 → ∀ i, ∃ t ∈ V, t i = a i) ∧
      (∀ V : Finset (Fin k → Fin q), (∀ t ∈ V, t ∈ F ∧ t i0 ≠ j0) →
        (∀ a ∈ F, a i0 ≠ j0 → ∀ i, ∃ t ∈ V, t i = a i) → (k - 1) * (q - 1) ≤ V.card) := by
  classical
  obtain ⟨z, hz⟩ : ∃ z : Fin q, z.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨o, ho⟩ : ∃ o : Fin q, o.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
  obtain ⟨i0, hi0⟩ : ∃ c : Fin k, c.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨i1, hi1⟩ : ∃ c : Fin k, c.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
  obtain ⟨i2, hi2⟩ : ∃ c : Fin k, c.val = 2 := ⟨⟨2, by omega⟩, rfl⟩
  have hoz : o ≠ z := fun h => by rw [h, hz] at ho; omega
  have h10 : i1 ≠ i0 := fun h => by rw [h, hi0] at hi1; omega
  have h20 : i2 ≠ i0 := fun h => by rw [h, hi0] at hi2; omega
  have h21 : i2 ≠ i1 := fun h => by rw [h, hi1] at hi2; omega
  obtain ⟨e, he⟩ : ∃ e : Fin k → Fin q → Fin k → Fin q,
      ∀ c j i, e c j i = if i = i0 then o else if i = c then j else z := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨dg, hdg⟩ : ∃ dg : Fin q → Fin k → Fin q, ∀ j i, dg j i = if i = i0 then z else j :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Finset (Fin k → Fin q), ∀ a, a ∈ F ↔ ((∃ j, a = dg j) ∨ ∃ c j, a = e c j) :=
    ⟨Finset.univ.filter (fun a => (∃ j, a = dg j) ∨ ∃ c j, a = e c j), by intro a; simp⟩
  have he0 : ∀ c j, e c j i0 = o := by
    intro c j
    rw [he, ite_eq_left rfl]
  have hec : ∀ c j, c ≠ i0 → e c j c = j := by
    intro c j hc
    rw [he, ite_eq_right hc, ite_eq_left rfl]
  have heo : ∀ c j i, i ≠ i0 → i ≠ c → e c j i = z := by
    intro c j i h1 h2
    rw [he, ite_eq_right h1, ite_eq_right h2]
  have hd0 : ∀ j, dg j i0 = z := by
    intro j
    rw [hdg, ite_eq_left rfl]
  have hdi : ∀ j i, i ≠ i0 → dg j i = j := by
    intro j i h
    rw [hdg, ite_eq_right h]
  have heF : ∀ c j, e c j ∈ F := fun c j => (hF _).mpr (Or.inr ⟨c, j, rfl⟩)
  have hdF : ∀ j, dg j ∈ F := fun j => (hF _).mpr (Or.inl ⟨j, rfl⟩)
  have hB : ∀ a ∈ F, a i0 ≠ z → ∃ c j, a = e c j := by
    intro a ha h0
    rcases (hF a).mp ha with ⟨j, rfl⟩ | h
    · exact absurd (hd0 j) h0
    · exact h
  refine ⟨F, i0, z, ?_, ?_, ?_, ?_⟩
  · refine ⟨Finset.univ.image (fun j : Fin q => if j = z then e i1 z else dg j), ?_, ?_, ?_⟩
    · intro t ht
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ht
      split_ifs
      · exact heF _ _
      · exact hdF _
    · refine Finset.card_image_le.trans ?_
      rw [Finset.card_univ, Fintype.card_fin]
    · intro a ha i
      by_cases hi : i = i0
      · subst hi
        rcases (hF a).mp ha with ⟨j, rfl⟩ | ⟨c, j, rfl⟩
        · refine ⟨dg o, Finset.mem_image.mpr ⟨o, Finset.mem_univ _, by rw [ite_eq_right hoz]⟩, ?_⟩
          rw [hd0, hd0]
        · refine ⟨e i1 z, Finset.mem_image.mpr ⟨z, Finset.mem_univ _, by rw [ite_eq_left rfl]⟩, ?_⟩
          rw [he0, he0]
      · by_cases hj : a i = z
        · refine ⟨e i1 z, Finset.mem_image.mpr ⟨z, Finset.mem_univ _, by rw [ite_eq_left rfl]⟩, ?_⟩
          rw [hj, he, ite_eq_right hi]
          split_ifs <;> rfl
        · refine ⟨dg (a i), Finset.mem_image.mpr ⟨a i, Finset.mem_univ _, by rw [ite_eq_right hj]⟩, ?_⟩
          rw [hdi _ _ hi]
  · intro V hV
    have hsub : (Finset.univ : Finset (Fin q)) ⊆ V.image (fun t => t i1) := by
      intro j _
      obtain ⟨t, ht, e1⟩ := hV (dg j) (hdF j) i1
      rw [hdi _ _ h10] at e1
      exact Finset.mem_image.mpr ⟨t, ht, e1⟩
    have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  · refine ⟨((Finset.univ.erase i0) ×ˢ (Finset.univ.erase z)).image (fun cj => e cj.1 cj.2), ?_, ?_, ?_⟩
    · intro t ht
      obtain ⟨cj, -, rfl⟩ := Finset.mem_image.mp ht
      refine ⟨heF _ _, ?_⟩
      rw [he0]
      exact hoz
    · refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Finset.card_univ, Fintype.card_fin,
        Fintype.card_fin]
    · intro a ha h0 i
      obtain ⟨c, j, rfl⟩ := hB a ha h0
      have hmem : ∀ c' j', c' ≠ i0 → j' ≠ z →
          e c' j' ∈ ((Finset.univ.erase i0) ×ˢ (Finset.univ.erase z)).image (fun cj => e cj.1 cj.2) := by
        intro c' j' h1 h2
        exact Finset.mem_image.mpr ⟨(c', j'), Finset.mem_product.mpr
          ⟨Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩, Finset.mem_erase.mpr ⟨h2, Finset.mem_univ _⟩⟩, rfl⟩
      by_cases hi : i = i0
      · subst hi
        exact ⟨e i1 o, hmem i1 o h10 hoz, by rw [he0, he0]⟩
      · by_cases hv : e c j i = z
        · by_cases hi1' : i = i1
          · refine ⟨e i2 o, hmem i2 o h20 hoz, ?_⟩
            rw [hv, heo i2 o i hi (by rw [hi1']; exact fun h => h21 h.symm)]
          · refine ⟨e i1 o, hmem i1 o h10 hoz, ?_⟩
            rw [hv, heo i1 o i hi hi1']
        · exact ⟨e i (e c j i), hmem i _ hi hv, hec i _ hi⟩
  · intro V hV hcov
    have hg : ∀ cj : Fin k × Fin q, ∃ t : Fin k → Fin q,
        cj.1 ≠ i0 → cj.2 ≠ z → (t ∈ V ∧ t cj.1 = cj.2) := by
      intro cj
      by_cases h : cj.1 ≠ i0 ∧ cj.2 ≠ z
      · obtain ⟨t, ht, e1⟩ := hcov (e cj.1 cj.2) (heF _ _) (by rw [he0]; exact hoz) cj.1
        rw [hec _ _ h.1] at e1
        exact ⟨t, fun _ _ => ⟨ht, e1⟩⟩
      · exact ⟨fun _ => z, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
    choose g hgp using hg
    have hcard : ((Finset.univ.erase i0) ×ˢ (Finset.univ.erase z)).card ≤ V.card := by
      apply Finset.card_le_card_of_injOn g
      · intro cj hcj
        have h := Finset.mem_product.mp (Finset.mem_coe.mp hcj)
        exact Finset.mem_coe.mpr (hgp cj (Finset.ne_of_mem_erase h.1) (Finset.ne_of_mem_erase h.2)).1
      · intro cj hcj cj' hcj' hgg
        have h := Finset.mem_product.mp (Finset.mem_coe.mp hcj)
        have h' := Finset.mem_product.mp (Finset.mem_coe.mp hcj')
        have p1 := hgp cj (Finset.ne_of_mem_erase h.1) (Finset.ne_of_mem_erase h.2)
        have p2 := hgp cj' (Finset.ne_of_mem_erase h'.1) (Finset.ne_of_mem_erase h'.2)
        obtain ⟨c, j, hcj2⟩ := hB (g cj) (hV _ p1.1).1 (hV _ p1.1).2
        have e1 : cj.1 = c := by
          by_contra hne
          have := p1.2
          rw [hcj2, heo c j cj.1 (Finset.ne_of_mem_erase h.1) hne] at this
          exact (Finset.ne_of_mem_erase h.2) this.symm
        have e2 : cj'.1 = c := by
          by_contra hne
          have := p2.2
          rw [← hgg, hcj2, heo c j cj'.1 (Finset.ne_of_mem_erase h'.1) hne] at this
          exact (Finset.ne_of_mem_erase h'.2) this.symm
        have e3 : cj.2 = cj'.2 := by
          rw [← p1.2, ← p2.2, ← hgg, e1, e2]
        exact Prod.ext (e1.trans e2.symm) e3
    rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Finset.card_univ, Fintype.card_fin,
      Fintype.card_fin] at hcard
    exact hcard

theorem works_of_fit {k n q : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q) (F : Finset (Fin k → Fin n))
    (hfit : ∃ V : Finset (Fin k → Fin n), V ⊆ F ∧ V.card ≤ q ∧ ∀ a ∈ F, ∀ i, ∃ t ∈ V, t i = a i) :
    ∃ C : Circuit, (PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (k * n + 2) C ∧ C.output < k * n + 2 + C.size ∧
      PEqualNP.NotBracket.notCount C = 0 ∧
      ∃ tap : Fin k → Fin n → Fin (k * n + 2 + C.size), ∀ x : Fin k → Finset (Fin n),
        (C.eval (inp k n x) = true ↔ (F.filter (fun a => ∀ i, a i ∈ x i)).Nonempty) ∧
        ∃ V : Finset (Fin k → Fin n), V ⊆ F.filter (fun a => ∀ i, a i ∈ x i) ∧ V.card ≤ (k - 1) * (q - 1) ∧
          (V.Nonempty ↔ (F.filter (fun a => ∀ i, a i ∈ x i)).Nonempty) ∧
          ∀ i j, ((C.wires (inp k n x)).getD (tap i j).val false = true ↔ ∃ a ∈ V, a i = j)) ∧
      C.size ≤ (2 * k + 3) * (F.card + 1) := by
  obtain ⟨V0, hV0, hc0, hcov0⟩ := hfit
  obtain ⟨gs, out, tap, hok, hlen, hout, htap, hval⟩ := construct F
  have hops := OK_ops _ gs hok
  refine ⟨⟨gs, out⟩, ⟨?_, ?_, hout, ?_, ⟨fun i j => ⟨tap i j, htap i j⟩, ?_⟩⟩, ?_⟩
  · intro g hg
    refine ⟨?_, (hops g hg).2⟩
    rcases (hops g hg).1 with h | h <;> simp [h]
  · intro j hj i hi
    have hj' : j < gs.length := hj
    have e : PEqualNP.MetaComplexity.NestedCover.gateAt ⟨gs, out⟩ j = gs[j] := by
      show gs.getD j _ = gs[j]
      rw [List.getD_eq_getElem _ _ hj']
    rw [e] at hi
    exact (hok j hj').2.2 i hi
  · unfold PEqualNP.NotBracket.notCount
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro g hg
    rcases (hops g hg).1 with h | h <;> simp [h]
  · intro x
    obtain ⟨ho, ht⟩ := hval x
    have hbox : (F.filter (fun a => ∀ i, a i ∈ x i)).Nonempty ↔ ∃ a ∈ F, ∀ i, a i ∈ x i := by
      constructor
      · rintro ⟨a, ha⟩
        exact ⟨a, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩
      · rintro ⟨a, h1, h2⟩
        exact ⟨a, Finset.mem_filter.mpr ⟨h1, h2⟩⟩
    refine ⟨?_, ?_⟩
    · rw [hbox]
      exact ho
    · obtain ⟨V, hVB, hVc, hVcov⟩ := cover_core hk hq (F.filter (fun a => ∀ i, a i ∈ x i)) V0 x
        (fun b hb => (Finset.mem_filter.mp hb).2)
        (fun t ht' hx => Finset.mem_filter.mpr ⟨hV0 ht', hx⟩) hc0
        (fun b hb i => hcov0 b (Finset.mem_filter.mp hb).1 i)
      have i0 : Fin k := ⟨0, by omega⟩
      refine ⟨V, hVB, hVc, ⟨fun h => h.mono hVB, ?_⟩, ?_⟩
      · rintro ⟨a, ha⟩
        obtain ⟨t, ht', -⟩ := hVcov a ha i0
        exact ⟨t, ht'⟩
      · intro i j
        show (W gs (inp k n x)).getD (tap i j) false = true ↔ _
        rw [ht i j]
        constructor
        · rintro ⟨a, h1, h2, rfl⟩
          exact hVcov a (Finset.mem_filter.mpr ⟨h1, h2⟩) i
        · rintro ⟨a, ha, rfl⟩
          have := Finset.mem_filter.mp (hVB ha)
          exact ⟨a, this.1, this.2, rfl⟩
  · show gs.length ≤ _
    rw [hlen]
    nlinarith

theorem floor_of_works {k n w : ℕ} (F : Finset (Fin k → Fin n)) (C : Circuit)
    (hC : PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (k * n + 2) C ∧ C.output < k * n + 2 + C.size ∧
      PEqualNP.NotBracket.notCount C = 0 ∧
      ∃ tap : Fin k → Fin n → Fin (k * n + 2 + C.size), ∀ x : Fin k → Finset (Fin n),
        (C.eval (inp k n x) = true ↔ (F.filter (fun a => ∀ i, a i ∈ x i)).Nonempty) ∧
        ∃ V : Finset (Fin k → Fin n), V ⊆ F.filter (fun a => ∀ i, a i ∈ x i) ∧ V.card ≤ w ∧
          (V.Nonempty ↔ (F.filter (fun a => ∀ i, a i ∈ x i)).Nonempty) ∧
          ∀ i j, ((C.wires (inp k n x)).getD (tap i j).val false = true ↔ ∃ a ∈ V, a i = j)) :
    ∀ x : Fin k → Finset (Fin n), ∃ V : Finset (Fin k → Fin n),
      (∀ a ∈ V, a ∈ F ∧ ∀ i, a i ∈ x i) ∧ V.card ≤ w ∧
      ∀ a ∈ F, (∀ i, a i ∈ x i) → ∀ i, ∃ t ∈ V, t i = a i := by
  obtain ⟨hfan, -, -, hnot, tap, hrep⟩ := hC
  have hops : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or := by
    intro g hg
    have h1 := (hfan g hg).1
    unfold PEqualNP.NotBracket.notCount at hnot
    have h2 := List.length_eq_zero_iff.mp hnot
    rw [List.filter_eq_nil_iff] at h2
    have h3 := h2 g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
    rcases h1 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd (by simp [h]) h3
  apply mono_cover F C.gates hops (fun i j => (tap i j).val)
  intro x
  obtain ⟨-, V, hVB, hVc, hne, ht⟩ := hrep x
  refine ⟨V, fun a ha => ⟨(Finset.mem_filter.mp (hVB ha)).1, (Finset.mem_filter.mp (hVB ha)).2⟩, hVc, ?_, ht⟩
  rintro ⟨a, h1, h2⟩
  exact hne.mpr ⟨a, Finset.mem_filter.mpr ⟨h1, h2⟩⟩

end PEqualNP.Outside.L_meta_60944

theorem PEqualNP.Outside.L_meta_60944 :
∀ (k q : Nat), 3 ≤ k → 2 ≤ q →
  let D := fun (n : Nat) => Fin k → Fin n
  let M := fun (n : Nat) => Fin k → Finset (Fin n)
  let box := fun (n : Nat) (F : Finset (D n)) (x : M n) =>
    F.filter (fun a => ∀ i, a i ∈ x i)
  let fits := fun (n : Nat) (B : Finset (D n)) (w : Nat) =>
    ∃ W : Finset (D n), W ⊆ B ∧ W.card ≤ w ∧ ∀ a ∈ B, ∀ i, ∃ t ∈ W, t i = a i
  let works := fun (n : Nat) (F : Finset (D n)) (w : Nat) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    let b := k*n+2
    PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack b C ∧
    C.output < b+C.size ∧ PEqualNP.NotBracket.notCount C = 0 ∧
    ∃ tap : Fin k → Fin n → Fin (b+C.size), ∀ x : M n,
      let z := (List.ofFn (fun i => List.ofFn (fun j => decide (j ∈ x i)))).flatten ++ [false,true]
      (C.eval z = true ↔ (box n F x).Nonempty) ∧ ∃ W : Finset (D n),
        W ⊆ box n F x ∧ W.card ≤ w ∧ (W.Nonempty ↔ (box n F x).Nonempty) ∧
        ∀ i j, ((C.wires z).getD (tap i j).val false = true ↔ ∃ a ∈ W, a i = j)
  let p := (k-1)*(q-1)
  (∀ n F, fits n F q → ∃ C, works n F p C ∧ C.size ≤ (2*k+3)*(F.card+1)) ∧
  ∃ F : Finset (D q), fits q F q ∧ ¬fits q F (q-1) ∧
    (∃ i : Fin k, ∃ j : Fin q,
      let B := F.filter (fun a => a i ≠ j)
      fits q B p ∧ ¬fits q B (p-1)) ∧
    ∀ w C, works q F w C → p ≤ w := by
  intro k q hk hq
  dsimp only
  refine ⟨?_, ?_⟩
  · intro n F hfit
    exact PEqualNP.Outside.L_meta_60944.works_of_fit hk hq F hfit
  · obtain ⟨F, i0, j0, h1, h2, h3, h4⟩ := PEqualNP.Outside.L_meta_60944.witness hk hq
    refine ⟨F, h1, ?_, ⟨i0, j0, ?_, ?_⟩, ?_⟩
    · rintro ⟨V, -, hc, hcov⟩
      have := h2 V hcov
      omega
    · obtain ⟨V, g1, g2, g3⟩ := h3
      refine ⟨V, fun t ht => Finset.mem_filter.mpr (g1 t ht), g2, ?_⟩
      intro a ha i
      exact g3 a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2 i
    · rintro ⟨V, g1, g2, g3⟩
      have := h4 V (fun t ht => Finset.mem_filter.mp (g1 ht))
        (fun a ha h0 i => g3 a (Finset.mem_filter.mpr ⟨ha, h0⟩) i)
      have hp : 1 ≤ (k - 1) * (q - 1) := Nat.mul_pos (by omega) (by omega)
      omega
    · intro w C hC
      obtain ⟨V, g1, g2, g3⟩ := PEqualNP.Outside.L_meta_60944.floor_of_works F C hC
        (fun i => if i = i0 then Finset.univ.erase j0 else Finset.univ)
      have := h4 V (fun t ht => ⟨(g1 t ht).1, by
          have := (g1 t ht).2 i0
          rw [ite_eq_left rfl] at this
          exact Finset.ne_of_mem_erase this⟩)
        (fun a ha h0 i => g3 a ha (fun i' => by
          by_cases e : i' = i0
          · rw [e, ite_eq_left rfl]
            exact Finset.mem_erase.mpr ⟨h0, Finset.mem_univ _⟩
          · rw [ite_eq_right e]
            exact Finset.mem_univ _) i)
      omega
