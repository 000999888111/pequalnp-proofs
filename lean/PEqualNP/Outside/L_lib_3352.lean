import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3352

/-! Walk down the address tree, cut the port groups into bins, then mix colourings. -/

def Dbl : List ℕ → Prop
  | [] => True
  | g :: l => g ≤ max 1 l.sum ∧ Dbl l

theorem dbl_suffix : ∀ (l1 l2 : List ℕ), Dbl (l1 ++ l2) → Dbl l2
  | [], _, h => h
  | _ :: l1, l2, h => dbl_suffix l1 l2 h.2

theorem dbl_at (l1 l2 : List ℕ) (g : ℕ) (h : Dbl (l1 ++ g :: l2)) : g ≤ max 1 l2.sum :=
  (dbl_suffix l1 (g :: l2) h).1

theorem min_suffix {β : Type} (sz : β → ℕ) (b : ℕ) (hb : 0 < b) :
    ∀ l : List β, b ≤ (l.map sz).sum →
      ∃ l1 g l2, l = l1 ++ g :: l2 ∧ (l2.map sz).sum < b ∧ b ≤ sz g + (l2.map sz).sum := by
  intro l
  induction l with
  | nil => intro h; simp at h; omega
  | cons a l ih =>
    intro h
    by_cases h2 : b ≤ (l.map sz).sum
    · obtain ⟨l1, g, l2, rfl, h3, h4⟩ := ih h2
      exact ⟨a :: l1, g, l2, rfl, h3, h4⟩
    · refine ⟨[], a, l, rfl, by omega, ?_⟩
      simpa using h

theorem cut {β : Type} (sz : β → ℕ) (b : ℕ) (hb : 0 < b) :
    ∀ (q : ℕ) (L : List β), Dbl (L.map sz) → (2 ^ (q + 1) - 2) * b ≤ (L.map sz).sum →
      ∃ (top : List β) (segs : List (List β)), L = top ++ segs.flatten ∧ segs.length = q ∧
        (∀ s ∈ segs, b ≤ (s.map sz).sum) ∧
        ((segs.flatten).map sz).sum ≤ (2 ^ (q + 1) - 2) * b := by
  intro q
  induction q with
  | zero =>
    intro L _ _
    exact ⟨L, [], by simp, rfl, by simp, by simp⟩
  | succ q ih =>
    intro L hD hsum
    have hp : 2 ≤ 2 ^ (q + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (q + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e1 : (2 ^ (q + 1) - 2) * b = 2 ^ (q + 1) * b - 2 * b := Nat.sub_mul _ _ _
    have e2 : (2 ^ (q + 1 + 1) - 2) * b = 2 * (2 ^ (q + 1) * b) - 2 * b := by
      rw [Nat.sub_mul, pow_succ]; ring_nf
    have hle : 2 * b ≤ 2 ^ (q + 1) * b := Nat.mul_le_mul_right b hp
    rw [e2] at hsum
    obtain ⟨top, segs, rfl, hlen, hseg, hT⟩ := ih L hD (by rw [e1]; omega)
    rw [e1] at hT
    rw [List.map_append, List.sum_append] at hsum
    obtain ⟨l1, g, l2, rfl, h3, h4⟩ := min_suffix sz b hb top (by omega)
    have hg : sz g ≤ max 1 ((l2.map sz).sum + ((segs.flatten).map sz).sum) := by
      have := dbl_at (l1.map sz) ((l2 ++ segs.flatten).map sz) (sz g) (by
        simpa [List.map_append, List.append_assoc] using hD)
      simpa [List.map_append, List.sum_append] using this
    refine ⟨l1, (g :: l2) :: segs, by simp [List.append_assoc], by simp [hlen], ?_, ?_⟩
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · simpa using h4
      · exact hseg s hs
    · rw [e2]
      simp only [List.flatten_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      rcases Nat.lt_or_ge ((l2.map sz).sum + ((segs.flatten).map sz).sum) 1 with h0 | h0
      · have : sz g ≤ 1 := by
          have h5 : max 1 ((l2.map sz).sum + ((segs.flatten).map sz).sum) = 1 := by omega
          rw [h5] at hg; exact hg
        omega
      · have h5 : max 1 ((l2.map sz).sum + ((segs.flatten).map sz).sum)
            = (l2.map sz).sum + ((segs.flatten).map sz).sum := by omega
        rw [h5] at hg
        omega

theorem dbl_app (s : ℕ) : ∀ (gs l : List ℕ), (∀ g ∈ gs, g ≤ s) → s ≤ l.sum → Dbl l → Dbl (gs ++ l)
  | [], _, _, _, h => h
  | g :: gs, l, h1, h2, h3 => by
    refine ⟨?_, dbl_app s gs l (fun g hg => h1 g (List.mem_cons_of_mem _ hg)) h2 h3⟩
    have h4 : g ≤ s := h1 g (by simp)
    show g ≤ max 1 (gs ++ l).sum
    rw [List.sum_append]
    omega

theorem ar1 (b k : ℕ) : (2 ^ (k + 1) - 2) * b + b * k ≤ b * 4 ^ k := by
  have hx : k < 2 ^ k := Nat.lt_two_pow_self
  obtain ⟨y, hy⟩ : ∃ y, 2 ^ k = y + 1 := ⟨2 ^ k - 1, by omega⟩
  have h4 : (4 : ℕ) ^ k = (y + 1) * (y + 1) := by
    rw [← hy, show (4 : ℕ) = 2 * 2 from rfl, Nat.mul_pow]
  have h2 : 2 ^ (k + 1) - 2 = 2 * y := by rw [pow_succ, hy]; omega
  rw [h4, h2]
  have h6 : k ≤ y := by omega
  have h7 : y ≤ y * y := Nat.le_mul_self y
  have h5 : 2 * y + k ≤ (y + 1) * (y + 1) := by nlinarith
  calc 2 * y * b + b * k = b * (2 * y + k) := by ring
    _ ≤ b * ((y + 1) * (y + 1)) := Nat.mul_le_mul_left b h5

theorem sw_zero : ∀ x : Fin 3, Equiv.swap (1 : Fin 3) 2 x = 0 → x = 0 := by decide

theorem sw_fix : ∀ x : Fin 3, x = Equiv.swap (1 : Fin 3) 2 x → x = 0 := by decide

theorem next_prefix (α l : List ℕ) (h : α <+: l) (hne : l ≠ α) :
    α ++ [l.getD α.length 0] <+: l := by
  obtain ⟨t, rfl⟩ := h
  cases t with
  | nil => simp at hne
  | cons y t =>
    have h1 : (α ++ y :: t).getD α.length 0 = y := by simp [List.getD_eq_getElem?_getD]
    rw [h1]
    exact ⟨t, by simp⟩

theorem sep_child (α π l1 l2 : List ℕ) (x y : ℕ) (hxy : x ≠ y)
    (h1 : α ++ [x] <+: l1) (h2 : α ++ [y] <+: l2) (p1 : π <+: l1) (p2 : π <+: l2) : π <+: α := by
  rcases Nat.lt_or_ge α.length π.length with hl | hl
  · exfalso
    have q1 : α ++ [x] <+: π := List.prefix_of_prefix_length_le h1 p1 (by simp; omega)
    have q2 : α ++ [y] <+: π := List.prefix_of_prefix_length_le h2 p2 (by simp; omega)
    have q3 := List.prefix_of_prefix_length_le q1 q2 (by simp)
    have e := q3.eq_of_length (by simp)
    exact hxy (by simpa using e)
  · exact List.prefix_of_prefix_length_le p1 ((List.prefix_append α [x]).trans h1) hl

def R {ι : Type} (a : ι → List ℕ) (σ : List ℕ) (A B : Finset ι) : Prop :=
  Disjoint A B ∧ ∀ i ∈ A, ∀ j ∈ B, ∀ π : List ℕ, π <+: a i → π <+: a j → π <+: σ

theorem R_symm {ι : Type} {a : ι → List ℕ} {σ : List ℕ} {A B : Finset ι} (h : R a σ A B) :
    R a σ B A :=
  ⟨h.1.symm, fun i hi j hj π h1 h2 => h.2 j hj i hi π h2 h1⟩

theorem R_mono {ι : Type} {a : ι → List ℕ} {σ : List ℕ} {A B A' B' : Finset ι} (h : R a σ A B)
    (hA : A' ⊆ A) (hB : B' ⊆ B) : R a σ A' B' :=
  ⟨Finset.disjoint_of_subset_left hA (Finset.disjoint_of_subset_right hB h.1),
    fun i hi j hj => h.2 i (hA hi) j (hB hj)⟩

theorem cover_card {ι : Type} [DecidableEq ι] : ∀ (L : List (Finset ι)) (M : Finset ι),
    (∀ i ∈ M, ∃ A ∈ L, i ∈ A) → M.card ≤ (L.map Finset.card).sum
  | [], M, h => by
    have h1 : M = ∅ := Finset.eq_empty_of_forall_notMem (fun i hi => by
      obtain ⟨A, hA, _⟩ := h i hi
      simp at hA)
    simp [h1]
  | A :: L, M, h => by
    have h1 := cover_card L (M \ A) (fun i hi => by
      rw [Finset.mem_sdiff] at hi
      obtain ⟨B, hB, hiB⟩ := h i hi.1
      rcases List.mem_cons.mp hB with rfl | hB
      · exact absurd hiB hi.2
      · exact ⟨B, hB, hiB⟩)
    have h2 : M.card ≤ A.card + (M \ A).card := by
      calc M.card ≤ (A ∪ (M \ A)).card := Finset.card_le_card (by
            intro i hi
            by_cases hA : i ∈ A <;> simp [hA, hi])
        _ ≤ _ := Finset.card_union_le _ _
    simp only [List.map_cons, List.sum_cons]
    omega

def U {ι : Type} [DecidableEq ι] (l : List (Finset ι)) : Finset ι := l.foldr (· ∪ ·) ∅

theorem mem_U {ι : Type} [DecidableEq ι] (i : ι) :
    ∀ l : List (Finset ι), i ∈ U l ↔ ∃ A ∈ l, i ∈ A
  | [] => by simp [U]
  | A :: l => by
    have h := mem_U i l
    simp only [U, List.foldr_cons, Finset.mem_union] at h ⊢
    rw [h]
    simp

theorem R_U {ι : Type} [DecidableEq ι] (a : ι → List ℕ) (σ : List ℕ) (l1 l2 : List (Finset ι))
    (h : ∀ A ∈ l1, ∀ B ∈ l2, R a σ A B) : R a σ (U l1) (U l2) := by
  refine ⟨?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro i h1 h2
    obtain ⟨A, hA, hiA⟩ := (mem_U i l1).mp h1
    obtain ⟨B, hB, hiB⟩ := (mem_U i l2).mp h2
    exact Finset.disjoint_left.mp (h A hA B hB).1 hiA hiB
  · intro i h1 j h2
    obtain ⟨A, hA, hiA⟩ := (mem_U i l1).mp h1
    obtain ⟨B, hB, hjB⟩ := (mem_U j l2).mp h2
    exact (h A hA B hB).2 i hiA j hjB

theorem card_U {ι : Type} [DecidableEq ι] (a : ι → List ℕ) (σ : List ℕ) :
    ∀ l : List (Finset ι), l.Pairwise (R a σ) → (l.map Finset.card).sum ≤ (U l).card
  | [], _ => by simp
  | A :: l, h => by
    rw [List.pairwise_cons] at h
    have ih := card_U a σ l h.2
    have hd : Disjoint A (U l) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      obtain ⟨B, hB, hiB⟩ := (mem_U i l).mp h2
      exact Finset.disjoint_left.mp (h.1 B hB).1 h1 hiB
    have h3 : (U (A :: l)).card = A.card + (U l).card := Finset.card_union_of_disjoint hd
    rw [h3]
    simp only [List.map_cons, List.sum_cons]
    omega

theorem segsR {ι : Type} [DecidableEq ι] (a : ι → List ℕ) (σ : List ℕ) :
    ∀ segs : List (List (Finset ι)), segs.flatten.Pairwise (R a σ) →
      segs.Pairwise (fun s s' => R a σ (U s) (U s'))
  | [], _ => List.Pairwise.nil
  | s :: segs, h => by
    rw [List.flatten_cons, List.pairwise_append] at h
    rw [List.pairwise_cons]
    exact ⟨fun s' hs' => R_U a σ s s' (fun A hA B hB =>
      h.2.2 A hA B (List.mem_flatten.mpr ⟨s', hs', hB⟩)), segsR a σ segs h.2.1⟩

theorem walk {ι : Type} [DecidableEq ι] (a : ι → List ℕ) (ha : Function.Injective a) :
    ∀ (d : ℕ) (α : List ℕ) (M : Finset ι),
      (∀ i ∈ M, α <+: a i ∧ (a i).length ≤ α.length + d) →
      ∃ (σ : List ℕ) (L : List (Finset ι)), α <+: σ ∧ σ.length ≤ α.length + d ∧
        (∀ i ∈ M, ∃ A ∈ L, i ∈ A) ∧ (∀ A ∈ L, A ⊆ M) ∧ Dbl (L.map Finset.card) ∧
        L.Pairwise (R a σ) := by
  have small : ∀ (d : ℕ) (α : List ℕ) (M : Finset ι), M.card ≤ 1 →
      ∃ (σ : List ℕ) (L : List (Finset ι)), α <+: σ ∧ σ.length ≤ α.length + d ∧
        (∀ i ∈ M, ∃ A ∈ L, i ∈ A) ∧ (∀ A ∈ L, A ⊆ M) ∧ Dbl (L.map Finset.card) ∧
        L.Pairwise (R a σ) := by
    intro d α M hc
    refine ⟨α, [M], List.prefix_refl _, by omega, fun i hi => ⟨M, by simp, hi⟩, by simp, ?_,
      List.pairwise_singleton _ _⟩
    exact ⟨le_trans hc (le_max_left _ _), trivial⟩
  intro d
  induction d with
  | zero =>
    intro α M hM
    apply small
    rw [Finset.card_le_one]
    intro i hi j hj
    apply ha
    have h1 := hM i hi
    have h2 := hM j hj
    have e1 : α = a i := h1.1.eq_of_length (by have := h1.1.length_le; omega)
    have e2 : α = a j := h2.1.eq_of_length (by have := h2.1.length_le; omega)
    rw [← e1, ← e2]
  | succ d ih =>
    intro α M hM
    by_cases hc : M.card ≤ 1
    · exact small (d + 1) α M hc
    let nx : ι → ℕ := fun i => (a i).getD α.length 0
    let M0 := M.filter (fun i => a i = α)
    let M1 := M.filter (fun i => a i ≠ α)
    let C : ℕ → Finset ι := fun x => M1.filter (fun i => nx i = x)
    have hM0 : M0.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro i hi j hj
      apply ha
      rw [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]
    have hne : M1.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      apply hc
      have h3 : M ⊆ M0 := by
        intro i hi
        by_contra h2
        have h4 : i ∈ M1 :=
          Finset.mem_filter.mpr ⟨hi, fun e => h2 (Finset.mem_filter.mpr ⟨hi, e⟩)⟩
        rw [h] at h4
        simp at h4
      exact le_trans (Finset.card_le_card h3) hM0
    obtain ⟨xs, hxs, hmax⟩ :=
      Finset.exists_max_image (M1.image nx) (fun x => (C x).card) (hne.image nx)
    have hC : ∀ x, ∀ i ∈ C x, α ++ [x] <+: a i := by
      intro x i hi
      have h1 := Finset.mem_filter.mp hi
      have h2 := Finset.mem_filter.mp h1.1
      have h3 := next_prefix α (a i) (hM i h2.1).1 h2.2
      rw [← h1.2]
      exact h3
    obtain ⟨σ, L', hσ1, hσ2, hcov, hsub, hdbl, hpw⟩ := ih (α ++ [xs]) (C xs) (by
      intro i hi
      refine ⟨hC xs i hi, ?_⟩
      have h1 := Finset.mem_filter.mp hi
      have h2 := Finset.mem_filter.mp h1.1
      have h3 := (hM i h2.1).2
      rw [List.length_append, List.length_singleton]
      omega)
    have hασ : α <+: σ := (List.prefix_append α [xs]).trans hσ1
    rw [List.length_append, List.length_singleton] at hσ2
    have hCM1 : ∀ x, C x ⊆ M1 := fun x => Finset.filter_subset _ _
    have hM1M : M1 ⊆ M := Finset.filter_subset _ _
    refine ⟨σ, M0 :: (((M1.image nx).erase xs).toList.map C ++ L'), hασ, by omega, ?_, ?_, ?_, ?_⟩
    · intro i hi
      by_cases h1 : a i = α
      · exact ⟨M0, by simp, Finset.mem_filter.mpr ⟨hi, h1⟩⟩
      · have hi1 : i ∈ M1 := Finset.mem_filter.mpr ⟨hi, h1⟩
        by_cases h2 : nx i = xs
        · obtain ⟨A, hA, hiA⟩ := hcov i (Finset.mem_filter.mpr ⟨hi1, h2⟩)
          exact ⟨A, by simp [hA], hiA⟩
        · refine ⟨C (nx i), ?_, Finset.mem_filter.mpr ⟨hi1, rfl⟩⟩
          apply List.mem_cons_of_mem
          apply List.mem_append_left
          apply List.mem_map_of_mem
          rw [Finset.mem_toList, Finset.mem_erase]
          exact ⟨h2, Finset.mem_image_of_mem nx hi1⟩
    · intro A hA
      rcases List.mem_cons.mp hA with rfl | hA
      · exact Finset.filter_subset _ _
      rcases List.mem_append.mp hA with hA | hA
      · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hA
        exact (hCM1 x).trans hM1M
      · exact (hsub A hA).trans ((hCM1 xs).trans hM1M)
    · have hsum : (C xs).card ≤ (L'.map Finset.card).sum := cover_card L' (C xs) hcov
      have hD : Dbl ((((M1.image nx).erase xs).toList.map C).map Finset.card
          ++ L'.map Finset.card) := by
        refine dbl_app (C xs).card _ _ ?_ hsum hdbl
        intro g hg
        obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hg
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hA
        rw [Finset.mem_toList] at hx
        exact hmax x (Finset.mem_of_mem_erase hx)
      rw [List.map_cons, List.map_append]
      exact ⟨le_trans hM0 (le_max_left _ _), hD⟩
    · have hRC : ∀ x y, x ≠ y → ∀ A ⊆ C x, ∀ B ⊆ C y, R a σ A B := by
        intro x y hxy A hA B hB
        refine ⟨?_, ?_⟩
        · rw [Finset.disjoint_left]
          intro i hiA hiB
          exact hxy ((Finset.mem_filter.mp (hA hiA)).2.symm.trans (Finset.mem_filter.mp (hB hiB)).2)
        · intro i hi j hj π p1 p2
          exact (sep_child α π (a i) (a j) x y hxy (hC x i (hA hi)) (hC y j (hB hj)) p1 p2).trans hασ
      rw [List.pairwise_cons]
      refine ⟨?_, ?_⟩
      · intro B hB
        have hB1 : B ⊆ M1 := by
          rcases List.mem_append.mp hB with hB | hB
          · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hB
            exact hCM1 x
          · exact (hsub B hB).trans (hCM1 xs)
        refine ⟨?_, ?_⟩
        · rw [Finset.disjoint_left]
          intro i h0 h1
          exact (Finset.mem_filter.mp (hB1 h1)).2 (Finset.mem_filter.mp h0).2
        · intro i hi j hj π p1 p2
          rw [(Finset.mem_filter.mp hi).2] at p1
          exact p1.trans hασ
      · rw [List.pairwise_append]
        refine ⟨?_, hpw, ?_⟩
        · rw [List.pairwise_map]
          exact List.Pairwise.imp (fun {x y} hxy => hRC x y hxy _ (le_refl _) _ (le_refl _))
            (Finset.nodup_toList _)
        · intro A hA B hB
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hA
          rw [Finset.mem_toList] at hx
          exact hRC x xs (Finset.ne_of_mem_erase hx) _ (le_refl _) _ (hsub B hB)

open Classical in
theorem fool (n t v : ℕ) (G : SimpleGraph (Fin v)) (p : Fin n → Fin v)
    (H : ∀ S : Finset (Fin n), S.card ≤ t ↔ ∃ (c : Fin v → Fin 3) (a : Fin 3),
      (∀ i j, G.Adj i j → c i ≠ c j) ∧ ∀ i ∈ S, c (p i) ≠ a)
    (f : Fin v → List ℕ) (hf : Function.Injective f) (hpos : ∀ u, 0 < (f u).length)
    (hadj : ∀ u w, G.Adj u w → (f u) <+: (f w) ∨ (f w) <+: (f u))
    (r b k : ℕ) (hb : 0 < b) (hk : 0 < k) (hbk1 : b * k ≤ t) (hbk2 : b * k ≤ n - t)
    (σ : List ℕ) (hσ : σ.length ≤ r)
    (B0 : Finset (Fin n)) (Bj : Fin k → Finset (Fin n))
    (hR0 : ∀ j, R (fun i => f (p i)) σ (Bj j) B0)
    (hRj : ∀ j j', j ≠ j' → R (fun i => f (p i)) σ (Bj j) (Bj j'))
    (h0 : B0.card = b * k) (hj : ∀ j, (Bj j).card = b) :
    2 * (b + 1) ^ k ≤ 3 ^ r + 1 := by
  have hbkpos : 0 < b * k := Nat.mul_pos hb hk
  have hn : t + b * k ≤ n := by omega
  have hsub : ∀ (A : Finset (Fin n)) (x : ℕ),
      ∃ C : Finset (Fin n), x ≤ A.card → C ⊆ A ∧ C.card = x := by
    intro A x
    by_cases h : x ≤ A.card
    · obtain ⟨C, hC1, hC2⟩ := Finset.exists_subset_card_eq h
      exact ⟨C, fun _ => ⟨hC1, hC2⟩⟩
    · exact ⟨∅, fun h' => absurd h' h⟩
  choose sub hsub1 using hsub
  have hBall : (B0 ∪ Finset.univ.biUnion Bj).card ≤ 2 * (b * k) := by
    refine le_trans (Finset.card_union_le _ _) ?_
    have h1 : (Finset.univ.biUnion Bj).card ≤ ∑ j : Fin k, (Bj j).card := Finset.card_biUnion_le
    have h2 : ∑ j : Fin k, (Bj j).card = k * b := by simp [hj]
    rw [h0]
    nlinarith
  obtain ⟨W, hW1, hW2⟩ := Finset.exists_subset_card_eq
    (s := (B0 ∪ Finset.univ.biUnion Bj)ᶜ) (n := t - b * k)
    (by rw [Finset.card_compl, Fintype.card_fin]; omega)
  have hWB0 : ∀ i ∈ W, i ∉ B0 := fun i hi h =>
    Finset.mem_compl.mp (hW1 hi) (Finset.mem_union_left _ h)
  have hWBj : ∀ i ∈ W, ∀ j, i ∉ Bj j := fun i hi j h =>
    Finset.mem_compl.mp (hW1 hi)
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, h⟩))
  let Sg : (Fin k → Fin (b + 1)) → ℕ → Finset (Fin n) := fun m z =>
    (W ∪ sub B0 z) ∪ Finset.univ.biUnion (fun j => sub (Bj j) (m j))
  have hmem : ∀ m z i, i ∈ Sg m z ↔ (i ∈ W ∨ i ∈ sub B0 z) ∨ ∃ j, i ∈ sub (Bj j) (m j) := by
    intro m z i
    simp [Sg, or_assoc]
  have e0 : ∀ z, z ≤ b * k → sub B0 z ⊆ B0 ∧ (sub B0 z).card = z :=
    fun z hz => hsub1 B0 z (by rw [h0]; exact hz)
  have ej : ∀ (m : Fin k → Fin (b + 1)) j,
      sub (Bj j) (m j) ⊆ Bj j ∧ (sub (Bj j) (m j)).card = m j :=
    fun m j => hsub1 (Bj j) (m j) (by rw [hj]; exact Nat.lt_succ_iff.mp (m j).2)
  have hSg : ∀ (m : Fin k → Fin (b + 1)) (z : ℕ), z ≤ b * k →
      (Sg m z).card = (t - b * k) + z + ∑ j, (m j : ℕ) := by
    intro m z hz
    have c1 : (Finset.univ.biUnion fun j => sub (Bj j) (m j)).card = ∑ j, (m j : ℕ) := by
      rw [Finset.card_biUnion]
      · exact Finset.sum_congr rfl (fun j _ => (ej m j).2)
      · intro j _ j' _ hne
        exact Finset.disjoint_of_subset_left (ej m j).1
          (Finset.disjoint_of_subset_right (ej m j').1 (hRj j j' hne).1)
    have d1 : Disjoint W (sub B0 z) :=
      Finset.disjoint_left.mpr (fun i hW h => hWB0 i hW ((e0 z hz).1 h))
    have d2 : Disjoint (W ∪ sub B0 z) (Finset.univ.biUnion fun j => sub (Bj j) (m j)) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      obtain ⟨j, _, hij⟩ := Finset.mem_biUnion.mp h2
      rcases Finset.mem_union.mp h1 with h | h
      · exact hWBj i h j ((ej m j).1 hij)
      · exact Finset.disjoint_left.mp (hR0 j).1 ((ej m j).1 hij) ((e0 z hz).1 h)
    show ((W ∪ sub B0 z) ∪ Finset.univ.biUnion (fun j => sub (Bj j) (m j))).card = _
    rw [Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1, c1, hW2, (e0 z hz).2]
  have hsum : ∀ m : Fin k → Fin (b + 1), ∑ j, (m j : ℕ) ≤ b * k := by
    intro m
    calc ∑ j, (m j : ℕ) ≤ ∑ _j : Fin k, b :=
          Finset.sum_le_sum (fun j _ => Nat.lt_succ_iff.mp (m j).2)
      _ = b * k := by simp [mul_comm]
  have hyb : ∀ (m m' : Fin k → Fin (b + 1)) (d d' : Fin v → Fin 3),
      (∀ i j, G.Adj i j → d i ≠ d j) → (∀ i ∈ Sg m (b * k - ∑ j, (m j : ℕ)), d (p i) ≠ 0) →
      (∀ i j, G.Adj i j → d' i ≠ d' j) → (∀ i ∈ Sg m' (b * k - ∑ j, (m' j : ℕ)), d' (p i) ≠ 0) →
      (∀ u, f u <+: σ → d u = d' u) → ∀ j, (m j : ℕ) ≤ (m' j : ℕ) := by
    intro m m' d d' hd hav hd' hav' hsp j
    by_contra hlt
    rw [not_le] at hlt
    let K : Fin v → Prop := fun u =>
      ∃ i ∈ Bj j, ∃ π : List ℕ, π <+: f u ∧ π <+: f (p i) ∧ ¬ π <+: σ
    let c'' : Fin v → Fin 3 := fun u => if K u then d u else d' u
    have cK : ∀ u, K u → c'' u = d u := fun u h => if_pos h
    have cN : ∀ u, ¬ K u → c'' u = d' u := fun u h => if_neg h
    have cS : ∀ u, f u <+: σ → c'' u = d u ∧ c'' u = d' u := by
      intro u hu
      by_cases h : K u
      · exact ⟨cK u h, (cK u h).trans (hsp u hu)⟩
      · exact ⟨(cN u h).trans (hsp u hu).symm, cN u h⟩
    have hK : ∀ u w, (f u <+: f w ∨ f w <+: f u) → ¬ f u <+: σ → K w → K u := by
      rintro u w hcmp hu ⟨i, hi, π, h1, h2, h3⟩
      rcases hcmp with h | h
      · rcases List.prefix_or_prefix_of_prefix h1 h with q | q
        · exact ⟨i, hi, π, q, h2, h3⟩
        · exact ⟨i, hi, f u, List.prefix_refl _, q.trans h2, hu⟩
      · exact ⟨i, hi, π, h1.trans h, h2, h3⟩
    have hprop : ∀ u w, G.Adj u w → c'' u ≠ c'' w := by
      intro u w huw
      have hcmp := hadj u w huw
      by_cases ku : K u <;> by_cases kw : K w
      · rw [cK u ku, cK w kw]; exact hd u w huw
      · by_cases su : f u <+: σ
        · rw [cN w kw, (cS u su).2]; exact hd' u w huw
        · by_cases sw : f w <+: σ
          · rw [cK u ku, (cS w sw).1]; exact hd u w huw
          · exact absurd (hK w u hcmp.symm sw ku) kw
      · by_cases sw : f w <+: σ
        · rw [cN u ku, (cS w sw).2]; exact hd' u w huw
        · by_cases su : f u <+: σ
          · rw [cK w kw, (cS u su).1]; exact hd u w huw
          · exact absurd (hK u w hcmp su kw) ku
      · rw [cN u ku, cN w kw]; exact hd' u w huw
    have hav'' : ∀ i ∈ Sg (Function.update m' j (m j)) (b * k - ∑ j, (m' j : ℕ)),
        c'' (p i) ≠ 0 := by
      intro i hi
      rcases (hmem _ _ i).mp hi with (hW | hB) | ⟨j', hj'⟩
      · have a1 := hav i ((hmem _ _ i).mpr (Or.inl (Or.inl hW)))
        have a2 := hav' i ((hmem _ _ i).mpr (Or.inl (Or.inl hW)))
        by_cases ku : K (p i)
        · rw [cK _ ku]; exact a1
        · rw [cN _ ku]; exact a2
      · have nk : ¬ K (p i) := by
          rintro ⟨i', hi', π, h1, h2, h3⟩
          exact h3 ((hR0 j).2 i' hi' i ((e0 _ (Nat.sub_le _ _)).1 hB) π h2 h1)
        rw [cN _ nk]
        exact hav' i ((hmem _ _ i).mpr (Or.inl (Or.inr hB)))
      · by_cases e : j' = j
        · rw [e, Function.update_self] at hj'
          have a1 := hav i ((hmem _ _ i).mpr (Or.inr ⟨j, hj'⟩))
          by_cases ku : K (p i)
          · rw [cK _ ku]; exact a1
          · have sp : f (p i) <+: σ := by
              by_contra h
              exact ku ⟨i, (ej m j).1 hj', f (p i), List.prefix_refl _, List.prefix_refl _, h⟩
            rw [(cS _ sp).1]; exact a1
        · rw [Function.update_of_ne e] at hj'
          have nk : ¬ K (p i) := by
            rintro ⟨i', hi', π, h1, h2, h3⟩
            exact h3 ((hRj j j' (Ne.symm e)).2 i' hi' i ((ej m' j').1 hj') π h2 h1)
          rw [cN _ nk]
          exact hav' i ((hmem _ _ i).mpr (Or.inr ⟨j', hj'⟩))
    have hle := (H _).mpr ⟨c'', 0, hprop, hav''⟩
    rw [hSg _ _ (Nat.sub_le _ _)] at hle
    have hgt : ∑ j', (m' j' : ℕ) < ∑ j', ((Function.update m' j (m j) j' : Fin (b + 1)) : ℕ) := by
      apply Finset.sum_lt_sum
      · intro j' _
        by_cases e : j' = j
        · rw [e, Function.update_self]; exact le_of_lt hlt
        · rw [Function.update_of_ne e]
      · exact ⟨j, Finset.mem_univ _, by rw [Function.update_self]; exact hlt⟩
    have h9 := hsum m'
    omega
  have hS : ∀ m : Fin k → Fin (b + 1), (Sg m (b * k - ∑ j, (m j : ℕ))).card ≤ t := by
    intro m
    rw [hSg _ _ (Nat.sub_le _ _)]
    have h9 := hsum m
    omega
  have hex : ∀ m : Fin k → Fin (b + 1), ∃ d : Fin v → Fin 3, (∀ i j, G.Adj i j → d i ≠ d j) ∧
      ∀ i ∈ Sg m (b * k - ∑ j, (m j : ℕ)), d (p i) ≠ 0 := by
    intro m
    obtain ⟨c, a0, hc1, hc2⟩ := (H _).mp (hS m)
    refine ⟨fun u => Equiv.swap a0 0 (c u),
      fun i j hij e => hc1 i j hij ((Equiv.swap a0 0).injective e), fun i hi e => hc2 i hi ?_⟩
    exact (Equiv.swap a0 0).injective (e.trans (Equiv.swap_apply_left a0 0).symm)
  choose D hD1 hD2 using hex
  have hyb2 : ∀ (m m' : Fin k → Fin (b + 1)) (d d' : Fin v → Fin 3),
      (∀ i j, G.Adj i j → d i ≠ d j) → (∀ i ∈ Sg m (b * k - ∑ j, (m j : ℕ)), d (p i) ≠ 0) →
      (∀ i j, G.Adj i j → d' i ≠ d' j) → (∀ i ∈ Sg m' (b * k - ∑ j, (m' j : ℕ)), d' (p i) ≠ 0) →
      (∀ u, f u <+: σ → d u = d' u) → m = m' := by
    intro m m' d d' h1 h2 h3 h4 h5
    funext j
    apply Fin.ext
    exact le_antisymm (hyb m m' d d' h1 h2 h3 h4 h5 j)
      (hyb m' m d' d h3 h4 h1 h2 (fun u hu => (h5 u hu).symm) j)
  have hsw1 : ∀ m, ∀ i j, G.Adj i j →
      Equiv.swap (1 : Fin 3) 2 (D m i) ≠ Equiv.swap (1 : Fin 3) 2 (D m j) :=
    fun m i j hij e => hD1 m i j hij ((Equiv.swap (1 : Fin 3) 2).injective e)
  have hsw2 : ∀ m, ∀ i ∈ Sg m (b * k - ∑ j, (m j : ℕ)),
      Equiv.swap (1 : Fin 3) 2 (D m (p i)) ≠ 0 :=
    fun m i hi e => hD2 m i hi (sw_zero _ e)
  let Sp := {u : Fin v // f u <+: σ}
  have hSp : Fintype.card Sp ≤ r := by
    have h1 := Fintype.card_le_of_injective
      (fun u : Sp => (⟨(f u.1).length - 1, by
        have h2 := u.2.length_le
        have h3 := hpos u.1
        omega⟩ : Fin r)) (by
      intro u u' e
      have e1 : (f u.1).length - 1 = (f u'.1).length - 1 := congrArg Fin.val e
      have h2 := hpos u.1
      have h3 := hpos u'.1
      have e2 : (f u.1).length = (f u'.1).length := by omega
      apply Subtype.ext
      apply hf
      exact (List.prefix_of_prefix_length_le u.2 u'.2 (le_of_eq e2)).eq_of_length e2)
    simpa using h1
  let Φ0 : (Fin k → Fin (b + 1)) → Option (Sp → Fin 3) := fun m => some (fun u => D m u.1)
  let Φ1 : (Fin k → Fin (b + 1)) → Option (Sp → Fin 3) := fun m =>
    if ∀ u : Sp, D m u.1 = 0 then none else some (fun u => Equiv.swap (1 : Fin 3) 2 (D m u.1))
  have hΦ1z : ∀ m, (∀ u : Sp, D m u.1 = 0) → Φ1 m = none := fun m h => if_pos h
  have hΦ1n : ∀ m, ¬ (∀ u : Sp, D m u.1 = 0) →
      Φ1 m = some (fun u => Equiv.swap (1 : Fin 3) 2 (D m u.1)) := fun m h => if_neg h
  let Ψ : (Fin k → Fin (b + 1)) × Bool → Option (Sp → Fin 3) := fun x =>
    cond x.2 (Φ1 x.1) (Φ0 x.1)
  have hΨ : Function.Injective Ψ := by
    rintro ⟨m, e⟩ ⟨m', e'⟩ h
    cases e <;> cases e'
    · have h' : Φ0 m = Φ0 m' := h
      have hm : m = m' := hyb2 m m' (D m) (D m') (hD1 m) (hD2 m) (hD1 m') (hD2 m')
        (fun u hu => congrFun (Option.some.inj h') ⟨u, hu⟩)
      rw [hm]
    · exfalso
      have h' : Φ0 m = Φ1 m' := h
      by_cases z : ∀ u : Sp, D m' u.1 = 0
      · rw [hΦ1z m' z] at h'
        exact absurd h' (Option.some_ne_none _)
      · rw [hΦ1n m' z] at h'
        have hm : m = m' := hyb2 m m' (D m) (fun u => Equiv.swap (1 : Fin 3) 2 (D m' u))
          (hD1 m) (hD2 m) (hsw1 m') (hsw2 m')
          (fun u hu => congrFun (Option.some.inj h') ⟨u, hu⟩)
        apply z
        intro u
        have h7 := congrFun (Option.some.inj h') u
        rw [hm] at h7
        exact sw_fix _ h7
    · exfalso
      have h' : Φ1 m = Φ0 m' := h
      by_cases z : ∀ u : Sp, D m u.1 = 0
      · rw [hΦ1z m z] at h'
        exact absurd h'.symm (Option.some_ne_none _)
      · rw [hΦ1n m z] at h'
        have hm : m = m' := hyb2 m m' (fun u => Equiv.swap (1 : Fin 3) 2 (D m u)) (D m')
          (hsw1 m) (hsw2 m) (hD1 m') (hD2 m')
          (fun u hu => congrFun (Option.some.inj h') ⟨u, hu⟩)
        apply z
        intro u
        have h7 := congrFun (Option.some.inj h') u
        rw [← hm] at h7
        exact sw_fix _ h7.symm
    · have h' : Φ1 m = Φ1 m' := h
      have hm : m = m' := by
        by_cases z : ∀ u : Sp, D m u.1 = 0
        · by_cases z' : ∀ u : Sp, D m' u.1 = 0
          · exact hyb2 m m' (D m) (D m') (hD1 m) (hD2 m) (hD1 m') (hD2 m')
              (fun u hu => (z ⟨u, hu⟩).trans (z' ⟨u, hu⟩).symm)
          · rw [hΦ1z m z, hΦ1n m' z'] at h'
            exact absurd h'.symm (Option.some_ne_none _)
        · by_cases z' : ∀ u : Sp, D m' u.1 = 0
          · rw [hΦ1n m z, hΦ1z m' z'] at h'
            exact absurd h' (Option.some_ne_none _)
          · rw [hΦ1n m z, hΦ1n m' z'] at h'
            exact hyb2 m m' (D m) (D m') (hD1 m) (hD2 m) (hD1 m') (hD2 m')
              (fun u hu => (Equiv.swap (1 : Fin 3) 2).injective
                (congrFun (Option.some.inj h') ⟨u, hu⟩))
      rw [hm]
  have hcard := Fintype.card_le_of_injective Ψ hΨ
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_option, Fintype.card_fun,
    Fintype.card_fin] at hcard
  have h3 : 3 ^ Fintype.card Sp ≤ 3 ^ r := Nat.pow_le_pow_right (by norm_num) hSp
  omega

open Classical in
theorem core (n t v : ℕ) (G : SimpleGraph (Fin v)) (p : Fin n → Fin v)
    (hp : Function.Injective p)
    (H : ∀ S : Finset (Fin n), S.card ≤ t ↔ ∃ (c : Fin v → Fin 3) (a : Fin 3),
      (∀ i j, G.Adj i j → c i ≠ c j) ∧ ∀ i ∈ S, c (p i) ≠ a)
    (f : Fin v → List ℕ) (hf : Function.Injective f) (hpos : ∀ u, 0 < (f u).length)
    (hadj : ∀ u w, G.Adj u w → (f u) <+: (f w) ∨ (f w) <+: (f u))
    (r b k : ℕ) (hb : 0 < b) (hk : 0 < k) (hbk : b * k ≤ min t (n - t))
    (P : Finset (Fin n)) (hP : ∀ i ∈ P, (f (p i)).length ≤ r) (hc : b * 4 ^ k ≤ P.card) :
    2 * (b + 1) ^ k ≤ 3 ^ r + 1 := by
  obtain ⟨σ, L, -, hσ, hcov, -, hdbl, hpw⟩ := walk (fun i => f (p i)) (hf.comp hp) r [] P
    (fun i hi => ⟨List.nil_prefix, by simpa using hP i hi⟩)
  have hσ' : σ.length ≤ r := by simpa using hσ
  have htot := cover_card L P hcov
  have har := ar1 b k
  obtain ⟨top, segs, hL, hlen, hseg, hT⟩ := cut Finset.card b hb k L hdbl (by omega)
  subst hL
  rw [List.map_append, List.sum_append] at htot
  rw [List.pairwise_append] at hpw
  have hsegsR := segsR _ σ segs hpw.2.1
  have htopc := card_U _ σ top hpw.1
  obtain ⟨B0, hB0s, hB0c⟩ := Finset.exists_subset_card_eq (s := U top) (n := b * k) (by omega)
  let sg : Fin k → List (Finset (Fin n)) := fun j => segs[j.1]'(by rw [hlen]; exact j.2)
  have hmem : ∀ j, sg j ∈ segs := fun j => List.getElem_mem _
  have hsegc : ∀ j : Fin k, b ≤ (U (sg j)).card := fun j =>
    le_trans (hseg _ (hmem j))
      (card_U _ σ _ (hpw.2.1.sublist (List.sublist_flatten_of_mem (hmem j))))
  have hch : ∀ j : Fin k, ∃ C : Finset (Fin n), C ⊆ U (sg j) ∧ C.card = b :=
    fun j => Finset.exists_subset_card_eq (hsegc j)
  choose Bj hBs hBc using hch
  refine fool n t v G p H f hf hpos hadj r b k hb hk (le_min_iff.mp hbk).1 (le_min_iff.mp hbk).2
    σ hσ' B0 Bj ?_ ?_ hB0c hBc
  · intro j
    exact R_mono (R_symm (R_U _ σ top (sg j) (fun A hA B hB =>
      hpw.2.2 A hA B (List.mem_flatten.mpr ⟨sg j, hmem j, hB⟩)))) (hBs j) hB0s
  · intro j j' hne
    have key : ∀ x y : Fin k, x.1 < y.1 → R (fun i => f (p i)) σ (U (sg x)) (U (sg y)) :=
      fun x y hxy => (List.pairwise_iff_getElem.mp hsegsR) x.1 y.1 _ _ hxy
    rcases Nat.lt_or_gt_of_ne (fun e => hne (Fin.ext e)) with h | h
    · exact R_mono (key j j' h) (hBs j) (hBs j')
    · exact R_mono (R_symm (key j' j h)) (hBs j) (hBs j')

theorem main' [dec : ∀ P : Prop, Decidable P] (n t v : Nat) (G : SimpleGraph (Fin v))
    (p : Fin n → Fin v) (hp : Function.Injective p)
    (H : ∀ S : Finset (Fin n), S.card ≤ t ↔
      ∃ (c : Fin v → Fin 3) (a : Fin 3), (∀ i j, G.Adj i j → c i ≠ c j) ∧
        ∀ i ∈ S, c (p i) ≠ a)
    (f : Fin v → List Nat) (hf : Function.Injective f) (hpos : ∀ u, 0 < (f u).length)
    (hadj : ∀ u w, G.Adj u w → (f u).IsPrefix (f w) ∨ (f w).IsPrefix (f u))
    (r b k : Nat) (hb : 0 < b) (hk : 0 < k) (hbk : b*k ≤ min t (n-t))
    (hc : b*4^k ≤ (Finset.univ.filter (fun i : Fin n => (f (p i)).length ≤ r)).card) :
    2*(b+1)^k ≤ 3^r+1 :=
  core n t v G p hp H f hf hpos hadj r b k hb hk hbk _
    (fun i hi => (Finset.mem_filter.mp hi).2) hc

end PEqualNP.Outside.L_lib_3352

theorem PEqualNP.Outside.L_lib_3352 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n t v : Nat) (G : SimpleGraph (Fin v)) (p : Fin n → Fin v),
  Function.Injective p →
  (∀ S : Finset (Fin n), S.card ≤ t ↔
    ∃ (c : Fin v → Fin 3) (a : Fin 3), (∀ i j, G.Adj i j → c i ≠ c j) ∧
      ∀ i ∈ S, c (p i) ≠ a) →
  ∀ f : Fin v → List Nat, Function.Injective f → (∀ u, 0 < (f u).length) →
    (∀ u w, G.Adj u w → (f u).IsPrefix (f w) ∨ (f w).IsPrefix (f u)) →
    ∀ r b k : Nat, 0 < b → 0 < k → b*k ≤ min t (n-t) →
      b*4^k ≤ (Finset.univ.filter (fun i : Fin n => (f (p i)).length ≤ r)).card →
      2*(b+1)^k ≤ 3^r+1) :=
  fun n t v G p hp H f hf hpos hadj r b k hb hk hbk hc =>
    @PEqualNP.Outside.L_lib_3352.main' Classical.propDecidable n t v G p hp H f hf hpos hadj
      r b k hb hk hbk hc
