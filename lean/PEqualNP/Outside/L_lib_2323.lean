import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2323

private theorem ite_c {α : Sort _} (P : Prop) [d : Decidable P] (a b : α) :
    @ite α P (Classical.propDecidable P) a b = @ite α P d a b := by
  congr

private theorem pref_range (n : ℕ) (w : Fin n → ℤ) (W : ℕ → ℤ)
    (hW : ∀ t : Fin n, W t.val = w t) (j : Fin n) :
    (∑ t : Fin n, if t < j then w t else 0) = ∑ k ∈ Finset.range j.val, W k := by
  have h1 : (∑ t : Fin n, if t < j then w t else 0)
      = ∑ t : Fin n, (fun k : ℕ => if k < j.val then W k else 0) t.val := by
    apply Finset.sum_congr rfl
    intro t _
    simp only [Fin.lt_def, hW]
  rw [h1, Fin.sum_univ_eq_sum_range (fun k : ℕ => if k < j.val then W k else 0) n]
  rw [← Finset.sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

private noncomputable def pref {n : ℕ} (o : Fin n → Fin n) (z : Fin n → ℤ) (i : Fin n) : ℤ :=
  ∑ t : Fin n, @ite ℤ (t < i) (Classical.propDecidable _) (z (o t)) 0

private theorem pref_eq {n : ℕ} (o : Fin n → Fin n) (z : Fin n → ℤ) (W : ℕ → ℤ)
    (hW : ∀ t : Fin n, W t.val = z (o t)) (j : Fin n) :
    pref o z j = ∑ k ∈ Finset.range j.val, W k := by
  unfold pref
  simp only [ite_c]
  exact pref_range n (fun t => z (o t)) W hW j

private def Feas {N : ℕ} (bound : Fin N → Fin N → Option Int) (H : Fin N → ℤ) : Prop :=
  ∀ u v c, bound u v = some c → H v - H u ≤ c

private theorem feas_shift {N : ℕ} (bound : Fin N → Fin N → Option Int) (H : Fin N → ℤ)
    (hH : Feas bound H) (c : ℤ) : Feas bound (fun v => H v + c) := by
  intro u v d hd
  have := hH u v d hd
  show H v + c - (H u + c) ≤ d
  omega

private theorem feas_inf {N : ℕ} {ι : Type} (bound : Fin N → Fin N → Option Int)
    (s : Finset ι) (hs : s.Nonempty) (G : ι → Fin N → ℤ) (hG : ∀ j ∈ s, Feas bound (G j)) :
    Feas bound (fun v => s.inf' hs (fun j => G j v)) := by
  intro u v d hd
  obtain ⟨j0, hj0, he⟩ := Finset.exists_mem_eq_inf' hs (fun j => G j u)
  have h1 : s.inf' hs (fun j => G j v) ≤ G j0 v := Finset.inf'_le (fun j => G j v) hj0
  have h2 := hG j0 hj0 u v d hd
  show s.inf' hs (fun j => G j v) - s.inf' hs (fun j => G j u) ≤ d
  rw [he]
  linarith

private theorem feas_sup {N : ℕ} {ι : Type} (bound : Fin N → Fin N → Option Int)
    (s : Finset ι) (hs : s.Nonempty) (G : ι → Fin N → ℤ) (hG : ∀ j ∈ s, Feas bound (G j)) :
    Feas bound (fun v => s.sup' hs (fun j => G j v)) := by
  intro u v d hd
  obtain ⟨j0, hj0, he⟩ := Finset.exists_mem_eq_sup' hs (fun j => G j v)
  have h1 : G j0 u ≤ s.sup' hs (fun j => G j u) := Finset.le_sup' (fun j => G j u) hj0
  have h2 := hG j0 hj0 u v d hd
  show s.sup' hs (fun j => G j v) - s.sup' hs (fun j => G j u) ≤ d
  rw [he]
  linarith

private theorem lattice {N n : ℕ} (hn : 0 < n) (bound : Fin N → Fin N → Option Int)
    (a : Fin n → Fin N) (g : Fin n → ℤ)
    (h : ∀ i j : Fin n, ∃ H : Fin N → ℤ, Feas bound H ∧ H (a j) - H (a i) ≤ g j - g i) :
    ∃ H : Fin N → ℤ, Feas bound H ∧ ∀ j, H (a j) = g j := by
  choose G hG1 hG2 using h
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨G', hG', e1, e2⟩ : ∃ G' : Fin n → Fin n → Fin N → ℤ,
      (∀ i j, Feas bound (G' i j)) ∧ (∀ i j, G' i j (a i) = g i) ∧
      (∀ i j, G' i j (a j) ≤ g j) := by
    refine ⟨fun i j v => G i j v + (g i - G i j (a i)),
      fun i j => feas_shift bound _ (hG1 i j) _, ?_, ?_⟩
    · intro i j
      show G i j (a i) + (g i - G i j (a i)) = g i
      omega
    · intro i j
      have := hG2 i j
      show G i j (a j) + (g i - G i j (a i)) ≤ g j
      omega
  obtain ⟨K, hK, k1, k2⟩ : ∃ K : Fin n → Fin N → ℤ,
      (∀ i, Feas bound (K i)) ∧ (∀ i, K i (a i) = g i) ∧ (∀ i j, K i (a j) ≤ g j) := by
    refine ⟨fun i v => Finset.univ.inf' hne (fun j => G' i j v),
      fun i => feas_inf bound _ hne _ (fun j _ => hG' i j), ?_, ?_⟩
    · intro i
      apply le_antisymm
      · exact (Finset.inf'_le (fun j => G' i j (a i)) (Finset.mem_univ i)).trans
          (le_of_eq (e1 i i))
      · apply Finset.le_inf'
        intro j _
        exact le_of_eq (e1 i j).symm
    · intro i j
      exact (Finset.inf'_le (fun j' => G' i j' (a j)) (Finset.mem_univ j)).trans (e2 i j)
  refine ⟨fun v => Finset.univ.sup' hne (fun i => K i v),
    feas_sup bound _ hne _ (fun i _ => hK i), ?_⟩
  intro j
  apply le_antisymm
  · apply Finset.sup'_le
    intro i _
    exact k2 i j
  · exact (le_of_eq (k1 j).symm).trans
      (Finset.le_sup' (fun i => K i (a j)) (Finset.mem_univ j))

private theorem raise {N : ℕ} (bound : Fin N → Fin N → Option Int) (H0 : Fin N → ℤ)
    (h0 : Feas bound H0) (χ : Fin N → ℤ) (h01 : ∀ v, χ v = 0 ∨ χ v = 1)
    (hc : ∀ u v c, bound u v = some c → H0 v - H0 u = c → χ v = 1 → χ u = 1) :
    Feas bound (fun v => H0 v + χ v) := by
  intro u v c hb
  have h1 := h0 u v c hb
  have h2 := hc u v c hb
  show H0 v + χ v - (H0 u + χ u) ≤ c
  by_cases ht : H0 v - H0 u = c
  · have h3 := h2 ht
    rcases h01 u with hu | hu <;> rcases h01 v with hv | hv <;> first | omega | (have := h3 hv; omega)
  · rcases h01 u with hu | hu <;> rcases h01 v with hv | hv <;> omega

private def Tight {N : ℕ} (bound : Fin N → Fin N → Option Int) (H0 : Fin N → ℤ)
    (u v : Fin N) : Prop :=
  ∃ c, bound u v = some c ∧ H0 v - H0 u = c

private theorem tight_path {N : ℕ} (bound : Fin N → Fin N → Option Int) (H0 H : Fin N → ℤ)
    (hH : Feas bound H) {u w : Fin N}
    (h : Relation.ReflTransGen (Tight bound H0) u w) : H w - H u ≤ H0 w - H0 u := by
  induction h with
  | refl => omega
  | tail _ hbc ih =>
    obtain ⟨c, hc1, hc2⟩ := hbc
    have := hH _ _ c hc1
    omega

private theorem walk_sum {n N : ℕ} (src dst : Fin n → Fin N) (shift : Fin n → ℤ)
    (o : ℕ → Fin n) (κ : ℕ → ℤ) (H : Fin N → ℤ)
    (hκ : ∀ k, H (dst (o k)) - H (src (o (k + 1))) = κ k) (j : ℕ) :
    (∑ k ∈ Finset.range j, (shift (o k) + H (dst (o k)) - H (src (o k)))) =
      (∑ k ∈ Finset.range j, (shift (o k) + κ k)) + H (src (o j)) - H (src (o 0)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have := hκ j
    omega

private theorem cycle_exists {α : Type} [Finite α] [Nonempty α] (f : α → α) :
    ∃ (p : α) (m : ℕ), 0 < m ∧ f^[m] p = p ∧
      ∀ a b, a < m → b < m → f^[a] p = f^[b] p → a = b := by
  obtain ⟨i0⟩ := ‹Nonempty α›
  obtain ⟨a, b, hab, hne⟩ : ∃ a b : ℕ, f^[a] i0 = f^[b] i0 ∧ a ≠ b := by
    by_contra hc
    apply not_injective_infinite_finite (fun k : ℕ => f^[k] i0)
    intro a b hab
    by_contra hne
    exact hc ⟨a, b, hab, hne⟩
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm (Ne.symm hne) (by omega)
  have hper : Function.IsPeriodicPt f (b - a) (f^[a] i0) := by
    show f^[b - a] (f^[a] i0) = f^[a] i0
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, ← hab]
  refine ⟨f^[a] i0, Function.minimalPeriod f (f^[a] i0),
    hper.minimalPeriod_pos (by omega), Function.iterate_minimalPeriod, ?_⟩
  intro x y hx hy hxy
  exact Function.iterate_injOn_Iio_minimalPeriod (Set.mem_Iio.2 hx) (Set.mem_Iio.2 hy) hxy


private theorem next_exists {n N : ℕ} (bound : Fin N → Fin N → Option Int)
    (src dst : Fin n → Fin N) (shift : Fin n → ℤ)
    (X : Finset (Fin n → ℤ)) (T : ℤ) (hT : ∀ z ∈ X, (∑ i, z i) = T)
    (hX : ∀ z : Fin n → ℤ, z ∈ X ↔ ∃ H : Fin N → ℤ, Feas bound H ∧
      ∀ i, z i = shift i + H (dst i) - H (src i))
    (H0 : Fin N → ℤ) (h0 : Feas bound H0) (i : Fin n) :
    ∃ j, ∀ H, Feas bound H → H (dst i) - H (src j) = H0 (dst i) - H0 (src j) := by
  classical
  have key : ∀ χ : Fin N → ℤ, (∀ v, χ v = 0 ∨ χ v = 1) →
      (∀ u v c, bound u v = some c → H0 v - H0 u = c → χ v = 1 → χ u = 1) →
      (∑ k, χ (dst k)) = ∑ k, χ (src k) := by
    intro χ h01 hc
    have hf := raise bound H0 h0 χ h01 hc
    have m1 : (fun k => shift k + H0 (dst k) - H0 (src k)) ∈ X :=
      (hX _).2 ⟨H0, h0, fun _ => rfl⟩
    have m2 : (fun k => shift k + (H0 (dst k) + χ (dst k)) - (H0 (src k) + χ (src k))) ∈ X :=
      (hX _).2 ⟨_, hf, fun _ => rfl⟩
    have s1 : (∑ k, (shift k + H0 (dst k) - H0 (src k))) = T := hT _ m1
    have s2 : (∑ k, (shift k + (H0 (dst k) + χ (dst k)) - (H0 (src k) + χ (src k)))) = T :=
      hT _ m2
    have s3 : (∑ k, (shift k + (H0 (dst k) + χ (dst k)) - (H0 (src k) + χ (src k))))
        = (∑ k, (shift k + H0 (dst k) - H0 (src k))) + ((∑ k, χ (dst k)) - ∑ k, χ (src k)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring
    linarith
  obtain ⟨R, hR⟩ : ∃ R : Fin N → Fin N → Prop,
      ∀ u v, R u v ↔ Relation.ReflTransGen (Tight bound H0) u v := ⟨_, fun _ _ => Iff.rfl⟩
  have hhead : ∀ u v w c, bound u v = some c → H0 v - H0 u = c → R v w → R u w := by
    intro u v w c hb ht hvw
    rw [hR] at hvw ⊢
    exact Relation.ReflTransGen.head ⟨c, hb, ht⟩ hvw
  have htail : ∀ u v w c, bound u v = some c → H0 v - H0 u = c → R w u → R w v := by
    intro u v w c hb ht hwu
    rw [hR] at hwu ⊢
    exact Relation.ReflTransGen.tail hwu ⟨c, hb, ht⟩
  have hrefl : ∀ u, R u u := fun u => (hR u u).2 Relation.ReflTransGen.refl
  have k1 := key (fun v => if R v (dst i) then 1 else 0)
    (fun v => by
      show (if R v (dst i) then (1 : ℤ) else 0) = 0 ∨ (if R v (dst i) then (1 : ℤ) else 0) = 1
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl)
    (fun u v c hb ht hv => by
      have hv' : (if R v (dst i) then (1 : ℤ) else 0) = 1 := hv
      show (if R u (dst i) then (1 : ℤ) else 0) = 1
      have hRv : R v (dst i) := by
        by_contra hno
        rw [if_neg hno] at hv'
        omega
      rw [if_pos (hhead u v _ c hb ht hRv)])
  have k2 := key (fun v => if R v (dst i) ∧ ¬ R (dst i) v then 1 else 0)
    (fun v => by
      show (if R v (dst i) ∧ ¬ R (dst i) v then (1 : ℤ) else 0) = 0 ∨
        (if R v (dst i) ∧ ¬ R (dst i) v then (1 : ℤ) else 0) = 1
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl)
    (fun u v c hb ht hv => by
      have hv' : (if R v (dst i) ∧ ¬ R (dst i) v then (1 : ℤ) else 0) = 1 := hv
      show (if R u (dst i) ∧ ¬ R (dst i) u then (1 : ℤ) else 0) = 1
      have hRv : R v (dst i) ∧ ¬ R (dst i) v := by
        by_contra hno
        rw [if_neg hno] at hv'
        omega
      rw [if_pos ⟨hhead u v _ c hb ht hRv.1, fun hwu => hRv.2 (htail u v _ c hb ht hwu)⟩])
  by_contra hno
  have hsrc : ∀ j, ¬ (R (src j) (dst i) ∧ R (dst i) (src j)) := by
    intro j hj
    apply hno
    refine ⟨j, fun H hH => ?_⟩
    have a1 := tight_path bound H0 H hH ((hR _ _).1 hj.1)
    have a2 := tight_path bound H0 H hH ((hR _ _).1 hj.2)
    omega
  have e1 : (∑ k, (fun v => if R v (dst i) then (1 : ℤ) else 0) (src k))
      = ∑ k, (fun v => if R v (dst i) ∧ ¬ R (dst i) v then (1 : ℤ) else 0) (src k) := by
    apply Finset.sum_congr rfl
    intro k _
    show (if R (src k) (dst i) then (1 : ℤ) else 0)
      = (if R (src k) (dst i) ∧ ¬ R (dst i) (src k) then (1 : ℤ) else 0)
    have := hsrc k
    by_cases hA : R (src k) (dst i)
    · have hB : ¬ R (dst i) (src k) := fun hB => this ⟨hA, hB⟩
      rw [if_pos hA, if_pos ⟨hA, hB⟩]
    · rw [if_neg hA, if_neg (fun h => hA h.1)]
  have e2 : (∑ k, (fun v => if R v (dst i) ∧ ¬ R (dst i) v then (1 : ℤ) else 0) (dst k))
      < ∑ k, (fun v => if R v (dst i) then (1 : ℤ) else 0) (dst k) := by
    apply Finset.sum_lt_sum
    · intro k _
      show (if R (dst k) (dst i) ∧ ¬ R (dst i) (dst k) then (1 : ℤ) else 0)
        ≤ (if R (dst k) (dst i) then (1 : ℤ) else 0)
      by_cases hA : R (dst k) (dst i)
      · rw [if_pos hA]
        split_ifs <;> omega
      · rw [if_neg hA, if_neg (fun h => hA h.1)]
    · refine ⟨i, Finset.mem_univ _, ?_⟩
      show (if R (dst i) (dst i) ∧ ¬ R (dst i) (dst i) then (1 : ℤ) else 0)
        < (if R (dst i) (dst i) then (1 : ℤ) else 0)
      rw [if_pos (hrefl _), if_neg (fun h => h.2 (hrefl _))]
      omega
  linarith

private theorem forward {n : ℕ} (hn : 2 ≤ n) (X : Finset (Fin n → ℤ)) (T : ℤ)
    (hXne : X.Nonempty) (hT : ∀ z ∈ X, (∑ i, z i) = T)
    (hS : ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
      ∃ x ∈ X, ∃ y ∈ X, (∑ i ∈ S, x i) ≠ ∑ i ∈ S, y i)
    {N : ℕ} (bound : Fin N → Fin N → Option Int) (src dst : Fin n → Fin N)
    (shift : Fin n → ℤ)
    (hX : ∀ z : Fin n → ℤ, z ∈ X ↔ ∃ H : Fin N → ℤ, Feas bound H ∧
      ∀ i, z i = shift i + H (dst i) - H (src i)) :
    ∃ order : Fin n ≃ Fin n, ∀ z : Fin n → ℤ, z ∈ X ↔ (∑ i, z i) = T ∧
      ∀ i j : Fin n, ∃ x ∈ X, ∃ y ∈ X,
        pref order x j - pref order x i ≤ pref order z j - pref order z i ∧
        pref order z j - pref order z i ≤ pref order y j - pref order y i := by
  obtain ⟨z0, hz0⟩ := hXne
  obtain ⟨H0, h0, hz0e⟩ := (hX z0).1 hz0
  have hnext := next_exists bound src dst shift X T hT hX H0 h0
  choose f hf using hnext
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨p, m, hm, hper, hinj⟩ := cycle_exists f
  obtain ⟨o, hos, hom, hoinj⟩ : ∃ o : ℕ → Fin n, (∀ k, o (k + 1) = f (o k)) ∧ o m = o 0 ∧
      ∀ a b, a < m → b < m → o a = o b → a = b :=
    ⟨fun k => f^[k] p, fun k => Function.iterate_succ_apply' f k p, hper, hinj⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ → ℤ, ∀ H, Feas bound H → ∀ k,
      H (dst (o k)) - H (src (o (k + 1))) = κ k := by
    refine ⟨fun k => H0 (dst (o k)) - H0 (src (f (o k))), fun H hH k => ?_⟩
    show H (dst (o k)) - H (src (o (k + 1))) = H0 (dst (o k)) - H0 (src (f (o k)))
    rw [hos k]
    exact hf (o k) H hH
  obtain ⟨Sσ, hSσ⟩ : ∃ Sσ : ℕ → ℤ, ∀ j, Sσ j = ∑ k ∈ Finset.range j, (shift (o k) + κ k) :=
    ⟨_, fun _ => rfl⟩
  have W : ∀ x ∈ X, ∃ H : Fin N → ℤ, Feas bound H ∧
      (∀ i, x i = shift i + H (dst i) - H (src i)) ∧
      ∀ j, (∑ k ∈ Finset.range j, x (o k)) = Sσ j + H (src (o j)) - H (src (o 0)) := by
    intro x hx
    obtain ⟨H, hH, hxe⟩ := (hX x).1 hx
    refine ⟨H, hH, hxe, fun j => ?_⟩
    rw [hSσ, ← walk_sum src dst shift o κ H (hκ H hH) j]
    apply Finset.sum_congr rfl
    intro k _
    exact hxe (o k)
  have hSu : (Finset.range m).image o = Finset.univ := by
    by_contra hne
    obtain ⟨x, hx, y, hy, hxy⟩ := hS _
      ⟨o 0, Finset.mem_image.2 ⟨0, Finset.mem_range.2 hm, rfl⟩⟩ hne
    apply hxy
    have inj' : ∀ a ∈ Finset.range m, ∀ b ∈ Finset.range m, o a = o b → a = b :=
      fun a ha b hb h => hoinj a b (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) h
    rw [Finset.sum_image inj', Finset.sum_image inj']
    obtain ⟨H, _, _, e1⟩ := W x hx
    obtain ⟨H', _, _, e2⟩ := W y hy
    rw [e1 m, e2 m, hom]
    ring
  have hmn : m = n := by
    have c1 : ((Finset.range m).image o).card = m := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro a ha b hb h
      exact hoinj a b (Finset.mem_range.1 (Finset.mem_coe.1 ha))
        (Finset.mem_range.1 (Finset.mem_coe.1 hb)) h
    rw [hSu, Finset.card_univ, Fintype.card_fin] at c1
    exact c1.symm
  subst hmn
  have hsurj : ∀ i : Fin m, ∃ k, k < m ∧ o k = i := by
    intro i
    have : i ∈ (Finset.range m).image o := by rw [hSu]; exact Finset.mem_univ _
    obtain ⟨k, hk, hki⟩ := Finset.mem_image.1 this
    exact ⟨k, Finset.mem_range.1 hk, hki⟩
  obtain ⟨order, hord⟩ : ∃ order : Fin m ≃ Fin m, ∀ t : Fin m, order t = o t.val := by
    refine ⟨Equiv.ofBijective (fun t : Fin m => o t.val) ⟨?_, ?_⟩, fun t => rfl⟩
    · intro s t hst
      exact Fin.ext (hoinj s.val t.val s.isLt t.isLt hst)
    · intro i
      obtain ⟨k, hk, hki⟩ := hsurj i
      exact ⟨⟨k, hk⟩, hki⟩
  have hpref : ∀ (z : Fin m → ℤ) (j : Fin m),
      pref order z j = ∑ k ∈ Finset.range j.val, z (o k) := by
    intro z j
    exact pref_eq order z (fun k => z (o k)) (fun t => by rw [hord]) j
  have htot : ∀ z : Fin m → ℤ, (∑ i, z i) = ∑ k ∈ Finset.range m, z (o k) := by
    intro z
    rw [← Equiv.sum_comp order z, ← Fin.sum_univ_eq_sum_range (fun k => z (o k)) m]
    apply Finset.sum_congr rfl
    intro t _
    rw [hord]
  have hST : Sσ m = T := by
    obtain ⟨H, _, _, e⟩ := W z0 hz0
    have := e m
    rw [← htot, hT z0 hz0, hom] at this
    linarith
  have hS0 : Sσ 0 = 0 := by rw [hSσ]; simp
  refine ⟨order, fun z => ⟨fun hz => ⟨hT z hz, fun i j =>
    ⟨z, hz, z, hz, le_refl _, le_refl _⟩⟩, ?_⟩⟩
  rintro ⟨hzT, hread⟩
  have hlat := lattice (by omega : 0 < m) bound (fun j : Fin m => src (o j.val))
    (fun j => pref order z j - Sσ j.val) (by
      intro i j
      obtain ⟨x, hx, _, _, hle, _⟩ := hread i j
      obtain ⟨H, hH, _, e⟩ := W x hx
      refine ⟨H, hH, ?_⟩
      rw [hpref x j, hpref x i, e, e] at hle
      show H (src (o j.val)) - H (src (o i.val))
        ≤ (pref order z j - Sσ j.val) - (pref order z i - Sσ i.val)
      linarith)
  obtain ⟨H, hH, hHg⟩ := hlat
  have hxX : (fun i => shift i + H (dst i) - H (src i)) ∈ X :=
    (hX _).2 ⟨H, hH, fun _ => rfl⟩
  rw [hX]
  refine ⟨H, hH, ?_⟩
  have hw := walk_sum src dst shift o κ H (hκ H hH)
  have hP : ∀ j, j ≤ m → (∑ k ∈ Finset.range j, (shift (o k) + H (dst (o k)) - H (src (o k))))
      = ∑ k ∈ Finset.range j, z (o k) := by
    intro j hj
    rcases Nat.lt_or_ge j m with hlt | hge
    · rw [hw j, ← hSσ]
      have a1 : H (src (o j)) = pref order z ⟨j, hlt⟩ - Sσ j := hHg ⟨j, hlt⟩
      have a0 : H (src (o 0)) = pref order z ⟨0, by omega⟩ - Sσ 0 := hHg ⟨0, by omega⟩
      rw [hpref] at a1 a0
      simp only [Finset.range_zero, Finset.sum_empty] at a0
      rw [hS0] at a0
      linarith
    · have hjm : j = m := by omega
      subst hjm
      have := hT _ hxX
      rw [htot] at this
      rw [← htot z, hzT]
      exact this
  intro i
  obtain ⟨k, hk, rfl⟩ := hsurj i
  have a1 := hP (k + 1) (by omega)
  have a2 := hP k (by omega)
  rw [Finset.sum_range_succ, Finset.sum_range_succ] at a1
  linarith


private theorem backward {n : ℕ} (hn : 2 ≤ n) (X : Finset (Fin n → ℤ)) (T : ℤ)
    (hXne : X.Nonempty) (order : Fin n ≃ Fin n)
    (hX : ∀ z : Fin n → ℤ, z ∈ X ↔ (∑ i, z i) = T ∧
      ∀ i j : Fin n, ∃ x ∈ X, ∃ y ∈ X,
        pref order x j - pref order x i ≤ pref order z j - pref order z i ∧
        pref order z j - pref order z i ≤ pref order y j - pref order y i) :
    ∃ (N : ℕ) (bound : Fin N → Fin N → Option Int) (src dst : Fin n → Fin N)
      (shift : Fin n → ℤ), ∀ z : Fin n → ℤ, z ∈ X ↔ ∃ H : Fin N → ℤ,
        (∀ u v c, bound u v = some c → H v - H u ≤ c) ∧
        ∀ i, z i = shift i + H (dst i) - H (src i) := by
  have hn0 : 0 < n := by omega
  obtain ⟨o, ho⟩ : ∃ o : ℕ → Fin n, ∀ t : Fin n, o t.val = order t :=
    ⟨fun k => order ⟨k % n, Nat.mod_lt _ hn0⟩, fun t => by
      show order ⟨t.val % n, _⟩ = order t
      congr 1
      exact Fin.ext (Nat.mod_eq_of_lt t.isLt)⟩
  have hpref : ∀ (z : Fin n → ℤ) (j : Fin n),
      pref order z j = ∑ k ∈ Finset.range j.val, z (o k) :=
    fun z j => pref_eq order z (fun k => z (o k)) (fun t => by rw [ho]) j
  have htot : ∀ z : Fin n → ℤ, (∑ i, z i) = ∑ k ∈ Finset.range n, z (o k) := by
    intro z
    rw [← Equiv.sum_comp order z, ← Fin.sum_univ_eq_sum_range (fun k => z (o k)) n]
    apply Finset.sum_congr rfl
    intro t _
    rw [ho]
  refine ⟨n, fun u v => some (X.sup' hXne (fun x => pref order x v - pref order x u)),
    fun i => order.symm i, fun i => ⟨((order.symm i).val + 1) % n, Nat.mod_lt _ hn0⟩,
    fun i => if (order.symm i).val + 1 = n then T else 0, fun z => ⟨?_, ?_⟩⟩
  · intro hz
    have hzT := ((hX z).1 hz).1
    refine ⟨fun t => pref order z t, ?_, ?_⟩
    · intro u v c hc
      have hc' : X.sup' hXne (fun x => pref order x v - pref order x u) = c :=
        Option.some.inj hc
      rw [← hc']
      exact Finset.le_sup' (fun x => pref order x v - pref order x u) hz
    · intro i
      obtain ⟨t, rfl⟩ := order.surjective i
      have htt := htot z
      rw [hzT] at htt
      have hs : order.symm (order t) = t := order.symm_apply_apply t
      show z (order t) = (if (order.symm (order t)).val + 1 = n then T else 0)
        + pref order z ⟨((order.symm (order t)).val + 1) % n, Nat.mod_lt _ hn0⟩
        - pref order z (order.symm (order t))
      rw [hpref, hpref]
      show z (order t) = (if (order.symm (order t)).val + 1 = n then T else 0)
        + (∑ k ∈ Finset.range (((order.symm (order t)).val + 1) % n), z (o k))
        - ∑ k ∈ Finset.range (order.symm (order t)).val, z (o k)
      rw [hs]
      by_cases hl : t.val + 1 = n
      · have e : (∑ k ∈ Finset.range (t.val + 1), z (o k)) = T := by
          rw [hl]
          exact htt.symm
        rw [Finset.sum_range_succ, ho] at e
        have hmod : (t.val + 1) % n = 0 := by
          rw [hl]
          exact Nat.mod_self n
        rw [if_pos hl, hmod, Finset.sum_range_zero]
        linarith
      · have hmod : (t.val + 1) % n = t.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [if_neg hl, hmod, Finset.sum_range_succ, ho]
        ring
  · rintro ⟨H, hH, hz⟩
    obtain ⟨A, hA1, hA2⟩ : ∃ A : ℕ → ℤ, (∀ t : Fin n, A t.val = H t) ∧
        ∀ k, A k = H ⟨k % n, Nat.mod_lt _ hn0⟩ :=
      ⟨fun k => H ⟨k % n, Nat.mod_lt _ hn0⟩, fun t => by
        show H ⟨t.val % n, _⟩ = H t
        congr 1
        exact Fin.ext (Nat.mod_eq_of_lt t.isLt), fun _ => rfl⟩
    have hstep : ∀ k (hk : k < n),
        z (o k) = (if k + 1 = n then T else 0) + A (k + 1) - A k := by
      intro k hk
      have h3 := hz (order ⟨k, hk⟩)
      have hs : order.symm (order ⟨k, hk⟩) = ⟨k, hk⟩ := order.symm_apply_apply _
      have e : o k = order ⟨k, hk⟩ := ho ⟨k, hk⟩
      have h1 : A (k + 1) = H ⟨(k + 1) % n, Nat.mod_lt _ hn0⟩ := hA2 (k + 1)
      have h2 : A k = H ⟨k, hk⟩ := hA1 ⟨k, hk⟩
      rw [e, h1, h2, h3]
      show (if (order.symm (order ⟨k, hk⟩)).val + 1 = n then T else 0)
        + H ⟨((order.symm (order ⟨k, hk⟩)).val + 1) % n, Nat.mod_lt _ hn0⟩
        - H (order.symm (order ⟨k, hk⟩)) = _
      rw [hs]
    have hsumj : ∀ j, j ≤ n →
        (∑ k ∈ Finset.range j, z (o k)) = (if j = n then T else 0) + A j - A 0 := by
      intro j
      induction j with
      | zero =>
        intro _
        rw [Finset.sum_range_zero, if_neg (by omega)]
        ring
      | succ j ih =>
        intro hj
        rw [Finset.sum_range_succ, ih (by omega), hstep j (by omega),
          if_neg (by omega : ¬ j = n)]
        ring
    have hAn : A n = A 0 := by
      rw [hA2 n, hA2 0]
      congr 1
      exact Fin.ext (by simp)
    have hpz : ∀ j : Fin n, pref order z j = H j - A 0 := by
      intro j
      rw [hpref, hsumj j.val (by omega), if_neg (by omega), hA1]
      ring
    rw [hX]
    refine ⟨?_, ?_⟩
    · rw [htot, hsumj n le_rfl, if_pos rfl, hAn]
      ring
    · intro i j
      obtain ⟨y, hy, hye⟩ :=
        Finset.exists_mem_eq_sup' hXne (fun x => pref order x j - pref order x i)
      obtain ⟨x, hx, hxe⟩ :=
        Finset.exists_mem_eq_sup' hXne (fun x => pref order x i - pref order x j)
      have b1 : H j - H i ≤ pref order y j - pref order y i := by
        have := hH i j _ rfl
        rw [hye] at this
        exact this
      have b2 : H i - H j ≤ pref order x i - pref order x j := by
        have := hH j i _ rfl
        rw [hxe] at this
        exact this
      refine ⟨x, hx, y, hy, ?_, ?_⟩
      · rw [hpz, hpz]
        linarith
      · rw [hpz, hpz]
        linarith

end PEqualNP.Outside.L_lib_2323

theorem PEqualNP.Outside.L_lib_2323 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ n : Nat, 2 ≤ n →
    let F := Fin n
    let V := F → Int
    ∀ (X : Finset V) (T : Int), X.Nonempty →
      (∀ z ∈ X, (∑ i, z i) = T) →
      (∀ S : Finset F, S.Nonempty → S ≠ Finset.univ →
        ∃ x ∈ X, ∃ y ∈ X, (∑ i ∈ S, x i) ≠ ∑ i ∈ S, y i) →
      ((∃ (N : Nat) (bound : Fin N → Fin N → Option Int)
        (src dst : F → Fin N) (shift : F → Int), ∀ z : V,
        z ∈ X ↔ ∃ H : Fin N → Int,
          (∀ u v c, bound u v = some c → H v - H u ≤ c) ∧
          ∀ i, z i = shift i + H (dst i) - H (src i)) ↔
      ∃ order : F ≃ F,
        let pref := fun (z : V) (i : F) => ∑ t : F, if t < i then z (order t) else 0
        let read := fun (z : V) (i j : F) => pref z j - pref z i
        ∀ z : V, z ∈ X ↔ (∑ i, z i) = T ∧
          ∀ i j, ∃ x ∈ X, ∃ y ∈ X, read x i j ≤ read z i j ∧ read z i j ≤ read y i j)) := by
  intro n hn F V X T hne hT hS
  constructor
  · rintro ⟨N, bound, src, dst, shift, hX⟩
    exact PEqualNP.Outside.L_lib_2323.forward hn X T hne hT hS bound src dst shift hX
  · rintro ⟨order, hX⟩
    exact PEqualNP.Outside.L_lib_2323.backward hn X T hne order hX
