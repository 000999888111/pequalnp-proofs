import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1791

private theorem least_bound (N : ℕ) (p : ℕ → Prop) :
    ∃ b : Fin (N+1), (∀ c, c ≤ N → p c → b.val ≤ c) ∧ (p b.val ∨ b.val = N) ∧
      ((∃ c, c ≤ N ∧ p c) → p b.val) := by
  classical
  by_cases h : ∃ c, c ≤ N ∧ p c
  · have hs := Nat.find_spec h
    refine ⟨⟨Nat.find h, Nat.lt_succ_of_le hs.1⟩, ?_, Or.inl hs.2, fun _ => hs.2⟩
    intro c hc hp
    exact Nat.find_min' h ⟨hc, hp⟩
  · refine ⟨⟨N, Nat.lt_succ_self N⟩, ?_, Or.inr rfl, fun h' => absurd h' h⟩
    intro c hc hp
    exact absurd ⟨c, hc, hp⟩ h

private theorem csucc (K : Finset ℕ) (b : ℕ) :
    (K.filter (fun y => y < b+1)).card =
      (K.filter (fun y => y < b)).card + (if b ∈ K then 1 else 0) := by
  by_cases hb : b ∈ K
  · have e : K.filter (fun y => y < b+1) = insert b (K.filter (fun y => y < b)) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hy : y = b
        · exact Or.inl hy
        · exact Or.inr ⟨h1, by omega⟩
      · rintro (h | ⟨h1, h2⟩)
        · subst h
          exact ⟨hb, Nat.lt_succ_self _⟩
        · exact ⟨h1, by omega⟩
    rw [e, Finset.card_insert_of_notMem (by simp), if_pos hb]
  · have e : K.filter (fun y => y < b+1) = K.filter (fun y => y < b) := by
      ext y
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        have : y ≠ b := by
          rintro rfl
          exact hb h1
        exact ⟨h1, by omega⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by omega⟩
    rw [e, if_neg hb, Nat.add_zero]

private theorem compress (K : Finset ℕ) :
    ∃ φ : ℕ → ℕ, (∀ t, φ t ≤ φ (t+1) ∧ φ (t+1) ≤ φ t + 1) ∧
      (∀ t, φ t % 3 = t % 3 ∨ φ t % 3 = 0) ∧
      (∀ t, t / 3 ∈ K → φ t % 3 = t % 3) ∧
      (∀ t, φ t ≤ 3 * K.card) := by
  refine ⟨fun t => 3 * (K.filter (fun y => y < t/3)).card + (if t/3 ∈ K then t % 3 else 0),
    ?_, ?_, ?_, ?_⟩
  · intro t
    show 3 * (K.filter (fun y => y < t/3)).card + (if t/3 ∈ K then t % 3 else 0) ≤
        3 * (K.filter (fun y => y < (t+1)/3)).card + (if (t+1)/3 ∈ K then (t+1) % 3 else 0) ∧
      3 * (K.filter (fun y => y < (t+1)/3)).card + (if (t+1)/3 ∈ K then (t+1) % 3 else 0) ≤
        3 * (K.filter (fun y => y < t/3)).card + (if t/3 ∈ K then t % 3 else 0) + 1
    rcases Nat.lt_or_ge (t % 3) 2 with h | h
    · have e1 : (t+1)/3 = t/3 := by omega
      have e2 : (t+1)%3 = t%3+1 := by omega
      rw [e1, e2]
      split_ifs <;> omega
    · have e1 : (t+1)/3 = t/3+1 := by omega
      have e2 : (t+1)%3 = 0 := by omega
      rw [e1, e2, csucc]
      split_ifs <;> omega
  · intro t
    show (3 * (K.filter (fun y => y < t/3)).card + (if t/3 ∈ K then t % 3 else 0)) % 3 = t % 3 ∨
      (3 * (K.filter (fun y => y < t/3)).card + (if t/3 ∈ K then t % 3 else 0)) % 3 = 0
    split_ifs
    · left
      omega
    · right
      omega
  · intro t ht
    show (3 * (K.filter (fun y => y < t/3)).card + (if t/3 ∈ K then t % 3 else 0)) % 3 = t % 3
    rw [if_pos ht]
    omega
  · intro t
    show 3 * (K.filter (fun y => y < t/3)).card + (if t/3 ∈ K then t % 3 else 0) ≤ 3 * K.card
    have h1 : (K.filter (fun y => y < t/3)).card ≤ K.card := Finset.card_filter_le _ _
    have h2 : (K.filter (fun y => y < t/3+1)).card ≤ K.card := Finset.card_filter_le _ _
    rw [csucc] at h2
    split_ifs with h
    · rw [if_pos h] at h2
      omega
    · omega

private theorem terminal {V : Type} (k : ℕ) (port : Fin k → V) (S : (V → ℕ) → Prop)
    (h0 : S (fun _ => 0))
    (hshift : ∀ ℓ, S ℓ → ∀ c, S (fun v => ℓ v + 3 * c))
    (hmin : ∀ ℓ ℓ', S ℓ → S ℓ' → S (fun v => min (ℓ v) (ℓ' v)))
    (hmax : ∀ ℓ ℓ', S ℓ → S ℓ' → S (fun v => max (ℓ v) (ℓ' v)))
    (hcomp : ∀ ℓ, S ℓ → ∀ φ : ℕ → ℕ, (∀ t, φ t ≤ φ (t+1) ∧ φ (t+1) ≤ φ t + 1) →
      (∀ t, φ t % 3 = t % 3 ∨ φ t % 3 = 0) → S (fun v => φ (ℓ v))) :
    ∃ bound : Fin k → Fin k → Fin 3 → Fin (3*k+4),
      ∀ T : Fin k → ℕ → Prop, (∀ i t t', t % 3 = t' % 3 → T i t → T i t') →
        ((∃ ℓ, S ℓ ∧ ∀ i, T i (ℓ (port i))) ↔
          ∃ x : Fin k → Fin (3*k+1), (∀ i, T i (x i).val) ∧
            ∀ i j, 3*((x i).val / 3) +
              (bound i j ⟨(x i).val % 3, Nat.mod_lt _ (Nat.zero_lt_succ 2)⟩).val ≤
              3*k + (x j).val) := by
  have hb : ∀ (i j : Fin k) (r : ℕ), ∃ b : Fin (3*k+4),
      (∀ c, c ≤ 3*k+3 → (∃ ℓ, S ℓ ∧ ℓ (port i) = 3*k + r ∧ ℓ (port j) ≤ c) → b.val ≤ c) ∧
      ((∃ ℓ, S ℓ ∧ ℓ (port i) = 3*k + r ∧ ℓ (port j) ≤ b.val) ∨ b.val = 3*k+3) ∧
      ((∃ c, c ≤ 3*k+3 ∧ ∃ ℓ, S ℓ ∧ ℓ (port i) = 3*k + r ∧ ℓ (port j) ≤ c) →
        ∃ ℓ, S ℓ ∧ ℓ (port i) = 3*k + r ∧ ℓ (port j) ≤ b.val) := by
    intro i j r
    exact least_bound (3*k+3) (fun c => ∃ ℓ, S ℓ ∧ ℓ (port i) = 3*k + r ∧ ℓ (port j) ≤ c)
  choose bound hb1 hb2 hb3 using hb
  refine ⟨fun i j r => bound i j r.val, ?_⟩
  intro T hT
  constructor
  · rintro ⟨ℓ, hℓ, hTℓ⟩
    obtain ⟨φ, hφ1, hφ2, hφ3, hφ4⟩ := compress
      ((Finset.univ.filter (fun i : Fin k => ℓ (port i) % 3 ≠ 0)).image
        (fun i => ℓ (port i) / 3))
    have hK : ((Finset.univ.filter (fun i : Fin k => ℓ (port i) % 3 ≠ 0)).image
        (fun i => ℓ (port i) / 3)).card ≤ k :=
      le_trans Finset.card_image_le (le_trans (Finset.card_filter_le _ _) (by simp))
    have hres : ∀ i, φ (ℓ (port i)) % 3 = ℓ (port i) % 3 := by
      intro i
      by_cases hi : ℓ (port i) % 3 = 0
      · rcases hφ2 (ℓ (port i)) with h | h <;> omega
      · exact hφ3 _ (Finset.mem_image.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩)
    have hS' := hcomp ℓ hℓ φ hφ1 hφ2
    have hle : ∀ t, φ t ≤ 3 * k := by
      intro t
      have := hφ4 t
      omega
    refine ⟨fun i => ⟨φ (ℓ (port i)), Nat.lt_succ_of_le (hle _)⟩,
      fun i => hT i _ _ (hres i).symm (hTℓ i), ?_⟩
    intro i j
    show 3 * (φ (ℓ (port i)) / 3) + (bound i j (φ (ℓ (port i)) % 3)).val ≤
      3 * k + φ (ℓ (port j))
    have hi4 := hle (ℓ (port i))
    by_cases hc : 3*k + φ (ℓ (port j)) - 3 * (φ (ℓ (port i)) / 3) ≤ 3*k+3
    · have := hb1 i j (φ (ℓ (port i)) % 3)
        (3*k + φ (ℓ (port j)) - 3 * (φ (ℓ (port i)) / 3)) hc
        ⟨fun v => φ (ℓ v) + 3 * (k - φ (ℓ (port i)) / 3), hshift _ hS' _,
          by
            show φ (ℓ (port i)) + 3 * (k - φ (ℓ (port i)) / 3) = 3*k + φ (ℓ (port i)) % 3
            omega,
          by
            show φ (ℓ (port j)) + 3 * (k - φ (ℓ (port i)) / 3) ≤
              3*k + φ (ℓ (port j)) - 3 * (φ (ℓ (port i)) / 3)
            omega⟩
      omega
    · have := (bound i j (φ (ℓ (port i)) % 3)).isLt
      omega
  · rintro ⟨x, hTx, hx⟩
    have hx' : ∀ i j, 3*((x i).val / 3) + (bound i j ((x i).val % 3)).val ≤
        3*k + (x j).val := hx
    have hconst : ∀ c, S (fun _ => 3 * c) := fun c => by
      simpa using hshift _ h0 c
    have hi : ∀ i : Fin k, ∃ ℓ, S ℓ ∧ ℓ (port i) = 3*k + (x i).val ∧
        ∀ j, ℓ (port j) ≤ 3*k + (x j).val := by
      intro i
      have hii := hx' i i
      obtain ⟨ℓ0, hℓ0, h0i, -⟩ : ∃ ℓ, S ℓ ∧ ℓ (port i) = 3*k + (x i).val % 3 ∧
          ℓ (port i) ≤ (bound i i ((x i).val % 3)).val := by
        rcases hb2 i i ((x i).val % 3) with h | h
        · exact h
        · omega
      have hij : ∀ j : Fin k, ∃ ℓ, S ℓ ∧ ℓ (port i) = 3*k + (x i).val ∧
          ℓ (port j) ≤ 3*k + (x j).val := by
        intro j
        obtain ⟨ℓ1, hℓ1, h1i, h1j⟩ := hb3 i j ((x i).val % 3)
          ⟨3*k+3, le_refl _, fun v => min (ℓ0 v) (3*(k+1)),
            hmin _ _ hℓ0 (hconst (k+1)),
            by
              show min (ℓ0 (port i)) (3*(k+1)) = 3*k + (x i).val % 3
              rw [h0i]
              omega,
            by
              show min (ℓ0 (port j)) (3*(k+1)) ≤ 3*k+3
              omega⟩
        have := hx' i j
        refine ⟨fun v => ℓ1 v + 3 * ((x i).val/3), hshift _ hℓ1 _, ?_, ?_⟩
        · show ℓ1 (port i) + 3 * ((x i).val/3) = 3*k + (x i).val
          omega
        · show ℓ1 (port j) + 3 * ((x i).val/3) ≤ 3*k + (x j).val
          omega
      have hfin : ∀ s : Finset (Fin k), ∃ ℓ, S ℓ ∧ ℓ (port i) = 3*k + (x i).val ∧
          ∀ j ∈ s, ℓ (port j) ≤ 3*k + (x j).val := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          obtain ⟨ℓ, h1, h2, -⟩ := hij i
          exact ⟨ℓ, h1, h2, by simp⟩
        | insert j s hj ih =>
          obtain ⟨ℓ, h1, h2, h3⟩ := ih
          obtain ⟨ℓ', h1', h2', h3'⟩ := hij j
          refine ⟨fun v => min (ℓ v) (ℓ' v), hmin _ _ h1 h1', ?_, ?_⟩
          · show min (ℓ (port i)) (ℓ' (port i)) = 3*k + (x i).val
            omega
          · intro j' hj'
            show min (ℓ (port j')) (ℓ' (port j')) ≤ 3*k + (x j').val
            rcases Finset.mem_insert.mp hj' with h | h
            · subst h
              omega
            · have := h3 j' h
              omega
      obtain ⟨ℓ, h1, h2, h3⟩ := hfin Finset.univ
      exact ⟨ℓ, h1, h2, fun j => h3 j (Finset.mem_univ j)⟩
    have hfin : ∀ s : Finset (Fin k), ∃ ℓ, S ℓ ∧ (∀ j, ℓ (port j) ≤ 3*k + (x j).val) ∧
        ∀ i ∈ s, ℓ (port i) = 3*k + (x i).val := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨fun _ => 0, h0, fun j => Nat.zero_le _, by simp⟩
      | insert i s hj ih =>
        obtain ⟨ℓ, h1, h2, h3⟩ := ih
        obtain ⟨ℓ', h1', h2', h3'⟩ := hi i
        refine ⟨fun v => max (ℓ v) (ℓ' v), hmax _ _ h1 h1', ?_, ?_⟩
        · intro j
          show max (ℓ (port j)) (ℓ' (port j)) ≤ 3*k + (x j).val
          have := h2 j
          have := h3' j
          omega
        · intro i' hi'
          show max (ℓ (port i')) (ℓ' (port i')) = 3*k + (x i').val
          rcases Finset.mem_insert.mp hi' with h | h
          · subst h
            have := h2 i'
            omega
          · have := h3 i' h
            have := h3' i'
            omega
    obtain ⟨ℓ, h1, -, h3⟩ := hfin Finset.univ
    refine ⟨ℓ, h1, fun i => ?_⟩
    rw [h3 i (Finset.mem_univ i)]
    exact hT i _ _ (by omega) (hTx i)

private def col (c : Fin 3) (t : ℕ) : Fin 3 :=
  ⟨(c.val + 2*t) % 3, Nat.mod_lt _ (Nat.zero_lt_succ 2)⟩

private theorem col_congr (c : Fin 3) {t t' : ℕ} (h : t % 3 = t' % 3) : col c t = col c t' := by
  apply Fin.ext
  show (c.val + 2*t) % 3 = (c.val + 2*t') % 3
  omega

private theorem col_zero (c : Fin 3) {t : ℕ} (h : t % 3 = 0) : col c t = c := by
  apply Fin.ext
  show (c.val + 2*t) % 3 = c.val
  have := c.isLt
  omega

private theorem edge_fact (c1 c2 t1 t2 : ℕ) (h1 : c1 < 3) (h2 : c2 < 3) (hne : c1 ≠ c2)
    (hup : (c1+1)%3 = c2 → t2 ≤ t1 ∧ t1 ≤ t2+1)
    (hdn : ¬ (c1+1)%3 = c2 → t1 ≤ t2 ∧ t2 ≤ t1+1) :
    (c1 + 2*t1) % 3 ≠ (c2 + 2*t2) % 3 ∧
    ((if ((c1 + 2*t1)%3 + 1) % 3 = (c2+2*t2)%3 then (1:ℤ) else -1) -
      (if (c1+1)%3 = c2 then (1:ℤ) else -1)) = 2 * ((t2:ℤ) - t1) := by
  by_cases h : (c1+1)%3 = c2
  · have := hup h
    refine ⟨by omega, ?_⟩
    rw [if_pos h]
    split_ifs <;> omega
  · have := hdn h
    have hc : c2 = (c1 + 2) % 3 := by omega
    rcases (by omega : t2 = t1 ∨ t2 = t1 + 1) with ht | ht
    · subst ht
      refine ⟨by omega, ?_⟩
      rw [if_neg h]
      split_ifs <;> omega
    · subst ht
      refine ⟨by omega, ?_⟩
      rw [if_neg h]
      split_ifs <;> omega

private theorem step_fact (p q : Fin 3) (hpq : p ≠ q) :
    ((if (p.val+1)%3 = q.val then (1:ℤ) else -1) = 1 ∨
      (if (p.val+1)%3 = q.val then (1:ℤ) else -1) = -1) ∧
    ((q.val:ℤ) - p.val - (if (p.val+1)%3 = q.val then (1:ℤ) else -1)) % 3 = 0 := by
  have hp := p.isLt
  have hq := q.isLt
  have hne : p.val ≠ q.val := fun h => hpq (Fin.ext h)
  split_ifs with h
  · exact ⟨Or.inl rfl, by omega⟩
  · exact ⟨Or.inr rfl, by omega⟩

private theorem shift_exists : ∀ p q : Fin 3, ∃ c : Fin 3, p.val = (q.val + 2 * c.val) % 3 := by
  decide

private theorem mono1 (φ : ℕ → ℕ) (hφ1 : ∀ t, φ t ≤ φ (t+1) ∧ φ (t+1) ≤ φ t + 1) (s t : ℕ)
    (h1 : s ≤ t) (h2 : t ≤ s + 1) : φ s ≤ φ t ∧ φ t ≤ φ s + 1 := by
  rcases (by omega : t = s ∨ t = s + 1) with rfl | rfl
  · exact ⟨le_refl _, Nat.le_succ _⟩
  · exact hφ1 s

private theorem I_add {n m : ℕ} (τ : Fin m → Fin (n+1)) (x : Fin (n+1)) (d1 d2 : Fin m → ℤ) :
    (∑ e : Fin m, if τ e = x then d1 e + d2 e else 0) =
      (∑ e : Fin m, if τ e = x then d1 e else 0) + ∑ e : Fin m, if τ e = x then d2 e else 0 := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> simp

private theorem I_sub {n m : ℕ} (τ : Fin m → Fin (n+1)) (x : Fin (n+1)) (d1 d2 : Fin m → ℤ) :
    (∑ e : Fin m, if τ e = x then d1 e - d2 e else 0) =
      (∑ e : Fin m, if τ e = x then d1 e else 0) - ∑ e : Fin m, if τ e = x then d2 e else 0 := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> simp

private theorem I_single {n m : ℕ} (τ : Fin m → Fin (n+1)) (x : Fin (n+1)) (e : Fin m) :
    (∑ e' : Fin m, if τ e' = x then (if e' = e then (1:ℤ) else 0) else 0) =
      if τ e = x then 1 else 0 := by
  rw [Finset.sum_eq_single e]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem sum_swap {n m : ℕ} (τ : Fin m → Fin (n+1)) (d : Fin m → ℤ) (h : Fin (n+1) → ℤ) :
    ∑ e : Fin m, d e * h (τ e) =
      ∑ v : Fin (n+1), (∑ e : Fin m, if τ e = v then d e else 0) * h v := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_eq_single (τ e)]
  · simp
  · intro v _ hv
    simp [Ne.symm hv]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem sound {n m : ℕ} (src dst : Fin m → Fin (n+1)) (a : Fin (n+1) → Fin 3)
    (ha : ∀ e, a (src e) ≠ a (dst e)) (ℓ : Fin (n+1) → ℕ)
    (hℓ : ∀ e, (((a (src e)).val+1) % 3 = (a (dst e)).val →
        ℓ (dst e) ≤ ℓ (src e) ∧ ℓ (src e) ≤ ℓ (dst e) + 1) ∧
       (¬ ((a (src e)).val+1) % 3 = (a (dst e)).val →
        ℓ (src e) ≤ ℓ (dst e) ∧ ℓ (dst e) ≤ ℓ (src e) + 1)) :
    (∀ e, col (a (src e)) (ℓ (src e)) ≠ col (a (dst e)) (ℓ (dst e))) ∧
    ∀ d : Fin m → ℤ, (∀ v : Fin (n+1), (∑ e : Fin m, if src e = v then d e else 0) =
        (∑ e : Fin m, if dst e = v then d e else 0)) →
      (∑ e : Fin m, d e * (if ((col (a (src e)) (ℓ (src e))).val+1) % 3 =
          (col (a (dst e)) (ℓ (dst e))).val then (1 : Int) else -1)) =
      ∑ e : Fin m, d e * (if ((a (src e)).val+1) % 3 = (a (dst e)).val then (1 : Int) else -1) := by
  have key := fun e => edge_fact (a (src e)).val (a (dst e)).val (ℓ (src e)) (ℓ (dst e))
    (a (src e)).isLt (a (dst e)).isLt (fun h => ha e (Fin.ext h)) (hℓ e).1 (hℓ e).2
  refine ⟨fun e h => (key e).1 (congrArg Fin.val h), ?_⟩
  intro d hd
  have h2 : ∀ e, d e * (if ((col (a (src e)) (ℓ (src e))).val+1) % 3 =
        (col (a (dst e)) (ℓ (dst e))).val then (1 : Int) else -1) =
      d e * (if ((a (src e)).val+1) % 3 = (a (dst e)).val then (1 : Int) else -1) +
        2 * (d e * (ℓ (dst e) : ℤ)) - 2 * (d e * (ℓ (src e) : ℤ)) := by
    intro e
    have e1 : (if ((col (a (src e)) (ℓ (src e))).val+1) % 3 =
          (col (a (dst e)) (ℓ (dst e))).val then (1 : Int) else -1) =
        (if ((a (src e)).val+1) % 3 = (a (dst e)).val then (1 : Int) else -1) +
          2 * ((ℓ (dst e):ℤ) - ℓ (src e)) := by
      have := (key e).2
      show (if (((a (src e)).val + 2 * ℓ (src e)) % 3 + 1) % 3 =
          ((a (dst e)).val + 2 * ℓ (dst e)) % 3 then (1 : Int) else -1) = _
      linarith
    rw [e1]
    ring
  rw [Finset.sum_congr rfl (fun e _ => h2 e), Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  have hs1 : ∑ e : Fin m, d e * (ℓ (dst e) : ℤ) =
      ∑ v : Fin (n+1), (∑ e : Fin m, if dst e = v then d e else 0) * (ℓ v : ℤ) :=
    sum_swap dst d (fun v => (ℓ v : ℤ))
  have hs2 : ∑ e : Fin m, d e * (ℓ (src e) : ℤ) =
      ∑ v : Fin (n+1), (∑ e : Fin m, if src e = v then d e else 0) * (ℓ v : ℤ) :=
    sum_swap src d (fun v => (ℓ v : ℤ))
  have hs3 : ∑ v : Fin (n+1), (∑ e : Fin m, if src e = v then d e else 0) * (ℓ v : ℤ) =
      ∑ v : Fin (n+1), (∑ e : Fin m, if dst e = v then d e else 0) * (ℓ v : ℤ) :=
    Finset.sum_congr rfl (fun v _ => by rw [hd v])
  linarith

private theorem complete {n m : ℕ} (src dst : Fin m → Fin (n+1)) (a f : Fin (n+1) → Fin 3)
    (hconn : ∀ v : Fin (n+1), Relation.ReflTransGen
      (fun u v : Fin (n+1) => ∃ e, (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)) 0 v)
    (ha : ∀ e, a (src e) ≠ a (dst e)) (hf : ∀ e, f (src e) ≠ f (dst e))
    (hcl : ∀ d : Fin m → ℤ, (∀ v : Fin (n+1), (∑ e : Fin m, if src e = v then d e else 0) =
        (∑ e : Fin m, if dst e = v then d e else 0)) →
      (∑ e : Fin m, d e * (if ((f (src e)).val+1) % 3 = (f (dst e)).val then (1 : Int) else -1)) =
      ∑ e : Fin m, d e * (if ((a (src e)).val+1) % 3 = (a (dst e)).val then (1 : Int) else -1)) :
    ∃ ℓ : Fin (n+1) → ℕ,
      (∀ e, (((a (src e)).val+1) % 3 = (a (dst e)).val →
        ℓ (dst e) ≤ ℓ (src e) ∧ ℓ (src e) ≤ ℓ (dst e) + 1) ∧
       (¬ ((a (src e)).val+1) % 3 = (a (dst e)).val →
        ℓ (src e) ≤ ℓ (dst e) ∧ ℓ (dst e) ≤ ℓ (src e) + 1)) ∧
      ∀ v, f v = col (a v) (ℓ v) := by
  have hcirc : ∀ d : Fin m → ℤ, (∀ v : Fin (n+1), (∑ e : Fin m, if src e = v then d e else 0) =
        (∑ e : Fin m, if dst e = v then d e else 0)) →
      ∑ e : Fin m, d e * ((if ((f (src e)).val+1) % 3 = (f (dst e)).val then (1 : Int) else -1) -
        (if ((a (src e)).val+1) % 3 = (a (dst e)).val then (1 : Int) else -1)) = 0 := by
    intro d hd
    have := hcl d hd
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith
  have hpath : ∀ v : Fin (n+1), ∃ d : Fin m → ℤ, ∀ x : Fin (n+1),
      (∑ e : Fin m, if dst e = x then d e else 0) - (∑ e : Fin m, if src e = x then d e else 0) =
        (if v = x then (1:ℤ) else 0) - (if (0 : Fin (n+1)) = x then (1:ℤ) else 0) := by
    intro v
    induction hconn v with
    | refl => exact ⟨fun _ => 0, fun x => by simp⟩
    | @tail b c _ hadj ih =>
      obtain ⟨d, hd⟩ := ih
      obtain ⟨e, he | he⟩ := hadj
      · refine ⟨fun e' => d e' + (if e' = e then 1 else 0), fun x => ?_⟩
        show (∑ e' : Fin m, if dst e' = x then d e' + (if e' = e then 1 else 0) else 0) -
          (∑ e' : Fin m, if src e' = x then d e' + (if e' = e then 1 else 0) else 0) = _
        rw [I_add, I_add, I_single, I_single, he.1, he.2]
        have := hd x
        linarith
      · refine ⟨fun e' => d e' - (if e' = e then 1 else 0), fun x => ?_⟩
        show (∑ e' : Fin m, if dst e' = x then d e' - (if e' = e then 1 else 0) else 0) -
          (∑ e' : Fin m, if src e' = x then d e' - (if e' = e then 1 else 0) else 0) = _
        rw [I_sub, I_sub, I_single, I_single, he.1, he.2]
        have := hd x
        linarith
  choose D hD using hpath
  have hL0 : ∑ e : Fin m, D 0 e *
      ((if ((f (src e)).val+1) % 3 = (f (dst e)).val then (1 : Int) else -1) -
        (if ((a (src e)).val+1) % 3 = (a (dst e)).val then (1 : Int) else -1)) = 0 :=
    hcirc (D 0) (fun v => by
      have := hD 0 v
      linarith)
  have hLe : ∀ e : Fin m,
      (∑ e' : Fin m, D (dst e) e' *
        ((if ((f (src e')).val+1) % 3 = (f (dst e')).val then (1 : Int) else -1) -
          (if ((a (src e')).val+1) % 3 = (a (dst e')).val then (1 : Int) else -1))) -
      (∑ e' : Fin m, D (src e) e' *
        ((if ((f (src e')).val+1) % 3 = (f (dst e')).val then (1 : Int) else -1) -
          (if ((a (src e')).val+1) % 3 = (a (dst e')).val then (1 : Int) else -1))) =
      (if ((f (src e)).val+1) % 3 = (f (dst e)).val then (1 : Int) else -1) -
        (if ((a (src e)).val+1) % 3 = (a (dst e)).val then (1 : Int) else -1) := by
    intro e
    have hc := hcirc (fun e' => D (dst e) e' - D (src e) e' - (if e' = e then 1 else 0))
      (fun v => by
        show (∑ e' : Fin m, if src e' = v then
            D (dst e) e' - D (src e) e' - (if e' = e then 1 else 0) else 0) =
          (∑ e' : Fin m, if dst e' = v then
            D (dst e) e' - D (src e) e' - (if e' = e then 1 else 0) else 0)
        rw [I_sub, I_sub, I_sub, I_sub, I_single, I_single]
        have h1 := hD (dst e) v
        have h2 := hD (src e) v
        linarith)
    have hsingle : ∑ e' : Fin m, (if e' = e then (1:ℤ) else 0) *
        ((if ((f (src e')).val+1) % 3 = (f (dst e')).val then (1 : Int) else -1) -
          (if ((a (src e')).val+1) % 3 = (a (dst e')).val then (1 : Int) else -1)) =
        (if ((f (src e)).val+1) % 3 = (f (dst e)).val then (1 : Int) else -1) -
          (if ((a (src e)).val+1) % 3 = (a (dst e)).val then (1 : Int) else -1) := by
      rw [Finset.sum_eq_single e]
      · simp
      · intro b _ hb
        simp [hb]
      · intro h
        exact absurd (Finset.mem_univ _) h
    simp only [sub_mul, Finset.sum_sub_distrib] at hc
    rw [hsingle] at hc
    linarith
  obtain ⟨c0', hc0'⟩ := shift_exists (f 0) (a 0)
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℕ, (f 0).val = ((a 0).val + 2*c0) % 3 := ⟨c0'.val, hc0'⟩
  have hR : ∀ v : Fin (n+1), ∃ t : ℤ,
      (∑ e : Fin m, D v e *
        ((if ((f (src e)).val+1) % 3 = (f (dst e)).val then (1 : Int) else -1) -
          (if ((a (src e)).val+1) % 3 = (a (dst e)).val then (1 : Int) else -1))) + 2*(c0:ℤ) = 2*t ∧
      (((a v).val : ℤ) + 2*t - (f v).val) % 3 = 0 := by
    intro v
    induction hconn v with
    | refl => exact ⟨c0, by rw [hL0, zero_add], by omega⟩
    | @tail b c _ hadj ih =>
      obtain ⟨t, ht1, ht2⟩ := ih
      obtain ⟨e, he | he⟩ := hadj
      · have h1 := hLe e
        have hf' := step_fact _ _ (hf e)
        have ha' := step_fact _ _ (ha e)
        generalize (if ((f (src e)).val+1) % 3 = (f (dst e)).val then (1 : Int) else -1) = sf
          at h1 hf'
        generalize (if ((a (src e)).val+1) % 3 = (a (dst e)).val then (1 : Int) else -1) = sa
          at h1 ha'
        rw [he.1, he.2] at h1 hf' ha'
        refine ⟨t + (sf - sa)/2, ?_, ?_⟩ <;> omega
      · have h1 := hLe e
        have hf' := step_fact _ _ (hf e)
        have ha' := step_fact _ _ (ha e)
        generalize (if ((f (src e)).val+1) % 3 = (f (dst e)).val then (1 : Int) else -1) = sf
          at h1 hf'
        generalize (if ((a (src e)).val+1) % 3 = (a (dst e)).val then (1 : Int) else -1) = sa
          at h1 ha'
        rw [he.1, he.2] at h1 hf' ha'
        refine ⟨t - (sf - sa)/2, ?_, ?_⟩ <;> omega
  choose t ht1 ht2 using hR
  have hM : ∀ v, 0 ≤ t v + 3 * ((∑ v : Fin (n+1), (t v).natAbs : ℕ) : ℤ) := by
    intro v
    have h1 : (t v).natAbs ≤ ∑ v : Fin (n+1), (t v).natAbs :=
      Finset.single_le_sum (f := fun v => (t v).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ v)
    omega
  refine ⟨fun v => (t v + 3 * ((∑ v : Fin (n+1), (t v).natAbs : ℕ) : ℤ)).toNat, ?_, ?_⟩
  · intro e
    have h1 := hLe e
    have hf' := step_fact _ _ (hf e)
    have e1 := Int.toNat_of_nonneg (hM (src e))
    have e2 := Int.toNat_of_nonneg (hM (dst e))
    have h3 := ht1 (src e)
    have h4 := ht1 (dst e)
    generalize (if ((f (src e)).val+1) % 3 = (f (dst e)).val then (1 : Int) else -1) = sf
      at h1 hf'
    show (_ → (t (dst e) + 3 * ((∑ v : Fin (n+1), (t v).natAbs : ℕ) : ℤ)).toNat ≤
          (t (src e) + 3 * ((∑ v : Fin (n+1), (t v).natAbs : ℕ) : ℤ)).toNat ∧
        (t (src e) + 3 * ((∑ v : Fin (n+1), (t v).natAbs : ℕ) : ℤ)).toNat ≤
          (t (dst e) + 3 * ((∑ v : Fin (n+1), (t v).natAbs : ℕ) : ℤ)).toNat + 1) ∧
      (_ → (t (src e) + 3 * ((∑ v : Fin (n+1), (t v).natAbs : ℕ) : ℤ)).toNat ≤
          (t (dst e) + 3 * ((∑ v : Fin (n+1), (t v).natAbs : ℕ) : ℤ)).toNat ∧
        (t (dst e) + 3 * ((∑ v : Fin (n+1), (t v).natAbs : ℕ) : ℤ)).toNat ≤
          (t (src e) + 3 * ((∑ v : Fin (n+1), (t v).natAbs : ℕ) : ℤ)).toNat + 1)
    constructor
    · intro hup
      rw [if_pos hup] at h1
      omega
    · intro hup
      rw [if_neg hup] at h1
      omega
  · intro v
    apply Fin.ext
    show (f v).val = ((a v).val +
      2 * (t v + 3 * ((∑ v : Fin (n+1), (t v).natAbs : ℕ) : ℤ)).toNat) % 3
    have := ht2 v
    have e1 := Int.toNat_of_nonneg (hM v)
    have := (f v).isLt
    omega

private theorem core (n m k : ℕ) (src dst : Fin m → Fin (n+1)) (port : Fin k → Fin (n+1))
    (dV : ∀ u v : Fin (n+1), Decidable (u = v)) (dN : ∀ x y : ℕ, Decidable (x = y))
    (hconn : ∀ v : Fin (n+1), Relation.ReflTransGen
      (fun u v : Fin (n+1) => ∃ e, (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)) 0 v)
    (a : Fin (n+1) → Fin 3) (ha : ∀ e, a (src e) ≠ a (dst e))
    (A : Fin (n+1) → Fin 3 → Bool) (hA : ∀ v, A v (a v) = true) :
    ∃ bound : Fin k → Fin k → Fin 3 → Fin (3*k+4), ∀ Q : Fin k → Fin 3 → Bool,
      (∃ f : Fin (n+1) → Fin 3, (∀ e, f (src e) ≠ f (dst e)) ∧ (∀ v, A v (f v) = true) ∧
        (∀ d : Fin m → ℤ,
          (∀ v : Fin (n+1), (∑ e : Fin m, @ite ℤ (src e = v) (dV _ _) (d e) 0) =
            (∑ e : Fin m, @ite ℤ (dst e = v) (dV _ _) (d e) 0)) →
          (∑ e : Fin m, d e *
            @ite ℤ (((f (src e)).val+1) % 3 = (f (dst e)).val) (dN _ _) 1 (-1)) =
          ∑ e : Fin m, d e *
            @ite ℤ (((a (src e)).val+1) % 3 = (a (dst e)).val) (dN _ _) 1 (-1)) ∧
        ∀ i, Q i (f (port i)) = true) ↔
      ∃ x : Fin k → Fin (3*k+1),
        (∀ i, Q i ⟨((a (port i)).val + 2*(x i).val) % 3,
          Nat.mod_lt _ (Nat.zero_lt_succ 2)⟩ = true) ∧
        ∀ i j, 3*((x i).val / 3) +
          (bound i j ⟨(x i).val % 3, Nat.mod_lt _ (Nat.zero_lt_succ 2)⟩).val ≤
          3*k+(x j).val := by
  obtain rfl : dV = fun u v => instDecidableEqFin (n+1) u v := by
    funext u v
    exact Subsingleton.elim _ _
  obtain rfl : dN = fun x y => instDecidableEqNat x y := by
    funext x y
    exact Subsingleton.elim _ _
  obtain ⟨bound, hbound⟩ := terminal k port
    (fun ℓ => (∀ e, (((a (src e)).val+1) % 3 = (a (dst e)).val →
        ℓ (dst e) ≤ ℓ (src e) ∧ ℓ (src e) ≤ ℓ (dst e) + 1) ∧
       (¬ ((a (src e)).val+1) % 3 = (a (dst e)).val →
        ℓ (src e) ≤ ℓ (dst e) ∧ ℓ (dst e) ≤ ℓ (src e) + 1)) ∧
      ∀ v, A v (col (a v) (ℓ v)) = true)
    ⟨fun e => ⟨fun _ => ⟨le_refl _, Nat.le_succ _⟩, fun _ => ⟨le_refl _, Nat.le_succ _⟩⟩,
      fun v => by
        rw [col_zero (a v) (Nat.zero_mod 3)]
        exact hA v⟩
    (by
      rintro ℓ ⟨h1, h2⟩ c
      refine ⟨fun e => ?_, fun v => ?_⟩
      · have := h1 e
        show (_ → ℓ (dst e) + 3*c ≤ ℓ (src e) + 3*c ∧ ℓ (src e) + 3*c ≤ ℓ (dst e) + 3*c + 1) ∧
          (_ → ℓ (src e) + 3*c ≤ ℓ (dst e) + 3*c ∧ ℓ (dst e) + 3*c ≤ ℓ (src e) + 3*c + 1)
        omega
      · show A v (col (a v) (ℓ v + 3*c)) = true
        rw [col_congr (a v) (show (ℓ v + 3*c) % 3 = ℓ v % 3 by omega)]
        exact h2 v)
    (by
      rintro ℓ ℓ' ⟨h1, h2⟩ ⟨h1', h2'⟩
      refine ⟨fun e => ?_, fun v => ?_⟩
      · have := h1 e
        have := h1' e
        show (_ → min (ℓ (dst e)) (ℓ' (dst e)) ≤ min (ℓ (src e)) (ℓ' (src e)) ∧
            min (ℓ (src e)) (ℓ' (src e)) ≤ min (ℓ (dst e)) (ℓ' (dst e)) + 1) ∧
          (_ → min (ℓ (src e)) (ℓ' (src e)) ≤ min (ℓ (dst e)) (ℓ' (dst e)) ∧
            min (ℓ (dst e)) (ℓ' (dst e)) ≤ min (ℓ (src e)) (ℓ' (src e)) + 1)
        omega
      · show A v (col (a v) (min (ℓ v) (ℓ' v))) = true
        rcases min_choice (ℓ v) (ℓ' v) with h | h
        · rw [h]
          exact h2 v
        · rw [h]
          exact h2' v)
    (by
      rintro ℓ ℓ' ⟨h1, h2⟩ ⟨h1', h2'⟩
      refine ⟨fun e => ?_, fun v => ?_⟩
      · have := h1 e
        have := h1' e
        show (_ → max (ℓ (dst e)) (ℓ' (dst e)) ≤ max (ℓ (src e)) (ℓ' (src e)) ∧
            max (ℓ (src e)) (ℓ' (src e)) ≤ max (ℓ (dst e)) (ℓ' (dst e)) + 1) ∧
          (_ → max (ℓ (src e)) (ℓ' (src e)) ≤ max (ℓ (dst e)) (ℓ' (dst e)) ∧
            max (ℓ (dst e)) (ℓ' (dst e)) ≤ max (ℓ (src e)) (ℓ' (src e)) + 1)
        omega
      · show A v (col (a v) (max (ℓ v) (ℓ' v))) = true
        rcases max_choice (ℓ v) (ℓ' v) with h | h
        · rw [h]
          exact h2 v
        · rw [h]
          exact h2' v)
    (by
      rintro ℓ ⟨h1, h2⟩ φ hφ1 hφ2
      refine ⟨fun e => ⟨fun hu => ?_, fun hu => ?_⟩, fun v => ?_⟩
      · obtain ⟨x1, x2⟩ := (h1 e).1 hu
        exact mono1 φ hφ1 _ _ x1 x2
      · obtain ⟨x1, x2⟩ := (h1 e).2 hu
        exact mono1 φ hφ1 _ _ x1 x2
      · show A v (col (a v) (φ (ℓ v))) = true
        rcases hφ2 (ℓ v) with h | h
        · rw [col_congr (a v) h]
          exact h2 v
        · rw [col_zero (a v) h]
          exact hA v)
  refine ⟨bound, fun Q => ?_⟩
  refine Iff.trans ?_ (hbound (fun i t => Q i (col (a (port i)) t) = true)
    (fun i t t' h h' => by
      show Q i (col (a (port i)) t') = true
      rw [← col_congr (a (port i)) h]
      exact h'))
  constructor
  · rintro ⟨f, hf, hfA, hcl, hQ⟩
    obtain ⟨ℓ, hℓ, hfℓ⟩ := complete src dst a f hconn ha hf hcl
    refine ⟨ℓ, ⟨hℓ, fun v => ?_⟩, fun i => ?_⟩
    · rw [← hfℓ v]
      exact hfA v
    · show Q i (col (a (port i)) (ℓ (port i))) = true
      rw [← hfℓ]
      exact hQ i
  · rintro ⟨ℓ, ⟨hℓ, hℓA⟩, hQ⟩
    obtain ⟨hp, hcl⟩ := sound src dst a ha ℓ hℓ
    exact ⟨fun v => col (a v) (ℓ v), hp, hℓA, hcl, hQ⟩

end PEqualNP.Outside.L_lib_1791

theorem PEqualNP.Outside.L_lib_1791 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n m k : Nat) (src dst : Fin m → Fin (n+1)) (port : Fin k → Fin (n+1)),
  let V := Fin (n+1)
  let adj := fun u v : V => ∃ e, (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)
  let circ := fun (d : Fin m → Int) => ∀ v : V,
    (∑ e : Fin m, if src e = v then d e else 0) =
    (∑ e : Fin m, if dst e = v then d e else 0)
  let step := fun (f : V → Fin 3) (e : Fin m) =>
    if ((f (src e)).val+1) % 3 = (f (dst e)).val then (1 : Int) else -1
  let proper := fun (f : V → Fin 3) => ∀ e, f (src e) ≠ f (dst e)
  (∀ v : V, Relation.ReflTransGen adj 0 v) →
  ∀ (g : V → Fin 3), proper g → ∀ (A : V → Fin 3 → Bool),
  ∃ (live : Bool) (anchor : Fin k → Fin 3)
      (bound : Fin k → Fin k → Fin 3 → Fin (3*k+4)),
    ∀ Q : Fin k → Fin 3 → Bool,
      (∃ f : V → Fin 3, proper f ∧ (∀ v, A v (f v) = true) ∧
        (∀ d, circ d → (∑ e : Fin m, d e * step f e) = ∑ e : Fin m, d e * step g e) ∧
        ∀ i, Q i (f (port i)) = true) ↔
      live = true ∧ ∃ x : Fin k → Fin (3*k+1),
        (∀ i, Q i ⟨((anchor i).val + 2*(x i).val) % 3, Nat.mod_lt _ (Nat.zero_lt_succ 2)⟩ = true) ∧
        ∀ i j, 3*((x i).val / 3) +
          (bound i j ⟨(x i).val % 3, Nat.mod_lt _ (Nat.zero_lt_succ 2)⟩).val ≤
          3*k+(x j).val) := by
  intro n m k src dst port V adj circ step proper hconn g hg A
  by_cases hex : ∃ a : Fin (n+1) → Fin 3, proper a ∧ (∀ v, A v (a v) = true) ∧
      (∀ d, circ d → (∑ e : Fin m, d e * step a e) = ∑ e : Fin m, d e * step g e)
  · obtain ⟨a, ha, haA, hacl⟩ := hex
    obtain ⟨bound, hbound⟩ := PEqualNP.Outside.L_lib_1791.core n m k src dst port
      (fun u v => Classical.propDecidable (u = v)) (fun x y => Classical.propDecidable (x = y))
      hconn a ha A haA
    refine ⟨true, fun i => a (port i), bound, fun Q => ?_⟩
    constructor
    · rintro ⟨f, hf, hfA, hcl, hQ⟩
      exact ⟨rfl, (hbound Q).mp
        ⟨f, hf, hfA, fun d hd => (hcl d hd).trans (hacl d hd).symm, hQ⟩⟩
    · rintro ⟨-, hx⟩
      obtain ⟨f, hf, hfA, hcl, hQ⟩ := (hbound Q).mpr hx
      exact ⟨f, hf, hfA, fun d hd => (hcl d hd).trans (hacl d hd), hQ⟩
  · refine ⟨false, fun _ => ⟨0, Nat.zero_lt_succ 2⟩, fun _ _ _ => ⟨0, Nat.succ_pos _⟩, fun Q => ?_⟩
    constructor
    · rintro ⟨f, hf, hfA, hcl, hQ⟩
      exact absurd ⟨f, hf, hfA, hcl⟩ hex
    · rintro ⟨h, -⟩
      exact absurd h (by simp)
