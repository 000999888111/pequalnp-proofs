import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7385 : (∀ (n : ℕ) (adj : Fin n → Fin n → Prop),
  (∀ u v : Fin n, adj u v → adj v u) →
  (∀ u : Fin n, ¬ adj u u) →
  let inB : ℕ → Fin n → Prop := fun i u => u.1 < i ∧ ∃ v : Fin n, i ≤ v.1 ∧ adj u v
  let step : ℕ → ((Fin n → Fin 3) → Prop) → (Fin n → Fin 3) → Prop :=
    fun i prev f =>
      ∃ (g : Fin n → Fin 3) (c : Fin 3),
        prev g ∧
        (∀ u : Fin n, inB (i + 1) u → u.1 < i → f u = g u) ∧
        (∀ hi : i < n,
          (inB (i + 1) ⟨i, hi⟩ → f ⟨i, hi⟩ = c) ∧
          (∀ u : Fin n, u.1 < i → adj u ⟨i, hi⟩ → g u ≠ c))
  let DP : ℕ → (Fin n → Fin 3) → Prop :=
    Nat.rec (motive := fun _ => (Fin n → Fin 3) → Prop) (fun _ => True) step
  (∀ i : ℕ, i ≤ n → ∀ f₁ f₂ : Fin n → Fin 3,
    (∀ u : Fin n, inB i u → f₁ u = f₂ u) → (DP i f₁ ↔ DP i f₂)) ∧
  (∀ i : ℕ, i ≤ n → ∀ f : Fin n → Fin 3,
    DP i f ↔
      ∃ col : Fin n → Fin 3,
        (∀ u v : Fin n, u.1 < i → v.1 < i → adj u v → col u ≠ col v) ∧
        (∀ u : Fin n, inB i u → col u = f u)) ∧
  (∀ i : ℕ, i ≤ n → ∀ (σ : Equiv.Perm (Fin 3)) (f : Fin n → Fin 3),
    DP i f → DP i (fun u => σ (f u))) ∧
  ((∃ f : Fin n → Fin 3, DP n f) ↔
    (∃ col : Fin n → Fin 3, ∀ u v : Fin n, adj u v → col u ≠ col v))) := by
  intro n adj hsymm hirr inB step DP

  have hinB : ∀ (i : ℕ) (u : Fin n),
      inB i u ↔ (u.1 < i ∧ ∃ v : Fin n, i ≤ v.1 ∧ adj u v) :=
    fun _ _ => Iff.rfl
  have hDP0 : ∀ f : Fin n → Fin 3, DP 0 f := fun _ => trivial
  have hDPs : ∀ (i : ℕ) (f : Fin n → Fin 3), DP (i + 1) f ↔
      ∃ (g : Fin n → Fin 3) (c : Fin 3),
        DP i g ∧
        (∀ u : Fin n, inB (i + 1) u → u.1 < i → f u = g u) ∧
        (∀ hi : i < n,
          (inB (i + 1) ⟨i, hi⟩ → f ⟨i, hi⟩ = c) ∧
          (∀ u : Fin n, u.1 < i → adj u ⟨i, hi⟩ → g u ≠ c)) :=
    fun _ _ => Iff.rfl
  clear_value DP inB
  clear step

  have h2 : ∀ i : ℕ, i ≤ n → ∀ f : Fin n → Fin 3,
      DP i f ↔
        ∃ col : Fin n → Fin 3,
          (∀ u v : Fin n, u.1 < i → v.1 < i → adj u v → col u ≠ col v) ∧
          (∀ u : Fin n, inB i u → col u = f u) := by
    intro i
    induction i with
    | zero =>
      intro _ f

      have hb : ∀ u v : Fin n, u.1 < 0 → v.1 < 0 → adj u v → f u ≠ f v := by
        clear * -
        intro u v a a_1 a_2
        simp_all only [not_lt_zero]
      exact ⟨fun _ => ⟨f, hb, fun _ _ => rfl⟩, fun _ => hDP0 f⟩
    | succ i ih =>
      intro hle f
      have hi : i < n := Nat.lt_of_succ_le hle
      have ih' := ih (Nat.le_of_succ_le hle)

      have hd3 : ∀ u : Fin n, u.1 < i + 1 → u.1 < i ∨ u.1 = i :=
        fun _ h => Nat.lt_succ_iff_lt_or_eq.mp h
      have hlt1 : ∀ m : ℕ, m < i → m < i + 1 := fun _ h => Nat.lt_succ_of_lt h

      have hnb : ∀ u : Fin n, u.1 < i → adj u ⟨i, hi⟩ → inB i u := by
        clear * - hinB
        intro u a a_1
        simp_all only [true_and]
        (bound)

      have hmono : ∀ u : Fin n, inB (i + 1) u → u.1 < i → inB i u := by
        intro u h hu
        obtain ⟨_, v, hv, hadj⟩ := (hinB (i + 1) u).mp h
        exact (hinB i u).mpr ⟨hu, v, Nat.le_of_succ_le hv, hadj⟩

      have hinBlt : ∀ u : Fin n, inB (i + 1) u → u.1 < i + 1 := by
        clear * - hinB
        intro u a
        simp_all only [Order.lt_add_one_iff, Order.add_one_le_iff]
      constructor
      ·
        intro hDP
        obtain ⟨g, c, hDPg, hfg, hfc'⟩ := (hDPs i f).mp hDP
        obtain ⟨hfc, hgc⟩ := hfc' hi
        obtain ⟨col0, hcol0, hcol0g⟩ := (ih' g).mp hDPg

        have hcu0 : ∀ u : Fin n, u.1 < i →
            (if u.1 = i then c else col0 u) = col0 u := by
          clear * -
          intro u a
          simp_all only [ite_eq_right_iff]
          intro a_1
          subst a_1
          simp_all only [lt_self_iff_false]

        have hci0 : (if (⟨i, hi⟩ : Fin n).1 = i then c else col0 ⟨i, hi⟩) = c := by
          clear * -
          simp_all only [↓reduceIte]
        obtain ⟨col, hcu, hci⟩ : ∃ col : Fin n → Fin 3,
            (∀ u : Fin n, u.1 < i → col u = col0 u) ∧ col ⟨i, hi⟩ = c :=
          ⟨fun u => if u.1 = i then c else col0 u, hcu0, hci0⟩

        have hA : ∀ u v : Fin n, u.1 < i → v.1 < i → adj u v → col u ≠ col v := by
          clear * - hcu hcol0
          intro u v a a_1 a_2
          simp_all only [ne_eq, not_false_eq_true]

        have hnc0 : ∀ u : Fin n, u.1 < i → adj u ⟨i, hi⟩ → col0 u ≠ c := by
          clear * - hnb hcol0g hgc
          intro u a a_1
          simp_all only [ne_eq, not_false_eq_true]

        have hB : ∀ u : Fin n, u.1 < i → adj u ⟨i, hi⟩ → col u ≠ col ⟨i, hi⟩ := by
          clear * - hcu hci hnc0
          intro u a a_1
          subst hci
          simp_all only [ne_eq, not_false_eq_true]

        have hC : ∀ v : Fin n, v.1 < i → adj ⟨i, hi⟩ v → col ⟨i, hi⟩ ≠ col v := by
          clear * - hB hsymm
          intro v a a_1
          simp_all only [ne_eq]
          (grind only [ne_of_lt])
        have hproper : ∀ u v : Fin n, u.1 < i + 1 → v.1 < i + 1 → adj u v →
            col u ≠ col v := by
          intro u v hu hv h
          rcases hd3 u hu with hu' | hu'
          · rcases hd3 v hv with hv' | hv'
            · exact hA u v hu' hv' h
            · obtain rfl : v = ⟨i, hi⟩ := Fin.ext hv'
              exact hB u hu' h
          · obtain rfl : u = ⟨i, hi⟩ := Fin.ext hu'
            rcases hd3 v hv with hv' | hv'
            · exact hC v hv' h
            · obtain rfl : v = ⟨i, hi⟩ := Fin.ext hv'
              exact absurd h (hirr _)

        have hlt : ∀ u : Fin n, inB (i + 1) u → u.1 < i → col u = f u := by
          clear * - hcu hmono hcol0g hfg
          intro u a a_1
          simp_all only

        have heq : inB (i + 1) ⟨i, hi⟩ → col ⟨i, hi⟩ = f ⟨i, hi⟩ := by
          clear * - hci hfc
          intro a
          subst hci
          simp_all only [forall_const]
        have hagree : ∀ u : Fin n, inB (i + 1) u → col u = f u := by
          intro u hu
          rcases hd3 u (hinBlt u hu) with hu' | hu'
          · exact hlt u hu hu'
          · obtain rfl : u = ⟨i, hi⟩ := Fin.ext hu'
            exact heq hu
        exact ⟨col, hproper, hagree⟩
      ·
        rintro ⟨col, hproper, hagree⟩

        have hlow : ∀ u v : Fin n, u.1 < i → v.1 < i → adj u v → col u ≠ col v :=
          fun u v hu hv h => hproper u v (hlt1 _ hu) (hlt1 _ hv) h
        have hDPcol : DP i col := (ih' col).mpr ⟨col, hlow, fun _ _ => rfl⟩
        have hfg : ∀ u : Fin n, inB (i + 1) u → u.1 < i → f u = col u :=
          fun u hu _ => (hagree u hu).symm
        have hfc : inB (i + 1) ⟨i, hi⟩ → f ⟨i, hi⟩ = col ⟨i, hi⟩ :=
          fun h => (hagree _ h).symm

        have hgc : ∀ u : Fin n, u.1 < i → adj u ⟨i, hi⟩ → col u ≠ col ⟨i, hi⟩ :=
          fun u hu h => hproper u ⟨i, hi⟩ (hlt1 _ hu) (Nat.lt_succ_self i) h
        exact (hDPs i f).mpr ⟨col, col ⟨i, hi⟩, hDPcol, hfg, fun _ => ⟨hfc, hgc⟩⟩

  have h1 : ∀ i : ℕ, i ≤ n → ∀ f₁ f₂ : Fin n → Fin 3,
      (∀ u : Fin n, inB i u → f₁ u = f₂ u) → (DP i f₁ ↔ DP i f₂) := by
    intro i hi f₁ f₂ h12
    constructor
    · intro hDP
      obtain ⟨col, hp, ha⟩ := (h2 i hi f₁).mp hDP
      exact (h2 i hi f₂).mpr ⟨col, hp, fun u hu => (ha u hu).trans (h12 u hu)⟩
    · intro hDP
      obtain ⟨col, hp, ha⟩ := (h2 i hi f₂).mp hDP
      exact (h2 i hi f₁).mpr ⟨col, hp, fun u hu => (ha u hu).trans (h12 u hu).symm⟩

  have h3 : ∀ i : ℕ, i ≤ n → ∀ (σ : Equiv.Perm (Fin 3)) (f : Fin n → Fin 3),
      DP i f → DP i (fun u => σ (f u)) := by
    intro i hi σ f hDP
    obtain ⟨col, hp, ha⟩ := (h2 i hi f).mp hDP

    have hσ : ∀ u v : Fin n, u.1 < i → v.1 < i → adj u v →
        σ (col u) ≠ σ (col v) := by
      clear * - hp
      intro u v a a_1 a_2
      simp_all only [ne_eq, EmbeddingLike.apply_eq_iff_eq, not_false_eq_true]
    exact (h2 i hi (fun u => σ (f u))).mpr
      ⟨fun u => σ (col u), hσ, fun u hu => congrArg σ (ha u hu)⟩

  have h4 : (∃ f : Fin n → Fin 3, DP n f) ↔
      (∃ col : Fin n → Fin 3, ∀ u v : Fin n, adj u v → col u ≠ col v) := by
    constructor
    · rintro ⟨f, hDP⟩
      obtain ⟨col, hp, _⟩ := (h2 n le_rfl f).mp hDP
      exact ⟨col, fun u v h => hp u v u.2 v.2 h⟩
    · rintro ⟨col, hp⟩
      exact ⟨col, (h2 n le_rfl col).mpr
        ⟨col, fun u v _ _ h => hp u v h, fun _ _ => rfl⟩⟩
  exact ⟨h1, h2, h3, h4⟩
