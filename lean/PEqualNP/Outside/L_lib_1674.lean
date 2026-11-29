import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1674

private def flipsStd {n f : ℕ} (u : Fin f → Finset (Fin n) → ℕ) (i : Fin n) : ℕ :=
  ∑ h : Fin f, ((Finset.univ : Finset (Finset (Fin n))).filter (fun x => i ∉ x)).sum
    (fun x => min (u h x) (u h (insert i x)))

private def compress {n f : ℕ} (j : Fin n) (u : Fin f → Finset (Fin n) → ℕ) :
    Fin f → Finset (Fin n) → ℕ :=
  fun h x =>
    if j ∈ x then min (u h (x.erase j)) (u h x)
    else max (u h x) (u h (insert j x))

private theorem compress_row_sum {n f : ℕ} (j : Fin n) (u : Fin f → Finset (Fin n) → ℕ) (h : Fin f) :
    ∑ x : Finset (Fin n), compress j u h x = ∑ x : Finset (Fin n), u h x := by
  let S0 := (Finset.univ : Finset (Finset (Fin n))).filter (fun x => j ∉ x)
  let S1 := (Finset.univ : Finset (Finset (Fin n))).filter (fun x => j ∈ x)
  have hpart : ∀ g : Finset (Fin n) → ℕ,
      ∑ x : Finset (Fin n), g x = ∑ x ∈ S0, (g x + g (insert j x)) := by
    intro g
    have hsplit : ∑ x : Finset (Fin n), g x = (∑ x ∈ S1, g x) + ∑ x ∈ S0, g x := by
      simpa [S0, S1] using (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset (Fin n))) (fun x => j ∈ x) g).symm
    have hbij : ∑ x ∈ S1, g x = ∑ x ∈ S0, g (insert j x) := by
      symm
      refine Finset.sum_bij (fun x _ => insert j x) ?_ ?_ ?_ ?_
      · intro x _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self j x⟩
      · intro a ha b hb hab
        have ha' : j ∉ a := (Finset.mem_filter.mp ha).2
        have hb' : j ∉ b := (Finset.mem_filter.mp hb).2
        have he := congrArg (fun s => s.erase j) hab
        rwa [Finset.erase_insert ha', Finset.erase_insert hb'] at he
      · intro y hy
        have hy' : j ∈ y := (Finset.mem_filter.mp hy).2
        exact ⟨y.erase j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase j y⟩,
          Finset.insert_erase hy'⟩
      · intro _ _; rfl
    rw [hsplit, hbij, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by omega
  rw [hpart (compress j u h), hpart (u h)]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hjx : j ∉ x := (Finset.mem_filter.mp hx).2
  have hjins : j ∈ insert j x := Finset.mem_insert_self j x
  dsimp only [compress]
  rw [ite_eq_right hjx, ite_eq_left hjins, Finset.erase_insert hjx]
  omega

private theorem compress_supp {n f : ℕ} (j : Fin n) (axes : Fin f → Finset (Fin n))
    (u : Fin f → Finset (Fin n) → ℕ)
    (hsupp : ∀ h x, ¬ x ⊆ axes h → u h x = 0) :
    ∀ h x, ¬ x ⊆ axes h → compress j u h x = 0 := by
  intro h x hnot
  dsimp only [compress]
  by_cases hj : j ∈ x
  · rw [ite_eq_left hj, hsupp h x hnot, Nat.min_zero]
  · rw [ite_eq_right hj, hsupp h x hnot]
    have hnot2 : ¬ insert j x ⊆ axes h := fun hsub =>
      hnot (Finset.Subset.trans (Finset.subset_insert j x) hsub)
    rw [hsupp h (insert j x) hnot2]
    omega

private theorem compress_dir_sorted {n f : ℕ} (j : Fin n) (u : Fin f → Finset (Fin n) → ℕ) :
    ∀ h x, j ∉ x → compress j u h (insert j x) ≤ compress j u h x := by
  intro h x hjx
  dsimp only [compress]
  rw [ite_eq_left (Finset.mem_insert_self j x), ite_eq_right hjx, Finset.erase_insert hjx]
  omega

private theorem compress_preserves_sorted {n f : ℕ} (j k : Fin n) (u : Fin f → Finset (Fin n) → ℕ)
    (hsort : ∀ h x, k ∉ x → u h (insert k x) ≤ u h x) :
    ∀ h x, k ∉ x → compress j u h (insert k x) ≤ compress j u h x := by
  by_cases hjk : j = k
  · subst hjk; exact compress_dir_sorted j u
  · intro h x hkx
    dsimp only [compress]
    by_cases hjx : j ∈ x
    · have hjins : j ∈ insert k x := Finset.mem_insert_of_mem hjx
      rw [ite_eq_left hjins, ite_eq_left hjx]
      have her : (insert k x).erase j = insert k (x.erase j) := by
        ext a
        simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨haj, rfl | hax⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨haj, hax⟩
        · rintro (rfl | ⟨haj, hax⟩)
          · exact ⟨Ne.symm hjk, Or.inl rfl⟩
          · exact ⟨haj, Or.inr hax⟩
      rw [her]
      have h1 := hsort h (x.erase j) (fun hm => hkx (Finset.mem_of_mem_erase hm))
      have h2 := hsort h x hkx
      omega
    · have hjins : j ∉ insert k x := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨hjk, hjx⟩
      rw [ite_eq_right hjins, ite_eq_right hjx]
      have hcomm : insert j (insert k x) = insert k (insert j x) := Finset.insert_comm j k x
      rw [hcomm]
      have h1 := hsort h x hkx
      have h2 := hsort h (insert j x) (by simp [Ne.symm hjk, hkx])
      omega

private theorem compress_flips_le {n f : ℕ} (j : Fin n) (u : Fin f → Finset (Fin n) → ℕ) (i : Fin n) :
    flipsStd u i ≤ flipsStd (compress j u) i := by
  dsimp only [flipsStd]
  refine Finset.sum_le_sum fun h _ => ?_
  by_cases hij : i = j
  · subst hij
    refine le_of_eq (Finset.sum_congr rfl fun x hx => ?_)
    have hix : i ∉ x := (Finset.mem_filter.mp hx).2
    dsimp only [compress]
    rw [ite_eq_right hix, ite_eq_left (Finset.mem_insert_self i x), Finset.erase_insert hix]
    omega
  · let A := (Finset.univ : Finset (Finset (Fin n))).filter (fun x => i ∉ x)
    let A0 := A.filter (fun x => j ∉ x)
    let A1 := A.filter (fun x => j ∈ x)
    have hpair : ∀ g : Finset (Fin n) → ℕ,
        A.sum (fun x => min (g x) (g (insert i x))) =
        A0.sum (fun x => min (g x) (g (insert i x)) + min (g (insert j x)) (g (insert i (insert j x)))) := by
      intro g
      have hsplit : A.sum (fun x => min (g x) (g (insert i x))) =
          A1.sum (fun x => min (g x) (g (insert i x))) + A0.sum (fun x => min (g x) (g (insert i x))) := by
        simpa [A0, A1] using (Finset.sum_filter_add_sum_filter_not A (fun x => j ∈ x)
          (fun x => min (g x) (g (insert i x)))).symm
      have hbij : A1.sum (fun x => min (g x) (g (insert i x))) =
          A0.sum (fun x => min (g (insert j x)) (g (insert i (insert j x)))) := by
        symm
        refine Finset.sum_bij (fun x _ => insert j x) ?_ ?_ ?_ ?_
        · intro x hx
          have h1 : i ∉ x := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
          have hiins : i ∉ insert j x := by simp [hij, h1]
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiins⟩, Finset.mem_insert_self j x⟩
        · intro a ha b hb hab
          have ha' : j ∉ a := (Finset.mem_filter.mp ha).2
          have hb' : j ∉ b := (Finset.mem_filter.mp hb).2
          have he := congrArg (fun s => s.erase j) hab
          rwa [Finset.erase_insert ha', Finset.erase_insert hb'] at he
        · intro y hy
          have hyA : y ∈ A := (Finset.mem_filter.mp hy).1
          have hiy : i ∉ y := (Finset.mem_filter.mp hyA).2
          have hjy : j ∈ y := (Finset.mem_filter.mp hy).2
          refine ⟨y.erase j, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            Finset.notMem_erase j y⟩, Finset.insert_erase hjy⟩
          exact fun hm => hiy (Finset.mem_of_mem_erase hm)
        · intro _ _; rfl
      rw [hsplit, hbij, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by omega
    rw [hpair (u h), hpair (compress j u h)]
    refine Finset.sum_le_sum fun x hx => ?_
    have hjx : j ∉ x := (Finset.mem_filter.mp hx).2
    have hjix : j ∉ insert i x := by simp [Ne.symm hij, hjx]
    have hjins : j ∈ insert j x := Finset.mem_insert_self j x
    have hjij : j ∈ insert i (insert j x) := Finset.mem_insert_of_mem (Finset.mem_insert_self j x)
    have her1 : (insert j x).erase j = x := Finset.erase_insert hjx
    have her2 : (insert i (insert j x)).erase j = insert i x := by
      rw [Finset.insert_comm i j x, Finset.erase_insert hjix]
    have hcomm : insert j (insert i x) = insert i (insert j x) := Finset.insert_comm j i x
    dsimp only [compress]
    rw [ite_eq_right hjx, ite_eq_right hjix, ite_eq_left hjins, ite_eq_left hjij, her1, her2, hcomm]
    omega

private theorem exists_sorted_of_feasible {n f : ℕ} (axes : Fin f → Finset (Fin n))
    (q : Fin n → ℕ) (w : Fin f → Finset (Fin n) → ℕ)
    (hsupp : ∀ h x, ¬ x ⊆ axes h → w h x = 0)
    (hflips : ∀ i, q i ≤ flipsStd w i) :
    ∃ u : Fin f → Finset (Fin n) → ℕ,
      (∀ h, ∑ x : Finset (Fin n), u h x = ∑ x : Finset (Fin n), w h x) ∧
      (∀ h x, ¬ x ⊆ axes h → u h x = 0) ∧
      (∀ h (x y : Finset (Fin n)), x ⊆ y → u h y ≤ u h x) ∧
      (∀ i, q i ≤ flipsStd u i) := by
  have hstep : ∀ m : ℕ, m ≤ n →
      ∃ u : Fin f → Finset (Fin n) → ℕ,
        (∀ h, ∑ x : Finset (Fin n), u h x = ∑ x : Finset (Fin n), w h x) ∧
        (∀ h x, ¬ x ⊆ axes h → u h x = 0) ∧
        (∀ j : Fin n, j.val < m → ∀ h x, j ∉ x → u h (insert j x) ≤ u h x) ∧
        (∀ i, q i ≤ flipsStd u i) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨w, fun _ => rfl, hsupp, fun _ hj => by omega, hflips⟩
    | succ m ih =>
      intro hmn
      obtain ⟨u, hsum, hsp, hdir, hfl⟩ := ih (by omega)
      let j0 : Fin n := ⟨m, hmn⟩
      refine ⟨compress j0 u, ?_, compress_supp j0 axes u hsp, ?_, ?_⟩
      · intro h; rw [compress_row_sum j0 u h, hsum h]
      · intro j hj
        by_cases hjm : j.val < m
        · exact compress_preserves_sorted j0 j u (hdir j hjm)
        · have heq : j = j0 := Fin.ext (by dsimp only [j0]; omega)
          subst heq
          exact compress_dir_sorted j0 u
      · intro i; exact le_trans (hfl i) (compress_flips_le j0 u i)
  obtain ⟨u, hsum, hsp, hdir, hfl⟩ := hstep n (le_refl n)
  refine ⟨u, hsum, hsp, ?_, hfl⟩
  intro h x y hxy
  have hsub : ∀ d : ℕ, ∀ x y : Finset (Fin n), x ⊆ y → (y \ x).card = d → u h y ≤ u h x := by
    intro d
    induction d with
    | zero =>
      intro x y hxy h0
      have heq : y = x := by
        have hs := Finset.card_eq_zero.mp h0
        exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hs) hxy
      rw [heq]
    | succ d ih =>
      intro x y hxy hd
      have hne : (y \ x).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨j, hj⟩ := hne
      have hjy : j ∈ y := (Finset.mem_sdiff.mp hj).1
      have hjx : j ∉ x := (Finset.mem_sdiff.mp hj).2
      have hsub1 : x ⊆ y.erase j := fun a ha =>
        Finset.mem_erase.mpr ⟨fun e => hjx (e ▸ ha), hxy ha⟩
      have hcard1 : (y.erase j \ x).card = d := by
        have heq : y.erase j \ x = (y \ x).erase j := by
          ext a; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
        rw [heq, Finset.card_erase_of_mem hj]
        omega
      have h1 : u h y ≤ u h (y.erase j) := by
        have h2 := hdir j j.isLt h (y.erase j) (Finset.notMem_erase j y)
        rwa [Finset.insert_erase hjy] at h2
      exact le_trans h1 (ih x (y.erase j) hsub1 hcard1)
  exact hsub (y \ x).card x y hxy rfl

private theorem flipsStd_of_sorted {n f : ℕ} (u : Fin f → Finset (Fin n) → ℕ)
    (hsort : ∀ h (x y : Finset (Fin n)), x ⊆ y → u h y ≤ u h x) (i : Fin n) :
    flipsStd u i = ∑ h : Fin f, ((Finset.univ : Finset (Finset (Fin n))).filter (fun x => i ∈ x)).sum (fun x => u h x) := by
  dsimp only [flipsStd]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hmin : ∀ x ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun x => i ∉ x),
      min (u h x) (u h (insert i x)) = u h (insert i x) := fun x _ =>
    Nat.min_eq_right (hsort h x (insert i x) (Finset.subset_insert i x))
  rw [Finset.sum_congr rfl hmin]
  refine Finset.sum_bij (fun x _ => insert i x) ?_ ?_ ?_ ?_
  · intro x _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i x⟩
  · intro a ha b hb hab
    have ha' : i ∉ a := (Finset.mem_filter.mp ha).2
    have hb' : i ∉ b := (Finset.mem_filter.mp hb).2
    have he := congrArg (fun s => s.erase i) hab
    rwa [Finset.erase_insert ha', Finset.erase_insert hb'] at he
  · intro y hy
    have hy' : i ∈ y := (Finset.mem_filter.mp hy).2
    exact ⟨y.erase i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase i y⟩,
      Finset.insert_erase hy'⟩
  · intro _ _; rfl

private def away {n f : ℕ} (u : Fin f → Finset (Fin n) → ℕ) : ℕ :=
  ∑ h : Fin f, ((Finset.univ : Finset (Finset (Fin n))).erase ∅).sum (fun x => u h x)

private theorem main_core (n f : ℕ) (axes : Fin f → Finset (Fin n)) (q : Fin n → ℕ)
    (w : Fin f → Finset (Fin n) → ℕ)
    (hsupp : ∀ h x, ¬ x ⊆ axes h → w h x = 0)
    (hflips : ∀ i, q i ≤ flipsStd w i) :
    ∃ v : Fin f → Finset (Fin n) → ℕ,
      (∀ h, ∑ x : Finset (Fin n), v h x = ∑ x : Finset (Fin n), w h x) ∧
      (∀ h x, ¬ x ⊆ axes h → v h x = 0) ∧
      (∀ h (x y : Finset (Fin n)), x ⊆ y → v h y ≤ v h x) ∧
      (∀ i, q i ≤ flipsStd v i) ∧
      ∀ (h : Fin f) (x : Finset (Fin n)) (b : ℕ), x.Nonempty → b < v h x →
        ∃ i : Fin n, i ∈ axes h ∧ flipsStd v i = q i ∧ b < v h (insert i x) ∧
          (b + 1) * 2 ^ (x.card - 1) ≤ q i := by
  classical
  let Feas : (Fin f → Finset (Fin n) → ℕ) → Prop := fun u =>
    (∀ h, ∑ x : Finset (Fin n), u h x = ∑ x : Finset (Fin n), w h x) ∧
    (∀ h x, ¬ x ⊆ axes h → u h x = 0) ∧
    (∀ h (x y : Finset (Fin n)), x ⊆ y → u h y ≤ u h x) ∧
    (∀ i, q i ≤ flipsStd u i)
  have hex : ∃ m : ℕ, ∃ u, Feas u ∧ away u = m := by
    obtain ⟨u0, h1, h2, h3, h4⟩ := exists_sorted_of_feasible axes q w hsupp hflips
    exact ⟨away u0, u0, ⟨h1, h2, h3, h4⟩, rfl⟩
  let m0 := Nat.find hex
  obtain ⟨v, hvFeas, hvAway⟩ := Nat.find_spec hex
  have hvMin : ∀ u, Feas u → away v ≤ away u := by
    intro u hu
    rw [hvAway]
    exact Nat.find_min' hex ⟨u, hu, rfl⟩
  obtain ⟨hvSum, hvSupp, hvSort, hvFlips⟩ := hvFeas
  refine ⟨v, hvSum, hvSupp, hvSort, hvFlips, ?_⟩
  intro h x b hxne hbx
  let C : Finset (Finset (Fin n)) := Finset.univ.filter (fun y => x ⊆ y ∧ b < v h y)
  have hxC : x ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ x, Finset.Subset.refl x, hbx⟩
  obtain ⟨y, hyC, hyMax⟩ := Finset.exists_max_image C Finset.card ⟨x, hxC⟩
  have hxy : x ⊆ y := (Finset.mem_filter.mp hyC).2.1
  have hby : b < v h y := (Finset.mem_filter.mp hyC).2.2
  have hyne : y ≠ ∅ := by
    obtain ⟨a, ha⟩ := hxne
    intro heq
    have hay : a ∈ y := hxy ha
    rw [heq] at hay
    exact Finset.notMem_empty a hay
  have hyAxes : y ⊆ axes h := by
    by_contra hnot
    have h0 := hvSupp h y hnot
    omega
  have hstrict : ∀ z : Finset (Fin n), y ⊆ z → z ≠ y → v h z ≤ b := by
    intro z hyz hzy
    by_contra hlt
    have hbz : b < v h z := by omega
    have hzC : z ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ z, Finset.Subset.trans hxy hyz, hbz⟩
    have hle := hyMax z hzC
    have hlt_card : y.card < z.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hyz, hzy.symm⟩)
    omega
  let v' : Fin f → Finset (Fin n) → ℕ := fun h' z =>
    if h' = h then
      if z = y then v h y - 1
      else if z = ∅ then v h ∅ + 1
      else v h z
    else v h' z
  have hv'Sum : ∀ h', ∑ z : Finset (Fin n), v' h' z = ∑ z : Finset (Fin n), w h' z := by
    intro h'
    rw [← hvSum h']
    by_cases hh : h' = h
    · subst h'
      have h0mem : (∅ : Finset (Fin n)) ∈ (Finset.univ : Finset (Finset (Fin n))).erase y :=
        Finset.mem_erase.mpr ⟨hyne.symm, Finset.mem_univ ∅⟩
      rw [← Finset.add_sum_erase Finset.univ (v' h) (Finset.mem_univ y),
          ← Finset.add_sum_erase (Finset.univ.erase y) (v' h) h0mem,
          ← Finset.add_sum_erase Finset.univ (v h) (Finset.mem_univ y),
          ← Finset.add_sum_erase (Finset.univ.erase y) (v h) h0mem]
      have hrest : ∑ z ∈ (Finset.univ.erase y).erase ∅, v' h z =
          ∑ z ∈ (Finset.univ.erase y).erase ∅, v h z := by
        refine Finset.sum_congr rfl fun z hz => ?_
        have hnz0 : z ≠ ∅ := Finset.ne_of_mem_erase hz
        have hnzy : z ≠ y := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz)
        dsimp only [v']
        rw [ite_eq_left rfl, ite_eq_right hnzy, ite_eq_right hnz0]
      have hvy : v' h y = v h y - 1 := by dsimp only [v']; rw [ite_eq_left rfl, ite_eq_left rfl]
      have hv0 : v' h ∅ = v h ∅ + 1 := by dsimp only [v']; rw [ite_eq_left rfl, ite_eq_right hyne.symm, ite_eq_left rfl]
      rw [hrest, hvy, hv0]
      omega
    · refine Finset.sum_congr rfl fun z _ => ?_
      dsimp only [v']; rw [ite_eq_right hh]
  have hv'Supp : ∀ h' z, ¬ z ⊆ axes h' → v' h' z = 0 := by
    intro h' z hnot
    dsimp only [v']
    by_cases hh : h' = h
    · subst h'
      rw [ite_eq_left rfl]
      by_cases hzy : z = y
      · subst z; exact absurd hyAxes hnot
      · rw [ite_eq_right hzy]
        by_cases hz0 : z = ∅
        · subst z; exact absurd (Finset.empty_subset _) hnot
        · rw [ite_eq_right hz0]; exact hvSupp h z hnot
    · rw [ite_eq_right hh]; exact hvSupp h' z hnot
  have hv'Sort : ∀ h' (a c : Finset (Fin n)), a ⊆ c → v' h' c ≤ v' h' a := by
    intro h' a c hac
    dsimp only [v']
    by_cases hh : h' = h
    · subst h'
      rw [ite_eq_left rfl, ite_eq_left rfl]
      by_cases hcy : c = y
      · subst c
        rw [ite_eq_left rfl]
        by_cases hay : a = y
        · rw [ite_eq_left hay]
        · rw [ite_eq_right hay]
          by_cases ha0 : a = ∅
          · rw [ite_eq_left ha0]
            have := hvSort h ∅ y (Finset.empty_subset y)
            omega
          · rw [ite_eq_right ha0]
            have := hvSort h a y hac
            omega
      · rw [ite_eq_right hcy]
        by_cases hc0 : c = ∅
        · subst c
          have ha0 : a = ∅ := Finset.subset_empty.mp hac
          subst a
          rw [ite_eq_right hyne.symm, ite_eq_left rfl]
        · rw [ite_eq_right hc0]
          by_cases hay : a = y
          · subst a
            rw [ite_eq_left rfl]
            have hle := hstrict c hac hcy
            omega
          · rw [ite_eq_right hay]
            by_cases ha0 : a = ∅
            · rw [ite_eq_left ha0]
              have := hvSort h ∅ c (Finset.empty_subset c)
              omega
            · rw [ite_eq_right ha0]
              exact hvSort h a c hac
    · rw [ite_eq_right hh, ite_eq_right hh]; exact hvSort h' a c hac
  have hv'Away : away v' < away v := by
    dsimp only [away]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ h),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ h)]
    have hrest : ∑ h' ∈ Finset.univ.erase h, (Finset.univ.erase ∅).sum (fun z => v' h' z) =
        ∑ h' ∈ Finset.univ.erase h, (Finset.univ.erase ∅).sum (fun z => v h' z) := by
      refine Finset.sum_congr rfl fun h' hh' => Finset.sum_congr rfl fun z _ => ?_
      dsimp only [v']; rw [ite_eq_right (Finset.ne_of_mem_erase hh')]
    have hymem : y ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅ :=
      Finset.mem_erase.mpr ⟨hyne, Finset.mem_univ y⟩
    have hrow : (Finset.univ.erase ∅).sum (fun z => v' h z) + 1 =
        (Finset.univ.erase ∅).sum (fun z => v h z) := by
      rw [← Finset.add_sum_erase (Finset.univ.erase ∅) (v' h) hymem,
          ← Finset.add_sum_erase (Finset.univ.erase ∅) (v h) hymem]
      have hsame : ∑ z ∈ (Finset.univ.erase ∅).erase y, v' h z =
          ∑ z ∈ (Finset.univ.erase ∅).erase y, v h z := by
        refine Finset.sum_congr rfl fun z hz => ?_
        have hnzy : z ≠ y := Finset.ne_of_mem_erase hz
        have hnz0 : z ≠ ∅ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz)
        dsimp only [v']
        rw [ite_eq_left rfl, ite_eq_right hnzy, ite_eq_right hnz0]
      have hvy : v' h y = v h y - 1 := by dsimp only [v']; rw [ite_eq_left rfl, ite_eq_left rfl]
      rw [hsame, hvy]
      omega
    omega
  have hbreak : ∃ i : Fin n, flipsStd v' i < q i := by
    by_contra hall
    push Not at hall
    have hfeas' : Feas v' := ⟨hv'Sum, hv'Supp, hv'Sort, hall⟩
    have := hvMin v' hfeas'
    omega
  obtain ⟨i, hi_lt⟩ := hbreak
  have hflips_rel : ∀ j : Fin n, flipsStd v' j = if j ∈ y then flipsStd v j - 1 else flipsStd v j := by
    intro j
    rw [flipsStd_of_sorted v' hv'Sort j, flipsStd_of_sorted v hvSort j]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ h),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ h)]
    have hrest : ∑ h' ∈ Finset.univ.erase h, (Finset.univ.filter (fun z => j ∈ z)).sum (fun z => v' h' z) =
        ∑ h' ∈ Finset.univ.erase h, (Finset.univ.filter (fun z => j ∈ z)).sum (fun z => v h' z) := by
      refine Finset.sum_congr rfl fun h' hh' => Finset.sum_congr rfl fun z _ => ?_
      dsimp only [v']; rw [ite_eq_right (Finset.ne_of_mem_erase hh')]
    rw [hrest]
    by_cases hjy : j ∈ y
    · rw [ite_eq_left hjy]
      have hyF : y ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun z => j ∈ z) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ y, hjy⟩
      rw [← Finset.add_sum_erase _ (v' h) hyF, ← Finset.add_sum_erase _ (v h) hyF]
      have hsame : ∑ z ∈ (Finset.univ.filter (fun z => j ∈ z)).erase y, v' h z =
          ∑ z ∈ (Finset.univ.filter (fun z => j ∈ z)).erase y, v h z := by
        refine Finset.sum_congr rfl fun z hz => ?_
        have hnzy : z ≠ y := Finset.ne_of_mem_erase hz
        have hnz0 : z ≠ ∅ := by
          intro heq
          have hjz : j ∈ z := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hz)).2
          rw [heq] at hjz
          exact Finset.notMem_empty j hjz
        dsimp only [v']; rw [ite_eq_left rfl, ite_eq_right hnzy, ite_eq_right hnz0]
      have hvy : v' h y = v h y - 1 := by dsimp only [v']; rw [ite_eq_left rfl, ite_eq_left rfl]
      rw [hsame, hvy]
      omega
    · rw [ite_eq_right hjy]
      congr 1
      refine Finset.sum_congr rfl fun z hz => ?_
      have hjz : j ∈ z := (Finset.mem_filter.mp hz).2
      have hnzy : z ≠ y := fun e => hjy (e ▸ hjz)
      have hnz0 : z ≠ ∅ := fun e => Finset.notMem_empty j (e ▸ hjz)
      dsimp only [v']; rw [ite_eq_left rfl, ite_eq_right hnzy, ite_eq_right hnz0]
  have hiy : i ∈ y := by
    by_contra hnot
    have heq := hflips_rel i
    rw [ite_eq_right hnot] at heq
    have hge := hvFlips i
    omega
  have hflips_eq : flipsStd v i = q i := by
    have heq := hflips_rel i
    rw [ite_eq_left hiy] at heq
    have hge := hvFlips i
    omega
  have hi_axes : i ∈ axes h := hyAxes hiy
  have hins_sub : insert i x ⊆ y := Finset.insert_subset hiy hxy
  have hbins : b < v h (insert i x) := lt_of_lt_of_le hby (hvSort h (insert i x) y hins_sub)
  have hbound : (b + 1) * 2 ^ (x.card - 1) ≤ q i := by
    rw [← hflips_eq, flipsStd_of_sorted v hvSort i]
    let S : Finset (Finset (Fin n)) := y.powerset.filter (fun z => i ∈ z)
    have hSsub : S ⊆ Finset.univ.filter (fun z => i ∈ z) := fun z hz =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz).2⟩
    have hScard : S.card = 2 ^ (y.card - 1) := by
      have hbij : S.card = (y.erase i).powerset.card := by
        refine Finset.card_bij (fun z _ => z.erase i) ?_ ?_ ?_
        · intro z hz
          rw [Finset.mem_powerset]
          exact Finset.erase_subset_erase i (Finset.mem_powerset.mp (Finset.mem_filter.mp hz).1)
        · intro a ha b' hb' hab
          have hia : i ∈ a := (Finset.mem_filter.mp ha).2
          have hib : i ∈ b' := (Finset.mem_filter.mp hb').2
          have he := congrArg (fun s => insert i s) hab
          rwa [Finset.insert_erase hia, Finset.insert_erase hib] at he
        · intro t ht
          have htsub : t ⊆ y.erase i := Finset.mem_powerset.mp ht
          have hit : i ∉ t := fun hm => (Finset.notMem_erase i y) (htsub hm)
          refine ⟨insert i t, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
            (Finset.insert_subset hiy (Finset.Subset.trans htsub (Finset.erase_subset i y))),
            Finset.mem_insert_self i t⟩, Finset.erase_insert hit⟩
      rw [hbij, Finset.card_powerset, Finset.card_erase_of_mem hiy]
    have hrow_ge : (b + 1) * 2 ^ (y.card - 1) ≤
        ((Finset.univ : Finset (Finset (Fin n))).filter (fun z => i ∈ z)).sum (fun z => v h z) := by
      calc (b + 1) * 2 ^ (y.card - 1)
          = S.card * (b + 1) := by rw [hScard, Nat.mul_comm]
        _ = S.sum (fun _ => b + 1) := (Finset.sum_const_nat (fun _ _ => rfl)).symm
        _ ≤ S.sum (fun z => v h z) := by
            refine Finset.sum_le_sum fun z hz => ?_
            have hzy : z ⊆ y := Finset.mem_powerset.mp (Finset.mem_filter.mp hz).1
            have := hvSort h z y hzy
            omega
        _ ≤ (Finset.univ.filter (fun z => i ∈ z)).sum (fun z => v h z) :=
            Finset.sum_le_sum_of_subset hSsub
    have hpow : 2 ^ (x.card - 1) ≤ 2 ^ (y.card - 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_right (Finset.card_le_card hxy) 1)
    have hmul : (b + 1) * 2 ^ (x.card - 1) ≤ (b + 1) * 2 ^ (y.card - 1) :=
      Nat.mul_le_mul_left (b + 1) hpow
    have hsum_ge : ((Finset.univ : Finset (Finset (Fin n))).filter (fun z => i ∈ z)).sum (fun z => v h z) ≤
        ∑ h' : Fin f, ((Finset.univ : Finset (Finset (Fin n))).filter (fun z => i ∈ z)).sum (fun z => v h' z) :=
      Finset.single_le_sum (f := fun h' => ((Finset.univ : Finset (Finset (Fin n))).filter (fun z => i ∈ z)).sum (fun z => v h' z))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ h)
    exact le_trans hmul (le_trans hrow_ge hsum_ge)
  exact ⟨i, hi_axes, hflips_eq, hbins, hbound⟩

private theorem main_proof : (∀ (n f : Nat) (axes : Fin f → Finset (Fin n)) (q : Fin n → Nat),
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let W := Finset (Fin n)
  let flips := fun (u : Fin f → W → Nat) (i : Fin n) =>
    ∑ h : Fin f, ((Finset.univ : Finset W).filter (fun x => i ∉ x)).sum
      (fun x => min (u h x) (u h (insert i x)))
  ∀ w : Fin f → W → Nat, (∀ h x, ¬ x ⊆ axes h → w h x = 0) →
    (∀ i, q i ≤ flips w i) →
    ∃ v : Fin f → W → Nat,
      (∀ h, (∑ x : W, v h x) = ∑ x : W, w h x) ∧
      (∀ h x, ¬ x ⊆ axes h → v h x = 0) ∧
      (∀ h (x y : W), x ⊆ y → v h y ≤ v h x) ∧
      (∀ i, q i ≤ flips v i) ∧
      ∀ (h : Fin f) (x : W) (b : Nat), x.Nonempty → b < v h x →
        ∃ i : Fin n, i ∈ axes h ∧ flips v i = q i ∧ b < v h (insert i x) ∧
          (b+1) * 2^(x.card-1) ≤ q i) := by
  intro n f axes q W flips w hsupp hflips
  have hins : ∀ (i : Fin n) (x : Finset (Fin n)),
      @insert (Fin n) (Finset (Fin n)) (@Finset.instInsert (Fin n) (fun a b => Classical.propDecidable (a = b))) i x =
      @insert (Fin n) (Finset (Fin n)) (@Finset.instInsert (Fin n) (instDecidableEqFin n)) i x := by
    intro i x
    ext a
    exact (@Finset.mem_insert (Fin n) (fun a b => Classical.propDecidable (a = b)) x a i).trans
      (@Finset.mem_insert (Fin n) (instDecidableEqFin n) x a i).symm
  have hfl_eq : ∀ u i, flips u i = flipsStd u i := by
    intro u i
    dsimp only [flips, flipsStd]
    refine Finset.sum_congr rfl fun h _ => ?_
    refine Finset.sum_congr (by ext x; simp) fun x _ => ?_
    rw [hins i x]
  have hflips' : ∀ i, q i ≤ flipsStd w i := fun i => (hfl_eq w i) ▸ hflips i
  obtain ⟨v, h1, h2, h3, h4, h5⟩ := main_core n f axes q w hsupp hflips'
  refine ⟨v, h1, h2, h3, fun i => (hfl_eq v i).symm ▸ h4 i, fun h x b hx hbx => ?_⟩
  obtain ⟨i, hi1, hi2, hi3, hi4⟩ := h5 h x b hx hbx
  exact ⟨i, hi1, (hfl_eq v i).trans hi2, (hins i x).symm ▸ hi3, hi4⟩

end PEqualNP.Outside.L_lib_1674

theorem PEqualNP.Outside.L_lib_1674 : (∀ (n f : Nat) (axes : Fin f → Finset (Fin n)) (q : Fin n → Nat),
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let W := Finset (Fin n)
  let flips := fun (u : Fin f → W → Nat) (i : Fin n) =>
    ∑ h : Fin f, ((Finset.univ : Finset W).filter (fun x => i ∉ x)).sum
      (fun x => min (u h x) (u h (insert i x)))
  ∀ w : Fin f → W → Nat, (∀ h x, ¬ x ⊆ axes h → w h x = 0) →
    (∀ i, q i ≤ flips w i) →
    ∃ v : Fin f → W → Nat,
      (∀ h, (∑ x : W, v h x) = ∑ x : W, w h x) ∧
      (∀ h x, ¬ x ⊆ axes h → v h x = 0) ∧
      (∀ h (x y : W), x ⊆ y → v h y ≤ v h x) ∧
      (∀ i, q i ≤ flips v i) ∧
      ∀ (h : Fin f) (x : W) (b : Nat), x.Nonempty → b < v h x →
        ∃ i : Fin n, i ∈ axes h ∧ flips v i = q i ∧ b < v h (insert i x) ∧
          (b+1) * 2^(x.card-1) ≤ q i) :=
  PEqualNP.Outside.L_lib_1674.main_proof
