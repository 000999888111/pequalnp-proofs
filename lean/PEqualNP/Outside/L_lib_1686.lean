import PEqualNP.Defs
import Mathlib.Combinatorics.Hall.Finite

namespace PEqualNP.Outside.L_lib_1686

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

theorem main1674 : (∀ (n f : Nat) (axes : Fin f → Finset (Fin n)) (q : Fin n → Nat),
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

def cnt {n : ℕ} (v : Finset (Fin n) → ℕ) (i : Fin n) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin n))).filter (fun x => i ∉ x)).sum
    (fun x => min (v x) (v (insert i x)))

def row_D {n : ℕ} (v : Finset (Fin n) → ℕ) (i : Fin n) : ℕ :=
  ∑ y, (if i ∈ y ∧ y ≠ {i} then v y else 0)

theorem row_cnt_le {n : ℕ} (v : Finset (Fin n) → ℕ) (i : Fin n) :
    cnt v i ≤ ∑ y, (if i ∈ y then v y else 0) := by
  unfold cnt
  calc ((Finset.univ : Finset (Finset (Fin n))).filter (fun x => i ∉ x)).sum
        (fun x => min (v x) (v (insert i x)))
      ≤ ((Finset.univ : Finset (Finset (Fin n))).filter (fun x => i ∉ x)).sum
        (fun x => v (insert i x)) := Finset.sum_le_sum (fun x _ => min_le_right _ _)
    _ = ((Finset.univ : Finset (Finset (Fin n))).filter (fun y => i ∈ y)).sum v := by
        apply Finset.sum_nbij' (fun x => insert i x) (fun y => y.erase i)
        · intro x hx; simp
        · intro y hy; simp
        · intro x hx
          simp at hx
          exact Finset.erase_insert hx
        · intro y hy
          simp at hy
          exact Finset.insert_erase hy
        · intro x hx; rfl
    _ = ∑ y, (if i ∈ y then v y else 0) := by rw [Finset.sum_filter]

theorem row_cnt_split {n : ℕ} (v : Finset (Fin n) → ℕ) (i : Fin n) :
    cnt v i ≤ v {i} + row_D v i := by
  refine le_trans (row_cnt_le v i) (le_of_eq ?_)
  have hpt : ∀ y : Finset (Fin n), (if i ∈ y then v y else 0) =
      (if y = {i} then v y else 0) + (if i ∈ y ∧ y ≠ {i} then v y else 0) := by
    intro y
    by_cases hy : y = {i}
    · subst hy; simp
    · simp [hy]
  rw [Finset.sum_congr rfl (fun y _ => hpt y), Finset.sum_add_distrib]
  unfold row_D
  simp

theorem row_single_pos {n : ℕ} (v : Finset (Fin n) → ℕ)
    (hdown : ∀ x y : Finset (Fin n), x ⊆ y → v y ≤ v x) (i : Fin n) (hc : 1 ≤ cnt v i) :
    1 ≤ v {i} := by
  by_contra h
  have h0 : v {i} = 0 := by omega
  have hz : ∑ y, (if i ∈ y then v y else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro y _
    split_ifs with hy
    · have := hdown {i} y (Finset.singleton_subset_iff.mpr hy)
      omega
    · rfl
  have := row_cnt_le v i
  omega

theorem row_double {n : ℕ} (v : Finset (Fin n) → ℕ)
    (h3 : ∀ x : Finset (Fin n), 3 ≤ x.card → v x = 0) (t : Finset (Fin n)) :
    ∑ i ∈ t, row_D v i ≤ 2 * ∑ y, (if y.card = 2 then v y else 0) := by
  unfold row_D
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  by_cases hc2 : y.card = 2
  · rw [if_pos hc2]
    apply Nat.mul_le_mul_right
    calc (t.filter (fun i => i ∈ y ∧ y ≠ {i})).card ≤ y.card :=
          Finset.card_le_card (fun i hi => (Finset.mem_filter.1 hi).2.1)
      _ = 2 := hc2
  · rw [if_neg hc2]
    by_cases hc3 : 3 ≤ y.card
    · rw [h3 y hc3]; simp
    · have hle : y.card ≤ 1 := by omega
      have hempty : t.filter (fun i => i ∈ y ∧ y ≠ {i}) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro i _ hi
        apply hi.2
        exact Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hi.1, fun b hb => Finset.card_le_one.mp hle b hb i hi.1⟩
      rw [hempty]; simp

theorem row_mass {n : ℕ} (v : Finset (Fin n) → ℕ) (K : Finset (Fin n)) :
    v ∅ + ∑ i ∈ K, v {i} + ∑ y, (if y.card = 2 then v y else 0) ≤ ∑ x, v x := by
  have himg : ∑ i ∈ K, v {i} = ∑ y, (if y ∈ K.image (fun i => ({i} : Finset (Fin n))) then v y else 0) := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_image]
    intro a _ b _ hab
    exact Finset.singleton_injective hab
  have hE : v ∅ = ∑ y : Finset (Fin n), (if y = ∅ then v y else 0) := by simp
  rw [himg, hE, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro y _
  by_cases h0 : y = ∅
  · subst h0
    have h1 : (∅ : Finset (Fin n)) ∉ K.image (fun i => ({i} : Finset (Fin n))) := by
      simp
    simp
  · by_cases h1 : y ∈ K.image (fun i => ({i} : Finset (Fin n)))
    · have hc : y.card = 1 := by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1
        rw [← hi]; simp
      rw [if_neg h0, if_pos h1, if_neg (by omega)]
      omega
    · rw [if_neg h0, if_neg h1]
      split_ifs <;> omega

theorem rowLB {n : ℕ} (v : Finset (Fin n) → ℕ)
    (hdown : ∀ x y : Finset (Fin n), x ⊆ y → v y ≤ v x)
    (h3 : ∀ x : Finset (Fin n), 3 ≤ x.card → v x = 0)
    (h2 : ∀ x : Finset (Fin n), x.card = 2 → v x ≤ 1)
    (t U : Finset (Fin n)) (hdisj : Disjoint t U)
    (ht : ∀ i ∈ t, 2 ≤ cnt v i) (hU : ∀ i ∈ U, 1 ≤ cnt v i) (hne : (t ∪ U).Nonempty) :
    2 + 2 * U.card + 3 * t.card ≤ 2 * ∑ x, v x := by
  have hpos : ∀ i ∈ t ∪ U, 1 ≤ v {i} := by
    intro i hi
    rcases Finset.mem_union.mp hi with h | h
    · exact row_single_pos v hdown i (le_trans (by norm_num) (ht i h))
    · exact row_single_pos v hdown i (hU i h)
  have hemp : 1 ≤ v ∅ := by
    obtain ⟨i, hi⟩ := hne
    exact le_trans (hpos i hi) (hdown ∅ {i} (Finset.empty_subset _))
  have hmass := row_mass v (t ∪ U)
  rw [Finset.sum_union hdisj] at hmass
  have ht3 : t.card • 3 ≤ ∑ i ∈ t, (2 * v {i} + row_D v i) := by
    apply Finset.card_nsmul_le_sum
    intro i hi
    have a1 := hpos i (Finset.mem_union_left _ hi)
    have a2 := row_cnt_split v i
    have a3 := ht i hi
    omega
  have hU1 : U.card • 1 ≤ ∑ i ∈ U, v {i} := by
    apply Finset.card_nsmul_le_sum
    intro i hi
    exact hpos i (Finset.mem_union_right _ hi)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at ht3
  have hd := row_double v h3 t
  simp only [smul_eq_mul] at ht3 hU1
  omega

theorem rowLB4 {n : ℕ} (v : Finset (Fin n) → ℕ)
    (hdown : ∀ x y : Finset (Fin n), x ⊆ y → v y ≤ v x)
    (h3 : ∀ x : Finset (Fin n), 3 ≤ x.card → v x = 0)
    (h2 : ∀ x : Finset (Fin n), x.card = 2 → v x ≤ 1)
    (i : Fin n) (hi : 2 ≤ cnt v i) : 4 ≤ ∑ x, v x := by
  have hvi := row_single_pos v hdown i (le_trans (by norm_num) hi)
  have hE := hdown ∅ {i} (Finset.empty_subset _)
  have hne0 : (∅ : Finset (Fin n)) ≠ {i} := (Finset.singleton_ne_empty i).symm
  by_cases hbig : 2 ≤ v {i}
  · have hs : ∑ x ∈ ({∅, {i}} : Finset (Finset (Fin n))), v x ≤ ∑ x, v x :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [Finset.sum_pair hne0] at hs
    omega
  · have hsplit := row_cnt_split v i
    have hD : row_D v i ≠ 0 := by omega
    unfold row_D at hD
    obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hD
    by_cases hc : i ∈ y ∧ y ≠ {i}
    swap
    · rw [if_neg hc] at hy; exact absurd rfl hy
    rw [if_pos hc] at hy
    obtain ⟨hiy, hyi⟩ := hc
    have hj : ∃ j ∈ y, j ≠ i := by
      by_contra hcon
      push_neg at hcon
      exact hyi (Finset.eq_singleton_iff_unique_mem.mpr ⟨hiy, hcon⟩)
    obtain ⟨j, hjy, hji⟩ := hj
    have hvj := hdown {j} y (Finset.singleton_subset_iff.mpr hjy)
    have n1 : (∅ : Finset (Fin n)) ≠ {j} := (Finset.singleton_ne_empty j).symm
    have n2 : (∅ : Finset (Fin n)) ≠ y := (Finset.ne_empty_of_mem hiy).symm
    have n3 : ({i} : Finset (Fin n)) ≠ {j} := fun h => hji (Finset.singleton_inj.mp h).symm
    have n4 : ({j} : Finset (Fin n)) ≠ y := by
      intro h
      rw [← h] at hiy
      exact hji (Finset.mem_singleton.mp hiy).symm
    have hs : ∑ x ∈ ({∅, {i}, {j}, y} : Finset (Finset (Fin n))), v x ≤ ∑ x, v x :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [Finset.sum_insert (by simp [hne0, n1, n2]), Finset.sum_insert (by simp [n3, Ne.symm hyi]),
      Finset.sum_pair n4] at hs
    omega

theorem row_term_le {n : ℕ} (v : Finset (Fin n) → ℕ) (i : Fin n)
    (x : Finset (Fin n)) (hx : i ∉ x) : min (v x) (v (insert i x)) ≤ cnt v i := by
  unfold cnt
  exact Finset.single_le_sum (f := fun x => min (v x) (v (insert i x))) (fun _ _ => Nat.zero_le _)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)

theorem row_two_terms {n : ℕ} (v : Finset (Fin n) → ℕ) (i : Fin n)
    (x y : Finset (Fin n)) (hxy : x ≠ y) (hx : i ∉ x) (hy : i ∉ y) :
    min (v x) (v (insert i x)) + min (v y) (v (insert i y)) ≤ cnt v i := by
  unfold cnt
  rw [← Finset.sum_pair (f := fun z => min (v z) (v (insert i z))) hxy]
  apply Finset.sum_le_sum_of_subset
  intro z hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with h | h <;> subst h <;> simp [hx, hy]

theorem row_cover {n : ℕ} (S : Finset (Fin n)) :
    ∀ (k : ℕ) (t : Finset (Fin n)), t.card = k → Disjoint t S → (2 ≤ t.card ∨ S.Nonempty ∨ t = ∅) →
    ∃ P : Finset (Finset (Fin n)), P.card ≤ (t.card + 1) / 2 ∧ (∀ p ∈ P, p ⊆ t ∪ S) ∧
      ∀ i ∈ t, ∃ j ∈ t ∪ S, j ≠ i ∧ insert i {j} ∈ P := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro t hk hd hcase
  obtain hk0 | hk1 | hk2 | hk3 | hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k := by omega
  · subst hk0
    have : t = ∅ := Finset.card_eq_zero.mp hk
    subst this
    exact ⟨∅, by simp, by simp, by simp⟩
  · subst hk1
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hk
    have hS : S.Nonempty := by
      rcases hcase with h | h | h
      · simp at h
      · exact h
      · simp at h
    obtain ⟨s, hs⟩ := hS
    have has : s ≠ a := by
      intro h
      subst h
      exact Finset.disjoint_left.mp hd (Finset.mem_singleton_self s) hs
    refine ⟨{insert a {s}}, by simp, ?_, ?_⟩
    · intro p hp
      rw [Finset.mem_singleton.mp hp]
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h <;> subst h <;> simp [hs]
    · intro i hi
      rw [Finset.mem_singleton.mp hi]
      exact ⟨s, Finset.mem_union_right _ hs, has, Finset.mem_singleton_self _⟩
  · subst hk2
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hk
    refine ⟨{insert a {b}}, by rw [hk]; simp, ?_, ?_⟩
    · intro p hp
      rw [Finset.mem_singleton.mp hp]
      exact Finset.subset_union_left
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with h | h <;> subst h
      · exact ⟨b, by simp, Ne.symm hab, Finset.mem_singleton_self _⟩
      · exact ⟨a, by simp, hab, by rw [Finset.pair_comm]; exact Finset.mem_singleton_self _⟩
  · subst hk3
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hk
    refine ⟨{insert a {b}, insert a {c}}, ?_, ?_, ?_⟩
    · rw [hk]
      exact le_trans (Finset.card_insert_le _ _) (by simp)
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with h | h <;> subst h <;> intro z hz <;>
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz <;>
        rcases hz with h | h <;> subst h <;> simp
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with h | h | h <;> subst h
      · exact ⟨b, by simp, Ne.symm hab, by simp⟩
      · exact ⟨a, by simp, hab, Finset.mem_insert.mpr (Or.inl (Finset.pair_comm _ a))⟩
      · exact ⟨a, by simp, hac, Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Finset.pair_comm _ a))⟩
  · have hpos : 0 < t.card := by omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
    have hpos2 : 0 < (t.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos2
    have hba : b ≠ a := Finset.ne_of_mem_erase hb
    have hbt : b ∈ t := Finset.mem_of_mem_erase hb
    set t' := (t.erase a).erase b with ht'
    have hc' : t'.card = k - 2 := by
      rw [ht', Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega
    have hsub : t' ⊆ t := fun z hz => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
    obtain ⟨P', hP1, hP2, hP3⟩ := ih (k - 2) (by omega) t' hc'
      (Finset.disjoint_of_subset_left hsub hd) (Or.inl (by omega))
    refine ⟨insert (insert a {b}) P', ?_, ?_, ?_⟩
    · have := Finset.card_insert_le (insert a {b}) P'
      rw [hc'] at hP1
      omega
    · intro p hp
      rcases Finset.mem_insert.mp hp with h | h
      · subst h
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with h | h <;> subst h
        · exact Finset.mem_union_left _ ha
        · exact Finset.mem_union_left _ hbt
      · exact le_trans (hP2 p h) (Finset.union_subset_union hsub (le_refl _))
    · intro i hi
      by_cases hia : i = a
      · subst hia
        exact ⟨b, Finset.mem_union_left _ hbt, hba, Finset.mem_insert_self _ _⟩
      · by_cases hib : i = b
        · subst hib
          refine ⟨a, Finset.mem_union_left _ ha, Ne.symm hba, ?_⟩
          rw [Finset.pair_comm]; exact Finset.mem_insert_self _ _
        · have hit : i ∈ t' := Finset.mem_erase.mpr ⟨hib, Finset.mem_erase.mpr ⟨hia, hi⟩⟩
          obtain ⟨j, hj1, hj2, hj3⟩ := hP3 i hit
          exact ⟨j, Finset.union_subset_union hsub (le_refl _) hj1, hj2,
            Finset.mem_insert_of_mem hj3⟩

theorem rowBuild {n : ℕ} (A t S : Finset (Fin n)) (m : ℕ)
    (htA : t ⊆ A) (hSA : S ⊆ A) (hdisj : Disjoint t S)
    (hm1 : 1 + S.card ≤ m)
    (hm2 : t.Nonempty → 4 ≤ m ∧ 1 + t.card + (t.card + 1) / 2 + S.card ≤ m) :
    ∃ v : Finset (Fin n) → ℕ, (∑ x, v x = m) ∧ (∀ x, ¬ x ⊆ A → v x = 0) ∧
      (∀ i ∈ t, 2 ≤ cnt v i) ∧ (∀ i ∈ S, 1 ≤ cnt v i) := by
  by_cases hsp : t.card = 1 ∧ S = ∅
  · obtain ⟨hc, hS⟩ := hsp
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc
    have hm4 := (hm2 (Finset.singleton_nonempty a)).1
    have hne0 : (∅ : Finset (Fin n)) ≠ {a} := (Finset.singleton_ne_empty a).symm
    refine ⟨fun x => (if x = ∅ then m - 2 else 0) + (if x = {a} then 2 else 0), ?_, ?_, ?_, ?_⟩
    · rw [Finset.sum_add_distrib]
      simp
      omega
    · intro x hx
      have h1 : x ≠ ∅ := by rintro rfl; exact hx (Finset.empty_subset _)
      have h2 : x ≠ {a} := by rintro rfl; exact hx htA
      simp [h1, h2]
    · intro i hi
      rw [Finset.mem_singleton.mp hi]
      have := row_term_le (fun x => (if x = ∅ then m - 2 else 0) + (if x = {a} then 2 else 0)) a ∅
        (Finset.notMem_empty a)
      simp [hne0] at this
      omega
    · intro i hi
      rw [hS] at hi
      simp at hi
  · have hcase : 2 ≤ t.card ∨ S.Nonempty ∨ t = ∅ := by
      by_cases h0 : t = ∅
      · exact Or.inr (Or.inr h0)
      · by_cases h1 : t.card = 1
        · exact Or.inr (Or.inl (Finset.nonempty_iff_ne_empty.mpr (fun h => hsp ⟨h1, h⟩)))
        · left
          have : t.card ≠ 0 := fun h => h0 (Finset.card_eq_zero.mp h)
          omega
    obtain ⟨P, hP1, hP2, hP3⟩ := row_cover S t.card t rfl hdisj hcase
    set K := t ∪ S with hK
    set I := K.image (fun i => ({i} : Finset (Fin n))) with hI
    have hIc : I.card = K.card := Finset.card_image_of_injective _ Finset.singleton_injective
    have hKc : K.card ≤ t.card + S.card := Finset.card_union_le _ _
    have hbound : 1 + K.card + P.card ≤ m := by
      by_cases ht0 : t.Nonempty
      · have := (hm2 ht0).2; omega
      · have : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht0
        have h0 : t.card = 0 := by rw [this]; simp
        omega
    set pad := m - (1 + K.card + P.card) with hpad
    set v : Finset (Fin n) → ℕ := fun x =>
      (if x = ∅ then 1 + pad else 0) + (if x ∈ I then 1 else 0) + (if x ∈ P then 1 else 0) with hv
    have v0 : 1 ≤ v ∅ := by simp [hv]; omega
    have vI : ∀ i ∈ K, 1 ≤ v {i} := by
      intro i hi
      have : ({i} : Finset (Fin n)) ∈ I := Finset.mem_image.mpr ⟨i, hi, rfl⟩
      simp [hv, this]
    have vP : ∀ p ∈ P, 1 ≤ v p := by
      intro p hp
      simp [hv, hp]
    refine ⟨v, ?_, ?_, ?_, ?_⟩
    · simp only [hv]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_boole,
        Finset.sum_boole]
      simp only [Finset.mem_univ, if_true, Finset.filter_mem_eq_inter, Finset.univ_inter]
      simp only [Nat.cast_id]
      omega
    · intro x hx
      have h1 : x ≠ ∅ := by rintro rfl; exact hx (Finset.empty_subset _)
      have hKA : K ⊆ A := Finset.union_subset htA hSA
      have h2 : x ∉ I := by
        intro hxI
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxI
        exact hx (Finset.singleton_subset_iff.mpr (hKA hi))
      have h3 : x ∉ P := fun hxP => hx (le_trans (hP2 x hxP) hKA)
      simp [hv, h1, h2, h3]
    · intro i hi
      obtain ⟨j, hjK, hji, hjP⟩ := hP3 i hi
      have hij : i ∉ ({j} : Finset (Fin n)) := by
        simp only [Finset.mem_singleton]; exact Ne.symm hji
      have hne : (∅ : Finset (Fin n)) ≠ {j} := (Finset.singleton_ne_empty j).symm
      have key := row_two_terms v i ∅ {j} hne (Finset.notMem_empty i) hij
      have e1 : insert i (∅ : Finset (Fin n)) = {i} := by simp
      rw [e1] at key
      have a1 := vI i (Finset.mem_union_left _ hi)
      have a2 := vI j hjK
      have a3 := vP _ hjP
      have : 1 ≤ min (v ∅) (v {i}) := le_min v0 a1
      have : 1 ≤ min (v {j}) (v (insert i {j})) := le_min a2 a3
      omega
    · intro i hi
      have key := row_term_le v i ∅ (Finset.notMem_empty i)
      have e1 : insert i (∅ : Finset (Fin n)) = {i} := by simp
      rw [e1] at key
      have a1 := vI i (Finset.mem_union_right _ hi)
      have : 1 ≤ min (v ∅) (v {i}) := le_min v0 a1
      omega

def flow_valid {n f K : ℕ} (A : Fin f → Finset (Fin n)) (d : Fin n → ℕ) :
    (Fin n × Fin K) ⊕ (Fin f × Fin n) → Prop
  | Sum.inl c => c.2.val < d c.1
  | Sum.inr e => e.2 ∈ A e.1

def flow_nb {n f K : ℕ} (A : Fin f → Finset (Fin n)) (cap tok : Fin f → ℕ) :
    (Fin n × Fin K) ⊕ (Fin f × Fin n) → Finset ((Fin f × Fin n) ⊕ ((Fin f × ℕ) ⊕ ℕ))
  | Sum.inl c => (((Finset.univ : Finset (Fin f)).filter (fun h => c.1 ∈ A h)).image
      (fun h => (h, c.1))).disjSum ∅
  | Sum.inr e => ({e} : Finset (Fin f × Fin n)).disjSum
      (((Finset.range (cap e.1)).image (fun r => (e.1, r))).disjSum (Finset.range (tok e.1)))

theorem flow_nb_inl_inl {n f K : ℕ} (A : Fin f → Finset (Fin n))
    (cap tok : Fin f → ℕ) (c : Fin n × Fin K) (p : Fin f × Fin n) :
    Sum.inl p ∈ flow_nb A cap tok (Sum.inl c) ↔ p.2 = c.1 ∧ c.1 ∈ A p.1 := by
  obtain ⟨h, i⟩ := p
  simp only [flow_nb, Finset.inl_mem_disjSum, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨h', h1, rfl, rfl⟩
    exact ⟨rfl, h1⟩
  · rintro ⟨rfl, h1⟩
    exact ⟨h, h1, rfl, rfl⟩

theorem flow_nb_inl_inr {n f K : ℕ} (A : Fin f → Finset (Fin n))
    (cap tok : Fin f → ℕ) (c : Fin n × Fin K) (y : (Fin f × ℕ) ⊕ ℕ) :
    Sum.inr y ∉ flow_nb A cap tok (Sum.inl c) := by
  simp [flow_nb]

theorem flow_nb_inr {n f K : ℕ} (A : Fin f → Finset (Fin n))
    (cap tok : Fin f → ℕ) (e : Fin f × Fin n)
    (x : (Fin f × Fin n) ⊕ ((Fin f × ℕ) ⊕ ℕ)) :
    x ∈ flow_nb (K := K) A cap tok (Sum.inr e) ↔ x = Sum.inl e ∨
      (∃ r < cap e.1, x = Sum.inr (Sum.inl (e.1, r))) ∨ ∃ j < tok e.1, x = Sum.inr (Sum.inr j) := by
  rcases x with p | (p | j)
  · simp [flow_nb]
  · obtain ⟨h, r⟩ := p
    simp only [flow_nb, Finset.inr_mem_disjSum, Finset.inl_mem_disjSum, Finset.mem_image,
      Finset.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨r', hr, rfl, rfl⟩
      exact Or.inr (Or.inl ⟨_, hr, rfl⟩)
    · rintro (h1 | ⟨r', hr, h1⟩ | ⟨j, _, h1⟩)
      · cases h1
      · cases h1
        exact ⟨_, hr, rfl, rfl⟩
      · cases h1
  · simp [flow_nb]

theorem flow_hall {n f K : ℕ} (A : Fin f → Finset (Fin n)) (d : Fin n → ℕ)
    (cap tok : Fin f → ℕ)
    (hyp : ∀ (T : Finset (Fin n)) (R : Finset (Fin f)),
      ∑ i ∈ T, d i ≤ ∑ h ∈ Rᶜ, (A h ∩ T).card + ∑ h ∈ R, cap h + R.sup tok)
    (s : Finset ((Fin n × Fin K) ⊕ (Fin f × Fin n))) (hs : ∀ x ∈ s, flow_valid A d x) :
    s.card ≤ (s.biUnion (flow_nb A cap tok)).card := by
  set C := s.toLeft with hCdef
  set U := s.toRight with hUdef
  set T := C.image Prod.fst with hTdef
  set R := U.image Prod.fst with hRdef
  have hC : C.card ≤ ∑ i ∈ T, d i := by
    have hsub : C ⊆ T.biUnion (fun i => ((Finset.univ : Finset (Fin K)).filter
        (fun k => k.val < d i)).image (fun k => (i, k))) := by
      intro c hc
      rw [Finset.mem_biUnion]
      refine ⟨c.1, Finset.mem_image_of_mem _ hc, ?_⟩
      rw [Finset.mem_image]
      refine ⟨c.2, ?_, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have := hs (Sum.inl c) (Finset.mem_toLeft.1 hc)
      exact this
    refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
    refine Finset.sum_le_sum fun i _ => (Finset.card_image_le).trans ?_
    have := Finset.card_le_card_of_injOn (fun k : Fin K => k.val)
      (s := (Finset.univ : Finset (Fin K)).filter (fun k => k.val < d i))
      (t := Finset.range (d i))
      (fun k hk => by
        have := (Finset.mem_filter.1 hk).2
        simpa using this)
      (fun a _ b _ hab => Fin.ext hab)
    simpa using this
  set E := (Finset.univ : Finset (Fin f)).biUnion (fun h => (A h ∩ T).image (fun i => (h, i)))
    with hEdef
  have hE : E.card = ∑ h, (A h ∩ T).card := by
    rw [hEdef, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun h _ => ?_
      exact Finset.card_image_of_injective _ (fun a b hab => (Prod.mk.inj hab).2)
    · intro h _ h' _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp hp'
      rw [Finset.mem_image] at hp hp'
      obtain ⟨i, _, rfl⟩ := hp
      obtain ⟨i', _, hi'⟩ := hp'
      exact hne (Prod.mk.inj hi').1.symm
  have hEU : (E ∩ U).card ≤ ∑ h ∈ R, (A h ∩ T).card := by
    have hsub : E ∩ U ⊆ R.biUnion (fun h => (A h ∩ T).image (fun i => (h, i))) := by
      intro p hp
      rw [Finset.mem_inter] at hp
      obtain ⟨hpE, hpU⟩ := hp
      rw [hEdef, Finset.mem_biUnion] at hpE
      obtain ⟨h, _, hp⟩ := hpE
      rw [Finset.mem_biUnion]
      refine ⟨h, ?_, hp⟩
      rw [Finset.mem_image] at hp
      obtain ⟨i, _, rfl⟩ := hp
      exact Finset.mem_image_of_mem _ hpU
    refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
    exact Finset.sum_le_sum fun h _ => Finset.card_image_le
  set P2 := R.biUnion (fun h => (Finset.range (cap h)).image (fun r => (h, r))) with hP2def
  have hP2 : P2.card = ∑ h ∈ R, cap h := by
    rw [hP2def, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.card_image_of_injective _ (fun a b hab => (Prod.mk.inj hab).2)]
      exact Finset.card_range _
    · intro h _ h' _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp hp'
      rw [Finset.mem_image] at hp hp'
      obtain ⟨i, _, rfl⟩ := hp
      obtain ⟨i', _, hi'⟩ := hp'
      exact hne (Prod.mk.inj hi').1.symm
  have hsub : (E ∪ U).disjSum (P2.disjSum (Finset.range (R.sup tok))) ⊆
      s.biUnion (flow_nb A cap tok) := by
    intro x hx
    rw [Finset.mem_biUnion]
    rcases x with p | (p | j)
    · rw [Finset.inl_mem_disjSum, Finset.mem_union] at hx
      rcases hx with hpE | hpU
      · rw [hEdef, Finset.mem_biUnion] at hpE
        obtain ⟨h, _, hp⟩ := hpE
        rw [Finset.mem_image] at hp
        obtain ⟨i, hi, rfl⟩ := hp
        rw [Finset.mem_inter] at hi
        obtain ⟨c, hc, hci⟩ := Finset.mem_image.1 hi.2
        refine ⟨Sum.inl c, Finset.mem_toLeft.1 hc, ?_⟩
        rw [flow_nb_inl_inl]
        exact ⟨hci.symm, hci ▸ hi.1⟩
      · refine ⟨Sum.inr p, Finset.mem_toRight.1 hpU, ?_⟩
        rw [flow_nb_inr]
        exact Or.inl rfl
    · rw [Finset.inr_mem_disjSum, Finset.inl_mem_disjSum, hP2def, Finset.mem_biUnion] at hx
      obtain ⟨h, hR, hp⟩ := hx
      rw [Finset.mem_image] at hp
      obtain ⟨r, hr, rfl⟩ := hp
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hR
      refine ⟨Sum.inr u, Finset.mem_toRight.1 hu, ?_⟩
      rw [flow_nb_inr]
      exact Or.inr (Or.inl ⟨r, Finset.mem_range.1 hr, rfl⟩)
    · rw [Finset.inr_mem_disjSum, Finset.inr_mem_disjSum, Finset.mem_range,
        Finset.lt_sup_iff] at hx
      obtain ⟨h, hR, hj⟩ := hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hR
      refine ⟨Sum.inr u, Finset.mem_toRight.1 hu, ?_⟩
      rw [flow_nb_inr]
      exact Or.inr (Or.inr ⟨j, hj, rfl⟩)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_disjSum, Finset.card_disjSum, Finset.card_range, hP2] at hcard
  have hs1 : s.card = C.card + U.card := (Finset.card_toLeft_add_card_toRight).symm
  have hui := Finset.card_union_add_card_inter E U
  have hsplit := Finset.sum_add_sum_compl R (fun h => (A h ∩ T).card)
  have hh := hyp T R
  omega

theorem flow {n f : ℕ} (A : Fin f → Finset (Fin n)) (d : Fin n → ℕ)
    (cap tok : Fin f → ℕ)
    (hyp : ∀ (T : Finset (Fin n)) (R : Finset (Fin f)),
      ∑ i ∈ T, d i ≤ ∑ h ∈ Rᶜ, (A h ∩ T).card + ∑ h ∈ R, cap h + R.sup tok) :
    ∃ (S : Fin f → Finset (Fin n)) (G : Fin f → Finset ℕ),
      (∀ h, S h ⊆ A h) ∧ (∀ h i, i ∈ S h → 0 < d i) ∧
      (∀ i, d i ≤ (Finset.univ.filter (fun h => i ∈ S h)).card) ∧
      (∀ h, G h ⊆ Finset.range (tok h)) ∧ (∀ h k, h ≠ k → Disjoint (G h) (G k)) ∧
      (∀ h, (S h).card ≤ cap h + (G h).card) := by
  set K := 1 + ∑ i, d i with hK
  have hdK : ∀ i, d i < K := fun i => by
    have := Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hH := (Finset.all_card_le_biUnion_card_iff_existsInjective'
    (fun x : {x : (Fin n × Fin K) ⊕ (Fin f × Fin n) // flow_valid A d x} =>
      flow_nb A cap tok x.1)).1
    (fun s => by
      have h1 := flow_hall A d cap tok hyp (s.map (Function.Embedding.subtype _)) (by
        intro x hx
        obtain ⟨y, _, rfl⟩ := Finset.mem_map.1 hx
        exact y.2)
      rw [Finset.card_map] at h1
      convert h1 using 2
      ext z
      simp [Finset.mem_biUnion])
  obtain ⟨g, ginj, gmem⟩ := hH
  let gL : (Fin n × Fin K) ⊕ (Fin f × Fin n) → (Fin f × Fin n) ⊕ ((Fin f × ℕ) ⊕ ℕ) :=
    fun x => @dite _ (flow_valid A d x) (Classical.dec _) (fun hx => g ⟨x, hx⟩)
      (fun _ => Sum.inr (Sum.inr 0))
  have gLv : ∀ x (hx : flow_valid A d x), gL x = g ⟨x, hx⟩ := fun x hx => dif_pos hx
  have gLinj : ∀ x y, flow_valid A d x → flow_valid A d y → gL x = gL y → x = y := by
    intro x y hx hy hxy
    rw [gLv x hx, gLv y hy] at hxy
    exact congrArg Subtype.val (ginj hxy)
  have gLmem : ∀ x, flow_valid A d x → gL x ∈ flow_nb A cap tok x := fun x hx => by
    rw [gLv x hx]
    exact gmem ⟨x, hx⟩
  have hSA : ∀ h i, (∃ k : Fin K, k.val < d i ∧ gL (Sum.inl (i, k)) = Sum.inl (h, i)) →
      i ∈ A h := by
    rintro h i ⟨k, hk, he⟩
    have := gLmem (Sum.inl (i, k)) hk
    rw [he, flow_nb_inl_inl] at this
    exact this.2
  refine ⟨fun h => (Finset.univ : Finset (Fin n)).filter
      (fun i => ∃ k : Fin K, k.val < d i ∧ gL (Sum.inl (i, k)) = Sum.inl (h, i)),
    fun h => (Finset.range (tok h)).filter
      (fun j => ∃ i, i ∈ A h ∧ gL (Sum.inr (h, i)) = Sum.inr (Sum.inr j)),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h i hi
    exact hSA h i (Finset.mem_filter.1 hi).2
  · intro h i hi
    obtain ⟨k, hk, _⟩ := (Finset.mem_filter.1 hi).2
    omega
  · intro i
    have hcardF : ((Finset.univ : Finset (Fin K)).filter (fun k => k.val < d i)).card = d i := by
      rw [← Finset.card_map Fin.valEmbedding]
      have : ((Finset.univ : Finset (Fin K)).filter (fun k => k.val < d i)).map Fin.valEmbedding =
          Finset.range (d i) := by
        ext x
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.valEmbedding_apply, Finset.mem_range]
        constructor
        · rintro ⟨a, ha, rfl⟩
          exact ha
        · intro hx
          exact ⟨⟨x, by have := hdK i; omega⟩, hx, rfl⟩
      rw [this, Finset.card_range]
    have hle := Finset.card_le_card_of_injOn (fun k : Fin K => gL (Sum.inl (i, k)))
      (s := (Finset.univ : Finset (Fin K)).filter (fun k => k.val < d i))
      (t := ((Finset.univ : Finset (Fin f)).filter (fun h => i ∈ (Finset.univ : Finset (Fin n)).filter
        (fun i => ∃ k : Fin K, k.val < d i ∧ gL (Sum.inl (i, k)) = Sum.inl (h, i)))).image
        (fun h => (Sum.inl (h, i) : (Fin f × Fin n) ⊕ ((Fin f × ℕ) ⊕ ℕ))))
      (by
        intro k hk
        have hk' : k.val < d i := (Finset.mem_filter.1 hk).2
        have hm := gLmem (Sum.inl (i, k)) hk'
        simp only [Finset.coe_image, Finset.coe_filter, Set.mem_image, Set.mem_ofPred_eq,
          Finset.mem_univ, true_and, Finset.mem_filter]
        rcases hv : gL (Sum.inl (i, k)) with p | y
        · rw [hv, flow_nb_inl_inl] at hm
          obtain ⟨h, i'⟩ := p
          obtain ⟨hp1, _⟩ := hm
          simp only at hp1
          subst hp1
          exact ⟨h, ⟨k, hk', hv⟩, rfl⟩
        · rw [hv] at hm
          exact absurd hm (flow_nb_inl_inr A cap tok _ _))
      (by
        intro a ha b hb hab
        have := gLinj (Sum.inl (i, a)) (Sum.inl (i, b)) (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2 hab
        exact (Prod.mk.inj (Sum.inl.inj this)).2)
    rw [hcardF] at hle
    exact hle.trans Finset.card_image_le
  · intro h
    exact Finset.filter_subset _ _
  · intro h k hne
    rw [Finset.disjoint_left]
    intro j hj hj'
    obtain ⟨i, hi, e1⟩ := (Finset.mem_filter.1 hj).2
    obtain ⟨i', hi', e2⟩ := (Finset.mem_filter.1 hj').2
    have := gLinj (Sum.inr (h, i)) (Sum.inr (k, i')) hi hi' (e1.trans e2.symm)
    exact hne (Prod.mk.inj (Sum.inr.inj this)).1
  · intro h
    have hle := Finset.card_le_card_of_injOn (fun i => gL (Sum.inr (h, i)))
      (s := (Finset.univ : Finset (Fin n)).filter
        (fun i => ∃ k : Fin K, k.val < d i ∧ gL (Sum.inl (i, k)) = Sum.inl (h, i)))
      (t := ((Finset.range (cap h)).image
          (fun r => (Sum.inr (Sum.inl (h, r)) : (Fin f × Fin n) ⊕ ((Fin f × ℕ) ⊕ ℕ)))) ∪
        ((Finset.range (tok h)).filter
          (fun j => ∃ i, i ∈ A h ∧ gL (Sum.inr (h, i)) = Sum.inr (Sum.inr j))).image
          (fun j => (Sum.inr (Sum.inr j) : (Fin f × Fin n) ⊕ ((Fin f × ℕ) ⊕ ℕ))))
      (by
        intro i hi
        have hiS := (Finset.mem_filter.1 hi).2
        have hiA := hSA h i hiS
        obtain ⟨k, hk, hke⟩ := hiS
        have hm := gLmem (Sum.inr (h, i)) hiA
        rw [flow_nb_inr] at hm
        simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
          Finset.mem_coe]
        rcases hm with e | ⟨r, hr, e⟩ | ⟨j, hj, e⟩
        · exfalso
          have := gLinj (Sum.inl (i, k)) (Sum.inr (h, i)) hk hiA (hke.trans e.symm)
          cases this
        · exact Or.inl ⟨r, Finset.mem_range.2 hr, e.symm⟩
        · refine Or.inr ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, i, hiA, e⟩, e.symm⟩)
      (by
        intro a ha b hb hab
        have := gLinj (Sum.inr (h, a)) (Sum.inr (h, b)) (hSA h a (Finset.mem_filter.1 ha).2) (hSA h b (Finset.mem_filter.1 hb).2) hab
        exact (Prod.mk.inj (Sum.inr.inj this)).2)
    refine hle.trans ((Finset.card_union_le _ _).trans ?_)
    have h1 := (Finset.card_image_le (s := Finset.range (cap h))
      (f := fun r => (Sum.inr (Sum.inl (h, r)) : (Fin f × Fin n) ⊕ ((Fin f × ℕ) ⊕ ℕ))))
    rw [Finset.card_range] at h1
    exact Nat.add_le_add h1 Finset.card_image_le

def remQf {n f : ℕ} (twice : Fin f → Finset (Fin n)) (q : Fin n → ℕ)
    (i : Fin n) : ℕ :=
  if i ∈ (Finset.univ : Finset (Fin f)).biUnion twice then 0 else q i

def coref {n f : ℕ} (twice : Fin f → Finset (Fin n)) (h : Fin f) : ℕ :=
  1 + (twice h).card + ((twice h).card + 1) / 2

def fmf {n f : ℕ} (M : Fin f → ℕ) (twice : Fin f → Finset (Fin n))
    (h : Fin f) : ℕ :=
  if (twice h).Nonempty then max (M h) (max 4 (coref twice h)) else M h

def freef {n f : ℕ} (M : Fin f → ℕ) (twice : Fin f → Finset (Fin n))
    (h : Fin f) : ℕ :=
  fmf M twice h - coref twice h

def capf {n f : ℕ} (axes : Fin f → Finset (Fin n)) (price M : Fin f → ℕ)
    (twice : Fin f → Finset (Fin n)) (s : ℕ) (T : Finset (Fin n)) (h : Fin f) : ℕ :=
  if price h ≤ s then (axes h ∩ T).card else min (freef M twice h) (axes h ∩ T).card

def gapf {n f : ℕ} (axes : Fin f → Finset (Fin n)) (price M : Fin f → ℕ)
    (q : Fin n → ℕ) (twice : Fin f → Finset (Fin n)) (s : ℕ) : ℕ :=
  (Finset.univ : Finset (Finset (Fin n))).sup (fun T =>
    T.sum (remQf twice q) - ∑ h : Fin f, capf axes price M twice s T h)

theorem dc {n f : ℕ} (T : Finset (Fin n)) (X : Fin f → Finset (Fin n)) :
    ∑ i ∈ T, ((Finset.univ : Finset (Fin f)).filter (fun h => i ∈ X h)).card =
      ∑ h : Fin f, (X h ∩ T).card := by
  have e1 : ∀ i, ((Finset.univ : Finset (Fin f)).filter (fun h => i ∈ X h)).card =
      ∑ h : Fin f, (if i ∈ X h then 1 else 0) := fun i => by
    rw [Finset.card_filter]
  have e2 : ∀ h, (X h ∩ T).card = ∑ i ∈ T, (if i ∈ X h then 1 else 0) := fun h => by
    rw [← Finset.card_filter]
    congr 1
    ext i
    simp only [Finset.mem_inter, Finset.mem_filter]
    tauto
  simp only [e1, e2]
  exact Finset.sum_comm

theorem layer {f : ℕ} (price e : Fin f → ℕ) :
    ∑ h : Fin f, price h * e h =
      ∑ s ∈ Finset.range ((Finset.univ : Finset (Fin f)).sup price),
        ∑ h : Fin f, (if s < price h then e h else 0) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  congr 1
  have hp : price h ≤ (Finset.univ : Finset (Fin f)).sup price :=
    Finset.le_sup (f := price) (Finset.mem_univ h)
  have : (Finset.range ((Finset.univ : Finset (Fin f)).sup price)).filter (fun s => s < price h) =
      Finset.range (price h) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [this, Finset.card_range]

theorem cnt_zero_of_not_mem {n : ℕ} (v : Finset (Fin n) → ℕ)
    (A : Finset (Fin n)) (hsupp : ∀ x, ¬ x ⊆ A → v x = 0) (i : Fin n) (hi : i ∉ A) :
    cnt v i = 0 := by
  unfold cnt
  refine Finset.sum_eq_zero fun x _ => ?_
  have : ¬ insert i x ⊆ A := fun hs => hi (hs (Finset.mem_insert_self i x))
  rw [hsupp _ this]
  exact Nat.min_zero _

theorem dirA {n f : ℕ} (axes : Fin f → Finset (Fin n))
    (M price : Fin f → ℕ) (q : Fin n → ℕ) (b : ℕ) (hM : ∀ h, 0 < M h) (hq : ∀ i, q i ≤ 2)
    (v : Fin f → Finset (Fin n) → ℕ) (hsupp : ∀ h x, ¬ x ⊆ axes h → v h x = 0)
    (hmass : ∀ h, M h ≤ ∑ x, v h x)
    (hcount : ∀ i, q i ≤ ∑ h, cnt (v h) i)
    (hcost : ∑ h, price h * ((∑ x, v h x) - M h) ≤ b)
    (hdown : ∀ h (x y : Finset (Fin n)), x ⊆ y → v h y ≤ v h x)
    (h3 : ∀ h (x : Finset (Fin n)), 3 ≤ x.card → v h x = 0)
    (h2 : ∀ h (x : Finset (Fin n)), x.card = 2 → v h x ≤ 1) :
    ∃ twice : Fin f → Finset (Fin n),
      (∀ h, twice h ⊆ axes h) ∧ (∀ h, ∀ i ∈ twice h, q i = 2) ∧
      (∀ h k, h ≠ k → Disjoint (twice h) (twice k)) ∧
      (∀ i, remQf twice q i ≤ ((Finset.univ : Finset (Fin f)).filter (fun h => i ∈ axes h)).card) ∧
      ∑ h, price h * (fmf M twice h - M h) +
        (Finset.range ((Finset.univ : Finset (Fin f)).sup price)).sum
          (gapf axes price M q twice) ≤ b := by
  set c : Fin f → Fin n → ℕ := fun h i => cnt (v h) i with hc
  set twice : Fin f → Finset (Fin n) := fun h => (Finset.univ : Finset (Fin n)).filter
    (fun i => q i = 2 ∧ 2 ≤ c h i ∧ ∀ h', h' < h → c h' i < 2) with htw
  have hcax : ∀ h i, 1 ≤ c h i → i ∈ axes h := by
    intro h i hci
    by_cases hn : i ∈ axes h
    · exact hn
    · exfalso
      have h0 : c h i = 0 := cnt_zero_of_not_mem (v h) (axes h) (hsupp h) i hn
      rw [h0] at hci
      exact Nat.not_succ_le_zero 0 hci
  have hused : ∀ i, i ∈ (Finset.univ : Finset (Fin f)).biUnion twice ↔ q i = 2 ∧ ∃ h, 2 ≤ c h i := by
    intro i
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, htw, Finset.mem_filter]
    constructor
    · rintro ⟨h, hq2, h2c, _⟩
      exact ⟨hq2, h, h2c⟩
    · rintro ⟨hq2, h, h2c⟩
      obtain ⟨h0, hh0, hmin⟩ := Finset.exists_min_image
        ((Finset.univ : Finset (Fin f)).filter (fun h => 2 ≤ c h i)) id ⟨h, by simp [h2c]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, id] at hh0 hmin
      refine ⟨h0, hq2, hh0, fun h' hlt => ?_⟩
      by_contra hn
      have := hmin h' (by omega)
      exact absurd hlt (not_lt.mpr this)
  set used := (Finset.univ : Finset (Fin f)).biUnion twice with hus
  set act : Fin f → Finset (Fin n) := fun h => (Finset.univ : Finset (Fin n)).filter
    (fun i => i ∉ used ∧ 1 ≤ c h i) with hact
  have hK1 : ∀ i, remQf twice q i ≤ ((Finset.univ : Finset (Fin f)).filter (fun h => i ∈ act h)).card := by
    intro i
    unfold remQf
    split_ifs with hiu
    · exact Nat.zero_le _
    · have hcnt := hcount i
      have hsub : ((Finset.univ : Finset (Fin f)).filter (fun h => 1 ≤ c h i)) =
          ((Finset.univ : Finset (Fin f)).filter (fun h => i ∈ act h)) := by
        ext h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hact]
        constructor
        · intro h1; exact ⟨hiu, h1⟩
        · intro h1; exact h1.2
      rw [← hsub]
      by_cases hq2 : q i = 2
      · have hall : ∀ h, c h i ≤ 1 := by
          intro h
          by_contra hn
          exact hiu ((hused i).2 ⟨hq2, h, by omega⟩)
        calc q i ≤ ∑ h, c h i := hcnt
          _ ≤ ∑ h ∈ (Finset.univ : Finset (Fin f)).filter (fun h => 1 ≤ c h i), 1 := by
              rw [Finset.sum_filter]
              refine Finset.sum_le_sum fun h _ => ?_
              have := hall h
              split_ifs <;> omega
          _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      · have hq1 : q i ≤ 1 := by have := hq i; omega
        rcases Nat.eq_zero_or_pos (q i) with h0 | hpos
        · omega
        · have : ∃ h, 1 ≤ c h i := by
            by_contra hn
            push_neg at hn
            have : ∑ h, cnt (v h) i = 0 := Finset.sum_eq_zero fun h _ => by
              have := hn h
              simp only [hc] at this
              omega
            omega
          obtain ⟨h, hh⟩ := this
          have : 0 < ((Finset.univ : Finset (Fin f)).filter (fun h => 1 ≤ c h i)).card :=
            Finset.card_pos.mpr ⟨h, by simp [hh]⟩
          omega
  have hactax : ∀ h, act h ⊆ axes h := by
    intro h i hi
    simp only [hact, Finset.mem_filter] at hi
    exact hcax h i hi.2.2
  have htwax : ∀ h, twice h ⊆ axes h := by
    intro h i hi
    simp only [htw, Finset.mem_filter] at hi
    exact hcax h i (by omega)
  have hdisjta : ∀ h, Disjoint (twice h) (act h) := by
    intro h
    rw [Finset.disjoint_left]
    intro i hi hia
    simp only [hact, Finset.mem_filter] at hia
    exact hia.2.1 (Finset.mem_biUnion.mpr ⟨h, Finset.mem_univ _, hi⟩)
  have hrow : ∀ h (U : Finset (Fin n)), U ⊆ act h → U.card + coref twice h ≤ ∑ x, v h x ∨
      ((twice h) = ∅ ∧ U = ∅) := by
    intro h U hU
    by_cases hne : (twice h ∪ U).Nonempty
    · left
      have hd : Disjoint (twice h) U := Finset.disjoint_of_subset_right hU (hdisjta h)
      have h2t : ∀ i ∈ twice h, 2 ≤ cnt (v h) i := by
        intro i hi
        simp only [htw, Finset.mem_filter] at hi
        exact hi.2.2.1
      have h1U : ∀ i ∈ U, 1 ≤ cnt (v h) i := by
        intro i hi
        have := hU hi
        simp only [hact, Finset.mem_filter] at this
        exact this.2.2
      have := rowLB (v h) (hdown h) (h3 h) (h2 h) (twice h) U hd h2t h1U hne
      unfold coref
      omega
    · right
      rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hne
      exact hne
  have hfm : ∀ h, fmf M twice h ≤ ∑ x, v h x := by
    intro h
    unfold fmf
    split_ifs with hne
    · obtain ⟨i, hi⟩ := hne
      have h4 : 4 ≤ ∑ x, v h x := by
        have hi' := hi
        simp only [htw, Finset.mem_filter] at hi'
        exact rowLB4 (v h) (hdown h) (h3 h) (h2 h) i hi'.2.2.1
      have hcr := hrow h ∅ (Finset.empty_subset _)
      rcases hcr with hcr | hcr
      · simp only [Finset.card_empty, zero_add] at hcr
        have := hmass h
        omega
      · rw [hcr.1] at hi
        simp at hi
    · exact hmass h
  have hcore_fm : ∀ h, coref twice h ≤ fmf M twice h := by
    intro h
    unfold fmf coref
    split_ifs with hne
    · omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne]
      have := hM h
      simp only [Finset.card_empty]
      omega
  set e : Fin f → ℕ := fun h => (∑ x, v h x) - fmf M twice h with he
  have hgap : ∀ s, gapf axes price M q twice s ≤ ∑ h : Fin f, (if s < price h then e h else 0) := by
    intro s
    unfold gapf
    refine Finset.sup_le fun T _ => ?_
    rw [tsub_le_iff_right]
    calc T.sum (remQf twice q) ≤ ∑ i ∈ T, ((Finset.univ : Finset (Fin f)).filter (fun h => i ∈ act h)).card :=
          Finset.sum_le_sum fun i _ => hK1 i
      _ = ∑ h : Fin f, (act h ∩ T).card := dc T act
      _ ≤ ∑ h : Fin f, ((if s < price h then e h else 0) + capf axes price M twice s T h) := by
          refine Finset.sum_le_sum fun h _ => ?_
          have hsub : act h ∩ T ⊆ act h := Finset.inter_subset_left
          have ha : (act h ∩ T).card ≤ (axes h ∩ T).card :=
            Finset.card_le_card (Finset.inter_subset_inter_right (hactax h))
          have hr := hrow h (act h ∩ T) hsub
          have hf := hfm h
          have hcf := hcore_fm h
          unfold capf freef
          simp only [he]
          rcases hr with hr | hr
          · split_ifs <;> omega
          · rw [hr.2, Finset.card_empty]
            exact Nat.zero_le _
      _ = _ := by rw [Finset.sum_add_distrib]
  refine ⟨twice, htwax, ?_, ?_, ?_, ?_⟩
  · intro h i hi
    simp only [htw, Finset.mem_filter] at hi
    exact hi.2.1
  · intro h k hhk
    rw [Finset.disjoint_left]
    intro i hi hk
    simp only [htw, Finset.mem_filter] at hi hk
    rcases lt_or_gt_of_ne hhk with hlt | hlt
    · have := hk.2.2.2 h hlt
      omega
    · have := hi.2.2.2 k hlt
      omega
  · intro i
    refine le_trans (hK1 i) (Finset.card_le_card ?_)
    intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    exact hactax h hh
  · have hsplit : ∀ h, price h * ((∑ x, v h x) - M h) =
        price h * (fmf M twice h - M h) + price h * e h := by
      intro h
      rw [← Nat.mul_add]
      congr 1
      have := hfm h
      have : M h ≤ fmf M twice h := by
        unfold fmf
        split_ifs
        · exact le_max_left _ _
        · exact le_refl _
      simp only [he]
      omega
    have hsum : ∑ h, price h * ((∑ x, v h x) - M h) =
        ∑ h, price h * (fmf M twice h - M h) + ∑ h, price h * e h := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun h _ => hsplit h
    have hl := layer price e
    have hg : (Finset.range ((Finset.univ : Finset (Fin f)).sup price)).sum (gapf axes price M q twice) ≤
        ∑ h, price h * e h := by
      rw [hl]
      exact Finset.sum_le_sum fun s _ => hgap s
    omega

theorem gap_anti {n f : ℕ} (axes : Fin f → Finset (Fin n)) (price M : Fin f → ℕ)
    (q : Fin n → ℕ) (twice : Fin f → Finset (Fin n)) (s s' : ℕ) (hss : s ≤ s') :
    gapf axes price M q twice s' ≤ gapf axes price M q twice s := by
  unfold gapf
  refine Finset.sup_le fun T hT => le_trans ?_ (Finset.le_sup (f := fun T =>
    T.sum (remQf twice q) - ∑ h : Fin f, capf axes price M twice s T h) hT)
  refine Nat.sub_le_sub_left (Finset.sum_le_sum fun h _ => ?_) _
  unfold capf
  split_ifs with h1 h2 h2
  · exact le_refl _
  · omega
  · exact min_le_right _ _
  · exact le_refl _

theorem dirB {n f : ℕ} (axes : Fin f → Finset (Fin n))
    (M price : Fin f → ℕ) (q : Fin n → ℕ) (b : ℕ) (hM : ∀ h, 0 < M h) (hq : ∀ i, q i ≤ 2)
    (twice : Fin f → Finset (Fin n))
    (htwax : ∀ h, twice h ⊆ axes h) (htq : ∀ h, ∀ i ∈ twice h, q i = 2)
    (hdisj : ∀ h k, h ≠ k → Disjoint (twice h) (twice k))
    (hdeg : ∀ i, remQf twice q i ≤ ((Finset.univ : Finset (Fin f)).filter (fun h => i ∈ axes h)).card)
    (hb : ∑ h, price h * (fmf M twice h - M h) +
        (Finset.range ((Finset.univ : Finset (Fin f)).sup price)).sum
          (gapf axes price M q twice) ≤ b) :
    ∃ w : Fin f → Finset (Fin n) → ℕ, (∀ h x, ¬ x ⊆ axes h → w h x = 0) ∧
      (∀ h, M h ≤ ∑ x, w h x) ∧ (∀ i, q i ≤ ∑ h, cnt (w h) i) ∧
      ∑ h, price h * ((∑ x, w h x) - M h) ≤ b := by
  set d : Fin n → ℕ := remQf twice q with hd
  set BIG : ℕ := ∑ i, d i with hBIG
  set gap : ℕ → ℕ := gapf axes price M q twice with hgap
  set tok : Fin f → ℕ := fun h => if price h = 0 then BIG else gap (price h - 1) with htok
  have hsumdeg : ∀ T : Finset (Fin n), ∑ i ∈ T, d i ≤ ∑ h : Fin f, (axes h ∩ T).card := by
    intro T
    rw [← dc T axes]
    exact Finset.sum_le_sum fun i _ => hdeg i
  have hyp : ∀ (T : Finset (Fin n)) (R : Finset (Fin f)),
      ∑ i ∈ T, d i ≤ ∑ h ∈ Rᶜ, (axes h ∩ T).card + ∑ h ∈ R, freef M twice h + R.sup tok := by
    intro T R
    by_cases hR : R = ∅
    · subst hR
      simp only [Finset.compl_empty, Finset.sum_empty, Finset.sup_empty, add_zero]
      exact hsumdeg T
    by_cases hz : ∃ h ∈ R, price h = 0
    · obtain ⟨h0, hh0, hp0⟩ := hz
      have h1 : tok h0 ≤ R.sup tok := Finset.le_sup (f := tok) hh0
      have h2 : tok h0 = BIG := by simp only [htok, hp0, if_true]
      have h3 : ∑ i ∈ T, d i ≤ BIG := Finset.sum_le_sum_of_subset (Finset.subset_univ T)
      omega
    · push_neg at hz
      obtain ⟨h0, hh0, hmin⟩ := Finset.exists_min_image R price (Finset.nonempty_iff_ne_empty.mpr hR)
      have hp0 := hz h0 hh0
      set s := price h0 - 1 with hs
      have h1 : tok h0 ≤ R.sup tok := Finset.le_sup (f := tok) hh0
      have h2 : tok h0 = gap s := by
        show (if price h0 = 0 then BIG else gap (price h0 - 1)) = gap s
        rw [if_neg hp0]
      have h3 : ∑ i ∈ T, d i - ∑ h : Fin f, capf axes price M twice s T h ≤ gap s := by
        simp only [hgap]
        unfold gapf
        exact Finset.le_sup (f := fun T =>
          T.sum (remQf twice q) - ∑ h : Fin f, capf axes price M twice s T h) (Finset.mem_univ T)
      have h4 : ∑ h : Fin f, capf axes price M twice s T h ≤
          ∑ h ∈ Rᶜ, (axes h ∩ T).card + ∑ h ∈ R, freef M twice h := by
        rw [← Finset.sum_add_sum_compl R, add_comm]
        refine add_le_add (Finset.sum_le_sum fun h _ => ?_) (Finset.sum_le_sum fun h hh => ?_)
        · unfold capf
          split_ifs
          · exact le_refl _
          · exact min_le_right _ _
        · unfold capf
          have := hmin h hh
          split_ifs with hc
          · omega
          · exact min_le_left _ _
      omega
  obtain ⟨S, G, hSA, hSd, hSi, hGt, hGd, hSG⟩ := flow axes d (freef M twice) tok hyp
  have hSt : ∀ h, Disjoint (twice h) (S h) := by
    intro h
    rw [Finset.disjoint_left]
    intro i hit his
    have := hSd h i his
    simp only [hd, remQf] at this
    rw [if_pos (Finset.mem_biUnion.mpr ⟨h, Finset.mem_univ _, hit⟩)] at this
    exact lt_irrefl 0 this
  set m : Fin f → ℕ := fun h => fmf M twice h + ((S h).card - freef M twice h) with hm
  have hbuild : ∀ h, ∃ v : Finset (Fin n) → ℕ, (∑ x, v x = m h) ∧ (∀ x, ¬ x ⊆ axes h → v x = 0) ∧
      (∀ i ∈ twice h, 2 ≤ cnt v i) ∧ (∀ i ∈ S h, 1 ≤ cnt v i) := by
    intro h
    refine rowBuild (axes h) (twice h) (S h) (m h) (htwax h) (hSA h) (hSt h) ?_ ?_
    · simp only [hm]
      unfold freef fmf coref
      have := hM h
      split_ifs with hne
      · omega
      · simp only [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        omega
    · intro hne
      simp only [hm]
      unfold freef fmf coref
      rw [if_pos hne]
      omega
  choose w hwm hws hwt hwS using hbuild
  refine ⟨w, hws, ?_, ?_, ?_⟩
  · intro h
    rw [hwm h]
    simp only [hm]
    unfold fmf
    split_ifs
    · have := le_max_left (M h) (max 4 (coref twice h))
      omega
    · omega
  · intro i
    by_cases hiu : i ∈ (Finset.univ : Finset (Fin f)).biUnion twice
    · obtain ⟨h, _, hih⟩ := Finset.mem_biUnion.mp hiu
      have h1 := hwt h i hih
      have h2 : cnt (w h) i ≤ ∑ h', cnt (w h') i :=
        Finset.single_le_sum (f := fun h' => cnt (w h') i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ h)
      have := hq i
      omega
    · have hdi : d i = q i := by simp only [hd, remQf, if_neg hiu]
      have h1 := hSi i
      have h2 : ((Finset.univ : Finset (Fin f)).filter (fun h => i ∈ S h)).card ≤ ∑ h, cnt (w h) i := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        refine Finset.sum_le_sum fun h _ => ?_
        split_ifs with hh
        · exact hwS h i hh
        · exact Nat.zero_le _
      omega
  · have hfmM : ∀ h, M h ≤ fmf M twice h := by
      intro h
      unfold fmf
      split_ifs
      · exact le_max_left _ _
      · exact le_refl _
    have hsplit : ∑ h, price h * ((∑ x, w h x) - M h) =
        ∑ h, price h * (fmf M twice h - M h) + ∑ h, price h * ((S h).card - freef M twice h) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [hwm h, ← Nat.mul_add]
      congr 1
      have := hfmM h
      simp only [hm]
      omega
    set g : Fin f → ℕ := fun h => (G h).card with hg
    have hpg : ∑ h, price h * ((S h).card - freef M twice h) ≤ ∑ h, price h * g h := by
      refine Finset.sum_le_sum fun h _ => Nat.mul_le_mul_left _ ?_
      have := hSG h
      simp only [hg]
      omega
    have hlay := layer price g
    have hlev : ∀ s ∈ Finset.range ((Finset.univ : Finset (Fin f)).sup price),
        ∑ h : Fin f, (if s < price h then g h else 0) ≤ gap s := by
      intro s _
      rw [← Finset.sum_filter]
      have hcard : ∑ h ∈ (Finset.univ : Finset (Fin f)).filter (fun h => s < price h), g h =
          (((Finset.univ : Finset (Fin f)).filter (fun h => s < price h)).biUnion G).card := by
        rw [Finset.card_biUnion]
        intro h1 _ h2 _ hne
        exact hGd h1 h2 hne
      rw [hcard]
      have hsub : ((Finset.univ : Finset (Fin f)).filter (fun h => s < price h)).biUnion G ⊆
          Finset.range (gap s) := by
        intro j hj
        obtain ⟨h, hh, hjh⟩ := Finset.mem_biUnion.mp hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
        have h1 := hGt h hjh
        have h2 : tok h = gap (price h - 1) := by
          simp only [htok]
          rw [if_neg (by omega)]
        have h3 : gap (price h - 1) ≤ gap s := gap_anti axes price M q twice s (price h - 1) (by omega)
        rw [Finset.mem_range] at h1 ⊢
        omega
      exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_range])
    have hgs : ∑ h, price h * g h ≤
        (Finset.range ((Finset.univ : Finset (Fin f)).sup price)).sum gap := by
      rw [hlay]
      exact Finset.sum_le_sum hlev
    rw [hsplit]
    omega

theorem cnt_cl {n : ℕ} (v : Finset (Fin n) → ℕ) (i : Fin n) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ((Finset.univ : Finset (Finset (Fin n))).filter (fun x => i ∉ x)).sum
      (fun x => min (v x) (v (insert i x)))) = cnt v i := by
  unfold cnt
  refine Finset.sum_congr (by ext x; simp) fun x _ => ?_
  congr 2
  ext a
  exact (@Finset.mem_insert (Fin n) (fun a b => Classical.propDecidable (a = b)) x a i).trans
    (@Finset.mem_insert (Fin n) (instDecidableEqFin n) x a i).symm

end PEqualNP.Outside.L_lib_1686

theorem PEqualNP.Outside.L_lib_1686 : ∀ (n f : Nat) (axes : Fin f → Finset (Fin n)) (M price : Fin f → Nat)
    (q : Fin n → Nat) (b : Nat), (∀ h, 0 < M h) → (∀ i, q i ≤ 2) →
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let W := Finset (Fin n)
  let mass := fun (w : Fin f → W → Nat) (h : Fin f) => ∑ x : W, w h x
  let count := fun (w : Fin f → W → Nat) (i : Fin n) =>
    ∑ h : Fin f, ((Finset.univ : Finset W).filter (fun x => i ∉ x)).sum
      (fun x => min (w h x) (w h (insert i x)))
  (∃ w : Fin f → W → Nat, (∀ h x, ¬ x ⊆ axes h → w h x = 0) ∧
    (∀ h, M h ≤ mass w h) ∧ (∀ i, q i ≤ count w i) ∧
    (∑ h : Fin f, price h * (mass w h - M h)) ≤ b) ↔
  ∃ twice : Fin f → W,
    (∀ h, twice h ⊆ axes h) ∧ (∀ h i, i ∈ twice h → q i = 2) ∧
    (∀ h k, h ≠ k → Disjoint (twice h) (twice k)) ∧
    let used := (Finset.univ : Finset (Fin f)).biUnion twice
    let remQ := fun i : Fin n => if i ∈ used then 0 else q i
    let core := fun h : Fin f => 1 + (twice h).card + ((twice h).card+1)/2
    let floorMass := fun h : Fin f =>
      if (twice h).Nonempty then max (M h) (max 4 (core h)) else M h
    let free := fun h : Fin f => floorMass h - core h
    let gap := fun s : Nat => (Finset.univ : Finset W).sup (fun T =>
      T.sum remQ - ∑ h : Fin f,
        let a := (axes h ∩ T).card
        if price h ≤ s then a else min (free h) a)
    (∀ i, remQ i ≤ ((Finset.univ : Finset (Fin f)).filter (fun h => i ∈ axes h)).card) ∧
    (∑ h : Fin f, price h * (floorMass h - M h)) +
      (Finset.range ((Finset.univ : Finset (Fin f)).sup price)).sum gap ≤ b := by
  intro n f axes M price q b hM hq W mass count
  have hcnt : ∀ (u : Fin f → Finset (Fin n) → ℕ) i, count u i = ∑ h, PEqualNP.Outside.L_lib_1686.cnt (u h) i := by
    intro u i
    exact Finset.sum_congr rfl fun h _ => PEqualNP.Outside.L_lib_1686.cnt_cl (u h) i
  constructor
  · rintro ⟨w, hsupp, hmass, hcount, hcost⟩
    obtain ⟨v, hv1, hv2, hv3, hv4, hv5⟩ := PEqualNP.Outside.L_lib_1686.main1674 n f axes q w hsupp hcount
    have h3 : ∀ h (x : Finset (Fin n)), 3 ≤ x.card → v h x = 0 := by
      intro h x hx
      by_contra hne
      have hne' : x.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨i, -, -, -, hb⟩ := hv5 h x 0 hne' (Nat.pos_of_ne_zero hne)
      have : 2 ^ 2 ≤ 2 ^ (x.card - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have := hq i
      omega
    have h2 : ∀ h (x : Finset (Fin n)), x.card = 2 → v h x ≤ 1 := by
      intro h x hx
      by_contra hne
      have hne' : x.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨i, -, -, -, hb⟩ := hv5 h x 1 hne' (by omega)
      rw [hx] at hb
      have := hq i
      omega
    obtain ⟨twice, t1, t2, t3, t4, t5⟩ := PEqualNP.Outside.L_lib_1686.dirA axes M price q b hM hq v hv2
      (fun h => (hv1 h).symm ▸ hmass h) (fun i => (hcnt v i) ▸ hv4 i)
      (by
        have : ∀ h, (∑ x, v h x) = mass w h := hv1
        simp only [this]
        exact hcost) hv3 h3 h2
    refine ⟨twice, t1, t2, t3, ?_⟩
    intro used remQ core floorMass free gap
    have e_rem : remQ = PEqualNP.Outside.L_lib_1686.remQf twice q := by
      funext i
      unfold PEqualNP.Outside.L_lib_1686.remQf
      dsimp only [remQ, used]
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    have e_fm : floorMass = PEqualNP.Outside.L_lib_1686.fmf M twice := by
      funext h
      unfold PEqualNP.Outside.L_lib_1686.fmf PEqualNP.Outside.L_lib_1686.coref
      dsimp only [floorMass, core]
      split_ifs <;> first | rfl | (exfalso; contradiction) | (congr <;> first | rfl | exact Subsingleton.elim _ _)
    have e_gap : gap = PEqualNP.Outside.L_lib_1686.gapf axes price M q twice := by
      funext s
      unfold PEqualNP.Outside.L_lib_1686.gapf
      dsimp only [gap]
      rw [e_rem]
      congr 1
      funext T
      congr 1
      refine Finset.sum_congr rfl fun h _ => ?_
      unfold PEqualNP.Outside.L_lib_1686.capf PEqualNP.Outside.L_lib_1686.freef
      have : free h = PEqualNP.Outside.L_lib_1686.fmf M twice h - PEqualNP.Outside.L_lib_1686.coref twice h := by
        dsimp only [free]
        rw [e_fm]
        rfl
      rw [this]
      split_ifs <;> first | rfl | (exfalso; contradiction) | (congr <;> first | rfl | exact Subsingleton.elim _ _)
    rw [e_rem, e_fm, e_gap]
    refine ⟨fun i => ?_, t5⟩
    convert t4 i using 3
  · rintro ⟨twice, t1, t2, t3, hrest⟩
    obtain ⟨t4, t5⟩ := hrest
    have t4' : ∀ i, PEqualNP.Outside.L_lib_1686.remQf twice q i ≤
        ((Finset.univ : Finset (Fin f)).filter (fun h => i ∈ axes h)).card := by
      intro i
      convert t4 i using 3
      unfold PEqualNP.Outside.L_lib_1686.remQf
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    have t5' : ∑ h, price h * (PEqualNP.Outside.L_lib_1686.fmf M twice h - M h) +
        (Finset.range ((Finset.univ : Finset (Fin f)).sup price)).sum
          (PEqualNP.Outside.L_lib_1686.gapf axes price M q twice) ≤ b := by
      convert t5 using 4
      · congr 1
        unfold PEqualNP.Outside.L_lib_1686.fmf PEqualNP.Outside.L_lib_1686.coref
        dsimp only
        split_ifs <;> first | rfl | (exfalso; contradiction) | (congr <;> first | rfl | exact Subsingleton.elim _ _)
      · unfold PEqualNP.Outside.L_lib_1686.gapf
        congr 1
        funext T
        congr 1
        · congr 1
          funext i
          unfold PEqualNP.Outside.L_lib_1686.remQf
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        · refine Finset.sum_congr rfl fun h _ => ?_
          unfold PEqualNP.Outside.L_lib_1686.capf PEqualNP.Outside.L_lib_1686.freef
            PEqualNP.Outside.L_lib_1686.fmf PEqualNP.Outside.L_lib_1686.coref
          dsimp only
          split_ifs <;> first | rfl | (exfalso; contradiction) | (congr <;> first | rfl | exact Subsingleton.elim _ _)
    obtain ⟨w, w1, w2, w3, w4⟩ := PEqualNP.Outside.L_lib_1686.dirB axes M price q b hM hq twice t1 t2 t3 t4' t5'
    refine ⟨w, w1, w2, fun i => (hcnt w i).symm ▸ w3 i, w4⟩
