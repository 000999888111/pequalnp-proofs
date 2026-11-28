import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_496

private inductive WalkIn {V : Type} (G : SimpleGraph V) (S : Finset V) : V → V → ℕ → Prop
  | zero {u : V} : u ∈ S → WalkIn G S u u 0
  | step {u v w : V} {d : ℕ} : u ∈ S → G.Adj u v → WalkIn G S v w d → WalkIn G S u w (d + 1)

private def ReachIn {V : Type} (G : SimpleGraph V) (S : Finset V) (u v : V) : Prop :=
  ∃ d, WalkIn G S u v d

private theorem walkIn_mem_left {V : Type} {G : SimpleGraph V} {S : Finset V} {u v : V} {d : ℕ}
    (h : WalkIn G S u v d) : u ∈ S := by
  cases h with
  | zero hu => exact hu
  | step hu _ _ => exact hu

private theorem walkIn_mem_right {V : Type} {G : SimpleGraph V} {S : Finset V} {u v : V} {d : ℕ}
    (h : WalkIn G S u v d) : v ∈ S := by
  induction h with
  | zero hu => exact hu
  | step _ _ _ ih => exact ih

private theorem walkIn_trans {V : Type} {G : SimpleGraph V} {S : Finset V}
    {u v w : V} {d₁ d₂ : ℕ} (h₁ : WalkIn G S u v d₁) (h₂ : WalkIn G S v w d₂) :
    WalkIn G S u w (d₁ + d₂) := by
  induction h₁ with
  | zero _ => simpa using h₂
  | step hu hadj _ ih =>
    have := WalkIn.step hu hadj (ih h₂)
    simpa [Nat.succ_add] using this

private theorem walkIn_symm {V : Type} {G : SimpleGraph V} {S : Finset V}
    {u v : V} {d : ℕ} (h : WalkIn G S u v d) : WalkIn G S v u d := by
  induction h with
  | zero hu => exact WalkIn.zero hu
  | step hu hadj hw ih =>
    have h1 : WalkIn G S _ _ 1 := WalkIn.step (walkIn_mem_left hw) hadj.symm (WalkIn.zero hu)
    simpa [Nat.add_comm] using walkIn_trans ih h1

private theorem walkIn_mono {V : Type} {G : SimpleGraph V} {S T : Finset V}
    (hST : S ⊆ T) {u v : V} {d : ℕ} (h : WalkIn G S u v d) : WalkIn G T u v d := by
  induction h with
  | zero hu => exact WalkIn.zero (hST hu)
  | step hu hadj _ ih => exact WalkIn.step (hST hu) hadj ih

private theorem reachIn_refl {V : Type} {G : SimpleGraph V} {S : Finset V} {u : V} (hu : u ∈ S) :
    ReachIn G S u u := ⟨0, WalkIn.zero hu⟩

private theorem reachIn_symm {V : Type} {G : SimpleGraph V} {S : Finset V} {u v : V}
    (h : ReachIn G S u v) : ReachIn G S v u :=
  let ⟨d, hd⟩ := h; ⟨d, walkIn_symm hd⟩

private theorem reachIn_trans {V : Type} {G : SimpleGraph V} {S : Finset V} {u v w : V}
    (h₁ : ReachIn G S u v) (h₂ : ReachIn G S v w) : ReachIn G S u w :=
  let ⟨d₁, h₁⟩ := h₁; let ⟨d₂, h₂⟩ := h₂; ⟨d₁ + d₂, walkIn_trans h₁ h₂⟩

private theorem deg_eq_one_unique {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v u w : V}
    (hdeg : (Finset.univ.filter (fun z => G.Adj v z)).card = 1)
    (hu : G.Adj v u) (hw : G.Adj v w) : u = w := by
  rw [Finset.card_eq_one] at hdeg
  obtain ⟨z, hz⟩ := hdeg
  have hu' : u ∈ Finset.univ.filter (fun z => G.Adj v z) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
  have hw' : w ∈ Finset.univ.filter (fun z => G.Adj v z) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
  rw [hz, Finset.mem_singleton] at hu' hw'
  exact hu'.trans hw'.symm

private theorem walkIn_avoid_deg1 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {C P : Finset V}
    (hPdeg : ∀ p ∈ P, (Finset.univ.filter (fun z => G.Adj p z)).card = 1) :
    ∀ (d : ℕ) (u v : V), u ∈ C \ P → v ∈ C \ P → WalkIn G C u v d →
      (∀ d' < d, ¬ WalkIn G C u v d') → WalkIn G (C \ P) u v d := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro u v hu hv hw hmin
    cases hw with
    | zero _ => exact WalkIn.zero hu
    | @step _ x _ d' huC hux hxv =>
      cases hxv with
      | zero _ =>
        exact WalkIn.step hu hux (WalkIn.zero hv)
      | @step _ y _ d'' hxC hxy hyv =>
        have hxnotP : x ∉ P := by
          intro hxP
          have huy : u = y := deg_eq_one_unique G (hPdeg x hxP) hux.symm hxy
          subst huy
          exact hmin d'' (by omega) hyv
        have hxR : x ∈ C \ P := Finset.mem_sdiff.mpr ⟨hxC, hxnotP⟩
        have hmin' : ∀ d0 < d'' + 1, ¬ WalkIn G C x v d0 := by
          intro d0 hd0 hw0
          exact hmin (d0 + 1) (by omega) (WalkIn.step huC hux hw0)
        exact WalkIn.step hu hux (ih (d'' + 1) (by omega) x v hxR hv (WalkIn.step hxC hxy hyv) hmin')

private theorem reachIn_sdiff_deg1 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {C P : Finset V}
    (hPdeg : ∀ p ∈ P, (Finset.univ.filter (fun z => G.Adj p z)).card = 1)
    {u v : V} (hu : u ∈ C \ P) (hv : v ∈ C \ P) (h : ReachIn G C u v) :
    ReachIn G (C \ P) u v := by
  classical
  let d := Nat.find h
  have hd : WalkIn G C u v d := Nat.find_spec h
  have hmin : ∀ d' < d, ¬ WalkIn G C u v d' := fun d' hd' => Nat.find_min h hd'
  exact ⟨d, walkIn_avoid_deg1 G hPdeg d u v hu hv hd hmin⟩

private theorem walkIn_erase_of_not_mem {V : Type} [DecidableEq V]
    {G : SimpleGraph V} {R : Finset V} {v : V} :
    ∀ {d : ℕ} {r w : V}, WalkIn G R r w d →
      (∀ k < d, ¬ WalkIn G R r v k) → w ≠ v → WalkIn G (R.erase v) r w d := by
  intro d r w hw hno hne
  induction hw with
  | zero hr =>
    exact WalkIn.zero (Finset.mem_erase.mpr ⟨hne, hr⟩)
  | @step u x w d' huR hux hxw ih =>
    have hunv : u ≠ v := by
      intro e; subst e
      exact hno 0 (Nat.succ_pos d') (WalkIn.zero huR)
    have hno' : ∀ k < d', ¬ WalkIn G R x v k := by
      intro k hk hkv
      exact hno (k + 1) (Nat.succ_lt_succ hk) (WalkIn.step huR hux hkv)
    exact WalkIn.step (Finset.mem_erase.mpr ⟨hunv, huR⟩) hux (ih hno' hne)

private theorem exists_noncut {V : Type} [DecidableEq V]
    (G : SimpleGraph V) {R : Finset V} {r : V}
    (hr : r ∈ R) (hcard : 1 < R.card)
    (hconn : ∀ u ∈ R, ∀ v ∈ R, ReachIn G R u v) :
    ∃ v ∈ R.erase r,
      (∃ u ∈ R.erase v, G.Adj v u) ∧
      (∀ a ∈ R.erase v, ∀ b ∈ R.erase v, ReachIn G (R.erase v) a b) := by
  classical
  have hne : (R.erase r).Nonempty := by
    have : 0 < (R.erase r).card := by rw [Finset.card_erase_of_mem hr]; omega
    exact Finset.card_pos.mp this
  let dist : V → ℕ := fun w => if h : w ∈ R then Nat.find (hconn r hr w h) else 0
  obtain ⟨v, hv_mem, hv_max⟩ := Finset.exists_max_image (R.erase r) dist hne
  have hvR : v ∈ R := Finset.mem_of_mem_erase hv_mem
  have hvr : v ≠ r := Finset.ne_of_mem_erase hv_mem
  have hdv_spec : WalkIn G R r v (dist v) := by
    simp only [dist, dite_eq_left hvR]
    exact Nat.find_spec (hconn r hr v hvR)
  have hdv_pos : 0 < dist v := by
    by_contra h0
    have hz : dist v = 0 := by omega
    have h0w : WalkIn G R r v 0 := hz ▸ hdv_spec
    cases h0w
    exact hvr rfl
  have hwalk_rev : WalkIn G R v r (dist v) := walkIn_symm hdv_spec
  have hnbr : ∃ u ∈ R.erase v, G.Adj v u := by
    generalize hd : dist v = dv at hdv_pos hwalk_rev
    cases hwalk_rev with
    | zero _ => omega
    | @step _ u _ _ _ hvu hur =>
      exact ⟨u, Finset.mem_erase.mpr ⟨hvu.ne.symm, walkIn_mem_left hur⟩, hvu⟩
  have hreach_r : ∀ w ∈ R.erase v, ReachIn G (R.erase v) r w := by
    intro w hw
    have hwR : w ∈ R := Finset.mem_of_mem_erase hw
    have hwv : w ≠ v := Finset.ne_of_mem_erase hw
    have hdw_spec : WalkIn G R r w (dist w) := by
      simp only [dist, dite_eq_left hwR]
      exact Nat.find_spec (hconn r hr w hwR)
    have hdw_le : dist w ≤ dist v := by
      by_cases hwr : w = r
      · rw [hwr]
        have : dist r = 0 := by
          simp only [dist, dite_eq_left hr]
          exact Nat.eq_zero_of_le_zero (Nat.find_min' (hconn r hr r hr) (WalkIn.zero hr))
        omega
      · exact hv_max w (Finset.mem_erase.mpr ⟨hwr, hwR⟩)
    have hno : ∀ k < dist w, ¬ WalkIn G R r v k := by
      intro k hk hkv
      have hle : dist v ≤ k := by
        simp only [dist, dite_eq_left hvR]
        exact Nat.find_min' (hconn r hr v hvR) hkv
      omega
    exact ⟨dist w, walkIn_erase_of_not_mem hdw_spec hno hwv⟩
  refine ⟨v, hv_mem, hnbr, fun a ha b hb => ?_⟩
  exact reachIn_trans (reachIn_symm (hreach_r a ha)) (hreach_r b hb)

private theorem greedy_list_coloring {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (m : ℕ) (R : Finset V) (r : V) (L : V → Finset (Fin 3)),
      R.card = m → r ∈ R →
      (∀ u ∈ R, ∀ v ∈ R, ReachIn G R u v) →
      (∀ u ∈ R, (R.filter (fun w => G.Adj u w)).card ≤ (L u).card) →
      (R.filter (fun w => G.Adj r w)).card < (L r).card →
      ∃ c : V → Fin 3, (∀ u ∈ R, c u ∈ L u) ∧ (∀ u ∈ R, ∀ v ∈ R, G.Adj u v → c u ≠ c v) := by
  intro m
  induction m with
  | zero =>
    intro R r _ hcard hr
    have := Finset.card_pos.mpr ⟨r, hr⟩
    omega
  | succ m ih =>
    intro R r L hcard hr hconn hdeg hroot
    by_cases hm : m = 0
    · subst hm
      have hR : R = {r} := Finset.card_eq_one.mp hcard |> fun ⟨x, hx⟩ => by
        have hxr : r = x := Finset.mem_singleton.mp (hx ▸ hr)
        rw [hx, hxr]
      have hLne : (L r).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨col, hcol⟩ := hLne
      refine ⟨fun _ => col, ?_, ?_⟩
      · intro u hu; rw [hR, Finset.mem_singleton] at hu; subst hu; exact hcol
      · intro u hu v hv hadj
        rw [hR, Finset.mem_singleton] at hu hv; subst hu; subst hv
        exact (G.loopless.irrefl _ hadj).elim
    · have hgt1 : 1 < R.card := by omega
      obtain ⟨v, hv_er, ⟨u0, hu0_er, hvu0⟩, hconn'⟩ := exists_noncut G hr hgt1 hconn
      have hvR : v ∈ R := Finset.mem_of_mem_erase hv_er
      have hvr : v ≠ r := Finset.ne_of_mem_erase hv_er
      have hdegv_pos : 0 < (R.filter (fun w => G.Adj v w)).card := by
        exact Finset.card_pos.mpr ⟨u0, Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hu0_er, hvu0⟩⟩
      have hLv_ne : (L v).Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hdegv_pos (hdeg v hvR))
      obtain ⟨cv, hcv⟩ := hLv_ne
      let R' : Finset V := R.erase v
      let L' : V → Finset (Fin 3) := fun u => if G.Adj u v then (L u).erase cv else L u
      have hcard' : R'.card = m := by rw [Finset.card_erase_of_mem hvR]; omega
      have hr' : r ∈ R' := Finset.mem_erase.mpr ⟨hvr.symm, hr⟩
      have hdeg_step : ∀ u ∈ R',
          (if G.Adj u v then (R'.filter (fun w => G.Adj u w)).card + 1
            else (R'.filter (fun w => G.Adj u w)).card) = (R.filter (fun w => G.Adj u w)).card := by
        intro u _
        have hfilt : R'.filter (fun w => G.Adj u w) = (R.filter (fun w => G.Adj u w)).erase v := by
          ext w
          simp only [R', Finset.mem_filter, Finset.mem_erase]
          tauto
        rw [hfilt]
        by_cases huv : G.Adj u v
        · rw [ite_eq_left huv]
          have hvmem : v ∈ R.filter (fun w => G.Adj u w) := Finset.mem_filter.mpr ⟨hvR, huv⟩
          have := Finset.card_erase_add_one hvmem
          exact this
        · rw [ite_eq_right huv]
          have hvnot : v ∉ R.filter (fun w => G.Adj u w) := fun h => huv (Finset.mem_filter.mp h).2
          rw [Finset.erase_eq_of_notMem hvnot]
      have hdeg' : ∀ u ∈ R', (R'.filter (fun w => G.Adj u w)).card ≤ (L' u).card := by
        intro u hu
        have huR : u ∈ R := Finset.mem_of_mem_erase hu
        have hstep := hdeg_step u hu
        have hdu := hdeg u huR
        by_cases huv : G.Adj u v
        · simp only [L', ite_eq_left huv]
          rw [ite_eq_left huv] at hstep
          have her : (L u).card - 1 ≤ ((L u).erase cv).card := Finset.pred_card_le_card_erase
          omega
        · simp only [L', ite_eq_right huv]
          rw [ite_eq_right huv] at hstep
          omega
      have hroot' : (R'.filter (fun w => G.Adj r w)).card < (L' r).card := by
        have hstep := hdeg_step r hr'
        by_cases hrv : G.Adj r v
        · simp only [L', ite_eq_left hrv]
          rw [ite_eq_left hrv] at hstep
          have her : (L r).card - 1 ≤ ((L r).erase cv).card := Finset.pred_card_le_card_erase
          omega
        · simp only [L', ite_eq_right hrv]
          rw [ite_eq_right hrv] at hstep
          omega
      obtain ⟨c', hcL', hcP'⟩ := ih R' r L' hcard' hr' hconn' hdeg' hroot'
      let c : V → Fin 3 := fun u => if u = v then cv else c' u
      refine ⟨c, ?_, ?_⟩
      · intro u hu
        by_cases huv : u = v
        · subst huv; simp [c, hcv]
        · simp only [c, ite_eq_right huv]
          have hu' : u ∈ R' := Finset.mem_erase.mpr ⟨huv, hu⟩
          have hmem := hcL' u hu'
          by_cases hadj : G.Adj u v
          · simp only [L', ite_eq_left hadj] at hmem
            exact Finset.mem_of_mem_erase hmem
          · simp only [L', ite_eq_right hadj] at hmem
            exact hmem
      · intro u hu w hw hadj
        by_cases huv : u = v
        · subst huv
          have hwv : w ≠ u := hadj.ne.symm
          simp only [c, ↓reduceIte, ite_eq_right hwv]
          have hw' : w ∈ R' := Finset.mem_erase.mpr ⟨hwv, hw⟩
          have hmem := hcL' w hw'
          simp only [L', ite_eq_left hadj.symm] at hmem
          exact (Finset.ne_of_mem_erase hmem).symm
        · by_cases hwv : w = v
          · subst hwv
            simp only [c, ite_eq_right huv, ↓reduceIte]
            have hu' : u ∈ R' := Finset.mem_erase.mpr ⟨huv, hu⟩
            have hmem := hcL' u hu'
            simp only [L', ite_eq_left hadj] at hmem
            exact Finset.ne_of_mem_erase hmem
          · simp only [c, ite_eq_right huv, ite_eq_right hwv]
            exact hcP' u (Finset.mem_erase.mpr ⟨huv, hu⟩) w (Finset.mem_erase.mpr ⟨hwv, hw⟩) hadj

private theorem sum_deg_ge_connected {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (m : ℕ) (C : Finset V), C.card = m → C.Nonempty →
      (∀ u ∈ C, ∀ v ∈ C, ReachIn G C u v) →
      2 * (C.card - 1) ≤ C.sum (fun u => (C.filter (fun w => G.Adj u w)).card) := by
  intro m
  induction m with
  | zero => intro C hcard hne; have := Finset.card_pos.mpr hne; omega
  | succ m ih =>
    intro C hcard ⟨r, hr⟩ hconn
    by_cases hm : m = 0
    · subst hm; rw [hcard]; omega
    · have hgt1 : 1 < C.card := by omega
      obtain ⟨v, hv_er, ⟨u0, hu0_er, hvu0⟩, hconn'⟩ := exists_noncut G hr hgt1 hconn
      have hvC : v ∈ C := Finset.mem_of_mem_erase hv_er
      let C' : Finset V := C.erase v
      have hcard' : C'.card = m := by rw [Finset.card_erase_of_mem hvC]; omega
      have hr' : r ∈ C' := Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hv_er).symm, hr⟩
      have hih := ih C' hcard' ⟨r, hr'⟩ hconn'
      have hsplit : C.sum (fun u => (C.filter (fun w => G.Adj u w)).card) =
          (C.filter (fun w => G.Adj v w)).card +
            C'.sum (fun u => (C.filter (fun w => G.Adj u w)).card) := by
        rw [← Finset.add_sum_erase C _ hvC]
      have hper : ∀ u ∈ C', (C.filter (fun w => G.Adj u w)).card =
          (C'.filter (fun w => G.Adj u w)).card + if G.Adj u v then 1 else 0 := by
        intro u _
        have hfilt : C'.filter (fun w => G.Adj u w) = (C.filter (fun w => G.Adj u w)).erase v := by
          ext w; simp only [C', Finset.mem_filter, Finset.mem_erase]; tauto
        rw [hfilt]
        by_cases huv : G.Adj u v
        · rw [ite_eq_left huv]
          exact (Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hvC, huv⟩)).symm
        · rw [ite_eq_right huv, add_zero, Finset.erase_eq_of_notMem (fun h => huv (Finset.mem_filter.mp h).2)]
      have hsum_er : C'.sum (fun u => (C.filter (fun w => G.Adj u w)).card) =
          C'.sum (fun u => (C'.filter (fun w => G.Adj u w)).card) +
          C'.sum (fun u => if G.Adj u v then 1 else 0) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl hper
      have hcntv : C'.sum (fun u => if G.Adj u v then 1 else 0) = (C.filter (fun w => G.Adj v w)).card := by
        rw [← Finset.card_filter]
        congr 1
        ext w
        simp only [C', Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, hwC⟩, hwv⟩; exact ⟨hwC, hwv.symm⟩
        · rintro ⟨hwC, hvw⟩; exact ⟨⟨hvw.ne.symm, hwC⟩, hvw.symm⟩
      have hdegv_ge1 : 1 ≤ (C.filter (fun w => G.Adj v w)).card :=
        Finset.card_pos.mpr ⟨u0, Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hu0_er, hvu0⟩⟩
      rw [hsplit, hsum_er, hcntv]
      omega

private theorem card_eq_two_of_all_deg_one {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {C : Finset V}
    (hne : C.Nonempty) (hclosed : ∀ u ∈ C, ∀ w, G.Adj u w → w ∈ C)
    (hconn : ∀ u ∈ C, ∀ v ∈ C, ReachIn G C u v)
    (hdeg1 : ∀ u ∈ C, (Finset.univ.filter (fun w => G.Adj u w)).card = 1) :
    C.card = 2 := by
  obtain ⟨u, huC⟩ := hne
  have h1 := hdeg1 u huC
  rw [Finset.card_eq_one] at h1
  obtain ⟨w, hw⟩ := h1
  have huw : G.Adj u w := by
    have : w ∈ Finset.univ.filter (fun z => G.Adj u z) := by rw [hw]; exact Finset.mem_singleton_self w
    exact (Finset.mem_filter.mp this).2
  have hwC : w ∈ C := hclosed u huC w huw
  have hmem_pair : ∀ x ∈ C, x = u ∨ x = w := by
    intro x hxC
    obtain ⟨d, hwalk⟩ := hconn u huC x hxC
    have haux : ∀ {a b : V} {d : ℕ}, WalkIn G C a b d → (a = u ∨ a = w) → (b = u ∨ b = w) := by
      intro a b d hwl ha
      induction hwl with
      | zero _ => exact ha
      | @step a0 b0 c0 d0 _ hab _ ih =>
        apply ih
        rcases ha with ha0 | ha0
        · right
          exact deg_eq_one_unique G (hdeg1 u huC) (ha0 ▸ hab) huw
        · left
          exact deg_eq_one_unique G (hdeg1 w hwC) (ha0 ▸ hab) huw.symm
    exact haux hwalk (Or.inl rfl)
  have hCeq : C = {u, w} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact hmem_pair x
    · rintro (rfl | rfl); exact huC; exact hwC
  rw [hCeq, Finset.card_pair huw.ne]

private theorem component_release_colorable {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hsub3 : ∀ v, (Finset.univ.filter (fun w => G.Adj v w)).card ≤ 3)
    {C P : Finset V} {r : V}
    (hclosed : ∀ u ∈ C, ∀ w, G.Adj u w → w ∈ C)
    (hconn : ∀ u ∈ C, ∀ v ∈ C, ReachIn G C u v)
    (_hPC : P ⊆ C)
    (hPdeg : ∀ p ∈ P, (Finset.univ.filter (fun w => G.Adj p w)).card = 1)
    (hrC : r ∈ C) (hrnotP : r ∉ P)
    (hrdeg : (Finset.univ.filter (fun w => G.Adj r w)).card = 1)
    (pin : V → Fin 3) :
    ∃ c : V → Fin 3,
      (∀ u ∈ C, ∀ v ∈ C, G.Adj u v → c u ≠ c v) ∧
      (∀ p ∈ P, c p = pin p) := by
  classical
  let R : Finset V := C \ P
  have hrR : r ∈ R := Finset.mem_sdiff.mpr ⟨hrC, hrnotP⟩
  have hRconn : ∀ u ∈ R, ∀ v ∈ R, ReachIn G R u v :=
    fun u hu v hv => reachIn_sdiff_deg1 G hPdeg hu hv (hconn u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1)
  let L : V → Finset (Fin 3) := fun u =>
    Finset.univ.filter (fun col : Fin 3 => ∀ p ∈ P, G.Adj u p → pin p ≠ col)
  have hLcard : ∀ u ∈ R,
      3 - (P.filter (fun p => G.Adj u p)).card ≤ (L u).card := by
    intro u _
    let bad : Finset (Fin 3) := (P.filter (fun p => G.Adj u p)).image pin
    have hL_eq : L u = Finset.univ \ bad := by
      ext col
      simp only [L, bad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_image]
      constructor
      · intro h ⟨p, ⟨hpP, hup⟩, hpc⟩; exact h p hpP hup hpc
      · intro h p hpP hup hpc; exact h ⟨p, ⟨hpP, hup⟩, hpc⟩
    rw [hL_eq, Finset.card_sdiff_of_subset (Finset.subset_univ bad)]
    have hbad : bad.card ≤ (P.filter (fun p => G.Adj u p)).card := Finset.card_image_le
    have huniv : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
    omega
  have hdeg_split : ∀ u ∈ R,
      (R.filter (fun w => G.Adj u w)).card + (P.filter (fun p => G.Adj u p)).card =
        (Finset.univ.filter (fun w => G.Adj u w)).card := by
    intro u hu
    have huC : u ∈ C := (Finset.mem_sdiff.mp hu).1
    have hdisj : Disjoint (R.filter (fun w => G.Adj u w)) (P.filter (fun p => G.Adj u p)) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw1).1).2 (Finset.mem_filter.mp hw2).1
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext w
    simp only [R, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨_, hadj⟩ | ⟨_, hadj⟩) <;> exact hadj
    · intro hadj
      have hwC : w ∈ C := hclosed u huC w hadj
      by_cases hwP : w ∈ P
      · exact Or.inr ⟨hwP, hadj⟩
      · exact Or.inl ⟨⟨hwC, hwP⟩, hadj⟩
  have hdegR : ∀ u ∈ R, (R.filter (fun w => G.Adj u w)).card ≤ (L u).card := by
    intro u hu
    have h1 := hLcard u hu
    have h2 := hdeg_split u hu
    have h3 := hsub3 u
    omega
  have hrootR : (R.filter (fun w => G.Adj r w)).card < (L r).card := by
    have h1 := hLcard r hrR
    have h2 := hdeg_split r hrR
    omega
  obtain ⟨cR, hcL, hcP⟩ := greedy_list_coloring G R.card R r L rfl hrR hRconn hdegR hrootR
  let c : V → Fin 3 := fun u => if u ∈ P then pin u else cR u
  refine ⟨c, ?_, ?_⟩
  · intro u huC v hvC hadj
    by_cases huP : u ∈ P
    · by_cases hvP : v ∈ P
      · have hpair : C.card = 2 := by
          have h1 := hPdeg u huP
          have h2 := hPdeg v hvP
          have hmem : ∀ x ∈ C, x = u ∨ x = v := by
            intro x hxC
            obtain ⟨d, hwalk⟩ := hconn u huC x hxC
            have haux : ∀ {a b : V} {d : ℕ}, WalkIn G C a b d → (a = u ∨ a = v) → (b = u ∨ b = v) := by
              intro a b d hwl ha
              induction hwl with
              | zero _ => exact ha
              | @step a0 b0 c0 d0 _ hab _ ih =>
                apply ih
                rcases ha with rfl | rfl
                · right; exact deg_eq_one_unique G h1 hab hadj
                · left; exact deg_eq_one_unique G h2 hab hadj.symm
            exact haux hwalk (Or.inl rfl)
          rcases hmem r hrC with rfl | rfl
          · exact absurd huP hrnotP
          · exact absurd hvP hrnotP
        have hr_in : r = u ∨ r = v := by
          have h1 := hPdeg u huP
          have h2 := hPdeg v hvP
          obtain ⟨d, hwalk⟩ := hconn u huC r hrC
          have haux : ∀ {a b : V} {d : ℕ}, WalkIn G C a b d → (a = u ∨ a = v) → (b = u ∨ b = v) := by
            intro a b d hwl ha
            induction hwl with
            | zero _ => exact ha
            | @step a0 b0 c0 d0 _ hab _ ih =>
              apply ih
              rcases ha with rfl | rfl
              · right; exact deg_eq_one_unique G h1 hab hadj
              · left; exact deg_eq_one_unique G h2 hab hadj.symm
          exact haux hwalk (Or.inl rfl)
        rcases hr_in with rfl | rfl
        · exact absurd huP hrnotP
        · exact absurd hvP hrnotP
      · simp only [c, ite_eq_left huP, ite_eq_right hvP]
        have hvR : v ∈ R := Finset.mem_sdiff.mpr ⟨hvC, hvP⟩
        exact (Finset.mem_filter.mp (hcL v hvR)).2 u huP hadj.symm
    · by_cases hvP : v ∈ P
      · simp only [c, ite_eq_right huP, ite_eq_left hvP]
        have huR : u ∈ R := Finset.mem_sdiff.mpr ⟨huC, huP⟩
        exact ((Finset.mem_filter.mp (hcL u huR)).2 v hvP hadj).symm
      · simp only [c, ite_eq_right huP, ite_eq_right hvP]
        exact hcP u (Finset.mem_sdiff.mpr ⟨huC, huP⟩) v (Finset.mem_sdiff.mpr ⟨hvC, hvP⟩) hadj
  · intro p hp; simp [c, hp]

private theorem forward_dir (k s : ℕ) (f : (Fin k → Bool) → Bool) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    (∃ n, n ≤ s ∧
      ∃ (G : SimpleGraph (Fin n)) (port : Fin k ↪ Fin n)
        (refColor : Fin k → Fin 3) (fixed : Fin n → Option (Fin 3)),
        let deg := fun v : Fin n => (Finset.univ.filter (fun w => G.Adj v w)).card
        let proper := fun c : Fin n → Fin 3 => ∀ v w, G.Adj v w → c v ≠ c w
        (∀ v, deg v ≤ 3) ∧ (∃ c, proper c) ∧
        (∀ i, deg (port i) = 1 ∧ fixed (port i) = none) ∧
        (∀ v a, fixed v = some a → deg v = 1) ∧
        ∀ x, f x = true ↔ ∃ c, proper c ∧
          (∀ v a, fixed v = some a → c v = a) ∧
          ∀ i, x i = false → c (port i) = refColor i) →
    ∃ F : Finset (Finset (Fin k)),
      (∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B) ∧
      (∅ ∈ F → F = {∅}) ∧
      (∀ x, f x = true ↔ ∀ A ∈ F, ∃ i ∈ A, x i = true) ∧
      let unused := (Finset.univ \ F.biUnion (fun A => A)).card
      F.sum (fun A => max 2 (2 * A.card - 2)) + unused + unused % 2 ≤ s := by
  intro hhost
  classical
  obtain ⟨n, hns, G, port, refColor, fixed, hdeg3, hprop0, hport, hfix, hfx⟩ := hhost
  let comp : Fin n → Finset (Fin n) := fun v => Finset.univ.filter (fun w => ReachIn G Finset.univ v w)
  let comps : Finset (Finset (Fin n)) := Finset.univ.image comp
  have hcomp_self : ∀ v, v ∈ comp v := fun v =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, reachIn_refl (Finset.mem_univ v)⟩
  have hcomp_closed : ∀ C ∈ comps, ∀ u ∈ C, ∀ w, G.Adj u w → w ∈ C := by
    intro C hC u hu w hadj
    obtain ⟨v0, _, rfl⟩ := Finset.mem_image.mp hC
    have huv := (Finset.mem_filter.mp hu).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w,
      reachIn_trans huv ⟨1, WalkIn.step (Finset.mem_univ u) hadj (WalkIn.zero (Finset.mem_univ w))⟩⟩
  have hcomp_eq : ∀ C ∈ comps, ∀ v ∈ C, comp v = C := by
    intro C hC v hv
    obtain ⟨v0, _, rfl⟩ := Finset.mem_image.mp hC
    have h0v : ReachIn G Finset.univ v0 v := (Finset.mem_filter.mp hv).2
    ext w
    simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => reachIn_trans h0v h, fun h => reachIn_trans (reachIn_symm h0v) h⟩
  have hcomp_conn : ∀ C ∈ comps, ∀ u ∈ C, ∀ v ∈ C, ReachIn G C u v := by
    intro C hC u hu v hv
    have hce := hcomp_eq C hC u hu
    have hreach : ReachIn G Finset.univ u v := by
      have hv' : v ∈ comp u := hce.symm ▸ hv
      exact (Finset.mem_filter.mp hv').2
    obtain ⟨d, hwalk⟩ := hreach
    have hstay : ∀ {a b : Fin n} {d : ℕ}, WalkIn G Finset.univ a b d → a ∈ C → WalkIn G C a b d := by
      intro a b d hwl ha
      induction hwl with
      | zero _ => exact WalkIn.zero ha
      | @step a0 b0 c0 d0 _ hab _ ih =>
        exact WalkIn.step ha hab (ih (hcomp_closed C hC a0 ha b0 hab))
    exact ⟨d, hstay hwalk hu⟩
  have hcomp_disj : ∀ C₁ ∈ comps, ∀ C₂ ∈ comps, C₁ ≠ C₂ → Disjoint C₁ C₂ := by
    intro C₁ h1 C₂ h2 hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have e1 := hcomp_eq C₁ h1 v hv1
    have e2 := hcomp_eq C₂ h2 v hv2
    exact hne (e1.symm.trans e2)
  have hcomp_biUnion : comps.biUnion id = Finset.univ := by
    ext v
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    exact ⟨comp v, Finset.mem_image_of_mem comp (Finset.mem_univ v), hcomp_self v⟩
  have hcomp_sum : comps.sum Finset.card = n := by
    have h := Finset.card_biUnion (s := comps) (t := id) (fun C₁ h1 C₂ h2 hne => hcomp_disj C₁ h1 C₂ h2 hne)
    rw [hcomp_biUnion, Finset.card_univ, Fintype.card_fin] at h
    exact h.symm
  let ports : Finset (Fin n) → Finset (Fin k) := fun C => Finset.univ.filter (fun i => port i ∈ C)
  have hports_disj : ∀ C₁ ∈ comps, ∀ C₂ ∈ comps, C₁ ≠ C₂ → Disjoint (ports C₁) (ports C₂) := by
    intro C₁ h1 C₂ h2 hne
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    exact Finset.disjoint_left.mp (hcomp_disj C₁ h1 C₂ h2 hne)
      (Finset.mem_filter.mp hi1).2 (Finset.mem_filter.mp hi2).2
  have hports_card_le : ∀ C : Finset (Fin n), (ports C).card ≤ C.card := by
    intro C
    have himg : (ports C).image port ⊆ C := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp hi).2
    calc (ports C).card = ((ports C).image port).card := (Finset.card_image_of_injective _ port.injective).symm
      _ ≤ C.card := Finset.card_le_card himg
  have hunused_parity : ∀ S ⊆ comps,
      S.sum (fun C => (ports C).card) + (S.sum (fun C => (ports C).card)) % 2 ≤ S.sum Finset.card := by
    intro S hS
    by_cases hstrict : ∃ C ∈ S, (ports C).card < C.card
    · obtain ⟨C₀, hC₀S, hlt⟩ := hstrict
      have hrest : ∑ C ∈ S.erase C₀, (ports C).card ≤ ∑ C ∈ S.erase C₀, C.card :=
        Finset.sum_le_sum fun C _ => hports_card_le C
      rw [← Finset.add_sum_erase S (fun C => (ports C).card) hC₀S,
          ← Finset.add_sum_erase S Finset.card hC₀S]
      omega
    · push Not at hstrict
      have heven : ∀ C ∈ S, (ports C).card = 2 ∧ C.card = 2 := by
        intro C hCS
        have hC : C ∈ comps := hS hCS
        obtain ⟨v0, _, rfl⟩ := Finset.mem_image.mp hC
        have hne : (comp v0).Nonempty := ⟨v0, hcomp_self v0⟩
        have heq_card : (ports (comp v0)).card = (comp v0).card :=
          le_antisymm (hports_card_le _) (hstrict _ hCS)
        have hall_port : ∀ v ∈ comp v0, ∃ i, port i = v := by
          have himg : (ports (comp v0)).image port = comp v0 := by
            apply Finset.eq_of_subset_of_card_le
            · intro v hv
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
              exact (Finset.mem_filter.mp hi).2
            · rw [Finset.card_image_of_injective _ port.injective, heq_card]
          intro v hv
          rw [← himg] at hv
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hv
          exact ⟨i, hi⟩
        have hdeg1 : ∀ v ∈ comp v0, (Finset.univ.filter (fun w => G.Adj v w)).card = 1 := by
          intro v hv
          obtain ⟨i, rfl⟩ := hall_port v hv
          exact (hport i).1
        have hc2 := card_eq_two_of_all_deg_one G hne (hcomp_closed _ hC) (hcomp_conn _ hC) hdeg1
        exact ⟨heq_card.trans hc2, hc2⟩
      have hsum_p : S.sum (fun C => (ports C).card) = 2 * S.card := by
        calc S.sum (fun C => (ports C).card) = S.sum (fun _ => 2) := Finset.sum_congr rfl fun C hC => (heven C hC).1
          _ = S.card * 2 := Finset.sum_const_nat (fun _ _ => rfl)
          _ = 2 * S.card := Nat.mul_comm _ _
      have hsum_c : S.sum Finset.card = 2 * S.card := by
        calc S.sum Finset.card = S.sum (fun _ => 2) := Finset.sum_congr rfl fun C hC => (heven C hC).2
          _ = S.card * 2 := Finset.sum_const_nat (fun _ _ => rfl)
          _ = 2 * S.card := Nat.mul_comm _ _
      rw [hsum_p, hsum_c, Nat.mul_mod_right]
      omega
  let okComp : Finset (Fin n) → (Fin k → Bool) → Prop := fun C x =>
    ∃ c : Fin n → Fin 3,
      (∀ u ∈ C, ∀ v ∈ C, G.Adj u v → c u ≠ c v) ∧
      (∀ v ∈ C, ∀ a, fixed v = some a → c v = a) ∧
      (∀ i ∈ ports C, x i = false → c (port i) = refColor i)
  have hfx_comps : ∀ x, f x = true ↔ ∀ C ∈ comps, okComp C x := by
    intro x
    rw [hfx x]
    constructor
    · rintro ⟨c, hp, hfx1, hfx2⟩ C _
      exact ⟨c, fun u _ v _ hadj => hp u v hadj, fun v _ a ha => hfx1 v a ha, fun i _ hx => hfx2 i hx⟩
    · intro hall
      choose col hcol using hall
      let c : Fin n → Fin 3 := fun v => col (comp v) (Finset.mem_image_of_mem comp (Finset.mem_univ v)) v
      refine ⟨c, ?_, ?_, ?_⟩
      · intro u v hadj
        have hcomp_uv : comp u = comp v := by
          have hv : v ∈ comp u := hcomp_closed (comp u) (Finset.mem_image_of_mem comp (Finset.mem_univ u)) u (hcomp_self u) v hadj
          exact (hcomp_eq (comp u) (Finset.mem_image_of_mem comp (Finset.mem_univ u)) v hv).symm
        have hc := (hcol (comp u) (Finset.mem_image_of_mem comp (Finset.mem_univ u))).1
        have hv : v ∈ comp u := hcomp_closed (comp u) (Finset.mem_image_of_mem comp (Finset.mem_univ u)) u (hcomp_self u) v hadj
        have hcv : c v = col (comp u) (Finset.mem_image_of_mem comp (Finset.mem_univ u)) v := by
          simp only [c, hcomp_uv]
        rw [hcv]
        exact hc u (hcomp_self u) v hv hadj
      · intro v a ha
        exact (hcol (comp v) (Finset.mem_image_of_mem comp (Finset.mem_univ v))).2.1 v (hcomp_self v) a ha
      · intro i hxi
        have hmem : i ∈ ports (comp (port i)) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hcomp_self (port i)⟩
        exact (hcol (comp (port i)) (Finset.mem_image_of_mem comp (Finset.mem_univ (port i)))).2.2 i hmem hxi
  have hrelease_ok : ∀ C ∈ comps, ∀ x, (∃ i ∈ ports C, x i = true) → okComp C x := by
    intro C hC x ⟨i0, hi0, hxi0⟩
    let P : Finset (Fin n) := C.filter (fun v => fixed v ≠ none ∨ ∃ i ∈ ports C, port i = v ∧ x i = false)
    let pin : Fin n → Fin 3 := fun v =>
      match fixed v with
      | some a => a
      | none => if h : ∃ i, port i = v then refColor (Classical.choose h) else 0
    have hPC : P ⊆ C := Finset.filter_subset _ C
    have hPdeg : ∀ p ∈ P, (Finset.univ.filter (fun w => G.Adj p w)).card = 1 := by
      intro p hp
      rcases (Finset.mem_filter.mp hp).2 with hne | ⟨i, _, rfl, _⟩
      · cases hf : fixed p with
        | none => exact absurd hf hne
        | some a => exact hfix p a hf
      · exact (hport i).1
    have hrC : port i0 ∈ C := (Finset.mem_filter.mp hi0).2
    have hrnotP : port i0 ∉ P := by
      intro hp
      rcases (Finset.mem_filter.mp hp).2 with hne | ⟨i, _, heq, hxi⟩
      · exact hne (hport i0).2
      · have : i = i0 := port.injective heq
        subst this
        rw [hxi0] at hxi
        exact Bool.noConfusion hxi
    obtain ⟨c, hcp, hcpin⟩ := component_release_colorable G hdeg3 (hcomp_closed C hC) (hcomp_conn C hC)
      hPC hPdeg hrC hrnotP (hport i0).1 pin
    refine ⟨c, hcp, ?_, ?_⟩
    · intro v hvC a ha
      have hvP : v ∈ P := Finset.mem_filter.mpr ⟨hvC, Or.inl (by simp [ha])⟩
      rw [hcpin v hvP]
      simp [pin, ha]
    · intro i hi hxi
      have hvP : port i ∈ P := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, Or.inr ⟨i, hi, rfl, hxi⟩⟩
      rw [hcpin (port i) hvP]
      have hhex : ∃ j, port j = port i := ⟨i, rfl⟩
      have hch : Classical.choose hhex = i := port.injective (Classical.choose_spec hhex)
      dsimp only [pin]; rw [(hport i).2, dite_eq_left hhex, hch]
  let failC : Finset (Fin n) → Prop := fun C => ¬ okComp C (fun _ => false)
  have hok_iff : ∀ C ∈ comps, ∀ x, okComp C x ↔ (failC C → ∃ i ∈ ports C, x i = true) := by
    intro C hC x
    constructor
    · intro hok hfail
      by_contra hnone
      push Not at hnone
      apply hfail
      obtain ⟨c, hc1, hc2, hc3⟩ := hok
      exact ⟨c, hc1, hc2, fun i hi _ => hc3 i hi (Bool.eq_false_iff.mpr (hnone i hi))⟩
    · intro himp
      by_cases hfail : failC C
      · exact hrelease_ok C hC x (himp hfail)
      · dsimp only [failC] at hfail; push Not at hfail
        obtain ⟨c, hc1, hc2, hc3⟩ := hfail
        exact ⟨c, hc1, hc2, fun i hi _ => hc3 i hi rfl⟩
  have hfail_card : ∀ C ∈ comps, failC C → max 2 (2 * (ports C).card - 2) ≤ C.card := by
    intro C hC hfail
    obtain ⟨v0, _, rfl⟩ := Finset.mem_image.mp hC
    have hne : (comp v0).Nonempty := ⟨v0, hcomp_self v0⟩
    have hge2 : 2 ≤ (comp v0).card := by
      by_contra hlt
      have hc1 : (comp v0).card = 1 := by
        have := Finset.card_pos.mpr hne; omega
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hc1
      apply hfail
      let col0 : Fin 3 :=
        match fixed u with
        | some a => a
        | none => if h : ∃ i, port i = u then refColor (Classical.choose h) else 0
      refine ⟨fun _ => col0, ?_, ?_, ?_⟩
      · intro a ha b hb hadj
        rw [hu, Finset.mem_singleton] at ha hb; subst ha; subst hb
        exact (G.loopless.irrefl _ hadj).elim
      · intro v hv a ha
        rw [hu, Finset.mem_singleton] at hv; subst hv
        simp [col0, ha]
      · intro i hi _
        have hpi : port i = u := Finset.mem_singleton.mp (hu ▸ (Finset.mem_filter.mp hi).2)
        have hhex : ∃ j, port j = u := ⟨i, hpi⟩
        have hch : Classical.choose hhex = i := port.injective ((Classical.choose_spec hhex).trans hpi.symm)
        have hfn : fixed u = none := hpi ▸ (hport i).2
        dsimp only [col0]; rw [hfn, dite_eq_left hhex, hch]
    have hdeg_lb : 2 * ((comp v0).card - 1) ≤ (comp v0).sum (fun u => ((comp v0).filter (fun w => G.Adj u w)).card) :=
      sum_deg_ge_connected G (comp v0).card (comp v0) rfl hne (hcomp_conn _ hC)
    have hdeg_ub : (comp v0).sum (fun u => ((comp v0).filter (fun w => G.Adj u w)).card) ≤
        (ports (comp v0)).card + 3 * ((comp v0).card - (ports (comp v0)).card) := by
      let Pimg : Finset (Fin n) := (ports (comp v0)).image port
      have hPsub : Pimg ⊆ comp v0 := by
        intro v hv
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
        exact (Finset.mem_filter.mp hi).2
      have hPcard : Pimg.card = (ports (comp v0)).card := Finset.card_image_of_injective _ port.injective
      rw [← Finset.sum_sdiff hPsub]
      have hsumP : Pimg.sum (fun u => ((comp v0).filter (fun w => G.Adj u w)).card) ≤ Pimg.card := by
        calc Pimg.sum (fun u => ((comp v0).filter (fun w => G.Adj u w)).card)
            ≤ Pimg.sum (fun _ => 1) := by
              refine Finset.sum_le_sum fun u hu => ?_
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
              calc ((comp v0).filter (fun w => G.Adj (port i) w)).card
                  ≤ (Finset.univ.filter (fun w => G.Adj (port i) w)).card :=
                    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
                _ = 1 := (hport i).1
          _ = Pimg.card := by simp
      have hsumI : (comp v0 \ Pimg).sum (fun u => ((comp v0).filter (fun w => G.Adj u w)).card) ≤
          3 * (comp v0 \ Pimg).card := by
        calc (comp v0 \ Pimg).sum (fun u => ((comp v0).filter (fun w => G.Adj u w)).card)
            ≤ (comp v0 \ Pimg).sum (fun _ => 3) := by
              refine Finset.sum_le_sum fun u _ => ?_
              calc ((comp v0).filter (fun w => G.Adj u w)).card
                  ≤ (Finset.univ.filter (fun w => G.Adj u w)).card :=
                    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
                _ ≤ 3 := hdeg3 u
          _ = (comp v0 \ Pimg).card * 3 := Finset.sum_const_nat (fun _ _ => rfl)
          _ = 3 * (comp v0 \ Pimg).card := Nat.mul_comm _ _
      rw [Finset.card_sdiff_of_subset hPsub, hPcard] at hsumI
      omega
    have hple := hports_card_le (comp v0)
    omega
  by_cases hempty_fail : ∃ C₀ ∈ comps, failC C₀ ∧ ports C₀ = ∅
  · obtain ⟨C₀, hC₀, hfail0, hports0⟩ := hempty_fail
    refine ⟨{∅}, ?_, ?_, ?_, ?_⟩
    · intro A hA B hB hne
      simp only [Finset.mem_singleton] at hA hB
      exact absurd (hA.trans hB.symm) hne
    · intro _; rfl
    · intro x
      rw [hfx_comps x]
      constructor
      · intro hall A hA
        rw [Finset.mem_singleton] at hA; subst hA
        exact (hok_iff C₀ hC₀ x).mp (hall C₀ hC₀) hfail0 |> fun ⟨i, hi, _⟩ => by rw [hports0] at hi; exact absurd hi (Finset.notMem_empty i)
      · intro h
        obtain ⟨i, hi, _⟩ := h ∅ (Finset.mem_singleton_self ∅)
        exact absurd hi (Finset.notMem_empty i)
    · have hunused_eq : (Finset.univ \ ({∅} : Finset (Finset (Fin k))).biUnion (fun A => A)).card = k := by
        simp [Fintype.card_fin]
      have hsum_ports : (comps.erase C₀).sum (fun C => (ports C).card) = k := by
        have hbi : (comps.erase C₀).biUnion ports = Finset.univ := by
          ext i
          simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
          have hci : comp (port i) ∈ comps := Finset.mem_image_of_mem comp (Finset.mem_univ _)
          have hi_in : i ∈ ports (comp (port i)) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hcomp_self (port i)⟩
          have hne0 : comp (port i) ≠ C₀ := by
            intro e; rw [e, hports0] at hi_in; exact Finset.notMem_empty i hi_in
          exact ⟨comp (port i), Finset.mem_erase.mpr ⟨hne0, hci⟩, hi_in⟩
        have h := Finset.card_biUnion (s := comps.erase C₀) (t := ports)
          (fun C₁ h1 C₂ h2 hne => hports_disj C₁ (Finset.mem_of_mem_erase h1) C₂ (Finset.mem_of_mem_erase h2) hne)
        rw [hbi, Finset.card_univ, Fintype.card_fin] at h
        exact h.symm
      have hpar := hunused_parity (comps.erase C₀) (Finset.erase_subset C₀ comps)
      rw [hsum_ports] at hpar
      have hc0 := hfail_card C₀ hC₀ hfail0
      have htot : C₀.card + (comps.erase C₀).sum Finset.card = n := by
        rw [Finset.add_sum_erase comps Finset.card hC₀, hcomp_sum]
      dsimp only
      simp only [Finset.sum_singleton, Finset.card_empty, Nat.mul_zero, Nat.zero_sub]
      have hle : max 2 0 + k + k % 2 ≤ s := by omega
      have hu : ∀ a b : ℕ, a = b → max 2 0 + a + a % 2 ≤ s → max 2 0 + b + b % 2 ≤ s := by
        rintro a _ rfl h; exact h
      refine hu k _ ?_ hle
      convert hunused_eq.symm
  · push Not at hempty_fail
    let failComps : Finset (Finset (Fin n)) := comps.filter failC
    let okComps : Finset (Finset (Fin n)) := comps.filter (fun C => ¬ failC C)
    let F : Finset (Finset (Fin k)) := failComps.image ports
    have hports_inj : Set.InjOn ports (failComps : Set (Finset (Fin n))) := by
      intro C₁ h1 C₂ h2 heq
      have h1' := Finset.mem_filter.mp h1
      have h2' := Finset.mem_filter.mp h2
      have hne1 : (ports C₁).Nonempty := hempty_fail C₁ h1'.1 h1'.2
      obtain ⟨i, hi⟩ := hne1
      by_contra hne
      exact Finset.disjoint_left.mp (hports_disj C₁ h1'.1 C₂ h2'.1 hne) hi (heq ▸ hi)
    refine ⟨F, ?_, ?_, ?_, ?_⟩
    · intro A hA B hB hne
      obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp hB
      have hneC : C₁ ≠ C₂ := fun e => hne (e ▸ rfl)
      exact hports_disj C₁ (Finset.mem_filter.mp hC₁).1 C₂ (Finset.mem_filter.mp hC₂).1 hneC
    · intro h0
      obtain ⟨C, hC, hpe⟩ := Finset.mem_image.mp h0
      exact absurd hpe (Finset.nonempty_iff_ne_empty.mp (hempty_fail C (Finset.mem_filter.mp hC).1 (Finset.mem_filter.mp hC).2))
    · intro x
      rw [hfx_comps x]
      constructor
      · intro hall A hA
        obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hA
        have hC' := Finset.mem_filter.mp hC
        exact (hok_iff C hC'.1 x).mp (hall C hC'.1) hC'.2
      · intro hall C hC
        rw [hok_iff C hC x]
        intro hfail
        exact hall (ports C) (Finset.mem_image_of_mem ports (Finset.mem_filter.mpr ⟨hC, hfail⟩))
    · have hFsum : F.sum (fun A => max 2 (2 * A.card - 2)) =
          failComps.sum (fun C => max 2 (2 * (ports C).card - 2)) :=
        Finset.sum_image hports_inj
      have hfail_le : failComps.sum (fun C => max 2 (2 * (ports C).card - 2)) ≤ failComps.sum Finset.card :=
        Finset.sum_le_sum fun C hC => hfail_card C (Finset.mem_filter.mp hC).1 (Finset.mem_filter.mp hC).2
      have hunused_set : Finset.univ \ F.biUnion (fun A => A) = okComps.biUnion ports := by
        ext i
        simp only [F, okComps, failComps, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
        constructor
        · intro hnot
          have hci : comp (port i) ∈ comps := Finset.mem_image_of_mem comp (Finset.mem_univ _)
          have hi_in : i ∈ ports (comp (port i)) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hcomp_self (port i)⟩
          have hnf : ¬ failC (comp (port i)) := fun hf =>
            hnot ⟨ports (comp (port i)), ⟨comp (port i), ⟨hci, hf⟩, rfl⟩, hi_in⟩
          exact ⟨comp (port i), ⟨hci, hnf⟩, hi_in⟩
        · rintro ⟨C, ⟨hC, hnf⟩, hiC⟩ ⟨A, ⟨C', ⟨hC', hf'⟩, rfl⟩, hiC'⟩
          have heqC : C = C' := by
            by_contra hne
            exact Finset.disjoint_left.mp (hports_disj C hC C' hC' hne) hiC hiC'
          exact hnf (heqC ▸ hf')
      have hunused_sum : (Finset.univ \ F.biUnion (fun A => A)).card = okComps.sum (fun C => (ports C).card) := by
        rw [hunused_set]
        exact Finset.card_biUnion (fun C₁ h1 C₂ h2 hne =>
          hports_disj C₁ (Finset.mem_filter.mp h1).1 C₂ (Finset.mem_filter.mp h2).1 hne)
      have hpar := hunused_parity okComps (Finset.filter_subset _ comps)
      have htot : failComps.sum Finset.card + okComps.sum Finset.card = n := by
        rw [Finset.sum_filter_add_sum_filter_not comps failC Finset.card, hcomp_sum]
      dsimp only
      rw [hFsum]
      have hle : failComps.sum (fun C => max 2 (2 * (ports C).card - 2)) + okComps.sum (fun C => (ports C).card) +
          (okComps.sum (fun C => (ports C).card)) % 2 ≤ s := by omega
      have hu : ∀ a b : ℕ, a = b →
          failComps.sum (fun C => max 2 (2 * (ports C).card - 2)) + a + a % 2 ≤ s →
          failComps.sum (fun C => max 2 (2 * (ports C).card - 2)) + b + b % 2 ≤ s := by
        rintro a _ rfl h; exact h
      refine hu (okComps.sum (fun C => (ports C).card)) _ ?_ hle
      convert hunused_sum.symm

private structure BlockHost (b : ℕ) where
  W : Type
  fintypeW : Fintype W
  decEqW : DecidableEq W
  G : SimpleGraph W
  decAdj : DecidableRel G.Adj
  port : Fin b ↪ W
  refColor : Fin b → Fin 3
  fixed : W → Option (Fin 3)
  card_eq : @Fintype.card W fintypeW = max 2 (2 * b - 2)
  deg_le3 : ∀ v, (@Finset.univ W fintypeW |>.filter (fun w => G.Adj v w)).card ≤ 3
  colorable : ∃ c : W → Fin 3, ∀ u v, G.Adj u v → c u ≠ c v
  port_spec : ∀ i, (@Finset.univ W fintypeW |>.filter (fun w => G.Adj (port i) w)).card = 1 ∧ fixed (port i) = none
  fixed_spec : ∀ v a, fixed v = some a → (@Finset.univ W fintypeW |>.filter (fun w => G.Adj v w)).card = 1
  resp_iff : ∀ x : Fin b → Bool,
    (∃ c : W → Fin 3, (∀ u v, G.Adj u v → c u ≠ c v) ∧
      (∀ v a, fixed v = some a → c v = a) ∧
      (∀ i, x i = false → c (port i) = refColor i)) ↔
    ∃ i : Fin b, x i = true

private structure TreeSpec (m : ℕ) where
  W : Type
  fintypeW : Fintype W
  decEqW : DecidableEq W
  G : SimpleGraph W
  decAdj : DecidableRel G.Adj
  port : Fin (m + 2) ↪ W
  refColor : Fin (m + 2) → Fin 3
  card_eq : @Fintype.card W fintypeW = 2 * m + 2
  conn : ∀ u v : W, ReachIn G (@Finset.univ W fintypeW) u v
  deg_le3 : ∀ v, (@Finset.univ W fintypeW |>.filter (fun w => G.Adj v w)).card ≤ 3
  colorable : ∃ c : W → Fin 3, ∀ u v, G.Adj u v → c u ≠ c v
  port_deg1 : ∀ i, (@Finset.univ W fintypeW |>.filter (fun w => G.Adj (port i) w)).card = 1
  all_pinned_fail : ¬ ∃ c : W → Fin 3,
    (∀ u v, G.Adj u v → c u ≠ c v) ∧ ∀ i, c (port i) = refColor i

private def fin3_other1 (a : Fin 3) : Fin 3 := ⟨(a.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
private def fin3_other2 (a : Fin 3) : Fin 3 := ⟨(a.val + 2) % 3, Nat.mod_lt _ (by omega)⟩

private theorem fin3_forced (a c : Fin 3) (h1 : c ≠ fin3_other1 a) (h2 : c ≠ fin3_other2 a) : c = a := by
  fin_cases a <;> fin_cases c <;> simp_all [fin3_other1, fin3_other2]

private theorem fin3_other1_ne (a : Fin 3) : fin3_other1 a ≠ a := by
  fin_cases a <;> decide

private noncomputable def treeBase : TreeSpec 0 :=
    { W := Fin 2
      fintypeW := inferInstance
      decEqW := inferInstance
      G := { Adj := fun u v => u ≠ v, symm := ⟨fun _ _ h => h.symm⟩, loopless := ⟨fun _ h => h rfl⟩ }
      decAdj := inferInstance
      port := Function.Embedding.refl (Fin 2)
      refColor := fun _ => 0
      card_eq := by decide
      conn := fun u v => by
        by_cases h : u = v
        · subst h; exact ⟨0, WalkIn.zero (Finset.mem_univ _)⟩
        · exact ⟨1, WalkIn.step (Finset.mem_univ _) h (WalkIn.zero (Finset.mem_univ _))⟩
      deg_le3 := fun v => by fin_cases v <;> decide
      colorable := ⟨fun u => if u = 0 then 0 else 1, fun u v h => by fin_cases u <;> fin_cases v <;> simp_all⟩
      port_deg1 := fun i => by fin_cases i <;> decide
      all_pinned_fail := by
        rintro ⟨c, hp, hpin⟩
        exact hp 0 1 (by decide) ((hpin 0).trans (hpin 1).symm) }

private noncomputable def treeStep (m : ℕ) (T : TreeSpec m) : TreeSpec (m + 1) :=
    letI : Fintype T.W := T.fintypeW
    letI : DecidableEq T.W := T.decEqW
    letI : DecidableRel T.G.Adj := T.decAdj
    let w0 : T.W := T.port 0
    let a0 : Fin 3 := T.refColor 0
    let G' : SimpleGraph (T.W ⊕ Fin 2) :=
      { Adj := fun x y => match x, y with
          | Sum.inl u, Sum.inl v => T.G.Adj u v
          | Sum.inl u, Sum.inr _ => u = w0
          | Sum.inr _, Sum.inl v => v = w0
          | Sum.inr _, Sum.inr _ => False
        symm := ⟨fun x y h => by
          cases x with
          | inl u =>
            cases y with
            | inl v => exact T.G.symm.symm u v h
            | inr _ => exact h
          | inr _ =>
            cases y with
            | inl v => exact h
            | inr _ => exact h.elim⟩
        loopless := ⟨fun x h => by
          cases x with
          | inl u => exact T.G.loopless.irrefl u h
          | inr _ => exact h⟩ }
    letI : DecidableRel G'.Adj := Classical.decRel _
    let pfun : Fin (m + 3) → T.W ⊕ Fin 2 := fun i =>
      if h0 : i.val = 0 then Sum.inr 0
      else if h1 : i.val = 1 then Sum.inr 1
      else Sum.inl (T.port ⟨i.val - 1, by omega⟩)
    have p_inj : Function.Injective pfun := by
      intro i j hij
      dsimp only [pfun] at hij
      by_cases hi0 : i.val = 0
      · rw [dite_eq_left hi0] at hij
        by_cases hj0 : j.val = 0
        · exact Fin.ext (hi0.trans hj0.symm)
        · rw [dite_eq_right hj0] at hij
          by_cases hj1 : j.val = 1
          · rw [dite_eq_left hj1] at hij; exact absurd (Sum.inr.inj hij) (by decide)
          · rw [dite_eq_right hj1] at hij; exact absurd hij (by simp)
      · rw [dite_eq_right hi0] at hij
        by_cases hi1 : i.val = 1
        · rw [dite_eq_left hi1] at hij
          by_cases hj0 : j.val = 0
          · rw [dite_eq_left hj0] at hij; exact absurd (Sum.inr.inj hij) (by decide)
          · rw [dite_eq_right hj0] at hij
            by_cases hj1 : j.val = 1
            · exact Fin.ext (hi1.trans hj1.symm)
            · rw [dite_eq_right hj1] at hij; exact absurd hij (by simp)
        · rw [dite_eq_right hi1] at hij
          by_cases hj0 : j.val = 0
          · rw [dite_eq_left hj0] at hij; exact absurd hij (by simp)
          · rw [dite_eq_right hj0] at hij
            by_cases hj1 : j.val = 1
            · rw [dite_eq_left hj1] at hij; exact absurd hij (by simp)
            · rw [dite_eq_right hj1] at hij
              have h2 := T.port.injective (Sum.inl.inj hij)
              have h3 := congrArg Fin.val h2
              dsimp only at h3
              exact Fin.ext (by omega)
    let ref' : Fin (m + 3) → Fin 3 := fun i =>
      if i.val = 0 then fin3_other1 a0
      else if i.val = 1 then fin3_other2 a0
      else T.refColor ⟨i.val - 1, by omega⟩
    have hstep_inl : ∀ {u v : T.W} {d : ℕ}, WalkIn T.G Finset.univ u v d →
        WalkIn G' Finset.univ (Sum.inl u) (Sum.inl v) d := by
      intro u v d hw
      induction hw with
      | zero _ => exact WalkIn.zero (Finset.mem_univ _)
      | step _ hadj _ ih => exact WalkIn.step (Finset.mem_univ _) hadj ih
    have hconn' : ∀ x y : T.W ⊕ Fin 2, ReachIn G' Finset.univ x y := by
      have hto0 : ∀ x : T.W ⊕ Fin 2, ReachIn G' Finset.univ x (Sum.inl w0) := by
        intro x
        cases x with
        | inl u =>
          obtain ⟨d, hw⟩ := T.conn u w0
          exact ⟨d, hstep_inl hw⟩
        | inr j =>
          exact ⟨1, WalkIn.step (Finset.mem_univ _) rfl (WalkIn.zero (Finset.mem_univ _))⟩
      intro x y
      exact reachIn_trans (hto0 x) (reachIn_symm (hto0 y))
    have hdeg_inr : ∀ j : Fin 2, (Finset.univ.filter (fun y => G'.Adj (Sum.inr j) y)).card = 1 := by
      intro j
      have heq : Finset.univ.filter (fun y => G'.Adj (Sum.inr j) y) = {Sum.inl w0} := by
        ext y
        cases y with
        | inl v => simp [G']
        | inr k => simp [G']
      rw [heq, Finset.card_singleton]
    have hdeg_inl_ne : ∀ u : T.W, u ≠ w0 →
        (Finset.univ.filter (fun y => G'.Adj (Sum.inl u) y)).card =
          (Finset.univ.filter (fun v => T.G.Adj u v)).card := by
      intro u hu
      symm
      refine Finset.card_bij (fun v _ => Sum.inl v) ?_ ?_ ?_
      · intro v hv; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
      · intro a _ b _ h; exact Sum.inl.inj h
      · intro y hy
        cases y with
        | inl v => exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩, rfl⟩
        | inr j => exact absurd (Finset.mem_filter.mp hy).2 hu
    have hdeg_w0 : (Finset.univ.filter (fun y => G'.Adj (Sum.inl w0) y)).card = 3 := by
      have hpart : Finset.univ.filter (fun y => G'.Adj (Sum.inl w0) y) =
          (Finset.univ.filter (fun v => T.G.Adj w0 v)).image Sum.inl ∪ {Sum.inr 0, Sum.inr 1} := by
        ext y
        cases y with
        | inl v => simp [G']
        | inr j =>
          simp only [G', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_image, reduceCtorEq, and_false, exists_false, false_or, Finset.mem_insert,
            Finset.mem_singleton, Sum.inr.injEq, true_iff]
          fin_cases j <;> simp
      have hdisj : Disjoint ((Finset.univ.filter (fun v => T.G.Adj w0 v)).image Sum.inl)
          ({Sum.inr 0, Sum.inr 1} : Finset (T.W ⊕ Fin 2)) := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy1
        simp at hy2
      rw [hpart, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ Sum.inl_injective, T.port_deg1 0,
        Finset.card_pair (fun h => by cases h)]
    { W := T.W ⊕ Fin 2
      fintypeW := inferInstance
      decEqW := inferInstance
      G := G'
      decAdj := inferInstance
      port := ⟨pfun, p_inj⟩
      refColor := ref'
      card_eq := by
        rw [Fintype.card_sum, T.card_eq, Fintype.card_fin]
        omega
      conn := hconn'
      deg_le3 := fun x => by
        cases x with
        | inl u =>
          by_cases hu : u = w0
          · subst hu; rw [hdeg_w0]
          · rw [hdeg_inl_ne u hu]; exact T.deg_le3 u
        | inr j => rw [hdeg_inr j]; omega
      colorable := by
        obtain ⟨c, hc⟩ := T.colorable
        refine ⟨fun x => match x with | Sum.inl u => c u | Sum.inr _ => fin3_other1 (c w0), ?_⟩
        intro x y hadj
        cases x with
        | inl u =>
          cases y with
          | inl v => exact hc u v hadj
          | inr j =>
            have hu : u = w0 := hadj
            subst hu
            exact (fin3_other1_ne (c w0)).symm
        | inr j =>
          cases y with
          | inl v =>
            have hv : v = w0 := hadj
            subst hv
            exact fin3_other1_ne (c w0)
          | inr k => exact hadj.elim
      port_deg1 := fun i => by
        show (Finset.univ.filter (fun w => G'.Adj (pfun i) w)).card = 1
        by_cases h0 : i.val = 0
        · have hp : pfun i = Sum.inr 0 := by dsimp only [pfun]; exact dite_eq_left h0
          rw [hp]; exact hdeg_inr 0
        · by_cases h1 : i.val = 1
          · have hp : pfun i = Sum.inr 1 := by dsimp only [pfun]; rw [dite_eq_right h0, dite_eq_left h1]
            rw [hp]; exact hdeg_inr 1
          · have hp : pfun i = Sum.inl (T.port ⟨i.val - 1, by omega⟩) := by
              dsimp only [pfun]; rw [dite_eq_right h0, dite_eq_right h1]
            rw [hp]
            have hne : T.port ⟨i.val - 1, by omega⟩ ≠ w0 := fun e => by
              have hval : (⟨i.val - 1, by omega⟩ : Fin (m + 2)).val = (0 : Fin (m + 2)).val :=
                congrArg Fin.val (T.port.injective e)
              dsimp only [Fin.val_zero] at hval
              omega
            rw [hdeg_inl_ne _ hne]
            exact T.port_deg1 _
      all_pinned_fail := by
        rintro ⟨c, hcp, hpin⟩
        have hc0 : c (Sum.inr 0) = fin3_other1 a0 := by
          have := hpin ⟨0, by omega⟩
          simpa [pfun, ref'] using this
        have hc1 : c (Sum.inr 1) = fin3_other2 a0 := by
          have := hpin ⟨1, by omega⟩
          simpa [pfun, ref'] using this
        have hcw0 : c (Sum.inl w0) = a0 := by
          apply fin3_forced a0 (c (Sum.inl w0))
          · rw [← hc0]; exact hcp (Sum.inl w0) (Sum.inr 0) rfl
          · rw [← hc1]; exact hcp (Sum.inl w0) (Sum.inr 1) rfl
        apply T.all_pinned_fail
        refine ⟨fun u => c (Sum.inl u), fun u v hadj => hcp (Sum.inl u) (Sum.inl v) hadj, fun j => ?_⟩
        by_cases hj : j.val = 0
        · have hj0 : j = 0 := Fin.ext hj
          subst hj0
          exact hcw0
        · have hjlt : j.val < m + 2 := j.isLt
          have hpin' := hpin ⟨j.val + 1, by omega⟩
          have hne0 : j.val + 1 ≠ 0 := by omega
          have hne1 : j.val + 1 ≠ 1 := by omega
          have hsub : (⟨j.val + 1 - 1, by omega⟩ : Fin (m + 2)) = j := Fin.ext (by dsimp only; omega)
          dsimp only [Function.Embedding.coeFn_mk, pfun, ref'] at hpin'
          rw [dite_eq_right hne0, dite_eq_right hne1, ite_eq_right hne0, ite_eq_right hne1, hsub] at hpin'
          exact hpin' }

private noncomputable def treeBuild : ∀ m : ℕ, TreeSpec m
  | 0 => treeBase
  | m + 1 => treeStep m (treeBuild m)

private noncomputable def failBlock : ∀ b : ℕ, BlockHost b
  | 0 =>
    { W := Fin 2
      fintypeW := inferInstance
      decEqW := inferInstance
      G := { Adj := fun u v => u ≠ v, symm := ⟨fun _ _ h => h.symm⟩, loopless := ⟨fun _ h => h rfl⟩ }
      decAdj := inferInstance
      port := ⟨fun i => i.elim0, fun i => i.elim0⟩
      refColor := fun i => i.elim0
      fixed := fun _ => some 0
      card_eq := by decide
      deg_le3 := fun v => by fin_cases v <;> decide
      colorable := ⟨fun u => if u = 0 then 0 else 1, fun u v h => by fin_cases u <;> fin_cases v <;> simp_all⟩
      port_spec := fun i => i.elim0
      fixed_spec := fun v _ _ => by fin_cases v <;> decide
      resp_iff := fun _ => by
        constructor
        · rintro ⟨c, hp, hfx, _⟩
          exact absurd ((hfx 0 0 rfl).trans (hfx 1 0 rfl).symm) (hp 0 1 (by decide))
        · rintro ⟨i, _⟩; exact i.elim0 }
  | 1 =>
    { W := Fin 2
      fintypeW := inferInstance
      decEqW := inferInstance
      G := { Adj := fun u v => u ≠ v, symm := ⟨fun _ _ h => h.symm⟩, loopless := ⟨fun _ h => h rfl⟩ }
      decAdj := inferInstance
      port := ⟨fun _ => 0, fun i j _ => Subsingleton.elim i j⟩
      refColor := fun _ => 0
      fixed := fun v => if v = 1 then some 0 else none
      card_eq := by decide
      deg_le3 := fun v => by fin_cases v <;> decide
      colorable := ⟨fun u => if u = 0 then 1 else 0, fun u v h => by fin_cases u <;> fin_cases v <;> simp_all⟩
      port_spec := fun i => by fin_cases i; exact ⟨by decide, by decide⟩
      fixed_spec := fun v _ _ => by fin_cases v <;> decide
      resp_iff := fun x => by
        constructor
        · rintro ⟨c, hp, hfx, hpin⟩
          refine ⟨0, ?_⟩
          by_contra hx
          have hxf : x 0 = false := Bool.eq_false_iff.mpr hx
          exact hp 0 1 (by decide) ((hpin 0 hxf).trans (hfx 1 0 rfl).symm)
        · rintro ⟨i, hi⟩
          have hi0 : i = 0 := Subsingleton.elim i 0
          subst hi0
          refine ⟨fun v => if v = 0 then 1 else 0,
            fun u v h => by fin_cases u <;> fin_cases v <;> simp_all,
            fun v a ha => by fin_cases v <;> simp_all,
            fun j hj => by
              have : j = 0 := Subsingleton.elim j 0
              subst this; rw [hi] at hj; exact Bool.noConfusion hj⟩ }
  | m + 2 =>
    let T := treeBuild m
    letI : Fintype T.W := T.fintypeW
    letI : DecidableEq T.W := T.decEqW
    letI : DecidableRel T.G.Adj := T.decAdj
    { W := T.W
      fintypeW := T.fintypeW
      decEqW := T.decEqW
      G := T.G
      decAdj := T.decAdj
      port := T.port
      refColor := T.refColor
      fixed := fun _ => none
      card_eq := by rw [T.card_eq]; omega
      deg_le3 := T.deg_le3
      colorable := T.colorable
      port_spec := fun i => ⟨T.port_deg1 i, rfl⟩
      fixed_spec := fun _ _ h => by cases h
      resp_iff := fun x => by
        constructor
        · rintro ⟨c, hcp, _, hpin⟩
          by_contra hnone
          push Not at hnone
          exact T.all_pinned_fail ⟨c, hcp, fun i => hpin i (Bool.eq_false_iff.mpr (hnone i))⟩
        · rintro ⟨i0, hxi0⟩
          let P : Finset T.W := Finset.univ.filter (fun v => ∃ i, T.port i = v ∧ x i = false)
          let pin : T.W → Fin 3 := fun v =>
            if h : ∃ i, T.port i = v then T.refColor (Classical.choose h) else 0
          have hPdeg : ∀ p ∈ P, (Finset.univ.filter (fun w => T.G.Adj p w)).card = 1 := by
            intro p hp
            obtain ⟨i, rfl, _⟩ := (Finset.mem_filter.mp hp).2
            exact T.port_deg1 i
          have hrnotP : T.port i0 ∉ P := by
            intro hp
            obtain ⟨i, heq, hxi⟩ := (Finset.mem_filter.mp hp).2
            have : i = i0 := T.port.injective heq
            subst this; rw [hxi0] at hxi; exact Bool.noConfusion hxi
          obtain ⟨c, hcp, hcpin⟩ := component_release_colorable T.G T.deg_le3
            (fun _ _ w _ => Finset.mem_univ w) (fun u _ v _ => T.conn u v)
            (Finset.subset_univ P) hPdeg (Finset.mem_univ _) hrnotP (T.port_deg1 i0) pin
          refine ⟨c, fun u v hadj => hcp u (Finset.mem_univ _) v (Finset.mem_univ _) hadj,
            (fun _ _ h => by cases h), fun i hxi => ?_⟩
          have hp : T.port i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, rfl, hxi⟩
          rw [hcpin (T.port i) hp]
          have hhex : ∃ j, T.port j = T.port i := ⟨i, rfl⟩
          have hch : Classical.choose hhex = i := T.port.injective (Classical.choose_spec hhex)
          simp only [pin, dite_eq_left hhex, hch] }

private theorem backward_dir (k s : ℕ) (f : (Fin k → Bool) → Bool) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    (∃ F : Finset (Finset (Fin k)),
      (∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B) ∧
      (∅ ∈ F → F = {∅}) ∧
      (∀ x, f x = true ↔ ∀ A ∈ F, ∃ i ∈ A, x i = true) ∧
      let unused := (Finset.univ \ F.biUnion (fun A => A)).card
      F.sum (fun A => max 2 (2 * A.card - 2)) + unused + unused % 2 ≤ s) →
    ∃ n, n ≤ s ∧
      ∃ (G : SimpleGraph (Fin n)) (port : Fin k ↪ Fin n)
        (refColor : Fin k → Fin 3) (fixed : Fin n → Option (Fin 3)),
        let deg := fun v : Fin n => (Finset.univ.filter (fun w => G.Adj v w)).card
        let proper := fun c : Fin n → Fin 3 => ∀ v w, G.Adj v w → c v ≠ c w
        (∀ v, deg v ≤ 3) ∧ (∃ c, proper c) ∧
        (∀ i, deg (port i) = 1 ∧ fixed (port i) = none) ∧
        (∀ v a, fixed v = some a → deg v = 1) ∧
        ∀ x, f x = true ↔ ∃ c, proper c ∧
          (∀ v a, fixed v = some a → c v = a) ∧
          ∀ i, x i = false → c (port i) = refColor i := by
  intro hF
  classical
  obtain ⟨F, hdisj, _, hf_iff, hbud⟩ := hF
  let Uset : Finset (Fin k) := Finset.univ \ F.biUnion (fun A => A)
  let u : ℕ := Uset.card
  let M : ℕ := u + u % 2
  have hM_even : M % 2 = 0 := by omega
  let eU : ↥Uset ≃ Fin u := Fintype.equivFinOfCardEq (by simp [u])
  let eA : ∀ A : ↥F, ↥A.1 ≃ Fin A.1.card := fun A => Fintype.equivFinOfCardEq (by simp)
  let BH : ∀ A : ↥F, BlockHost A.1.card := fun A => failBlock A.1.card
  let : ∀ A : ↥F, Fintype (BH A).W := fun A => (BH A).fintypeW
  let : ∀ A : ↥F, DecidableEq (BH A).W := fun A => (BH A).decEqW
  let : ∀ A : ↥F, DecidableRel (BH A).G.Adj := fun A => (BH A).decAdj
  let V : Type := (Σ A : ↥F, (BH A).W) ⊕ Fin M
  let Gv : SimpleGraph V :=
    { Adj := fun x y => match x, y with
        | Sum.inl ⟨A, w₁⟩, Sum.inl ⟨B, w₂⟩ => ∃ h : A = B, (BH B).G.Adj (h ▸ w₁) w₂
        | Sum.inr a, Sum.inr b => a.val / 2 = b.val / 2 ∧ a ≠ b
        | _, _ => False
      symm := ⟨fun x y h => by
        cases x with
        | inl p1 =>
          cases y with
          | inl p2 =>
            rcases p1 with ⟨A, w₁⟩; rcases p2 with ⟨B, w₂⟩
            rcases h with ⟨rfl, hadj⟩
            exact ⟨rfl, (BH A).G.symm.symm _ _ hadj⟩
          | inr _ => exact h.elim
        | inr a =>
          cases y with
          | inl _ => exact h.elim
          | inr b => exact ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun x h => by
        cases x with
        | inl p => rcases p with ⟨A, w⟩; rcases h with ⟨_, hadj⟩; exact (BH A).G.loopless.irrefl w hadj
        | inr a => exact h.2 rfl⟩ }
  have hcardV : Fintype.card V = F.sum (fun A => max 2 (2 * A.card - 2)) + u + u % 2 := by
    rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
    have hsum : ∑ A : ↥F, Fintype.card (BH A).W = F.sum (fun A => max 2 (2 * A.card - 2)) := by
      rw [← Finset.sum_attach F (fun A => max 2 (2 * A.card - 2))]
      refine Finset.sum_congr rfl fun A _ => (BH A).card_eq
    rw [hsum]
    omega
  have hmem_unique : ∀ i : Fin k, ∀ A B : ↥F, i ∈ A.1 → i ∈ B.1 → A = B := by
    intro i A B hA hB
    by_contra hne
    have hne' : A.1 ≠ B.1 := fun e => hne (Subtype.ext e)
    exact Finset.disjoint_left.mp (hdisj A.1 A.2 B.1 B.2 hne') hA hB
  let portV_fn : Fin k → V := fun i =>
    if h : ∃ A : ↥F, i ∈ A.1 then
      let A := Classical.choose h
      Sum.inl ⟨A, (BH A).port (eA A ⟨i, Classical.choose_spec h⟩)⟩
    else
      have hiU : i ∈ Uset := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun hm => by
        obtain ⟨A, hAF, hiA⟩ := Finset.mem_biUnion.mp hm
        exact h ⟨⟨A, hAF⟩, hiA⟩⟩
      Sum.inr ⟨(eU ⟨i, hiU⟩).val, by omega⟩
  have hportV_inj : Function.Injective portV_fn := by
    intro i j hij
    dsimp only [portV_fn] at hij
    split_ifs at hij with hi hj
    · have hsig := Sum.inl.inj hij
      have hval : ∀ (A B : ↥F) (hA : i ∈ A.1) (hB : j ∈ B.1),
          (⟨A, (BH A).port (eA A ⟨i, hA⟩)⟩ : Σ A : ↥F, (BH A).W) =
          ⟨B, (BH B).port (eA B ⟨j, hB⟩)⟩ → i = j := by
        rintro A _ hA hB h
        rcases Sigma.mk.inj_iff.mp h with ⟨rfl, hweq⟩
        exact congrArg Subtype.val ((eA A).injective ((BH A).port.injective (eq_of_heq hweq)))
      exact hval _ _ (Classical.choose_spec hi) (Classical.choose_spec hj) hsig
    · have hval := congrArg Fin.val (Sum.inr.inj hij)
      dsimp only at hval
      have heq := eU.injective (Fin.ext hval)
      exact congrArg Subtype.val heq
  let refV : Fin k → Fin 3 := fun i =>
    if h : ∃ A : ↥F, i ∈ A.1 then
      let A := Classical.choose h
      (BH A).refColor (eA A ⟨i, Classical.choose_spec h⟩)
    else
      have hiU : i ∈ Uset := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun hm => by
        obtain ⟨A, hAF, hiA⟩ := Finset.mem_biUnion.mp hm
        exact h ⟨⟨A, hAF⟩, hiA⟩⟩
      if (eU ⟨i, hiU⟩).val % 2 = 0 then 0 else 1
  let fixedV : V → Option (Fin 3) := fun v =>
    match v with
    | Sum.inl ⟨A, w⟩ => (BH A).fixed w
    | Sum.inr _ => none
  have hdeg_inl : ∀ A : ↥F, ∀ w : (BH A).W,
      (Finset.univ.filter (fun y : V => Gv.Adj (Sum.inl ⟨A, w⟩) y)).card =
        (Finset.univ.filter (fun w' => (BH A).G.Adj w w')).card := by
    intro A w
    symm
    refine Finset.card_bij (fun w' _ => Sum.inl ⟨A, w'⟩) ?_ ?_ ?_
    · intro w' hw'; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, (Finset.mem_filter.mp hw').2⟩
    · intro a _ b _ h
      have hs := Sum.inl.inj h
      exact eq_of_heq (Sigma.ext_iff.mp hs).2
    · intro y hy
      cases y with
      | inl p =>
        rcases p with ⟨B, w'⟩
        obtain ⟨rfl, hadj⟩ := (Finset.mem_filter.mp hy).2
        exact ⟨w', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
      | inr _ => exact ((Finset.mem_filter.mp hy).2).elim
  have hdeg_inr : ∀ a : Fin M, (Finset.univ.filter (fun y : V => Gv.Adj (Sum.inr a) y)).card = 1 := by
    intro a
    let partner : Fin M :=
      if h : a.val % 2 = 0 then ⟨a.val + 1, by omega⟩ else ⟨a.val - 1, by omega⟩
    have hfilt : Finset.univ.filter (fun y : V => Gv.Adj (Sum.inr a) y) = {Sum.inr partner} := by
      ext y
      cases y with
      | inl _ => simp [Gv]
      | inr b =>
        simp only [Gv, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hdiv, hne⟩
          congr 1
          apply Fin.ext
          have hnev : a.val ≠ b.val := fun e => hne (Fin.ext e)
          dsimp only [partner]
          split_ifs with hev <;> (dsimp only; omega)
        · intro hb
          have hb' := Sum.inr.inj hb
          subst hb'
          dsimp only [partner]
          split_ifs with hev
          · exact ⟨by dsimp only; omega, fun e => by have := congrArg Fin.val e; dsimp only at this; omega⟩
          · exact ⟨by dsimp only; omega, fun e => by have := congrArg Fin.val e; dsimp only at this; omega⟩
    rw [hfilt, Finset.card_singleton]
  let n : ℕ := Fintype.card V
  let eV : V ≃ Fin n := Fintype.equivFin V
  let Gn : SimpleGraph (Fin n) := SimpleGraph.comap eV.symm Gv
  let portn : Fin k ↪ Fin n := ⟨fun i => eV (portV_fn i), eV.injective.comp hportV_inj⟩
  let fixedn : Fin n → Option (Fin 3) := fun v => fixedV (eV.symm v)
  have hdeg_eq : ∀ (v : Fin n) (inst : DecidablePred (fun w => Gn.Adj v w)),
      (@Finset.filter (Fin n) (fun w => Gn.Adj v w) inst Finset.univ).card =
        (Finset.univ.filter (fun y : V => Gv.Adj (eV.symm v) y)).card := by
    intro v inst
    refine Finset.card_bij (fun w _ => eV.symm w) ?_ ?_ ?_
    · intro w hw; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
    · intro a _ b _ h; exact eV.symm.injective h
    · intro y hy
      refine ⟨eV y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eV.symm_apply_apply y⟩
      show Gv.Adj (eV.symm v) (eV.symm (eV y))
      rw [eV.symm_apply_apply]
      exact (Finset.mem_filter.mp hy).2
  have hns : n ≤ s := by
    have : n = F.sum (fun A => max 2 (2 * A.card - 2)) + u + u % 2 := hcardV
    rw [this]
    dsimp only at hbud
    convert hbud
  refine ⟨n, hns, Gn, portn, refV, fixedn, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    dsimp only
    rw [hdeg_eq v _]
    cases h : eV.symm v with
    | inl p => rcases p with ⟨A, w⟩; rw [hdeg_inl A w]; exact (BH A).deg_le3 w
    | inr a => rw [hdeg_inr a]; omega
  · choose cB hcB using fun A : ↥F => (BH A).colorable
    let cV : V → Fin 3 := fun x => match x with
      | Sum.inl ⟨A, w⟩ => cB A w
      | Sum.inr a => if a.val % 2 = 0 then 0 else 1
    refine ⟨fun v => cV (eV.symm v), fun v₁ v₂ hadj => ?_⟩
    dsimp only
    have hadj' : Gv.Adj (eV.symm v₁) (eV.symm v₂) := hadj
    generalize eV.symm v₁ = x at hadj' ⊢
    generalize eV.symm v₂ = y at hadj' ⊢
    cases x with
    | inl p1 =>
      cases y with
      | inl p2 =>
        rcases p1 with ⟨A, w₁⟩; rcases p2 with ⟨B, w₂⟩
        rcases hadj' with ⟨rfl, hw⟩
        exact hcB A w₁ w₂ hw
      | inr _ => exact hadj'.elim
    | inr a =>
      cases y with
      | inl _ => exact hadj'.elim
      | inr b =>
        rcases hadj' with ⟨hdiv, hne⟩
        have hnev : a.val ≠ b.val := fun e => hne (Fin.ext e)
        dsimp only [cV]
        split_ifs with h1 h2
        · omega
        · decide
        · decide
        · omega
  · intro i
    dsimp only
    rw [hdeg_eq (portn i) _]
    have hsym : eV.symm (portn i) = portV_fn i := eV.symm_apply_apply _
    rw [hsym]
    show (Finset.univ.filter (fun y : V => Gv.Adj (portV_fn i) y)).card = 1 ∧ fixedV (eV.symm (portn i)) = none
    rw [hsym]
    dsimp only [portV_fn]
    split_ifs with h
    · rw [hdeg_inl]; exact (BH (Classical.choose h)).port_spec _
    · exact ⟨hdeg_inr _, rfl⟩
  · intro v a ha
    dsimp only
    rw [hdeg_eq v _]
    dsimp only [fixedn] at ha
    cases h : eV.symm v with
    | inl p =>
      rcases p with ⟨A, w⟩
      rw [h] at ha
      rw [hdeg_inl A w]
      exact (BH A).fixed_spec w a ha
    | inr b => rw [h] at ha; dsimp only [fixedV] at ha; cases ha
  · intro x
    rw [hf_iff x]
    constructor
    · intro hall
      have hB : ∀ A : ↥F, ∃ c : (BH A).W → Fin 3,
          (∀ u v, (BH A).G.Adj u v → c u ≠ c v) ∧
          (∀ v a, (BH A).fixed v = some a → c v = a) ∧
          (∀ j : Fin A.1.card, x ((eA A).symm j).1 = false → c ((BH A).port j) = (BH A).refColor j) := by
        intro A
        rw [(BH A).resp_iff (fun j => x ((eA A).symm j).1)]
        obtain ⟨i, hiA, hxi⟩ := hall A.1 A.2
        refine ⟨eA A ⟨i, hiA⟩, ?_⟩
        simpa using hxi
      choose cB hcB using hB
      let cV : V → Fin 3 := fun y => match y with
        | Sum.inl ⟨A, w⟩ => cB A w
        | Sum.inr a => if a.val % 2 = 0 then 0 else 1
      refine ⟨fun v => cV (eV.symm v), ?_, ?_, ?_⟩
      · intro v₁ v₂ hadj
        dsimp only
        have hadj' : Gv.Adj (eV.symm v₁) (eV.symm v₂) := hadj
        generalize eV.symm v₁ = y₁ at hadj' ⊢
        generalize eV.symm v₂ = y₂ at hadj' ⊢
        cases y₁ with
        | inl p1 =>
          cases y₂ with
          | inl p2 =>
            rcases p1 with ⟨A, w₁⟩; rcases p2 with ⟨B, w₂⟩
            rcases hadj' with ⟨rfl, hw⟩
            exact (hcB A).1 w₁ w₂ hw
          | inr _ => exact hadj'.elim
        | inr a =>
          cases y₂ with
          | inl _ => exact hadj'.elim
          | inr b =>
            rcases hadj' with ⟨hdiv, hne⟩
            have hnev : a.val ≠ b.val := fun e => hne (Fin.ext e)
            dsimp only [cV]
            split_ifs with h1 h2
            · omega
            · decide
            · decide
            · omega
      · intro v a ha
        dsimp only
        dsimp only [fixedn] at ha
        cases h : eV.symm v with
        | inl p =>
          rcases p with ⟨A, w⟩
          rw [h] at ha
          exact (hcB A).2.1 w a ha
        | inr b => rw [h] at ha; dsimp only [fixedV] at ha; cases ha
      · intro i hxi
        dsimp only
        have hsym : eV.symm (portn i) = portV_fn i := eV.symm_apply_apply _
        rw [hsym]
        dsimp only [portV_fn, refV]
        split_ifs with h hpar
        · let A := Classical.choose h
          have hpin := (hcB A).2.2 (eA A ⟨i, Classical.choose_spec h⟩)
          simpa using hpin (by simpa using hxi)
        · simp [cV, hpar]
        · simp [cV, hpar]
    · rintro ⟨cn, hcp, hcfix, hcpin⟩ A hAF
      let As : ↥F := ⟨A, hAF⟩
      have hex : ∃ c : (BH As).W → Fin 3,
          (∀ u v, (BH As).G.Adj u v → c u ≠ c v) ∧
          (∀ v a, (BH As).fixed v = some a → c v = a) ∧
          (∀ j : Fin A.card, x ((eA As).symm j).1 = false → c ((BH As).port j) = (BH As).refColor j) := by
        refine ⟨fun w => cn (eV (Sum.inl ⟨As, w⟩)), ?_, ?_, ?_⟩
        · intro w₁ w₂ hw
          apply hcp
          show Gv.Adj (eV.symm (eV (Sum.inl ⟨As, w₁⟩))) (eV.symm (eV (Sum.inl ⟨As, w₂⟩)))
          rw [eV.symm_apply_apply, eV.symm_apply_apply]
          exact ⟨rfl, hw⟩
        · intro w a ha
          apply hcfix _ a
          show fixedV (eV.symm (eV (Sum.inl ⟨As, w⟩))) = some a
          rw [eV.symm_apply_apply]
          exact ha
        · intro j hxj
          let i : Fin k := ((eA As).symm j).1
          have hiA : i ∈ As.1 := ((eA As).symm j).2
          have hhex : ∃ B : ↥F, i ∈ B.1 := ⟨As, hiA⟩
          have hch : Classical.choose hhex = As := hmem_unique i (Classical.choose hhex) As (Classical.choose_spec hhex) hiA
          have hpi := hcpin i hxj
          have hport_eq : portn i = eV (Sum.inl ⟨As, (BH As).port j⟩) := by
            show eV (portV_fn i) = _
            congr 1
            dsimp only [portV_fn]
            rw [dite_eq_left hhex]
            have aux : ∀ (B : ↥F) (hB : i ∈ B.1), B = As →
                (Sum.inl ⟨B, (BH B).port (eA B ⟨i, hB⟩)⟩ : V) = Sum.inl ⟨As, (BH As).port j⟩ := by
              rintro _ hB rfl
              have hjeq : eA As ⟨i, hB⟩ = j := by simp [i]
              rw [hjeq]
            exact aux _ (Classical.choose_spec hhex) hch
          have href_eq : refV i = (BH As).refColor j := by
            dsimp only [refV]
            rw [dite_eq_left hhex]
            have aux : ∀ (B : ↥F) (hB : i ∈ B.1), B = As →
                (BH B).refColor (eA B ⟨i, hB⟩) = (BH As).refColor j := by
              rintro _ hB rfl
              simp [i]
            exact aux _ (Classical.choose_spec hhex) hch
          dsimp only
          rw [← hport_eq, ← href_eq]
          exact hpi
      obtain ⟨j, hj⟩ := ((BH As).resp_iff (fun j => x ((eA As).symm j).1)).mp hex
      exact ⟨((eA As).symm j).1, ((eA As).symm j).2, hj⟩

private theorem main_proof : (
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (k s : Nat) (f : (Fin k → Bool) → Bool),
  let host := fun n : Nat =>
    ∃ (G : SimpleGraph (Fin n)) (port : Fin k ↪ Fin n)
      (refColor : Fin k → Fin 3) (fixed : Fin n → Option (Fin 3)),
      let deg := fun v : Fin n => (Finset.univ.filter (fun w => G.Adj v w)).card
      let proper := fun c : Fin n → Fin 3 => ∀ v w, G.Adj v w → c v ≠ c w
      (∀ v, deg v ≤ 3) ∧ (∃ c, proper c) ∧
      (∀ i, deg (port i) = 1 ∧ fixed (port i) = none) ∧
      (∀ v a, fixed v = some a → deg v = 1) ∧
      ∀ x, f x = true ↔ ∃ c, proper c ∧
        (∀ v a, fixed v = some a → c v = a) ∧
        ∀ i, x i = false → c (port i) = refColor i
  (∃ n, n ≤ s ∧ host n) ↔
    ∃ F : Finset (Finset (Fin k)),
      (∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B) ∧
      (∅ ∈ F → F = {∅}) ∧
      (∀ x, f x = true ↔ ∀ A ∈ F, ∃ i ∈ A, x i = true) ∧
      let unused := (Finset.univ \ F.biUnion (fun A => A)).card
      F.sum (fun A => max 2 (2 * A.card - 2)) + unused + unused % 2 ≤ s
) := by
  intro k s f host
  exact ⟨forward_dir k s f, backward_dir k s f⟩

end PEqualNP.Outside.L_pcx_496

theorem PEqualNP.Outside.L_pcx_496 : (
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (k s : Nat) (f : (Fin k → Bool) → Bool),
  let host := fun n : Nat =>
    ∃ (G : SimpleGraph (Fin n)) (port : Fin k ↪ Fin n)
      (refColor : Fin k → Fin 3) (fixed : Fin n → Option (Fin 3)),
      let deg := fun v : Fin n => (Finset.univ.filter (fun w => G.Adj v w)).card
      let proper := fun c : Fin n → Fin 3 => ∀ v w, G.Adj v w → c v ≠ c w
      (∀ v, deg v ≤ 3) ∧ (∃ c, proper c) ∧
      (∀ i, deg (port i) = 1 ∧ fixed (port i) = none) ∧
      (∀ v a, fixed v = some a → deg v = 1) ∧
      ∀ x, f x = true ↔ ∃ c, proper c ∧
        (∀ v a, fixed v = some a → c v = a) ∧
        ∀ i, x i = false → c (port i) = refColor i
  (∃ n, n ≤ s ∧ host n) ↔
    ∃ F : Finset (Finset (Fin k)),
      (∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B) ∧
      (∅ ∈ F → F = {∅}) ∧
      (∀ x, f x = true ↔ ∀ A ∈ F, ∃ i ∈ A, x i = true) ∧
      let unused := (Finset.univ \ F.biUnion (fun A => A)).card
      F.sum (fun A => max 2 (2 * A.card - 2)) + unused + unused % 2 ≤ s
) :=
  PEqualNP.Outside.L_pcx_496.main_proof
