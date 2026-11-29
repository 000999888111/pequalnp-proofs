import Mathlib

namespace PEqualNP.Outside.L_lib_2457

open scoped BigOperators

private abbrev Triple := Fin 3 → ℕ

private noncomputable def fiber (S : Finset Triple) (i : Fin 3) (j : ℕ) : Finset Triple :=
  @Finset.filter Triple (fun t => t i = j) (fun _ => Classical.propDecidable _) S

private noncomputable def degree (S : Finset Triple) (i : Fin 3) (j : ℕ) : ℕ :=
  (fiber S i j).card

private def pack (S : Finset Triple) : Prop := ∀ i j, degree S i j ≤ 1

private theorem memFiber {S : Finset Triple} {t : Triple} {i : Fin 3} {j : ℕ} :
    t ∈ fiber S i j ↔ t ∈ S ∧ t i = j :=
  @Finset.mem_filter Triple (fun x => x i = j) (fun _ => Classical.propDecidable _) S t

private theorem degreePos {S : Finset Triple} {i : Fin 3} {j : ℕ} :
    0 < degree S i j ↔ ∃ t ∈ S, t i = j := by
  rw [degree, Finset.card_pos]
  exact ⟨fun ⟨t, ht⟩ => ⟨t, memFiber.mp ht⟩,
    fun ⟨t, ht⟩ => ⟨t, memFiber.mpr ht⟩⟩

private theorem packInj {S : Finset Triple} (h : pack S) (i : Fin 3) :
    Set.InjOn (fun t : Triple => t i) (S : Set Triple) := by
  intro s hs t ht eq
  exact (Finset.card_le_one.1 (h i (t i))) s (memFiber.mpr ⟨hs, eq⟩)
    t (memFiber.mpr ⟨ht, rfl⟩)

private theorem lowerBound (m b : ℕ) (B U : Finset Triple)
    (hroot : degree B 0 0 ≤ b) (hdegrees : ∀ i j, degree B i j ≤ 3)
    (hUB : U ⊆ B) (hU : pack U)
    (W : Fin m → Finset Triple) (hWB : ∀ r, W r ⊆ B) (hW : ∀ r, pack (W r))
    (hdegreesW : ∀ r i j, degree (W r) i j =
      degree U i j + if j = (if i = 0 then 0 else r.val) then 1 else 0) :
    m - b ≤ U.card ∧ 2 * (m - b) + m ≤ B.card := by
  classical
  by_cases hm : m = 0
  · simp [hm]
  let I := U.filter (fun u => ∃ r, u ∉ W r)
  let F := B.filter (fun t => t ∉ U ∧ ∃ r, t ∈ W r)
  have memI {u : Triple} : u ∈ I ↔ u ∈ U ∧ ∃ r, u ∉ W r := Finset.mem_filter
  have memF {t : Triple} : t ∈ F ↔ t ∈ B ∧ t ∉ U ∧ ∃ r, t ∈ W r := Finset.mem_filter
  have hI : I ⊆ U := fun _ hu => (memI.mp hu).1
  have hF : F ⊆ B := fun _ ht => (memF.mp ht).1
  have hF' : F ⊆ B \ U := by
    intro t ht
    exact Finset.mem_sdiff.mpr ⟨(memF.mp ht).1, (memF.mp ht).2.1⟩
  have rootAbsent : degree U 0 0 = 0 := by
    let r : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
    have eq := hdegreesW r 0 0
    have bound := hW r 0 0
    simp only [ite_true] at eq
    omega
  have leafAbsent (r : Fin m) : degree U 1 r.val = 0 := by
    have eq := hdegreesW r 1 r.val
    have bound := hW r 1 r.val
    simp at eq
    omega
  have leafCovered (r : Fin m) : r.val ∈ F.image (fun t => t 1) := by
    have eq := hdegreesW r 1 r.val
    simp at eq
    obtain ⟨t, ht, he⟩ := degreePos.mp (show 0 < degree (W r) 1 r.val by omega)
    have nt : t ∉ U := fun hu =>
      (Nat.ne_of_gt (degreePos.mpr ⟨t, hu, he⟩)) (leafAbsent r)
    exact Finset.mem_image.mpr ⟨t, memF.mpr ⟨hWB r ht, nt, r, ht⟩, he⟩
  have innerCovered : I.image (fun t => t 1) ⊆ F.image (fun t => t 1) := by
    intro j hj
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨huU, r, huW⟩ := memI.mp hu
    have hp : 0 < degree U 1 (u 1) := degreePos.mpr ⟨u, huU, rfl⟩
    have hp' : 0 < degree (W r) 1 (u 1) := by rw [hdegreesW]; omega
    obtain ⟨t, ht, he⟩ := degreePos.mp hp'
    have nt : t ∉ U := by
      intro tU
      exact huW (packInj hU 1 tU huU he ▸ ht)
    exact Finset.mem_image.mpr ⟨t, memF.mpr ⟨hWB r ht, nt, r, ht⟩, he⟩
  let leaves := (Finset.univ : Finset (Fin m)).image Fin.val
  have hleaves : leaves.card = m := by
    simp [leaves, Finset.card_image_of_injective _ Fin.val_injective]
  have innerCard (i : Fin 3) : (I.image (fun t => t i)).card = I.card := by
    apply Finset.card_image_iff.mpr
    exact fun _ hu _ hv huv => packInj hU i (hI hu) (hI hv) huv
  have disj : Disjoint (I.image (fun t => t 1)) leaves := by
    refine Finset.disjoint_left.mpr fun j hj hl => ?_
    obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hj
    obtain ⟨r, -, hr⟩ := Finset.mem_image.mp hl
    have hp : 0 < degree U 1 r.val := degreePos.mpr ⟨u, hI hu, he.trans hr.symm⟩
    have ha := leafAbsent r
    omega
  have covered : I.image (fun t => t 1) ∪ leaves ⊆ F.image (fun t => t 1) := by
    refine Finset.union_subset innerCovered ?_
    intro j hj
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hj
    exact leafCovered r
  have many : I.card + m ≤ F.card := by
    have h := (Finset.card_le_card covered).trans Finset.card_image_le
    rwa [Finset.card_union_of_disjoint disj, innerCard, hleaves] at h
  have rootNotInner : 0 ∉ I.image (fun t => t 0) := by
    intro h
    obtain ⟨u, hu, e⟩ := Finset.mem_image.mp h
    have hp : 0 < degree U 0 0 := degreePos.mpr ⟨u, hI hu, e⟩
    omega
  have maps : ∀ t ∈ F, t 0 ∈ insert 0 (I.image (fun u => u 0)) := by
    intro t ht
    by_cases ht0 : t 0 = 0
    · simp [ht0]
    obtain ⟨_, nt, r, htW⟩ := memF.mp ht
    have post : 0 < degree (W r) 0 (t 0) := degreePos.mpr ⟨t, htW, rfl⟩
    have eq := hdegreesW r 0 (t 0)
    simp [ht0] at eq
    obtain ⟨u, hu, he⟩ := degreePos.mp (show 0 < degree U 0 (t 0) by omega)
    have nu : u ∉ W r := by
      intro huW
      exact nt (packInj (hW r) 0 huW htW he ▸ hu)
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, memI.mpr ⟨hu, r, nu⟩, he⟩)
  have rootBound : degree F 0 0 ≤ b :=
    (Finset.card_le_card (show fiber F 0 0 ⊆ fiber B 0 0 from
      fun t h => memFiber.mpr ⟨hF (memFiber.mp h).1, (memFiber.mp h).2⟩)).trans hroot
  have innerBound : ∀ j ∈ I.image (fun t => t 0), degree F 0 j ≤ 2 := by
    intro j hj
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
    have nu : u ∉ fiber F 0 (u 0) := fun h => (memF.mp (memFiber.mp h).1).2.1 (hI hu)
    have si : insert u (fiber F 0 (u 0)) ⊆ fiber B 0 (u 0) := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact memFiber.mpr ⟨hUB (hI hu), rfl⟩
      · exact memFiber.mpr ⟨hF (memFiber.mp ht).1, (memFiber.mp ht).2⟩
    have cnt := Finset.card_le_card si
    rw [Finset.card_insert_of_notMem nu] at cnt
    change degree F 0 (u 0) + 1 ≤ degree B 0 (u 0) at cnt
    have bnd := hdegrees 0 (u 0)
    omega
  have few : F.card ≤ b + 2 * I.card := calc
    F.card = ∑ j ∈ insert 0 (I.image (fun u => u 0)), degree F 0 j := by
      have eq := Finset.card_eq_sum_card_fiberwise (f := fun t : Triple => t 0)
        (s := F) (t := insert 0 (I.image (fun u => u 0))) (fun _ h => maps _ h)
      rw [eq]
      apply Finset.sum_congr rfl
      intro j hj
      change (F.filter (fun t => t 0 = j)).card = (fiber F 0 j).card
      congr 1
      ext t
      rw [Finset.mem_filter, memFiber]
    _ = degree F 0 0 + ∑ j ∈ I.image (fun u => u 0), degree F 0 j := Finset.sum_insert rootNotInner
    _ ≤ b + ∑ j ∈ I.image (fun u => u 0), 2 :=
      Nat.add_le_add rootBound (Finset.sum_le_sum innerBound)
    _ = b + 2 * I.card := by simp [innerCard, Nat.mul_comm]
  have ic := Finset.card_le_card hI
  have fc := Finset.card_le_card hF'
  have bc := Finset.card_sdiff_of_subset hUB
  omega

private def internal (A : Finset ℕ) (s b : ℕ) : Finset ℕ :=
  Finset.Ico s (s + (A.card - b))

private def vertices (A : Finset ℕ) (s b : ℕ) : Finset ℕ :=
  A ∪ internal A s b

private structure Forest (A : Finset ℕ) (s b : ℕ) where
  parent : ℕ → ℕ
  depth : ℕ → ℕ
  ascending : ∀ v ∈ vertices A s b,
    parent v = 0 ∨ (parent v ∈ internal A s b ∧ v < parent v)
  root_depth : ∀ v ∈ vertices A s b, parent v = 0 → depth v = 0
  child_depth : ∀ v ∈ vertices A s b, parent v ≠ 0 → depth v = depth (parent v) + 1
  root_degree : ((vertices A s b).filter (fun v => parent v = 0)).card ≤ b
  child_degree : ∀ u ∈ internal A s b,
    ((vertices A s b).filter (fun v => parent v = u)).card ≤ 2

private theorem dyadicRound (H x y g b : ℕ) (hxy : y ≤ x) (hx : x ≤ H) (hy : 0 < y)
    (hdvd : 2^(H-y) ∣ g) (hfit : g + 2^(H-x) + 2^(H-y) ≤ b * 2^H) :
    g + 2^(H-(y-1)) ≤ b * 2^H := by
  obtain ⟨k, hk⟩ := hdvd
  let p := 2^(H-y)
  have hp : 0 < p := by dsimp [p]; positivity
  have hstep : 2^(H-(y-1)) = p * 2 := by
    dsimp [p]
    rw [show H-(y-1) = H-y+1 by omega, pow_succ]
  have hfull : b * 2^H = p * (b * 2^y) := by
    conv_lhs => rw [show H = H-y+y by omega, pow_add]
    dsimp [p]
    ring
  change g = p * k at hk
  change g + 2^(H-x) + p ≤ b * 2^H at hfit
  have hpos : 0 < 2^(H-x) := by positivity
  have hlo : p * (k+1) < p * (b * 2^y) := by
    rw [Nat.mul_add, Nat.mul_one, ← hk, ← hfull]
    omega
  have hlt := Nat.lt_of_mul_lt_mul_left hlo
  rw [hstep, hfull, hk, ← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (by omega)

set_option maxHeartbeats 1500000 in
private theorem buildForest (H b : ℕ) (hb : 0 < b) (n : ℕ) :
    ∀ (A : Finset ℕ) (s : ℕ) (a : ℕ → ℕ), A.card = n → 0 < s →
      (∀ v ∈ A, v < s) → (∀ v ∈ A, a v ≤ H) →
      (∑ v ∈ A, 2^(H-a v)) ≤ b * 2^H →
      ∃ f : Forest A s b, ∀ v ∈ A, f.depth v ≤ a v := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A s a hcard hs hbelow hmax hfit
  by_cases hsmall : A.card ≤ b
  · have hI : internal A s b = ∅ := by simp [internal, Nat.sub_eq_zero_of_le hsmall]
    have hV : vertices A s b = A := by simp [vertices, hI]
    exact ⟨⟨fun _ => 0, fun _ => 0, fun _ _ => Or.inl rfl, fun _ _ _ => rfl,
      fun _ _ h => (h rfl).elim, by simpa [hV] using hsmall,
      fun u hu => by simp [hI] at hu⟩, fun _ _ => Nat.zero_le _⟩
  have twice : 1 < A.card := by omega
  obtain ⟨x, hx, hxmax⟩ := Finset.exists_max_image A a (Finset.card_pos.mp (by omega))
  have hc1 := Finset.card_erase_of_mem hx
  obtain ⟨y, hy, hymax⟩ := Finset.exists_max_image (A.erase x) a
    (Finset.card_pos.mp (by omega))
  have hyA := Finset.mem_of_mem_erase hy
  have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
  let R := (A.erase x).erase y
  let A' := insert s R
  have hR : R ⊆ A := fun _ hv => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv)
  have hsA : s ∉ A := fun hm => (Nat.lt_irrefl s) (hbelow _ hm)
  have hsR : s ∉ R := fun hm => hsA (hR hm)
  have hc2 : R.card = (A.erase x).card-1 := Finset.card_erase_of_mem hy
  have hc3 : A'.card = R.card+1 := Finset.card_insert_of_notMem hsR
  have hcount : A'.card + 1 = A.card := by omega
  have hsum1 := Finset.add_sum_erase A (fun v => 2^(H-a v)) hx
  have hsum2 := Finset.add_sum_erase (A.erase x) (fun v => 2^(H-a v)) hy
  have hdy : 0 < a y := by
    by_contra! h
    have eq : (∑ v ∈ A.erase x, 2^(H-a v)) = (A.erase x).card * 2^H := by
      calc
        _ = ∑ v ∈ A.erase x, 2^H := by
          apply Finset.sum_congr rfl
          intro v hv
          have hval := hymax v hv
          rw [show a v = 0 by omega, Nat.sub_zero]
        _ = _ := by simp
    have le : b * 2^H ≤ (A.erase x).card * 2^H := Nat.mul_le_mul_right _ (by omega)
    have pos : 0 < 2^(H-a x) := by positivity
    omega
  have hsum : (∑ v ∈ R, 2^(H-a v)) + 2^(H-a x) + 2^(H-a y) ≤ b * 2^H := by
    change 2^(H-a y) + (∑ v ∈ R, 2^(H-a v)) = _ at hsum2
    omega
  have hdvd : 2^(H-a y) ∣ ∑ v ∈ R, 2^(H-a v) := by
    apply Finset.dvd_sum
    intro v hv
    have hvr := hymax v (Finset.mem_of_mem_erase hv)
    exact pow_dvd_pow 2 (by omega)
  let a' : ℕ → ℕ := fun v => if v = s then a y-1 else a v
  have hfit' : (∑ v ∈ A', 2^(H-a' v)) ≤ b * 2^H := by
    change (∑ v ∈ insert s R, 2^(H-a' v)) ≤ _
    rw [Finset.sum_insert hsR]
    have ee : (∑ v ∈ R, 2^(H-a' v)) = ∑ v ∈ R, 2^(H-a v) := by
      apply Finset.sum_congr rfl
      intro v hv
      have hvs : v ≠ s := fun e => hsR (e ▸ hv)
      simp [a', hvs]
    rw [ee]
    simpa [a', Nat.add_comm] using
      dyadicRound H (a x) (a y) (∑ v ∈ R, 2^(H-a v)) b
        (hxmax y hyA) (hmax x hx) hdy hdvd hsum
  obtain ⟨f, hf⟩ := ih A'.card (by omega) A' (s+1) a' rfl (by omega)
    (fun v hv => by
      rcases Finset.mem_insert.mp hv with rfl | hv
      · omega
      · have := hbelow v (hR hv)
        omega)
    (fun v hv => by
      rcases Finset.mem_insert.mp hv with rfl | hv
      · have := hmax y hyA
        simp only [a', ite_true]
        omega
      · have hv' : v ≠ s := fun e => hsR (e ▸ hv)
        simpa [a', hv'] using hmax v (hR hv))
    hfit'
  have htop : s + (A.card-b) = s+1 + (A'.card-b) := by omega
  have hI : internal A s b = insert s (internal A' (s+1) b) := by
    ext v
    simp only [internal, Finset.mem_Ico, Finset.mem_insert, htop]
    omega
  have hV : vertices A s b = insert x (insert y (vertices A' (s+1) b)) := by
    ext v
    simp only [vertices, Finset.mem_union, hI, A', R, Finset.mem_insert, Finset.mem_erase]
    by_cases hvx : v = x
    · simp [hvx, hx]
    by_cases hvy : v = y
    · simp [hvy, hyA]
    tauto
  have oldIn {v} (hv : v ∈ vertices A' (s+1) b) : v ≠ x ∧ v ≠ y := by
    have hxs := hbelow x hx
    have hys := hbelow y hyA
    simp only [vertices, Finset.mem_union, A', R, Finset.mem_insert, Finset.mem_erase,
      internal, Finset.mem_Ico] at hv
    omega
  have oldI {v} (hv : v ∈ internal A' (s+1) b) : v ∈ internal A s b :=
    hI.symm ▸ Finset.mem_insert_of_mem hv
  have hsI : s ∈ internal A s b := by rw [hI]; exact Finset.mem_insert_self _ _
  have hsV : s ∈ vertices A' (s+1) b := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  let p : ℕ → ℕ := fun v => if v = x ∨ v = y then s else f.parent v
  let d : ℕ → ℕ := fun v => if v = x ∨ v = y then f.depth s+1 else f.depth v
  have keepP {v} (hv : v ∈ vertices A' (s+1) b) : p v = f.parent v := by simp [p, (oldIn hv).1, (oldIn hv).2]
  have keepD {v} (hv : v ∈ vertices A' (s+1) b) : d v = f.depth v := by simp [d, (oldIn hv).1, (oldIn hv).2]
  have oldParent {v} (hv : v ∈ vertices A' (s+1) b) (hn : f.parent v ≠ 0) :
      f.parent v ∈ internal A' (s+1) b :=
    ((f.ascending v hv).resolve_left hn).1
  let f' : Forest A s b := {
    parent := p
    depth := d
    ascending := by
      intro v hv
      rw [hV] at hv
      rcases Finset.mem_insert.mp hv with e | hv
      · subst v
        simp [p, hs.ne', hsI, hbelow x hx]
      rcases Finset.mem_insert.mp hv with e | hv
      · subst v
        simp [p, hs.ne', hsI, hbelow y hyA]
      rw [keepP hv]
      exact (f.ascending v hv).imp_right fun hh => ⟨oldI hh.1, hh.2⟩
    root_depth := by
      intro v hv h0
      rw [hV] at hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · simp [p, hs.ne'] at h0
      rcases Finset.mem_insert.mp hv with rfl | hv
      · simp [p, hs.ne'] at h0
      rw [keepP hv] at h0
      rw [keepD hv]
      exact f.root_depth v hv h0
    child_depth := by
      intro v hv h0
      rw [hV] at hv
      rcases Finset.mem_insert.mp hv with e | hv
      · subst v
        have hpx : p x = s := by simp [p]
        rw [hpx, keepD hsV]
        simp [d]
      rcases Finset.mem_insert.mp hv with e | hv
      · subst v
        have hpy : p y = s := by simp [p]
        rw [hpy, keepD hsV]
        simp [d]
      rw [keepP hv] at h0
      rw [keepD hv, keepP hv, keepD (Finset.mem_union_right _ (oldParent hv h0))]
      exact f.child_depth v hv h0
    root_degree := by
      apply (Finset.card_le_card ?_).trans f.root_degree
      intro v hv
      rw [Finset.mem_filter] at hv ⊢
      rw [hV] at hv
      obtain ⟨hv, h0⟩ := hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · simp [p, hs.ne'] at h0
      rcases Finset.mem_insert.mp hv with rfl | hv
      · simp [p, hs.ne'] at h0
      exact ⟨hv, keepP hv ▸ h0⟩
    child_degree := by
      intro u hu
      rw [hI] at hu
      rcases Finset.mem_insert.mp hu with e | hu
      · subst u
        have sub : ((vertices A s b).filter (fun v => p v = s)) ⊆ {x, y} := by
          intro v hv
          rw [Finset.mem_filter, hV] at hv
          obtain ⟨hv, hp⟩ := hv
          rcases Finset.mem_insert.mp hv with rfl | hv
          · simp
          rcases Finset.mem_insert.mp hv with rfl | hv
          · simp
          rw [keepP hv] at hp
          have bad := oldParent hv (fun h0 => hs.ne' (hp.symm.trans h0))
          rw [hp] at bad
          simp [internal] at bad
        have le := Finset.card_le_card sub
        simpa [Finset.card_insert_of_notMem, Ne.symm hyx] using le
      have hus : u ≠ s := by simp [internal] at hu; omega
      apply (Finset.card_le_card ?_).trans (f.child_degree u hu)
      intro v hv
      rw [Finset.mem_filter] at hv ⊢
      rw [hV] at hv
      obtain ⟨hv, hp⟩ := hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · simp [p, hus.symm] at hp
      rcases Finset.mem_insert.mp hv with rfl | hv
      · simp [p, hus.symm] at hp
      exact ⟨hv, keepP hv ▸ hp⟩
  }
  refine ⟨f', ?_⟩
  intro v hv
  change d v ≤ a v
  have hcenter := hf s (Finset.mem_insert_self _ _)
  simp only [a', ite_true] at hcenter
  have hxy := hxmax y hyA
  by_cases vx : v = x
  · subst v
    simp only [d, true_or, ite_true]
    omega
  by_cases vy : v = y
  · subst v
    simp only [d, or_true, ite_true]
    omega
  have hvr : v ∈ R := by simp [R, vx, vy, hv]
  have hv' : v ∈ A' := Finset.mem_insert_of_mem hvr
  have hvs : v ≠ s := fun e => hsR (e ▸ hvr)
  simpa [d, a', vx, vy, hvs] using hf v hv'

private def children (S : Finset ℕ) (p : ℕ → ℕ) (u : ℕ) : ℕ :=
  (S.filter (fun v => p v = u)).card

private theorem childrenInsert {p : ℕ → ℕ} {S : Finset ℕ} {v : ℕ} (h : v ∉ S) (j : ℕ) :
    children (insert v S) p j = children S p j + if p v = j then 1 else 0 := by
  classical
  unfold children
  rw [Finset.filter_insert]
  split_ifs with he
  · exact Finset.card_insert_of_notMem fun hv => h (Finset.mem_filter.mp hv).1
  · simp

private structure Trail {A : Finset ℕ} {s b : ℕ} (f : Forest A s b) (v : ℕ) where
  selected : Finset ℕ
  within : selected ⊆ vertices A s b
  hit : v ∈ selected
  least : ∀ w ∈ selected, v ≤ w
  inner : ∀ w ∈ selected, w ≠ v → w ∈ internal A s b
  count : selected.card = f.depth v + 1
  balance : ∀ j, children selected f.parent j =
    if j = 0 then 1 else if j ∈ selected ∧ j ≠ v then 1 else 0

set_option maxHeartbeats 1000000 in
private theorem constructTrail {A : Finset ℕ} {s b : ℕ} (f : Forest A s b) (d : ℕ) :
    ∀ v ∈ vertices A s b, f.depth v = d → Nonempty (Trail f v) := by
  classical
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro v hv hd
  by_cases hp : f.parent v = 0
  · refine ⟨⟨{v}, Finset.singleton_subset_iff.mpr hv, by simp,
      (fun w hw => (Finset.mem_singleton.mp hw).ge),
      (fun w hw hn => (hn (Finset.mem_singleton.mp hw)).elim),
      by simp [f.root_depth v hv hp], ?_⟩⟩
    intro j
    by_cases hj : j = 0
    · simp [children, hp, hj, Finset.filter_singleton]
    · simp [children, hp, hj, Ne.symm hj, Finset.filter_singleton]
  obtain ⟨hpi, hlt⟩ := (f.ascending v hv).resolve_left hp
  have hd' := f.child_depth v hv hp
  obtain ⟨P⟩ := ih (f.depth (f.parent v)) (by omega) (f.parent v)
    (Finset.mem_union_right _ hpi) rfl
  have hnot : v ∉ P.selected := fun hw => Nat.not_le_of_gt hlt (P.least v hw)
  refine ⟨⟨insert v P.selected, Finset.insert_subset hv P.within, by simp, ?_, ?_,
    by rw [Finset.card_insert_of_notMem hnot, P.count, hd'], ?_⟩⟩
  · intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact le_rfl
    · exact (Nat.le_of_lt hlt).trans (P.least w hw)
  · intro w hw hne
    rcases Finset.mem_insert.mp hw with e | hw
    · exact (hne e).elim
    by_cases e : w = f.parent v
    · simpa [e] using hpi
    exact P.inner w hw e
  intro j
  rw [childrenInsert hnot, P.balance]
  by_cases hj : j = 0
  · simp [hj, hp]
  by_cases hjp : j = f.parent v
  · subst j
    simp [hp, P.hit, Nat.ne_of_gt hlt]
  by_cases hjv : j = v
  · simp [hjv, hnot, Nat.ne_of_gt hlt]
  · simp [hj, hjp, Ne.symm hjp, hjv]

private def arrow (p : ℕ → ℕ) (v : ℕ) : Triple := fun i => if i = 0 then p v else v

private def diagonal (v : ℕ) : Triple := fun _ => v

private theorem arrowInj (p : ℕ → ℕ) : Function.Injective (arrow p) := by
  intro u v h
  simpa [arrow] using congrFun h 1

private theorem diagonalInj : Function.Injective diagonal := fun _ _ h => congrFun h 0

private noncomputable def encode (p : ℕ → ℕ) (S D : Finset ℕ) : Finset Triple := by
  classical
  exact S.image (arrow p) ∪ D.image diagonal

private theorem memEncode {p : ℕ → ℕ} {S D : Finset ℕ} {t : Triple} :
    t ∈ encode p S D ↔ (∃ v ∈ S, arrow p v = t) ∨ (∃ v ∈ D, diagonal v = t) := by
  classical
  simp only [encode, Finset.mem_union, Finset.mem_image]

private theorem encodeMono {p : ℕ → ℕ} {S D S' D' : Finset ℕ}
    (hS : S ⊆ S') (hD : D ⊆ D') : encode p S D ⊆ encode p S' D' := by
  intro t ht
  rcases memEncode.mp ht with ⟨v, hv, he⟩ | ⟨v, hv, he⟩
  · exact memEncode.mpr (Or.inl ⟨v, hS hv, he⟩)
  · exact memEncode.mpr (Or.inr ⟨v, hD hv, he⟩)

private theorem noArrowDiagonal {A : Finset ℕ} {s b : ℕ} (f : Forest A s b) (hs : 0 < s)
    {v w : ℕ} (hv : v ∈ vertices A s b) (hw : w ∈ internal A s b) :
    arrow f.parent v ≠ diagonal w := by
  intro h
  have e : v = w := by simpa [arrow, diagonal] using congrFun h 1
  have z : f.parent v = w := by simpa [arrow, diagonal] using congrFun h 0
  have hw' : s ≤ w := (Finset.mem_Ico.mp hw).1
  rcases f.ascending v hv with hz | hh
  · omega
  · omega

private theorem codeDisjoint {A : Finset ℕ} {s b : ℕ} (f : Forest A s b) (hs : 0 < s)
    {S D : Finset ℕ} (hS : S ⊆ vertices A s b) (hD : D ⊆ internal A s b) :
    Disjoint (S.image (arrow f.parent)) (D.image diagonal) := by
  classical
  apply Finset.disjoint_left.mpr
  intro t ht hu
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨w, hw, he⟩ := Finset.mem_image.mp hu
  exact noArrowDiagonal f hs (hS hv) (hD hw) he.symm

private theorem codeCard {A : Finset ℕ} {s b : ℕ} (f : Forest A s b) (hs : 0 < s)
    {S D : Finset ℕ} (hS : S ⊆ vertices A s b) (hD : D ⊆ internal A s b) :
    (encode f.parent S D).card = S.card + D.card := by
  classical
  unfold encode
  rw [Finset.card_union_of_disjoint (codeDisjoint f hs hS hD),
    Finset.card_image_of_injective _ (arrowInj _),
    Finset.card_image_of_injective _ diagonalInj]

private theorem singletonCount (S : Finset ℕ) (j : ℕ) :
    (S.filter (fun v => v = j)).card = if j ∈ S then 1 else 0 := by
  classical
  by_cases h : j ∈ S
  · have eq : S.filter (fun v => v = j) = {j} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨And.right, fun e => ⟨e.symm ▸ h, e⟩⟩
    simp [eq, h]
  · have eq : S.filter (fun v => v = j) = ∅ := by
      ext v
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      exact fun hh => h (hh.2 ▸ hh.1)
    simp [eq, h]

private theorem codeDegree {A : Finset ℕ} {s b : ℕ} (f : Forest A s b) (hs : 0 < s)
    {S D : Finset ℕ} (hS : S ⊆ vertices A s b) (hD : D ⊆ internal A s b)
    (i : Fin 3) (j : ℕ) :
    degree (encode f.parent S D) i j =
      (if i = 0 then children S f.parent j else if j ∈ S then 1 else 0) +
      (if j ∈ D then 1 else 0) := by
  classical
  let S' := S.filter (fun v => arrow f.parent v i = j)
  let D' := D.filter (fun v => v = j)
  have eq : fiber (encode f.parent S D) i j = encode f.parent S' D' := by
    ext t
    simp only [memFiber, memEncode, S', D', Finset.mem_filter]
    constructor
    · rintro ⟨⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩, he⟩
      · exact Or.inl ⟨v, ⟨hv, he⟩, rfl⟩
      · exact Or.inr ⟨v, ⟨hv, he⟩, rfl⟩
    · rintro (⟨v, ⟨hv, he⟩, rfl⟩ | ⟨v, ⟨hv, he⟩, rfl⟩)
      · exact ⟨Or.inl ⟨v, hv, rfl⟩, he⟩
      · exact ⟨Or.inr ⟨v, hv, rfl⟩, he⟩
  rw [degree, eq, codeCard f hs ((Finset.filter_subset _ _).trans hS)
    ((Finset.filter_subset _ _).trans hD)]
  change S'.card + (D.filter (fun v => v = j)).card = _
  rw [singletonCount D]
  by_cases h : i = 0
  · subst i
    simp [S', arrow, children]
  · simp [S', arrow, h, singletonCount]

private theorem childPos {S : Finset ℕ} {p : ℕ → ℕ} {j : ℕ} :
    0 < children S p j ↔ ∃ v ∈ S, p v = j := by
  simp [children, Finset.card_pos, Finset.Nonempty]

private theorem selectionUnique {A : Finset ℕ} {s b : ℕ} (f : Forest A s b) (hs : 0 < s)
    {S T : Finset ℕ} (hS : S ⊆ vertices A s b) (hT : T ⊆ vertices A s b)
    (hLeaves : S ∩ A = T ∩ A)
    (hSB : ∀ j ∈ internal A s b, children S f.parent j = if j ∈ S then 1 else 0)
    (hTB : ∀ j ∈ internal A s b, children T f.parent j = if j ∈ T then 1 else 0) : S = T := by
  apply Finset.ext
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  by_cases hj : j ∈ internal A s b
  · have hj0 : j ≠ 0 := by
      have h := (Finset.mem_Ico.mp hj).1
      omega
    have relates {R : Finset ℕ} (hR : R ⊆ vertices A s b)
        (bal : children R f.parent j = if j ∈ R then 1 else 0) :
        j ∈ R ↔ ∃ v ∈ R, v < j ∧ f.parent v = j := by
      have eq : j ∈ R ↔ 0 < children R f.parent j := by rw [bal]; by_cases h : j ∈ R <;> simp [h]
      rw [eq, childPos]
      exact ⟨fun ⟨v, hv, he⟩ => ⟨v, hv,
        he ▸ ((f.ascending v (hR hv)).resolve_left (fun h => hj0 (he.symm.trans h))).2, he⟩,
        fun ⟨v, hv, _, he⟩ => ⟨v, hv, he⟩⟩
    rw [relates hS (hSB j hj), relates hT (hTB j hj)]
    exact ⟨fun ⟨v, hv, hl, hp⟩ => ⟨v, (ih v hl).mp hv, hl, hp⟩,
      fun ⟨v, hv, hl, hp⟩ => ⟨v, (ih v hl).mpr hv, hl, hp⟩⟩
  · have shares {R : Finset ℕ} (hR : R ⊆ vertices A s b) : j ∈ R ↔ j ∈ R ∩ A := by
      exact ⟨fun h => Finset.mem_inter.mpr ⟨h, (Finset.mem_union.mp (hR h)).resolve_right hj⟩,
        fun h => (Finset.mem_inter.mp h).1⟩
    rw [shares hS, shares hT, hLeaves]

private theorem countLeaves {A : Finset ℕ} {s b : ℕ} (f : Forest A s b) (hs : 0 < s)
    (hA : ∀ a ∈ A, a < s) {S : Finset ℕ} (hS : S ⊆ vertices A s b)
    (bal : ∀ j ∈ internal A s b, children S f.parent j = if j ∈ S then 1 else 0) :
    (S ∩ A).card = children S f.parent 0 := by
  classical
  let I := internal A s b
  have h0 : 0 ∉ I := by simp [I, internal, Nat.not_le_of_gt hs]
  have maps : (S : Set ℕ).MapsTo f.parent (↑(insert 0 I) : Set ℕ) := by
    intro v hv
    rcases f.ascending v (hS hv) with he | hh
    · simp [he]
    · exact Finset.mem_insert_of_mem hh.1
  have sum := Finset.card_eq_sum_card_fiberwise maps
  change S.card = ∑ j ∈ insert 0 I, children S f.parent j at sum
  rw [Finset.sum_insert h0] at sum
  have sum' : (∑ j ∈ I, children S f.parent j) = (S ∩ I).card := by
    calc
      _ = ∑ j ∈ I, if j ∈ S then 1 else 0 := Finset.sum_congr rfl bal
      _ = (S ∩ I).card := by
        rw [← Finset.sum_filter]
        simp [Finset.filter_mem_eq_inter, Finset.inter_comm]
  have disj : Disjoint (S ∩ A) (S ∩ I) := by
    refine Finset.disjoint_left.mpr fun v ha hi => ?_
    have hlo := hA v (Finset.mem_inter.mp ha).2
    have hhi := (Finset.mem_Ico.mp (Finset.mem_inter.mp hi).2).1
    omega
  have union : S ∩ A ∪ S ∩ I = S := by
    ext v
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      rcases Finset.mem_union.mp (hS h) with ha | hi
      · exact Or.inl ⟨h, ha⟩
      · exact Or.inr ⟨h, hi⟩
  have hcard := Finset.card_union_of_disjoint disj
  rw [union] at hcard
  rw [sum'] at sum
  omega

private def profile (I : Finset ℕ) (on : Bool) (X Y : Finset ℕ) (W : Finset Triple) : Prop :=
  ∀ j, (degree W 0 j = if j ∈ I ∨ on = true ∧ j = 0 then 1 else 0) ∧
    (degree W 1 j = if j ∈ I ∨ j ∈ X then 1 else 0) ∧
    (degree W 2 j = if j ∈ I ∨ j ∈ Y then 1 else 0)

private theorem isolatedChildren {A : Finset ℕ} {s b : ℕ} (f : Forest A s b)
    {S : Finset ℕ} (hS : S ⊆ vertices A s b) {j : ℕ} (h0 : j ≠ 0)
    (hI : j ∉ internal A s b) : children S f.parent j = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro hpos
  obtain ⟨v, hv, he⟩ := childPos.mp hpos
  exact hI (he ▸ ((f.ascending v (hS hv)).resolve_left (he ▸ h0)).1)

private theorem profileCode {A : Finset ℕ} {s b : ℕ} (f : Forest A s b) (hs : 0 < s)
    (hA : ∀ v ∈ A, v < s) {S D X Y : Finset ℕ} {on : Bool}
    (hS : S ⊆ vertices A s b) (hD : D ⊆ internal A s b)
    (hX : X ⊆ A) (hY : Y ⊆ A) :
    profile (internal A s b) on X Y (encode f.parent S D) ↔
      D = internal A s b \ S ∧ S ∩ A = X ∧ S ∩ A = Y ∧
      children S f.parent 0 = (if on = true then 1 else 0) ∧
      ∀ j ∈ internal A s b, children S f.parent j = if j ∈ S then 1 else 0 := by
  classical
  let I := internal A s b
  have sep : ∀ j ∈ I, j ∉ A := by
    intro j hj ha
    have hlo := hA j ha
    have hhi := (Finset.mem_Ico.mp hj).1
    omega
  have hzero : 0 ∉ internal A s b := by simp [internal, Nat.not_le_of_gt hs]
  have oldLeaf {j} (hn : j ∉ I) : j ∈ S ↔ j ∈ S ∩ A := by
    exact ⟨fun h => Finset.mem_inter.mpr ⟨h, (Finset.mem_union.mp (hS h)).resolve_right hn⟩,
      fun h => (Finset.mem_inter.mp h).1⟩
  have atCode (j : ℕ) :
      (degree (encode f.parent S D) 0 j = children S f.parent j + (if j ∈ D then 1 else 0)) ∧
      (degree (encode f.parent S D) 1 j = (if j ∈ S then 1 else 0) + (if j ∈ D then 1 else 0)) ∧
      (degree (encode f.parent S D) 2 j = (if j ∈ S then 1 else 0) + (if j ∈ D then 1 else 0)) := by
    exact ⟨by simpa using codeDegree f hs hS hD 0 j,
      by simpa using codeDegree f hs hS hD 1 j,
      by simpa using codeDegree f hs hS hD 2 j⟩
  constructor
  · intro h
    have hLoop (j : ℕ) : j ∈ D ↔ j ∈ I ∧ j ∉ S := by
      by_cases hi : j ∈ I
      · have he := (h j).2.1
        rw [(atCode j).2.1] at he
        change j ∈ internal A s b at hi
        by_cases hjs : j ∈ S <;> by_cases hjd : j ∈ D <;> simp [hi, hjs, hjd] at he ⊢
        exact hi
      · simp [hi, show j ∉ D from fun hd => hi (hD hd)]
    have leaves (Z : Finset ℕ) (hZ : Z ⊆ A)
        (eq : ∀ j, (if j ∈ S then 1 else 0) + (if j ∈ D then 1 else 0) =
          (if j ∈ I ∨ j ∈ Z then 1 else 0)) : S ∩ A = Z := by
      ext j
      by_cases hi : j ∈ I
      · simp [sep j hi, show j ∉ Z from fun hz => sep j hi (hZ hz)]
      have nd : j ∉ D := fun hd => hi (hD hd)
      have hz := eq j
      rw [← oldLeaf hi]
      by_cases hjS : j ∈ S <;> by_cases hjZ : j ∈ Z <;> simp [hi, nd, hjS, hjZ] at hz ⊢
    refine ⟨Finset.ext (fun j => (hLoop j).trans Finset.mem_sdiff.symm), ?_, ?_, ?_, ?_⟩
    · apply leaves X hX
      intro j
      exact ((atCode j).2.1).symm.trans (h j).2.1
    · apply leaves Y hY
      intro j
      exact ((atCode j).2.2).symm.trans (h j).2.2
    · have eq := ((atCode 0).1).symm.trans (h 0).1
      simpa [hzero, show 0 ∉ D from fun hd => hzero (hD hd)] using eq
    · intro j hj
      have eq := ((atCode j).1).symm.trans (h j).1
      change j ∈ internal A s b at hj
      by_cases hjs : j ∈ S
      · have nd : j ∉ D := fun hd => (hLoop j).mp hd |>.2 hjs
        simpa [hj, hjs, nd] using eq
      · have hd : j ∈ D := (hLoop j).mpr ⟨hj, hjs⟩
        simp [hj, hd] at eq
        simp [hjs]
        omega
  · rintro ⟨rfl, hx, hy, hroot, hinner⟩ j
    rw [(atCode j).1, (atCode j).2.1, (atCode j).2.2]
    by_cases hi : j ∈ I
    · rw [hinner j hi]
      change j ∈ internal A s b at hi
      by_cases hjs : j ∈ S <;> simp [hi, hjs]
    change j ∉ internal A s b at hi
    have hx' : j ∈ S ↔ j ∈ X := (oldLeaf hi).trans (by rw [hx])
    have hy' : j ∈ S ↔ j ∈ Y := (oldLeaf hi).trans (by rw [hy])
    by_cases hj0 : j = 0
    · subst j
      simp [hroot, hi, ← hx', ← hy']
    · have z := isolatedChildren f hS hj0 hi
      simp [z, hj0, hi, ← hx', ← hy']

private theorem decodeCode {A : Finset ℕ} {s b : ℕ} (f : Forest A s b)
    {W : Finset Triple} (hW : W ⊆ encode f.parent (vertices A s b) (internal A s b)) :
    ∃ S ⊆ vertices A s b, ∃ D ⊆ internal A s b, W = encode f.parent S D := by
  classical
  let S := (vertices A s b).filter (fun v => arrow f.parent v ∈ W)
  let D := (internal A s b).filter (fun v => diagonal v ∈ W)
  refine ⟨S, Finset.filter_subset _ _, D, Finset.filter_subset _ _, ?_⟩
  ext t
  rw [memEncode]
  simp only [S, D, Finset.mem_filter]
  constructor
  · intro ht
    rcases memEncode.mp (hW ht) with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · exact Or.inl ⟨v, ⟨hv, ht⟩, rfl⟩
    · exact Or.inr ⟨v, ⟨hv, ht⟩, rfl⟩
  · rintro (⟨v, ⟨_, hv⟩, rfl⟩ | ⟨v, ⟨_, hv⟩, rfl⟩) <;> exact hv

private theorem trailLeaves {A : Finset ℕ} {s b : ℕ} {f : Forest A s b}
    (hA : ∀ v ∈ A, v < s) {r : ℕ} (hr : r ∈ A) (P : Trail f r) : P.selected ∩ A = {r} := by
  ext v
  simp only [Finset.mem_inter, Finset.mem_singleton]
  constructor
  · rintro ⟨hv, ha⟩
    by_contra hn
    have hlo := hA v ha
    have hhi := (Finset.mem_Ico.mp (P.inner v hv hn)).1
    omega
  · rintro rfl
    exact ⟨P.hit, hr⟩

private theorem trailBalance {A : Finset ℕ} {s b : ℕ} {f : Forest A s b} (_hs : 0 < s)
    (hA : ∀ v ∈ A, v < s) {r : ℕ} (hr : r ∈ A) (P : Trail f r) :
    ∀ j ∈ internal A s b, children P.selected f.parent j =
      if j ∈ P.selected then 1 else 0 := by
  intro j hj
  have hj' := (Finset.mem_Ico.mp hj).1
  have hr' := hA r hr
  simp [P.balance, show j ≠ 0 by omega, show j ≠ r by omega]

private noncomputable def menu {A : Finset ℕ} {s b : ℕ} {f : Forest A s b} {r : ℕ}
    (P : Trail f r) : Finset Triple :=
  encode f.parent P.selected (internal A s b \ P.selected)

set_option maxHeartbeats 1500000 in
private theorem classifyCode {A : Finset ℕ} {s b : ℕ} (f : Forest A s b) (hs : 0 < s)
    (hA : ∀ v ∈ A, v < s) (P : ∀ r ∈ A, Trail f r)
    (on : Bool) {X Y : Finset ℕ} (hX : X ⊆ A) (hY : Y ⊆ A) (W : Finset Triple) :
    (W ⊆ encode f.parent (vertices A s b) (internal A s b) ∧
      profile (internal A s b) on X Y W) ↔
    (on = false ∧ X = ∅ ∧ Y = ∅ ∧ W = encode f.parent ∅ (internal A s b)) ∨
      (on = true ∧ ∃ (r : ℕ) (hr : r ∈ A), X = {r} ∧ Y = {r} ∧ W = menu (P r hr)) := by
  classical
  let I := internal A s b
  let V := vertices A s b
  have emptyBal : ∀ j ∈ I, children ∅ f.parent j = if j ∈ (∅ : Finset ℕ) then 1 else 0 := by
    simp [children]
  constructor
  · rintro ⟨hw, hf⟩
    obtain ⟨S, hS, D, hD, hwEq⟩ := decodeCode f hw
    rw [hwEq] at hf
    obtain ⟨hd, hx, hy, h0, hB⟩ := (profileCode f hs hA hS hD hX hY).mp hf
    have count := (countLeaves f hs hA hS hB).trans h0
    cases on
    · have empty : S ∩ A = ∅ := Finset.card_eq_zero.mp (by simpa using count)
      have he := selectionUnique f hs hS (Finset.empty_subset V) (by simp [empty]) hB emptyBal
      exact Or.inl ⟨rfl, hx.symm.trans empty, hy.symm.trans empty, by simp [hwEq, hd, he]⟩
    · obtain ⟨r, he⟩ := Finset.card_eq_one.mp (by simpa using count)
      have hr : r ∈ A := by
        have hin : r ∈ S ∩ A := by simp [he]
        exact (Finset.mem_inter.mp hin).2
      have eq := selectionUnique f hs hS (P r hr).within
        (he.trans (trailLeaves hA hr (P r hr)).symm) hB (trailBalance hs hA hr (P r hr))
      exact Or.inr ⟨rfl, r, hr, hx.symm.trans he, hy.symm.trans he, by simp [hwEq, hd, eq, menu]⟩
  · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, r, hr, rfl, rfl, rfl⟩)
    · refine ⟨encodeMono (Finset.empty_subset V) (Finset.Subset.refl I), ?_⟩
      apply (profileCode f hs hA (Finset.empty_subset V) (Finset.Subset.refl I)
        (Finset.empty_subset A) (Finset.empty_subset A)).mpr
      simp [I, children]
    · have hP := (P r hr).within
      have hd : I \ (P r hr).selected ⊆ I := Finset.sdiff_subset
      refine ⟨encodeMono hP hd, ?_⟩
      have hle := trailLeaves hA hr (P r hr)
      have h0 : children (P r hr).selected f.parent 0 = 1 := by simp [(P r hr).balance]
      exact (profileCode f hs hA hP hd (Finset.singleton_subset_iff.mpr hr)
        (Finset.singleton_subset_iff.mpr hr)).mpr
        ⟨rfl, hle, hle, by simpa using h0, trailBalance hs hA hr (P r hr)⟩

private def leafImage {m : ℕ} (Z : Finset (Fin m)) : Finset ℕ := Z.image Fin.val

private theorem leafMem {m : ℕ} {Z : Finset (Fin m)} {j : ℕ} :
    j ∈ leafImage Z ↔ ∃ r ∈ Z, r.val = j := Finset.mem_image

private theorem leafImageInj (m : ℕ) : Function.Injective (leafImage (m := m)) :=
  Finset.image_injective Fin.val_injective

private theorem identicalIndicator {n : ℕ} {p q : Prop} (dp : Decidable p) (dq : Decidable q)
    (e : p ↔ q) : (n = @ite ℕ p dp 1 0) ↔ (n = @ite ℕ q dq 1 0) := by
  cases propext e
  rw [Subsingleton.elim dp dq]

private theorem requestProfile (m q : ℕ) (on : Bool) (X Y : Finset (Fin m)) (W : Finset Triple) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
     let active := fun (i : Fin 3) (j : ℕ) =>
       (m+1 ≤ j ∧ j < m+1+q) ∨
       (if i = 0 then on = true ∧ j = 0 else ∃ r ∈ (if i = 1 then X else Y), r.val = j)
     ∀ i j, degree W i j = if active i j then 1 else 0) ↔
    profile (Finset.Ico (m+1) (m+1+q)) on (leafImage X) (leafImage Y) W := by
  constructor
  · intro h j
    refine ⟨?_, ?_, ?_⟩
    · apply (identicalIndicator _ _ ?_).mp (h 0 j)
      simp [Finset.mem_Ico]
    · apply (identicalIndicator _ _ ?_).mp (h 1 j)
      simp [Finset.mem_Ico, leafMem]
    · apply (identicalIndicator _ _ ?_).mp (h 2 j)
      simp [Finset.mem_Ico, leafMem]
  · intro h active i j
    fin_cases i
    · apply (identicalIndicator _ _ ?_).mp (h j).1
      simp [active, Finset.mem_Ico]
    · apply (identicalIndicator _ _ ?_).mp (h j).2.1
      simp [active, Finset.mem_Ico, leafMem]
    · apply (identicalIndicator _ _ ?_).mp (h j).2.2
      simp [active, Finset.mem_Ico, leafMem]

private theorem menuDistance {A : Finset ℕ} {s b : ℕ} {f : Forest A s b} (hs : 0 < s)
    (hA : ∀ v ∈ A, v < s) {r : ℕ} (hr : r ∈ A) (P : Trail f r)
    (a : ℕ) (ha : f.depth r ≤ a) [DecidableEq Triple] :
    (encode f.parent ∅ (internal A s b) \ menu P).card +
      (menu P \ encode f.parent ∅ (internal A s b)).card ≤ 2*a+1 := by
  let I := internal A s b
  let U := encode f.parent ∅ I
  have cut : U \ menu P ⊆ encode f.parent ∅ (I ∩ P.selected) := by
    intro t ht
    obtain ⟨hU, hL⟩ := Finset.mem_sdiff.mp ht
    rcases memEncode.mp hU with ⟨_, h, _⟩ | ⟨v, hv, rfl⟩
    · exact (Finset.notMem_empty _ h).elim
    have hv' : v ∈ P.selected := by
      by_contra h
      exact hL (memEncode.mpr (Or.inr ⟨v, Finset.mem_sdiff.mpr ⟨hv, h⟩, rfl⟩))
    exact memEncode.mpr (Or.inr ⟨v, Finset.mem_inter.mpr ⟨hv, hv'⟩, rfl⟩)
  have add : menu P \ U ⊆ encode f.parent P.selected ∅ := by
    intro t ht
    obtain ⟨hL, hU⟩ := Finset.mem_sdiff.mp ht
    rcases memEncode.mp hL with h | ⟨v, hv, rfl⟩
    · exact memEncode.mpr (Or.inl h)
    exact (hU (memEncode.mpr (Or.inr ⟨v, (Finset.mem_sdiff.mp hv).1, rfl⟩))).elim
  have h1 := Finset.card_le_card cut
  have h2 := Finset.card_le_card add
  rw [codeCard f hs (Finset.empty_subset _) Finset.inter_subset_left, Finset.card_empty, Nat.zero_add] at h1
  rw [codeCard f hs P.within (Finset.empty_subset _), Finset.card_empty, Nat.add_zero] at h2
  have cl : (I ∩ P.selected).card ≤ (P.selected.erase r).card := by
    apply Finset.card_le_card
    intro v hv
    obtain ⟨hi, ht⟩ := Finset.mem_inter.mp hv
    refine Finset.mem_erase.mpr ⟨?_, ht⟩
    intro he
    have hlo := hA r hr
    have hhi := (Finset.mem_Ico.mp hi).1
    omega
  rw [Finset.card_erase_of_mem P.hit, P.count] at cl
  rw [P.count] at h2
  change (U \ menu P).card ≤ (I ∩ P.selected).card at h1
  change (U \ menu P).card + (menu P \ U).card ≤ _
  omega

set_option maxHeartbeats 2000000 in
private theorem attain (m H b : ℕ) (a : Fin m → ℕ) (hb : 0 < b) (hb3 : b ≤ 3)
    (ha : ∀ r, a r ≤ H) (hfits : (∑ r : Fin m, 2^(H-a r)) ≤ b * 2^H) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    let q := m-b
    ∃ (B U : Finset Triple) (L : Fin m → Finset Triple),
      U.card = q ∧ B.card = 2*q+m ∧
        (degree B 0 0 ≤ b ∧ ∀ i j, degree B i j ≤ 3) ∧
        (∀ t ∈ B, ∀ i, t i < m+1+q) ∧
        (∀ r, ((U \ L r).card + (L r \ U).card) ≤ 2*a r+1) ∧
        ∀ (on : Bool) (X Y : Finset (Fin m)) (W : Finset Triple),
          let active := fun (i : Fin 3) (j : ℕ) =>
            (m+1 ≤ j ∧ j < m+1+q) ∨
            (if i = 0 then on = true ∧ j = 0 else ∃ r ∈ (if i = 1 then X else Y), r.val = j)
          (W ⊆ B ∧ ∀ i j, degree W i j = if active i j then 1 else 0) ↔
            (on = false ∧ X = ∅ ∧ Y = ∅ ∧ W = U) ∨
            (on = true ∧ ∃ r, X = {r} ∧ Y = {r} ∧ W = L r) := by
  classical
  let A := Finset.range m
  let I := internal A (m+1) b
  let V := vertices A (m+1) b
  let q := m-b
  let aNat : ℕ → ℕ := fun v => if h : v < m then a ⟨v, h⟩ else 0
  have hs : 0 < m+1 := by omega
  have hA : ∀ v ∈ A, v < m+1 := fun v hv => (Finset.mem_range.mp hv).trans (Nat.lt_succ_self m)
  have hACard : A.card = m := Finset.card_range m
  have aNatVal (r : Fin m) : aNat r.val = a r := by simp [aNat, r.isLt]
  have hfA : (∑ v ∈ A, 2^(H-aNat v)) ≤ b*2^H := by
    change (∑ v ∈ Finset.range m, 2^(H-aNat v)) ≤ _
    rw [← Fin.sum_univ_eq_sum_range]
    simpa only [aNatVal] using hfits
  obtain ⟨f, hf⟩ := buildForest H b hb m A (m+1) aNat hACard hs hA
    (fun v hv => by simpa [aNat, Finset.mem_range.mp hv] using ha ⟨v, Finset.mem_range.mp hv⟩) hfA
  let P : ∀ v ∈ A, Trail f v := fun v hv =>
    Classical.choice (constructTrail f (f.depth v) v (Finset.mem_union_left _ hv) rfl)
  let B := encode f.parent V I
  let U := encode f.parent ∅ I
  let L : Fin m → Finset Triple := fun r => menu (P r.val (Finset.mem_range.mpr r.isLt))
  have hIeq : I = Finset.Ico (m+1) (m+1+q) := by simp [I, internal, hACard, q]
  have hIcard : I.card = q := by rw [hIeq]; simp
  have hI0 : 0 ∉ I := by simp [hIeq]
  have hVcard : V.card = m+q := by
    have disj : Disjoint A I := by
      apply Finset.disjoint_left.mpr
      intro j hj hk
      have hlo := hA j hj
      have hhi := (Finset.mem_Ico.mp (hIeq ▸ hk)).1
      omega
    change (A ∪ I).card = _
    rw [Finset.card_union_of_disjoint disj, hACard, hIcard]
  have hDeg (i : Fin 3) (j : ℕ) :
      degree B i j = (if i = 0 then children V f.parent j else if j ∈ V then 1 else 0)
        + (if j ∈ I then 1 else 0) :=
    codeDegree f hs (Finset.Subset.refl V) (Finset.Subset.refl I) i j
  have hRoot : degree B 0 0 ≤ b := by
    rw [hDeg]
    simpa [hI0, children, V] using f.root_degree
  have hBl (j : ℕ) (hj : j ∈ I) : j < m+1+q := (Finset.mem_Ico.mp (hIeq ▸ hj)).2
  have hFits (Z : Finset (Fin m)) : leafImage Z ⊆ A := by
    intro j hj
    obtain ⟨r, _, rfl⟩ := leafMem.mp hj
    exact Finset.mem_range.mpr r.isLt
  refine ⟨B, U, L, ?_, ?_, ⟨hRoot, ?_⟩, ?_, ?_, ?_⟩
  · change (encode f.parent ∅ I).card = q
    rw [codeCard f hs (Finset.empty_subset _) (Finset.Subset.refl I), Finset.card_empty,
      Nat.zero_add, hIcard]
  · change (encode f.parent V I).card = 2*q+m
    rw [codeCard f hs (Finset.Subset.refl V) (Finset.Subset.refl I), hVcard, hIcard]
    omega
  · intro i j
    by_cases hi : i = 0
    · subst i
      by_cases hj : j = 0
      · subst j
        exact hRoot.trans hb3
      rw [hDeg]
      by_cases hk : j ∈ I
      · have hh : children V f.parent j ≤ 2 := f.child_degree j hk
        simpa [hk] using Nat.add_le_add_right hh 1
      simp [hk, isolatedChildren f (Finset.Subset.refl V) hj hk]
    rw [hDeg]
    by_cases hv : j ∈ V <;> by_cases hk : j ∈ I <;> simp [hi, hv, hk]
  · intro t ht i
    rcases memEncode.mp ht with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · have hv' : v < m+1+q := by
        rcases Finset.mem_union.mp hv with ha' | hi'
        · have hvA := hA v ha'
          omega
        · exact hBl v hi'
      have hp : f.parent v < m+1+q := by
        rcases f.ascending v hv with z | h
        · omega
        · exact hBl _ h.1
      by_cases hi : i = 0
      · simpa [arrow, hi, q] using hp
      · simpa [arrow, hi, q] using hv'
    · exact hBl v hv
  · intro r
    have hf' := hf r.val (Finset.mem_range.mpr r.isLt)
    rw [aNatVal] at hf'
    exact @menuDistance A (m+1) b f hs hA r.val (Finset.mem_range.mpr r.isLt)
      (P r.val (Finset.mem_range.mpr r.isLt)) (a r) hf' (fun x y => Classical.propDecidable (x = y))
  intro on X Y W
  have compare := classifyCode f hs hA P on (hFits X) (hFits Y) W
  have re := requestProfile m q on X Y W
  rw [← hIeq] at re
  constructor
  · intro hw
    rcases compare.mp ⟨hw.1, re.mp hw.2⟩ with ⟨hon, hx, hy, he⟩ | ⟨hon, v, hv, hx, hy, he⟩
    · exact Or.inl ⟨hon, leafImageInj m (by simpa [leafImage] using hx),
        leafImageInj m (by simpa [leafImage] using hy), he⟩
    let r : Fin m := ⟨v, Finset.mem_range.mp hv⟩
    exact Or.inr ⟨hon, r, leafImageInj m (by simpa [leafImage, r] using hx),
      leafImageInj m (by simpa [leafImage, r] using hy), he⟩
  · intro hw
    have code : W ⊆ B ∧ profile I on (leafImage X) (leafImage Y) W := by
      apply compare.mpr
      rcases hw with ⟨hon, rfl, rfl, he⟩ | ⟨hon, r, rfl, rfl, he⟩
      · exact Or.inl ⟨hon, by simp [leafImage], by simp [leafImage], he⟩
      exact Or.inr ⟨hon, r.val, Finset.mem_range.mpr r.isLt, by simp [leafImage],
        by simp [leafImage], he⟩
    exact ⟨code.1, re.mpr code.2⟩

end PEqualNP.Outside.L_lib_2457

theorem PEqualNP.Outside.L_lib_2457 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (m H b : Nat) (a : Fin m → Nat), 0 < b → b ≤ 3 → (∀ r, a r ≤ H) →
  let T := Fin 3 → Nat
  let deg := fun (W : Finset T) (i : Fin 3) (j : Nat) => (W.filter (fun t => t i = j)).card
  let sparse := fun (B : Finset T) => deg B 0 0 ≤ b ∧ ∀ i j, deg B i j ≤ 3
  let pack := fun (W : Finset T) => ∀ i j, deg W i j ≤ 1
  let dist := fun (U W : Finset T) => (U \ W).card + (W \ U).card
  let fits := (Finset.univ.sum (fun r => 2^(H-a r)) : Nat) ≤ b*2^H
  let q := m-b
  (∀ B U : Finset T, sparse B → U ⊆ B → pack U →
    (∀ r : Fin m, ∃ W : Finset T, W ⊆ B ∧ pack W ∧ dist U W ≤ 2*a r+1 ∧
      ∀ i j, deg W i j = deg U i j + (if j = (if i = 0 then 0 else r.val) then 1 else 0)) →
      q ≤ U.card ∧ 2*q+m ≤ B.card) ∧
  (fits → ∃ (B U : Finset T) (L : Fin m → Finset T),
    U.card = q ∧ B.card = 2*q+m ∧ sparse B ∧ (∀ t ∈ B, ∀ i, t i < m+1+q) ∧
    (∀ r, dist U (L r) ≤ 2*a r+1) ∧
    ∀ (on : Bool) (X Y : Finset (Fin m)) (W : Finset T),
      let active := fun (i : Fin 3) (j : Nat) =>
        (m+1 ≤ j ∧ j < m+1+q) ∨
        (if i = 0 then on = true ∧ j = 0 else ∃ r ∈ (if i = 1 then X else Y), r.val = j)
      (W ⊆ B ∧ ∀ i j, deg W i j = if active i j then 1 else 0) ↔
        (on = false ∧ X = ∅ ∧ Y = ∅ ∧ W = U) ∨
        (on = true ∧ ∃ r, X = {r} ∧ Y = {r} ∧ W = L r))) := by
  intro m H b a hb hb3 ha
  constructor
  · intro B U hB hBU hU hMenus
    obtain ⟨hroot, hdegrees⟩ := hB
    choose W hWB hWP hDist hDeg using hMenus
    apply PEqualNP.Outside.L_lib_2457.lowerBound m b B U hroot hdegrees hBU hU W hWB hWP
    intro r i j
    have h := hDeg r i j
    change PEqualNP.Outside.L_lib_2457.degree (W r) i j =
      PEqualNP.Outside.L_lib_2457.degree U i j +
        @ite ℕ (j = @ite ℕ (i = 0) (Classical.propDecidable _) 0 r.val)
          (Classical.propDecidable _) 1 0 at h
    by_cases hi : i = 0
    · by_cases hj : j = 0 <;> simpa only [hi, hj, ite_true, ite_false] using h
    · by_cases hj : j = r.val <;> simpa only [hi, hj, ite_true, ite_false] using h
  · intro hfits
    exact PEqualNP.Outside.L_lib_2457.attain m H b a hb hb3 ha hfits
