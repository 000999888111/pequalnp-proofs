import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69720

open Finset

private abbrev V (r m : ℕ) := Fin r × Fin m
private abbrev W (r m : ℕ) := V r m → Fin 3
private abbrev J (r m : ℕ) := {p : V r m × V r m // p.1.1 < p.2.1}

private noncomputable def edges {r m : ℕ} (w : W r m) : Finset (J r m) :=
  Finset.univ.filter (fun e => w e.val.1 ≠ w e.val.2)

private def top {r m : ℕ} (w : W r m) : Prop :=
  ∀ z, edges w ⊆ edges z → edges z = edges w

private noncomputable def tops (r m : ℕ) : Finset (W r m) := by
  classical
  exact Finset.univ.filter (fun w => top w)

private noncomputable def profiles (r m : ℕ) : Finset (Finset (J r m)) :=
  (tops r m).image edges

private theorem mem_edges {r m} (w : W r m) (e : J r m) :
    e ∈ edges w ↔ w e.val.1 ≠ w e.val.2 := by simp [edges]

private theorem mem_tops {r m} (w : W r m) : w ∈ tops r m ↔ top w := by
  classical
  simp [tops]

private theorem limit {r m} (w : W r m) :
    ∃ z, top z ∧ edges w ⊆ edges z := by
  classical
  let L := (Finset.univ : Finset (W r m)).filter (fun z => edges w ⊆ edges z)
  have hw : w ∈ L := by simp [L]
  obtain ⟨z,hz,hmax⟩ := Finset.exists_max_image L (fun z => (edges z).card) ⟨w,hw⟩
  have hsub : edges w ⊆ edges z := (Finset.mem_filter.mp hz).2
  refine ⟨z, ?_, hsub⟩
  intro y h
  have hy : y ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub.trans h⟩
  exact (Finset.eq_of_subset_of_card_le h (hmax y hy)).symm

private theorem optimal {r m} :
    let b := (profiles r m).card
    let covers := fun (B : Finset (W r m)) => ∀ A : Finset (J r m),
      (∃ w : W r m, ∀ e ∈ A, w e.val.1 ≠ w e.val.2) →
        ∃ w ∈ B, ∀ e ∈ A, w e.val.1 ≠ w e.val.2
    (∃ B, covers B ∧ B.card = b) ∧ (∀ B, covers B → b ≤ B.card) := by
  classical
  dsimp only
  have reps : ∀ F : ↥(profiles r m), ∃ w : W r m, edges w = F.val := by
    intro F
    obtain ⟨w,_,hw⟩ := Finset.mem_image.mp F.property
    exact ⟨w, hw⟩
  let pick := fun F => Classical.choose (reps F)
  have hp (F) : edges (pick F) = F.val := Classical.choose_spec (reps F)
  have hi : Function.Injective pick := by
    intro X Y h
    exact Subtype.ext ((hp X).symm.trans ((congrArg edges h).trans (hp Y)))
  refine ⟨⟨Finset.univ.image pick, ?_, by rw [Finset.card_image_of_injective _ hi]; simp⟩, ?_⟩
  · intro A h
    obtain ⟨w,hw⟩ := h
    obtain ⟨z,hz,hsub⟩ := limit w
    let F : ↥(profiles r m) := ⟨edges z,Finset.mem_image_of_mem _ ((mem_tops z).mpr hz)⟩
    refine ⟨pick F,Finset.mem_image_of_mem _ (Finset.mem_univ F), ?_⟩
    intro e he
    apply (mem_edges _ _).mp
    rw [hp]
    exact hsub ((mem_edges _ _).mpr (hw e he))
  · intro B hB
    have hs : profiles r m ⊆ B.image edges := by
      intro F hF
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hF
      obtain ⟨w,hw,h⟩ := hB (edges z) ⟨z,fun e he => (mem_edges z e).mp he⟩
      exact Finset.mem_image.mpr ⟨w,hw,(mem_tops z).mp hz w (fun e he => (mem_edges _ _).mpr (h e he))⟩
    exact (Finset.card_le_card hs).trans Finset.card_image_le

private theorem preserves {r m} {w z : W r m} (h : edges w ⊆ edges z)
    {u v : V r m} (hd : u.1 ≠ v.1) (hc : w u ≠ w v) : z u ≠ z v := by
  rcases lt_or_gt_of_ne hd with hl | hl
  · exact (mem_edges z ⟨(u,v),hl⟩).mp (h ((mem_edges w ⟨(u,v),hl⟩).mpr hc))
  · exact Ne.symm ((mem_edges z ⟨(v,u),hl⟩).mp (h ((mem_edges w ⟨(v,u),hl⟩).mpr hc.symm)))

private theorem recolor {r m} (w : W r m) (u v : V r m) (a : Fin 3)
    (hd : u.1 ≠ v.1) (hs : w u = w v)
    (ha : w u ≠ a) (hn : ∀ x : V r m, x.1 ≠ u.1 → w x ≠ a) : ¬ top w := by
  classical
  let z := Function.update w u a
  have hu : z u = a := by simp [z]
  have hz (x : V r m) (h : x ≠ u) : z x = w x := by simp [z,h]
  have hv : z v = w v := hz v (fun h => hd (congrArg Prod.fst h).symm)
  have hsub : edges w ⊆ edges z := by
    intro e he
    have h := (mem_edges w e).mp he
    have hpart : e.val.1.1 < e.val.2.1 := e.property
    apply (mem_edges z e).mpr
    by_cases h1 : e.val.1 = u
    · have h2part : e.val.2.1 ≠ u.1 := by rw [← h1]; exact hpart.ne'
      rw [h1,hu,hz _ (fun h => h2part (congrArg Prod.fst h))]
      exact (hn _ h2part).symm
    · rw [hz _ h1]
      by_cases h2 : e.val.2 = u
      · have h1part : e.val.1.1 ≠ u.1 := by rw [← h2]; exact hpart.ne
        rw [h2,hu]
        exact hn _ h1part
      · rwa [hz _ h2]
  intro ht
  have back : edges z ⊆ edges w := (ht z hsub).le
  exact (preserves back hd (by rw [hu,hv,← hs]; exact ha.symm)) hs

private theorem top_surjective {r m} (hr : 4 ≤ r) (hm : 0 < m)
    {w : W r m} (ht : top w) : Function.Surjective w := by
  classical
  intro a
  by_contra hn
  push_neg at hn
  let p : Fin r → V r m := fun i => (i, ⟨0,hm⟩)
  have hcard : Fintype.card (Fin 3) < Fintype.card (Fin r) := by simp; omega
  obtain ⟨i,j,hd,hc⟩ := Fintype.exists_ne_map_eq_of_card_lt (w ∘ p) hcard
  exact recolor w (p i) (p j) a hd hc (hn _) (fun x _ => hn x) ht

private noncomputable def box {r m : ℕ} (A : Fin r → Finset (Fin 3)) : Finset (W r m) :=
  Finset.univ.filter (fun w => ∀ v, w v ∈ A v.1)

private theorem mem_box {r m} (A : Fin r → Finset (Fin 3)) (w : W r m) :
    w ∈ box A ↔ ∀ v, w v ∈ A v.1 := by simp [box]

private theorem box_card {r m} (A : Fin r → Finset (Fin 3)) :
    (box (m := m) A).card = ∏ i : Fin r, (A i).card ^ m := by
  classical
  let f : ↥(box (m := m) A) ≃ ((i : Fin r) → Fin m → ↥(A i)) :=
    { toFun := fun w i j => ⟨w.val (i,j), (mem_box _ _).mp w.property (i,j)⟩
      invFun := fun h => ⟨fun v => (h v.1 v.2).val, (mem_box _ _).mpr (fun v => (h v.1 v.2).property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.card_coe, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    using Fintype.card_congr f

private noncomputable def Evt {r m : ℕ} (p : Fin 3 × Fin r) : Finset (W r m) :=
  box (fun i => if i = p.2 then Finset.univ else Finset.univ.erase p.1)

private noncomputable def Two {r m : ℕ} (c : Fin 3) (i j : Fin r) : Finset (W r m) :=
  box (fun k => if k ∈ ({i,j} : Finset (Fin r)) then Finset.univ else {c})

private noncomputable def Mono {r m : ℕ} (p : Fin 3 × Fin r) : Finset (W r m) :=
  box (fun i => if i = p.2 then {p.1} else Finset.univ.erase p.1)

private theorem evt_mem {r m} (p : Fin 3 × Fin r) (w : W r m) :
    w ∈ Evt p ↔ ∀ v : V r m, v.1 ≠ p.2 → w v ≠ p.1 := by
  rw [Evt,mem_box]
  constructor
  · intro h v hv
    simpa [hv] using h v
  · intro h v
    by_cases hv : v.1 = p.2
    · simp [hv]
    · simpa [hv] using h v hv

private theorem two_mem {r m} (c : Fin 3) (i j : Fin r) (w : W r m) :
    w ∈ Two c i j ↔ ∀ v : V r m, v.1 ≠ i → v.1 ≠ j → w v = c := by
  rw [Two,mem_box]
  constructor
  · intro h v hi hj
    simpa [hi,hj] using h v
  · intro h v
    by_cases hi : v.1 = i
    · simp [hi]
    by_cases hj : v.1 = j
    · simp [hj]
    · simpa [hi,hj] using h v hi hj

private theorem mono_mem {r m} {p : Fin 3 × Fin r} {w : W r m}
    (h : w ∈ Evt p) (h' : ∀ v : V r m, v.1 = p.2 → w v = p.1) :
    w ∈ Mono p := by
  apply (mem_box _ _).mpr
  intro v
  by_cases hv : v.1 = p.2
  · simpa [hv] using h' v hv
  · simpa [hv] using (evt_mem p w).mp h v hv

private theorem evt_card {r m} (p : Fin 3 × Fin r) :
    (Evt (m:=m) p).card = (3 * 2^(r-1))^m := by
  classical
  rw [Evt,box_card, ← Finset.prod_erase_mul _ _ (Finset.mem_univ p.2)]
  have h : ∀ i ∈ (Finset.univ : Finset (Fin r)).erase p.2,
      (if i = p.2 then (Finset.univ : Finset (Fin 3)) else Finset.univ.erase p.1).card ^ m = 2^m := by
    intro i hi
    simp [(Finset.mem_erase.mp hi).1]
  rw [Finset.prod_congr rfl h]
  simp [mul_pow, pow_mul, Nat.mul_comm]
  rw [← pow_mul, ← pow_mul, Nat.mul_comm m (r-1)]

private theorem box_small {r m} (A : Fin r → Finset (Fin 3))
    (h : ∀ i, (A i).card ≤ 2) : (box (m:=m) A).card ≤ 2^(r*m) := by
  rw [box_card]
  calc
    _ ≤ ∏ _i : Fin r, (2:ℕ)^m :=
      Finset.prod_le_prod' (fun i _ => Nat.pow_le_pow_left (h i) _)
    _ = _ := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← pow_mul, Nat.mul_comm m r]

private theorem box_sparse {r m} (hr : 4 ≤ r) (A : Fin r → Finset (Fin 3))
    (S : Finset (Fin r)) (hs : S.card ≤ 2)
    (ha : ∀ i ∉ S, (A i).card ≤ 1) : (box (m:=m) A).card ≤ 2^(r*m) := by
  classical
  rw [box_card]
  have h1 : ∀ i : Fin r, (A i).card ≤ (if i ∈ S then 3 else 1) := by
    intro i
    split
    · simpa using Finset.card_le_univ (A i)
    · exact ha i ‹i ∉ S›
  have h2 : (∏ i : Fin r, (if i ∈ S then 3 else 1 : ℕ)^m) = (3^m)^S.card := by
    rw [← Finset.prod_subset (Finset.subset_univ S) (fun i _ hi => by simp [hi])]
    calc
      _ = ∏ _i ∈ S, (3:ℕ)^m := Finset.prod_congr rfl (fun i hi => by simp [hi])
      _ = _ := Finset.prod_const _
  calc
    _ ≤ ∏ i : Fin r, (if i ∈ S then 3 else 1 : ℕ)^m :=
      Finset.prod_le_prod' (fun i _ => Nat.pow_le_pow_left (h1 i) _)
    _ = (3^m)^S.card := h2
    _ ≤ (3^m)^2 := Nat.pow_le_pow_right (by positivity) hs
    _ = (9:ℕ)^m := by rw [← pow_mul, Nat.mul_comm, pow_mul]; rfl
    _ ≤ (16:ℕ)^m := Nat.pow_le_pow_left (by decide) _
    _ ≤ 2^(r*m) := by
      change (2^4)^m ≤ _
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hr)

private theorem pair_card {r m} (hr : 4 ≤ r) {p q : Fin 3 × Fin r} (hpq : p ≠ q) :
    (Evt (m:=m) p ∩ Evt q).card ≤ 2^(r*m) := by
  classical
  let allowed (i : Fin r) :=
    (if i = p.2 then (Finset.univ : Finset (Fin 3)) else Finset.univ.erase p.1) ∩
    (if i = q.2 then (Finset.univ : Finset (Fin 3)) else Finset.univ.erase q.1)
  have hsub : Evt (m:=m) p ∩ Evt q ⊆ box allowed := by
    intro w hw
    obtain ⟨hl,hr⟩ := Finset.mem_inter.mp hw
    exact (mem_box _ _).mpr (fun v =>
      Finset.mem_inter.mpr ⟨(mem_box _ _).mp hl v,(mem_box _ _).mp hr v⟩)
  apply (Finset.card_le_card hsub).trans
  by_cases h : p.2 = q.2
  · apply box_sparse hr allowed {p.2} (by simp)
    intro i hi
    have h1 : i ≠ p.2 := by simpa using hi
    have h2 : i ≠ q.2 := h ▸ h1
    have hd : p.1 ≠ q.1 := fun e => hpq (Prod.ext e h)
    have e : allowed i = ((Finset.univ : Finset (Fin 3)).erase p.1).erase q.1 := by
      ext c
      simp [allowed,h1,h2,and_comm]
    rw [e, Finset.card_erase_of_mem (by simpa using hd.symm : q.1 ∈ (Finset.univ : Finset (Fin 3)).erase p.1)]
    simp
  · apply box_small
    intro i
    by_cases h1 : i = p.2
    · subst i
      simp [allowed,h]
    · refine (Finset.card_le_card (Finset.inter_subset_left : allowed i ⊆ _)).trans ?_
      simp [h1]

private noncomputable def bad₁ (r m : ℕ) : Finset (W r m) :=
  Finset.univ.biUnion Evt

private noncomputable def bad₂ (r m : ℕ) : Finset (W r m) :=
  (Finset.univ : Finset (Fin 3 × (Fin r × Fin r))).biUnion fun p => Two p.1 p.2.1 p.2.2

private noncomputable def exc (r m : ℕ) : Finset (W r m) :=
  Finset.univ.biUnion Mono

private noncomputable def good (r m : ℕ) : Finset (W r m) :=
  Finset.univ \ (bad₁ r m ∪ bad₂ r m)

private theorem mem_bad₁ {r m} {w : W r m} :
    w ∈ bad₁ r m ↔ ∃ p : Fin 3 × Fin r, w ∈ Evt p := by simp [bad₁]

private theorem mem_bad₂ {r m} {w : W r m} :
    w ∈ bad₂ r m ↔ ∃ (c : Fin 3) (i j : Fin r), w ∈ Two c i j := by simp [bad₂]

private theorem bad_no_top {r m} {w : W r m} (h : w ∈ bad₁ r m)
    (h₂ : w ∉ bad₂ r m) (he : w ∉ exc r m) : ¬ top w := by
  classical
  obtain ⟨⟨a,i⟩,hi⟩ := mem_bad₁.mp h
  have hnot : ¬∀ u : V r m, u.1 = i → w u = a := by
    intro hu
    apply he
    exact Finset.mem_biUnion.mpr ⟨(a,i),Finset.mem_univ _,mono_mem hi hu⟩
  push_neg at hnot
  obtain ⟨u,hu,hua⟩ := hnot
  have hv : ∃ v : V r m, v.1 ≠ i ∧ w v = w u := by
    by_contra hn
    push_neg at hn
    have hn' := (evt_mem (a,i) w).mp hi
    let third (a d : Fin 3) : Fin 3 := if a ≠ 0 ∧ d ≠ 0 then 0 else
      if a ≠ 1 ∧ d ≠ 1 then 1 else 2
    have hc : ∀ a d b : Fin 3, a ≠ d → b ≠ a → b ≠ d → b = third a d := by decide
    let c := third a (w u)
    exact h₂ (mem_bad₂.mpr ⟨c,i,i,(two_mem _ _ _ _).mpr
      (fun v h₁ _ => hc a (w u) (w v) hua.symm (hn' v h₁) (hn v h₁))⟩)
  obtain ⟨v,hv,hvu⟩ := hv
  exact recolor w u v a (by rwa [hu,ne_comm]) hvu.symm hua
    (fun x hx => (evt_mem (a,i) w).mp hi x (hu ▸ hx))

private theorem small_set {r} (hr : 4 ≤ r) (S : Finset (Fin r)) (hs : S.card ≤ 2) :
    ∃ i j : Fin r, S ⊆ {i,j} := by
  classical
  letI : Nonempty (Fin r) := ⟨⟨0,by omega⟩⟩
  by_cases h : S.card ≤ 1
  · obtain ⟨i,hi⟩ := Finset.card_le_one_iff_subset_singleton.mp h
    exact ⟨i,i,by simpa using hi⟩
  · obtain ⟨i,j,hd,e⟩ := Finset.card_eq_two.mp (show S.card = 2 by omega)
    exact ⟨i,j,e.le⟩

private def pure {r m} (w z : W r m) (a : Fin 3) : Prop :=
  ∀ u v, z u = a → z v = a → w u = w v

private theorem mixed_block {r m} {w z : W r m} (h : edges w ⊆ edges z)
    (a : Fin 3) (ha : ¬ pure w z a) :
    ∃ i, ∀ v : V r m, z v = a → v.1 = i := by
  classical
  unfold pure at ha
  push_neg at ha
  obtain ⟨u,v,hu,hv,hd⟩ := ha
  have hpart : u.1 = v.1 := by
    by_contra hn
    exact preserves h hn hd (hu.trans hv.symm)
  refine ⟨u.1, ?_⟩
  intro x hx
  by_contra hn
  have h₁ : w x = w u := by
    by_contra h₁
    exact preserves h hn h₁ (hx.trans hu.symm)
  have h₂ : w x = w v := by
    by_contra h₂
    exact preserves h (hpart ▸ hn) h₂ (hx.trans hv.symm)
  exact hd (h₁.symm.trans h₂)

private theorem good_perm {r m} (hr : 4 ≤ r) (hm : 0 < m)
    {w z : W r m} (hw : w ∈ good r m) (hz : edges w ⊆ edges z) :
    ∃ e : Equiv.Perm (Fin 3), z = e ∘ w := by
  classical
  let i₀ : Fin r := ⟨0,by omega⟩
  letI : Nonempty (Fin r) := ⟨i₀⟩
  have ng₁ : w ∉ bad₁ r m := fun h =>
    (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_left _ h)
  have ng₂ : w ∉ bad₂ r m := fun h =>
    (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_right _ h)
  have sw : Function.Surjective w := by
    intro a
    by_contra hn
    push_neg at hn
    exact ng₁ (mem_bad₁.mpr ⟨(a,i₀),(evt_mem _ _).mpr (fun v _ => hn v)⟩)
  have blocks : ∀ a : Fin 3, ∃ i : Fin r, ¬ pure w z a → ∀ v, z v = a → v.1 = i := by
    intro a
    by_cases h : pure w z a
    · exact ⟨i₀,fun nh => False.elim (nh h)⟩
    · obtain ⟨i,hi⟩ := mixed_block hz a h
      exact ⟨i,fun _ => hi⟩
  choose loc hl using blocks
  have olds : ∀ a : Fin 3, ∃ c : Fin 3, pure w z a → ∀ v, z v = a → w v = c := by
    intro a
    by_cases h : ∃ v, z v = a
    · obtain ⟨x,hx⟩ := h
      exact ⟨w x, fun hp v hv => hp v x hv hx⟩
    · exact ⟨0,fun _ v hv => False.elim (h ⟨v,hv⟩)⟩
  choose old ho using olds
  let M := (Finset.univ : Finset (Fin 3)).filter (fun a => ¬ pure w z a)
  let S := M.image loc
  let K := ((Finset.univ : Finset (Fin 3)) \ M).image old
  have hs : S.card ≤ M.card := Finset.card_image_le
  have hm₃ : M.card ≤ 3 := by simpa using Finset.card_le_univ M
  have hk : K.card ≤ 3 - M.card := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp
  have outside (v : V r m) (hv : v.1 ∉ S) : w v ∈ K := by
    by_cases h : pure w z (z v)
    · have zK : z v ∈ (Finset.univ : Finset (Fin 3)) \ M := by simp [M,h]
      rw [ho (z v) h v rfl]
      exact Finset.mem_image_of_mem _ zK
    · have zM : z v ∈ M := by simp [M,h]
      exact False.elim (hv (hl (z v) h v rfl ▸ Finset.mem_image_of_mem loc zM))
  have hM : M.card = 0 := by
    by_contra hn
    rcases (show M.card = 1 ∨ M.card = 2 ∨ M.card = 3 by omega) with h₁ | h₂ | h₃
    · obtain ⟨i,hi⟩ := Finset.card_le_one_iff_subset_singleton.mp
        (show S.card ≤ 1 by omega)
      have hK : K.card < (Finset.univ : Finset (Fin 3)).card := by simp; omega
      obtain ⟨c,_,hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hK
      refine ng₁ (mem_bad₁.mpr ⟨(c,i),(evt_mem _ _).mpr ?_⟩)
      intro v hn h
      apply hc
      change w v = c at h
      rw [← h]
      exact outside v (fun hv => hn (Finset.mem_singleton.mp (hi hv)))
    · obtain ⟨i,j,hij⟩ := small_set hr S (by omega)
      obtain ⟨c,hc⟩ := Finset.card_le_one_iff_subset_singleton.mp
        (show K.card ≤ 1 by omega)
      exact ng₂ (mem_bad₂.mpr ⟨c,i,j,(two_mem _ _ _ _).mpr (fun v hi hj =>
        Finset.mem_singleton.mp (hc (outside v (fun hv => by
          simpa [hi,hj] using hij hv))))⟩)
    · have hS : S.card < (Finset.univ : Finset (Fin r)).card := by simp; omega
      obtain ⟨i,_,hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hS
      have he : K = ∅ := Finset.card_eq_zero.mp (by omega)
      have hh := outside (i,⟨0,hm⟩) hi
      simp [he] at hh
  have hM' : M = ∅ := Finset.card_eq_zero.mp hM
  have eq (v : V r m) : w v = old (z v) := by
    apply ho _ _ _ rfl
    by_contra h
    have : z v ∈ M := by simp [M,h]
    simpa [hM'] using this
  have so : Function.Surjective old := by
    intro c
    obtain ⟨v,hv⟩ := sw c
    exact ⟨z v,(eq v).symm.trans hv⟩
  let e := Equiv.ofBijective old ⟨Finite.injective_iff_surjective.mpr so,so⟩
  refine ⟨e.symm,funext (fun v => ?_)⟩
  change z v = e.symm (w v)
  rw [eq]
  exact (e.symm_apply_apply (z v)).symm

private theorem good_top {r m} (hr : 4 ≤ r) (hm : 0 < m)
    {w : W r m} (hw : w ∈ good r m) : top w := by
  intro z hz
  obtain ⟨e,rfl⟩ := good_perm hr hm hw hz
  ext i
  simp [mem_edges,Function.comp_apply,e.injective.eq_iff]

private theorem perm_edges {r m} (w : W r m) (e : Equiv.Perm (Fin 3)) :
    edges (e ∘ w) = edges w := by
  ext i
  simp [mem_edges,Function.comp_apply,e.injective.eq_iff]

private theorem perm_count {r m} (w : W r m) (hw : Function.Surjective w) :
    (Finset.univ.image (fun (e : Equiv.Perm (Fin 3)) => e ∘ w)).card = 6 := by
  classical
  have hi : Function.Injective (fun (e : Equiv.Perm (Fin 3)) => e ∘ w) := by
    intro e f hef
    apply Equiv.ext
    intro c
    obtain ⟨v,rfl⟩ := hw c
    exact congrFun hef v
  rw [Finset.card_image_of_injective _ hi]
  simp [Fintype.card_perm, Nat.factorial_succ]

set_option maxHeartbeats 600000 in
private theorem copies {r m} (hr : 4 ≤ r) (hm : 0 < m) :
    (good r m).card ≤ 6*(profiles r m).card ∧ 6*(profiles r m).card ≤ (tops r m).card := by
  classical
  have hmap : ((good r m : Finset (W r m)) : Set (W r m)).MapsTo edges (profiles r m) :=
    fun w hw => Finset.mem_image_of_mem _ ((mem_tops w).mpr (good_top hr hm hw))
  have hs : (∑ _F ∈ profiles r m, (6:ℕ)) = 6*(profiles r m).card := by simp [Nat.mul_comm]
  constructor
  · rw [Finset.card_eq_sum_card_fiberwise hmap, ← hs]
    apply Finset.sum_le_sum
    intro F _
    by_cases hf : ((good r m).filter (fun w => edges w = F)).Nonempty
    · obtain ⟨w,hw⟩ := hf
      obtain ⟨hg,he⟩ := Finset.mem_filter.mp hw
      have hsub : (good r m).filter (fun z => edges z = F) ⊆
        Finset.univ.image (fun (e : Equiv.Perm (Fin 3)) => e ∘ w) := by
        intro z hz
        have hh := (Finset.mem_filter.mp hz).2
        obtain ⟨e,he'⟩ := good_perm hr hm hg (he.trans hh.symm).le
        exact Finset.mem_image.mpr ⟨e,Finset.mem_univ _,he'.symm⟩
      exact (Finset.card_le_card hsub).trans_eq (perm_count w (top_surjective hr hm (good_top hr hm hg)))
    · simp [Finset.not_nonempty_iff_eq_empty.mp hf]
  · rw [show (tops r m).card =
      ∑ F ∈ profiles r m, ((tops r m).filter (fun w => edges w = F)).card from
      Finset.card_eq_sum_card_image edges _, ← hs]
    apply Finset.sum_le_sum
    intro F hF
    obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hF
    have ht := (mem_tops w).mp hw
    have hc := perm_count w (top_surjective hr hm ht)
    rw [← hc]
    apply Finset.card_le_card
    intro z hz
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hz
    refine Finset.mem_filter.mpr ⟨(mem_tops _).mpr ?_, (perm_edges w e).trans he⟩
    intro y hy
    have hsub : edges w ⊆ edges y := by simpa only [perm_edges w e] using hy
    exact (ht y hsub).trans (perm_edges w e).symm

private theorem overlap {α β : Type} [DecidableEq α] [DecidableEq β]
    (F : α → Finset β) (Q : ℕ) (h : ∀ a b, a ≠ b → (F a ∩ F b).card ≤ Q)
    (S : Finset α) :
    2*(∑ a ∈ S, (F a).card) ≤ 2*(S.biUnion F).card + S.card^2*Q := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hsub : F a ∩ S.biUnion F ⊆ S.biUnion (fun b => F a ∩ F b) := by
      intro x hx
      obtain ⟨hl,hr⟩ := Finset.mem_inter.mp hx
      obtain ⟨b,hb,hxb⟩ := Finset.mem_biUnion.mp hr
      exact Finset.mem_biUnion.mpr ⟨b,hb,Finset.mem_inter.mpr ⟨hl,hxb⟩⟩
    have hi : (F a ∩ S.biUnion F).card ≤ S.card*Q := by
      refine ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans ?_
      calc
        _ ≤ ∑ _b ∈ S, Q := Finset.sum_le_sum (fun b hb => h a b (fun e => ha (e ▸ hb)))
        _ = _ := by simp
    have hc := Finset.card_union_add_card_inter (F a) (S.biUnion F)
    rw [Finset.sum_insert ha, Finset.biUnion_insert, Finset.card_insert_of_notMem ha]
    have he : (S.card+1)^2*Q = S.card^2*Q + 2*(S.card*Q) + Q := by ring
    rw [he]
    omega

private theorem estimates {r m} (hr : 4 ≤ r) (hm : 0 < m) :
    let b := (profiles r m).card
    let total := 3^(r*m)
    let lead := 3*r*(3*2^(r-1))^m
    let err := 10*r*r*2^(r*m)
    6*b ≤ total ∧ (total-6*b) ≤ lead+err ∧ lead ≤ (total-6*b)+err := by
  classical
  dsimp only
  let Q := 2^(r*m)
  let U := (Finset.univ : Finset (W r m))
  let L := 3*r*(3*2^(r-1))^m
  have hu : U.card = 3^(r*m) := by simp [U,Fintype.card_fun,Fintype.card_prod]
  have hs : (∑ p : Fin 3 × Fin r, (Evt (m:=m) p).card) = L := by
    simp [evt_card,Fintype.card_prod,L]
  have e₁ : (bad₁ r m).card ≤ L := Finset.card_biUnion_le.trans_eq hs
  have e₂ : 2*L ≤ 2*(bad₁ r m).card + (3*r)^2*Q := by
    have hh := overlap (Evt (r:=r) (m:=m)) Q (fun _ _ h => pair_card hr h) Finset.univ
    simpa only [hs, bad₁, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using hh
  have e₃ : (bad₂ r m).card ≤ (3*(r*r))*Q := by
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _p : Fin 3 × (Fin r × Fin r), Q := by
        apply Finset.sum_le_sum
        intro p _
        exact box_sparse hr _ {p.2.1,p.2.2}
          ((Finset.card_insert_le _ _).trans (by simp))
          (fun i hi => by simp [hi])
      _ = _ := by simp [Fintype.card_prod]
  have e₄ : (exc r m).card ≤ (3*r)*Q := by
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _p : Fin 3 × Fin r, Q := by
        apply Finset.sum_le_sum
        intro p _
        apply box_small
        intro i
        by_cases h : i = p.2 <;> simp [h]
      _ = _ := by simp [Fintype.card_prod]
  have gold : U.card ≤ (good r m).card + (bad₁ r m).card + (bad₂ r m).card := by
    have h := Finset.card_sdiff_add_card_eq_card
      (Finset.subset_univ (bad₁ r m ∪ bad₂ r m))
    have hh := Finset.card_union_le (bad₁ r m) (bad₂ r m)
    change (good r m).card + (bad₁ r m ∪ bad₂ r m).card = U.card at h
    omega
  have upper : (tops r m).card + (bad₁ r m).card ≤ U.card + (bad₂ r m).card + (exc r m).card := by
    have hsub : tops r m ∩ bad₁ r m ⊆ bad₂ r m ∪ exc r m := by
      intro w hw
      obtain ⟨ht,hb⟩ := Finset.mem_inter.mp hw
      by_contra hn
      have h := Finset.notMem_union.mp hn
      exact bad_no_top hb h.1 h.2 ((mem_tops w).mp ht)
    have ht := Finset.card_le_card hsub
    have hi := Finset.card_union_add_card_inter (tops r m) (bad₁ r m)
    have hj : (tops r m ∪ bad₁ r m).card ≤ U.card := Finset.card_le_univ _
    have hk := Finset.card_union_le (bad₂ r m) (exc r m)
    omega
  obtain ⟨c₁,c₂⟩ := copies hr hm
  have tc : (tops r m).card ≤ U.card := Finset.card_le_univ _
  have h₃ : (3*r)*Q ≤ r*r*Q := by
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have hsq : (3*r)^2*Q = 9*(r*r*Q) := by ring
  have hmul : (3*(r*r))*Q = 3*(r*r*Q) := by ring
  have herr : 10*r*r*Q = 10*(r*r*Q) := by ring
  rw [hsq] at e₂
  rw [hmul] at e₃
  change 6*(profiles r m).card ≤ 3^(r*m) ∧
    3^(r*m)-6*(profiles r m).card ≤ L + 10*r*r*Q ∧
    L ≤ (3^(r*m)-6*(profiles r m).card)+10*r*r*Q
  rw [← hu,herr]
  omega

end PEqualNP.Outside.L_meta_69720

theorem PEqualNP.Outside.L_meta_69720 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ r m : ℕ, 4 ≤ r → 0 < m →
  let V := Fin r × Fin m
  let J := {p : V × V // p.1.1 < p.2.1}
  let ok := fun (A : Finset J) (w : V → Fin 3) => ∀ e ∈ A, w e.val.1 ≠ w e.val.2
  let covers := fun (B : Finset (V → Fin 3)) =>
    ∀ A : Finset J, (∃ w : V → Fin 3, ok A w) → ∃ w ∈ B, ok A w
  ∃ b : ℕ, (∃ B : Finset (V → Fin 3), covers B ∧ B.card = b) ∧
    (∀ B : Finset (V → Fin 3), covers B → b ≤ B.card) ∧
    let total := 3^(r*m)
    let lead := 3*r*(3*2^(r-1))^m
    let err := 10*r*r*2^(r*m)
    6*b ≤ total ∧ (total-6*b) ≤ lead+err ∧ lead ≤ (total-6*b)+err := by
  intro r m hr hm
  open PEqualNP.Outside.L_meta_69720 in
  exact ⟨_,(optimal (r:=r) (m:=m)).1,(optimal (r:=r) (m:=m)).2,estimates hr hm⟩
