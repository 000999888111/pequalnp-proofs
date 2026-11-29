import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2989

theorem card_le_of_factor {R K C : Type} [Fintype R] [DecidableEq R] [Fintype K] [Fintype C]
    (P : Matrix R K ℝ) (Q : Matrix K C ℝ) (S : Matrix C R ℝ) (h : P * Q * S = 1) :
    Fintype.card R ≤ Fintype.card K := by
  have h' : P * (Q * S) = 1 := by rw [← Matrix.mul_assoc]; exact h
  have h1 := Matrix.rank_mul_le_left P (Q * S)
  rw [h', Matrix.rank_one] at h1
  exact h1.trans P.rank_le_card_width

theorem base_inverse {α : Type} [Fintype α] [DecidableEq α] [PartialOrder α]
    [DecidableRel (α := α) (· ≤ ·)]
    (e t : α) (he : ∀ a, e ≤ a) (ht : ∀ a, a ≤ t) (hne : e ≠ t) :
    ∃ W : {g : α // g ≠ t} → {f : α // f ≠ e} → ℝ, ∀ f f' : {f : α // f ≠ e},
      ∑ g : {g : α // g ≠ t}, (if f.1 ≤ g.1 then (0:ℝ) else 1) * W g f' = if f = f' then 1 else 0 := by
  classical
  let N : Matrix {f : α // f ≠ e} {g : α // g ≠ t} ℝ := fun f g => if f.1 ≤ g.1 then 0 else 1
  have hinj : Function.Injective N.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    let d : α → ℝ := fun g => if h : g ≠ t then c ⟨g, h⟩ else - ∑ g, c g
    have hd : ∀ g : {g : α // g ≠ t}, d g.1 = c g := by
      intro g; simp only [d, dif_pos g.2]
    have hdt : d t = - ∑ g, c g := by simp [d]
    have hsum : ∑ g, d g = 0 := by
      rw [Fintype.sum_eq_add_sum_subtype_ne d t, hdt]
      simp only [hd]
      ring
    have hM : ∀ f : α, ∑ g, (if f ≤ g then d g else 0) = 0 := by
      intro f
      have hsplit : ∑ g, (if f ≤ g then d g else 0) + ∑ g, (if f ≤ g then 0 else d g) = 0 := by
        rw [← Finset.sum_add_distrib]
        refine (Finset.sum_congr rfl (fun g _ => ?_)).trans hsum
        split_ifs <;> simp
      have h2 : ∑ g, (if f ≤ g then 0 else d g) = 0 := by
        by_cases hf : f = e
        · subst hf
          exact Finset.sum_eq_zero (fun g _ => if_pos (he g))
        · rw [Fintype.sum_eq_add_sum_subtype_ne (fun g => if f ≤ g then 0 else d g) t,
            if_pos (ht f), zero_add]
          have this : ∑ g, N ⟨f, hf⟩ g * c g = 0 := congrFun hc ⟨f, hf⟩
          refine (Finset.sum_congr rfl (fun g _ => ?_)).trans this
          rw [hd]
          simp only [N]
          split_ifs <;> simp
      rw [h2, add_zero] at hsplit
      exact hsplit
    have hzero : ∀ g, d g = 0 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨g0, hg0⟩ := hcon
      have hne' : (Finset.univ.filter (fun g => d g ≠ 0)).Nonempty := ⟨g0, by simp [hg0]⟩
      obtain ⟨m, hm⟩ := Finset.exists_maximal hne'
      have hmd : d m ≠ 0 := (Finset.mem_filter.1 hm.1).2
      apply hmd
      have := hM m
      rw [Finset.sum_eq_single m] at this
      · simpa using this
      · intro b _ hb
        split_ifs with hle
        · by_contra hbd
          have hbm : b ≤ m := hm.2 (by simp [hbd]) hle
          exact hb (le_antisymm hbm hle)
        · rfl
      · simp
    funext g
    rw [← hd g, hzero]
    rfl
  have hcard : Fintype.card {g : α // g ≠ t} = Fintype.card {f : α // f ≠ e} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, Fintype.card_subtype_eq]
  have hsurj : Function.Surjective N.mulVecLin :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, hcard])).1 hinj
  choose W hW using fun f' : {f : α // f ≠ e} => hsurj (Pi.single f' 1)
  refine ⟨fun g f' => W f' g, fun f f' => ?_⟩
  have this : ∑ g, N f g * W f' g = (Pi.single f' 1 : {f : α // f ≠ e} → ℝ) f := congrFun (hW f') f
  rw [Pi.single_apply] at this
  exact this

theorem pad {q a : ℕ} (S : Finset (Finset (Fin q)))
    (hS : IsAntichain (· ⊆ ·) (S : Set (Finset (Fin q))))
    (ha : Nat.choose q (q / 2) ≤ a) :
    ∃ z : Fin a → Finset (Fin q), (∀ i, z i ∈ S ∨ z i = Finset.univ) ∧ ∀ m ∈ S, ∃ i, z i = m := by
  classical
  have hc : S.card ≤ a := by
    refine le_trans ?_ ha
    simpa using hS.sperner
  obtain ⟨e⟩ : Nonempty (S ↪ Fin a) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hc)
  refine ⟨fun i => if h : ∃ m : S, e m = i then (Classical.choose h).1 else Finset.univ, ?_, ?_⟩
  · intro i
    by_cases h : ∃ m : S, e m = i
    · left; simp only [dif_pos h]; exact (Classical.choose h).2
    · right; simp only [dif_neg h]
  · intro m hm
    have h : ∃ m' : S, e m' = e ⟨m, hm⟩ := ⟨⟨m, hm⟩, rfl⟩
    refine ⟨e ⟨m, hm⟩, ?_⟩
    simp only [dif_pos h]
    rw [e.injective (Classical.choose_spec h)]

end PEqualNP.Outside.L_lib_2989

open PEqualNP.Outside.L_lib_2989 in
theorem PEqualNP.Outside.L_lib_2989 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (q a b n : Nat), 2 ≤ q → 0 < n →
  Nat.choose q (q / 2) ≤ a → Nat.choose q (q / 2) ≤ b →
  let Q := Fin q
  let L := {s : Finset Q // s.Nonempty}
  let X := Fin n → Fin a → L
  let Y := Fin n → Fin b → L
  let good := fun (x : X) (y : Y) =>
    ∃ (f : Fin n → Fin a → Q) (g : Fin n → Fin b → Q),
      (∀ v i, f v i ∈ (x v i).val) ∧ (∀ v j, g v j ∈ (y v j).val) ∧
      ∀ v i j, f v i ≠ g v j
  let proper := fun s : Finset Q => s.Nonempty ∧ s ≠ Finset.univ
  let U := (Finset.univ.filter (fun F : Finset (Finset Q) =>
    (∀ s ∈ F, proper s) ∧
    ∀ s ∈ F, ∀ t : Finset Q, proper t → s ⊆ t → t ∈ F)).card
  let count := 2 * (U - 1) ^ n + 1
  let parts := fun k : Nat =>
    ∃ (left : Fin k → X → Prop) (right : Fin k → Y → Prop) (yes : Fin k → Bool),
      (∀ x y, ∃! i, left i x ∧ right i y) ∧
        ∀ i x y, left i x → right i y → (yes i = true ↔ good x y)
  let protocol := fun h : Nat =>
    ∃ (alice : Nat → Bool) (sendA : Nat → X → Bool) (sendB : Nat → Y → Bool)
      (label : Nat → Bool), ∀ x y,
        let child := fun v : Nat => 2*v + 1 +
          (if (if alice v then sendA v x else sendB v y) then 1 else 0)
        (label (Nat.iterate child h 0) = true ↔ good x y)
  (∀ k, parts k ↔ count ≤ k) ∧ (∀ h, protocol h ↔ count ≤ 2^h)) := by
  classical
  intro q a b n hq hn ha hb Q L X Y good proper U count parts protocol
  have hchoose : 0 < Nat.choose q (q / 2) := Nat.choose_pos (Nat.div_le_self _ _)
  have ha0 : 0 < a := lt_of_lt_of_le hchoose ha
  have hb0 : 0 < b := lt_of_lt_of_le hchoose hb
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  obtain ⟨UF, hUF, hmem⟩ : ∃ UF : Finset (Finset (Finset Q)), UF.card = U ∧
      ∀ F, F ∈ UF ↔ ((∀ s ∈ F, proper s) ∧
        ∀ s ∈ F, ∀ t : Finset Q, proper t → s ⊆ t → t ∈ F) :=
    ⟨_, rfl, fun F => by simp⟩

  have hA : ∀ x : Fin a → L, ∃ F : UF, ∀ s, s ∈ F.1 ↔ proper s ∧ ∀ i, ∃ c ∈ (x i).1, c ∈ s := by
    intro x
    refine ⟨⟨Finset.univ.filter (fun s => proper s ∧ ∀ i, ∃ c ∈ (x i).1, c ∈ s), ?_⟩, fun s => by simp⟩
    rw [hmem]
    refine ⟨fun s hs => (Finset.mem_filter.1 hs).2.1, fun s hs t ht hst => ?_⟩
    rw [Finset.mem_filter] at hs ⊢
    refine ⟨Finset.mem_univ _, ht, fun i => ?_⟩
    obtain ⟨c, hc, hcs⟩ := hs.2.2 i
    exact ⟨c, hc, hst hcs⟩
  have hB : ∀ y : Fin b → L, ∃ G : UF, ∀ s, s ∈ G.1 ↔ proper s ∧ ∃ j, (y j).1 ⊆ s := by
    intro y
    refine ⟨⟨Finset.univ.filter (fun s => proper s ∧ ∃ j, (y j).1 ⊆ s), ?_⟩, fun s => by simp⟩
    rw [hmem]
    refine ⟨fun s hs => (Finset.mem_filter.1 hs).2.1, fun s hs t ht hst => ?_⟩
    rw [Finset.mem_filter] at hs ⊢
    obtain ⟨j, hj⟩ := hs.2.2
    exact ⟨Finset.mem_univ _, ht, j, hj.trans hst⟩
  choose A hAs using hA
  choose B hBs using hB
  have hgood : ∀ (x : X) (y : Y), good x y ↔ ∀ v, ¬ (A (x v)).1 ⊆ (B (y v)).1 := by
    intro x y
    constructor
    · rintro ⟨f, g, hf, hg, hne⟩ v hsub
      let s : Finset Q := Finset.univ.image (f v)
      have hgs : ∀ j, g v j ∉ s := by
        intro j hj
        obtain ⟨i, _, hi⟩ := Finset.mem_image.1 hj
        exact hne v i j hi
      have hs : proper s := by
        refine ⟨⟨f v ⟨0, ha0⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, fun h => ?_⟩
        exact hgs ⟨0, hb0⟩ (by rw [h]; exact Finset.mem_univ _)
      have h1 : s ∈ (A (x v)).1 :=
        (hAs _ _).2 ⟨hs, fun i => ⟨f v i, hf v i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩
      obtain ⟨_, j, hj⟩ := (hBs _ _).1 (hsub h1)
      exact hgs j (hj (hg v j))
    · intro h
      have h' : ∀ v, ∃ s, s ∈ (A (x v)).1 ∧ s ∉ (B (y v)).1 := fun v => Finset.not_subset.1 (h v)
      choose s hs1 hs2 using h'
      have hf : ∀ v i, ∃ c, c ∈ (x v i).1 ∧ c ∈ s v := fun v i => ((hAs _ _).1 (hs1 v)).2 i
      have hg : ∀ v j, ∃ c, c ∈ (y v j).1 ∧ c ∉ s v := by
        intro v j
        apply Finset.not_subset.1
        intro hsub
        exact hs2 v ((hBs _ _).2 ⟨((hAs _ _).1 (hs1 v)).1, j, hsub⟩)
      choose f hf1 hf2 using hf
      choose g hg1 hg2 using hg
      refine ⟨f, g, hf1, hg1, fun v i j he => ?_⟩
      exact hg2 v j (he ▸ hf2 v i)

  have hrA : ∀ F : UF, ∃ x : Fin a → L, A x = F := by
    intro F
    have hF := (hmem F.1).1 F.2
    let Fl : Finset (Finset Q) := Finset.univ.filter (fun s => proper s ∧ s ∉ F.1)
    let Mx : Finset (Finset Q) := Fl.filter (fun m => ∀ m' ∈ Fl, m ⊆ m' → m = m')
    let S : Finset (Finset Q) := Mx.image (fun m => mᶜ)
    have hS : IsAntichain (· ⊆ ·) (S : Set (Finset (Fin q))) := by
      intro u hu w hw huw hsub
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨m', hm', rfl⟩ := Finset.mem_image.1 hw
      have h1 : m' ⊆ m := compl_le_compl_iff_le.1 hsub
      have h2 : m' = m := (Finset.mem_filter.1 hm').2 m (Finset.mem_filter.1 hm).1 h1
      exact huw (by rw [h2])
    obtain ⟨z, hz1, hz2⟩ := pad S hS ha
    have hzne : ∀ i, (z i).Nonempty := by
      intro i
      rcases hz1 i with h | h
      · obtain ⟨m, hm, hmz⟩ := Finset.mem_image.1 h
        have hmp : proper m := (Finset.mem_filter.1 (Finset.mem_filter.1 hm).1).2.1
        rw [← hmz, Finset.nonempty_iff_ne_empty]
        intro h0
        exact hmp.2 (compl_eq_bot.1 h0)
      · rw [h]; exact Finset.univ_nonempty
    refine ⟨fun i => ⟨z i, hzne i⟩, ?_⟩
    apply Subtype.ext
    ext s
    rw [hAs]
    constructor
    · rintro ⟨hs, hall⟩
      by_contra hsF
      have hsFl : s ∈ Fl := Finset.mem_filter.2 ⟨Finset.mem_univ _, hs, hsF⟩
      obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (Fl.filter (fun m => s ⊆ m))
        Finset.card ⟨s, Finset.mem_filter.2 ⟨hsFl, subset_rfl⟩⟩
      rw [Finset.mem_filter] at hm
      have hmM : m ∈ Mx := by
        refine Finset.mem_filter.2 ⟨hm.1, fun m' hm' hsub => ?_⟩
        exact Finset.eq_of_subset_of_card_le hsub
          (hmax m' (Finset.mem_filter.2 ⟨hm', hm.2.trans hsub⟩))
      obtain ⟨i, hi⟩ := hz2 mᶜ (Finset.mem_image_of_mem _ hmM)
      obtain ⟨c, hc, hcs⟩ := hall i
      change c ∈ z i at hc
      rw [hi, Finset.mem_compl] at hc
      exact hc (hm.2 hcs)
    · intro hsF
      have hs := hF.1 s hsF
      refine ⟨hs, fun i => ?_⟩
      change ∃ c ∈ z i, c ∈ s
      rcases hz1 i with h | h
      · obtain ⟨m, hm, hmz⟩ := Finset.mem_image.1 h
        have hmFl := (Finset.mem_filter.1 (Finset.mem_filter.1 hm).1).2
        have hns : ¬ s ⊆ m := fun hsub => hmFl.2 (hF.2 s hsF m hmFl.1 hsub)
        obtain ⟨c, hcs, hcm⟩ := Finset.not_subset.1 hns
        exact ⟨c, by rw [← hmz]; exact Finset.mem_compl.2 hcm, hcs⟩
      · obtain ⟨c, hc⟩ := hs.1
        exact ⟨c, by rw [h]; exact Finset.mem_univ _, hc⟩
  have hrB : ∀ G : UF, ∃ y : Fin b → L, B y = G := by
    intro G
    have hG := (hmem G.1).1 G.2
    let S : Finset (Finset Q) := G.1.filter (fun m => ∀ m' ∈ G.1, m' ⊆ m → m' = m)
    have hS : IsAntichain (· ⊆ ·) (S : Set (Finset (Fin q))) := by
      intro u hu w hw huw hsub
      exact huw ((Finset.mem_filter.1 hw).2 u (Finset.mem_filter.1 hu).1 hsub)
    obtain ⟨z, hz1, hz2⟩ := pad S hS hb
    have hzne : ∀ i, (z i).Nonempty := by
      intro i
      rcases hz1 i with h | h
      · exact (hG.1 _ (Finset.mem_filter.1 h).1).1
      · rw [h]; exact Finset.univ_nonempty
    refine ⟨fun i => ⟨z i, hzne i⟩, ?_⟩
    apply Subtype.ext
    ext s
    rw [hBs]
    constructor
    · rintro ⟨hs, j, hj⟩
      change z j ⊆ s at hj
      rcases hz1 j with h | h
      · exact hG.2 _ (Finset.mem_filter.1 h).1 s hs hj
      · rw [h] at hj
        exact absurd (Finset.univ_subset_iff.1 hj) hs.2
    · intro hsG
      refine ⟨hG.1 s hsG, ?_⟩
      obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image (G.1.filter (fun m => m ⊆ s))
        Finset.card ⟨s, Finset.mem_filter.2 ⟨hsG, subset_rfl⟩⟩
      rw [Finset.mem_filter] at hm
      have hmS : m ∈ S := by
        refine Finset.mem_filter.2 ⟨hm.1, fun m' hm' hsub => ?_⟩
        exact Finset.eq_of_subset_of_card_le hsub
          (hmin m' (Finset.mem_filter.2 ⟨hm', hsub.trans hm.2⟩))
      obtain ⟨j, hj⟩ := hz2 m hmS
      refine ⟨j, ?_⟩
      change z j ⊆ s
      rw [hj]; exact hm.2
  choose xr hxr using hrA
  choose yr hyr using hrB

  have heU : (∅ : Finset (Finset Q)) ∈ UF := by
    rw [hmem]; simp
  have htU : Finset.univ.filter proper ∈ UF := by
    rw [hmem]
    exact ⟨fun s hs => (Finset.mem_filter.1 hs).2,
      fun s _ t ht _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩⟩
  let e : UF := ⟨∅, heU⟩
  let t : UF := ⟨Finset.univ.filter proper, htU⟩
  have he : ∀ F : UF, e ≤ F := fun F => by
    change (∅ : Finset (Finset Q)) ⊆ F.1
    exact Finset.empty_subset _
  have ht : ∀ F : UF, F ≤ t := fun F => by
    change F.1 ⊆ Finset.univ.filter proper
    intro s hs
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ((hmem F.1).1 F.2).1 s hs⟩
  have hne : e ≠ t := by
    intro h
    have h' : (∅ : Finset (Finset Q)) = Finset.univ.filter proper := congrArg Subtype.val h
    have hp : proper {(⟨0, by omega⟩ : Fin q)} := by
      refine ⟨Finset.singleton_nonempty _, fun h0 => ?_⟩
      have hc := congrArg Finset.card h0
      rw [Finset.card_singleton, Finset.card_univ] at hc
      change 1 = Fintype.card (Fin q) at hc
      rw [Fintype.card_fin] at hc
      omega
    have : {(⟨0, by omega⟩ : Fin q)} ∈ Finset.univ.filter proper :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩
    rw [← h'] at this
    exact Finset.notMem_empty _ this
  obtain ⟨W, hW⟩ := base_inverse e t he ht hne
  let R := Fin n → {F : UF // F ≠ e}
  let C := Fin n → {G : UF // G ≠ t}
  have hcardR : Fintype.card R = (U - 1) ^ n := by
    simp only [R, Fintype.card_fun, Fintype.card_fin]
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_coe, hUF]
  let T : Matrix R C ℝ := fun r c => ∏ v, (if (r v).1 ≤ (c v).1 then (0:ℝ) else 1)
  let S : Matrix C R ℝ := fun c r => ∏ v, W (c v) (r v)
  have hTS : T * S = 1 := by
    ext r r'
    refine (Matrix.mul_apply).trans ?_
    simp only [T, S, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun v (g : {G : UF // G ≠ t}) =>
      (if (r v).1 ≤ g.1 then (0:ℝ) else 1) * W g (r' v))]
    simp only [hW]
    rw [Matrix.one_apply]
    by_cases h : r = r'
    · subst h; simp
    · rw [if_neg h]
      obtain ⟨v, hv⟩ := Function.ne_iff.1 h
      exact Finset.prod_eq_zero (Finset.mem_univ v) (if_neg hv)

  have hlow : ∀ k, parts k → count ≤ k := by
    rintro k ⟨left, right, yes, huniq, hcol⟩
    have key : ∀ (c : Bool) (x : X) (y : Y),
        ∑ i : {i : Fin k // yes i = c}, (if left i.1 x then (1:ℝ) else 0) * (if right i.1 y then 1 else 0)
          = if (good x y ↔ c = true) then 1 else 0 := by
      intro c x y
      obtain ⟨i0, hi0, hu⟩ := huniq x y
      have hy := hcol i0 x y hi0.1 hi0.2
      have hz : ∀ i, i ≠ i0 → (if left i x then (1:ℝ) else 0) * (if right i y then 1 else 0) = 0 := by
        intro i hi
        by_cases h1 : left i x
        · by_cases h2 : right i y
          · exact absurd (hu i ⟨h1, h2⟩) hi
          · rw [if_neg h2, mul_zero]
        · rw [if_neg h1, zero_mul]
      by_cases hc : yes i0 = c
      · have : (good x y ↔ c = true) := by rw [← hc]; exact hy.symm
        rw [if_pos this, Finset.sum_eq_single ⟨i0, hc⟩]
        · simp [hi0.1, hi0.2]
        · intro i _ hi
          exact hz i.1 (fun h => hi (Subtype.ext h))
        · simp
      · have : ¬ (good x y ↔ c = true) := by
          intro h
          apply hc
          have h2 : (yes i0 = true ↔ c = true) := hy.trans h
          exact Bool.eq_iff_iff.2 h2
        rw [if_neg this]
        refine Finset.sum_eq_zero (fun i _ => hz i.1 (fun h => hc ?_))
        rw [← h]; exact i.2
    have hT : ∀ (r : R) (c : C), T r c =
        if good (fun v => xr (r v).1) (fun v => yr (c v).1) then 1 else 0 := by
      intro r c
      have hg := hgood (fun v => xr (r v).1) (fun v => yr (c v).1)
      simp only [hxr, hyr] at hg
      by_cases h : good (fun v => xr (r v).1) (fun v => yr (c v).1)
      · rw [if_pos h]
        exact Finset.prod_eq_one (fun v _ => if_neg (hg.1 h v))
      · rw [if_neg h]
        rw [hg] at h
        push Not at h
        obtain ⟨v, hv⟩ := h
        exact Finset.prod_eq_zero (Finset.mem_univ v) (if_pos hv)
    have h1 : Fintype.card R ≤ Fintype.card {i : Fin k // yes i = true} := by
      refine card_le_of_factor
        (fun (r : R) (i : {i : Fin k // yes i = true}) =>
          if left i.1 (fun v => xr (r v).1) then (1:ℝ) else 0)
        (fun (i : {i : Fin k // yes i = true}) (c : C) =>
          if right i.1 (fun v => yr (c v).1) then (1:ℝ) else 0) S ?_
      rw [← hTS]
      congr 1
      ext r c
      refine (Matrix.mul_apply).trans ?_
      rw [key true, hT]
      simp
    have h0 : Fintype.card (Option R) ≤ Fintype.card {i : Fin k // yes i = false} := by
      let xo : Option R → X := fun r => match r with
        | none => fun _ => xr e
        | some r => fun v => xr (r v).1
      let yo : Option C → Y := fun c => match c with
        | none => fun _ => yr t
        | some c => fun v => yr (c v).1
      let Z : Matrix (Option R) (Option C) ℝ := fun r c => match r, c with
        | some r, some c => 1 - T r c
        | _, _ => 1
      let Si : Matrix (Option C) (Option R) ℝ := fun c r => match c, r with
        | none, none => 1 - ∑ c, ∑ r, S c r
        | none, some r => ∑ c, S c r
        | some c, none => ∑ r, S c r
        | some c, some r => - S c r
      have hTSa : ∀ r r', ∑ c, T r c * S c r' = if r = r' then 1 else 0 := by
        intro r r'
        have := congrFun (congrFun hTS r) r'
        exact (Matrix.mul_apply.symm.trans this).trans Matrix.one_apply
      have hZS : Z * Si = 1 := by
        ext r r'
        rw [Matrix.mul_apply, Fintype.sum_option, Matrix.one_apply]
        cases r with
        | none =>
          cases r' with
          | none => simp [Z, Si]
          | some r' => simp [Z, Si]
        | some r =>
          cases r' with
          | none =>
            simp only [Z, Si, if_neg (Option.some_ne_none r), one_mul, sub_mul]
            rw [Finset.sum_sub_distrib]
            have : ∑ c, T r c * ∑ r', S c r' = 1 := by
              simp only [Finset.mul_sum]
              rw [Finset.sum_comm]
              simp [hTSa]
            rw [this]; ring
          | some r' =>
            simp only [Z, Si, one_mul, sub_mul, mul_neg, Option.some.injEq]
            rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib, hTSa]
            ring
      have hZ : ∀ (r : Option R) (c : Option C), Z r c = if good (xo r) (yo c) then 0 else 1 := by
        intro r c
        have hbot : ∀ (c : Option C), ¬ good (xo none) (yo c) := by
          intro c h
          have := (hgood _ _).1 h ⟨0, hn⟩
          apply this
          simp only [xo, hxr]
          exact Finset.empty_subset _
        have htop : ∀ (r : Option R), ¬ good (xo r) (yo none) := by
          intro r h
          have := (hgood _ _).1 h ⟨0, hn⟩
          apply this
          simp only [yo, hyr]
          exact ht _
        cases r with
        | none => exact (if_neg (hbot c)).symm
        | some r =>
          cases c with
          | none =>
            by_cases h : good (xo (some r)) (yo none)
            · exact absurd h (htop (some r))
            · simp [h, Z]
          | some c =>
            simp only [Z, xo, yo, hT]
            split_ifs <;> simp
      refine card_le_of_factor
        (fun (r : Option R) (i : {i : Fin k // yes i = false}) =>
          if left i.1 (xo r) then (1:ℝ) else 0)
        (fun (i : {i : Fin k // yes i = false}) (c : Option C) =>
          if right i.1 (yo c) then (1:ℝ) else 0) Si ?_
      rw [← hZS]
      congr 1
      ext r c
      refine (Matrix.mul_apply).trans ?_
      rw [key false, hZ]
      by_cases h : good (xo r) (yo c) <;> simp [h]
    have hsum : Fintype.card {i : Fin k // yes i = true} + Fintype.card {i : Fin k // yes i = false} = k := by
      have h2 : Fintype.card {i : Fin k // yes i = false} = Fintype.card {i : Fin k // ¬ yes i = true} :=
        Fintype.card_congr (Equiv.subtypeEquivRight (fun i => by simp))
      rw [h2, Fintype.card_subtype_compl, Fintype.card_fin]
      have := Fintype.card_subtype_le (fun i : Fin k => yes i = true)
      rw [Fintype.card_fin] at this
      omega
    rw [Fintype.card_option] at h0
    change 2 * (U - 1) ^ n + 1 ≤ k
    omega

  let alive := fun x : X => ∀ v, A (x v) ≠ e
  let ans := fun (r : R) (y : Y) => decide (∀ v, ¬ (r v).1.1 ⊆ (B (y v)).1)
  have hans : ∀ (x : X) (y : Y) (r : R), (∀ v, (r v).1 = A (x v)) → (ans r y = true ↔ good x y) := by
    intro x y r hr
    simp only [ans, decide_eq_true_eq, hgood, hr]
  have hdead : ∀ (x : X) (y : Y), ¬ alive x → ¬ good x y := by
    intro x y h hg
    simp only [alive, not_forall, not_not] at h
    obtain ⟨v, hv⟩ := h
    apply (hgood x y).1 hg v
    rw [hv]
    exact Finset.empty_subset _
  have hup : ∀ k, count ≤ k → parts k := by
    intro k hk
    have hcI : Fintype.card (Option (R × Bool)) ≤ Fintype.card (Fin k) := by
      rw [Fintype.card_option, Fintype.card_prod, hcardR, Fintype.card_bool, Fintype.card_fin]
      change 2 * (U - 1) ^ n + 1 ≤ k at hk
      omega
    obtain ⟨em⟩ := Function.Embedding.nonempty_of_card_le hcI
    let lI : Option (R × Bool) → X → Prop := fun i x => match i with
      | none => ¬ alive x
      | some p => ∀ v, (p.1 v).1 = A (x v)
    let rI : Option (R × Bool) → Y → Prop := fun i y => match i with
      | none => True
      | some p => ans p.1 y = p.2
    let yI : Option (R × Bool) → Bool := fun i => match i with
      | none => false
      | some p => p.2
    have huI : ∀ x y, ∃! i, lI i x ∧ rI i y := by
      intro x y
      by_cases h : alive x
      · let r : R := fun v => ⟨A (x v), h v⟩
        refine ⟨some (r, ans r y), ⟨fun v => rfl, rfl⟩, ?_⟩
        rintro (_ | ⟨r', c⟩) ⟨h1, h2⟩
        · exact absurd h h1
        · have hr : r' = r := funext (fun v => Subtype.ext (h1 v))
          rw [hr] at h2 ⊢
          change ans r y = c at h2
          rw [h2]
      · refine ⟨none, ⟨h, trivial⟩, ?_⟩
        rintro (_ | ⟨r', c⟩) ⟨h1, _⟩
        · rfl
        · refine absurd (fun v => ?_) h
          rw [← h1 v]
          exact (r' v).2
    have hcI' : ∀ i x y, lI i x → rI i y → (yI i = true ↔ good x y) := by
      rintro (_ | ⟨r, c⟩) x y h1 h2
      · exact ⟨fun h => Bool.noConfusion h, fun h => absurd h (hdead x y h1)⟩
      · change ans r y = c at h2
        change c = true ↔ good x y
        rw [← h2]
        exact hans x y r h1
    refine ⟨fun j x => ∃ i, em i = j ∧ lI i x, fun j y => ∃ i, em i = j ∧ rI i y,
      fun j => decide (∃ i, em i = j ∧ yI i = true), ?_, ?_⟩
    · intro x y
      obtain ⟨i, hi, hu⟩ := huI x y
      refine ⟨em i, ⟨⟨i, rfl, hi.1⟩, ⟨i, rfl, hi.2⟩⟩, ?_⟩
      rintro j ⟨⟨i1, h1, h1'⟩, ⟨i2, h2, h2'⟩⟩
      have h12 : i1 = i2 := em.injective (h1.trans h2.symm)
      subst h12
      rw [← h1, hu i1 ⟨h1', h2'⟩]
    · rintro j x y ⟨i1, h1, h1'⟩ ⟨i2, h2, h2'⟩
      have h12 : i1 = i2 := em.injective (h1.trans h2.symm)
      subst h12
      rw [decide_eq_true_eq, ← hcI' i1 x y h1' h2']
      constructor
      · rintro ⟨i, hi, hy⟩
        rw [em.injective (hi.trans h1.symm)] at hy
        exact hy
      · intro hy
        exact ⟨i1, h1, hy⟩
  have hproto : ∀ h, protocol h ↔
      ∃ (alice : Nat → Bool) (sendA : Nat → X → Bool) (sendB : Nat → Y → Bool)
        (label : Nat → Bool), ∀ x y,
          (label ((fun v : Nat => 2*v+1 +
            (if alice v = true then sendA v x else sendB v y).toNat)^[h] 0) = true ↔ good x y) := by
    intro h
    have hf : ∀ (alice : Nat → Bool) (sendA : Nat → X → Bool) (sendB : Nat → Y → Bool) (x : X) (y : Y),
        (fun v : Nat => 2*v + 1 +
          (@ite ℕ ((if alice v = true then sendA v x else sendB v y) = true) (Classical.propDecidable _) 1 0)) =
        (fun v : Nat => 2*v+1 + (if alice v = true then sendA v x else sendB v y).toNat) := by
      intro alice sendA sendB x y
      funext v
      have key : ∀ (c : Bool) (d : Decidable (c = true)), @ite ℕ (c = true) d 1 0 = c.toNat := by
        intro c d
        cases c
        · rw [if_neg Bool.false_ne_true]; rfl
        · rw [if_pos rfl]; rfl
      rw [key]
    constructor
    · rintro ⟨alice, sendA, sendB, label, hp⟩
      refine ⟨alice, sendA, sendB, label, fun x y => ?_⟩
      rw [← hf alice sendA sendB x y]
      convert hp x y
    · rintro ⟨alice, sendA, sendB, label, hp⟩
      refine ⟨alice, sendA, sendB, label, fun x y => ?_⟩
      have := hp x y
      rw [← hf alice sendA sendB x y] at this
      convert this
  refine ⟨fun k => ⟨hlow k, hup k⟩, fun h => (hproto h).trans ⟨?_, ?_⟩⟩
  · rintro ⟨alice, sendA, sendB, label, hp⟩
    apply hlow
    let child := fun (x : X) (y : Y) (v : Nat) => 2*v + 1 +
          (if alice v = true then sendA v x else sendB v y).toNat
    have hstep : ∀ x y v, child x y v = 2*v+1 ∨ child x y v = 2*v+2 := by
      intro x y v
      simp only [child]
      cases (if alice v = true then sendA v x else sendB v y) <;> simp
    have hrange : ∀ x y d, 2^d ≤ (child x y)^[d] 0 + 1 ∧ (child x y)^[d] 0 + 1 < 2^(d+1) := by
      intro x y d
      induction d with
      | zero => simp
      | succ d ih =>
        rw [Function.iterate_succ_apply']
        have e1 : 2^(d+1) = 2 * 2^d := by rw [pow_succ]; ring
        have e2 : 2^(d+1+1) = 2 * 2^(d+1) := by rw [pow_succ]; ring
        rcases hstep x y ((child x y)^[d] 0) with h' | h' <;> rw [h'] <;> omega
    have hrect : ∀ d w, ∃ (P : X → Prop) (Q' : Y → Prop), ∀ x y,
        (child x y)^[d] 0 = w ↔ P x ∧ Q' y := by
      intro d
      induction d with
      | zero =>
        intro w
        exact ⟨fun _ => 0 = w, fun _ => True, fun x y => by simp⟩
      | succ d ih =>
        intro w
        obtain ⟨P, Q', hPQ⟩ := ih ((w-1)/2)
        let u := (w-1)/2
        have hiff : ∀ x y, (child x y)^[d+1] 0 = w ↔
            (child x y)^[d] 0 = u ∧ child x y u = w := by
          intro x y
          rw [Function.iterate_succ_apply']
          constructor
          · intro h'
            have : (child x y)^[d] 0 = u := by
              rcases hstep x y ((child x y)^[d] 0) with h'' | h'' <;> omega
            exact ⟨this, this ▸ h'⟩
          · rintro ⟨h1, h2⟩
            rw [h1]; exact h2
        by_cases hal : alice u = true
        · refine ⟨fun x => P x ∧ 2*u+1 + (sendA u x).toNat = w, Q', fun x y => ?_⟩
          have hc : child x y u = 2*u+1 + (sendA u x).toNat := by
            simp only [child, if_pos hal]
          rw [hiff, hPQ, hc]
          exact ⟨fun h' => ⟨⟨h'.1.1, h'.2⟩, h'.1.2⟩, fun h' => ⟨⟨h'.1.1, h'.2⟩, h'.1.2⟩⟩
        · refine ⟨P, fun y => Q' y ∧ 2*u+1 + (sendB u y).toNat = w, fun x y => ?_⟩
          have hc : child x y u = 2*u+1 + (sendB u y).toNat := by
            simp only [child, if_neg hal]
          rw [hiff, hPQ, hc]
          exact and_assoc
    choose P Q' hPQ using hrect
    refine ⟨fun i x => P h (2^h - 1 + i.1) x, fun i y => Q' h (2^h - 1 + i.1) y,
      fun i => label (2^h - 1 + i.1), ?_, ?_⟩
    · intro x y
      have hr := hrange x y h
      have e1 : 2^(h+1) = 2 * 2^h := by rw [pow_succ]; ring
      refine ⟨⟨(child x y)^[h] 0 + 1 - 2^h, by omega⟩, (hPQ _ _ x y).1 ?_, ?_⟩
      · change (child x y)^[h] 0 = 2^h - 1 + ((child x y)^[h] 0 + 1 - 2^h)
        omega
      · intro j hj
        have := (hPQ _ _ x y).2 hj
        apply Fin.ext
        change j.1 = (child x y)^[h] 0 + 1 - 2^h
        have : 0 < 2^h := by positivity
        omega
    · intro i x y h1 h2
      have := (hPQ _ _ x y).2 ⟨h1, h2⟩
      change label (2^h - 1 + i.1) = true ↔ good x y
      rw [← this]
      exact hp x y
  · intro hk
    change 2 * (U - 1) ^ n + 1 ≤ 2^h at hk
    rw [← hcardR] at hk
    have hRpos : 0 < Fintype.card R := by
      have : Nonempty {F : UF // F ≠ e} := ⟨⟨t, hne.symm⟩⟩
      have : Nonempty R := ⟨fun _ => Classical.choice this⟩
      exact Fintype.card_pos
    obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := by
      refine ⟨h - 1, ?_⟩
      rcases h with _ | h
      · simp only [pow_zero] at hk; omega
      · omega
    have hm : Fintype.card R < 2^m := by
      rw [pow_succ] at hk; omega
    let en := Fintype.equivFin R
    let code : X → ℕ := fun x =>
      if hx : alive x then (en (fun v => ⟨A (x v), hx v⟩)).1 else Fintype.card R
    have hcode : ∀ x, code x < 2^m := by
      intro x
      simp only [code]
      split_ifs with hx
      · exact lt_trans (en _).2 hm
      · exact hm
    refine ⟨fun v => decide (Nat.log2 (v+1) < m),
      fun v x => Nat.testBit (code x) (m - 1 - Nat.log2 (v+1)),
      fun v y => if hv : v + 1 - 2^m < Fintype.card R then ans (en.symm ⟨_, hv⟩) y else false,
      fun w => decide (w % 2 = 0), fun x y => ?_⟩
    let child : ℕ → ℕ := fun v => 2*v+1 +
      (if decide (Nat.log2 (v+1) < m) = true then Nat.testBit (code x) (m - 1 - Nat.log2 (v+1))
        else (if hv : v + 1 - 2^m < Fintype.card R then ans (en.symm ⟨_, hv⟩) y else false)).toNat
    change decide (child^[m+1] 0 % 2 = 0) = true ↔ good x y
    have hpath : ∀ d, d ≤ m → child^[d] 0 + 1 = 2^d + code x / 2^(m-d) := by
      intro d
      induction d with
      | zero =>
        intro _
        simp [Nat.div_eq_of_lt (hcode x)]
      | succ d ih =>
        intro hd
        have hi := ih (by omega)
        have hlt : code x / 2^(m-d) < 2^d := by
          rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add,
            show d + (m - d) = m by omega]
          exact hcode x
        have hlog : Nat.log2 (child^[d] 0 + 1) = d := by
          rw [Nat.log2_eq_log_two]
          have h1 : 2^d ≤ child^[d] 0 + 1 := by rw [hi]; exact Nat.le_add_right _ _
          have h2 : child^[d] 0 + 1 < 2^(d+1) := by rw [hi, pow_succ]; omega
          exact Nat.log_eq_of_pow_le_of_lt_pow h1 h2
        rw [Function.iterate_succ_apply']
        have hc : child (child^[d] 0) = 2 * child^[d] 0 + 1 +
            (Nat.testBit (code x) (m - 1 - d)).toNat := by
          have hal : decide (Nat.log2 (child^[d] 0 + 1) < m) = true := by
            rw [hlog]; exact decide_eq_true (by omega)
          change 2 * child^[d] 0 + 1 + (if decide (Nat.log2 (child^[d] 0 + 1) < m) = true then
              Nat.testBit (code x) (m - 1 - Nat.log2 (child^[d] 0 + 1))
            else (if hv : child^[d] 0 + 1 - 2^m < Fintype.card R then
              ans (en.symm ⟨_, hv⟩) y else false)).toNat = _
          rw [if_pos hal, hlog]
        have hbit : (Nat.testBit (code x) (m - 1 - d)).toNat
            = code x / 2^(m-(d+1)) % 2 := by
          rw [show m - (d+1) = m - 1 - d by omega, Nat.testBit_eq_decide_div_mod_eq]
          rcases Nat.mod_two_eq_zero_or_one (code x / 2^(m-1-d)) with h' | h' <;> simp [h']
        have hdiv : code x / 2^(m-d) = code x / 2^(m-(d+1)) / 2 := by
          rw [Nat.div_div_eq_div_mul, ← pow_succ, show m - (d+1) + 1 = m - d by omega]
        rw [hc, hbit]
        have e1 : 2^(d+1) = 2 * 2^d := by rw [pow_succ]; ring
        omega
    have hlast := hpath m le_rfl
    rw [Nat.sub_self, pow_zero, Nat.div_one] at hlast
    have hlog : Nat.log2 (child^[m] 0 + 1) = m := by
      rw [Nat.log2_eq_log_two]
      have h1 : 2^m ≤ child^[m] 0 + 1 := by rw [hlast]; exact Nat.le_add_right _ _
      have h2 : child^[m] 0 + 1 < 2^(m+1) := by
        have := hcode x
        rw [hlast, pow_succ]; omega
      exact Nat.log_eq_of_pow_le_of_lt_pow h1 h2
    have hidx : child^[m] 0 + 1 - 2^m = code x := by omega
    let bob : Bool := if hv : code x < Fintype.card R then ans (en.symm ⟨_, hv⟩) y else false
    have hfin : child (child^[m] 0) = 2 * child^[m] 0 + 1 + bob.toNat := by
      have hal : ¬ decide (Nat.log2 (child^[m] 0 + 1) < m) = true := by
        rw [hlog, decide_eq_true_eq]; exact lt_irrefl _
      have hs : (if hv : child^[m] 0 + 1 - 2^m < Fintype.card R then ans (en.symm ⟨_, hv⟩) y else false)
          = bob := by
        simp only [bob, hidx]
      change 2 * child^[m] 0 + 1 + (if decide (Nat.log2 (child^[m] 0 + 1) < m) = true then
          Nat.testBit (code x) (m - 1 - Nat.log2 (child^[m] 0 + 1))
        else (if hv : child^[m] 0 + 1 - 2^m < Fintype.card R then
          ans (en.symm ⟨_, hv⟩) y else false)).toNat = _
      rw [if_neg hal, hs]
    rw [Function.iterate_succ_apply', hfin, decide_eq_true_eq]
    have hbob : bob = true ↔ good x y := by
      by_cases hx : alive x
      · have hcx : code x = (en (fun v => ⟨A (x v), hx v⟩)).1 := by simp only [code, dif_pos hx]
        have hlt : code x < Fintype.card R := by rw [hcx]; exact (en _).2
        have : en.symm ⟨code x, hlt⟩ = (fun v => ⟨A (x v), hx v⟩) := by
          rw [Equiv.symm_apply_eq]; exact Fin.ext hcx
        simp only [bob, dif_pos hlt, this]
        exact hans x y _ (fun v => rfl)
      · have : ¬ code x < Fintype.card R := by simp only [code, dif_neg hx]; exact lt_irrefl _
        simp only [bob, dif_neg this]
        exact ⟨fun h' => Bool.noConfusion h', fun h' => absurd h' (hdead x y hx)⟩
    rw [← hbob]
    cases bob
    · simp only [Bool.toNat_false, Bool.false_eq_true, iff_false]; omega
    · simp only [Bool.toNat_true, iff_true]; omega
