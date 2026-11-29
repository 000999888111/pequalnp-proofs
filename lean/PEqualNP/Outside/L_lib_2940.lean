import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_lib_2940_aux

open scoped BigOperators Classical

private lemma fin3_perm_of_distinct (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ π : Equiv.Perm (Fin 3), π 0 = a ∧ π 1 = b ∧ π 2 = c := by
  let f : Fin 3 → Fin 3 := fun t => if t = 0 then a else if t = 1 then b else c
  have hfinj : Function.Injective f := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp [f] at h ⊢
    · exact absurd h hab
    · exact absurd h hac
    · exact absurd h.symm hab
    · exact absurd h hbc
    · exact absurd h.symm hac
    · exact absurd h.symm hbc
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), ?_, ?_, ?_⟩ <;>
    simp [f]

private lemma fin3_eq_of_ne_two (a b c d : Fin 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hdb : d ≠ b) (hdc : d ≠ c) : d = a := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all

-- Single-swap bijection existence for dense bipartite relations (2*K <= m)
private lemma matching_of_high_deg {m K : ℕ} (h2K : 2 * K ≤ m) (R : Fin m → Fin m → Prop)
    (hL : ∀ i : Fin m, (Finset.univ.filter (fun j => ¬ R i j)).card ≤ K)
    (hR : ∀ j : Fin m, (Finset.univ.filter (fun i => ¬ R i j)).card ≤ K) :
    ∃ e : Fin m ≃ Fin m, ∀ i : Fin m, R i (e i) := by
  have hstep : ∀ t : ℕ, t ≤ m →
      ∃ (S : Finset (Fin m)) (f : Fin m → Fin m),
        S.card = t ∧ Set.InjOn f (S : Set _) ∧ ∀ i ∈ S, R i (f i) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨∅, id, rfl, by intro x hx; exact absurd hx (Finset.notMem_empty _),
        by intro x hx; exact absurd hx (Finset.notMem_empty _)⟩
    | succ t ih =>
      intro htm
      rcases ih (by omega) with ⟨S, f, hSc, hf_inj, hf_R⟩
      have hu_ex : ∃ u : Fin m, u ∉ S := by
        by_contra hall
        push Not at hall
        have hSu : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
        rw [hSu, Finset.card_univ, Fintype.card_fin] at hSc
        omega
      rcases hu_ex with ⟨u, huS⟩
      have hImgc : (S.image f).card = t := by
        rw [Finset.card_image_of_injOn hf_inj, hSc]
      have hv_ex : ∃ v : Fin m, v ∉ S.image f := by
        by_contra hall
        push Not at hall
        have hIu : S.image f = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
        rw [hIu, Finset.card_univ, Fintype.card_fin] at hImgc
        omega
      rcases hv_ex with ⟨v, hvImg⟩
      by_cases hdir : ∃ j : Fin m, j ∉ S.image f ∧ R u j
      · rcases hdir with ⟨j, hjImg, huj⟩
        let f' : Fin m → Fin m := fun i => if i = u then j else f i
        refine ⟨insert u S, f', ?_, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem huS, hSc]
        · intro a ha b hb heq
          have ha' := Finset.mem_insert.mp (Finset.mem_coe.mp ha)
          have hb' := Finset.mem_insert.mp (Finset.mem_coe.mp hb)
          dsimp only [f'] at heq
          rcases ha' with ha_eq | haS <;> rcases hb' with hb_eq | hbS
          · exact ha_eq.trans hb_eq.symm
          · have hnb : b ≠ u := fun h => huS (h ▸ hbS)
            rw [if_pos ha_eq, if_neg hnb] at heq
            exact absurd (heq ▸ Finset.mem_image_of_mem f hbS) hjImg
          · have hna : a ≠ u := fun h => huS (h ▸ haS)
            rw [if_neg hna, if_pos hb_eq] at heq
            exact absurd (heq.symm ▸ Finset.mem_image_of_mem f haS) hjImg
          · have hna : a ≠ u := fun h => huS (h ▸ haS)
            have hnb : b ≠ u := fun h => huS (h ▸ hbS)
            rw [if_neg hna, if_neg hnb] at heq
            exact hf_inj haS hbS heq
        · intro i hi
          dsimp only [f']
          rcases Finset.mem_insert.mp hi with rfl | hiS
          · rw [if_pos rfl]; exact huj
          · have hni : i ≠ u := fun h => huS (h ▸ hiS)
            rw [if_neg hni]; exact hf_R i hiS
      · push Not at hdir
        have hnuv : ¬ R u v := hdir v hvImg
        let Nu : Finset (Fin m) := Finset.univ.filter (fun j => R u j)
        let Nbu : Finset (Fin m) := Finset.univ.filter (fun j => ¬ R u j)
        have hNu_card : m ≤ Nu.card + K := by
          have hd : Disjoint Nu Nbu := by
            rw [Finset.disjoint_left]; intro j h1 h2
            exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
          have hu : Nu ∪ Nbu = Finset.univ := by
            ext j; simp only [Nu, Nbu, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            exact em _
          have htot : Nu.card + Nbu.card = m := by
            rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
          have hle := hL u
          change Nbu.card ≤ K at hle
          omega
        let Sgood : Finset (Fin m) := S.filter (fun i => R u (f i))
        have hSgood_img : Sgood.image f = Nu := by
          ext j
          simp only [Sgood, Nu, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, ⟨_, hru⟩, rfl⟩; exact hru
          · intro hru
            have hjmem : j ∈ S.image f := by
              by_contra hnot; exact hdir j hnot hru
            rcases Finset.mem_image.mp hjmem with ⟨i, hiS, rfl⟩
            exact ⟨i, ⟨hiS, hru⟩, rfl⟩
        have hSgood_card : Sgood.card = Nu.card := by
          rw [← hSgood_img, Finset.card_image_of_injOn (hf_inj.mono (Finset.filter_subset _ S))]
        let BadV : Finset (Fin m) := Finset.univ.filter (fun i => ¬ R i v)
        have huBad : u ∈ BadV := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnuv⟩
        have hBadV_le : BadV.card ≤ K := hR v
        have hInter_sub : Sgood ∩ BadV ⊆ BadV.erase u := by
          intro i hi
          rcases Finset.mem_inter.mp hi with ⟨hSg, hBv⟩
          have hiS : i ∈ S := (Finset.mem_filter.mp hSg).1
          exact Finset.mem_erase.mpr ⟨fun heq => huS (heq ▸ hiS), hBv⟩
        have hInter_le : (Sgood ∩ BadV).card + 1 ≤ K := by
          have hc1 := Finset.card_le_card hInter_sub
          have hc2 : (BadV.erase u).card + 1 = BadV.card := Finset.card_erase_add_one huBad
          omega
        have hDiff_pos : 0 < (Sgood \ BadV).card := by
          have hs : (Sgood \ BadV).card + (Sgood ∩ BadV).card = Sgood.card := by
            rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter Sgood BadV),
              Finset.sdiff_union_inter]
          omega
        rcases Finset.card_pos.mp hDiff_pos with ⟨i0, hi0⟩
        rcases Finset.mem_sdiff.mp hi0 with ⟨hi0_Sg, hi0_nBv⟩
        rcases Finset.mem_filter.mp hi0_Sg with ⟨hi0_S, hR_u_fi0⟩
        have hR_i0_v : R i0 v := by
          by_contra hnot
          exact hi0_nBv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
        have hi0_ne_u : i0 ≠ u := fun h => huS (h ▸ hi0_S)
        let f' : Fin m → Fin m := fun i => if i = u then f i0 else if i = i0 then v else f i
        refine ⟨insert u S, f', ?_, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem huS, hSc]
        · intro a ha b hb heq
          have ha' := Finset.mem_insert.mp (Finset.mem_coe.mp ha)
          have hb' := Finset.mem_insert.mp (Finset.mem_coe.mp hb)
          dsimp only [f'] at heq
          rcases ha' with ha_eq | haS <;> rcases hb' with hb_eq | hbS
          · exact ha_eq.trans hb_eq.symm
          · have hnb : b ≠ u := fun h => huS (h ▸ hbS)
            rw [if_pos ha_eq, if_neg hnb] at heq
            by_cases hbi0 : b = i0
            · rw [if_pos hbi0] at heq
              exact absurd (heq ▸ Finset.mem_image_of_mem f hi0_S) hvImg
            · rw [if_neg hbi0] at heq
              exact absurd (hf_inj hi0_S hbS heq) (Ne.symm hbi0)
          · have hna : a ≠ u := fun h => huS (h ▸ haS)
            rw [if_neg hna, if_pos hb_eq] at heq
            by_cases hai0 : a = i0
            · rw [if_pos hai0] at heq
              exact absurd (heq.symm ▸ Finset.mem_image_of_mem f hi0_S) hvImg
            · rw [if_neg hai0] at heq
              exact absurd (hf_inj haS hi0_S heq) hai0
          · have hna : a ≠ u := fun h => huS (h ▸ haS)
            have hnb : b ≠ u := fun h => huS (h ▸ hbS)
            rw [if_neg hna, if_neg hnb] at heq
            by_cases hai0 : a = i0 <;> by_cases hbi0 : b = i0
            · exact hai0.trans hbi0.symm
            · rw [if_pos hai0, if_neg hbi0] at heq
              exact absurd (heq.symm ▸ Finset.mem_image_of_mem f hbS) hvImg
            · rw [if_neg hai0, if_pos hbi0] at heq
              exact absurd (heq ▸ Finset.mem_image_of_mem f haS) hvImg
            · rw [if_neg hai0, if_neg hbi0] at heq
              exact hf_inj haS hbS heq
        · intro i hi
          dsimp only [f']
          rcases Finset.mem_insert.mp hi with rfl | hiS
          · rw [if_pos rfl]; exact hR_u_fi0
          · have hni : i ≠ u := fun h => huS (h ▸ hiS)
            rw [if_neg hni]
            by_cases hii0 : i = i0
            · rw [if_pos hii0, hii0]; exact hR_i0_v
            · rw [if_neg hii0]; exact hf_R i hiS
  rcases hstep m le_rfl with ⟨S, f, hSc, hf_inj, hf_R⟩
  have hSu : S = Finset.univ := Finset.eq_univ_of_card S (by rwa [Fintype.card_fin])
  have hfinj : Function.Injective f := fun a b h =>
    hf_inj (by rw [hSu]; exact Finset.mem_univ a) (by rw [hSu]; exact Finset.mem_univ b) h
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), ?_⟩
  intro i
  exact hf_R i (by rw [hSu]; exact Finset.mem_univ i)

private lemma main_core (m D : ℕ) (hm : 2 ≤ m) (h8D : 8 * D ≤ m)
    (S : SimpleGraph (Fin (3 * m))) (Q : Finset (Fin (3 * m) → Fin 3))
    (hdeg : ∀ v, (Finset.univ.filter (fun w => S.Adj v w)).card ≤ D) :
    let n := 3 * m
    let V := Fin n
    let Word := V → Fin 3
    let step := fun (x y : V) =>
      y.val = (x.val + 1) % n ∨ y.val = (x.val + 2) % n
    let adj := fun (s : Equiv.Perm V) (x y : V) =>
      step (s x) (s y) ∨ step (s y) (s x)
    ((∀ s : Equiv.Perm V, (∀ x y, adj s x y → ¬ S.Adj x y) →
        ∃ c : Word, (∀ x y, adj s x y → c x ≠ c y) ∧
          ∃ mask ∈ Q, ∀ v, c v ≠ mask v) ↔
      (∀ c : Word, (∀ j, (Finset.univ.filter (fun v => c v = j)).card = m) →
        ∃ (p : Equiv.Perm (Fin 3)) (mask : Word), mask ∈ Q ∧ ∀ v, p (c v) ≠ mask v)) := by
  let n := 3 * m
  let V := Fin n
  let Word := V → Fin 3
  let step : V → V → Prop := fun x y => y.val = (x.val + 1) % n ∨ y.val = (x.val + 2) % n
  let adj : Equiv.Perm V → V → V → Prop := fun s x y => step (s x) (s y) ∨ step (s y) (s x)
  constructor
  · -- (→): From S-avoiding relabelings to every balanced coloring
    intro hrel c hbal
    -- Enumerate each of the 3 color classes of size m
    let Cset : Fin 3 → Finset V := fun j => Finset.univ.filter (fun v => c v = j)
    have hClen : ∀ j : Fin 3, (Cset j).toList.length = m := fun j => by
      rw [Finset.length_toList]; exact hbal j
    let enum : Fin 3 → Fin m → V := fun j i => (Cset j).toList.get ⟨i.val, by rw [hClen j]; exact i.isLt⟩
    have henum_inj : ∀ j : Fin 3, Function.Injective (enum j) := fun j a b h => by
      have h1 := (List.Nodup.get_inj_iff (Finset.nodup_toList (Cset j))).mp h
      have h2 := congrArg Fin.val h1
      dsimp only at h2
      exact Fin.ext h2
    have henum_col : ∀ (j : Fin 3) (i : Fin m), c (enum j i) = j := fun j i =>
      (Finset.mem_filter.mp (Finset.mem_toList.mp (List.get_mem (Cset j).toList _))).2
    let nextM : Fin m → Fin m := fun j => ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    have hnextM_inj : Function.Injective nextM := by
      intro a b h
      have hval := congrArg Fin.val h
      dsimp only [nextM] at hval
      have ha := a.isLt; have hb := b.isLt
      by_cases ha' : a.val + 1 = m <;> by_cases hb' : b.val + 1 = m
      · exact Fin.ext (by omega)
      · rw [ha', Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
      · rw [hb', Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval; exact Fin.ext (by omega)
    -- Helper: cardinality of preimage of S-neighbors under any injection Fin m → V is at most D
    have hpre_deg : ∀ (g : Fin m → V) (hg : Function.Injective g) (v : V),
        (Finset.univ.filter (fun i : Fin m => S.Adj v (g i))).card ≤ D := by
      intro g hg v
      have hsub : (Finset.univ.filter (fun i : Fin m => S.Adj v (g i))).image g ⊆
          Finset.univ.filter (fun w => S.Adj v w) := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨i, hi, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hg] at hc
      exact hc.trans (hdeg v)
    let A : Fin m → V := enum 0
    have hA_inj : Function.Injective A := henum_inj 0
    have hAnext_inj : Function.Injective (fun j => A (nextM j)) := hA_inj.comp hnextM_inj
    -- Step 1: Match class 1 (enum 1) to slots Fin m avoiding A j and A (nextM j)
    let RB : Fin m → Fin m → Prop := fun i j =>
      ¬ S.Adj (enum 1 i) (A j) ∧ ¬ S.Adj (enum 1 i) (A (nextM j))
    have hRB_L : ∀ i : Fin m, (Finset.univ.filter (fun j => ¬ RB i j)).card ≤ 2 * D := by
      intro i
      have hsub : Finset.univ.filter (fun j => ¬ RB i j) ⊆
          (Finset.univ.filter (fun j => S.Adj (enum 1 i) (A j))) ∪
          (Finset.univ.filter (fun j => S.Adj (enum 1 i) (A (nextM j)))) := by
        intro j hj
        have hnot := (Finset.mem_filter.mp hj).2
        simp only [RB, not_and_or, not_not] at hnot
        rcases hnot with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
      have hc1 := Finset.card_le_card hsub
      have hc2 := Finset.card_union_le
        (Finset.univ.filter (fun j => S.Adj (enum 1 i) (A j)))
        (Finset.univ.filter (fun j => S.Adj (enum 1 i) (A (nextM j))))
      have h1 := hpre_deg A hA_inj (enum 1 i)
      have h2 := hpre_deg (fun j => A (nextM j)) hAnext_inj (enum 1 i)
      omega
    have hRB_R : ∀ j : Fin m, (Finset.univ.filter (fun i => ¬ RB i j)).card ≤ 2 * D := by
      intro j
      have hsub : Finset.univ.filter (fun i => ¬ RB i j) ⊆
          (Finset.univ.filter (fun i => S.Adj (A j) (enum 1 i))) ∪
          (Finset.univ.filter (fun i => S.Adj (A (nextM j)) (enum 1 i))) := by
        intro i hi
        have hnot := (Finset.mem_filter.mp hi).2
        simp only [RB, not_and_or, not_not] at hnot
        rcases hnot with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (S.adj_comm _ _).mp h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (S.adj_comm _ _).mp h2⟩)
      have hc1 := Finset.card_le_card hsub
      have hc2 := Finset.card_union_le
        (Finset.univ.filter (fun i => S.Adj (A j) (enum 1 i)))
        (Finset.univ.filter (fun i => S.Adj (A (nextM j)) (enum 1 i)))
      have h1 := hpre_deg (enum 1) (henum_inj 1) (A j)
      have h2 := hpre_deg (enum 1) (henum_inj 1) (A (nextM j))
      omega
    rcases matching_of_high_deg (show 2 * (2 * D) ≤ m by omega) RB (fun i => by convert hRB_L i) (fun j => by convert hRB_R j) with ⟨eB, heB⟩
    let B : Fin m → V := fun j => enum 1 (eB.symm j)
    have hB_inj : Function.Injective B := (henum_inj 1).comp eB.symm.injective
    have hBnext_inj : Function.Injective (fun j => B (nextM j)) := hB_inj.comp hnextM_inj
    have hB_ok : ∀ j : Fin m, ¬ S.Adj (B j) (A j) ∧ ¬ S.Adj (B j) (A (nextM j)) := fun j => by
      have := heB (eB.symm j)
      simpa [RB, B] using this
    -- Step 2: Match class 2 (enum 2) to slots Fin m avoiding A j, A (nextM j), B j, B (nextM j)
    let RC : Fin m → Fin m → Prop := fun i j =>
      ¬ S.Adj (enum 2 i) (A j) ∧ ¬ S.Adj (enum 2 i) (A (nextM j)) ∧
      ¬ S.Adj (enum 2 i) (B j) ∧ ¬ S.Adj (enum 2 i) (B (nextM j))
    have hRC_L : ∀ i : Fin m, (Finset.univ.filter (fun j => ¬ RC i j)).card ≤ 4 * D := by
      intro i
      let s1 := Finset.univ.filter (fun j => S.Adj (enum 2 i) (A j))
      let s2 := Finset.univ.filter (fun j => S.Adj (enum 2 i) (A (nextM j)))
      let s3 := Finset.univ.filter (fun j => S.Adj (enum 2 i) (B j))
      let s4 := Finset.univ.filter (fun j => S.Adj (enum 2 i) (B (nextM j)))
      have hsub : Finset.univ.filter (fun j => ¬ RC i j) ⊆ (s1 ∪ s2) ∪ (s3 ∪ s4) := by
        intro j hj
        have hnot := (Finset.mem_filter.mp hj).2
        simp only [RC, not_and_or, not_not] at hnot
        rcases hnot with h1 | h2 | h3 | h4
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4⟩))
      have hc0 := Finset.card_le_card hsub
      have hc1 := Finset.card_union_le (s1 ∪ s2) (s3 ∪ s4)
      have hc2 := Finset.card_union_le s1 s2
      have hc3 := Finset.card_union_le s3 s4
      have h1 := hpre_deg A hA_inj (enum 2 i)
      have h2 := hpre_deg (fun j => A (nextM j)) hAnext_inj (enum 2 i)
      have h3 := hpre_deg B hB_inj (enum 2 i)
      have h4 := hpre_deg (fun j => B (nextM j)) hBnext_inj (enum 2 i)
      dsimp only [s1, s2, s3, s4] at hc0 hc1 hc2 hc3
      omega
    have hRC_R : ∀ j : Fin m, (Finset.univ.filter (fun i => ¬ RC i j)).card ≤ 4 * D := by
      intro j
      let s1 := Finset.univ.filter (fun i => S.Adj (A j) (enum 2 i))
      let s2 := Finset.univ.filter (fun i => S.Adj (A (nextM j)) (enum 2 i))
      let s3 := Finset.univ.filter (fun i => S.Adj (B j) (enum 2 i))
      let s4 := Finset.univ.filter (fun i => S.Adj (B (nextM j)) (enum 2 i))
      have hsub : Finset.univ.filter (fun i => ¬ RC i j) ⊆ (s1 ∪ s2) ∪ (s3 ∪ s4) := by
        intro i hi
        have hnot := (Finset.mem_filter.mp hi).2
        simp only [RC, not_and_or, not_not] at hnot
        rcases hnot with h1 | h2 | h3 | h4
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (S.adj_comm _ _).mp h1⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (S.adj_comm _ _).mp h2⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (S.adj_comm _ _).mp h3⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (S.adj_comm _ _).mp h4⟩))
      have hc0 := Finset.card_le_card hsub
      have hc1 := Finset.card_union_le (s1 ∪ s2) (s3 ∪ s4)
      have hc2 := Finset.card_union_le s1 s2
      have hc3 := Finset.card_union_le s3 s4
      have h1 := hpre_deg (enum 2) (henum_inj 2) (A j)
      have h2 := hpre_deg (enum 2) (henum_inj 2) (A (nextM j))
      have h3 := hpre_deg (enum 2) (henum_inj 2) (B j)
      have h4 := hpre_deg (enum 2) (henum_inj 2) (B (nextM j))
      dsimp only [s1, s2, s3, s4] at hc0 hc1 hc2 hc3
      omega
    rcases matching_of_high_deg (show 2 * (4 * D) ≤ m by omega) RC (fun i => by convert hRC_L i) (fun j => by convert hRC_R j) with ⟨eC, heC⟩
    let C : Fin m → V := fun j => enum 2 (eC.symm j)
    have hC_inj : Function.Injective C := (henum_inj 2).comp eC.symm.injective
    have hC_ok : ∀ j : Fin m,
        ¬ S.Adj (C j) (A j) ∧ ¬ S.Adj (C j) (A (nextM j)) ∧
        ¬ S.Adj (C j) (B j) ∧ ¬ S.Adj (C j) (B (nextM j)) := fun j => by
      have := heC (eC.symm j)
      simpa [RC, C] using this
    -- Step 3: Assemble the permutation s = ePos.symm
    let pos : V → V := fun x =>
      if x.val % 3 = 0 then A ⟨x.val / 3, by have := x.isLt; dsimp [n] at this; omega⟩
      else if x.val % 3 = 1 then B ⟨x.val / 3, by have := x.isLt; dsimp [n] at this; omega⟩
      else C ⟨x.val / 3, by have := x.isLt; dsimp [n] at this; omega⟩
    have hpos_col : ∀ x : V, c (pos x) = ⟨x.val % 3, Nat.mod_lt _ (by omega)⟩ := by
      intro x
      dsimp only [pos]
      split_ifs with h0 h1
      · rw [henum_col 0]; exact Fin.ext (by dsimp; omega)
      · rw [henum_col 1]; exact Fin.ext (by dsimp; omega)
      · rw [henum_col 2]; exact Fin.ext (by dsimp; omega)
    have hpos_inj : Function.Injective pos := by
      intro x y h
      have hcol : (c (pos x)).val = (c (pos y)).val := congrArg Fin.val (congrArg c h)
      rw [hpos_col x, hpos_col y] at hcol
      dsimp only at hcol
      dsimp only [pos] at h
      by_cases hx0 : x.val % 3 = 0
      · have hy0 : y.val % 3 = 0 := by omega
        rw [if_pos hx0, if_pos hy0] at h
        have hq := congrArg Fin.val (hA_inj h)
        dsimp only at hq
        exact Fin.ext (by omega)
      · by_cases hx1 : x.val % 3 = 1
        · have hy0 : ¬ y.val % 3 = 0 := by omega
          have hy1 : y.val % 3 = 1 := by omega
          rw [if_neg hx0, if_pos hx1, if_neg hy0, if_pos hy1] at h
          have hq := congrArg Fin.val (hB_inj h)
          dsimp only at hq
          exact Fin.ext (by omega)
        · have hy0 : ¬ y.val % 3 = 0 := by omega
          have hy1 : ¬ y.val % 3 = 1 := by omega
          rw [if_neg hx0, if_neg hx1, if_neg hy0, if_neg hy1] at h
          have hq := congrArg Fin.val (hC_inj h)
          dsimp only at hq
          exact Fin.ext (by omega)
    let ePos : Equiv.Perm V := Equiv.ofBijective pos (Finite.injective_iff_bijective.mp hpos_inj)
    let s : Equiv.Perm V := ePos.symm
    have hpos_s : ∀ v : V, pos (s v) = v := fun v => ePos.apply_symm_apply v
    have hs_pos : ∀ x : V, s (pos x) = x := fun x => ePos.symm_apply_apply x
    -- Check all step edges avoid S
    have hstep_noS : ∀ a b : V, step a b → ¬ S.Adj (pos a) (pos b) := by
      intro a b hab
      have ha_lt : a.val < 3 * m := a.isLt
      let j : Fin m := ⟨a.val / 3, by omega⟩
      have hpos_3 : ∀ (t : Fin m),
          pos ⟨3 * t.val, by omega⟩ = A t ∧
          pos ⟨3 * t.val + 1, by omega⟩ = B t ∧
          pos ⟨3 * t.val + 2, by omega⟩ = C t := by
        intro t
        refine ⟨?_, ?_, ?_⟩ <;> dsimp only [pos]
        · have hmod : (3 * t.val) % 3 = 0 := by omega
          rw [if_pos hmod]; congr 1; exact Fin.ext (by dsimp; omega)
        · have hmod0 : ¬ (3 * t.val + 1) % 3 = 0 := by omega
          have hmod1 : (3 * t.val + 1) % 3 = 1 := by omega
          rw [if_neg hmod0, if_pos hmod1]; congr 1; exact Fin.ext (by dsimp; omega)
        · have hmod0 : ¬ (3 * t.val + 2) % 3 = 0 := by omega
          have hmod1 : ¬ (3 * t.val + 2) % 3 = 1 := by omega
          rw [if_neg hmod0, if_neg hmod1]; congr 1; exact Fin.ext (by dsimp; omega)
      have hnext3 : (3 * j.val + 3) % (3 * m) = 3 * (nextM j).val := by
        dsimp only [nextM]
        have hjlt := j.isLt
        by_cases hj' : j.val + 1 = m
        · have h1 : 3 * j.val + 3 = 3 * m := by omega
          rw [h1, Nat.mod_self, hj', Nat.mod_self]
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      have hnext4 : (3 * j.val + 4) % (3 * m) = 3 * (nextM j).val + 1 := by
        dsimp only [nextM]
        have hjlt := j.isLt
        by_cases hj' : j.val + 1 = m
        · have h1 : 3 * j.val + 4 = 3 * m + 1 := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), hj', Nat.mod_self]
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      have hrem : a.val % 3 = 0 ∨ a.val % 3 = 1 ∨ a.val % 3 = 2 := by omega
      rcases hab with hb1 | hb2
      · rcases hrem with hr0 | hr1 | hr2
        · have hae : a = ⟨3 * j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
          have hbe : b = ⟨3 * j.val + 1, by omega⟩ := Fin.ext (by
            rw [hb1]; dsimp [n, j]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
          rw [hae, hbe, (hpos_3 j).1, (hpos_3 j).2.1]
          exact fun h => (hB_ok j).1 ((S.adj_comm _ _).mp h)
        · have hae : a = ⟨3 * j.val + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
          have hbe : b = ⟨3 * j.val + 2, by omega⟩ := Fin.ext (by
            rw [hb1]; dsimp [n, j]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
          rw [hae, hbe, (hpos_3 j).2.1, (hpos_3 j).2.2]
          exact fun h => (hC_ok j).2.2.1 ((S.adj_comm _ _).mp h)
        · have hae : a = ⟨3 * j.val + 2, by omega⟩ := Fin.ext (by dsimp [j]; omega)
          have hbe : b = ⟨3 * (nextM j).val, by omega⟩ := Fin.ext (by
            rw [hb1]; dsimp [n]; rw [show a.val + 1 = 3 * j.val + 3 by dsimp [j]; omega, hnext3])
          rw [hae, hbe, (hpos_3 j).2.2, (hpos_3 (nextM j)).1]
          exact (hC_ok j).2.1
      · rcases hrem with hr0 | hr1 | hr2
        · have hae : a = ⟨3 * j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
          have hbe : b = ⟨3 * j.val + 2, by omega⟩ := Fin.ext (by
            rw [hb2]; dsimp [n, j]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
          rw [hae, hbe, (hpos_3 j).1, (hpos_3 j).2.2]
          exact fun h => (hC_ok j).1 ((S.adj_comm _ _).mp h)
        · have hae : a = ⟨3 * j.val + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
          have hbe : b = ⟨3 * (nextM j).val, by omega⟩ := Fin.ext (by
            rw [hb2]; dsimp [n]; rw [show a.val + 2 = 3 * j.val + 3 by dsimp [j]; omega, hnext3])
          rw [hae, hbe, (hpos_3 j).2.1, (hpos_3 (nextM j)).1]
          exact (hB_ok j).2
        · have hae : a = ⟨3 * j.val + 2, by omega⟩ := Fin.ext (by dsimp [j]; omega)
          have hbe : b = ⟨3 * (nextM j).val + 1, by omega⟩ := Fin.ext (by
            rw [hb2]; dsimp [n]; rw [show a.val + 2 = 3 * j.val + 4 by dsimp [j]; omega, hnext4])
          rw [hae, hbe, (hpos_3 j).2.2, (hpos_3 (nextM j)).2.1]
          exact (hC_ok j).2.2.2
    have hs_noS : ∀ x y : V, adj s x y → ¬ S.Adj x y := by
      intro x y h
      rcases h with h1 | h2
      · have := hstep_noS (s x) (s y) h1
        rwa [hpos_s x, hpos_s y] at this
      · have := hstep_noS (s y) (s x) h2
        rw [hpos_s y, hpos_s x] at this
        exact fun hs => this ((S.adj_comm _ _).mp hs)
    -- Step 4: Apply hypothesis to s, deduce periodicity of the returned proper coloring c'
    rcases hrel s hs_noS with ⟨c', hc'_prop, mask, hmask_mem, hmask_avoid⟩
    have hc'_step : ∀ x y : V, step x y → c' (pos x) ≠ c' (pos y) := by
      intro x y hxy
      exact hc'_prop (pos x) (pos y) (Or.inl (by rw [hs_pos, hs_pos]; exact hxy))
    have hc01 : c' (pos ⟨0, by dsimp [n]; omega⟩) ≠ c' (pos ⟨1, by dsimp [n]; omega⟩) :=
      hc'_step _ _ (Or.inl (by dsimp [n]; rw [Nat.mod_eq_of_lt (by omega)]))
    have hc02 : c' (pos ⟨0, by dsimp [n]; omega⟩) ≠ c' (pos ⟨2, by dsimp [n]; omega⟩) :=
      hc'_step _ _ (Or.inr (by dsimp [n]; rw [Nat.mod_eq_of_lt (by omega)]))
    have hc12 : c' (pos ⟨1, by dsimp [n]; omega⟩) ≠ c' (pos ⟨2, by dsimp [n]; omega⟩) :=
      hc'_step _ _ (Or.inl (by dsimp [n]; rw [Nat.mod_eq_of_lt (by omega)]))
    rcases fin3_perm_of_distinct _ _ _ hc01 hc02 hc12 with ⟨p, hp0, hp1, hp2⟩
    have hper : ∀ (t : ℕ) (ht : t < n), c' (pos ⟨t, ht⟩) = p ⟨t % 3, Nat.mod_lt _ (by omega)⟩ := by
      intro t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        intro ht
        by_cases ht3 : t < 3
        · have : t = 0 ∨ t = 1 ∨ t = 2 := by omega
          rcases this with rfl | rfl | rfl
          · exact hp0.symm
          · exact hp1.symm
          · exact hp2.symm
        · have ht_ge3 : 3 ≤ t := by omega
          let x3 : V := ⟨t - 3, by omega⟩
          let x2 : V := ⟨t - 2, by omega⟩
          let x1 : V := ⟨t - 1, by omega⟩
          let x0 : V := ⟨t, ht⟩
          have h32 : c' (pos x3) ≠ c' (pos x2) :=
            hc'_step x3 x2 (Or.inl (by dsimp [x3, x2]; rw [Nat.mod_eq_of_lt (by omega)]; omega))
          have h31 : c' (pos x3) ≠ c' (pos x1) :=
            hc'_step x3 x1 (Or.inr (by dsimp [x3, x1]; rw [Nat.mod_eq_of_lt (by omega)]; omega))
          have h21 : c' (pos x2) ≠ c' (pos x1) :=
            hc'_step x2 x1 (Or.inl (by dsimp [x2, x1]; rw [Nat.mod_eq_of_lt (by omega)]; omega))
          have h02 : c' (pos x0) ≠ c' (pos x2) :=
            (hc'_step x2 x0 (Or.inr (by dsimp [x2, x0]; rw [Nat.mod_eq_of_lt (by omega)]; omega))).symm
          have h01 : c' (pos x0) ≠ c' (pos x1) :=
            (hc'_step x1 x0 (Or.inl (by dsimp [x1, x0]; rw [Nat.mod_eq_of_lt (by omega)]; omega))).symm
          have heq := fin3_eq_of_ne_two _ _ _ _ h32 h31 h21 h02 h01
          rw [show (⟨t, ht⟩ : V) = x0 from rfl, heq, ih (t - 3) (by omega) (by omega)]
          congr 1; apply Fin.ext; dsimp only; omega
    refine ⟨p, mask, hmask_mem, ?_⟩
    intro v
    have hv_eq : p (c v) = c' v := by
      have h1 := hper (s v).val (s v).isLt
      have h2 : c v = ⟨(s v).val % 3, Nat.mod_lt _ (by omega)⟩ := by
        have := hpos_col (s v)
        rwa [hpos_s v] at this
      rw [h2, ← h1]
      exact congrArg c' (hpos_s v)
    rw [hv_eq]
    exact hmask_avoid v
  · -- (←): From balanced colorings to every S-avoiding relabeling s
    intro hbal s _hs_noS
    let c : Word := fun v => ⟨(s v).val % 3, Nat.mod_lt _ (by omega)⟩
    have hc_bal : ∀ j : Fin 3, (Finset.univ.filter (fun v => c v = j)).card = m := by
      intro j
      let f : Fin m → V := fun k => s.symm ⟨3 * k.val + j.val, by omega⟩
      have hf_inj : Function.Injective f := by
        intro a b h
        have h1 := congrArg Fin.val (s.symm.injective h)
        dsimp only at h1
        exact Fin.ext (by omega)
      have hf_img : Finset.univ.image f = Finset.univ.filter (fun v => c v = j) := by
        ext v
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨k, rfl⟩
          dsimp only [c, f]
          rw [s.apply_symm_apply]
          exact Fin.ext (by dsimp; omega)
        · intro hcv
          have hval : (s v).val % 3 = j.val := congrArg Fin.val hcv
          refine ⟨⟨(s v).val / 3, by have := (s v).isLt; omega⟩, ?_⟩
          dsimp only [f]
          have harg : (⟨3 * ((s v).val / 3) + j.val, by omega⟩ : V) = s v :=
            Fin.ext (by dsimp; omega)
          rw [harg, s.symm_apply_apply]
      rw [← hf_img, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    rcases hbal c hc_bal with ⟨p, mask, hmask_mem, hmask_avoid⟩
    refine ⟨fun v => p (c v), ?_, mask, hmask_mem, hmask_avoid⟩
    have hstep_ne : ∀ a b : V, step a b → a.val % 3 ≠ b.val % 3 := by
      intro a b hab
      rcases hab with h1 | h2
      · rw [h1]; dsimp only [n]
        rw [Nat.mod_mod_of_dvd (a.val + 1) (dvd_mul_right 3 m)]; omega
      · rw [h2]; dsimp only [n]
        rw [Nat.mod_mod_of_dvd (a.val + 2) (dvd_mul_right 3 m)]; omega
    intro x y hxy heq
    have hcxy : c x = c y := p.injective heq
    have hmod : (s x).val % 3 = (s y).val % 3 := congrArg Fin.val hcxy
    rcases hxy with h1 | h2
    · exact hstep_ne (s x) (s y) h1 hmod
    · exact hstep_ne (s y) (s x) h2 hmod.symm


theorem main_bridge :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    ∀ m D : Nat, 2 ≤ m → 8*D ≤ m →
      let n := 3*m
      let V := Fin n
      let Word := V → Fin 3
      let step := fun (x y : V) =>
        y.val = (x.val+1) % n ∨ y.val = (x.val+2) % n
      let adj := fun (s : Equiv.Perm V) (x y : V) =>
        step (s x) (s y) ∨ step (s y) (s x)
      ∀ (S : SimpleGraph V) (Q : Finset Word),
        (∀ v, (Finset.univ.filter (fun w => S.Adj v w)).card ≤ D) →
        ((∀ s : Equiv.Perm V, (∀ x y, adj s x y → ¬ S.Adj x y) →
            ∃ c : Word, (∀ x y, adj s x y → c x ≠ c y) ∧
              ∃ mask ∈ Q, ∀ v, c v ≠ mask v) ↔
          (∀ c : Word, (∀ j, (Finset.univ.filter (fun v => c v = j)).card = m) →
            ∃ (p : Equiv.Perm (Fin 3)) (mask : Word), mask ∈ Q ∧ ∀ v, p (c v) ≠ mask v)) := by
  dsimp only
  intro m D hm h8D S Q hdeg
  have hdeg' : ∀ v, (Finset.univ.filter (fun w => S.Adj v w)).card ≤ D := by
    intro v; convert hdeg v
  have res := main_core m D hm h8D S Q hdeg'
  convert res

end PEqualNP.Outside.L_lib_2940_aux

theorem PEqualNP.Outside.L_lib_2940 : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ m D : Nat, 2 ≤ m → 8*D ≤ m →
  let n := 3*m
  let V := Fin n
  let Word := V → Fin 3
  let step := fun (x y : V) =>
    y.val = (x.val+1) % n ∨ y.val = (x.val+2) % n
  let adj := fun (s : Equiv.Perm V) (x y : V) =>
    step (s x) (s y) ∨ step (s y) (s x)
  ∀ (S : SimpleGraph V) (Q : Finset Word),
    (∀ v, (Finset.univ.filter (fun w => S.Adj v w)).card ≤ D) →
    ((∀ s : Equiv.Perm V, (∀ x y, adj s x y → ¬ S.Adj x y) →
        ∃ c : Word, (∀ x y, adj s x y → c x ≠ c y) ∧
          ∃ mask ∈ Q, ∀ v, c v ≠ mask v) ↔
      (∀ c : Word, (∀ j, (Finset.univ.filter (fun v => c v = j)).card = m) →
        ∃ (p : Equiv.Perm (Fin 3)) (mask : Word), mask ∈ Q ∧ ∀ v, p (c v) ≠ mask v)) :=
  PEqualNP.Outside.L_lib_2940_aux.main_bridge
