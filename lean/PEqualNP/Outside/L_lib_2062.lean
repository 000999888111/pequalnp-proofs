import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2062

theorem ne21 : (2:ℕ) ≠ 1 := by decide
theorem ne12 : (1:ℕ) ≠ 2 := by decide
theorem nle21 : ¬ ((2:ℕ) ≤ 1) := by decide
theorem le2 (n : ℕ) (h : n = 1 ∨ n = 2) : n ≤ 2 := by omega
theorem arith1 (p h u s b : ℕ) (h1 : p ≤ h + u) (h2 : u + 2 * h ≤ s) (h3 : s ≤ b + h) : p ≤ b := by
  omega

section
variable {k : ℕ} [DecidableEq (Fin k)]

theorem cl_eq {C G : Fin k → Finset (Fin k)}
    (hC : ∀ i j, j ∈ C i ↔ insert i (G i) = insert j (G j))
    {i j : Fin k} (h : j ∈ C i) : C j = C i := by
  ext l
  rw [hC j l, hC i l, (hC i j).1 h]

theorem cl_disj {C G : Fin k → Finset (Fin k)}
    (hC : ∀ i j, j ∈ C i ↔ insert i (G i) = insert j (G j))
    {a b l : Fin k} (ha : l ∈ C a) (hb : l ∈ C b) : C a = C b :=
  (cl_eq hC ha).symm.trans (cl_eq hC hb)

theorem cl_nbhd {C G : Fin k → Finset (Fin k)}
    (hC : ∀ i j, j ∈ C i ↔ insert i (G i) = insert j (G j))
    {a i : Fin k} (hi : i ∈ C a) : insert i (G i) = C a ∪ ((C a).biUnion G \ C a) := by
  have e2 := (hC a i).1 hi
  ext l
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion]
  constructor
  · rintro (rfl | hl)
    · exact Or.inl hi
    · by_cases hla : l ∈ C a
      · exact Or.inl hla
      · exact Or.inr ⟨⟨i, hi, hl⟩, hla⟩
  · rintro (hl | ⟨⟨a', ha', hl⟩, -⟩)
    · have e1 := (hC a l).1 hl
      have : l ∈ insert l (G l) := Finset.mem_insert_self l (G l)
      rw [← e1, e2] at this
      simpa using this
    · have e1 := (hC a a').1 ha'
      have : l ∈ insert a' (G a') := Finset.mem_insert_of_mem hl
      rw [← e1, e2] at this
      simpa using this

theorem cl_adj {C G : Fin k → Finset (Fin k)}
    (hC : ∀ i j, j ∈ C i ↔ insert i (G i) = insert j (G j))
    {a i b : Fin k} (hi : i ∈ C a) (hb : b ∈ (C a).biUnion G \ C a) : b ∈ G i := by
  have h := cl_nbhd hC hi
  have hb' : b ∈ insert i (G i) := by rw [h]; exact Finset.mem_union_right _ hb
  rcases Finset.mem_insert.1 hb' with h' | h'
  · subst h'; exact absurd hi (Finset.mem_sdiff.1 hb).2
  · exact h'

theorem cl_ext_sub {C G : Fin k → Finset (Fin k)}
    (hC : ∀ i j, j ∈ C i ↔ insert i (G i) = insert j (G j))
    (h2 : ∀ i j, j ∈ G i ↔ i ∈ G j)
    {a b c : Fin k} (hb : b ∈ (C a).biUnion G \ C a) (hbc : b ∈ C c) :
    C c ⊆ (C a).biUnion G \ C a := by
  intro b' hb'
  obtain ⟨hb1, hb2⟩ := Finset.mem_sdiff.1 hb
  obtain ⟨a', ha', hba'⟩ := Finset.mem_biUnion.1 hb1
  have e1 := (hC c b').1 hb'
  have e2 := (hC c b).1 hbc
  have ha'b : a' ∈ insert b (G b) := Finset.mem_insert_of_mem ((h2 a' b).1 hba')
  rw [← e2, e1] at ha'b
  have hb'na : b' ∉ C a := by
    intro hb'a
    have : C c = C a := cl_disj hC hb' hb'a
    exact hb2 (this ▸ hbc)
  rcases Finset.mem_insert.1 ha'b with h | h
  · subst h; exact absurd ha' hb'na
  · exact Finset.mem_sdiff.2 ⟨Finset.mem_biUnion.2 ⟨a', ha', (h2 b' a').1 h⟩, hb'na⟩

theorem edge2 (G : Fin k → Finset (Fin k)) (h1 : ∀ i, i ∉ G i) (h2 : ∀ i j, j ∈ G i ↔ i ∈ G j)
    {u v : Fin k} :
    (∃ i ∈ ({u, v} : Finset (Fin k)), ∃ j ∈ ({u, v} : Finset (Fin k)), j ∈ G i) ↔ v ∈ G u := by
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
  have := h1 u; have := h1 v; have := h2 u v
  tauto

theorem base_inv {C G : Fin k → Finset (Fin k)}
    (hC : ∀ i j, j ∈ C i ↔ insert i (G i) = insert j (G j))
    (h1 : ∀ i, i ∉ G i) (h2 : ∀ i j, j ∈ G i ↔ i ∈ G j) (a : Fin k) (Z T : Finset (Fin k))
    (hb : T = ∅ ∨ (Z.card = 2 ∧ (((∃ i ∈ Z, ∃ j ∈ Z, j ∈ G i) ∧ T.card = 1) ∨
      (¬ (∃ i ∈ Z, ∃ j ∈ Z, j ∈ G i) ∧ T = Z))))
    (h : ((C a).biUnion G \ C a ∪ C a) ∩ Z = T) : ((C a).biUnion G \ C a) ∩ Z = T := by
  rcases hb with rfl | ⟨hZ, hb⟩
  · rw [Finset.eq_empty_iff_forall_notMem] at h ⊢
    intro l hl
    exact h l (Finset.mem_inter.2 ⟨Finset.mem_union_left _ (Finset.mem_inter.1 hl).1,
      (Finset.mem_inter.1 hl).2⟩)
  · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 hZ
    have key : ∀ p, p ∈ ({u, v} : Finset (Fin k)) → p ∈ C a →
        ((∃ i ∈ ({u, v} : Finset (Fin k)), ∃ j ∈ ({u, v} : Finset (Fin k)), j ∈ G i) ↔
          ({u, v} : Finset (Fin k)) ⊆ (C a).biUnion G \ C a ∪ C a) := by
      intro p hp hpa
      rw [edge2 G h1 h2, Finset.union_comm, ← cl_nbhd hC hpa, Finset.insert_subset_iff,
        Finset.singleton_subset_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · constructor
        · intro hv; exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hv⟩
        · rintro ⟨-, hv⟩
          rcases Finset.mem_insert.1 hv with hv | hv
          · exact absurd hv.symm huv
          · exact hv
      · constructor
        · intro hv; exact ⟨Finset.mem_insert_of_mem ((h2 _ _).1 hv), Finset.mem_insert_self _ _⟩
        · rintro ⟨hu, -⟩
          rcases Finset.mem_insert.1 hu with hu | hu
          · exact absurd hu huv
          · exact (h2 _ _).2 hu
    have hnot : ∀ p ∈ ({u, v} : Finset (Fin k)), p ∉ C a := by
      intro p hp hpa
      have hk := key p hp hpa
      rcases hb with ⟨he, hT⟩ | ⟨hne, hT⟩
      · have hsub := hk.1 he
        rw [Finset.inter_eq_right.2 hsub] at h
        rw [← h, Finset.card_pair huv] at hT
        exact ne21 hT
      · apply hne
        apply hk.2
        rw [hT] at h
        exact Finset.inter_eq_right.1 h
    rw [← h]
    ext l
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hl, hlz⟩; exact ⟨Or.inl hl, hlz⟩
    · rintro ⟨hl | hl, hlz⟩
      · exact ⟨hl, hlz⟩
      · exact absurd hl (hnot l hlz)

theorem serve_meet {M A Z T : Finset (Fin k)} (h : (M ∪ A) ∩ Z = T) (hn : ¬ (M ∩ Z = T)) :
    (T ∩ A).Nonempty := by
  by_contra hc
  rw [Finset.not_nonempty_iff_eq_empty] at hc
  apply hn
  rw [← h]
  ext l
  simp only [Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨hl, hlz⟩; exact ⟨Or.inl hl, hlz⟩
  · rintro ⟨hl | hl, hlz⟩
    · exact ⟨hl, hlz⟩
    · exfalso
      have h3 : l ∈ T := by
        rw [← h]; exact Finset.mem_inter.2 ⟨Finset.mem_union_right _ hl, hlz⟩
      have : l ∈ T ∩ A := Finset.mem_inter.2 ⟨h3, hl⟩
      rw [hc] at this
      exact Finset.notMem_empty l this

theorem serve_adj {C G : Fin k → Finset (Fin k)}
    (hC : ∀ i j, j ∈ C i ↔ insert i (G i) = insert j (G j))
    (h2 : ∀ i j, j ∈ G i ↔ i ∈ G j) {a b : Fin k} {Z T : Finset (Fin k)}
    (hb : ((C b).biUnion G \ C b ∪ C b) ∩ Z = T) (hbn : ¬ (((C b).biUnion G \ C b) ∩ Z = T))
    (ha : ((C a).biUnion G \ C a ∪ C a) ∩ Z = T) (hab : C a ≠ C b) :
    C b ⊆ (C a).biUnion G \ C a := by
  obtain ⟨l, hl⟩ := serve_meet hb hbn
  obtain ⟨hlT, hlb⟩ := Finset.mem_inter.1 hl
  rw [← ha] at hlT
  obtain ⟨hl1, -⟩ := Finset.mem_inter.1 hlT
  rcases Finset.mem_union.1 hl1 with hl1 | hl1
  · exact cl_ext_sub hC h2 hl1 hlb
  · exact absurd (cl_disj hC hl1 hlb) hab

theorem serve_three {C G : Fin k → Finset (Fin k)}
    (hC : ∀ i j, j ∈ C i ↔ insert i (G i) = insert j (G j))
    {a b c : Fin k} {Z T : Finset (Fin k)} (hZ : Z.card ≤ 2) (hTZ : T ⊆ Z)
    (ha : ((C a).biUnion G \ C a ∪ C a) ∩ Z = T) (han : ¬ (((C a).biUnion G \ C a) ∩ Z = T))
    (hb : ((C b).biUnion G \ C b ∪ C b) ∩ Z = T) (hbn : ¬ (((C b).biUnion G \ C b) ∩ Z = T))
    (hc : ((C c).biUnion G \ C c ∪ C c) ∩ Z = T) (hcn : ¬ (((C c).biUnion G \ C c) ∩ Z = T)) :
    C a = C b ∨ C a = C c ∨ C b = C c := by
  obtain ⟨p, hp⟩ := serve_meet ha han
  obtain ⟨q, hq⟩ := serve_meet hb hbn
  obtain ⟨r, hr⟩ := serve_meet hc hcn
  rw [Finset.mem_inter] at hp hq hr
  by_contra hne
  simp only [not_or] at hne
  obtain ⟨n1, n2, n3⟩ := hne
  have hpq : p ≠ q := fun h => n1 (cl_disj hC hp.2 (h ▸ hq.2))
  have hpr : p ≠ r := fun h => n2 (cl_disj hC hp.2 (h ▸ hr.2))
  have hqr : q ≠ r := fun h => n3 (cl_disj hC hq.2 (h ▸ hr.2))
  have h3 : 2 < T.card := Finset.two_lt_card.2 ⟨p, hp.1, q, hq.1, r, hr.1, hpq, hpr, hqr⟩
  have h4 := Finset.card_le_card hTZ
  omega

theorem symd (M A : Finset (Fin k)) (h : ∀ l ∈ A, l ∉ M) : (M \ (M ∪ A)) ∪ ((M ∪ A) \ M) = A := by
  ext l
  simp only [Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1 | h1, h2⟩)
    · exact absurd (Or.inl h1) h2
    · exact absurd h1 h2
    · exact h1
  · intro hl
    exact Or.inr ⟨Or.inr hl, h l hl⟩

theorem pair_sep (M A B : Finset (Fin k)) (hA : ∀ l ∈ A, l ∉ M) (hB : ∀ l ∈ B, l ∉ M)
    (hAne : A.Nonempty) (hAB : A ≠ B) : M ∪ A ≠ M ∧ M ∪ A ≠ M ∪ B := by
  constructor
  · intro h
    obtain ⟨l, hl⟩ := hAne
    have : l ∈ M ∪ A := Finset.mem_union_right _ hl
    rw [h] at this
    exact hA l hl this
  · intro h
    apply hAB
    ext l
    constructor
    · intro hl
      have : l ∈ M ∪ A := Finset.mem_union_right _ hl
      rw [h] at this
      rcases Finset.mem_union.1 this with h' | h'
      · exact absurd h' (hA l hl)
      · exact h'
    · intro hl
      have : l ∈ M ∪ B := Finset.mem_union_right _ hl
      rw [← h] at this
      rcases Finset.mem_union.1 this with h' | h'
      · exact absurd h' (hB l hl)
      · exact h'

end

theorem gen {β γ ε : Type*} [DecidableEq β] [DecidableEq γ] [DecidableEq ε]
    (live : Finset β) (P : Finset γ) (ex : β → ε) (sv : γ → β → Prop) (adj : β → β → Prop)
    (b0 : β) (c0 : γ)
    (k1 : ∀ A ∈ live, ∀ B ∈ live, A ≠ B → ex A = ex B → (∃ z ∈ P, sv z A) ∨ (∃ z ∈ P, sv z B))
    (k2 : ∀ z ∈ P, ∀ A ∈ live, ∀ B ∈ live, sv z A → sv z B → A ≠ B → adj A B)
    (k3 : ∀ z ∈ P, ∀ A ∈ live, ∀ B ∈ live, ∀ C ∈ live, sv z A → sv z B → sv z C →
      A = B ∨ A = C ∨ B = C) :
    ∃ (S : Finset β) (H : Finset (Finset β)), S ⊆ live ∧
      (∀ A ∈ live, ((live \ S).filter (fun B => ex B = ex A)).card = 1) ∧
      (∀ e ∈ H, e.card = 2 ∧ e ⊆ S ∧ ∀ A ∈ e, ∀ B ∈ e, A ≠ B → adj A B) ∧
      (∀ e ∈ H, ∀ f ∈ H, e ≠ f → Disjoint e f) ∧ S.card ≤ P.card + H.card := by
  classical
  let g : ε → β := fun E => if h : ∃ B ∈ live, ex B = E ∧
      ((¬ ∃ z ∈ P, sv z B) ∨ ∀ C ∈ live, ex C = E → ∃ z ∈ P, sv z C) then h.choose else b0
  have hg : ∀ A ∈ live, g (ex A) ∈ live ∧ ex (g (ex A)) = ex A ∧
      ((¬ ∃ z ∈ P, sv z (g (ex A))) ∨ ∀ C ∈ live, ex C = ex A → ∃ z ∈ P, sv z C) := by
    intro A hA
    have hex : ∃ B ∈ live, ex B = ex A ∧
        ((¬ ∃ z ∈ P, sv z B) ∨ ∀ C ∈ live, ex C = ex A → ∃ z ∈ P, sv z C) := by
      by_cases hc : ∃ C ∈ live, ex C = ex A ∧ ¬ ∃ z ∈ P, sv z C
      · obtain ⟨C, hC, hCe, hCs⟩ := hc
        exact ⟨C, hC, hCe, Or.inl hCs⟩
      · refine ⟨A, hA, rfl, Or.inr ?_⟩
        intro C hC hCe
        by_contra hcs
        exact hc ⟨C, hC, hCe, hcs⟩
    have e : g (ex A) = hex.choose := dif_pos hex
    rw [e]
    exact hex.choose_spec
  obtain ⟨S, hS⟩ : ∃ S : Finset β, ∀ A, A ∈ S ↔ A ∈ live ∧ A ≠ g (ex A) :=
    ⟨live.filter (fun A => A ≠ g (ex A)), fun A => Finset.mem_filter⟩
  have hSl : S ⊆ live := fun A hA => ((hS A).1 hA).1
  have hsv : ∀ A ∈ S, ∃ z ∈ P, sv z A := by
    intro A hA
    obtain ⟨hAl, hAg⟩ := (hS A).1 hA
    obtain ⟨hgl, hge, hgs⟩ := hg A hAl
    rcases hgs with hgs | hgs
    · rcases k1 A hAl (g (ex A)) hgl hAg hge.symm with h | h
      · exact h
      · exact absurd h hgs
    · exact hgs A hAl rfl
  let f : β → γ := fun A => if h : ∃ z ∈ P, sv z A then h.choose else c0
  have hf : ∀ A ∈ S, f A ∈ P ∧ sv (f A) A := by
    intro A hA
    have h := hsv A hA
    have e : f A = h.choose := dif_pos h
    rw [e]
    exact h.choose_spec
  have hfib2 : ∀ z ∈ P, (S.filter (fun A => f A = z)).card ≤ 2 := by
    intro z hz
    by_contra hlt
    obtain ⟨A, hA, B, hB, C, hC, hAB, hAC, hBC⟩ := Finset.two_lt_card.1 (not_le.1 hlt)
    rw [Finset.mem_filter] at hA hB hC
    have sA : sv z A := hA.2 ▸ (hf A hA.1).2
    have sB : sv z B := hB.2 ▸ (hf B hB.1).2
    have sC : sv z C := hC.2 ▸ (hf C hC.1).2
    rcases k3 z hz A (hSl hA.1) B (hSl hB.1) C (hSl hC.1) sA sB sC with h | h | h
    · exact hAB h
    · exact hAC h
    · exact hBC h
  refine ⟨S, (P.filter (fun z => (S.filter (fun A => f A = z)).card = 2)).image
    (fun z => S.filter (fun A => f A = z)), hSl, ?_, ?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨hgl, hge, -⟩ := hg A hA
    rw [Finset.card_eq_one]
    refine ⟨g (ex A), ?_⟩
    ext B
    rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton, hS]
    constructor
    · rintro ⟨⟨hBl, hBS⟩, hBe⟩
      by_contra hne
      apply hBS
      refine ⟨hBl, fun h => hne ?_⟩
      rw [← hBe]; exact h
    · rintro rfl
      exact ⟨⟨hgl, fun h => h.2 (by rw [hge])⟩, hge⟩
  · intro e he
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 he
    have hz' := Finset.mem_filter.1 hz
    refine ⟨hz'.2, Finset.filter_subset _ _, ?_⟩
    intro A hA B hB hAB
    have hA' := Finset.mem_filter.1 hA
    have hB' := Finset.mem_filter.1 hB
    exact k2 z hz'.1 A (hSl hA'.1) B (hSl hB'.1) (hA'.2 ▸ (hf A hA'.1).2)
      (hB'.2 ▸ (hf B hB'.1).2) hAB
  · intro e he e' he' hne
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨z', hz', rfl⟩ := Finset.mem_image.1 he'
    rw [Finset.disjoint_left]
    intro A hA hA'
    have hzz : z = z' := (Finset.mem_filter.1 hA).2.symm.trans (Finset.mem_filter.1 hA').2
    subst hzz
    exact hne rfl
  · have hsum : S.card = ∑ z ∈ P, (S.filter (fun A => f A = z)).card :=
      Finset.card_eq_sum_card_fiberwise (fun A hA => (hf A hA).1)
    have hH : ((P.filter (fun z => (S.filter (fun A => f A = z)).card = 2)).image
        (fun z => S.filter (fun A => f A = z))).card =
        (P.filter (fun z => (S.filter (fun A => f A = z)).card = 2)).card := by
      apply Finset.card_image_of_injOn
      intro z hz z' hz' heq
      have hz2 := (Finset.mem_filter.1 hz).2
      obtain ⟨A, hA⟩ : (S.filter (fun A => f A = z)).Nonempty := by
        rw [← Finset.card_pos, hz2]; norm_num
      have h' : S.filter (fun A => f A = z) = S.filter (fun A => f A = z') := heq
      have hA' : A ∈ S.filter (fun A => f A = z') := by rw [← h']; exact hA
      exact (Finset.mem_filter.1 hA).2.symm.trans (Finset.mem_filter.1 hA').2
    have hle : ∑ z ∈ P, (S.filter (fun A => f A = z)).card ≤
        ∑ z ∈ P, (1 + if (S.filter (fun A => f A = z)).card = 2 then 1 else 0) := by
      apply Finset.sum_le_sum
      intro z hz
      have := hfib2 z hz
      split_ifs with h <;> omega
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      ← Finset.card_filter] at hle
    rw [hH]
    omega

theorem gen3 {β : Type*} [DecidableEq β] (S U : Finset β) (H : Finset (Finset β))
    (hU : ∀ A, A ∈ U ↔ A ∈ S ∧ ∀ e ∈ H, A ∉ e)
    (hH : ∀ e ∈ H, e.card = 2 ∧ e ⊆ S)
    (hdisj : ∀ e ∈ H, ∀ f ∈ H, e ≠ f → Disjoint e f) : U.card + 2 * H.card ≤ S.card := by
  have h1 : (H.biUnion id).card = 2 * H.card := by
    rw [Finset.card_biUnion]
    · show ∑ u ∈ H, u.card = 2 * H.card
      rw [Finset.sum_const_nat (fun e he => (hH e he).1), mul_comm]
    · intro e he f hf hef
      exact hdisj e he f hf hef
  have h2 : Disjoint U (H.biUnion id) := by
    rw [Finset.disjoint_left]
    intro A hA hA'
    obtain ⟨e, he, hAe⟩ := Finset.mem_biUnion.1 hA'
    exact ((hU A).1 hA).2 e he hAe
  have h3 : U ∪ H.biUnion id ⊆ S := by
    intro A hA
    rcases Finset.mem_union.1 hA with h | h
    · exact ((hU A).1 h).1
    · obtain ⟨e, he, hAe⟩ := Finset.mem_biUnion.1 h
      exact (hH e he).2 hAe
  have := Finset.card_le_card h3
  rw [Finset.card_union_of_disjoint h2, h1] at this
  exact this


section
variable {k : ℕ} [DecidableEq (Fin k)]

theorem ev_u (w : Finset (Fin k)) (i : Fin k) : w ∩ {i} = ∅ ↔ i ∉ w := by
  rw [Finset.eq_empty_iff_forall_notMem]
  simp only [Finset.mem_inter, Finset.mem_singleton]
  constructor
  · intro h hi; exact h i ⟨hi, rfl⟩
  · rintro h l ⟨hl, rfl⟩; exact h hl

theorem ev_z (w : Finset (Fin k)) (i j : Fin k) : w ∩ {i, j} = ∅ ↔ i ∉ w ∧ j ∉ w := by
  rw [Finset.eq_empty_iff_forall_notMem]
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h; exact ⟨fun hi => h i ⟨hi, Or.inl rfl⟩, fun hj => h j ⟨hj, Or.inr rfl⟩⟩
  · rintro ⟨hi, hj⟩ l ⟨hl, rfl | rfl⟩
    · exact hi hl
    · exact hj hl

theorem ev_e (w : Finset (Fin k)) {i j : Fin k} (hij : i ≠ j) :
    w ∩ {i, j} = {i} ↔ i ∈ w ∧ j ∉ w := by
  rw [Finset.ext_iff]
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    exact ⟨((h i).2 rfl).1, fun hj => hij ((h j).1 ⟨hj, Or.inr rfl⟩).symm⟩
  · rintro ⟨hi, hj⟩ l
    constructor
    · rintro ⟨hl, rfl | rfl⟩
      · rfl
      · exact absurd hl hj
    · rintro rfl; exact ⟨hi, Or.inl rfl⟩

theorem ev_n (w : Finset (Fin k)) (i j : Fin k) : w ∩ {i, j} = {i, j} ↔ i ∈ w ∧ j ∈ w := by
  rw [Finset.inter_eq_right, Finset.insert_subset_iff, Finset.singleton_subset_iff]

theorem injA1 {x y x' y' : Finset (Fin k)} (j0 : Fin k)
    (hM : ∀ l, (l ∈ x ∧ l ∈ y) ↔ (l ∈ x' ∧ l ∈ y'))
    (hZ : ∀ l, l ≠ j0 → (((l ∉ x ∧ j0 ∉ x) ∨ (l ∉ y ∧ j0 ∉ y)) ↔
      ((l ∉ x' ∧ j0 ∉ x') ∨ (l ∉ y' ∧ j0 ∉ y'))))
    (h1 : j0 ∈ y) (h2 : j0 ∉ x) (h3 : j0 ∈ y') (h4 : j0 ∉ x') : x = x' := by
  ext l
  constructor
  · intro hl
    by_cases hly : l ∈ y
    · exact ((hM l).1 ⟨hl, hly⟩).1
    · have hne : l ≠ j0 := fun h => h2 (h ▸ hl)
      by_contra hl'
      rcases (hZ l hne).2 (Or.inl ⟨hl', h4⟩) with ⟨h, -⟩ | ⟨-, h⟩
      · exact h hl
      · exact h h1
  · intro hl
    by_cases hly : l ∈ y'
    · exact ((hM l).2 ⟨hl, hly⟩).1
    · have hne : l ≠ j0 := fun h => h4 (h ▸ hl)
      by_contra hl'
      rcases (hZ l hne).1 (Or.inl ⟨hl', h2⟩) with ⟨h, -⟩ | ⟨-, h⟩
      · exact h hl
      · exact h h3

theorem injA {x y x' y' : Finset (Fin k)}
    (HU : ∀ i, (i ∉ x ∨ i ∉ y) ↔ (i ∉ x' ∨ i ∉ y'))
    (HZ : ∀ i j, i ≠ j → (((i ∉ x ∧ j ∉ x) ∨ (i ∉ y ∧ j ∉ y)) ↔
      ((i ∉ x' ∧ j ∉ x') ∨ (i ∉ y' ∧ j ∉ y'))))
    {i0 j0 : Fin k} (hi0x : i0 ∈ x) (hi0y : i0 ∉ y) (hj0y : j0 ∈ y) (hj0x : j0 ∉ x) :
    (x = x' ∧ y = y') ∨ (x = y' ∧ y = x') := by
  have hM : ∀ l, (l ∈ x ∧ l ∈ y) ↔ (l ∈ x' ∧ l ∈ y') := by
    intro l
    have := HU l
    constructor
    · rintro ⟨a, b⟩
      by_contra hc
      rw [not_and_or] at hc
      exact (this.2 hc).elim (· a) (· b)
    · rintro ⟨a, b⟩
      by_contra hc
      rw [not_and_or] at hc
      exact (this.1 hc).elim (· a) (· b)
  have hij : i0 ≠ j0 := fun h => hj0x (h ▸ hi0x)
  have hZ0 := HZ i0 j0 hij
  have hU0 := HU i0
  have hU1 := HU j0
  by_cases hx' : i0 ∈ x'
  · have hy' : i0 ∉ y' := by
      rcases hU0.1 (Or.inr hi0y) with h | h
      · exact absurd hx' h
      · exact h
    have hj0y' : j0 ∈ y' := by
      by_contra hc
      rcases hZ0.2 (Or.inr ⟨hy', hc⟩) with ⟨h, -⟩ | ⟨-, h⟩
      · exact h hi0x
      · exact h hj0y
    have hj0x' : j0 ∉ x' := by
      rcases hU1.1 (Or.inl hj0x) with h | h
      · exact h
      · exact absurd hj0y' h
    left
    refine ⟨injA1 j0 hM (fun l hl => HZ l j0 hl) hj0y hj0x hj0y' hj0x', ?_⟩
    exact injA1 i0 (fun l => and_comm.trans ((hM l).trans and_comm))
      (fun l hl => or_comm.trans ((HZ l i0 hl).trans or_comm)) hi0x hi0y hx' hy'
  · have hj0x' : j0 ∈ x' := by
      by_contra hc
      rcases hZ0.2 (Or.inl ⟨hx', hc⟩) with ⟨h, -⟩ | ⟨-, h⟩
      · exact h hi0x
      · exact h hj0y
    have hj0y' : j0 ∉ y' := by
      rcases hU1.1 (Or.inl hj0x) with h | h
      · exact absurd hj0x' h
      · exact h
    have hi0y' : i0 ∈ y' := by
      by_contra hc
      rcases hZ0.2 (Or.inr ⟨hc, hj0y'⟩) with ⟨h, -⟩ | ⟨-, h⟩
      · exact h hi0x
      · exact h hj0y
    right
    refine ⟨injA1 j0 (fun l => (hM l).trans and_comm) (fun l hl => (HZ l j0 hl).trans or_comm)
      hj0y hj0x hj0x' hj0y', ?_⟩
    exact injA1 i0 (fun l => and_comm.trans (hM l)) (fun l hl => or_comm.trans (HZ l i0 hl))
      hi0x hi0y hi0y' hx'

theorem c1 (G : Fin k → Finset (Fin k)) (h1 : ∀ i, i ∉ G i) {x x' M : Finset (Fin k)}
    (hM : M ⊆ x')
    (HE : ∀ i j, i ≠ j → j ∈ G i → (((i ∈ x ∧ j ∉ x) ∨ (i ∈ M ∧ j ∉ M)) ↔
      ((i ∈ x' ∧ j ∉ x') ∨ (i ∈ M ∧ j ∉ M))))
    (HN : ∀ i j, i ≠ j → j ∉ G i → (((i ∈ x ∧ j ∈ x) ∨ (i ∈ M ∧ j ∈ M)) ↔
      ((i ∈ x' ∧ j ∈ x') ∨ (i ∈ M ∧ j ∈ M))))
    {i : Fin k} (hi : i ∈ x) (hi' : i ∉ x') : insert i (G i) = x := by
  have hiM : i ∉ M := fun h => hi' (hM h)
  ext j
  rw [Finset.mem_insert]
  constructor
  · rintro (rfl | hj)
    · exact hi
    · by_contra hjx
      have hij : i ≠ j := by rintro rfl; exact h1 i hj
      rcases (HE i j hij hj).1 (Or.inl ⟨hi, hjx⟩) with ⟨h, -⟩ | ⟨h, -⟩
      · exact hi' h
      · exact hiM h
  · intro hj
    by_cases hij : i = j
    · exact Or.inl hij.symm
    · right
      by_contra hjG
      rcases (HN i j hij hjG).1 (Or.inl ⟨hi, hj⟩) with ⟨h, -⟩ | ⟨h, -⟩
      · exact hi' h
      · exact hiM h

theorem c2 (G : Fin k → Finset (Fin k)) (h1 : ∀ i, i ∉ G i) (h2 : ∀ i j, j ∈ G i ↔ i ∈ G j)
    {x x' M : Finset (Fin k)} (hM : M ⊆ x')
    (HE : ∀ i j, i ≠ j → j ∈ G i → (((i ∈ x ∧ j ∉ x) ∨ (i ∈ M ∧ j ∉ M)) ↔
      ((i ∈ x' ∧ j ∉ x') ∨ (i ∈ M ∧ j ∉ M))))
    (HN : ∀ i j, i ≠ j → j ∉ G i → (((i ∈ x ∧ j ∈ x) ∨ (i ∈ M ∧ j ∈ M)) ↔
      ((i ∈ x' ∧ j ∈ x') ∨ (i ∈ M ∧ j ∈ M))))
    {i j : Fin k} (hi : i ∈ x) (hi' : i ∉ x') (hj : j ∈ x') (hjM : j ∉ M) : j ∉ x := by
  intro hjx
  have hN := c1 G h1 hM HE HN hi hi'
  have hij : j ≠ i := fun h => hi' (h ▸ hj)
  have hjG : j ∈ G i := by
    have : j ∈ insert i (G i) := by rw [hN]; exact hjx
    rcases Finset.mem_insert.1 this with h | h
    · exact absurd h hij
    · exact h
  rcases (HE j i hij ((h2 i j).1 hjG)).2 (Or.inl ⟨hj, hi'⟩) with ⟨-, h⟩ | ⟨h, -⟩
  · exact h hi
  · exact hjM h

theorem nest (G : Fin k → Finset (Fin k)) (h1 : ∀ i, i ∉ G i) (h2 : ∀ i j, j ∈ G i ↔ i ∈ G j)
    {x x' M : Finset (Fin k)} (hMx : M ⊆ x) (hMx' : M ⊆ x') (hxx : x ≠ x')
    (hX : (x \ M).Nonempty) (hX' : (x' \ M).Nonempty)
    (HE : ∀ i j, i ≠ j → j ∈ G i → (((i ∈ x ∧ j ∉ x) ∨ (i ∈ M ∧ j ∉ M)) ↔
      ((i ∈ x' ∧ j ∉ x') ∨ (i ∈ M ∧ j ∉ M))))
    (HN : ∀ i j, i ≠ j → j ∉ G i → (((i ∈ x ∧ j ∈ x) ∨ (i ∈ M ∧ j ∈ M)) ↔
      ((i ∈ x' ∧ j ∈ x') ∨ (i ∈ M ∧ j ∈ M)))) :
    ∃ i j : Fin k, i ∈ x ∧ i ∉ x' ∧ j ∈ x' ∧ j ∉ x ∧
      (∀ l, l ∈ x \ M ↔ insert i (G i) = insert l (G l)) ∧
      (∀ l, l ∈ x' \ M ↔ insert j (G j) = insert l (G l)) ∧
      (x \ M).biUnion G \ (x \ M) = M ∧ (x' \ M).biUnion G \ (x' \ M) = M ∧
      (∀ l ∈ x \ M, l ∉ x') ∧ (∀ l ∈ x' \ M, l ∉ x) := by
  have HE' : ∀ i j, i ≠ j → j ∈ G i → (((i ∈ x' ∧ j ∉ x') ∨ (i ∈ M ∧ j ∉ M)) ↔
      ((i ∈ x ∧ j ∉ x) ∨ (i ∈ M ∧ j ∉ M))) := fun i j hij hG => (HE i j hij hG).symm
  have HN' : ∀ i j, i ≠ j → j ∉ G i → (((i ∈ x' ∧ j ∈ x') ∨ (i ∈ M ∧ j ∈ M)) ↔
      ((i ∈ x ∧ j ∈ x) ∨ (i ∈ M ∧ j ∈ M))) := fun i j hij hG => (HN i j hij hG).symm
  have A1 : ∀ i, i ∈ x → i ∉ x' → ∀ l ∈ x' \ M, l ∉ x := fun i hi hi' l hl =>
    c2 G h1 h2 hMx' HE HN hi hi' (Finset.mem_sdiff.1 hl).1 (Finset.mem_sdiff.1 hl).2
  have A2 : ∀ j, j ∈ x' → j ∉ x → ∀ l ∈ x \ M, l ∉ x' := fun j hj hj' l hl =>
    c2 G h1 h2 hMx HE' HN' hj hj' (Finset.mem_sdiff.1 hl).1 (Finset.mem_sdiff.1 hl).2
  have ei : ∃ i, i ∈ x ∧ i ∉ x' := by
    by_contra hc
    have hsub : x ⊆ x' := fun l hl => by
      by_contra hl'
      exact hc ⟨l, hl, hl'⟩
    obtain ⟨j, hj, hj'⟩ := Finset.exists_of_ssubset (lt_of_le_of_ne hsub hxx)
    obtain ⟨l, hl⟩ := hX
    exact A2 j hj hj' l hl (hsub (Finset.mem_sdiff.1 hl).1)
  have ej : ∃ j, j ∈ x' ∧ j ∉ x := by
    by_contra hc
    have hsub : x' ⊆ x := fun l hl => by
      by_contra hl'
      exact hc ⟨l, hl, hl'⟩
    obtain ⟨i, hi, hi'⟩ := Finset.exists_of_ssubset (lt_of_le_of_ne hsub (Ne.symm hxx))
    obtain ⟨l, hl⟩ := hX'
    exact A1 i hi hi' l hl (hsub (Finset.mem_sdiff.1 hl).1)
  obtain ⟨i, hi, hi'⟩ := ei
  obtain ⟨j, hj, hj'⟩ := ej
  have B1 : ∀ l ∈ x \ M, insert l (G l) = x := fun l hl =>
    c1 G h1 hMx' HE HN (Finset.mem_sdiff.1 hl).1 (A2 j hj hj' l hl)
  have B2 : ∀ l ∈ x' \ M, insert l (G l) = x' := fun l hl =>
    c1 G h1 hMx HE' HN' (Finset.mem_sdiff.1 hl).1 (A1 i hi hi' l hl)
  have hiX : i ∈ x \ M := Finset.mem_sdiff.2 ⟨hi, fun h => hi' (hMx' h)⟩
  have hjX : j ∈ x' \ M := Finset.mem_sdiff.2 ⟨hj, fun h => hj' (hMx h)⟩
  refine ⟨i, j, hi, hi', hj, hj', ?_, ?_, ?_, ?_, A2 j hj hj', A1 i hi hi'⟩
  · intro l
    constructor
    · intro hl; rw [B1 i hiX, B1 l hl]
    · intro hl
      rw [B1 i hiX] at hl
      have hlx : l ∈ x := by rw [hl]; exact Finset.mem_insert_self l (G l)
      refine Finset.mem_sdiff.2 ⟨hlx, fun hlM => ?_⟩
      have hlx' : l ∈ insert j (G j) := by rw [B2 j hjX]; exact hMx' hlM
      rcases Finset.mem_insert.1 hlx' with h | h
      · exact hj' (h ▸ hlx)
      · have : j ∈ insert l (G l) := Finset.mem_insert_of_mem ((h2 j l).1 h)
        rw [← hl] at this
        exact hj' this
  · intro l
    constructor
    · intro hl; rw [B2 j hjX, B2 l hl]
    · intro hl
      rw [B2 j hjX] at hl
      have hlx : l ∈ x' := by rw [hl]; exact Finset.mem_insert_self l (G l)
      refine Finset.mem_sdiff.2 ⟨hlx, fun hlM => ?_⟩
      have hlx' : l ∈ insert i (G i) := by rw [B1 i hiX]; exact hMx hlM
      rcases Finset.mem_insert.1 hlx' with h | h
      · exact hi' (h ▸ hlx)
      · have : i ∈ insert l (G l) := Finset.mem_insert_of_mem ((h2 i l).1 h)
        rw [← hl] at this
        exact hi' this
  · ext l
    rw [Finset.mem_sdiff, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨a, ha, hla⟩, hlX⟩
      have : l ∈ x := by rw [← B1 a ha]; exact Finset.mem_insert_of_mem hla
      by_contra hlM
      exact hlX (Finset.mem_sdiff.2 ⟨this, hlM⟩)
    · intro hlM
      refine ⟨⟨i, hiX, ?_⟩, fun h => (Finset.mem_sdiff.1 h).2 hlM⟩
      have : l ∈ insert i (G i) := by rw [B1 i hiX]; exact hMx hlM
      rcases Finset.mem_insert.1 this with h | h
      · exact absurd (h ▸ hlM) (Finset.mem_sdiff.1 hiX).2
      · exact h
  · ext l
    rw [Finset.mem_sdiff, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨a, ha, hla⟩, hlX⟩
      have : l ∈ x' := by rw [← B2 a ha]; exact Finset.mem_insert_of_mem hla
      by_contra hlM
      exact hlX (Finset.mem_sdiff.2 ⟨this, hlM⟩)
    · intro hlM
      refine ⟨⟨j, hjX, ?_⟩, fun h => (Finset.mem_sdiff.1 h).2 hlM⟩
      have : l ∈ insert j (G j) := by rw [B2 j hjX]; exact hMx' hlM
      rcases Finset.mem_insert.1 this with h | h
      · exact absurd (h ▸ hlM) (Finset.mem_sdiff.1 hjX).2
      · exact h

theorem inj_core (G : Fin k → Finset (Fin k)) (h1 : ∀ i, i ∉ G i)
    (h2 : ∀ i j, j ∈ G i ↔ i ∈ G j)
    (base : Finset (Finset (Fin k) × Finset (Fin k)))
    (bU : ∀ i, (({i}, ∅) : Finset (Fin k) × Finset (Fin k)) ∈ base)
    (bZ : ∀ i j, i ≠ j → (({i, j}, ∅) : Finset (Fin k) × Finset (Fin k)) ∈ base)
    (bE : ∀ i j, i ≠ j → j ∈ G i → (({i, j}, {i}) : Finset (Fin k) × Finset (Fin k)) ∈ base)
    (bN : ∀ i j, i ≠ j → j ∉ G i →
      (({i, j}, {i, j}) : Finset (Fin k) × Finset (Fin k)) ∈ base)
    (x y x' y' : Finset (Fin k))
    (hxy : ((x \ y) ∪ (y \ x)).Nonempty) (hxy' : ((x' \ y') ∪ (y' \ x')).Nonempty)
    (hn : (x ⊆ y ∨ y ⊆ x) → y ⊆ x) (hn' : (x' ⊆ y' ∨ y' ⊆ x') → y' ⊆ x')
    (HB : ∀ z ∈ base, (x ∩ z.1 = z.2 ∨ y ∩ z.1 = z.2) ↔ (x' ∩ z.1 = z.2 ∨ y' ∩ z.1 = z.2)) :
    ((x = x' ∧ y = y') ∨ (x = y' ∧ y = x')) ∨
    (y' = y ∧ y ⊆ x ∧ y ⊆ x' ∧ ∃ i j : Fin k, i ∈ x ∧ i ∉ x' ∧ j ∈ x' ∧ j ∉ x ∧
      (∀ l, l ∈ x \ y ↔ insert i (G i) = insert l (G l)) ∧
      (∀ l, l ∈ x' \ y ↔ insert j (G j) = insert l (G l)) ∧
      (x \ y).biUnion G \ (x \ y) = y ∧ (x' \ y).biUnion G \ (x' \ y) = y ∧
      (∀ l ∈ x \ y, l ∉ x') ∧ (∀ l ∈ x' \ y, l ∉ x)) := by
  have HU : ∀ i, (i ∉ x ∨ i ∉ y) ↔ (i ∉ x' ∨ i ∉ y') := by
    intro i
    have := HB _ (bU i)
    simp only [ev_u] at this
    exact this
  have HZ : ∀ i j, i ≠ j → (((i ∉ x ∧ j ∉ x) ∨ (i ∉ y ∧ j ∉ y)) ↔
      ((i ∉ x' ∧ j ∉ x') ∨ (i ∉ y' ∧ j ∉ y'))) := by
    intro i j hij
    have := HB _ (bZ i j hij)
    simp only [ev_z] at this
    exact this
  by_cases ha : x ⊆ y ∨ y ⊆ x
  · by_cases hb : x' ⊆ y' ∨ y' ⊆ x'
    · have hyx := hn ha
      have hyx' := hn' hb
      have hyy : y' = y := by
        ext l
        constructor
        · intro hl
          by_contra hl'
          rcases (HU l).1 (Or.inr hl') with h | h
          · exact h (hyx' hl)
          · exact h hl
        · intro hl
          by_contra hl'
          rcases (HU l).2 (Or.inr hl') with h | h
          · exact h (hyx hl)
          · exact h hl
      by_cases hxx : x = x'
      · exact Or.inl (Or.inl ⟨hxx, hyy.symm⟩)
      · right
        have hyx'' : y ⊆ x' := by rw [← hyy]; exact hyx'
        refine ⟨hyy, hyx, hyx'', ?_⟩
        have HE : ∀ i j, i ≠ j → j ∈ G i → (((i ∈ x ∧ j ∉ x) ∨ (i ∈ y ∧ j ∉ y)) ↔
            ((i ∈ x' ∧ j ∉ x') ∨ (i ∈ y ∧ j ∉ y))) := by
          intro i j hij hG
          have := HB _ (bE i j hij hG)
          simp only [ev_e _ hij] at this
          rw [hyy] at this
          exact this
        have HN : ∀ i j, i ≠ j → j ∉ G i → (((i ∈ x ∧ j ∈ x) ∨ (i ∈ y ∧ j ∈ y)) ↔
            ((i ∈ x' ∧ j ∈ x') ∨ (i ∈ y ∧ j ∈ y))) := by
          intro i j hij hG
          have := HB _ (bN i j hij hG)
          simp only [ev_n] at this
          rw [hyy] at this
          exact this
        have hX : (x \ y).Nonempty := by
          rwa [Finset.sdiff_eq_empty_iff_subset.2 hyx, Finset.union_empty] at hxy
        have hX' : (x' \ y).Nonempty := by
          rw [hyy] at hxy'
          rwa [Finset.sdiff_eq_empty_iff_subset.2 hyx'', Finset.union_empty] at hxy'
        exact nest G h1 h2 hyx hyx'' hxx hX hX' HE HN
    · rw [not_or, Finset.not_subset, Finset.not_subset] at hb
      obtain ⟨⟨i0, hi0, hi0'⟩, ⟨j0, hj0, hj0'⟩⟩ := hb
      left
      rcases injA (fun i => (HU i).symm) (fun i j h => (HZ i j h).symm) hi0 hi0' hj0 hj0'
        with h | h
      · exact Or.inl ⟨h.1.symm, h.2.symm⟩
      · exact Or.inr ⟨h.2.symm, h.1.symm⟩
  · rw [not_or, Finset.not_subset, Finset.not_subset] at ha
    obtain ⟨⟨i0, hi0, hi0'⟩, ⟨j0, hj0, hj0'⟩⟩ := ha
    left
    exact injA HU HZ hi0 hi0' hj0 hj0'

end


theorem main {inst : ∀ P : Prop, Decidable P} :
∀ k : Nat,
  let W := Finset (Fin k)
  ∀ G : Fin k → W, (∀ i, i ∉ G i) → (∀ i j, j ∈ G i ↔ i ∈ G j) →
  let pins := (Finset.univ : Finset (W × W)).filter (fun z =>
    (z.1.card = 1 ∨ z.1.card = 2) ∧ z.2 ⊆ z.1)
  let edge := fun (e : W) => ∃ i ∈ e, ∃ j ∈ e, j ∈ G i
  let base := pins.filter (fun z => z.2 = ∅ ∨ (z.1.card = 2 ∧
    ((edge z.1 ∧ z.2.card = 1) ∨ (¬ edge z.1 ∧ z.2 = z.1))))
  let report := fun (P : Finset (W × W)) (R : Finset W) =>
    P.filter (fun z => ∃ w ∈ R, w ∩ z.1 = z.2)
  let cls := fun (i : Fin k) =>
    Finset.univ.filter (fun j => insert i (G i) = insert j (G j))
  let classes := Finset.univ.image cls
  let ext := fun (A : W) => A.biUnion G \ A
  ∀ d budget : Nat, 0 < d →
    let live := classes.filter (fun A => d ≤ A.card)
    let ok := fun (R : Finset W) =>
      ∃ x y : W, R = {x,y} ∧ d ≤ ((x \ y) ∪ (y \ x)).card
    (∃ P : Finset (W × W), P ⊆ pins \ base ∧ P.card ≤ budget ∧
      ∃ read : Finset (W × W) → Finset W → Prop, ∀ R : Finset W, ok R →
        ∀ C : Finset W, read (report (base ∪ P) R) C ↔ (R ∩ C).Nonempty) ↔
    ∃ (S : Finset W) (H : Finset (Finset W)), S ⊆ live ∧
      (∀ A ∈ live, ((live \ S).filter (fun B => ext B = ext A)).card = 1) ∧
      (∀ e ∈ H, e.card = 2 ∧ e ⊆ S ∧
        ∀ A ∈ e, ∀ B ∈ e, A ≠ B → B ⊆ ext A) ∧
      (∀ e ∈ H, ∀ f ∈ H, e ≠ f → Disjoint e f) ∧ S.card ≤ budget + H.card := by
  intro k W G h1 h2 pins edge base report cls classes ext d budget hd live ok
  have hcls : ∀ i j, j ∈ cls i ↔ insert i (G i) = insert j (G j) := by
    intro i j
    simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
  have hlive : ∀ A, A ∈ live ↔ (∃ a, cls a = A) ∧ d ≤ A.card := by
    intro A
    simp only [live, classes, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  have hpins : ∀ z : W × W, z ∈ pins ↔ (z.1.card = 1 ∨ z.1.card = 2) ∧ z.2 ⊆ z.1 := by
    intro z
    simp only [pins, Finset.mem_filter, Finset.mem_univ, true_and]
  have hbase : ∀ z : W × W, z ∈ base ↔ z ∈ pins ∧ (z.2 = ∅ ∨ (z.1.card = 2 ∧
      (((∃ i ∈ z.1, ∃ j ∈ z.1, j ∈ G i) ∧ z.2.card = 1) ∨
        (¬ (∃ i ∈ z.1, ∃ j ∈ z.1, j ∈ G i) ∧ z.2 = z.1)))) := by
    intro z
    simp only [base, edge, Finset.mem_filter]
  have hrep : ∀ (Q : Finset (W × W)) (R : Finset W) (z : W × W),
      z ∈ report Q R ↔ z ∈ Q ∧ ∃ w ∈ R, w ∩ z.1 = z.2 := by
    intro Q R z
    simp only [report, Finset.mem_filter]
  have hsat2 : ∀ (x y : W) (z : W × W),
      (∃ w ∈ ({x, y} : Finset W), w ∩ z.1 = z.2) ↔ (x ∩ z.1 = z.2 ∨ y ∩ z.1 = z.2) := by
    intro x y z
    simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
  have bU : ∀ i : Fin k, (({i}, ∅) : Finset (Fin k) × Finset (Fin k)) ∈ base := by
    intro i
    rw [hbase, hpins]
    exact ⟨⟨Or.inl (Finset.card_singleton i), Finset.empty_subset _⟩, Or.inl rfl⟩
  have bZ : ∀ i j : Fin k, i ≠ j → (({i, j}, ∅) : Finset (Fin k) × Finset (Fin k)) ∈ base := by
    intro i j hij
    rw [hbase, hpins]
    exact ⟨⟨Or.inr (Finset.card_pair hij), Finset.empty_subset _⟩, Or.inl rfl⟩
  have bE : ∀ i j : Fin k, i ≠ j → j ∈ G i →
      (({i, j}, {i}) : Finset (Fin k) × Finset (Fin k)) ∈ base := by
    intro i j hij hG
    rw [hbase, hpins]
    refine ⟨⟨Or.inr (Finset.card_pair hij), ?_⟩, Or.inr ⟨Finset.card_pair hij, Or.inl
      ⟨⟨i, Finset.mem_insert_self _ _, j, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
        hG⟩, Finset.card_singleton i⟩⟩⟩
    exact Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)
  have bN : ∀ i j : Fin k, i ≠ j → j ∉ G i →
      (({i, j}, {i, j}) : Finset (Fin k) × Finset (Fin k)) ∈ base := by
    intro i j hij hG
    rw [hbase, hpins]
    refine ⟨⟨Or.inr (Finset.card_pair hij), subset_refl _⟩,
      Or.inr ⟨Finset.card_pair hij, Or.inr ⟨?_, rfl⟩⟩⟩
    show ¬ ∃ a ∈ ({i, j} : Finset (Fin k)), ∃ b ∈ ({i, j} : Finset (Fin k)), b ∈ G a
    rw [edge2 G h1 h2]
    exact hG
  have hcl : ∀ A ∈ live, ∃ a, cls a = A ∧ d ≤ A.card := by
    intro A hA
    obtain ⟨⟨a, ha⟩, hd'⟩ := (hlive A).1 hA
    exact ⟨a, ha, hd'⟩
  have norm : ∀ R, ok R → ∃ x y : W, R = {x, y} ∧ d ≤ ((x \ y) ∪ (y \ x)).card ∧
      ((x ⊆ y ∨ y ⊆ x) → y ⊆ x) := by
    rintro R ⟨x, y, rfl, hdR⟩
    by_cases hc : x ⊆ y ∧ ¬ y ⊆ x
    · refine ⟨y, x, Finset.pair_comm x y, ?_, fun _ => hc.1⟩
      rw [Finset.union_comm]; exact hdR
    · refine ⟨x, y, rfl, hdR, ?_⟩
      rintro (h | h)
      · by_contra h'; exact hc ⟨h, h'⟩
      · exact h
  constructor
  · rintro ⟨P, hP, hPc, read, hread⟩
    have hPp : ∀ z ∈ P, z ∈ pins ∧ z ∉ base := fun z hz => Finset.mem_sdiff.1 (hP hz)
    have k1 : ∀ A ∈ live, ∀ B ∈ live, A ≠ B → ext A = ext B →
        (∃ z ∈ P, ¬ (ext A ∩ z.1 = z.2) ∧ (ext A ∪ A) ∩ z.1 = z.2) ∨
        (∃ z ∈ P, ¬ (ext B ∩ z.1 = z.2) ∧ (ext B ∪ B) ∩ z.1 = z.2) := by
      intro A hA B hB hAB hAB'
      obtain ⟨a, rfl, hdA⟩ := hcl A hA
      obtain ⟨b, rfl, hdB⟩ := hcl B hB
      have dA : ∀ l ∈ cls a, l ∉ ext (cls a) := fun l hl hl' => (Finset.mem_sdiff.1 hl').2 hl
      have dB : ∀ l ∈ cls b, l ∉ ext (cls a) := by
        rw [hAB']; exact fun l hl hl' => (Finset.mem_sdiff.1 hl').2 hl
      have okA : ok {ext (cls a), ext (cls a) ∪ cls a} :=
        ⟨_, _, rfl, by rw [symd _ _ dA]; exact hdA⟩
      have okB : ok {ext (cls a), ext (cls a) ∪ cls b} :=
        ⟨_, _, rfl, by rw [symd _ _ dB]; exact hdB⟩
      have hAne : (cls a).Nonempty := ⟨a, (hcls a a).2 rfl⟩
      have hsep := pair_sep (ext (cls a)) (cls a) (cls b) dA dB hAne hAB
      have hne : report (base ∪ P) {ext (cls a), ext (cls a) ∪ cls a} ≠
          report (base ∪ P) {ext (cls a), ext (cls a) ∪ cls b} := by
        intro heq
        have e1 := hread _ okA {ext (cls a) ∪ cls a}
        have e2 := hread _ okB {ext (cls a) ∪ cls a}
        rw [heq, e2] at e1
        obtain ⟨w, hw⟩ := e1.2 ⟨ext (cls a) ∪ cls a, by simp⟩
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with ⟨rfl | rfl, h⟩
        · exact hsep.1 h.symm
        · exact hsep.2 h.symm
      obtain ⟨z, hz⟩ : ∃ z, ¬ (z ∈ report (base ∪ P) {ext (cls a), ext (cls a) ∪ cls a} ↔
          z ∈ report (base ∪ P) {ext (cls a), ext (cls a) ∪ cls b}) := by
        by_contra hc
        apply hne
        ext z
        by_contra hz
        exact hc ⟨z, hz⟩
      rw [hrep, hrep, hsat2, hsat2] at hz
      have hzb : z ∉ base := by
        intro hzb
        apply hz
        have hb := ((hbase z).1 hzb).2
        have iA' : (ext (cls a) ∪ cls a) ∩ z.1 = z.2 → ext (cls a) ∩ z.1 = z.2 :=
          base_inv hcls h1 h2 a z.1 z.2 hb
        have iB' : (ext (cls a) ∪ cls b) ∩ z.1 = z.2 → ext (cls a) ∩ z.1 = z.2 := by
          rw [hAB']; exact base_inv hcls h1 h2 b z.1 z.2 hb
        constructor
        · rintro ⟨hm, h | h⟩
          · exact ⟨hm, Or.inl h⟩
          · exact ⟨hm, Or.inl (iA' h)⟩
        · rintro ⟨hm, h | h⟩
          · exact ⟨hm, Or.inl h⟩
          · exact ⟨hm, Or.inl (iB' h)⟩
      have hzbp : z ∈ base ∪ P := by
        by_contra hc
        apply hz
        exact ⟨fun h => absurd h.1 hc, fun h => absurd h.1 hc⟩
      have hzP : z ∈ P := (Finset.mem_union.1 hzbp).resolve_left hzb
      by_cases hM : ext (cls a) ∩ z.1 = z.2
      · exfalso
        apply hz
        exact ⟨fun h => ⟨h.1, Or.inl hM⟩, fun h => ⟨h.1, Or.inl hM⟩⟩
      · by_cases hA' : (ext (cls a) ∪ cls a) ∩ z.1 = z.2
        · exact Or.inl ⟨z, hzP, hM, hA'⟩
        · right
          refine ⟨z, hzP, ?_, ?_⟩
          · rw [← hAB']; exact hM
          · rw [← hAB']
            by_contra hB'
            apply hz
            constructor
            · rintro ⟨-, h | h⟩
              · exact absurd h hM
              · exact absurd h hA'
            · rintro ⟨-, h | h⟩
              · exact absurd h hM
              · exact absurd h hB'
    have k2 : ∀ z ∈ P, ∀ A ∈ live, ∀ B ∈ live,
        (¬ (ext A ∩ z.1 = z.2) ∧ (ext A ∪ A) ∩ z.1 = z.2) →
        (¬ (ext B ∩ z.1 = z.2) ∧ (ext B ∪ B) ∩ z.1 = z.2) → A ≠ B → B ⊆ ext A := by
      intro z _ A hA B hB sA sB hAB
      obtain ⟨a, rfl, -⟩ := hcl A hA
      obtain ⟨b, rfl, -⟩ := hcl B hB
      exact serve_adj hcls h2 sB.2 sB.1 sA.2 hAB
    have k3 : ∀ z ∈ P, ∀ A ∈ live, ∀ B ∈ live, ∀ C ∈ live,
        (¬ (ext A ∩ z.1 = z.2) ∧ (ext A ∪ A) ∩ z.1 = z.2) →
        (¬ (ext B ∩ z.1 = z.2) ∧ (ext B ∪ B) ∩ z.1 = z.2) →
        (¬ (ext C ∩ z.1 = z.2) ∧ (ext C ∪ C) ∩ z.1 = z.2) → A = B ∨ A = C ∨ B = C := by
      intro z hz A hA B hB C hC sA sB sC
      obtain ⟨a, rfl, -⟩ := hcl A hA
      obtain ⟨b, rfl, -⟩ := hcl B hB
      obtain ⟨c, rfl, -⟩ := hcl C hC
      have hzp := (hpins z).1 (hPp z hz).1
      exact serve_three hcls (le2 _ hzp.1) hzp.2 sA.2 sA.1 sB.2 sB.1 sC.2 sC.1
    obtain ⟨S, H, hS1, hS2, hS3, hS4, hS5⟩ := gen live P ext
      (fun z A => ¬ (ext A ∩ z.1 = z.2) ∧ (ext A ∪ A) ∩ z.1 = z.2) (fun A B => B ⊆ ext A)
      (∅ : Finset (Fin k)) ((∅, ∅) : Finset (Fin k) × Finset (Fin k)) k1 k2 k3
    exact ⟨S, H, hS1, hS2, hS3, hS4, le_trans hS5 (Nat.add_le_add_right hPc _)⟩
  · rintro ⟨S, H, hSl, hS1, hH, hHd, hSc⟩
    let tok : Finset (Fin k) → Finset (Fin k) := fun A =>
      if h : Finset.Nonempty A then {Finset.min' A h} else ∅
    have htok : ∀ A : Finset (Fin k), tok A ⊆ A := by
      intro A l hl
      by_cases h : Finset.Nonempty A
      · have e : tok A = {Finset.min' A h} := dif_pos h
        rw [e, Finset.mem_singleton] at hl
        rw [hl]; exact Finset.min'_mem A h
      · have e : tok A = ∅ := dif_neg h
        rw [e] at hl
        exact absurd hl (Finset.notMem_empty l)
    have htok1 : ∀ A : Finset (Fin k), Finset.Nonempty A → ∃ a ∈ A, tok A = {a} := fun A h =>
      ⟨Finset.min' A h, Finset.min'_mem A h, dif_pos h⟩
    have hSne : ∀ A ∈ S, Finset.Nonempty A := by
      intro A hA
      obtain ⟨a, rfl, -⟩ := hcl A (hSl hA)
      exact ⟨a, (hcls a a).2 rfl⟩
    obtain ⟨U, hU⟩ : ∃ U : Finset W, ∀ A, A ∈ U ↔ A ∈ S ∧ ∀ e ∈ H, A ∉ e :=
      ⟨S.filter (fun A => ∀ e ∈ H, A ∉ e), fun A => Finset.mem_filter⟩
    let P : Finset (W × W) := H.image (fun e => (e.biUnion tok, e.biUnion tok)) ∪
      U.image (fun A => (tok A, tok A))
    have hpin1 : ∀ a : Fin k, (({a}, {a}) : Finset (Fin k) × Finset (Fin k)) ∈ pins \ base := by
      intro a
      rw [Finset.mem_sdiff, hbase, hpins]
      refine ⟨⟨Or.inl (Finset.card_singleton a), subset_refl _⟩, ?_⟩
      rintro ⟨-, h | ⟨h, -⟩⟩
      · exact Finset.singleton_ne_empty a h
      · exact ne12 ((Finset.card_singleton a).symm.trans h)
    have hpin2 : ∀ a b : Fin k, a ≠ b → b ∈ G a →
        (({a, b}, {a, b}) : Finset (Fin k) × Finset (Fin k)) ∈ pins \ base := by
      intro a b hab hG
      rw [Finset.mem_sdiff, hbase, hpins]
      refine ⟨⟨Or.inr (Finset.card_pair hab), subset_refl _⟩, ?_⟩
      rintro ⟨-, h | ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩⟩
      · exact Finset.insert_ne_empty a {b} h
      · exact ne21 ((Finset.card_pair hab).symm.trans h)
      · exact h ⟨a, Finset.mem_insert_self a _, b,
          Finset.mem_insert_of_mem (Finset.mem_singleton_self b), hG⟩
    have hPsub : P ⊆ pins \ base := by
      intro z hz
      rcases Finset.mem_union.1 hz with hz | hz
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hz
        obtain ⟨hc2, heS, hadj⟩ := hH e he
        obtain ⟨A1, B1, hne, rfl⟩ := Finset.card_eq_two.1 hc2
        have hA1 : A1 ∈ S := heS (Finset.mem_insert_self _ _)
        have hB1 : B1 ∈ S := heS (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        obtain ⟨a1, ha1, ta1⟩ := htok1 A1 (hSne A1 hA1)
        obtain ⟨b1, hb1, tb1⟩ := htok1 B1 (hSne B1 hB1)
        have hBA : B1 ⊆ ext A1 := hadj A1 (Finset.mem_insert_self _ _) B1
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hne
        obtain ⟨c, hc, -⟩ := hcl A1 (hSl hA1)
        have hb1e : b1 ∈ ext A1 := hBA hb1
        have hab : a1 ≠ b1 := fun h => (Finset.mem_sdiff.1 hb1e).2 (h ▸ ha1)
        have hG : b1 ∈ G a1 := by
          rw [← hc] at ha1 hb1e
          exact cl_adj hcls ha1 hb1e
        have hT : ({A1, B1} : Finset W).biUnion tok = {a1, b1} := by
          rw [Finset.biUnion_insert, Finset.singleton_biUnion, ta1, tb1]
          exact (Finset.insert_eq a1 {b1}).symm
        rw [hT]
        exact hpin2 a1 b1 hab hG
      · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hz
        obtain ⟨a1, -, ta1⟩ := htok1 A (hSne A ((hU A).1 hA).1)
        rw [ta1]
        exact hpin1 a1
    have hPc : P.card ≤ budget := by
      have h1' := Finset.card_union_le (H.image (fun e => (e.biUnion tok, e.biUnion tok)))
        (U.image (fun A => (tok A, tok A)))
      have h2' := Finset.card_image_le (s := H) (f := fun e => (e.biUnion tok, e.biUnion tok))
      have h3' := Finset.card_image_le (s := U) (f := fun A => (tok A, tok A))
      have h4' := gen3 S U H hU (fun e he => ⟨(hH e he).1, (hH e he).2.1⟩) hHd
      exact arith1 _ _ _ _ _ (le_trans h1' (Nat.add_le_add h2' h3')) h4' hSc
    have serve : ∀ A ∈ S, ∃ T : Finset (Fin k),
        ((T, T) : Finset (Fin k) × Finset (Fin k)) ∈ P ∧ T ⊆ ext A ∪ A ∧ (T ∩ A).Nonempty := by
      intro A hA
      obtain ⟨a, ha, ta⟩ := htok1 A (hSne A hA)
      by_cases hm : ∃ e ∈ H, A ∈ e
      · obtain ⟨e, he, hAe⟩ := hm
        refine ⟨e.biUnion tok, Finset.mem_union_left _ (Finset.mem_image_of_mem _ he), ?_, ?_⟩
        · intro l hl
          obtain ⟨B, hB, hlB⟩ := Finset.mem_biUnion.1 hl
          have hlB' := htok B hlB
          by_cases hBA : B = A
          · rw [hBA] at hlB'; exact Finset.mem_union_right _ hlB'
          · exact Finset.mem_union_left _ ((hH e he).2.2 A hAe B hB (Ne.symm hBA) hlB')
        · refine ⟨a, Finset.mem_inter.2 ⟨Finset.mem_biUnion.2 ⟨A, hAe, ?_⟩, ha⟩⟩
          rw [ta]; exact Finset.mem_singleton_self a
      · refine ⟨tok A, Finset.mem_union_right _ (Finset.mem_image_of_mem _
          ((hU A).2 ⟨hA, fun e he hAe => hm ⟨e, he, hAe⟩⟩)), ?_, ?_⟩
        · exact fun l hl => Finset.mem_union_right _ (htok A hl)
        · refine ⟨a, Finset.mem_inter.2 ⟨?_, ha⟩⟩
          rw [ta]; exact Finset.mem_singleton_self a
    have INJ : ∀ R R', ok R → ok R' → report (base ∪ P) R = report (base ∪ P) R' → R = R' := by
      intro R R' hR hR' heq
      obtain ⟨x, y, rfl, hdR, hn⟩ := norm R hR
      obtain ⟨x', y', rfl, hdR', hn'⟩ := norm R' hR'
      have HS : ∀ z ∈ base ∪ P,
          (x ∩ z.1 = z.2 ∨ y ∩ z.1 = z.2) ↔ (x' ∩ z.1 = z.2 ∨ y' ∩ z.1 = z.2) := by
        intro z hz
        have := Finset.ext_iff.1 heq z
        rw [hrep, hrep, hsat2, hsat2] at this
        exact ⟨fun h => (this.1 ⟨hz, h⟩).2, fun h => (this.2 ⟨hz, h⟩).2⟩
      have ne1 : ((x \ y) ∪ (y \ x)).Nonempty := Finset.card_pos.1 (lt_of_lt_of_le hd hdR)
      have ne2 : ((x' \ y') ∪ (y' \ x')).Nonempty := Finset.card_pos.1 (lt_of_lt_of_le hd hdR')
      rcases inj_core G h1 h2 base bU bZ bE bN x y x' y' ne1 ne2 hn hn'
        (fun z hz => HS z (Finset.mem_union_left _ hz)) with h | h
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Finset.pair_comm _ _
      · exfalso
        obtain ⟨hyy, hyx, hyx', i, j, hi, hi', hj, hj', hX, hX', heX, heX', hA1, hA2⟩ := h
        have eX : x \ y = cls i := Finset.ext (fun l => (hX l).trans (hcls i l).symm)
        have eX' : x' \ y = cls j := Finset.ext (fun l => (hX' l).trans (hcls j l).symm)
        have hcard : ((x \ y) ∪ (y \ x)) = x \ y := by
          rw [Finset.sdiff_eq_empty_iff_subset.2 hyx, Finset.union_empty]
        have hcard' : ((x' \ y') ∪ (y' \ x')) = x' \ y := by
          rw [hyy, Finset.sdiff_eq_empty_iff_subset.2 hyx', Finset.union_empty]
        have hXl : x \ y ∈ live := (hlive _).2 ⟨⟨i, eX.symm⟩, by rw [← hcard]; exact hdR⟩
        have hXl' : x' \ y ∈ live := (hlive _).2 ⟨⟨j, eX'.symm⟩, by rw [← hcard']; exact hdR'⟩
        have hXX : x \ y ≠ x' \ y := by
          intro h
          have : i ∈ x \ y := Finset.mem_sdiff.2 ⟨hi, fun hy => hi' (hyx' hy)⟩
          rw [h] at this
          exact hi' (Finset.mem_sdiff.1 this).1
        have hee : ext (x' \ y) = ext (x \ y) := heX'.trans heX.symm
        have hXS : x \ y ∈ S ∨ x' \ y ∈ S := by
          by_contra hc
          rw [not_or] at hc
          have hsub : ({x \ y, x' \ y} : Finset W) ⊆
              (live \ S).filter (fun B => ext B = ext (x \ y)) := by
            intro B hB
            rw [Finset.mem_insert, Finset.mem_singleton] at hB
            rw [Finset.mem_filter, Finset.mem_sdiff]
            rcases hB with rfl | rfl
            · exact ⟨⟨hXl, hc.1⟩, rfl⟩
            · exact ⟨⟨hXl', hc.2⟩, hee⟩
          have := Finset.card_le_card hsub
          rw [Finset.card_pair hXX, hS1 _ hXl] at this
          exact nle21 this
        rcases hXS with hXS | hXS
        · obtain ⟨T, hTP, hTsub, ⟨l, hl⟩⟩ := serve _ hXS
          have hc := HS (T, T) (Finset.mem_union_right _ hTP)
          dsimp only at hc
          have hTx : x ∩ T = T := by
            rw [Finset.inter_eq_right]
            intro m hm
            rcases Finset.mem_union.1 (hTsub hm) with h | h
            · have : m ∈ y := by rw [← heX]; exact h
              exact hyx this
            · exact (Finset.mem_sdiff.1 h).1
          have hlT := (Finset.mem_inter.1 hl).1
          have hlX := (Finset.mem_inter.1 hl).2
          rcases hc.1 (Or.inl hTx) with h | h
          · exact hA1 l hlX ((Finset.inter_eq_right.1 h) hlT)
          · rw [hyy] at h
            exact (Finset.mem_sdiff.1 hlX).2 ((Finset.inter_eq_right.1 h) hlT)
        · obtain ⟨T, hTP, hTsub, ⟨l, hl⟩⟩ := serve _ hXS
          have hc := HS (T, T) (Finset.mem_union_right _ hTP)
          dsimp only at hc
          have hTx : x' ∩ T = T := by
            rw [Finset.inter_eq_right]
            intro m hm
            rcases Finset.mem_union.1 (hTsub hm) with h | h
            · have : m ∈ y := by rw [← heX']; exact h
              exact hyx' this
            · exact (Finset.mem_sdiff.1 h).1
          have hlT := (Finset.mem_inter.1 hl).1
          have hlX := (Finset.mem_inter.1 hl).2
          rcases hc.2 (Or.inl hTx) with h | h
          · exact hA2 l hlX ((Finset.inter_eq_right.1 h) hlT)
          · exact (Finset.mem_sdiff.1 hlX).2 ((Finset.inter_eq_right.1 h) hlT)
    refine ⟨P, hPsub, hPc,
      fun Q C => ∃ R', ok R' ∧ report (base ∪ P) R' = Q ∧ (R' ∩ C).Nonempty, ?_⟩
    intro R hR C
    constructor
    · rintro ⟨R', hR', heq, hne⟩
      rw [INJ R' R hR' hR heq] at hne
      exact hne
    · intro hne
      exact ⟨R, hR, rfl, hne⟩

end PEqualNP.Outside.L_lib_2062

theorem PEqualNP.Outside.L_lib_2062 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k : Nat,
  let W := Finset (Fin k)
  ∀ G : Fin k → W, (∀ i, i ∉ G i) → (∀ i j, j ∈ G i ↔ i ∈ G j) →
  let pins := (Finset.univ : Finset (W × W)).filter (fun z =>
    (z.1.card = 1 ∨ z.1.card = 2) ∧ z.2 ⊆ z.1)
  let edge := fun (e : W) => ∃ i ∈ e, ∃ j ∈ e, j ∈ G i
  let base := pins.filter (fun z => z.2 = ∅ ∨ (z.1.card = 2 ∧
    ((edge z.1 ∧ z.2.card = 1) ∨ (¬ edge z.1 ∧ z.2 = z.1))))
  let report := fun (P : Finset (W × W)) (R : Finset W) =>
    P.filter (fun z => ∃ w ∈ R, w ∩ z.1 = z.2)
  let cls := fun (i : Fin k) =>
    Finset.univ.filter (fun j => insert i (G i) = insert j (G j))
  let classes := Finset.univ.image cls
  let ext := fun (A : W) => A.biUnion G \ A
  ∀ d budget : Nat, 0 < d →
    let live := classes.filter (fun A => d ≤ A.card)
    let ok := fun (R : Finset W) =>
      ∃ x y : W, R = {x,y} ∧ d ≤ ((x \ y) ∪ (y \ x)).card
    (∃ P : Finset (W × W), P ⊆ pins \ base ∧ P.card ≤ budget ∧
      ∃ read : Finset (W × W) → Finset W → Prop, ∀ R : Finset W, ok R →
        ∀ C : Finset W, read (report (base ∪ P) R) C ↔ (R ∩ C).Nonempty) ↔
    ∃ (S : Finset W) (H : Finset (Finset W)), S ⊆ live ∧
      (∀ A ∈ live, ((live \ S).filter (fun B => ext B = ext A)).card = 1) ∧
      (∀ e ∈ H, e.card = 2 ∧ e ⊆ S ∧
        ∀ A ∈ e, ∀ B ∈ e, A ≠ B → B ⊆ ext A) ∧
      (∀ e ∈ H, ∀ f ∈ H, e ≠ f → Disjoint e f) ∧ S.card ≤ budget + H.card :=
  PEqualNP.Outside.L_lib_2062.main (inst := Classical.propDecidable)
