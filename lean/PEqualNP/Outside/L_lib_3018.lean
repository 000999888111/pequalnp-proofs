import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace PEqualNP.Outside.L_lib_3018

def isMatch {a b : Nat} (M : Finset (Fin a × Fin b)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e.1 = f.1 ∨ e.2 = f.2 → e = f

def ends {a b : Nat} (m : Finset (Fin a × Fin b)) : Finset (Fin a) × Finset (Fin b) :=
  (m.image Prod.fst, m.image Prod.snd)

noncomputable def cnt {a b : Nat} (E : Finset (Fin a × Fin b)) : Nat := by
  classical
  exact ((E.powerset.filter isMatch).image ends).card

def recM {a b : Nat} (M : Finset (Fin a × Fin b)) (p : Finset (Fin a) × Finset (Fin b)) :
    Finset (Fin a × Fin b) :=
  M.filter (fun f => f.1 ∈ p.1 ∧ f.2 ∈ p.2)

def Ldef {a b : Nat} (M : Finset (Fin a × Fin b)) (p : Finset (Fin a) × Finset (Fin b)) :
    Finset (Fin a) :=
  p.1 \ (recM M p).image Prod.fst

def Rdef {a b : Nat} (M : Finset (Fin a × Fin b)) (p : Finset (Fin a) × Finset (Fin b)) :
    Finset (Fin b) :=
  p.2 \ (recM M p).image Prod.snd

lemma recM_sub {a b : Nat} {M N : Finset (Fin a × Fin b)} (hM : isMatch M) (hNM : N ⊆ M) :
    recM M (ends N) = N := by
  ext f
  simp only [recM, ends, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hfM, ⟨g, hgN, hgf⟩, _⟩
    have := hM g (hNM hgN) f hfM (Or.inl hgf)
    rwa [← this]
  · intro hfN
    exact ⟨hNM hfN, ⟨f, hfN, rfl⟩, ⟨f, hfN, rfl⟩⟩

lemma Ldef_sub {a b : Nat} {M N : Finset (Fin a × Fin b)} (hM : isMatch M) (hNM : N ⊆ M) :
    Ldef M (ends N) = ∅ := by
  rw [Ldef, recM_sub hM hNM]; exact Finset.sdiff_self _

lemma recM_insert_extra {a b : Nat} {M N : Finset (Fin a × Fin b)} {e : Fin a × Fin b}
    (hM : isMatch M) (heM : e ∉ M) (hNM : N ⊆ M.filter (fun f => f.1 ≠ e.1 ∧ f.2 ≠ e.2)) :
    recM M (ends (insert e N)) = N := by
  ext f
  rw [recM, Finset.mem_filter]
  simp only [ends, Finset.mem_image, Finset.mem_insert]
  constructor
  · rintro ⟨hfM, ⟨g1, hg1, h1⟩, ⟨g2, hg2, h2⟩⟩
    rcases hg1 with hg1e | hg1N <;> rcases hg2 with hg2e | hg2N
    · rw [hg1e] at h1; rw [hg2e] at h2
      have : e = f := Prod.ext h1 h2
      exact absurd (this ▸ hfM) heM
    · have hg2M : g2 ∈ M := (Finset.mem_filter.mp (hNM hg2N)).1
      have := hM g2 hg2M f hfM (Or.inr h2)
      rwa [← this]
    · have hg1M : g1 ∈ M := (Finset.mem_filter.mp (hNM hg1N)).1
      have := hM g1 hg1M f hfM (Or.inl h1)
      rwa [← this]
    · have hg1M : g1 ∈ M := (Finset.mem_filter.mp (hNM hg1N)).1
      have := hM g1 hg1M f hfM (Or.inl h1)
      rwa [← this]
  · intro hfN
    have hfM : f ∈ M := (Finset.mem_filter.mp (hNM hfN)).1
    exact ⟨hfM, ⟨f, Or.inr hfN, rfl⟩, ⟨f, Or.inr hfN, rfl⟩⟩

lemma Ldef_insert_extra {a b : Nat} {M N : Finset (Fin a × Fin b)} {e : Fin a × Fin b}
    (hM : isMatch M) (heM : e ∉ M) (hNM : N ⊆ M.filter (fun f => f.1 ≠ e.1 ∧ f.2 ≠ e.2)) :
    Ldef M (ends (insert e N)) = {e.1} := by
  rw [Ldef, recM_insert_extra hM heM hNM]
  ext x
  simp only [ends, Finset.mem_sdiff, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨g, rfl | hgN, rfl⟩, hnot⟩
    · rfl
    · exact absurd ⟨g, hgN, rfl⟩ hnot
  · rintro rfl
    refine ⟨⟨e, Or.inl rfl, rfl⟩, ?_⟩
    rintro ⟨g, hgN, hge⟩
    exact (Finset.mem_filter.mp (hNM hgN)).2.1 hge

lemma Rdef_insert_extra {a b : Nat} {M N : Finset (Fin a × Fin b)} {e : Fin a × Fin b}
    (hM : isMatch M) (heM : e ∉ M) (hNM : N ⊆ M.filter (fun f => f.1 ≠ e.1 ∧ f.2 ≠ e.2)) :
    Rdef M (ends (insert e N)) = {e.2} := by
  rw [Rdef, recM_insert_extra hM heM hNM]
  ext y
  simp only [ends, Finset.mem_sdiff, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨g, rfl | hgN, rfl⟩, hnot⟩
    · rfl
    · exact absurd ⟨g, hgN, rfl⟩ hnot
  · rintro rfl
    refine ⟨⟨e, Or.inl rfl, rfl⟩, ?_⟩
    rintro ⟨g, hgN, hge⟩
    exact (Finset.mem_filter.mp (hNM hgN)).2.2 hge

lemma t_le_two {a b : Nat} {M : Finset (Fin a × Fin b)} (hM : isMatch M) (e : Fin a × Fin b) :
    (M.filter (fun f => f.1 = e.1 ∨ f.2 = e.2)).card ≤ 2 := by
  have hun : M.filter (fun f => f.1 = e.1 ∨ f.2 = e.2) =
      M.filter (fun f => f.1 = e.1) ∪ M.filter (fun f => f.2 = e.2) := by
    ext f; simp only [Finset.mem_filter, Finset.mem_union]; tauto
  have h1 : (M.filter (fun f => f.1 = e.1)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    exact hM x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
      (Or.inl ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm))
  have h2 : (M.filter (fun f => f.2 = e.2)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    exact hM x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
      (Or.inr ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm))
  rw [hun]
  have := Finset.card_union_le (M.filter (fun f => f.1 = e.1)) (M.filter (fun f => f.2 = e.2))
  omega

lemma isMatch_sub {a b : Nat} {M N : Finset (Fin a × Fin b)} (hM : isMatch M) (hNM : N ⊆ M) :
    isMatch N :=
  fun e he f hf h => hM e (hNM he) f (hNM hf) h

lemma isMatch_insert_extra {a b : Nat} {M N : Finset (Fin a × Fin b)} {e : Fin a × Fin b}
    (hM : isMatch M) (hNM : N ⊆ M.filter (fun f => f.1 ≠ e.1 ∧ f.2 ≠ e.2)) :
    isMatch (insert e N) := by
  intro x hx y hy hxy
  rcases Finset.mem_insert.mp hx with rfl | hxN <;> rcases Finset.mem_insert.mp hy with rfl | hyN
  · rfl
  · have h := (Finset.mem_filter.mp (hNM hyN)).2
    rcases hxy with h1 | h2
    · exact absurd h1.symm h.1
    · exact absurd h2.symm h.2
  · have h := (Finset.mem_filter.mp (hNM hxN)).2
    rcases hxy with h1 | h2
    · exact absurd h1 h.1
    · exact absurd h2 h.2
  · exact hM x (Finset.mem_filter.mp (hNM hxN)).1 y (Finset.mem_filter.mp (hNM hyN)).1 hxy

lemma core_decomp {a b : Nat} (E M : Finset (Fin a × Fin b)) (hME : M ⊆ E) (hM : isMatch M) :
    let k := M.card
    let t := fun e : Fin a × Fin b => (M.filter (fun f => f.1 = e.1 ∨ f.2 = e.2)).card
    let F0 := M.powerset.image ends
    let Me (e : Fin a × Fin b) := M.filter (fun f => f.1 ≠ e.1 ∧ f.2 ≠ e.2)
    let Fe (e : Fin a × Fin b) := (Me e).powerset.image (fun N => ends (insert e N))
    F0.card = 2 ^ k ∧
    (∀ e ∈ E \ M, (Fe e).card = 2 ^ (k - t e)) ∧
    (∀ e ∈ E \ M, Disjoint F0 (Fe e)) ∧
    (∀ e1 ∈ E \ M, ∀ e2 ∈ E \ M, e1 ≠ e2 → Disjoint (Fe e1) (Fe e2)) ∧
    (F0 ∪ (E \ M).biUnion Fe).card = 2 ^ k + ∑ e ∈ E \ M, 2 ^ (k - t e) ∧
    (F0 ∪ (E \ M).biUnion Fe) ⊆ (by classical exact (E.powerset.filter isMatch).image ends) := by
  classical
  intro k t F0 Me Fe
  have hF0_card : F0.card = 2 ^ k := by
    rw [Finset.card_image_of_injOn, Finset.card_powerset]
    intro N1 h1 N2 h2 heq
    have := congrArg (recM M) heq
    rwa [recM_sub hM (Finset.mem_powerset.mp h1), recM_sub hM (Finset.mem_powerset.mp h2)] at this
  have hFe_card : ∀ e ∈ E \ M, (Fe e).card = 2 ^ (k - t e) := by
    intro e he
    have heM : e ∉ M := (Finset.mem_sdiff.mp he).2
    have hMe_card : (Me e).card = k - t e := by
      have hpart := Finset.card_filter_add_card_filter_not (s := M) (fun f => f.1 = e.1 ∨ f.2 = e.2)
      have heq : M.filter (fun f => ¬(f.1 = e.1 ∨ f.2 = e.2)) = Me e := by
        ext f; simp only [Me, Finset.mem_filter, not_or]
      rw [heq] at hpart
      dsimp [k, t]; omega
    rw [Finset.card_image_of_injOn, Finset.card_powerset, hMe_card]
    intro N1 h1 N2 h2 heq
    have := congrArg (recM M) heq
    rwa [recM_insert_extra hM heM (Finset.mem_powerset.mp h1),
      recM_insert_extra hM heM (Finset.mem_powerset.mp h2)] at this
  have hdisj0 : ∀ e ∈ E \ M, Disjoint F0 (Fe e) := by
    intro e he
    have heM : e ∉ M := (Finset.mem_sdiff.mp he).2
    rw [Finset.disjoint_left]
    intro p hp0 hpe
    obtain ⟨N1, hN1, rfl⟩ := Finset.mem_image.mp hp0
    obtain ⟨N2, hN2, heq⟩ := Finset.mem_image.mp hpe
    have hL := congrArg (Ldef M) heq
    rw [Ldef_sub hM (Finset.mem_powerset.mp hN1),
      Ldef_insert_extra hM heM (Finset.mem_powerset.mp hN2)] at hL
    exact Finset.singleton_ne_empty e.1 hL
  have hdisje : ∀ e1 ∈ E \ M, ∀ e2 ∈ E \ M, e1 ≠ e2 → Disjoint (Fe e1) (Fe e2) := by
    intro e1 he1 e2 he2 hne
    have he1M : e1 ∉ M := (Finset.mem_sdiff.mp he1).2
    have he2M : e2 ∉ M := (Finset.mem_sdiff.mp he2).2
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨N1, hN1, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨N2, hN2, heq⟩ := Finset.mem_image.mp hp2
    have hL := congrArg (Ldef M) heq
    have hR := congrArg (Rdef M) heq
    rw [Ldef_insert_extra hM he1M (Finset.mem_powerset.mp hN1),
      Ldef_insert_extra hM he2M (Finset.mem_powerset.mp hN2)] at hL
    rw [Rdef_insert_extra hM he1M (Finset.mem_powerset.mp hN1),
      Rdef_insert_extra hM he2M (Finset.mem_powerset.mp hN2)] at hR
    exact hne (Prod.ext (Finset.singleton_injective hL).symm (Finset.singleton_injective hR).symm)
  have hcard_un : (F0 ∪ (E \ M).biUnion Fe).card = 2 ^ k + ∑ e ∈ E \ M, 2 ^ (k - t e) := by
    have hdj_un : Disjoint F0 ((E \ M).biUnion Fe) := by
      rw [Finset.disjoint_biUnion_right]; exact hdisj0
    rw [Finset.card_union_of_disjoint hdj_un, hF0_card,
      Finset.card_biUnion (fun e1 he1 e2 he2 hne => hdisje e1 he1 e2 he2 hne)]
    congr 1
    exact Finset.sum_congr rfl hFe_card
  have hsub : (F0 ∪ (E \ M).biUnion Fe) ⊆ (E.powerset.filter isMatch).image ends := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp0 | hpe
    · obtain ⟨N, hN, rfl⟩ := Finset.mem_image.mp hp0
      have hNM := Finset.mem_powerset.mp hN
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hNM.trans hME), isMatch_sub hM hNM⟩)
    · obtain ⟨e, he, hpFe⟩ := Finset.mem_biUnion.mp hpe
      obtain ⟨N, hN, rfl⟩ := Finset.mem_image.mp hpFe
      have hNMe := Finset.mem_powerset.mp hN
      have hsubE : insert e N ⊆ E := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hxN
        · exact (Finset.mem_sdiff.mp he).1
        · exact hME (Finset.mem_filter.mp (hNMe hxN)).1
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsubE, isMatch_insert_extra hM hNMe⟩)
  exact ⟨hF0_card, hFe_card, hdisj0, hdisje, hcard_un, hsub⟩

theorem main_proof :
    (∀ (a b : Nat) (E M : Finset (Fin a × Fin b)), M ⊆ E → isMatch M → 2 ≤ M.card →
      let k := M.card
      let t := fun (e : Fin a × Fin b) => (M.filter (fun f => f.1=e.1 ∨ f.2=e.2)).card
      (2^k + (∑ e ∈ E \ M, 2^(k-t e)) ≤ cnt E) ∧
      (cnt E = 5*2^(k-2) ↔ ∃ e : Fin a × Fin b, E \ M = {e} ∧ t e=2)) ∧
    ∀ k s : Nat, 2 ≤ k → s < k →
      ∃ E M : Finset (Fin k × Fin k), M ⊆ E ∧ isMatch M ∧ M.card=k ∧
        (E \ M).card=s ∧ cnt E = 2^k + s*2^(k-2) := by
  classical
  constructor
  · intro a b E M hME hM hk2 k t
    obtain ⟨hF0c, hFec, hdj0, hdje, hcard_un, hsub⟩ := core_decomp E M hME hM
    have hlb : 2 ^ k + ∑ e ∈ E \ M, 2 ^ (k - t e) ≤ cnt E := by
      have hc := Finset.card_le_card hsub
      rw [hcard_un] at hc
      simpa [cnt] using hc
    refine ⟨hlb, ?_⟩
    have hpow4 : 2 ^ k = 4 * 2 ^ (k - 2) := by
      have : k = (k - 2) + 2 := by omega
      rw [this, pow_add, mul_comm]; rfl
    have hpos : 0 < 2 ^ (k - 2) := Nat.pow_pos (by omega)
    constructor
    · intro hcnt
      have hsum_le : ∑ e ∈ E \ M, 2 ^ (k - t e) ≤ 2 ^ (k - 2) := by omega
      have hne_em : (E \ M).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hEM : E = M := by
          apply Finset.Subset.antisymm _ hME
          intro x hx; by_contra hxM
          have : x ∈ E \ M := Finset.mem_sdiff.mpr ⟨hx, hxM⟩
          rw [hemp] at this; exact Finset.notMem_empty _ this
        have hEq : (E.powerset.filter isMatch).image ends = M.powerset.image ends := by
          ext p; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_powerset, hEM]
          constructor
          · rintro ⟨N, ⟨hNM, _⟩, rfl⟩; exact ⟨N, hNM, rfl⟩
          · rintro ⟨N, hNM, rfl⟩; exact ⟨N, ⟨hNM, isMatch_sub hM hNM⟩, rfl⟩
        have hcnt_eq : cnt E = 2 ^ k := by
          dsimp [cnt]; rw [hEq]; exact hF0c
        omega
      have hsum_ge : (E \ M).card * 2 ^ (k - 2) ≤ ∑ e ∈ E \ M, 2 ^ (k - t e) := by
        calc (E \ M).card * 2 ^ (k - 2)
            = ∑ _e ∈ E \ M, 2 ^ (k - 2) := by rw [Finset.sum_const, Nat.nsmul_eq_mul]
          _ ≤ ∑ e ∈ E \ M, 2 ^ (k - t e) := by
              apply Finset.sum_le_sum; intro e _
              have ht2 : t e ≤ 2 := t_le_two hM e
              exact Nat.pow_le_pow_right (by omega) (by omega)
      have hcard1 : (E \ M).card = 1 := by
        have hpos_c : 1 ≤ (E \ M).card := Finset.card_pos.mpr hne_em
        have hle1 : (E \ M).card ≤ 1 := by
          by_contra hgt
          have : 2 * 2 ^ (k - 2) ≤ (E \ M).card * 2 ^ (k - 2) := Nat.mul_le_mul_right _ (by omega)
          omega
        omega
      obtain ⟨e, heq_sing⟩ := Finset.card_eq_one.mp hcard1
      rw [heq_sing, Finset.sum_singleton] at hsum_le
      have hkle : k - t e ≤ k - 2 := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hsum_le
      have ht2 : t e ≤ 2 := t_le_two hM e
      exact ⟨e, heq_sing, by omega⟩
    · rintro ⟨e, heq_sing, hte2⟩
      have he_in : e ∈ E \ M := heq_sing ▸ Finset.mem_singleton_self e
      have hEq : (E.powerset.filter isMatch).image ends =
          M.powerset.image ends ∪
            (E \ M).biUnion (fun e0 => (M.filter (fun f => f.1 ≠ e0.1 ∧ f.2 ≠ e0.2)).powerset.image
              (fun N => ends (insert e0 N))) := by
        apply Finset.Subset.antisymm _ hsub
        intro p hp
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hp
        have hmE : m ⊆ E := Finset.mem_powerset.mp (Finset.mem_filter.mp hm).1
        have hmM : isMatch m := (Finset.mem_filter.mp hm).2
        by_cases hem : e ∈ m
        · apply Finset.mem_union_right
          refine Finset.mem_biUnion.mpr ⟨e, he_in, Finset.mem_image.mpr ⟨m.erase e, ?_, ?_⟩⟩
          · rw [Finset.mem_powerset]
            intro f hf
            have hfe : f ≠ e := (Finset.mem_erase.mp hf).1
            have hfm : f ∈ m := (Finset.mem_erase.mp hf).2
            have hfM : f ∈ M := by
              by_contra hnfM
              have : f ∈ E \ M := Finset.mem_sdiff.mpr ⟨hmE hfm, hnfM⟩
              rw [heq_sing, Finset.mem_singleton] at this
              exact hfe this
            refine Finset.mem_filter.mpr ⟨hfM, ?_, ?_⟩
            · intro h1; exact hfe (hmM f hfm e hem (Or.inl h1))
            · intro h2; exact hfe (hmM f hfm e hem (Or.inr h2))
          · rw [Finset.insert_erase hem]
        · apply Finset.mem_union_left
          refine Finset.mem_image.mpr ⟨m, Finset.mem_powerset.mpr ?_, rfl⟩
          intro f hfm
          by_contra hnfM
          have : f ∈ E \ M := Finset.mem_sdiff.mpr ⟨hmE hfm, hnfM⟩
          rw [heq_sing, Finset.mem_singleton] at this
          exact hem (this ▸ hfm)
      have hcnt_eq : cnt E = 2 ^ k + ∑ e0 ∈ E \ M, 2 ^ (k - t e0) := by
        dsimp [cnt]; rw [hEq]; exact hcard_un
      rw [hcnt_eq, heq_sing, Finset.sum_singleton, hte2]
      omega
  · intro k s hk2 hsk
    let z0 : Fin k := ⟨0, by omega⟩
    let M : Finset (Fin k × Fin k) := Finset.univ.image (fun i : Fin k => (i, i))
    let Extra : Finset (Fin k × Fin k) :=
      (Finset.univ.filter (fun j : Fin k => 1 ≤ j.val ∧ j.val ≤ s)).image (fun j => (z0, j))
    let E : Finset (Fin k × Fin k) := M ∪ Extra
    have hME : M ⊆ E := Finset.subset_union_left
    have hM_match : isMatch M := by
      intro e he f hf h
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hf
      rcases h with h1 | h2
      · dsimp only at h1; subst h1; rfl
      · dsimp only at h2; subst h2; rfl
    have hM_card : M.card = k := by
      rw [Finset.card_image_of_injective _ (fun i j h => (Prod.mk.inj h).1), Finset.card_univ, Fintype.card_fin]
    have hdisj_ME : Disjoint M Extra := by
      rw [Finset.disjoint_left]
      intro e heM heX
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp heM
      obtain ⟨j, hj, hp⟩ := Finset.mem_image.mp heX
      have h1 : z0 = i := (Prod.mk.inj hp).1
      have h2 : j = i := (Prod.mk.inj hp).2
      have hjv := (Finset.mem_filter.mp hj).2.1
      have : j.val = 0 := by rw [h2, ← h1]
      omega
    have hEM_eq : E \ M = Extra := by
      ext e
      simp only [E, Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨heM | heX, hnf⟩
        · exact absurd heM hnf
        · exact heX
      · intro heX
        exact ⟨Or.inr heX, fun heM => Finset.disjoint_left.mp hdisj_ME heM heX⟩
    have hExtra_card : Extra.card = s := by
      rw [Finset.card_image_of_injective _ (fun i j h => (Prod.mk.inj h).2)]
      have hbij : (Finset.univ.filter (fun j : Fin k => 1 ≤ j.val ∧ j.val ≤ s)).card =
          (Finset.univ : Finset (Fin s)).card := by
        apply Finset.card_bij (fun j hj => ⟨j.val - 1, by have := (Finset.mem_filter.mp hj).2; omega⟩)
        · intro _ _; exact Finset.mem_univ _
        · intro a ha b hb heq
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          have hv := congrArg Fin.val heq
          dsimp only at hv
          exact Fin.ext (by omega)
        · intro r _
          refine ⟨⟨r.val + 1, by have := r.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; have := r.isLt; omega⟩, Fin.ext (by simp)⟩
      simpa [Fintype.card_fin] using hbij
    have ht_extra : ∀ e ∈ Extra, (M.filter (fun f => f.1 = e.1 ∨ f.2 = e.2)).card = 2 := by
      intro e he
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
      have hjne : z0 ≠ j := by
        intro h; have hv := congrArg Fin.val h; have h1 := (Finset.mem_filter.mp hj).2.1
        change 0 = j.val at hv; omega
      have hfeq : M.filter (fun f => f.1 = z0 ∨ f.2 = j) = {(z0, z0), (j, j)} := by
        ext ⟨u, v⟩
        simp only [M, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨r, hr⟩, h1 | h2⟩
          · have hru : r = u := (Prod.mk.inj hr).1
            have hrv : r = v := (Prod.mk.inj hr).2
            subst hru; subst hrv; subst h1; exact Or.inl rfl
          · have hru : r = u := (Prod.mk.inj hr).1
            have hrv : r = v := (Prod.mk.inj hr).2
            subst hru; subst hrv; subst h2; exact Or.inr rfl
        · rintro (h | h)
          · rcases Prod.mk.inj h with ⟨h1, h2⟩; subst h1; subst h2; exact ⟨⟨z0, rfl⟩, Or.inl rfl⟩
          · rcases Prod.mk.inj h with ⟨h1, h2⟩; rw [h1, h2]; exact ⟨⟨j, rfl⟩, Or.inr rfl⟩
      rw [hfeq, Finset.card_pair (fun h => hjne (Prod.mk.inj h).1)]
    obtain ⟨_, _, _, _, hcard_un, hsub⟩ := core_decomp E M hME hM_match
    have hEq : (E.powerset.filter isMatch).image ends =
        M.powerset.image ends ∪
          (E \ M).biUnion (fun e0 => (M.filter (fun f => f.1 ≠ e0.1 ∧ f.2 ≠ e0.2)).powerset.image
            (fun N => ends (insert e0 N))) := by
      apply Finset.Subset.antisymm _ hsub
      intro p hp
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hp
      have hmE : m ⊆ E := Finset.mem_powerset.mp (Finset.mem_filter.mp hm).1
      have hmM : isMatch m := (Finset.mem_filter.mp hm).2
      by_cases hex : (m ∩ Extra).Nonempty
      · obtain ⟨e, he⟩ := hex
        have hem : e ∈ m := (Finset.mem_inter.mp he).1
        have heX : e ∈ Extra := (Finset.mem_inter.mp he).2
        have he1 : e.1 = z0 := by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp heX; rfl
        apply Finset.mem_union_right
        refine Finset.mem_biUnion.mpr ⟨e, hEM_eq.symm ▸ heX, Finset.mem_image.mpr ⟨m.erase e, ?_, ?_⟩⟩
        · rw [Finset.mem_powerset]
          intro f hf
          have hfe : f ≠ e := (Finset.mem_erase.mp hf).1
          have hfm : f ∈ m := (Finset.mem_erase.mp hf).2
          have hfM : f ∈ M := by
            rcases Finset.mem_union.mp (hmE hfm) with hfM | hfX
            · exact hfM
            · have hf1 : f.1 = z0 := by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hfX; rfl
              exact absurd (hmM f hfm e hem (Or.inl (hf1.trans he1.symm))) hfe
          refine Finset.mem_filter.mpr ⟨hfM, ?_, ?_⟩
          · intro h1; exact hfe (hmM f hfm e hem (Or.inl h1))
          · intro h2; exact hfe (hmM f hfm e hem (Or.inr h2))
        · rw [Finset.insert_erase hem]
      · apply Finset.mem_union_left
        refine Finset.mem_image.mpr ⟨m, Finset.mem_powerset.mpr ?_, rfl⟩
        intro f hfm
        rcases Finset.mem_union.mp (hmE hfm) with hfM | hfX
        · exact hfM
        · exact absurd ⟨f, Finset.mem_inter.mpr ⟨hfm, hfX⟩⟩ hex
    refine ⟨E, M, hME, hM_match, hM_card, by rw [hEM_eq, hExtra_card], ?_⟩
    have hcnt_eq : cnt E = 2 ^ M.card + ∑ e ∈ E \ M, 2 ^ (M.card - (M.filter (fun f => f.1 = e.1 ∨ f.2 = e.2)).card) := by
      dsimp [cnt]; rw [hEq]; exact hcard_un
    rw [hcnt_eq, hM_card, hEM_eq]
    have hsum : ∑ e ∈ Extra, 2 ^ (k - (M.filter (fun f => f.1 = e.1 ∨ f.2 = e.2)).card) = s * 2 ^ (k - 2) := by
      calc ∑ e ∈ Extra, 2 ^ (k - (M.filter (fun f => f.1 = e.1 ∨ f.2 = e.2)).card)
          = ∑ _e ∈ Extra, 2 ^ (k - 2) := Finset.sum_congr rfl (fun e he => by rw [ht_extra e he])
        _ = Extra.card * 2 ^ (k - 2) := by rw [Finset.sum_const, Nat.nsmul_eq_mul]
        _ = s * 2 ^ (k - 2) := by rw [hExtra_card]
    rw [hsum]

end PEqualNP.Outside.L_lib_3018

theorem PEqualNP.Outside.L_lib_3018 :
(
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
let matching := fun {a b : Nat} (M : Finset (Fin a × Fin b)) =>
  ∀ e ∈ M, ∀ f ∈ M, e.1 = f.1 ∨ e.2 = f.2 → e = f
let count := fun {a b : Nat} (E : Finset (Fin a × Fin b)) =>
  let ms := E.powerset.filter (fun m => matching m)
  (ms.image (fun m => (m.image Prod.fst, m.image Prod.snd))).card
(∀ (a b : Nat) (E M : Finset (Fin a × Fin b)), M ⊆ E → matching M → 2 ≤ M.card →
  let k := M.card
  let t := fun (e : Fin a × Fin b) => (M.filter (fun f => f.1=e.1 ∨ f.2=e.2)).card
  (2^k + (∑ e ∈ E \ M, 2^(k-t e)) ≤ count E) ∧
  (count E = 5*2^(k-2) ↔ ∃ e : Fin a × Fin b, E \ M = {e} ∧ t e=2)) ∧
∀ k s : Nat, 2 ≤ k → s < k →
  ∃ E M : Finset (Fin k × Fin k), M ⊆ E ∧ matching M ∧ M.card=k ∧
    (E \ M).card=s ∧ count E = 2^k + s*2^(k-2)
) := by
  intro matching count
  have hcnt : ∀ {a b : Nat} (E : Finset (Fin a × Fin b)), count E = PEqualNP.Outside.L_lib_3018.cnt E := by
    intro a b E
    dsimp [count, PEqualNP.Outside.L_lib_3018.cnt, matching, PEqualNP.Outside.L_lib_3018.isMatch,
      PEqualNP.Outside.L_lib_3018.ends]
    congr 1
    ext p
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨m, ⟨hmE, hm⟩, rfl⟩
      refine ⟨m, ⟨hmE, hm⟩, Prod.ext ?_ ?_⟩ <;> (ext x; dsimp [PEqualNP.Outside.L_lib_3018.ends]; simp only [Finset.mem_image])
    · rintro ⟨m, ⟨hmE, hm⟩, rfl⟩
      refine ⟨m, ⟨hmE, hm⟩, Prod.ext ?_ ?_⟩ <;> (ext x; dsimp [PEqualNP.Outside.L_lib_3018.ends]; simp only [Finset.mem_image])
  have ⟨h1, h2⟩ := PEqualNP.Outside.L_lib_3018.main_proof
  refine ⟨?_, ?_⟩
  · intro a b E M hME hM hk2 k t
    obtain ⟨ha, hb⟩ := h1 a b E M hME hM hk2
    have ht_eq : ∀ e, t e = (M.filter (fun f => f.1 = e.1 ∨ f.2 = e.2)).card := by
      intro e; dsimp [t]; congr 1; ext f; simp
    rw [hcnt E]
    refine ⟨?_, ?_⟩
    · convert ha using 2
      apply Finset.sum_congr (by ext x; simp)
      intro e _; dsimp only [k]; rw [ht_eq e]
    · convert hb using 1
      constructor
      · rintro ⟨e, he1, he2⟩; refine ⟨e, ?_, ?_⟩
        · convert he1 using 1; ext x; simp
        · dsimp only; rwa [← ht_eq e]
      · rintro ⟨e, he1, he2⟩; refine ⟨e, ?_, ?_⟩
        · convert he1 using 1; ext x; simp
        · dsimp only at he2; rwa [ht_eq e]
  · intro k s hk2 hsk
    obtain ⟨E, M, hME, hM, hMc, hEMc, hEcnt⟩ := h2 k s hk2 hsk
    refine ⟨E, M, hME, hM, hMc, ?_, ?_⟩
    · convert hEMc using 2; ext x; simp
    · rw [hcnt E]; exact hEcnt
