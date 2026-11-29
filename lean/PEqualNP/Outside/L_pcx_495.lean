import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.GroupTheory.Perm.Cycle.Type
import PEqualNP.Defs

open scoped BigOperators

namespace PEqualNP.Outside.L_pcx_495_aux

namespace Pcx495Fiber

open Finset
open Classical

variable {n N : Nat}

abbrev Cov (G : Finset (Fin N × Fin N)) (C : Finset (Fin N)) : Prop :=
  ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C

abbrev Sel (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
    (I O C : Finset (Fin N)) : Prop :=
  Cov G C ∧ (∀ B, Cov G B → C.sum w ≤ B.sum w) ∧ I ⊆ C ∧ Disjoint O C

abbrev Reads (p : Fin n → Fin n → Fin N) (C : Finset (Fin N))
    (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j, p i j ∈ C ↔ σ i = j

noncomputable def fibre (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
    (p : Fin n → Fin n → Fin N) (D I O A : Finset (Fin N)) : Finset (Equiv.Perm (Fin n)) :=
  univ.filter (fun σ => ∃ C, Sel G w I O C ∧ C ∩ D = A ∧ Reads p C σ)

@[simp] theorem mem_fibre {G : Finset (Fin N × Fin N)} {w : Fin N → Nat}
    {p : Fin n → Fin n → Fin N} {D I O A : Finset (Fin N)} {σ : Equiv.Perm (Fin n)} :
    σ ∈ fibre G w p D I O A ↔ ∃ C, Sel G w I O C ∧ C ∩ D = A ∧ Reads p C σ := by
  unfold fibre
  simp only [mem_filter, mem_univ, true_and]

private def flip (S C : Finset (Fin N)) : Finset (Fin N) := (S ∩ C) ∪ (univ \ (S ∪ C))

private theorem mem_flip {S C : Finset (Fin N)} {x : Fin N} :
    x ∈ flip S C ↔ (x ∈ S ∧ x ∈ C) ∨ (x ∉ S ∧ x ∉ C) := by
  simp [flip, not_or]

private theorem flip_flip (S C : Finset (Fin N)) : flip S (flip S C) = C := by
  ext x
  simp only [mem_flip]
  by_cases h : x ∈ S <;> simp [h]

private def mixLo (S C E : Finset (Fin N)) : Finset (Fin N) :=
  flip S (flip S C ∩ flip S E)

private def mixHi (S C E : Finset (Fin N)) : Finset (Fin N) :=
  flip S (flip S C ∪ flip S E)

private theorem mem_mixLo {S C E : Finset (Fin N)} {x : Fin N} :
    x ∈ mixLo S C E ↔ if x ∈ S then x ∈ C ∧ x ∈ E else x ∈ C ∨ x ∈ E := by
  unfold mixLo
  simp only [mem_flip, mem_inter]
  by_cases h : x ∈ S
  · simp [h]
  · simp [h]
    tauto

private theorem mem_mixHi {S C E : Finset (Fin N)} {x : Fin N} :
    x ∈ mixHi S C E ↔ if x ∈ S then x ∈ C ∨ x ∈ E else x ∈ C ∧ x ∈ E := by
  unfold mixHi
  simp only [mem_flip, mem_union]
  by_cases h : x ∈ S <;> simp [h, not_or]

private theorem mix_union_inter (S C E : Finset (Fin N)) :
    mixLo S C E ∪ mixHi S C E = C ∪ E ∧ mixLo S C E ∩ mixHi S C E = C ∩ E := by
  constructor <;> ext x <;> simp only [mem_union, mem_inter, mem_mixLo, mem_mixHi] <;>
    by_cases hs : x ∈ S <;> simp [hs] <;> tauto

private theorem mix_pattern {D S C E : Finset (Fin N)} (h : C ∩ D = E ∩ D) :
    mixLo S C E ∩ D = C ∩ D ∧ mixHi S C E ∩ D = C ∩ D := by
  have hh (x) (hx : x ∈ D) : x ∈ C ↔ x ∈ E := by
    have he := congrArg (fun T : Finset (Fin N) => x ∈ T) h
    simpa [hx] using (Iff.of_eq he)
  constructor <;> ext x <;> simp only [mem_inter, mem_mixLo, mem_mixHi] <;>
    by_cases hd : x ∈ D <;> by_cases hs : x ∈ S <;> simp_all

private theorem mix_cov {G : Finset (Fin N × Fin N)} {D S C E : Finset (Fin N)}
    (hS : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S))
    (hC : Cov G C) (hE : Cov G E) (hD : C ∩ D = E ∩ D) :
    Cov G (mixLo S C E) ∧ Cov G (mixHi S C E) := by
  have hh (x) (hx : x ∈ D) : x ∈ C ↔ x ∈ E := by
    have he := congrArg (fun T : Finset (Fin N) => x ∈ T) hD
    simpa [hx] using (Iff.of_eq he)
  suffices H : ∀ e ∈ G,
      (e.1 ∈ mixLo S C E ∨ e.2 ∈ mixLo S C E) ∧
      (e.1 ∈ mixHi S C E ∨ e.2 ∈ mixHi S C E) from
    ⟨fun e he => (H e he).1, fun e he => (H e he).2⟩
  intro e he
  have hc := hC e he
  have he' := hE e he
  simp only [mem_mixLo, mem_mixHi]
  by_cases hd₁ : e.1 ∈ D
  · have h := hh e.1 hd₁
    by_cases hs₁ : e.1 ∈ S <;> by_cases hs₂ : e.2 ∈ S <;> simp [hs₁, hs₂] <;> tauto
  by_cases hd₂ : e.2 ∈ D
  · have h := hh e.2 hd₂
    by_cases hs₁ : e.1 ∈ S <;> by_cases hs₂ : e.2 ∈ S <;> simp [hs₁, hs₂] <;> tauto
  have h := hS e he hd₁ hd₂
  by_cases hs₁ : e.1 ∈ S <;> by_cases hs₂ : e.2 ∈ S <;> simp [hs₁, hs₂] <;> tauto

theorem mix_sel {G : Finset (Fin N × Fin N)} {w : Fin N → Nat}
    {D S I O C E : Finset (Fin N)}
    (hS : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S))
    (hC : Sel G w I O C) (hE : Sel G w I O E) (hD : C ∩ D = E ∩ D) :
    Sel G w I O (mixLo S C E) ∧ Sel G w I O (mixHi S C E) := by
  obtain ⟨hl, hu⟩ := mix_cov hS hC.1 hE.1 hD
  obtain ⟨hUnion, hInter⟩ := mix_union_inter S C E
  have hWeight := Finset.sum_union_inter (f := w) (s₁ := mixLo S C E) (s₂ := mixHi S C E)
  rw [hUnion, hInter, Finset.sum_union_inter] at hWeight
  change C.sum w + E.sum w = (mixLo S C E).sum w + (mixHi S C E).sum w at hWeight
  have hWeightL : (mixLo S C E).sum w ≤ C.sum w := by
    have h := hE.2.1 _ hu
    omega
  have hWeightU : (mixHi S C E).sum w ≤ E.sum w := by
    have h := hC.2.1 _ hl
    omega
  have hI : I ⊆ mixLo S C E ∩ mixHi S C E := by
    rw [hInter]
    exact subset_inter hC.2.2.1 hE.2.2.1
  have hO : Disjoint O (mixLo S C E ∪ mixHi S C E) := by
    rw [hUnion, disjoint_union_right]
    exact ⟨hC.2.2.2, hE.2.2.2⟩
  rw [disjoint_union_right] at hO
  exact ⟨⟨hl, fun B hB => hWeightL.trans (hC.2.1 B hB),
      hI.trans inter_subset_left, hO.1⟩,
    ⟨hu, fun B hB => hWeightU.trans (hE.2.1 B hB), hI.trans inter_subset_right, hO.2⟩⟩

private theorem cover_endpoints {G : Finset (Fin N × Fin N)} {w : Fin N → Nat}
    {D S I O A : Finset (Fin N)}
    (hS : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S))
    (hA : ∃ C, Sel G w I O C ∧ C ∩ D = A) :
    ∃ L U, (Sel G w I O L ∧ L ∩ D = A) ∧ (Sel G w I O U ∧ U ∩ D = A) ∧
      ∀ C, Sel G w I O C → C ∩ D = A → flip S L ⊆ flip S C ∧ flip S C ⊆ flip S U := by
  let F := (univ : Finset (Fin N)).powerset.filter (fun C => Sel G w I O C ∧ C ∩ D = A)
  have hF (C) : C ∈ F ↔ Sel G w I O C ∧ C ∩ D = A := by simp [F]
  have hne : F.Nonempty := by
    obtain ⟨C, hC⟩ := hA
    exact ⟨C, (hF C).2 hC⟩
  obtain ⟨L, hL, hLmin⟩ := F.exists_min_image (fun C => (flip S C).card) hne
  obtain ⟨U, hU, hUmax⟩ := F.exists_max_image (fun C => (flip S C).card) hne
  have hLf := (hF L).1 hL
  have hUf := (hF U).1 hU
  refine ⟨L, U, hLf, hUf, ?_⟩
  intro C hC hCD
  have hLD := hLf.2.trans hCD.symm
  have hUD := hUf.2.trans hCD.symm
  have hM := (hF _).2 ⟨(mix_sel hS hLf.1 hC hLD).1, (mix_pattern hLD).1.trans hLf.2⟩
  have hJ := (hF _).2 ⟨(mix_sel hS hUf.1 hC hUD).2, (mix_pattern hUD).2.trans hUf.2⟩
  have hMcard := hLmin _ hM
  have hJcard := hUmax _ hJ
  simp only [mixLo, flip_flip] at hMcard
  simp only [mixHi, flip_flip] at hJcard
  have hM' := eq_of_subset_of_card_le inter_subset_left hMcard
  have hJ' := eq_of_subset_of_card_le subset_union_left hJcard
  exact ⟨by rw [← hM']; exact inter_subset_right,
    by rw [hJ']; exact subset_union_right⟩

private theorem cycle_bound {F : Finset (Equiv.Perm (Fin n))}
    (lo hi : Equiv.Perm (Fin n)) (hF : ∀ σ ∈ F, ∀ i, σ i = lo i ∨ σ i = hi i) :
    F.card ^ 2 ≤ 2 ^ (lo⁻¹ * hi).support.card := by
  let t := lo⁻¹ * hi
  have ht (i) : lo (t i) = hi i := by simp [t, Equiv.Perm.mul_apply]
  let B := t.cycleFactorsFinset
  let code (σ : Equiv.Perm (Fin n)) := B.filter (fun c => ∃ i ∈ c.support, σ i = hi i)
  have hcode : F.card ≤ 2 ^ B.card := by
    rw [← card_powerset]
    refine card_le_card_of_injOn code (fun σ _ => mem_powerset.mpr (filter_subset _ _)) ?_
    have hstep (σ) (hσ : σ ∈ F) (i) (h : σ i = hi i) : σ (t i) = hi (t i) := by
      by_cases he : t i = i
      · rwa [he]
      rcases hF σ hσ (t i) with he' | he'
      · exact (he (σ.injective (he'.trans ((ht i).trans h.symm)))).elim
      · exact he'
    have hprop (σ) (hσ : σ ∈ F) (i j) (hij : t.SameCycle i j) (h : σ i = hi i) :
        σ j = hi j := by
      obtain ⟨k, rfl⟩ := hij.exists_nat_pow_eq
      clear hij
      induction k with
      | zero => simpa using h
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hstep σ hσ _ ih
    intro σ hσ τ hτ hστ
    apply Equiv.ext
    intro i
    by_cases ho : i ∈ t.support
    · have hb : t.cycleOf i ∈ B := Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr ho
      have hc_self : i ∈ (t.cycleOf i).support :=
        Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨Equiv.Perm.SameCycle.refl _ _, ho⟩
      have hc (ρ) (hρ : ρ ∈ F) : t.cycleOf i ∈ code ρ ↔ ρ i = hi i := by
        simp only [code, mem_filter]
        refine ⟨?_, fun h => ⟨hb, i, hc_self, h⟩⟩
        rintro ⟨_, j, hj, h⟩
        exact hprop ρ hρ j i (Equiv.Perm.mem_support_cycleOf_iff.mp hj).1.symm h
      have hsame : σ i = hi i ↔ τ i = hi i := by rw [← hc σ hσ, ← hc τ hτ, hστ]
      rcases hF σ hσ i with hs | hs
      · rcases hF τ hτ i with ha | ha
        · exact hs.trans ha.symm
        · exact (hsame.mpr ha).trans ha.symm
      · exact hs.trans (hsame.mp hs).symm
    · have he : lo i = hi i := by rw [← ht i, Equiv.Perm.notMem_support.mp ho]
      exact ((hF σ hσ i).elim id (fun e => e.trans he.symm)).trans
        (((hF τ hτ i).elim id (fun e => e.trans he.symm)).symm)
  have hdis : (B : Set (Equiv.Perm (Fin n))).PairwiseDisjoint Equiv.Perm.support := by
    intro a ha b hb hab
    exact (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint t ha hb hab).disjoint_support
  have hbs : B.biUnion Equiv.Perm.support = t.support := by
    ext i
    rw [mem_biUnion]
    exact Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.symm
  have hh : 2 * B.card ≤ t.support.card := by
    rw [← hbs, card_biUnion hdis]
    calc
      2 * B.card = ∑ _ ∈ B, (2 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum (fun _ hc => Equiv.Perm.one_lt_card_support_of_ne_one
        (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.ne_one)
  calc
    F.card ^ 2 ≤ (2 ^ B.card) ^ 2 := Nat.pow_le_pow_left hcode _
    _ = 2 ^ (2 * B.card) := by rw [← pow_mul, Nat.mul_comm B.card 2]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) hh

noncomputable def hitSet (p : Fin n → Fin n → Fin N) (S : Finset (Fin N))
    (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  univ.filter (fun i => p i (σ i) ∈ S)

noncomputable abbrev hits (p : Fin n → Fin n → Fin N) (S : Finset (Fin N)) (σ : Equiv.Perm (Fin n)) : Nat :=
  (hitSet p S σ).card

@[simp] theorem mem_hitSet {p : Fin n → Fin n → Fin N} {S : Finset (Fin N)}
    {σ : Equiv.Perm (Fin n)} {i : Fin n} : i ∈ hitSet p S σ ↔ p i (σ i) ∈ S := by
  simp [hitSet]

private theorem row_blend {p : Fin n → Fin n → Fin N} {L U C S : Finset (Fin N)}
    {lo hi σ : Equiv.Perm (Fin n)} (hL : Reads p L lo) (hU : Reads p U hi)
    (hC : Reads p C σ) (hlo : flip S L ⊆ flip S C) (hhi : flip S C ⊆ flip S U)
    (i : Fin n) : σ i = lo i ∨ σ i = hi i := by
  have hport := (hC i (σ i)).mpr rfl
  by_cases hs : p i (σ i) ∈ S
  · have hh := hhi (mem_flip.mpr (Or.inl ⟨hs, hport⟩))
    exact Or.inr ((hU i (σ i)).mp (by simpa [mem_flip, hs] using hh)).symm
  · left
    by_contra hne
    have hn (hmem : p i (σ i) ∈ L) : False := hne ((hL i (σ i)).mp hmem).symm
    have hh := hlo (mem_flip.mpr (Or.inr ⟨hs, hn⟩))
    exact (show p i (σ i) ∉ C by simpa [mem_flip, hs] using hh) hport

private theorem hits_gap {p : Fin n → Fin n → Fin N} {L U S : Finset (Fin N)}
    {lo hi : Equiv.Perm (Fin n)} (hL : Reads p L lo) (hU : Reads p U hi)
    (h : flip S L ⊆ flip S U) : hits p S hi = hits p S lo + (lo⁻¹ * hi).support.card := by
  have hsupp (i) : i ∈ (lo⁻¹ * hi).support ↔ lo i ≠ hi i := by
    rw [Equiv.Perm.mem_support]
    have he : (lo⁻¹ * hi) i = i ↔ lo i = hi i := by
      constructor
      · intro h'
        simpa [Equiv.Perm.mul_apply] using (congrArg lo h').symm
      · intro h'
        simp [Equiv.Perm.mul_apply, ← h']
    exact not_congr he
  have hor (i) (hne : lo i ≠ hi i) : p i (lo i) ∉ S ∧ p i (hi i) ∈ S := by
    have hpL := (hL i (lo i)).mpr rfl
    have hpU := (hU i (hi i)).mpr rfl
    constructor
    · intro hs
      have hm := h (mem_flip.mpr (Or.inl ⟨hs, hpL⟩))
      exact hne ((hU i (lo i)).mp (by simpa [mem_flip, hs] using hm)).symm
    · by_contra hs
      have hn (hm : p i (hi i) ∈ L) : False := hne ((hL i (hi i)).mp hm)
      have hm := h (mem_flip.mpr (Or.inr ⟨hs, hn⟩))
      exact (show p i (hi i) ∉ U by simpa [mem_flip, hs] using hm) hpU
  have hc : hitSet p S hi = hitSet p S lo ∪ (lo⁻¹ * hi).support := by
    ext i
    simp only [mem_union, mem_hitSet, hsupp]
    by_cases hi' : lo i = hi i
    · simp [hi']
    · simp [(hor i hi').2, hi']
  have hd : Disjoint (hitSet p S lo) (lo⁻¹ * hi).support := by
    rw [Finset.disjoint_left]
    intro i ha hb
    exact (hor i ((hsupp i).mp hb)).1 (mem_hitSet.mp ha)
  change (hitSet p S hi).card = (hitSet p S lo).card + (lo⁻¹ * hi).support.card
  rw [hc, card_union_of_disjoint hd]

theorem fibre_endpoints_gap {G : Finset (Fin N × Fin N)} {w : Fin N → Nat}
    {p : Fin n → Fin n → Fin N} {D S I O A : Finset (Fin N)}
    (hS : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S))
    (hreads : ∀ C, Sel G w I O C → ∃ σ, Reads p C σ)
    (hA : ∃ C, Sel G w I O C ∧ C ∩ D = A) :
    ∃ lo ∈ fibre G w p D I O A, ∃ hi ∈ fibre G w p D I O A,
      ∃ h : Nat, hits p S hi = hits p S lo + h ∧ (fibre G w p D I O A).card ^ 2 ≤ 2 ^ h := by
  obtain ⟨L, U, hL, hU, hend⟩ := cover_endpoints hS hA
  obtain ⟨lo, hlo⟩ := hreads L hL.1
  obtain ⟨hi, hhi⟩ := hreads U hU.1
  refine ⟨lo, mem_fibre.mpr ⟨L, hL.1, hL.2, hlo⟩,
    hi, mem_fibre.mpr ⟨U, hU.1, hU.2, hhi⟩, (lo⁻¹ * hi).support.card,
    hits_gap hlo hhi (hend U hU.1 hU.2).1, ?_⟩
  apply cycle_bound lo hi
  intro σ hσ i
  obtain ⟨C, hC, hCD, hσ⟩ := mem_fibre.mp hσ
  exact row_blend hlo hhi hσ (hend C hC hCD).1 (hend C hC hCD).2 i

theorem fibre_endpoints {G : Finset (Fin N × Fin N)} {w : Fin N → Nat}
    {p : Fin n → Fin n → Fin N} {D S I O A : Finset (Fin N)}
    (hS : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S))
    (hreads : ∀ C, Sel G w I O C → ∃ σ, Reads p C σ)
    (hA : ∃ C, Sel G w I O C ∧ C ∩ D = A) :
    ∃ lo ∈ fibre G w p D I O A, ∃ hi ∈ fibre G w p D I O A,
      (fibre G w p D I O A).card ^ 2 * 2 ^ hits p S lo ≤ 2 ^ hits p S hi := by
  obtain ⟨lo, hlo, hi, hhi, h, heq, hcard⟩ := fibre_endpoints_gap hS hreads hA
  refine ⟨lo, hlo, hi, hhi, ?_⟩
  rw [heq, Nat.add_comm (hits p S lo) h, pow_add]
  exact Nat.mul_le_mul_right _ hcard

set_option maxHeartbeats 1000000 in
theorem frozen_fibre_endpoints : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ (n N : Nat) (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
    (p : Fin n → Fin n → Fin N) (D S I O : Finset (Fin N)),
    (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) →
    let cov := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
    let sel := fun (C : Finset (Fin N)) =>
      cov C ∧ (∀ B, cov B → C.sum w ≤ B.sum w) ∧ I ⊆ C ∧ Disjoint O C
    let reads := fun (C : Finset (Fin N)) (σ : Equiv.Perm (Fin n)) =>
      ∀ i j, p i j ∈ C ↔ σ i = j
    (∀ C, sel C → ∃ σ, reads C σ) →
    let patterns := D.powerset.filter (fun A => ∃ C, sel C ∧ C ∩ D = A)
    let f := fun A => Finset.univ.filter (fun σ => ∃ C, sel C ∧ C ∩ D = A ∧ reads C σ)
    let k := fun σ => (Finset.univ.filter (fun i => p i (σ i) ∈ S)).card
    ∀ A ∈ patterns, ∃ lo ∈ f A, ∃ hi ∈ f A, (f A).card ^ 2 * 2 ^ k lo ≤ 2 ^ k hi) := by
  intro n N G w p D S I O hS cov sel reads hreads patterns f k A hA
  have ha : A ∈ D.powerset ∧ ∃ C, sel C ∧ C ∩ D = A := by
    simpa only [patterns, Finset.mem_filter, Finset.ext_iff, Finset.mem_inter] using hA
  have hf : f A = Pcx495Fiber.fibre G w p D I O A := by
    apply Finset.ext
    intro σ
    simp only [f, Finset.mem_filter, Finset.mem_univ, true_and, Pcx495Fiber.mem_fibre,
      Finset.ext_iff, Finset.mem_inter]
    rfl
  have hk (σ) : k σ = Pcx495Fiber.hits p S σ := by
    unfold k Pcx495Fiber.hits Pcx495Fiber.hitSet
    congr 1
    ext i
    simp
  simpa only [hf, hk] using Pcx495Fiber.fibre_endpoints (p := p) (S := S) hS hreads ha.2

end Pcx495Fiber

namespace Pcx495Assembly

private theorem sq_mono {a b : ℕ} (h : a ≤ b) : a^2 ≤ b^2 := Nat.pow_le_pow_left h 2
private theorem cube_mono {a b : ℕ} (h : a ≤ b) : a^3 ≤ b^3 := Nat.pow_le_pow_left h 3

private theorem sq_reflect {a b : ℕ} (h : a^2 ≤ b^2) : a ≤ b := by
  by_contra ge
  have e : b < a := by omega
  have e' := Nat.pow_lt_pow_left e (by decide : 2 ≠ 0)
  omega

theorem holder_nat {α : Type*} (s : Finset α) (a x : α → ℕ) :
    (∑ i ∈ s, a i * x i ^ 2)^3 ≤ (∑ i ∈ s, a i ^ 3) * (∑ i ∈ s, x i ^ 3)^2 := by
  let A := ∑ i ∈ s, a i * x i ^ 2
  let B := ∑ i ∈ s, a i ^ 2 * x i
  let Y := ∑ i ∈ s, x i ^ 3
  let W := ∑ i ∈ s, a i ^ 3
  have h1 : A^2 ≤ B*Y := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)
    intro i hi; exact le_of_eq (by ring)
  have h2 : B^2 ≤ W*A := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)
    intro i hi; exact le_of_eq (by ring)
  change A^3 ≤ W*Y^2
  have h3 : A^3*A ≤ (W*Y^2)*A := by
    calc
      A^3*A = (A^2)^2 := by ring
      _ ≤ (B*Y)^2 := sq_mono h1
      _ = B^2 * Y^2 := by ring
      _ ≤ (W*A)*Y^2 := Nat.mul_le_mul_right _ h2
      _ = (W*Y^2)*A := by ring
  by_cases z : A = 0
  · simp [z]
  · exact Nat.le_of_mul_le_mul_right h3 (by omega)

private theorem tilt (a b : ℕ) : (2^a : ℕ)^b = (2^b)^a := by
  rw [← pow_mul, ← pow_mul, Nat.mul_comm]

private theorem tilt2 (n : ℕ) : ((2:ℕ)^n)^2 = 4^n := tilt n 2
private theorem tilt3 (n : ℕ) : ((2:ℕ)^n)^3 = 8^n := tilt n 3

section
variable {α β : Type*} (s : Finset α) (u : Finset β)

private theorem local_sq {n h l w : ℕ} (hl : l ≤ n)
    (hw : w * 2^l ≤ 2^h) :
    (w*2^n)^2 ≤ (4:ℕ)^h * 4^(n-l) := by
  have mul := Nat.mul_le_mul_right (2^(n-l)) hw
  have hn : (2:ℕ)^l * 2^(n-l) = 2^n := by rw [← pow_add, Nat.add_sub_of_le hl]
  calc
    (w*2^n)^2 = ((w*2^l)*2^(n-l))^2 := by rw [mul_assoc, hn]
    _ ≤ (2^h * 2^(n-l))^2 := sq_mono mul
    _ = (4:ℕ)^h * 4^(n-l) := by rw [mul_pow, tilt h 2, tilt (n-l) 2]; rfl

theorem bounds (n : ℕ) (f : α → ℕ) (lo hi : α → β) (k μ : β → ℕ)
    (kl : ∀ a ∈ s, k (lo a) ≤ n)
    (hf : ∀ a ∈ s, (f a)^2 * 2^(k (lo a)) ≤ 2^(k (hi a)))
    (wlo : (∑ a ∈ s, (4:ℕ)^(n-k (lo a))) ≤ ∑ b ∈ u, μ b * 4^(n-k b))
    (whi : (∑ a ∈ s, (4:ℕ)^(k (hi a))) ≤ ∑ b ∈ u, μ b * 4^(k b))
    (hm4 : (4:ℕ)^n*(∑ b ∈ u, (4:ℕ)^k b)*(∑ b ∈ u, (4:ℕ)^(n-k b)) ≤ 6561*(n+1)*n.factorial^2*25^n)
    (hm8 : (4:ℕ)^n*(∑ b ∈ u, (8:ℕ)^k b)*(∑ b ∈ u, (8:ℕ)^(n-k b)) ≤ 6561*(n+1)*n.factorial^2*81^n) :
    (∀ b : ℕ, (∀ i ∈ u, μ i ≤ b) →
      16^n * (∑ a ∈ s, f a)^4 ≤ 6561*(n+1)*(s.card*b*n.factorial)^2*25^n) ∧
    32^n * (∑ a ∈ s, f a)^6 ≤ 6561*(n+1)*s.card^3*n.factorial^2*81^n*(∑ b ∈ u, (μ b)^3) := by
  let T := ∑ a ∈ s, f a
  let H := ∑ a ∈ s, (f a)^2
  let R := s.card
  let X := ∑ b ∈ u, μ b * (4:ℕ)^k b
  let Y := ∑ b ∈ u, μ b * (4:ℕ)^(n-k b)
  let Z := ∑ b ∈ u, (μ b)^3
  let U (t : ℕ) := ∑ b ∈ u, t^k b
  let D (t : ℕ) := ∑ b ∈ u, t^(n-k b)
  have hT : T^2 ≤ R*H := by
    simpa only [T,H,R,one_mul,one_pow,Finset.sum_const,smul_eq_mul,mul_one] using
      Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℕ)) f
  have hH : (4:ℕ)^n*H^2 ≤ X*Y := by
    have cs : (∑ a ∈ s, (f a)^2*2^n)^2 ≤
        (∑ a ∈ s, (4:ℕ)^k (hi a))*(∑ a ∈ s, (4:ℕ)^(n-k (lo a))) :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun _ _ => Nat.zero_le _)
        (fun _ _ => Nat.zero_le _) (fun a ha => local_sq (kl a ha) (hf a ha))
    rw [← Finset.sum_mul, mul_pow, tilt2 n] at cs
    have cs' : (4:ℕ)^n*H^2 ≤ (∑ a ∈ s, (4:ℕ)^k (hi a))*(∑ a ∈ s, (4:ℕ)^(n-k (lo a))) := by simpa only [H, mul_comm] using cs
    exact cs'.trans (Nat.mul_le_mul whi wlo)
  constructor
  · intro b hb
    have xB : X ≤ b*U 4 := by
      change (∑ i ∈ u, μ i * (4:ℕ)^k i) ≤ b * ∑ i ∈ u, (4:ℕ)^k i
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i hi => Nat.mul_le_mul_right _ (hb i hi)
    have yB : Y ≤ b*D 4 := by
      change (∑ i ∈ u, μ i * (4:ℕ)^(n-k i)) ≤ b * ∑ i ∈ u, (4:ℕ)^(n-k i)
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i hi => Nat.mul_le_mul_right _ (hb i hi)
    change 16^n*T^4 ≤ 6561*(n+1)*(R*b*n.factorial)^2*25^n
    calc
      16^n*T^4 = 4^n*4^n*(T^2)^2 := by rw [← mul_pow]; ring
      _ ≤ 4^n*4^n*(R*H)^2 := Nat.mul_le_mul_left _ (sq_mono hT)
      _ = R^2*4^n*(4^n*H^2) := by ring
      _ ≤ R^2*4^n*(b*U 4*(b*D 4)) :=
        Nat.mul_le_mul_left _ (hH.trans (Nat.mul_le_mul xB yB))
      _ = (R*b)^2*(4^n*U 4*D 4) := by ring
      _ ≤ (R*b)^2*(6561*(n+1)*n.factorial^2*25^n) := Nat.mul_le_mul_left _ hm4
      _ = 6561*(n+1)*(R*b*n.factorial)^2*25^n := by ring
  · have hx : X^3 ≤ Z*(U 8)^2 := by
      simpa only [X, Z, U, tilt2, tilt3] using holder_nat u μ (fun i => (2:ℕ)^k i)
    have hy : Y^3 ≤ Z*(D 8)^2 := by
      simpa only [Y, Z, D, tilt2, tilt3] using holder_nat u μ (fun i => (2:ℕ)^(n-k i))
    have hb : (8^n*H^3)^2 ≤ (Z*(U 8*D 8))^2 := by
      calc
        (8^n*H^3)^2 = (4^n*H^2)^3 := by rw [mul_pow, mul_pow, ← tilt3 n, ← tilt2 n, ← pow_mul, ← pow_mul]; ring
        _ ≤ (X*Y)^3 := cube_mono hH
        _ = X^3*Y^3 := by ring
        _ ≤ (Z*(U 8)^2)*(Z*(D 8)^2) := Nat.mul_le_mul hx hy
        _ = (Z*(U 8*D 8))^2 := by ring
    have hB := sq_reflect hb
    change 32^n*T^6 ≤ 6561*(n+1)*R^3*n.factorial^2*81^n*Z
    calc
      32^n*T^6 = 4^n*8^n*(T^2)^3 := by rw [← mul_pow]; ring
      _ ≤ 4^n*8^n*(R*H)^3 := Nat.mul_le_mul_left _ (cube_mono hT)
      _ = R^3*4^n*(8^n*H^3) := by ring
      _ ≤ R^3*4^n*(Z*(U 8*D 8)) := Nat.mul_le_mul_left _ hB
      _ = R^3*Z*(4^n*U 8*D 8) := by ring
      _ ≤ R^3*Z*(6561*(n+1)*n.factorial^2*81^n) := Nat.mul_le_mul_left _ hm8
      _ = 6561*(n+1)*R^3*n.factorial^2*81^n*Z := by ring
end
end Pcx495Assembly

namespace Pcx495Pattern

open scoped BigOperators

section
variable {α β : Type*} [Fintype β]
variable (s : Finset α) (F : α → Finset β)

noncomputable def multiplicity (b : β) : ℕ := by
  classical
  exact (s.filter fun a => b ∈ F a).card

theorem count_incidence : (∑ b : β, multiplicity s F b) = ∑ a ∈ s, (F a).card := by
  classical
  simp only [multiplicity]
  calc
    _ = ∑ b : β, ∑ a ∈ s, if b ∈ F a then (1:ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [← Finset.sum_filter]
      simp
    _ = ∑ a ∈ s, ∑ b : β, if b ∈ F a then (1:ℕ) else 0 := Finset.sum_comm
    _ = ∑ a ∈ s, (F a).card := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [← Finset.sum_filter, show (Finset.univ.filter fun b : β => b ∈ F a) = F a by ext; simp]
      simp

theorem endpoint_sum_le (v : α → β) (hv : ∀ a ∈ s, v a ∈ F a) (W : β → ℕ) :
    (∑ a ∈ s, W (v a)) ≤ ∑ b : β, multiplicity s F b * W b := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
    (fun a (_ : a ∈ s) => Finset.mem_univ (v a)) (fun a => W (v a))]
  apply Finset.sum_le_sum
  intro b hb
  have sub : s.filter (fun a => v a = b) ⊆ s.filter (fun a => b ∈ F a) := by
    intro a ha
    obtain ⟨hs,h⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨hs, h ▸ hv a hs⟩
  calc
    _ = (s.filter fun a => v a = b).card * W b := by
      calc
        _ = ∑ a ∈ s.filter (fun a => v a = b), W b :=
          Finset.sum_congr rfl (fun a ha => congrArg W (Finset.mem_filter.mp ha).2)
        _ = _ := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_le_card sub)

end

section
open Pcx495Fiber
variable {n N : ℕ}

theorem cover_bounds (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
    (p : Fin n → Fin n → Fin N) (D S I O : Finset (Fin N))
    (hS : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S))
    (hreads : ∀ C, Sel G w I O C → ∃ σ, Reads p C σ)
    (hm4 : (4:ℕ)^n*(∑ σ : Equiv.Perm (Fin n), (4:ℕ)^hits p S σ)*
      (∑ σ : Equiv.Perm (Fin n), (4:ℕ)^(n-hits p S σ)) ≤ 6561*(n+1)*n.factorial^2*25^n)
    (hm8 : (4:ℕ)^n*(∑ σ : Equiv.Perm (Fin n), (8:ℕ)^hits p S σ)*
      (∑ σ : Equiv.Perm (Fin n), (8:ℕ)^(n-hits p S σ)) ≤ 6561*(n+1)*n.factorial^2*81^n) :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    let s := D.powerset.filter (fun A => ∃ C, Sel G w I O C ∧ C ∩ D = A)
    let μ := fun σ => (s.filter fun A => ∃ C, Sel G w I O C ∧ C ∩ D = A ∧ Reads p C σ).card
    let T := ∑ σ : Equiv.Perm (Fin n), μ σ
    (∀ b : ℕ, (∀ σ, μ σ ≤ b) →
      16^n*T^4 ≤ 6561*(n+1)*(s.card*b*n.factorial)^2*25^n) ∧
      32^n*T^6 ≤ 6561*(n+1)*s.card^3*n.factorial^2*81^n*(∑ σ : Equiv.Perm (Fin n), (μ σ)^3) := by
  intro s μ T
  classical
  let F := fibre G w p D I O
  have hμ (σ : Equiv.Perm (Fin n)) : μ σ = multiplicity s F σ := by
    unfold μ multiplicity
    apply congrArg Finset.card
    ext A
    simp only [Finset.mem_filter, F, mem_fibre, Finset.ext_iff, Finset.mem_inter]
  have hT : T = ∑ A ∈ s, (F A).card := by
    unfold T
    simp only [hμ]
    convert count_incidence s F using 2
    ext q; simp
  have ep (A : Finset (Fin N)) : ∃ lo hi : Equiv.Perm (Fin n), A ∈ s →
      lo ∈ F A ∧ hi ∈ F A ∧ (F A).card^2*2^hits p S lo ≤ 2^hits p S hi := by
    by_cases ha : A ∈ s
    · have hh : ∃ C, Sel G w I O C ∧ C ∩ D = A := by
        have hh' : A ∈ D.powerset ∧ (∃ C, Sel G w I O C ∧ C ∩ D = A) := by
          simpa only [s, Finset.mem_filter, Finset.ext_iff, Finset.mem_inter] using ha
        exact hh'.2
      obtain ⟨lo,hlo,hi,hhi,hh⟩ := fibre_endpoints hS hreads hh
      exact ⟨lo,hi,fun _ => ⟨hlo,hhi,hh⟩⟩
    · exact ⟨1,1,fun h => False.elim (ha h)⟩
  choose lo hi he using ep
  have hkl : ∀ A ∈ s, hits p S (lo A) ≤ n := by
    intro A ha
    have h : (hitSet p S (lo A)).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
    simpa [hits] using h
  obtain ⟨h4,h8⟩ := Pcx495Assembly.bounds s Finset.univ n (fun A => (F A).card) lo hi (hits p S)
    (multiplicity s F) hkl (fun A ha => (he A ha).2.2)
    (endpoint_sum_le s F lo (fun A ha => (he A ha).1) (fun σ => 4^(n-hits p S σ)))
    (endpoint_sum_le s F hi (fun A ha => (he A ha).2.1) (fun σ => 4^hits p S σ)) hm4 hm8
  constructor
  · intro b hb
    rw [hT]
    exact h4 b (fun σ _ => (hμ σ).symm ▸ hb σ)
  · rw [hT]
    simp only [hμ]
    convert h8 using 4

end
end Pcx495Pattern

namespace Pcx495Rank

open Finset
variable {n : Nat}

def rank (U : Finset (Fin n)) (π : Equiv.Perm (Fin n)) (i : Fin n) : Nat :=
  (U.filter (fun j => π i ≤ π j)).card

theorem rank_pos {U : Finset (Fin n)} (π : Equiv.Perm (Fin n)) {i : Fin n} (hi : i ∈ U) :
    0 < rank U π i := by
  exact card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, le_rfl⟩⟩

theorem rank_le (U : Finset (Fin n)) (π : Equiv.Perm (Fin n)) (i : Fin n) : rank U π i ≤ U.card :=
  card_le_card (filter_subset _ _)

private theorem rank_lt {U : Finset (Fin n)} {π : Equiv.Perm (Fin n)} {i j : Fin n}
    (hi : i ∈ U) (h : π i < π j) : rank U π j < rank U π i := by
  apply card_lt_card
  apply ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨hxU, hxle⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hxU, h.le.trans hxle⟩
  · intro he
    have hm : i ∈ U.filter (fun x => π i ≤ π x) := mem_filter.mpr ⟨hi, le_rfl⟩
    rw [← he] at hm
    exact h.not_ge (mem_filter.mp hm).2

private theorem rank_inj (U : Finset (Fin n)) (π : Equiv.Perm (Fin n)) :
    Set.InjOn (rank U π) U := by
  intro i hi j hj he
  rcases lt_trichotomy (π i) (π j) with h | h | h
  · exact False.elim ((rank_lt hi h).ne he.symm)
  · exact π.injective h
  · exact False.elim ((rank_lt hj h).ne he)

private theorem rank_image (U : Finset (Fin n)) (π : Equiv.Perm (Fin n)) :
    U.image (rank U π) = Ico 1 (U.card + 1) := by
  apply eq_of_subset_of_card_le
  · intro k hk
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
    exact mem_Ico.mpr ⟨rank_pos π hi, Nat.lt_succ_of_le (rank_le U π i)⟩
  · rw [card_image_of_injOn (rank_inj U π), Nat.card_Ico]
    omega

private theorem sum_log_rank_of_perm (U : Finset (Fin n)) (π : Equiv.Perm (Fin n)) :
    (∑ i ∈ U, Real.log (rank U π i : ℝ)) = Real.log (U.card.factorial : ℝ) := by
  calc
    _ = ∑ k ∈ U.image (rank U π), Real.log (k : ℝ) := (sum_image (rank_inj U π)).symm
    _ = ∑ k ∈ Ico 1 (U.card + 1), Real.log (k : ℝ) := by rw [rank_image]
    _ = Real.log (∏ k ∈ Ico 1 (U.card + 1), (k : ℝ)) := by
      symm
      apply Real.log_prod
      intro k hk
      exact_mod_cast Nat.ne_of_gt (mem_Ico.mp hk).1
    _ = _ := by rw [← Nat.cast_prod, Finset.prod_Ico_id_eq_factorial]

private theorem rank_swap {U : Finset (Fin n)} (π : Equiv.Perm (Fin n)) {i j : Fin n}
    (hi : i ∈ U) (hj : j ∈ U) : rank U (π * Equiv.swap i j) i = rank U π j := by
  have swap_mem (x) : Equiv.swap i j x ∈ U ↔ x ∈ U := by
    by_cases hx : x = i
    · subst x; simp [hi, hj]
    by_cases hx' : x = j
    · subst x; simp [hi, hj]
    rw [Equiv.swap_apply_of_ne_of_ne hx hx']
  unfold rank
  apply card_bijective (Equiv.swap i j) (Equiv.swap i j).bijective
  intro x
  simp only [mem_filter, Equiv.Perm.mul_apply, Equiv.swap_apply_left, swap_mem]

private theorem sum_log_rank_eq {U : Finset (Fin n)} {i j : Fin n} (hi : i ∈ U) (hj : j ∈ U) :
    (∑ π : Equiv.Perm (Fin n), Real.log (rank U π i : ℝ)) =
      ∑ π : Equiv.Perm (Fin n), Real.log (rank U π j : ℝ) := by
  let e : Equiv.Perm (Equiv.Perm (Fin n)) := Equiv.mulRight (Equiv.swap i j)
  calc
    _ = ∑ π : Equiv.Perm (Fin n), Real.log (rank U (e π) i : ℝ) := (Equiv.sum_comp e (fun π => Real.log (rank U π i : ℝ))).symm
    _ = _ := by
      apply sum_congr rfl
      intro π _
      change Real.log (rank U (π * Equiv.swap i j) i : ℝ) = _
      rw [rank_swap π hi hj]

theorem sum_log_rank_uniform {U : Finset (Fin n)} {i : Fin n} (hi : i ∈ U) :
    (∑ π : Equiv.Perm (Fin n), Real.log (rank U π i : ℝ)) =
      (n.factorial : ℝ) * (Real.log (U.card.factorial : ℝ) / (U.card : ℝ)) := by
  let L : ℝ := ∑ π : Equiv.Perm (Fin n), Real.log (rank U π i : ℝ)
  have hU : (U.card : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (card_pos.mpr ⟨i, hi⟩)
  have h : (U.card : ℝ) * L = (n.factorial : ℝ) * Real.log (U.card.factorial : ℝ) := by
    calc
      _ = ∑ _ ∈ U, L := by simp
      _ = ∑ j ∈ U, ∑ π : Equiv.Perm (Fin n), Real.log (rank U π j : ℝ) :=
        sum_congr rfl (fun j hj => sum_log_rank_eq hi hj)
      _ = ∑ π : Equiv.Perm (Fin n), ∑ j ∈ U, Real.log (rank U π j : ℝ) := sum_comm
      _ = ∑ _ : Equiv.Perm (Fin n), Real.log (U.card.factorial : ℝ) :=
        sum_congr rfl (fun π _ => sum_log_rank_of_perm U π)
      _ = _ := by simp [Fintype.card_perm]
  change L = _
  rw [← mul_div_assoc, eq_div_iff hU, mul_comm L]
  exact h

end Pcx495Rank

open scoped BigOperators
namespace Pcx495Greedy

variable {ι θ : Type*} [DecidableEq ι]

noncomputable def weight (allowed : ι → Finset ι) (v : θ → ι → ι) (t : θ) :
    List ι → Finset ι → ℝ
  | [], _ => 1
  | i :: is, left => (((left ∩ allowed i).card : ℝ)⁻¹) *
      weight allowed v t is (left.erase (v t i))

theorem weight_sum_le_one (allowed : ι → Finset ι) (v : θ → ι → ι)
    (rows : List ι) (distinct : rows.Nodup) (left : Finset ι) (s : Finset θ)
    (inj : ∀ t ∈ s, Function.Injective (v t))
    (ok : ∀ t ∈ s, ∀ i ∈ rows, v t i ∈ left ∩ allowed i)
    (sep : ∀ t ∈ s, ∀ z ∈ s, (∀ i ∈ rows, v t i = v z i) → t = z) :
    (∑ t ∈ s, weight allowed v t rows left) ≤ 1 := by
  classical
  induction rows generalizing left s with
  | nil =>
    have h : s.card ≤ 1 := Finset.card_le_one.mpr (fun t ht z hz =>
      sep t ht z hz (by simp))
    simp only [weight, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast h
  | cons i rows ih =>
    rw [List.nodup_cons] at distinct
    let A := left ∩ allowed i
    let part (j : ι) := s.filter (fun t => v t i = j)
    have hmap : ∀ t ∈ s, v t i ∈ A := fun t ht => ok t ht i (by simp)
    have hsum := Finset.sum_fiberwise_of_maps_to hmap
      (fun t => weight allowed v t (i :: rows) left)
    have hpart (j : ι) : (∑ t ∈ part j, weight allowed v t rows (left.erase j)) ≤ 1 := by
      apply ih distinct.2
      · intro t ht
        exact inj t (Finset.mem_filter.mp ht).1
      · intro t ht k hk
        obtain ⟨hs, he⟩ := Finset.mem_filter.mp ht
        obtain ⟨hl, ha⟩ := Finset.mem_inter.mp (ok t hs k (by simp [hk]))
        refine Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨?_, hl⟩, ha⟩
        intro hik
        exact distinct.1 ((inj t hs (hik.trans he.symm)) ▸ hk)
      · intro t ht z hz agree
        obtain ⟨hts, hte⟩ := Finset.mem_filter.mp ht
        obtain ⟨hzs, hze⟩ := Finset.mem_filter.mp hz
        apply sep t hts z hzs
        intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact hte.trans hze.symm
        · exact agree k hk
    have hh (j : ι) : (∑ t ∈ part j, weight allowed v t (i :: rows) left) ≤ (A.card : ℝ)⁻¹ := by
      have he : (∑ t ∈ part j, weight allowed v t (i :: rows) left) =
          (A.card : ℝ)⁻¹ * ∑ t ∈ part j, weight allowed v t rows (left.erase j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t ht
        have hj := (Finset.mem_filter.mp ht).2
        change v t i = j at hj
        simp only [weight, A, hj]
      rw [he]
      exact mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg _)) (hpart j)
    rw [← hsum]
    calc
      _ ≤ ∑ j ∈ A, (A.card : ℝ)⁻¹ := Finset.sum_le_sum (fun j _ => hh j)
      _ ≤ 1 := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        by_cases hz : (A.card : ℝ) = 0
        · simp [hz]
        · rw [mul_inv_cancel₀ hz]

end Pcx495Greedy

namespace Pcx495Bregman
open scoped BigOperators
open Finset

variable {n : ℕ}

def neighborhood (a : (Fin n) → Finset (Fin n)) (σ : (Equiv.Perm (Fin n))) (i : (Fin n)) : Finset (Fin n) :=
  univ.filter (fun j => σ j ∈ a i)

def rank (U : Finset (Fin n)) (π : (Equiv.Perm (Fin n))) (i : (Fin n)) : ℕ := (U.filter (fun j => π i ≤ π j)).card

private theorem neigh_card (a : (Fin n) → Finset (Fin n)) (σ : (Equiv.Perm (Fin n))) (i : (Fin n)) :
    (neighborhood a σ i).card = (a i).card := by
  have eq : (neighborhood a σ i).image σ = a i := by
    ext j
    simp only [mem_image, neighborhood, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨v,h,rfl⟩; exact h
    · intro h; exact ⟨σ.symm j, by simpa using h, σ.apply_symm_apply j⟩
  rw [← eq, card_image_of_injective _ σ.injective]

private theorem log_weight (a : (Fin n) → Finset (Fin n)) (π σ : (Equiv.Perm (Fin n))) (hs : ∀ i, σ i ∈ a i)
    (rows : List (Fin n)) (hp : rows.Pairwise (fun i j => π i < π j))
    (ht : ∀ i ∈ rows, ∀ j, π i ≤ π j → j ∈ rows) :
    Pcx495Greedy.weight a (fun σ : (Equiv.Perm (Fin n)) => ⇑σ) σ rows (rows.toFinset.image σ) =
      Real.exp (-(∑ i ∈ rows.toFinset, Real.log (rank (neighborhood a σ i) π i))) := by
  classical
  induction rows with
  | nil => simp [Pcx495Greedy.weight]
  | cons i rows ih =>
    obtain ⟨hi,hp⟩ := List.pairwise_cons.mp hp
    have hnot : i ∉ rows := fun hh => lt_irrefl (π i) (hi i hh)
    have ht' : ∀ j ∈ rows, ∀ k, π j ≤ π k → k ∈ rows := by
      intro j hj k hk
      rcases List.mem_cons.mp (ht j (by simp [hj]) k hk) with rfl | hh
      · exact False.elim ((not_le_of_gt (hi j hj)) hk)
      · exact hh
    have he : ((i :: rows).toFinset.image σ).erase (σ i) = rows.toFinset.image σ := by
      rw [List.toFinset_cons, Finset.image_insert, Finset.erase_insert]
      simp only [Finset.mem_image, List.mem_toFinset]
      rintro ⟨j,h,e⟩
      exact hnot (σ.injective e ▸ h)
    have hc : ((i :: rows).toFinset.image σ ∩ a i).card = rank (neighborhood a σ i) π i := by
      have heq : (neighborhood a σ i |>.filter (fun j => π i ≤ π j)).image σ =
          (i :: rows).toFinset.image σ ∩ a i := by
        ext z
        simp only [Finset.mem_inter, Finset.mem_image, List.mem_toFinset, neighborhood,
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j,⟨ha,hij⟩,rfl⟩
          exact ⟨⟨j,ht i (by simp) j hij,rfl⟩,ha⟩
        · rintro ⟨⟨j,hj,rfl⟩,ha⟩
          refine ⟨j,⟨ha,?_⟩,rfl⟩
          rcases List.mem_cons.mp hj with rfl|hj
          · exact le_rfl
          · exact (hi j hj).le
      rw [← heq, card_image_of_injective _ σ.injective]; rfl
    have hr : 0 < rank (neighborhood a σ i) π i :=
      Finset.card_pos.mpr ⟨i, by simp [neighborhood, hs]⟩
    rw [Pcx495Greedy.weight, he, ih hp ht', hc]
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hnot), neg_add, Real.exp_add,
      Real.exp_neg (Real.log (rank (neighborhood a σ i) π i : ℝ)),
      Real.exp_log (by exact_mod_cast hr : (0:ℝ) < rank (neighborhood a σ i) π i)]

private theorem order_weight (a : (Fin n) → Finset (Fin n)) (π σ : (Equiv.Perm (Fin n))) (hs : ∀ i, σ i ∈ a i) :
    Pcx495Greedy.weight a (fun σ : (Equiv.Perm (Fin n)) => ⇑σ) σ (List.ofFn π.symm) univ =
      Real.exp (-(∑ i : (Fin n), Real.log (rank (neighborhood a σ i) π i))) := by
  classical
  have hUniv : (List.ofFn π.symm).toFinset = univ := by
    ext i
    simp only [List.mem_toFinset, List.mem_ofFn, Finset.mem_univ, iff_true]
    exact ⟨π i,π.symm_apply_apply i⟩
  have him : (List.ofFn π.symm).toFinset.image σ = univ := by
    rw [hUniv]
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨σ.symm j,σ.apply_symm_apply j⟩
  have hp : (List.ofFn π.symm).Pairwise (fun i j => π i < π j) := by
    rw [List.pairwise_ofFn]
    intro i j h
    simpa using h
  have h := log_weight a π σ hs (List.ofFn π.symm) hp
    (fun _ _ j _ => List.mem_toFinset.mp (hUniv ▸ Finset.mem_univ j))
  rwa [him,hUniv] at h

theorem bregman_of_rank (a : (Fin n) → Finset (Fin n))
    (hrank : ∀ (U : Finset (Fin n)) (i : (Fin n)), i ∈ U →
      (∑ π : (Equiv.Perm (Fin n)), Real.log (rank U π i)) =
        (n.factorial : ℝ) * (Real.log (U.card.factorial : ℝ) / U.card)) :
    ((Finset.univ.filter (fun σ : (Equiv.Perm (Fin n)) => ∀ i, σ i ∈ a i)).card : ℝ) ≤
      ∏ i : (Fin n), (if (a i).card = 0 then 0 else Real.exp (Real.log ((a i).card.factorial : ℝ) / (a i).card)) := by
  classical
  let s := Finset.univ.filter (fun σ : (Equiv.Perm (Fin n)) => ∀ i, σ i ∈ a i)
  let m : ℝ := s.card
  change m ≤ _
  by_cases z : s.Nonempty
  · have hm : 0 < m := by dsimp [m]; exact_mod_cast z.card_pos
    have hs (σ : (Equiv.Perm (Fin n))) (hσ : σ ∈ s) : ∀ i, σ i ∈ a i := (Finset.mem_filter.mp hσ).2
    have ha (i : (Fin n)) : (a i).card ≠ 0 := by
      obtain ⟨σ,hσ⟩ := z
      exact (Finset.card_pos.mpr ⟨σ i,hs σ hσ i⟩).ne'
    simp only [ha, ite_false, ← Real.exp_sum]
    rw [← Real.exp_log hm, Real.exp_le_exp]
    let L (π σ : (Equiv.Perm (Fin n))) := ∑ i : (Fin n), Real.log (rank (neighborhood a σ i) π i)
    let Q := ∑ i : (Fin n), Real.log ((a i).card.factorial : ℝ) / (a i).card
    have step (π : (Equiv.Perm (Fin n))) : m * Real.log m ≤ ∑ σ ∈ s, L π σ := by
      let W (σ : (Equiv.Perm (Fin n))) := Pcx495Greedy.weight a (fun σ : (Equiv.Perm (Fin n)) => ⇑σ) σ (List.ofFn π.symm) univ
      have hW (σ : (Equiv.Perm (Fin n))) (hσ : σ ∈ s) : W σ = Real.exp (-(L π σ)) :=
        order_weight a π σ (hs σ hσ)
      have hsum : ∑ σ ∈ s, W σ ≤ 1 := by
        apply Pcx495Greedy.weight_sum_le_one
        · exact List.nodup_ofFn.mpr π.symm.injective
        · intro σ hσ; exact σ.injective
        · intro σ hσ i hi; exact Finset.mem_inter.mpr ⟨Finset.mem_univ _,hs σ hσ _⟩
        · intro σ hσ τ hτ h
          apply Equiv.ext
          intro i
          exact h i (List.mem_ofFn.mpr ⟨π i,π.symm_apply_apply i⟩)
      have hop (σ : (Equiv.Perm (Fin n))) (hσ : σ ∈ s) : Real.log m - L π σ ≤ m*W σ - 1 := by
        have hw : 0 < W σ := by rw [hW σ hσ]; positivity
        have ht := Real.log_le_sub_one_of_pos (mul_pos hm hw)
        rw [Real.log_mul hm.ne' hw.ne', hW σ hσ, Real.log_exp] at ht
        rw [hW σ hσ]
        linarith
      have hh := Finset.sum_le_sum (fun σ hσ => hop σ hσ)
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hh
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hh
      change m * Real.log m - ∑ σ ∈ s, L π σ ≤ m * (∑ σ ∈ s, W σ) - m at hh
      have hmul := mul_le_mul_of_nonneg_left hsum hm.le
      linarith
    have hEq (σ : (Equiv.Perm (Fin n))) (hσ : σ ∈ s) : (∑ π : (Equiv.Perm (Fin n)), L π σ) = (n.factorial : ℝ) * Q := by
      unfold L Q
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hrank (neighborhood a σ i) i (by simp [neighborhood,hs σ hσ]), neigh_card]
    have full := Finset.sum_le_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin n)))) (fun π _ => step π)
    rw [Finset.sum_comm] at full
    have rr : (∑ σ ∈ s, ∑ π : (Equiv.Perm (Fin n)), L π σ) = m * ((n.factorial : ℝ)*Q) := by
      calc
        _ = ∑ σ ∈ s, (n.factorial : ℝ)*Q := Finset.sum_congr rfl hEq
        _ = _ := by simp [m]
    rw [rr] at full
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul] at full
    have hx : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    apply (le_of_mul_le_mul_left _ (mul_pos hx hm))
    calc
      ((n.factorial : ℝ)*m)*Real.log m = _ := by ring
      _ ≤ _ := full
      _ = ((n.factorial : ℝ)*m)*Q := by ring
  · have hz : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp z
    simp only [m,hz,Finset.card_empty,Nat.cast_zero]
    exact Finset.prod_nonneg fun i _ => by split <;> positivity

end Pcx495Bregman

namespace Lpcx495Moment

open Real

noncomputable def f (k : ℕ) : ℝ := if k = 0 then 0 else exp (log (k.factorial : ℝ) / k)

lemma f_nonneg (k : ℕ) : 0 ≤ f k := by unfold f; split <;> positivity

lemma f_pos {k : ℕ} (hk : k ≠ 0) : 0 < f k := by unfold f; rw [ite_eq_right hk]; positivity

lemma f_pow {k : ℕ} (hk : k ≠ 0) : f k ^ k = k.factorial := by
  unfold f
  rw [ite_eq_right hk, ← exp_nat_mul]
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  rw [mul_div_cancel₀ _ hk', exp_log (by positivity)]

lemma log_factorial_stirling_upper {k : ℕ} (hk : k ≠ 0) :
    log (k.factorial : ℝ) ≤ (k + (1 / 2 : ℝ)) * log k - k + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have h := Stirling.log_stirlingSeq'_antitone (Nat.zero_le m)
  change log (Stirling.stirlingSeq (m + 1)) ≤ log (Stirling.stirlingSeq 1) at h
  have hp : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  rw [Stirling.stirlingSeq_one, log_div (exp_pos _).ne' (by positivity), log_exp,
    log_sqrt (by norm_num), Stirling.log_stirlingSeq_formula,
    log_mul (by norm_num : (2 : ℝ) ≠ 0) hp.ne', log_div hp.ne' (exp_pos _).ne', log_exp] at h
  linarith

lemma log_factorial_stirling_lower {k : ℕ} (hk : k ≠ 0) :
    (k : ℝ) * log k - k + log ((k : ℝ) + 1) / 2 ≤ log (k.factorial : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hp : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have h₂ := Stirling.log_stirlingSeq_bounded_by_constant m
  rw [Stirling.log_stirlingSeq_formula, log_mul (by norm_num : (2 : ℝ) ≠ 0) hp.ne',
    log_div hp.ne' (exp_pos _).ne', log_exp] at h₂
  have hlog2 : log 2 ≤ (1 : ℝ) := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlogadd : log ((m + 1 : ℕ) + (1 : ℝ)) ≤ log (2 * (m + 1 : ℕ)) := by
    apply log_le_log (by positivity)
    have : (0 : ℝ) ≤ m := by positivity
    push_cast
    linarith
  rw [log_mul (by norm_num : (2 : ℝ) ≠ 0) hp.ne'] at hlogadd
  linarith

lemma f_upper {k n : ℕ} (hk : k ≤ n) :
    exp 1 * f k ≤ k + log ((n : ℝ) + 1) / 2 + 2 := by
  have hL : 0 ≤ log ((n : ℝ) + 1) := log_nonneg (by linarith [show (0 : ℝ) ≤ n by positivity])
  by_cases h0 : k = 0
  · simp [h0, f]; linarith
  have hp : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
  have h1 : 1 ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
  have hlog : 0 ≤ log (k : ℝ) := log_nonneg h1
  let a := log (k : ℝ) / 2 + 1
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha' : a ≤ √(k : ℝ) := by
    have h := log_le_sub_one_of_pos (sqrt_pos.2 hp)
    rw [log_sqrt hp.le] at h
    dsimp [a]; linarith
  have hs := sq_sqrt hp.le
  have ha2 : a ^ 2 ≤ (k : ℝ) := by
    rw [← hs]
    exact pow_le_pow_left₀ ha ha' 2
  have hak : a ≤ (k : ℝ) := by
    have hk2 : (k : ℝ) ≤ (k : ℝ)^2 := by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr h1)]
    exact le_of_sq_le_sq (ha2.trans hk2) hp.le
  have hx : |a / (k : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg ha hp.le)]
    exact (div_le_one hp).2 hak
  have he := (abs_le.1 (abs_exp_sub_one_sub_id_le hx)).2
  have h_exp : exp (a / (k : ℝ)) ≤ 1 + a / (k : ℝ) + (a / (k : ℝ))^2 := by linarith
  have hcorr : (k : ℝ) * (a / (k : ℝ))^2 ≤ 1 := by
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (k : ℝ)^2), one_mul]
    exact mul_le_mul_of_nonneg_left ha2 hp.le |>.trans_eq (by ring)
  have hh : 1 + log (k.factorial : ℝ) / k ≤ log (k : ℝ) + a / k := by
    apply (mul_le_mul_iff_left₀ hp).mp
    have u : (1 + log (k.factorial : ℝ) / k) * k = k + log (k.factorial : ℝ) := by field_simp
    have v : (log (k : ℝ) + a / k) * k = k * log (k : ℝ) + a := by field_simp
    rw [u, v]
    dsimp [a]
    linarith [log_factorial_stirling_upper h0]
  have haL : a ≤ log ((n : ℝ) + 1) / 2 + 1 := by
    have hn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
    have hh := log_le_log hp (show (k : ℝ) ≤ (n : ℝ) + 1 by linarith)
    dsimp [a]; linarith
  calc
    exp 1 * f k = exp (1 + log (k.factorial : ℝ) / k) := by rw [f, ite_eq_right h0, exp_add]
    _ ≤ exp (log (k : ℝ) + a / k) := exp_le_exp.mpr hh
    _ = (k : ℝ) * exp (a / k) := by rw [exp_add, exp_log hp]
    _ ≤ (k : ℝ) * (1 + a / k + (a / k)^2) := mul_le_mul_of_nonneg_left h_exp hp.le
    _ = (k : ℝ) + a + (k : ℝ) * (a / k)^2 := by field_simp
    _ ≤ (k : ℝ) + log ((n : ℝ) + 1) / 2 + 2 := by linarith

lemma f_lower {n : ℕ} (hn : n ≠ 0) :
    (n : ℝ) * exp (log ((n : ℝ) + 1) / 2 / n) ≤ exp 1 * f n := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  calc
    _ = exp (log (n : ℝ) + log ((n : ℝ) + 1) / 2 / n) := by rw [exp_add, exp_log hp]
    _ ≤ exp (1 + log (n.factorial : ℝ) / n) := by
      apply exp_le_exp.mpr
      apply (mul_le_mul_iff_left₀ hp).mp
      have h := log_factorial_stirling_lower hn
      have hL : (log (n : ℝ) + log ((n : ℝ) + 1) / 2 / n) * n =
          (n : ℝ) * log n + log ((n : ℝ) + 1) / 2 := by field_simp
      have hR : (1 + log (n.factorial : ℝ) / n) * n = n + log (n.factorial : ℝ) := by field_simp
      rw [hL, hR]
      linarith
    _ = _ := by rw [f, ite_eq_right hn, exp_add]

noncomputable def overhead (n : ℕ) : ℝ := exp ((log ((n : ℝ) + 1) / 2 + 4) / n)

lemma overhead_one_le (n : ℕ) : 1 ≤ overhead n := by
  have hL : 0 ≤ log ((n : ℝ) + 1) := log_nonneg (by linarith [show (0 : ℝ) ≤ n by positivity])
  exact one_le_exp (by positivity)

lemma f_complement {d n : ℕ} (hd : d ≤ n) (hn : n ≠ 0) :
    f d + f (n - d) ≤ f n * overhead n := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  apply (mul_le_mul_iff_right₀ (exp_pos 1)).mp
  let L := log ((n : ℝ) + 1)
  have e₁ := f_upper hd
  have e₂ := f_upper (Nat.sub_le n d)
  rw [Nat.cast_sub hd] at e₂
  have hlog : (n : ℝ) + L + 4 ≤ (n : ℝ) * exp ((L + 4) / n) := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp ((L + 4) / n)) hp.le
    convert h using 1; field_simp; ring
  calc
    exp 1 * (f d + f (n - d)) ≤ (n : ℝ) + L + 4 := by dsimp [L]; linarith
    _ ≤ (n : ℝ) * exp ((L + 4) / n) := hlog
    _ = ((n : ℝ) * exp (L / 2 / n)) * overhead n := by
      rw [overhead, mul_assoc, ← exp_add]; dsimp [L]; congr 2; ring
    _ ≤ exp 1 * (f n * overhead n) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (f_lower hn) (exp_pos _).le

lemma f_complement_mul {d n : ℕ} {t : ℝ} (hd : d ≤ n) (hn : n ≠ 0) (ht : 1 ≤ t) :
    (f n + (t - 1) * f d) * (f n + (t - 1) * f (n - d)) ≤
      (f n * overhead n * ((t + 1) / 2))^2 := by
  have htn : 0 ≤ t - 1 := sub_nonneg.mpr ht
  have hf := f_nonneg n
  have hcomp := mul_le_mul_of_nonneg_left (f_complement hd hn) htn
  have h1 := mul_le_mul_of_nonneg_left (overhead_one_le n) hf
  have h : (f n + (t - 1) * f d + (f n + (t - 1) * f (n - d))) / 2 ≤
      f n * overhead n * ((t + 1) / 2) := by nlinarith only [hcomp, h1]
  calc
    _ ≤ ((f n + (t - 1) * f d + (f n + (t - 1) * f (n - d))) / 2)^2 := by
      nlinarith [sq_nonneg ((f n + (t - 1) * f d) - (f n + (t - 1) * f (n - d)))]
    _ ≤ _ := pow_le_pow_left₀ (by have := f_nonneg d; have := f_nonneg (n-d); positivity) h 2

lemma overhead_pow {n : ℕ} (hn : n ≠ 0) : (overhead n ^ n) ^ 2 ≤ 6561 * ((n : ℝ) + 1) := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  calc
    _ = exp (log ((n : ℝ) + 1) + 8) := by
      rw [overhead, ← exp_nat_mul, ← exp_nat_mul]; congr 1
      push_cast
      field_simp; ring
    _ = ((n : ℝ) + 1) * (exp 1)^8 := by rw [exp_add, exp_log (by positivity), ← exp_nat_mul]; norm_num
    _ ≤ _ := by
      rw [mul_comm]
      gcongr
      exact (pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_three.le 8).trans_eq (by norm_num)

open Finset
open scoped BigOperators

variable {n : ℕ}

def supportPerms (a : Fin n → Finset (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  univ.filter (fun σ => ∀ i, σ i ∈ a i)

@[simp] lemma mem_supportPerms {a : Fin n → Finset (Fin n)} {σ : Equiv.Perm (Fin n)} :
    σ ∈ supportPerms a ↔ ∀ i, σ i ∈ a i := by simp [supportPerms]

def hits (a : Fin n → Finset (Fin n)) (σ : Equiv.Perm (Fin n)) : ℕ :=
  (univ.filter (fun i => σ i ∈ a i)).card

lemma hits_le (a : Fin n → Finset (Fin n)) (σ : Equiv.Perm (Fin n)) : hits a σ ≤ n := by
  simpa [hits] using (card_filter_le univ (fun i => σ i ∈ a i))

def other (a : Fin n → Finset (Fin n)) (i : Fin n) : Finset (Fin n) := univ \ a i

lemma other_card (a : Fin n → Finset (Fin n)) (i : Fin n) :
    (other a i).card = n - (a i).card := by simp [other, card_sdiff_of_subset]

lemma hits_other (a : Fin n → Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    hits (other a) σ = n - hits a σ := by
  have h : (univ.filter (fun i => σ i ∈ other a i)) =
      univ \ univ.filter (fun i => σ i ∈ a i) := by ext i; simp [other]
  simp [hits, h, card_sdiff_of_subset]

lemma weighted_perm_term (t : ℝ) (a : Fin n → Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    t ^ hits a σ = ∏ i, (if σ i ∈ a i then t else 1) := by simp [hits, prod_ite]

lemma expanded_term (a : Fin n → Finset (Fin n)) (s : Finset (Fin n)) (t : ℝ) :
    (∑ σ : Equiv.Perm (Fin n), ∏ i ∈ s, (if σ i ∈ a i then t - 1 else 0)) =
    (t - 1)^s.card * (supportPerms (fun i => if i ∈ s then a i else univ)).card := by
  classical
  let b i := if i ∈ s then a i else univ
  have hb (σ : Equiv.Perm (Fin n)) : σ ∈ supportPerms b ↔ ∀ i ∈ s, σ i ∈ a i := by
    rw [mem_supportPerms]
    constructor
    · intro h i hi; simpa [b, hi] using h i
    · intro h i; by_cases hi : i ∈ s <;> simp [b, hi, h]
  have h (σ : Equiv.Perm (Fin n)) :
      (∏ i ∈ s, (if σ i ∈ a i then t - 1 else 0)) =
      if σ ∈ supportPerms b then (t - 1)^s.card else 0 := by
    by_cases hv : σ ∈ supportPerms b
    · rw [ite_eq_left hv, ← prod_const]
      exact prod_congr rfl (fun i hi => ite_eq_left ((hb σ).mp hv i hi))
    · have hbad : ∃ i ∈ s, σ i ∉ a i := by contrapose! hv; exact (hb σ).mpr hv
      obtain ⟨i, hi, hni⟩ := hbad
      rw [ite_eq_right hv]
      exact prod_eq_zero hi (by simp [hni])
  simp_rw [h, sum_ite, sum_const_zero, add_zero, sum_const, filter_univ_mem,
    nsmul_eq_mul, mul_comm ((t - 1)^s.card)]
  rfl

lemma weighted_perm_bound (a : Fin n → Finset (Fin n)) {t : ℝ} (ht : 1 ≤ t)
    (bregman : ∀ b : Fin n → Finset (Fin n), (supportPerms b).card ≤ ∏ i, f ((b i).card)) :
    (∑ σ : Equiv.Perm (Fin n), t ^ hits a σ) ≤ ∏ i, (f n + (t - 1) * f (a i).card) := by
  classical
  simp_rw [weighted_perm_term]
  have h (σ : Equiv.Perm (Fin n)) (i : Fin n) :
      (if σ i ∈ a i then t else 1) = 1 + (if σ i ∈ a i then t - 1 else 0) := by split <;> ring
  simp_rw [h, prod_one_add]
  rw [sum_comm]
  simp_rw [expanded_term]
  simp_rw [add_comm (f n), prod_add]
  apply sum_le_sum
  intro s hs
  calc
    _ ≤ (t - 1)^s.card * ∏ i, f ((if i ∈ s then a i else univ).card) :=
      mul_le_mul_of_nonneg_left (bregman _) (pow_nonneg (sub_nonneg.mpr ht) _)
    _ = _ := by
      simp_rw [apply_ite Finset.card, apply_ite f, prod_ite, Finset.card_univ, Fintype.card_fin,
        filter_univ_mem, ← sdiff_eq_filter, prod_mul_distrib, prod_const]
      ring

theorem complementary_real (a : Fin n → Finset (Fin n)) {t : ℝ} (ht : 1 ≤ t)
    (bregman : ∀ b : Fin n → Finset (Fin n), (supportPerms b).card ≤ ∏ i, f ((b i).card)) :
    (∑ σ : Equiv.Perm (Fin n), t ^ hits a σ) * (∑ σ : Equiv.Perm (Fin n), t ^ (n - hits a σ)) ≤
      6561 * ((n : ℝ) + 1) * (n.factorial : ℝ)^2 * (((t + 1) / 2)^2)^n := by
  classical
  by_cases hn : n = 0
  · subst n
    simp [hits]
  have htn : 0 ≤ t - 1 := sub_nonneg.mpr ht
  have ht0 := (zero_le_one' ℝ).trans ht
  have hna (a' : Fin n → Finset (Fin n)) :
      0 ≤ ∑ σ : Equiv.Perm (Fin n), t ^ hits a' σ := by positivity
  have hprod (a' : Fin n → Finset (Fin n)) :
      0 ≤ ∏ i, (f n + (t - 1) * f (a' i).card) :=
    prod_nonneg (fun i _ => add_nonneg (f_nonneg _) (mul_nonneg htn (f_nonneg _)))
  simp_rw [← hits_other a]
  calc
    _ ≤ (∏ i, (f n + (t - 1) * f (a i).card)) * (∏ i, (f n + (t - 1) * f (other a i).card)) :=
      mul_le_mul (weighted_perm_bound a ht bregman) (weighted_perm_bound (other a) ht bregman)
        (hna _) (hprod _)
    _ ≤ ∏ i : Fin n, (f n * overhead n * ((t + 1) / 2))^2 := by
      rw [← prod_mul_distrib]
      refine prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
      · have h₁ := f_nonneg n
        have h₂ := f_nonneg (a i).card
        have h₃ := f_nonneg (other a i).card
        positivity
      · rw [other_card]
        exact f_complement_mul ((Finset.card_le_univ (a i)).trans_eq (Fintype.card_fin n)) hn ht
    _ = (n.factorial : ℝ)^2 * (overhead n ^ n)^2 * (((t + 1) / 2)^2)^n := by
      rw [prod_const, card_univ, Fintype.card_fin, pow_right_comm, mul_pow, mul_pow, mul_pow, mul_pow,
        f_pow hn, pow_right_comm ((t + 1) / 2)]
    _ ≤ _ := by
      have h := overhead_pow hn
      rw [mul_comm (6561 * ((n : ℝ) + 1)) _]
      gcongr

theorem complementary_nat (a : Fin n → Finset (Fin n)) {t : ℕ} (ht : 1 ≤ t)
    (bregman : ∀ b : Fin n → Finset (Fin n), (supportPerms b).card ≤ ∏ i, f ((b i).card)) :
    4^n * (∑ σ : Equiv.Perm (Fin n), t ^ hits a σ) * (∑ σ : Equiv.Perm (Fin n), t ^ (n - hits a σ)) ≤
      6561 * (n + 1) * n.factorial^2 * ((t + 1)^2)^n := by
  have h := complementary_real a (t := (t : ℝ)) (by exact_mod_cast ht) bregman
  have hh := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (4 : ℝ)^n)
  have he : (4 : ℝ)^n * ((((t : ℝ) + 1) / 2)^2)^n = (((t : ℝ) + 1)^2)^n := by
    rw [← mul_pow]; congr 1; ring
  rw [← mul_assoc] at hh
  rw [show (4 : ℝ)^n * (6561 * ((n : ℝ) + 1) * (n.factorial : ℝ)^2 * ((((t : ℝ) + 1) / 2)^2)^n) =
      6561 * ((n : ℝ) + 1) * (n.factorial : ℝ)^2 * ((4 : ℝ)^n * ((((t : ℝ) + 1) / 2)^2)^n) by ring,
    he] at hh
  exact_mod_cast hh

end Lpcx495Moment

namespace Pcx495Bregman

theorem bregman {n : ℕ} (a : Fin n → Finset (Fin n)) :
    ((Lpcx495Moment.supportPerms a).card : ℝ) ≤ ∏ i, Lpcx495Moment.f (a i).card := by
  exact bregman_of_rank a (fun _ _ hi => Pcx495Rank.sum_log_rank_uniform hi)

end Pcx495Bregman

namespace Pcx495Pattern

private theorem port_moment {n N : ℕ} (p : Fin n → Fin n → Fin N) (S : Finset (Fin N))
    {t : ℕ} (ht : 1 ≤ t) :
    4^n * (∑ σ : Equiv.Perm (Fin n), t ^ Pcx495Fiber.hits p S σ) *
      (∑ σ : Equiv.Perm (Fin n), t ^ (n - Pcx495Fiber.hits p S σ)) ≤
      6561 * (n + 1) * n.factorial^2 * ((t + 1)^2)^n := by
  let a (i : Fin n) := Finset.univ.filter (fun j => p i j ∈ S)
  have h (σ : Equiv.Perm (Fin n)) : Lpcx495Moment.hits a σ = Pcx495Fiber.hits p S σ := by
    unfold Lpcx495Moment.hits Pcx495Fiber.hits Pcx495Fiber.hitSet
    apply congrArg Finset.card
    ext i
    simp [a]
  simpa only [h] using Lpcx495Moment.complementary_nat a ht Pcx495Bregman.bregman

end Pcx495Pattern

end PEqualNP.Outside.L_pcx_495_aux

open Classical in
open PEqualNP.Outside.L_pcx_495_aux in
set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_pcx_495 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ n N : Nat,
  let V := Fin n
  ∀ (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
    (p : V → V → Fin N) (D S I O : Finset (Fin N)),
    (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) →
    let cov := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
    let sel := fun (C : Finset (Fin N)) =>
      cov C ∧ (∀ B, cov B → C.sum w ≤ B.sum w) ∧ I ⊆ C ∧ Disjoint O C
    let reads := fun (C : Finset (Fin N)) (σ : Equiv.Perm V) =>
      ∀ i j, p i j ∈ C ↔ σ i = j
    (∀ C, sel C → ∃ σ, reads C σ) →
    (∀ σ, ∃ C, sel C ∧ reads C σ) →
    let patterns := D.powerset.filter (fun A => ∃ C, sel C ∧ C ∩ D = A)
    let μ := fun (σ : Equiv.Perm V) =>
      (patterns.filter (fun A => ∃ C, sel C ∧ C ∩ D = A ∧ reads C σ)).card
    let T := Finset.univ.sum μ
    let r := patterns.card
    (∀ b : Nat, (∀ σ, μ σ ≤ b) →
      16^n * T^4 ≤ 6561*(n+1) * (r*b*n.factorial)^2 * 25^n) ∧
    32^n * T^6 ≤ 6561*(n+1) * r^3 * n.factorial^2 * 81^n *
      (Finset.univ.sum (fun σ => (μ σ)^3))) := by
  intro n N V G w p D S I O hS cov sel reads hreads _
  exact Pcx495Pattern.cover_bounds G w p D S I O hS hreads
    (Pcx495Pattern.port_moment p S (t := 4) (by decide))
    (Pcx495Pattern.port_moment p S (t := 8) (by decide))
