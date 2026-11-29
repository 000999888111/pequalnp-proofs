import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2358_aux

theorem sup_feas {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f g : ι → ℤ) (t : ℤ)
    (h : ∀ i ∈ s, f i - g i ≤ t) : s.sup' hs f - s.sup' hs g ≤ t := by
  obtain ⟨j, hj, hjv⟩ := Finset.exists_mem_eq_sup' hs f
  rw [hjv]
  have h1 := h j hj
  have h2 : g j ≤ s.sup' hs g := Finset.le_sup' g hj
  linarith

theorem inf_feas {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f g : ι → ℤ) (t : ℤ)
    (h : ∀ i ∈ s, f i - g i ≤ t) : s.inf' hs f - s.inf' hs g ≤ t := by
  obtain ⟨j, hj, hju⟩ := Finset.exists_mem_eq_inf' hs g
  rw [hju]
  have h1 := h j hj
  have h2 : s.inf' hs f ≤ f j := Finset.inf'_le f hj
  linarith

theorem phi_split (K : Finset ℤ) (s s' : ℤ) (h : s ≤ s') :
    ((K.filter (fun t => t < s')).card : ℤ) =
      ((K.filter (fun t => t < s)).card : ℤ) + ((K.filter (fun t => s ≤ t ∧ t < s')).card : ℤ) := by
  have e1 : K.filter (fun t => t < s') =
      K.filter (fun t => t < s) ∪ K.filter (fun t => s ≤ t ∧ t < s') := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h3 : t < s
      · exact Or.inl ⟨h1, h3⟩
      · exact Or.inr ⟨h1, by omega, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨h1, by omega⟩
      · exact ⟨h1, h3⟩
  have d : Disjoint (K.filter (fun t => t < s)) (K.filter (fun t => s ≤ t ∧ t < s')) := by
    rw [Finset.disjoint_filter]
    intro t _ h1 h2
    omega
  rw [e1, Finset.card_union_of_disjoint d]
  push_cast
  ring

theorem mid_le (K : Finset ℤ) (s s' : ℤ) (h : s ≤ s') :
    ((K.filter (fun t => s ≤ t ∧ t < s')).card : ℤ) ≤ s' - s := by
  have h1 : K.filter (fun t => s ≤ t ∧ t < s') ⊆ Finset.Ico s s' := by
    intro t ht
    simp only [Finset.mem_filter] at ht
    simp only [Finset.mem_Ico]
    exact ht.2
  have h2 := Finset.card_le_card h1
  rw [Int.card_Ico] at h2
  omega

theorem mid_eq (K : Finset ℤ) (s s' : ℤ) (h : s ≤ s') (hK : ∀ t, s ≤ t → t < s' → t ∈ K) :
    ((K.filter (fun t => s ≤ t ∧ t < s')).card : ℤ) = s' - s := by
  have h1 : K.filter (fun t => s ≤ t ∧ t < s') = Finset.Ico s s' := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨hK t h.1 h.2, h⟩
  rw [h1, Int.card_Ico]
  omega

def phi (K : Finset ℤ) (s : ℤ) : ℤ := ((K.filter (fun t => t < s)).card : ℤ)

theorem phi_mono_lip (K : Finset ℤ) (s s' : ℤ) (h : s ≤ s') :
    0 ≤ phi K s' - phi K s ∧ phi K s' - phi K s ≤ s' - s := by
  unfold phi
  rw [phi_split K s s' h]
  have := mid_le K s s' h
  constructor
  · have : (0 : ℤ) ≤ ((K.filter (fun t => s ≤ t ∧ t < s')).card : ℤ) := by positivity
    linarith
  · linarith

theorem phi_iso (K : Finset ℤ) (s s' : ℤ) (h : s ≤ s') (hK : ∀ t, s ≤ t → t < s' → t ∈ K) :
    phi K s' - phi K s = s' - s := by
  unfold phi
  rw [phi_split K s s' h, mid_eq K s s' h hK]
  ring

theorem phi_bounds (K : Finset ℤ) (s : ℤ) : 0 ≤ phi K s ∧ phi K s ≤ (K.card : ℤ) := by
  unfold phi
  constructor
  · positivity
  · exact_mod_cast Finset.card_filter_le K _

theorem phi_feas (K : Finset ℤ) (s s' t : ℤ) (ht : 0 ≤ t) (h : s' - s ≤ t) :
    phi K s' - phi K s ≤ t := by
  rcases le_total s s' with h1 | h1
  · have := (phi_mono_lip K s s' h1).2
    linarith
  · have := (phi_mono_lip K s' s h1).1
    linarith

theorem phi_obs (K : Finset ℤ) (s s' : ℤ)
    (hK : ∀ t, min s s' ≤ t → t < max s s' → t ∈ K) : phi K s' - phi K s = s' - s := by
  rcases le_total s s' with h1 | h1
  · rw [min_eq_left h1, max_eq_right h1] at hK
    exact phi_iso K s s' h1 hK
  · rw [min_eq_right h1, max_eq_left h1] at hK
    have := phi_iso K s' s h1 hK
    linarith

theorem main (n : ℕ) (m : Fin n → ℕ) (hm : ∀ idx, 0 < m idx)
    (X : Finset (Fin n → ℤ)) (a : Fin n → ℤ) (B : ℕ) (ha : a ∈ X)
    (hB : ∀ z ∈ X, (∑ coord, m coord * (z coord - a coord).natAbs) ≤ B) :
    ((∃ (N : ℕ) (c : Fin N → Fin N → Option ℤ)
        (src dst : ((label : Fin n) × Fin (m label)) → Fin N)
        (shift : ((label : Fin n) × Fin (m label)) → ℤ),
        ∀ z, z ∈ X ↔ ∃ h : Fin N → ℤ,
          (∀ u v t, c u v = some t → h v - h u ≤ t) ∧
          ∀ o : ((label : Fin n) × Fin (m label)), z o.1 = shift o + h (dst o) - h (src o)) ↔
      ∃ q : {row // row ∈ X} → ((label : Fin n) × Fin (m label)) × Bool → Fin (B+1),
        (∀ x, x.val = a → ∀ u, (q x u).val = 0) ∧
        (∀ x o, a o.1 + ((q x (o,true)).val : ℤ) - ((q x (o,false)).val : ℤ) = x.val o.1) ∧
        ∀ g : ((label : Fin n) × Fin (m label)) × Bool → Fin (B+1),
          (∀ u v, ∃ x, ((g v).val : ℤ) - ((g u).val : ℤ) ≤ ((q x v).val : ℤ) - ((q x u).val : ℤ)) →
          (∀ o : ((label : Fin n) × Fin (m label)),
            a o.1 + ((g (o,true)).val : ℤ) - ((g (o,false)).val : ℤ) =
              a o.1 + ((g (⟨o.1, ⟨0, hm o.1⟩⟩, true)).val : ℤ) -
                ((g (⟨o.1, ⟨0, hm o.1⟩⟩, false)).val : ℤ)) →
          (fun i => a i + ((g (⟨i, ⟨0, hm i⟩⟩, true)).val : ℤ) -
              ((g (⟨i, ⟨0, hm i⟩⟩, false)).val : ℤ)) ∈ X) := by
  classical
  have hXne : (Finset.univ : Finset {row // row ∈ X}).Nonempty := ⟨⟨a, ha⟩, Finset.mem_univ _⟩
  constructor
  · rintro ⟨N, c, src, dst, shift, rep⟩
    have hW : ∀ x : {row // row ∈ X}, ∃ h : Fin N → ℤ,
        (∀ u v t, c u v = some t → h v - h u ≤ t) ∧
        ∀ o : ((label : Fin n) × Fin (m label)), x.val o.1 = shift o + h (dst o) - h (src o) :=
      fun x => (rep x.val).1 x.2
    choose W hWf hWo using hW
    let xa : {row // row ∈ X} := ⟨a, ha⟩
    let D : {row // row ∈ X} → Fin N → ℤ := fun x k => W x k - W xa k
    have hDobs : ∀ x o, D x (dst o) - D x (src o) = x.val o.1 - a o.1 := by
      intro x o
      have h1 := hWo x o
      have h2 := hWo xa o
      simp only [D]
      have h3 : xa.val = a := rfl
      rw [h3] at h2
      linarith
    let node : ((label : Fin n) × Fin (m label)) × Bool → Fin N :=
      fun u => if u.2 then dst u.1 else src u.1
    let K : {row // row ∈ X} → Finset ℤ := fun x =>
      Finset.univ.biUnion (fun o : ((label : Fin n) × Fin (m label)) =>
        Finset.Ico (min (D x (src o)) (D x (dst o))) (max (D x (src o)) (D x (dst o))))
    let P : {row // row ∈ X} → Fin N → ℤ := fun x k => phi (K x) (D x k)
    have hKcard : ∀ x : {row // row ∈ X}, ((K x).card : ℤ) ≤ B := by
      intro x
      have h1 : (K x).card ≤ ∑ o : ((label : Fin n) × Fin (m label)),
          (Finset.Ico (min (D x (src o)) (D x (dst o))) (max (D x (src o)) (D x (dst o)))).card :=
        Finset.card_biUnion_le
      have h2 : ∀ o : ((label : Fin n) × Fin (m label)),
          (Finset.Ico (min (D x (src o)) (D x (dst o))) (max (D x (src o)) (D x (dst o)))).card =
            (x.val o.1 - a o.1).natAbs := by
        intro o
        rw [Int.card_Ico]
        have := hDobs x o
        rcases le_total (D x (src o)) (D x (dst o)) with h | h
        · rw [min_eq_left h, max_eq_right h]
          omega
        · rw [min_eq_right h, max_eq_left h]
          omega
      have h3 : ∑ o : ((label : Fin n) × Fin (m label)), (x.val o.1 - a o.1).natAbs =
          ∑ i, m i * (x.val i - a i).natAbs := by
        rw [Fintype.sum_sigma]
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      have h4 := hB x.val x.2
      simp only [h2] at h1
      rw [h3] at h1
      exact_mod_cast le_trans h1 h4
    have hPB : ∀ x k, 0 ≤ P x k ∧ P x k ≤ B := by
      intro x k
      have h1 := phi_bounds (K x) (D x k)
      have h2 := hKcard x
      exact ⟨h1.1, le_trans h1.2 h2⟩
    have hobsP : ∀ x o, P x (dst o) - P x (src o) = x.val o.1 - a o.1 := by
      intro x o
      rw [← hDobs x o]
      apply phi_obs
      intro t h1 h2
      simp only [K, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_Ico]
      exact ⟨o, h1, h2⟩
    have hPf : ∀ x u v t, c u v = some t → P x v - P x u ≤ t - (W xa v - W xa u) := by
      intro x u v t huv
      apply phi_feas
      · have := hWf xa u v t huv
        linarith
      · have := hWf x u v t huv
        simp only [D]
        linarith
    let q : {row // row ∈ X} → ((label : Fin n) × Fin (m label)) × Bool → Fin (B+1) :=
      fun x u => ⟨(P x (node u)).toNat, by have := hPB x (node u); omega⟩
    have hq : ∀ x u, ((q x u).val : ℤ) = P x (node u) := by
      intro x u
      have := hPB x (node u)
      simp only [q]
      omega
    refine ⟨q, ?_, ?_, ?_⟩
    · intro x hx u
      have hxa : x = xa := Subtype.ext hx
      have hD : ∀ k, D x k = 0 := fun k => by simp only [D, hxa]; ring
      have hK : K x = ∅ := by
        ext t
        simp [K, hD]
      have h1 : P x (node u) = 0 := by
        simp only [P, hK, phi, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
      have h2 := hq x u
      omega
    · intro x o
      rw [hq, hq]
      have := hobsP x o
      simp only [node, ite_true, Bool.false_eq_true, ite_false]
      linarith
    · intro g hg hcons
      by_cases hn : n = 0
      · subst hn
        have : (fun i : Fin 0 => a i + ((g (⟨i, ⟨0, hm i⟩⟩, true)).val : ℤ) -
            ((g (⟨i, ⟨0, hm i⟩⟩, false)).val : ℤ)) = a := funext (fun i => i.elim0)
        rw [this]
        exact ha
      have hE : (Finset.univ : Finset (((label : Fin n) × Fin (m label)) × Bool)).Nonempty :=
        ⟨(⟨⟨0, by omega⟩, ⟨0, hm _⟩⟩, false), Finset.mem_univ _⟩
      let gv : ((label : Fin n) × Fin (m label)) × Bool → ℤ := fun u => ((g u).val : ℤ)
      let M : ((label : Fin n) × Fin (m label)) × Bool → Fin N → ℤ := fun u k =>
        Finset.univ.sup' hXne (fun x => P x k - P x (node u) + gv u)
      let hr : Fin N → ℤ := fun k => Finset.univ.inf' hE (fun u => M u k)
      have hrf : ∀ u v t, c u v = some t → hr v - hr u ≤ t - (W xa v - W xa u) := by
        intro u v t huv
        apply inf_feas
        intro w _
        apply sup_feas
        intro x _
        have := hPf x u v t huv
        linarith
      have hrnode : ∀ v, hr (node v) = gv v := by
        intro v
        apply le_antisymm
        · have h1 : hr (node v) ≤ M v (node v) := Finset.inf'_le _ (Finset.mem_univ v)
          have h2 : M v (node v) = gv v := by
            simp only [M, sub_self, zero_add]
            exact Finset.sup'_const hXne _
          linarith
        · apply Finset.le_inf'
          intro u _
          obtain ⟨x, hx⟩ := hg u v
          have h1 : P x (node v) - P x (node u) + gv u ≤ M u (node v) :=
            Finset.le_sup' (fun x => P x (node v) - P x (node u) + gv u) (Finset.mem_univ x)
          rw [hq, hq] at hx
          simp only [gv] at h1 ⊢
          linarith
      apply (rep _).2
      refine ⟨fun k => W xa k + hr k, ?_, ?_⟩
      · intro u v t huv
        have := hrf u v t huv
        linarith
      · intro o
        have h1 := hrnode (o, true)
        have h2 := hrnode (o, false)
        have h3 := hWo xa o
        have h4 := hcons o
        have h5 : xa.val = a := rfl
        rw [h5] at h3
        simp only [node, ite_true, Bool.false_eq_true, ite_false, gv] at h1 h2
        show a o.1 + ((g (⟨o.1, ⟨0, hm o.1⟩⟩, true)).val : ℤ) -
            ((g (⟨o.1, ⟨0, hm o.1⟩⟩, false)).val : ℤ) =
          shift o + (W xa (dst o) + hr (dst o)) - (W xa (src o) + hr (src o))
        linarith
  · rintro ⟨q, hq0, hqobs, hqcl⟩
    let e := Fintype.equivFin (((label : Fin n) × Fin (m label)) × Bool)
    let cb : ((label : Fin n) × Fin (m label)) × Bool → ((label : Fin n) × Fin (m label)) × Bool → ℤ :=
      fun u v => Finset.univ.sup' hXne (fun x => ((q x v).val : ℤ) - ((q x u).val : ℤ))
    refine ⟨Fintype.card (((label : Fin n) × Fin (m label)) × Bool),
      fun u v => some (cb (e.symm u) (e.symm v)), fun o => e (o, false), fun o => e (o, true),
      fun o => a o.1, ?_⟩
    intro z
    constructor
    · intro hz
      refine ⟨fun k => ((q ⟨z, hz⟩ (e.symm k)).val : ℤ), ?_, ?_⟩
      · intro u v t huv
        simp only [Option.some.injEq] at huv
        subst huv
        exact Finset.le_sup' (fun x => ((q x (e.symm v)).val : ℤ) - ((q x (e.symm u)).val : ℤ))
          (Finset.mem_univ ⟨z, hz⟩)
      · intro o
        simp only [Equiv.symm_apply_apply]
        have := hqobs ⟨z, hz⟩ o
        linarith
    · rintro ⟨h, hfeas, hobs⟩
      by_cases hn : n = 0
      · subst hn
        have : z = a := funext (fun i => i.elim0)
        rw [this]
        exact ha
      have hE : (Finset.univ : Finset (((label : Fin n) × Fin (m label)) × Bool)).Nonempty :=
        ⟨(⟨⟨0, by omega⟩, ⟨0, hm _⟩⟩, false), Finset.mem_univ _⟩
      let μ := Finset.univ.inf' hE (fun u => h (e u))
      have hμ : ∀ u, μ ≤ h (e u) := fun u => Finset.inf'_le _ (Finset.mem_univ u)
      obtain ⟨u0, -, hu0⟩ := Finset.exists_mem_eq_inf' hE (fun u => h (e u))
      have hqB : ∀ x u, ((q x u).val : ℤ) ≤ B := fun x u => by
        have := (q x u).isLt
        omega
      have hdiff : ∀ u v, h (e v) - h (e u) ≤ cb u v := by
        intro u v
        exact hfeas (e u) (e v) (cb u v) (by simp)
      have hbd : ∀ u, h (e u) - μ ≤ B := by
        intro u
        have h1 := hdiff u0 u
        obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup' hXne
          (fun x => ((q x u).val : ℤ) - ((q x u0).val : ℤ))
        have h0 : cb u0 u = ((q x u).val : ℤ) - ((q x u0).val : ℤ) := hx
        have h2 := hqB x u
        have h3 : (0:ℤ) ≤ ((q x u0).val : ℤ) := by positivity
        have h4 : μ = h (e u0) := hu0
        linarith
      let g : ((label : Fin n) × Fin (m label)) × Bool → Fin (B+1) :=
        fun u => ⟨(h (e u) - μ).toNat, by have := hbd u; have := hμ u; omega⟩
      have hg : ∀ u, ((g u).val : ℤ) = h (e u) - μ := fun u => by
        have := hμ u
        simp only [g]
        omega
      have hobs' : ∀ o : ((label : Fin n) × Fin (m label)),
          z o.1 = a o.1 + h (e (o, true)) - h (e (o, false)) := fun o => hobs o
      have key := hqcl g ?_ ?_
      · convert key using 1
        funext i
        rw [hg, hg]
        have := hobs' ⟨i, ⟨0, hm i⟩⟩
        linarith
      · intro u v
        obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup' hXne
          (fun x => ((q x v).val : ℤ) - ((q x u).val : ℤ))
        refine ⟨x, ?_⟩
        rw [hg, hg]
        have := hdiff u v
        have hcb : cb u v = ((q x v).val : ℤ) - ((q x u).val : ℤ) := hx
        linarith
      · intro o
        rw [hg, hg, hg, hg]
        have h1 := hobs' o
        have h2 := hobs' ⟨o.1, ⟨0, hm o.1⟩⟩
        linarith

end PEqualNP.Outside.L_lib_2358_aux

open PEqualNP.Outside.L_lib_2358_aux in
theorem PEqualNP.Outside.L_lib_2358 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n : ℕ) (m : Fin n → ℕ) (hm : ∀ idx, 0 < m idx),
  let I := Fin n
  let O := (label : I) × Fin (m label)
  let E := O × Bool
  ∀ (X : Finset (I → ℤ)) (a : I → ℤ) (B : ℕ), a ∈ X →
    (∀ z ∈ X, (∑ coord, m coord * (z coord - a coord).natAbs) ≤ B) →
    ((∃ (N : ℕ) (c : Fin N → Fin N → Option ℤ)
        (src dst : O → Fin N) (shift : O → ℤ),
        ∀ z, z ∈ X ↔ ∃ h : Fin N → ℤ,
          (∀ u v t, c u v = some t → h v - h u ≤ t) ∧
          ∀ o : O, z o.1 = shift o + h (dst o) - h (src o)) ↔
      ∃ q : {row // row ∈ X} → E → Fin (B+1),
        let val := fun (g : E → Fin (B+1)) (u : E) => ((g u).val : ℤ)
        let obs := fun (g : E → Fin (B+1)) (o : O) =>
          a o.1 + val g (o,true) - val g (o,false)
        let read := fun (g : E → Fin (B+1)) (i : I) => obs g ⟨i,⟨0,hm i⟩⟩
        (∀ x, x.val = a → ∀ u, (q x u).val = 0) ∧
        (∀ x o, obs (q x) o = x.val o.1) ∧
        ∀ g : E → Fin (B+1),
          (∀ u v, ∃ x, val g v - val g u ≤ val (q x) v - val (q x) u) →
          (∀ o : O, obs g o = read g o.1) → read g ∈ X)) := by
  intro n m hm I O E X a B ha hB
  exact main n m hm X a B ha hB
