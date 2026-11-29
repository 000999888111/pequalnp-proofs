import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Relation

open scoped Pointwise

namespace PEqualNP.Outside.L_lib_2616

variable {n : Nat} (par : Fin n → Fin (n+1))

def E (S : Finset (Fin (n+1))) : Finset (Fin n) :=
  Finset.univ.filter (fun j : Fin n => j.succ ∈ S ∧ par j ∈ S)

def Conn (S : Finset (Fin (n+1))) : Prop := S.Nonempty ∧
  ∀ T : Finset (Fin (n+1)), T ⊆ S → T.Nonempty → T ≠ S →
    ∃ j ∈ E par S, ¬(j.succ ∈ T ↔ par j ∈ T)

def Cut (j : Fin n) (D : Finset (Fin (n+1))) : Prop :=
  (j.succ ∈ D ↔ par j ∉ D) ∧ ∀ k, k ≠ j → (k.succ ∈ D ↔ par k ∈ D)

def PR (x y : Fin (n+1)) : Prop := ∃ k : Fin n, k.succ = x ∧ par k = y

lemma mem_E {S : Finset (Fin (n+1))} {j : Fin n} :
    j ∈ E par S ↔ j.succ ∈ S ∧ par j ∈ S := by
  simp [E]

lemma E_mono {S S' : Finset (Fin (n+1))} (h : S ⊆ S') : E par S ⊆ E par S' := by
  intro k hk
  rw [mem_E] at hk ⊢
  exact ⟨h hk.1, h hk.2⟩

lemma E_single (hpar : ∀ j, (par j).val ≤ j.val) (v : Fin (n+1)) : E par {v} = ∅ := by
  ext k
  simp only [mem_E, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : k.succ = par k := h1.trans h2.symm
    have h4 := congrArg Fin.val h3
    rw [Fin.val_succ] at h4
    have := hpar k
    omega
  · intro h
    simp at h

lemma conn_single (v : Fin (n+1)) : Conn par {v} := by
  refine ⟨Finset.singleton_nonempty v, ?_⟩
  intro T hT hTne hTne'
  rcases Finset.subset_singleton_iff.1 hT with h | h
  · subst h; exact absurd hTne (by simp)
  · exact absurd h hTne'

lemma conn_part {V U : Finset (Fin (n+1))} {j : Fin n} (hV : Conn par V) (hUV : U ⊆ V)
    (hj : j ∈ E par V) (hjU : j.succ ∈ U ↔ par j ∉ U)
    (hk : ∀ k ∈ E par V, k ≠ j → (k.succ ∈ U ↔ par k ∈ U)) : Conn par U := by
  have hj' := (mem_E par).1 hj
  refine ⟨?_, ?_⟩
  · by_cases h : j.succ ∈ U
    · exact ⟨_, h⟩
    · exact ⟨par j, by tauto⟩
  · intro T hTU hTne hTU'
    have hex : ∃ x ∈ U, x ∉ T := by
      by_contra hc
      push_neg at hc
      exact hTU' (Finset.Subset.antisymm hTU hc)
    obtain ⟨x, hxU, hxT⟩ := hex
    by_cases hc : j.succ ∈ T ∨ par j ∈ T
    · obtain ⟨k, hkE, hkT⟩ := hV.2 (T ∪ (V \ U))
        (Finset.union_subset (hTU.trans hUV) Finset.sdiff_subset)
        (hTne.mono Finset.subset_union_left) (by
          intro h
          have : x ∈ T ∪ (V \ U) := by rw [h]; exact hUV hxU
          simp [hxT, hxU] at this)
      have hkE' := (mem_E par).1 hkE
      simp only [Finset.mem_union, Finset.mem_sdiff] at hkT
      by_cases hkj : k = j
      · subst hkj
        exfalso
        have a1 := @hTU k.succ
        have a2 := @hTU (par k)
        tauto
      · have hk' := hk k hkE hkj
        by_cases hkU : k.succ ∈ U
        · have hpU : par k ∈ U := hk'.1 hkU
          refine ⟨k, (mem_E par).2 ⟨hkU, hpU⟩, ?_⟩
          simp only [hkU, hpU, not_true_eq_false, and_false, or_false] at hkT
          exact hkT
        · exfalso
          have hpU : par k ∉ U := fun h => hkU (hk'.2 h)
          tauto
    · obtain ⟨k, hkE, hkT⟩ := hV.2 T (hTU.trans hUV) hTne (by
          intro h
          exact hxT (h ▸ hUV hxU))
      have hkE' := (mem_E par).1 hkE
      by_cases hkj : k = j
      · subst hkj
        exfalso
        tauto
      · have hk' := hk k hkE hkj
        by_cases hkU : k.succ ∈ U
        · exact ⟨k, (mem_E par).2 ⟨hkU, hk'.1 hkU⟩, hkT⟩
        · exfalso
          have hpU : par k ∉ U := fun h => hkU (hk'.2 h)
          have a1 := @hTU k.succ
          have a2 := @hTU (par k)
          tauto

lemma conn_union {S1 S2 : Finset (Fin (n+1))} {j : Fin n} (h1 : Conn par S1)
    (h2 : Conn par S2)
    (hj : (j.succ ∈ S1 ∧ par j ∈ S2) ∨ (j.succ ∈ S2 ∧ par j ∈ S1)) :
    Conn par (S1 ∪ S2) := by
  refine ⟨h1.1.mono Finset.subset_union_left, ?_⟩
  intro T hT hTne hTne'
  by_cases c1 : (∃ x ∈ S1, x ∈ T) ∧ (∃ x ∈ S1, x ∉ T)
  · obtain ⟨⟨a, ha, haT⟩, ⟨b, hb, hbT⟩⟩ := c1
    obtain ⟨k, hk, hkT⟩ := h1.2 (S1.filter (· ∈ T)) (Finset.filter_subset _ _)
      ⟨a, by simp [ha, haT]⟩ (by
        intro h
        have : b ∈ S1.filter (· ∈ T) := by rw [h]; exact hb
        simp [hbT] at this)
    refine ⟨k, E_mono par Finset.subset_union_left hk, ?_⟩
    have := (mem_E par).1 hk
    simpa [this.1, this.2] using hkT
  by_cases c2 : (∃ x ∈ S2, x ∈ T) ∧ (∃ x ∈ S2, x ∉ T)
  · obtain ⟨⟨a, ha, haT⟩, ⟨b, hb, hbT⟩⟩ := c2
    obtain ⟨k, hk, hkT⟩ := h2.2 (S2.filter (· ∈ T)) (Finset.filter_subset _ _)
      ⟨a, by simp [ha, haT]⟩ (by
        intro h
        have : b ∈ S2.filter (· ∈ T) := by rw [h]; exact hb
        simp [hbT] at this)
    refine ⟨k, E_mono par Finset.subset_union_right hk, ?_⟩
    have := (mem_E par).1 hk
    simpa [this.1, this.2] using hkT
  refine ⟨j, (mem_E par).2 ?_, ?_⟩
  · simp only [Finset.mem_union]; tauto
  · obtain ⟨t, ht⟩ := hTne
    have htS := hT ht
    have hex : ∃ x ∈ S1 ∪ S2, x ∉ T := by
      by_contra hc
      push_neg at hc
      exact hTne' (Finset.Subset.antisymm hT hc)
    obtain ⟨x, hx, hxT⟩ := hex
    push_neg at c1 c2
    rw [Finset.mem_union] at htS hx
    intro hiff
    have key : ∀ a ∈ S1, ∀ b ∈ S2, (a ∈ T ↔ b ∈ T) → False := by
      intro a ha b hb hab
      by_cases haT : a ∈ T
      · have hS1 := c1 ⟨a, ha, haT⟩
        have hS2 := c2 ⟨b, hb, hab.1 haT⟩
        rcases hx with hx | hx
        · exact hxT (hS1 x hx)
        · exact hxT (hS2 x hx)
      · rcases htS with h | h
        · exact haT (c1 ⟨t, h, ht⟩ a ha)
        · exact haT (hab.2 (c2 ⟨t, h, ht⟩ b hb))
    rcases hj with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact key _ ha _ hb hiff
    · exact key _ hb _ ha hiff.symm

lemma E_union {S1 S2 D : Finset (Fin (n+1))} {j : Fin n} (hD : Cut par j D)
    (h1 : ∀ x ∈ S1, x ∉ D) (h2 : ∀ x ∈ S2, x ∈ D)
    (hj : (j.succ ∈ S1 ∧ par j ∈ S2) ∨ (j.succ ∈ S2 ∧ par j ∈ S1)) :
    E par (S1 ∪ S2) = insert j (E par S1 ∪ E par S2) ∧ j ∉ E par S1 ∪ E par S2 ∧
      Disjoint (E par S1) (E par S2) := by
  refine ⟨?_, ?_, ?_⟩
  · ext k
    simp only [Finset.mem_insert, Finset.mem_union, mem_E]
    by_cases hkj : k = j
    · subst hkj
      simp only [true_or, iff_true]
      rcases hj with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨Or.inl ha, Or.inr hb⟩
      · exact ⟨Or.inr ha, Or.inl hb⟩
    · have hk := hD.2 k hkj
      simp only [hkj, false_or]
      constructor
      · rintro ⟨hs | hs, hp | hp⟩
        · exact Or.inl ⟨hs, hp⟩
        · exact absurd (hk.2 (h2 _ hp)) (h1 _ hs)
        · exact absurd (hk.1 (h2 _ hs)) (h1 _ hp)
        · exact Or.inr ⟨hs, hp⟩
      · rintro (⟨hs, hp⟩ | ⟨hs, hp⟩)
        · exact ⟨Or.inl hs, Or.inl hp⟩
        · exact ⟨Or.inr hs, Or.inr hp⟩
  · rw [Finset.mem_union, mem_E, mem_E]
    rintro (⟨hs, hp⟩ | ⟨hs, hp⟩)
    · exact h1 _ hs (hD.1.2 (h1 _ hp))
    · exact hD.1.1 (h2 _ hs) (h2 _ hp)
  · rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [mem_E] at hk1 hk2
    exact h1 _ hk1.1 (h2 _ hk2.1)

lemma endpts {S1 S2 : Finset (Fin (n+1))} {j : Fin n} {v c : Fin (n+1)}
    (h : (j.succ = v ∧ par j = c) ∨ (j.succ = c ∧ par j = v)) (hv : v ∈ S1) (hc : c ∈ S2) :
    (j.succ ∈ S1 ∧ par j ∈ S2) ∨ (j.succ ∈ S2 ∧ par j ∈ S1) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1 ▸ hv, h2 ▸ hc⟩
  · exact Or.inr ⟨h1 ▸ hc, h2 ▸ hv⟩

lemma exists_cut (hpar : ∀ j, (par j).val ≤ j.val) (j : Fin n) (v : Fin (n+1)) :
    ∃ D, Cut par j D ∧ v ∉ D := by
  classical
  have hR : ∀ x y, Relation.ReflTransGen (PR par) x y → y.val ≤ x.val := by
    intro x y h
    induction h with
    | refl => exact le_refl _
    | tail _ hbc ih =>
      obtain ⟨k, hk1, hk2⟩ := hbc
      subst hk1 hk2
      have := hpar k
      have := Fin.val_succ k
      omega
  let D := Finset.univ.filter (fun x => Relation.ReflTransGen (PR par) x j.succ)
  have hcut : Cut par j D := by
    refine ⟨?_, ?_⟩
    · simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro _ h
        have := hR _ _ h
        have := hpar j
        have := Fin.val_succ j
        omega
      · intro _; exact Relation.ReflTransGen.refl
    · intro k hkj
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        rcases h.cases_head with h | ⟨y, ⟨k', hk', hy⟩, hy2⟩
        · exact absurd (Fin.succ_injective _ h) hkj
        · have := Fin.succ_injective _ hk'
          subst this
          rw [hy]
          exact hy2
      · intro h
        exact Relation.ReflTransGen.head ⟨k, rfl, rfl⟩ h
  by_cases hv : v ∈ D
  · refine ⟨Dᶜ, ⟨?_, ?_⟩, by simpa using hv⟩
    · simp only [Finset.mem_compl]; have := hcut.1; tauto
    · intro k hk; simp only [Finset.mem_compl]; have := hcut.2 k hk; tauto
  · exact ⟨D, hcut, hv⟩

lemma exists_X {p : Nat} (w : Fin n → ZMod p) (V : Finset (Fin (n+1))) (v : Fin (n+1)) :
    ∃ X : Finset (ZMod p), ∀ z, z ∈ X ↔ ∃ S ⊆ V, v ∈ S ∧ Conn par S ∧ (E par S).sum w = z := by
  classical
  refine ⟨(Finset.univ.filter (fun S => S ⊆ V ∧ v ∈ S ∧ Conn par S)).image
    (fun S => (E par S).sum w), fun z => ?_⟩
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨S, ⟨h1, h2, h3⟩, h4⟩; exact ⟨S, h1, h2, h3, h4⟩
  · rintro ⟨S, h1, h2, h3, h4⟩; exact ⟨S, ⟨h1, h2, h3⟩, h4⟩

lemma avoid {p : Nat} (hp : p.Prime) (hpar : ∀ j, (par j).val ≤ j.val) (w : Fin n → ZMod p)
    (H : ∀ S, Conn par S → (E par S).Nonempty → (E par S).sum w ≠ 0)
    {D V2 : Finset (Fin (n+1))} {j : Fin n} {v c : Fin (n+1)} (hD : Cut par j D)
    (hV2 : ∀ x ∈ V2, x ∈ D) (hv : v ∉ D) (hc : c ∈ V2)
    (hj : (j.succ = v ∧ par j = c) ∨ (j.succ = c ∧ par j = v))
    (X2 : Finset (ZMod p))
    (hX2 : ∀ z, z ∈ X2 → ∃ S ⊆ V2, c ∈ S ∧ Conn par S ∧ (E par S).sum w = z) :
    (0 : ZMod p) ∉ X2.image (w j + ·) ∧ X2.card + 1 ≤ p := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have h0 : (0 : ZMod p) ∉ X2.image (w j + ·) := by
    intro h
    rw [Finset.mem_image] at h
    obtain ⟨z, hz, hz0⟩ := h
    obtain ⟨S, hSV, hcS, hSc, rfl⟩ := hX2 z hz
    have hj' := endpts par hj (Finset.mem_singleton_self v) hcS
    have hEU := E_union par hD (S1 := {v}) (S2 := S) (by simpa using hv)
      (fun x hx => hV2 x (hSV hx)) hj'
    apply H ({v} ∪ S) (conn_union par (conn_single par v) hSc hj')
      ⟨j, by rw [hEU.1]; exact Finset.mem_insert_self _ _⟩
    rw [hEU.1, Finset.sum_insert hEU.2.1, Finset.sum_union hEU.2.2, E_single par hpar,
      Finset.sum_empty, zero_add]
    exact hz0
  refine ⟨h0, ?_⟩
  have h1 := Finset.card_le_univ (insert (0 : ZMod p) (X2.image (w j + ·)))
  rw [Finset.card_insert_of_notMem h0, Finset.card_image_of_injective _ (add_right_injective _),
    ZMod.card p] at h1
  exact h1

lemma main_ind {p : Nat} (hp : p.Prime) (hpar : ∀ j, (par j).val ≤ j.val) (w : Fin n → ZMod p)
    (H : ∀ S, Conn par S → (E par S).Nonempty → (E par S).sum w ≠ 0) :
    ∀ N, ∀ V : Finset (Fin (n+1)), V.card ≤ N → Conn par V → ∀ v ∈ V, ∀ X : Finset (ZMod p),
      (∀ z, z ∈ X ↔ ∃ S ⊆ V, v ∈ S ∧ Conn par S ∧ (E par S).sum w = z) →
      min p ((E par V).card + 1) ≤ X.card := by
  intro N
  induction N with
  | zero =>
    intro V hV _ v hv
    have := Finset.card_pos.2 ⟨v, hv⟩
    omega
  | succ N ih =>
    intro V hVN hV v hv X hX
    have h0X : (0 : ZMod p) ∈ X := (hX 0).2 ⟨{v}, by simpa using hv,
      Finset.mem_singleton_self v, conn_single par v, by rw [E_single par hpar, Finset.sum_empty]⟩
    by_cases hsingle : V = {v}
    · subst hsingle
      rw [E_single par hpar, Finset.card_empty]
      have := Finset.card_pos.2 ⟨0, h0X⟩
      omega
    have hne : ({v} : Finset (Fin (n+1))) ≠ V := fun h => hsingle h.symm
    obtain ⟨j, hjE, hjT⟩ := hV.2 {v} (by simpa using hv) (Finset.singleton_nonempty v) hne
    have hjv : (j.succ = v ∧ par j ≠ v) ∨ (j.succ ≠ v ∧ par j = v) := by
      simp only [Finset.mem_singleton] at hjT; tauto
    obtain ⟨D, hD, hvD⟩ := exists_cut par hpar j v
    have hjE' := (mem_E par).1 hjE
    obtain ⟨c, hcV, hcD, hjc⟩ : ∃ c ∈ V, c ∈ D ∧
        ((j.succ = v ∧ par j = c) ∨ (j.succ = c ∧ par j = v)) := by
      rcases hjv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨par j, hjE'.2, ?_, Or.inl ⟨h1, rfl⟩⟩
        have := hD.1; rw [h1] at this; tauto
      · refine ⟨j.succ, hjE'.1, ?_, Or.inr ⟨rfl, h2⟩⟩
        have := hD.1; rw [h2] at this; tauto
    obtain ⟨V1, hV1⟩ : ∃ V1 : Finset (Fin (n+1)), V1 = V.filter (· ∉ D) := ⟨_, rfl⟩
    obtain ⟨V2, hV2⟩ : ∃ V2 : Finset (Fin (n+1)), V2 = V.filter (· ∈ D) := ⟨_, rfl⟩
    have m1 : ∀ x, x ∈ V1 ↔ x ∈ V ∧ x ∉ D := by intro x; rw [hV1, Finset.mem_filter]
    have m2 : ∀ x, x ∈ V2 ↔ x ∈ V ∧ x ∈ D := by intro x; rw [hV2, Finset.mem_filter]
    have s1 : V1 ⊆ V := fun x hx => ((m1 x).1 hx).1
    have s2 : V2 ⊆ V := fun x hx => ((m2 x).1 hx).1
    have hv1 : v ∈ V1 := (m1 v).2 ⟨hv, hvD⟩
    have hc2 : c ∈ V2 := (m2 c).2 ⟨hcV, hcD⟩
    have hD1 := hD.1
    have hV1c : Conn par V1 := by
      refine conn_part par hV s1 hjE ?_ ?_
      · rw [m1, m1]; tauto
      · intro k hk hkj
        have e := hD.2 k hkj
        have e2 := (mem_E par).1 hk
        rw [m1, m1]
        exact ⟨fun h => ⟨e2.2, fun hp => h.2 (e.2 hp)⟩, fun h => ⟨e2.1, fun hs => h.2 (e.1 hs)⟩⟩
    have hV2c : Conn par V2 := by
      refine conn_part par hV s2 hjE ?_ ?_
      · rw [m2, m2]; tauto
      · intro k hk hkj
        have e := hD.2 k hkj
        have e2 := (mem_E par).1 hk
        rw [m2, m2]
        exact ⟨fun h => ⟨e2.2, e.1 h.2⟩, fun h => ⟨e2.1, e.2 h.2⟩⟩
    have hVeq : V = V1 ∪ V2 := by
      ext x; rw [Finset.mem_union, m1, m2]; tauto
    have hEU := E_union par hD (S1 := V1) (S2 := V2) (fun x hx => ((m1 x).1 hx).2)
      (fun x hx => ((m2 x).1 hx).2) (endpts par hjc hv1 hc2)
    have hcardE : (E par V).card = (E par V1).card + (E par V2).card + 1 := by
      rw [hVeq, hEU.1, Finset.card_insert_of_notMem hEU.2.1,
        Finset.card_union_of_disjoint hEU.2.2]
    have hc1 : V1.card ≤ N := by
      have := Finset.card_lt_card ((Finset.ssubset_iff_of_subset s1).2
        ⟨c, hcV, fun h => ((m1 c).1 h).2 hcD⟩)
      omega
    have hc2' : V2.card ≤ N := by
      have := Finset.card_lt_card ((Finset.ssubset_iff_of_subset s2).2
        ⟨v, hv, fun h => hvD ((m2 v).1 h).2⟩)
      omega
    obtain ⟨X1, hX1⟩ := exists_X par w V1 v
    obtain ⟨X2, hX2⟩ := exists_X par w V2 c
    have I1 := ih V1 hc1 hV1c v hv1 X1 hX1
    have I2 := ih V2 hc2' hV2c c hc2 X2 hX2
    have hav := avoid par hp hpar w H hD (V2 := V2) (fun x hx => ((m2 x).1 hx).2) hvD hc2 hjc
      X2 (fun z hz => (hX2 z).1 hz)
    have h0X1 : (0 : ZMod p) ∈ X1 := (hX1 0).2 ⟨{v}, by simpa using hv1,
      Finset.mem_singleton_self v, conn_single par v, by rw [E_single par hpar, Finset.sum_empty]⟩
    have hB : (insert (0 : ZMod p) (X2.image (w j + ·))).card = X2.card + 1 := by
      rw [Finset.card_insert_of_notMem hav.1,
        Finset.card_image_of_injective _ (add_right_injective _)]
    have CD := ZMod.cauchy_davenport hp (s := X1) (t := insert (0 : ZMod p) (X2.image (w j + ·)))
      ⟨0, h0X1⟩ ⟨0, Finset.mem_insert_self _ _⟩
    have hsub : X1 + insert (0 : ZMod p) (X2.image (w j + ·)) ⊆ X := by
      intro z hz
      rw [Finset.mem_add] at hz
      obtain ⟨a, ha, b, hb, rfl⟩ := hz
      obtain ⟨S1, hS1V, hvS1, hS1c, rfl⟩ := (hX1 a).1 ha
      rw [Finset.mem_insert, Finset.mem_image] at hb
      rcases hb with rfl | ⟨y, hy, rfl⟩
      · exact (hX _).2 ⟨S1, hS1V.trans s1, hvS1, hS1c, by rw [add_zero]⟩
      · obtain ⟨S2, hS2V, hcS2, hS2c, rfl⟩ := (hX2 y).1 hy
        have hj' := endpts par hjc hvS1 hcS2
        have hE2 := E_union par hD (S1 := S1) (S2 := S2) (fun x hx => ((m1 x).1 (hS1V hx)).2)
          (fun x hx => ((m2 x).1 (hS2V hx)).2) hj'
        refine (hX _).2 ⟨S1 ∪ S2, Finset.union_subset (hS1V.trans s1) (hS2V.trans s2),
          Finset.mem_union_left _ hvS1, conn_union par hS1c hS2c hj', ?_⟩
        rw [hE2.1, Finset.sum_insert hE2.2.1, Finset.sum_union hE2.2.2]
        ring
    have := Finset.card_le_card hsub
    rw [hcardE]
    omega

lemma conn_univ (hpar : ∀ j, (par j).val ≤ j.val) : Conn par Finset.univ := by
  refine ⟨Finset.univ_nonempty, ?_⟩
  intro T _ hTne hTne'
  by_contra hc
  push_neg at hc
  have hall : ∀ m, ∀ x : Fin (n+1), x.val ≤ m → (x ∈ T ↔ (0 : Fin (n+1)) ∈ T) := by
    intro m
    induction m with
    | zero =>
      intro x hx
      have : x = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
      rw [this]
    | succ m ih =>
      intro x hx
      by_cases hxm : x.val ≤ m
      · exact ih x hxm
      · have hm : m < n := by omega
        have hk : (⟨m, hm⟩ : Fin n).succ = x := Fin.ext (by rw [Fin.val_succ]; simp; omega)
        have h1 := hc ⟨m, hm⟩ ((mem_E par).2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
        rw [hk] at h1
        rw [h1]
        apply ih
        have := hpar ⟨m, hm⟩
        simp at this
        omega
  obtain ⟨t, ht⟩ := hTne
  have h0 : (0 : Fin (n+1)) ∈ T := (hall n t (by omega)).1 ht
  apply hTne'
  ext x
  simp only [Finset.mem_univ, iff_true]
  exact (hall n x (by omega)).2 h0

lemma E_univ : E par Finset.univ = Finset.univ := by
  ext k; simp [mem_E]

lemma bound {p : Nat} (hp : p.Prime) (hpar : ∀ j, (par j).val ≤ j.val) (w : Fin n → ZMod p)
    (H : ∀ S, Conn par S → (E par S).Nonempty → (E par S).sum w ≠ 0) : n + 1 ≤ p := by
  cases n with
  | zero => have := hp.two_le; omega
  | succ m =>
    let j : Fin (m+1) := Fin.last m
    let L : Fin (m+2) := Fin.last (m+1)
    have hjL : j.succ = L := Fin.succ_last m
    have hpL : ∀ k : Fin (m+1), par k ≠ L := by
      intro k h
      have := hpar k
      rw [h] at this
      simp [L] at this
      omega
    have hsL : ∀ k : Fin (m+1), k ≠ j → k.succ ≠ L := by
      intro k hk h
      exact hk (Fin.succ_injective _ (h.trans hjL.symm))
    let D : Finset (Fin (m+2)) := Finset.univ.erase L
    have mD : ∀ x, x ∈ D ↔ x ≠ L := by intro x; simp [D]
    have hD : Cut par j D := by
      refine ⟨?_, ?_⟩
      · rw [mD, mD, hjL]; have := hpL j; tauto
      · intro k hk; rw [mD, mD]; have := hpL k; have := hsL k hk; tauto
    have hDc : Conn par D := by
      refine conn_part par (j := j) (conn_univ par hpar) (Finset.subset_univ _)
        ((mem_E par).2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩) ?_ ?_
      · rw [mD, mD, hjL]; have := hpL j; tauto
      · intro k _ hk; rw [mD, mD]; have := hpL k; have := hsL k hk; tauto
    have hLD : L ∉ D := by rw [mD]; exact fun h => h rfl
    have hcD : par j ∈ D := (mD _).2 (hpL j)
    have hEU := E_union par hD (S1 := {L}) (S2 := D) (by simpa using hLD) (fun x hx => hx)
      (Or.inl ⟨by rw [hjL]; exact Finset.mem_singleton_self _, hcD⟩)
    have hU : ({L} ∪ D : Finset (Fin (m+2))) = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_singleton, mD, Finset.mem_univ, iff_true]
      tauto
    have hcard : (E par D).card = m := by
      have h1 : (E par ({L} ∪ D)).card = m + 1 := by
        rw [hU, E_univ]; simp
      rw [hEU.1, Finset.card_insert_of_notMem hEU.2.1,
        Finset.card_union_of_disjoint hEU.2.2, E_single par hpar] at h1
      simp at h1
      omega
    obtain ⟨X2, hX2⟩ := exists_X par w D (par j)
    have I := main_ind par hp hpar w H _ D le_rfl hDc (par j) hcD X2 hX2
    have hav := avoid par hp hpar w H hD (V2 := D) (fun x hx => hx) hLD hcD
      (Or.inl ⟨hjL, rfl⟩) X2 (fun z hz => (hX2 z).1 hz)
    rw [hcard] at I
    omega

lemma final {p : Nat} (hp : p.Prime) (hpar : ∀ j, (par j).val ≤ j.val) (w : Fin n → ZMod p)
    (H : ∀ S, Conn par S → (E par S).Nonempty → (E par S).sum w ≠ 0) (v : Fin (n+1))
    (X : Finset (ZMod p))
    (hX : ∀ z, z ∈ X ↔ ∃ S, (v ∈ S ∧ Conn par S) ∧ (E par S).sum w = z) : n + 1 ≤ X.card := by
  have I := main_ind par hp hpar w H _ Finset.univ le_rfl (conn_univ par hpar) v
    (Finset.mem_univ v) X (fun z => by
      rw [hX]
      constructor
      · rintro ⟨S, ⟨h1, h2⟩, h3⟩; exact ⟨S, Finset.subset_univ _, h1, h2, h3⟩
      · rintro ⟨S, _, h1, h2, h3⟩; exact ⟨S, ⟨h1, h2⟩, h3⟩)
  have hb := bound par hp hpar w H
  rw [E_univ, Finset.card_univ, Fintype.card_fin] at I
  omega

end PEqualNP.Outside.L_lib_2616

open PEqualNP.Outside.L_lib_2616 in
theorem PEqualNP.Outside.L_lib_2616 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n p : Nat), Nat.Prime p → ∀ par : Fin n → Fin (n+1),
  (∀ j, (par j).val ≤ j.val) → ∀ w : Fin n → ZMod p,
    let edges := fun S : Finset (Fin (n+1)) =>
      Finset.univ.filter (fun j : Fin n => j.succ ∈ S ∧ par j ∈ S)
    let conn := fun S : Finset (Fin (n+1)) => S.Nonempty ∧
      ∀ T : Finset (Fin (n+1)), T ⊆ S → T.Nonempty → T ≠ S →
        ∃ j ∈ edges S, ¬(j.succ ∈ T ↔ par j ∈ T)
    let weight := fun S : Finset (Fin (n+1)) => (edges S).sum w
    (∀ S, conn S → (edges S).Nonempty → weight S ≠ 0) →
      ∀ v : Fin (n+1), n+1 ≤
        ((Finset.univ.filter (fun S : Finset (Fin (n+1)) => v ∈ S ∧ conn S)).image weight).card) := by
  intro n p hp par hpar w edges conn weight H v
  have hE : ∀ S, edges S = E par S := by
    intro S; ext j; simp [edges, mem_E]
  have hC : ∀ S, conn S ↔ Conn par S := by
    intro S; simp only [conn, Conn, hE]
  have hW : ∀ S, weight S = (E par S).sum w := by
    intro S; simp only [weight, hE]
  have H' : ∀ S, Conn par S → (E par S).Nonempty → (E par S).sum w ≠ 0 := by
    intro S h1 h2
    rw [← hW]
    exact H S ((hC S).2 h1) (by rw [hE]; exact h2)
  apply final par hp hpar w H' v
  intro z
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, hC, hW]
