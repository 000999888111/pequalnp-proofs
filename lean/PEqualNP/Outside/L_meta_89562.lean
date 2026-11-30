import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_89562_aux

def adjS (v : ℕ) (F : Finset (Finset (Fin v))) (S : Finset (Fin v)) (x y : Fin v) : Prop :=
  x ∉ S ∧ y ∉ S ∧ x ≠ y ∧ ∃ e ∈ F, x ∈ e ∧ y ∈ e

noncomputable def compsS (v : ℕ) (F : Finset (Finset (Fin v))) (S : Finset (Fin v)) : Finset (Finset (Fin v)) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let alive := Finset.univ \ S
  let adj := fun x y : Fin v => x ∈ alive ∧ y ∈ alive ∧ x ≠ y ∧ ∃ e ∈ F, x ∈ e ∧ y ∈ e
  alive.image (fun x => alive.filter (fun y => Relation.ReflTransGen adj x y))

noncomputable def isoS (v : ℕ) (F : Finset (Finset (Fin v))) (S : Finset (Fin v)) : ℕ :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  ((compsS v F S).filter (fun T => T.card = 1)).card

noncomputable def oddS (v : ℕ) (F : Finset (Finset (Fin v))) (S : Finset (Fin v)) : ℕ :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  ((compsS v F S).filter (fun T => 3 ≤ T.card ∧ T.card % 2 = 1)).card

noncomputable def defectS (v : ℕ) (F : Finset (Finset (Fin v))) (d : ℕ) : ℕ :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  (Finset.univ : Finset (Finset (Fin v))).sup (fun S =>
    d * isoS v F S + (d % 2) * oddS v F S - d * S.card)

noncomputable def nuS (v : ℕ) (F : Finset (Finset (Fin v))) (d : ℕ) : ℕ := (d * v - defectS v F d) / 2

theorem mem_filter' {α : Type*} {p : α → Prop} {inst : DecidablePred p} {s : Finset α} {a : α} :
    a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a := Finset.mem_filter

section comps
variable {v : ℕ} {F : Finset (Finset (Fin v))} {S : Finset (Fin v)}

theorem adjS_symm {x y : Fin v} (h : adjS v F S x y) : adjS v F S y x := by
  obtain ⟨hx, hy, hne, e, he, hxe, hye⟩ := h
  exact ⟨hy, hx, fun h => hne h.symm, e, he, hye, hxe⟩

theorem R_symm {x y : Fin v} (h : Relation.ReflTransGen (adjS v F S) x y) :
    Relation.ReflTransGen (adjS v F S) y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact Relation.ReflTransGen.head (adjS_symm hab) ih

theorem R_alive {x y : Fin v} (h : Relation.ReflTransGen (adjS v F S) x y) (hx : x ∉ S) :
    y ∉ S := by
  induction h with
  | refl => exact hx
  | tail _ hab _ => exact hab.2.1

theorem mem_compsS {T : Finset (Fin v)} : T ∈ compsS v F S ↔
    ∃ x, x ∉ S ∧ ∀ y, y ∈ T ↔ (y ∉ S ∧ Relation.ReflTransGen (adjS v F S) x y) := by
  classical
  unfold compsS
  simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, hx, fun y => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact Iff.rfl
  · rintro ⟨x, hx, h⟩
    refine ⟨x, hx, Finset.ext fun y => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact (h y).symm

open Classical in
noncomputable def clsS (v : ℕ) (F : Finset (Finset (Fin v))) (S : Finset (Fin v)) (x : Fin v) :
    Finset (Fin v) :=
  Finset.univ.filter (fun y => y ∉ S ∧ Relation.ReflTransGen (adjS v F S) x y)

theorem mem_clsS {x y : Fin v} :
    y ∈ clsS v F S x ↔ y ∉ S ∧ Relation.ReflTransGen (adjS v F S) x y := by
  classical
  unfold clsS; simp

theorem clsS_mem {x : Fin v} (hx : x ∉ S) : clsS v F S x ∈ compsS v F S :=
  mem_compsS.mpr ⟨x, hx, fun _ => mem_clsS⟩

theorem self_mem_clsS {x : Fin v} (hx : x ∉ S) : x ∈ clsS v F S x :=
  mem_clsS.mpr ⟨hx, Relation.ReflTransGen.refl⟩

theorem eq_clsS {T : Finset (Fin v)} (hT : T ∈ compsS v F S) {y : Fin v} (hy : y ∈ T) :
    T = clsS v F S y := by
  obtain ⟨x, hx, h⟩ := mem_compsS.mp hT
  obtain ⟨_, hxy⟩ := (h y).mp hy
  ext z
  rw [h z, mem_clsS]
  constructor
  · rintro ⟨hz, hxz⟩; exact ⟨hz, (R_symm hxy).trans hxz⟩
  · rintro ⟨hz, hyz⟩; exact ⟨hz, hxy.trans hyz⟩

theorem mem_comps_alive {T : Finset (Fin v)} (hT : T ∈ compsS v F S) {y : Fin v} (hy : y ∈ T) :
    y ∉ S := by
  obtain ⟨x, _, h⟩ := mem_compsS.mp hT
  exact ((h y).mp hy).1

theorem comps_eq_of_mem {T T' : Finset (Fin v)} (hT : T ∈ compsS v F S) (hT' : T' ∈ compsS v F S)
    {y : Fin v} (hy : y ∈ T) (hy' : y ∈ T') : T = T' :=
  (eq_clsS hT hy).trans (eq_clsS hT' hy').symm

theorem clsS_eq_iff {x y : Fin v} (hx : x ∉ S) :
    clsS v F S x = clsS v F S y ↔ (y ∉ S ∧ Relation.ReflTransGen (adjS v F S) x y) := by
  constructor
  · intro h
    by_cases hy : y ∈ S
    · exfalso
      have := self_mem_clsS (F := F) hx
      rw [h, mem_clsS] at this
      exact R_alive (R_symm this.2) this.1 hy
    · have := self_mem_clsS (F := F) hy
      rw [← h, mem_clsS] at this
      exact this
  · rintro ⟨hy, hxy⟩
    exact eq_clsS (clsS_mem hx) (mem_clsS.mpr ⟨hy, hxy⟩)

theorem sum_comps (g : Fin v → ℕ) :
    ∑ y ∈ Finset.univ \ S, g y = ∑ T ∈ compsS v F S, ∑ y ∈ T, g y := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ \ S) (t := compsS v F S)
    (g := clsS v F S) (fun y hy => clsS_mem (Finset.mem_sdiff.mp hy).2)]
  apply Finset.sum_congr rfl
  intro T hT
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext y
  simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hy, rfl⟩; exact self_mem_clsS hy
  · intro hy; exact ⟨mem_comps_alive hT hy, (eq_clsS hT hy).symm⟩

def isolS (v : ℕ) (F : Finset (Finset (Fin v))) (S : Finset (Fin v)) (x : Fin v) : Prop :=
  x ∉ S ∧ ∀ y, ¬ adjS v F S x y

theorem R_of_isol {x y : Fin v} (hx : isolS v F S x) (h : Relation.ReflTransGen (adjS v F S) x y) :
    y = x := by
  rcases Relation.ReflTransGen.cases_head h with h | ⟨z, hz, _⟩
  · exact h.symm
  · exact absurd hz (hx.2 z)

theorem clsS_isol {x : Fin v} (hx : isolS v F S x) : clsS v F S x = {x} := by
  ext y
  rw [mem_clsS, Finset.mem_singleton]
  constructor
  · rintro ⟨_, h⟩; exact R_of_isol hx h
  · rintro rfl; exact ⟨hx.1, Relation.ReflTransGen.refl⟩

theorem card_clsS_of_not_isol {x : Fin v} (hx : x ∉ S) (hni : ¬ isolS v F S x) :
    2 ≤ (clsS v F S x).card := by
  have : ∃ y, adjS v F S x y := by
    by_contra h
    push Not at h
    exact hni ⟨hx, h⟩
  obtain ⟨y, hy⟩ := this
  have h1 : x ∈ clsS v F S x := self_mem_clsS hx
  have h2 : y ∈ clsS v F S x := mem_clsS.mpr ⟨hy.2.1, Relation.ReflTransGen.single hy⟩
  have : ({x, y} : Finset (Fin v)) ⊆ clsS v F S x := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have := Finset.card_le_card this
  rw [Finset.card_pair hy.2.2.1] at this
  exact this

theorem card_one_iff {T : Finset (Fin v)} (hT : T ∈ compsS v F S) :
    T.card = 1 ↔ ∃ x, isolS v F S x ∧ T = {x} := by
  constructor
  · intro h
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h
    refine ⟨x, ⟨mem_comps_alive hT (Finset.mem_singleton_self x), fun y hy => ?_⟩, rfl⟩
    have := eq_clsS hT (Finset.mem_singleton_self x)
    have hy' : y ∈ clsS v F S x := mem_clsS.mpr ⟨hy.2.1, Relation.ReflTransGen.single hy⟩
    rw [← this, Finset.mem_singleton] at hy'
    exact hy.2.2.1 hy'.symm
  · rintro ⟨x, _, rfl⟩; exact Finset.card_singleton x

open Classical in
theorem isoS_eq : isoS v F S = (Finset.univ.filter (fun x => isolS v F S x)).card := by
  unfold isoS
  symm
  apply Finset.card_bij (fun x _ => ({x} : Finset (Fin v)))
  · intro x hx
    have hx' : isolS v F S x := (Finset.mem_filter.mp hx).2
    have := clsS_isol hx'
    rw [mem_filter', ← this]
    exact ⟨clsS_mem hx'.1, by rw [this]; exact Finset.card_singleton x⟩
  · intro x _ y _ h
    exact Finset.singleton_injective h
  · intro T hT
    obtain ⟨hT, h1⟩ := mem_filter'.mp hT
    obtain ⟨x, hx, rfl⟩ := (card_one_iff hT).mp h1
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩

end comps

open SimpleGraph

section TB
variable {Y : Type} [Fintype Y] [DecidableEq Y]

def aug (H : SimpleGraph Y) (K : ℕ) : SimpleGraph (Y ⊕ Fin K) where
  Adj p q := p ≠ q ∧ ∀ a b, p = Sum.inl a → q = Sum.inl b → H.Adj a b
  symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨fun h => h1 h.symm, fun a b hp hq => (h2 b a hq hp).symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem aug_case1 (H : SimpleGraph Y) (K : ℕ) (hpar : Even (Fintype.card Y + K))
    (u : Set (Y ⊕ Fin K)) (r : Fin K) (hr : Sum.inr r ∉ u) :
    ((⊤ : (aug H K).Subgraph).deleteVerts u).coe.oddComponents.ncard ≤ u.ncard := by
  set G' := ((⊤ : (aug H K).Subgraph).deleteVerts u).coe
  let z0 : ((⊤ : (aug H K).Subgraph).deleteVerts u).verts := ⟨Sum.inr r, by simp [hr]⟩
  have hall : ∀ c : G'.ConnectedComponent, c = G'.connectedComponentMk z0 := by
    intro c
    induction c using ConnectedComponent.ind with
    | h z =>
      by_cases hz : z = z0
      · rw [hz]
      · apply ConnectedComponent.sound
        apply Adj.reachable
        rw [Subgraph.coe_adj]
        refine (Subgraph.deleteVerts_adj).mpr ⟨by simp, z.2.2, by simp, (by simpa using hr), ?_⟩
        rw [Subgraph.top_adj]
        exact ⟨fun h => hz (Subtype.ext h), fun a b _ hb => absurd hb Sum.inr_ne_inl⟩
  have hle : G'.oddComponents.ncard ≤ 1 := by
    calc G'.oddComponents.ncard ≤ ({G'.connectedComponentMk z0} : Set _).ncard := by
          apply Set.ncard_le_ncard
          · intro c _; simp [hall c]
          · exact Set.toFinite _
      _ = 1 := Set.ncard_singleton _
  by_cases hu : u.ncard = 0
  · have hu' : u = ∅ := (Set.ncard_eq_zero (Set.toFinite u)).mp hu
    have hev : ¬ Odd G'.oddComponents.ncard := by
      rw [odd_ncard_oddComponents]
      subst hu'
      rw [Nat.not_odd_iff_even]
      have : Nat.card (((⊤ : (aug H K).Subgraph).deleteVerts (∅ : Set (Y ⊕ Fin K))).verts) =
          Fintype.card Y + K := by
        rw [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.sdiff_empty, Nat.card_univ,
          Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
      rw [this]; exact hpar
    rw [hu]
    rcases Nat.lt_or_ge G'.oddComponents.ncard 1 with h | h
    · omega
    · exact absurd (by rw [show G'.oddComponents.ncard = 1 by omega]; exact odd_one) hev
  · omega

omit [DecidableEq Y] in
theorem aug_case2 (H : SimpleGraph Y) (K : ℕ)
    (u : Set (Y ⊕ Fin K)) (hr : ∀ r : Fin K, Sum.inr r ∈ u) :
    ((⊤ : (aug H K).Subgraph).deleteVerts u).coe.oddComponents.ncard =
      ((⊤ : H.Subgraph).deleteVerts (Sum.inl ⁻¹' u)).coe.oddComponents.ncard ∧
    u.ncard = (Sum.inl ⁻¹' u).ncard + K := by
  set U : Set Y := Sum.inl ⁻¹' u
  set G' := ((⊤ : (aug H K).Subgraph).deleteVerts u).coe
  set H' := ((⊤ : H.Subgraph).deleteVerts U).coe
  let f : ((⊤ : H.Subgraph).deleteVerts U).verts → ((⊤ : (aug H K).Subgraph).deleteVerts u).verts :=
    fun x => ⟨Sum.inl x.1, by
      have := x.2
      simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
        true_and] at this ⊢
      exact this⟩
  have fb : Function.Bijective f := by
    constructor
    · intro x y h
      apply Subtype.ext
      have := congrArg Subtype.val h
      exact Sum.inl_injective this
    · intro z
      rcases z with ⟨p, hp⟩
      have hp' : p ∉ u := by
        simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
          true_and] at hp
        exact hp
      cases p with
      | inl a =>
        refine ⟨⟨a, ?_⟩, rfl⟩
        simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
          true_and, U, Set.mem_preimage]
        exact hp'
      | inr r => exact absurd (hr r) hp'
  let φ : H' ≃g G' :=
    { toEquiv := Equiv.ofBijective f fb
      map_rel_iff' := by
        intro x y
        simp only [Equiv.ofBijective_apply, H', G', Subgraph.coe_adj, Subgraph.deleteVerts_adj,
          Subgraph.top_adj, Subgraph.verts_top, Set.mem_univ, true_and, f]
        constructor
        · rintro ⟨_, _, h⟩
          refine ⟨?_, ?_, h.2 _ _ rfl rfl⟩
          · have := x.2
            simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
              true_and] at this
            exact this
          · have := y.2
            simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
              true_and] at this
            exact this
        · rintro ⟨hx, hy, h⟩
          refine ⟨hx, hy, fun he => ?_, ?_⟩
          · exact h.ne (Sum.inl_injective he)
          · intro a b ha hb
            rw [Sum.inl_injective ha, Sum.inl_injective hb] at h
            exact h }
  constructor
  · let e := φ.connectedComponentEquiv
    have himg : G'.oddComponents = e '' H'.oddComponents := by
      ext c
      constructor
      · intro hc
        refine ⟨e.symm c, ?_, by simp⟩
        have h1 := Nat.card_coe_set_eq (e.symm c).supp
        have h2 := Nat.card_coe_set_eq (e (e.symm c)).supp
        have h3 := Nat.card_congr (ConnectedComponent.isoEquivSupp φ (e.symm c))
        simp only [Set.mem_ofPred_eq] at hc ⊢
        rw [← h1, h3, h2]
        simpa using hc
      · rintro ⟨c', hc', rfl⟩
        have h1 := Nat.card_coe_set_eq c'.supp
        have h2 := Nat.card_coe_set_eq (e c').supp
        have h3 := Nat.card_congr (ConnectedComponent.isoEquivSupp φ c')
        simp only [Set.mem_ofPred_eq] at hc' ⊢
        rw [← h2, ← h3, h1]
        exact hc'
    rw [himg, Set.ncard_image_of_injective _ e.injective]
  · have hu : u = Sum.inl '' U ∪ Set.range Sum.inr := by
      ext p
      cases p with
      | inl a => simp [U]
      | inr r => simp [hr r]
    rw [hu, Set.ncard_union_eq, Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card, Fintype.card_fin]
    · rw [Set.disjoint_left]
      rintro _ ⟨a, _, rfl⟩ ⟨r, hr'⟩
      exact Sum.inr_ne_inl hr'

theorem aug_tutte (H : SimpleGraph Y) (K : ℕ) (hpar : Even (Fintype.card Y + K))
    (hH : ∀ U : Set Y, ((⊤ : H.Subgraph).deleteVerts U).coe.oddComponents.ncard ≤ U.ncard + K) :
    ∃ M : (aug H K).Subgraph, M.IsPerfectMatching := by
  rw [tutte]
  intro u hu
  unfold IsTutteViolator at hu
  by_cases h : ∃ r : Fin K, Sum.inr r ∉ u
  · obtain ⟨r, hr⟩ := h
    have := aug_case1 H K hpar u r hr
    omega
  · push Not at h
    obtain ⟨h1, h2⟩ := aug_case2 H K u h
    have := hH (Sum.inl ⁻¹' u)
    omega

theorem aug_extract (H : SimpleGraph Y) (K : ℕ) (M : (aug H K).Subgraph)
    (hM : M.IsPerfectMatching) :
    ∃ (A : Finset Y) (π : Y → Y), (∀ a ∈ A, π a ∈ A ∧ π (π a) = a ∧ H.Adj a (π a)) ∧
      Fintype.card Y ≤ A.card + K := by
  classical
  have hex : ∀ x, ∃! y, M.Adj x y := fun x => hM.1 (hM.2 x)
  let p : Y ⊕ Fin K → Y ⊕ Fin K := fun x => (hex x).exists.choose
  have hp : ∀ x, M.Adj x (p x) := fun x => (hex x).exists.choose_spec
  have huniq : ∀ x y, M.Adj x y → y = p x := fun x y h => (hex x).unique h (hp x)
  let A : Finset Y := Finset.univ.filter (fun a => ∃ b, p (Sum.inl a) = Sum.inl b)
  let π : Y → Y := fun a => Sum.elim id (fun _ => a) (p (Sum.inl a))
  refine ⟨A, π, ?_, ?_⟩
  · intro a ha
    obtain ⟨b, hb⟩ := (Finset.mem_filter.mp ha).2
    have hπ : π a = b := by simp only [π, hb, Sum.elim_inl, id]
    have hadj : M.Adj (Sum.inl a) (Sum.inl b) := hb ▸ hp _
    have hba : p (Sum.inl b) = Sum.inl a := (huniq _ _ hadj.symm).symm
    refine ⟨?_, ?_, ?_⟩
    · rw [hπ]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, hba⟩
    · rw [hπ]; simp only [π, hba, Sum.elim_inl, id]
    · rw [hπ]
      exact (M.adj_sub hadj).2 a b rfl rfl
  · have hc : (Finset.univ \ A).card ≤ K := by
      have : ∀ a ∈ Finset.univ \ A, ∃ r, p (Sum.inl a) = Sum.inr r := by
        intro a ha
        have hna : ¬ ∃ b, p (Sum.inl a) = Sum.inl b := by
          simpa [A] using ha
        cases hq : p (Sum.inl a) with
        | inl b => exact absurd ⟨b, hq⟩ hna
        | inr r => exact ⟨r, rfl⟩
      let g : Y → ℕ := fun a =>
        Sum.elim (fun _ => 0) (fun r : Fin K => r.val) (p (Sum.inl a))
      calc (Finset.univ \ A).card ≤ (Finset.range K).card := by
            apply Finset.card_le_card_of_injOn g
            · intro a ha
              obtain ⟨r, hr⟩ := this a ha
              simp only [Finset.coe_range, Set.mem_Iio, g, hr, Sum.elim_inr]
              exact r.2
            intro a ha a' ha' hg
            obtain ⟨r, hr⟩ := this a ha
            obtain ⟨r', hr'⟩ := this a' ha'
            have hgr : g a = r := by simp only [g, hr, Sum.elim_inr]
            have hgr' : g a' = r' := by simp only [g, hr', Sum.elim_inr]
            have hrr : r = r' := Fin.ext (hgr.symm.trans (hg.trans hgr'))
            have h1 : M.Adj (Sum.inr r) (Sum.inl a) := (hr ▸ hp (Sum.inl a)).symm
            have h2 : M.Adj (Sum.inr r) (Sum.inl a') := hrr ▸ (hr' ▸ hp (Sum.inl a')).symm
            have := (huniq _ _ h1).trans (huniq _ _ h2).symm
            exact Sum.inl_injective this
        _ = K := by simp
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    rw [Finset.card_univ] at this
    omega

end TB

def blow (v d : ℕ) (F : Finset (Finset (Fin v))) : SimpleGraph (Fin v × Fin d) where
  Adj a b := a.1 ≠ b.1 ∧ ∃ e ∈ F, a.1 ∈ e ∧ b.1 ∈ e
  symm := ⟨fun _ _ ⟨h1, e, he, ha, hb⟩ => ⟨fun h => h1 h.symm, e, he, hb, ha⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

section blowT
open SimpleGraph
variable {v d : ℕ} {F : Finset (Finset (Fin v))}

theorem mem_dv {U : Set (Fin v × Fin d)} (z : ((⊤ : (blow v d F).Subgraph).deleteVerts U).verts) :
    z.val ∉ U := by
  have := z.2
  simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
    true_and] at this
  exact this

theorem dv_adj {U : Set (Fin v × Fin d)} (z z' : ((⊤ : (blow v d F).Subgraph).deleteVerts U).verts) :
    ((⊤ : (blow v d F).Subgraph).deleteVerts U).coe.Adj z z' ↔ (blow v d F).Adj z.val z'.val := by
  rw [Subgraph.coe_adj, Subgraph.deleteVerts_adj, Subgraph.top_adj]
  constructor
  · rintro ⟨_, _, _, _, h⟩; exact h
  · intro h; exact ⟨by simp, mem_dv z, by simp, mem_dv z', h⟩

theorem dv_proj {U : Set (Fin v × Fin d)} {S : Finset (Fin v)}
    (hS : ∀ x, x ∈ S → ∀ i, (x, i) ∈ U)
    {z z' : ((⊤ : (blow v d F).Subgraph).deleteVerts U).verts}
    (h : ((⊤ : (blow v d F).Subgraph).deleteVerts U).coe.Reachable z z') :
    Relation.ReflTransGen (adjS v F S) z.val.1 z'.val.1 := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    rename_i a b _
    rw [dv_adj] at hab
    obtain ⟨hne, e, he, ha, hb⟩ := hab
    refine ih.tail ⟨fun hs => mem_dv a (hS _ hs a.val.2), fun hs => mem_dv b (hS _ hs b.val.2),
      hne, e, he, ha, hb⟩

theorem dv_reach {U : Set (Fin v × Fin d)} {S : Finset (Fin v)}
    (hS : ∀ x, x ∉ S → ∃ i, (x, i) ∉ U)
    {z : ((⊤ : (blow v d F).Subgraph).deleteVerts U).verts}
    (hz : ¬ isolS v F S z.val.1) (hzS : z.val.1 ∉ S)
    {y : Fin v} (hy : Relation.ReflTransGen (adjS v F S) z.val.1 y) (j : Fin d)
    (hj : (y, j) ∉ U) :
    ((⊤ : (blow v d F).Subgraph).deleteVerts U).coe.Reachable z
      ⟨(y, j), by simp [hj]⟩ := by
  have step : ∀ (x y : Fin v) (i j : Fin d) (hi : (x, i) ∉ U) (hj : (y, j) ∉ U),
      adjS v F S x y →
      ((⊤ : (blow v d F).Subgraph).deleteVerts U).coe.Adj ⟨(x, i), by simp [hi]⟩
        ⟨(y, j), by simp [hj]⟩ := by
    intro x y i j hi hj h
    rw [dv_adj]
    exact ⟨h.2.2.1, h.2.2.2⟩
  induction hy generalizing j with
  | refl =>
    have : ∃ w, adjS v F S z.val.1 w := by
      by_contra h
      push Not at h
      exact hz ⟨hzS, h⟩
    obtain ⟨w, hw⟩ := this
    obtain ⟨k, hk⟩ := hS w hw.2.1
    have h1 := step z.val.1 w z.val.2 k (mem_dv z) hk hw
    have h2 := step w z.val.1 k j hk hj (adjS_symm hw)
    have hzz : (⟨(z.val.1, z.val.2), by simp [mem_dv z]⟩ :
        ((⊤ : (blow v d F).Subgraph).deleteVerts U).verts) = z := rfl
    rw [hzz] at h1
    exact h1.reachable.trans h2.reachable
  | tail _ hab ih =>
    rename_i b c _
    obtain ⟨k, hk⟩ := hS b hab.1
    exact (ih k hk).trans (step b c k j hk hj hab).reachable

theorem dv_supp {U : Set (Fin v × Fin d)} {S : Finset (Fin v)}
    (hS1 : ∀ x, x ∈ S → ∀ i, (x, i) ∈ U) (hS2 : ∀ x, x ∉ S → ∃ i, (x, i) ∉ U)
    (c : ((⊤ : (blow v d F).Subgraph).deleteVerts U).coe.ConnectedComponent)
    (z : ((⊤ : (blow v d F).Subgraph).deleteVerts U).verts)
    (hzc : ((⊤ : (blow v d F).Subgraph).deleteVerts U).coe.connectedComponentMk z = c)
    (hz : ¬ isolS v F S z.val.1)
    (hT : ∀ x ∈ clsS v F S z.val.1, ∀ i, (x, i) ∉ U) :
    c.supp.ncard = (clsS v F S z.val.1).card * d := by
  classical
  have hzS : z.val.1 ∉ S := fun h => mem_dv z (hS1 _ h z.val.2)
  have hsupp : c.supp = {w | w.val.1 ∈ clsS v F S z.val.1} := by
    ext w
    simp only [ConnectedComponent.mem_supp_iff, Set.mem_ofPred_eq, mem_clsS]
    rw [← hzc, ConnectedComponent.eq]
    constructor
    · intro h
      exact ⟨fun hs => mem_dv w (hS1 _ hs w.val.2), dv_proj hS1 h.symm⟩
    · rintro ⟨_, h⟩
      exact (dv_reach hS2 hz hzS h w.val.2 (mem_dv w)).symm
  rw [hsupp]
  have himg : Subtype.val '' {w : ((⊤ : (blow v d F).Subgraph).deleteVerts U).verts |
      w.val.1 ∈ clsS v F S z.val.1} = ↑(clsS v F S z.val.1 ×ˢ (Finset.univ : Finset (Fin d))) := by
    ext p
    simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.coe_product, Finset.coe_univ,
      Set.mem_prod, Set.mem_univ, and_true, Finset.mem_coe]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact hw
    · intro hp
      exact ⟨⟨p, by simpa using hT p.1 hp p.2⟩, hp, rfl⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg, Set.ncard_coe_finset,
    Finset.card_product, Finset.card_univ, Fintype.card_fin]

theorem blow_tutte (K : ℕ) (hK : defectS v F d ≤ K) (U : Set (Fin v × Fin d)) :
    ((⊤ : (blow v d F).Subgraph).deleteVerts U).coe.oddComponents.ncard ≤ U.ncard + K := by
  classical
  set Gd := ((⊤ : (blow v d F).Subgraph).deleteVerts U).coe
  let S : Finset (Fin v) := Finset.univ.filter (fun x => ∀ i, (x, i) ∈ U)
  have hS1 : ∀ x, x ∈ S → ∀ i, (x, i) ∈ U := fun x hx => (Finset.mem_filter.mp hx).2
  have hS2 : ∀ x, x ∉ S → ∃ i, (x, i) ∉ U := by
    intro x hx
    by_contra h
    push Not at h
    exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  let rep : Gd.ConnectedComponent → ((⊤ : (blow v d F).Subgraph).deleteVerts U).verts :=
    fun c => c.exists_rep.choose
  have hrep : ∀ c, Gd.connectedComponentMk (rep c) = c := fun c => c.exists_rep.choose_spec
  have hrepS : ∀ c, (rep c).val.1 ∉ S := fun c h => mem_dv (rep c) (hS1 _ h (rep c).val.2)
  let P1 : Finset (Fin v × Fin d) := Finset.univ.filter (fun p => p ∉ U ∧ isolS v F S p.1)
  let N1 : Finset (Fin v) := Finset.univ.filter (fun x => x ∉ S ∧ ¬ isolS v F S x ∧ ∃ i, (x, i) ∈ U)
  let Q1 : Finset (Finset (Fin v)) := (compsS v F S).filter
    (fun T => 2 ≤ T.card ∧ ∃ x ∈ T, ∃ i, (x, i) ∈ U)
  let Q2 : Finset (Finset (Fin v)) := (compsS v F S).filter
    (fun T => 2 ≤ T.card ∧ d % 2 = 1 ∧ T.card % 2 = 1)

  have hsplit : Gd.oddComponents ⊆ {c | c ∈ Gd.oddComponents ∧ isolS v F S (rep c).val.1} ∪
      {c | c ∈ Gd.oddComponents ∧ ¬ isolS v F S (rep c).val.1} := by
    intro c hc
    by_cases h : isolS v F S (rep c).val.1
    · exact Or.inl ⟨hc, h⟩
    · exact Or.inr ⟨hc, h⟩
  have hO1 : {c | c ∈ Gd.oddComponents ∧ isolS v F S (rep c).val.1}.ncard ≤ P1.card := by
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard_of_injOn (fun c => (rep c).val)
    · rintro c ⟨_, hc⟩
      simp only [P1, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      exact ⟨mem_dv _, hc⟩
    · intro c _ c' _ h
      have : rep c = rep c' := Subtype.ext h
      rw [← hrep c, ← hrep c', this]
  have hO2 : {c | c ∈ Gd.oddComponents ∧ ¬ isolS v F S (rep c).val.1}.ncard ≤ (Q1 ∪ Q2).card := by
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard_of_injOn (fun c => clsS v F S (rep c).val.1)
    · rintro c ⟨hodd, hc⟩
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Q1, Q2, Finset.mem_filter]
      have hmem := clsS_mem (F := F) (hrepS c)
      have h2 := card_clsS_of_not_isol (hrepS c) hc
      by_cases hp : ∃ x ∈ clsS v F S (rep c).val.1, ∃ i, (x, i) ∈ U
      · exact Or.inl ⟨hmem, h2, hp⟩
      · push Not at hp
        have hn := dv_supp hS1 hS2 c (rep c) (hrep c) hc hp
        have hodd' : Odd c.supp.ncard := hodd
        rw [hn, Nat.odd_mul] at hodd'
        exact Or.inr ⟨hmem, h2, Nat.odd_iff.mp hodd'.2, Nat.odd_iff.mp hodd'.1⟩
    · rintro c ⟨_, hc⟩ c' _ h
      simp only at h
      obtain ⟨_, hR⟩ := (clsS_eq_iff (hrepS c)).mp h
      have := dv_reach hS2 hc (hrepS c) hR (rep c').val.2 (mem_dv _)
      rw [← hrep c, ← hrep c']
      exact ConnectedComponent.sound this
  have hQ1 : Q1.card ≤ N1.card := by
    apply Finset.card_le_card_of_forall_subsingleton (fun T x => x ∈ T)
    · intro T hT
      obtain ⟨hT, h2, x, hx, i, hi⟩ := Finset.mem_filter.mp hT
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_comps_alive hT hx, ?_, i, hi⟩, hx⟩
      intro hiso
      have := eq_clsS hT hx
      rw [clsS_isol hiso] at this
      rw [this, Finset.card_singleton] at h2
      omega
    · intro x _ T hT T' hT'
      exact comps_eq_of_mem (Finset.mem_filter.mp hT.1).1 (Finset.mem_filter.mp hT'.1).1 hT.2 hT'.2
  have hQ2 : Q2.card ≤ (d % 2) * oddS v F S := by
    rcases Nat.mod_two_eq_zero_or_one d with h | h
    · have : Q2 = ∅ := by
        apply Finset.filter_false_of_mem
        intro T _ hT
        omega
      rw [this, h]; simp
    · rw [h, one_mul]
      unfold oddS
      apply Finset.card_le_card
      intro T hT
      obtain ⟨hT, h2, _, ho⟩ := Finset.mem_filter.mp hT
      refine mem_filter'.mpr ⟨hT, ?_, ho⟩
      omega
  have hcount : P1.card + N1.card + d * S.card ≤ d * isoS v F S + U.ncard := by
    have e1 : U.ncard = ∑ x : Fin v, ∑ i : Fin d, if (x, i) ∈ U then 1 else 0 := by
      rw [Set.ncard_eq_toFinset_card', ← Fintype.sum_prod_type', ← Finset.card_filter]
      congr 1; ext p; simp
    have e2 : P1.card = ∑ x : Fin v, ∑ i : Fin d, if ((x, i) ∉ U ∧ isolS v F S x) then 1 else 0 := by
      rw [← Fintype.sum_prod_type', ← Finset.card_filter]
    have e3 : N1.card = ∑ x : Fin v,
        if (x ∉ S ∧ ¬ isolS v F S x ∧ ∃ i, (x, i) ∈ U) then 1 else 0 := by
      rw [← Finset.card_filter]
    have e4 : S.card = ∑ x : Fin v, if x ∈ S then 1 else 0 := by
      rw [← Finset.card_filter]; congr 1; ext x; simp
    have e5 : isoS v F S = ∑ x : Fin v, if isolS v F S x then 1 else 0 := by
      rw [isoS_eq, ← Finset.card_filter]
    rw [e1, e2, e3, e4, e5, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    have hsplit : (∑ i : Fin d, if (x, i) ∉ U then 1 else 0) +
        (∑ i : Fin d, if (x, i) ∈ U then 1 else 0) = d := by
      rw [← Finset.sum_add_distrib]
      have : ∀ i : Fin d, ((if (x, i) ∉ U then 1 else 0) + (if (x, i) ∈ U then 1 else 0) : ℕ) = 1 := by
        intro i; by_cases h : (x, i) ∈ U <;> simp [h]
      rw [Finset.sum_congr rfl (fun i _ => this i)]; simp
    by_cases hiso : isolS v F S x
    · have hxS : x ∉ S := hiso.1
      simp only [hiso, and_true, hxS, not_true_eq_false, false_and, and_false, ite_false,
        ite_true, mul_zero, mul_one, add_zero, not_false_eq_true, true_and]
      omega
    · simp only [hiso, and_false, ite_false, Finset.sum_const_zero, zero_add, mul_zero,
        not_false_eq_true, true_and]
      by_cases hxS : x ∈ S
      · have hall := hS1 x hxS
        simp only [hxS, not_true_eq_false, false_and, ite_false, ite_true, mul_one, zero_add, hall,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        omega
      · simp only [hxS, not_false_eq_true, true_and, ite_false, mul_zero, add_zero]
        split_ifs with hex
        · obtain ⟨i, hi⟩ := hex
          have := Finset.single_le_sum (f := fun i : Fin d => if (x, i) ∈ U then 1 else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          simp only [hi, ite_true] at this
          exact this
        · exact Nat.zero_le _
  have hdef : d * isoS v F S + (d % 2) * oddS v F S - d * S.card ≤ K := by
    refine le_trans ?_ hK
    unfold defectS
    exact Finset.le_sup (f := fun S => d * isoS v F S + (d % 2) * oddS v F S - d * S.card)
      (Finset.mem_univ S)
  have h1 := (Set.ncard_le_ncard hsplit).trans (Set.ncard_union_le _ _)
  have h2 := Finset.card_union_le Q1 Q2
  omega

end blowT

def degM {v : ℕ} (F : Finset (Finset (Fin v))) (m : Finset (Fin v) → ℕ) (u : Fin v) : ℕ :=
  ∑ e ∈ F, if u ∈ e then m e else 0

theorem pair_eq_of_card {v : ℕ} {e : Finset (Fin v)} (he : e.card = 2) {x y : Fin v}
    (hxy : x ≠ y) (hx : x ∈ e) (hy : y ∈ e) : ({x, y} : Finset (Fin v)) = e := by
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  · rw [he, Finset.card_pair hxy]

theorem exists_dmatch {v d : ℕ} (F : Finset (Finset (Fin v))) (hF : ∀ e ∈ F, e.card = 2) :
    ∃ M : Finset (Fin v) → ℕ, (∀ u, degM F M u ≤ d) ∧ nuS v F d ≤ F.sum M := by
  classical
  set N := d * v with hN
  set K := defectS v F d + (N + defectS v F d) % 2 with hK
  have hpar : Even (Fintype.card (Fin v × Fin d) + K) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.even_iff, mul_comm, ← hN]
    omega
  obtain ⟨Mt, hMt⟩ := aug_tutte (blow v d F) K hpar (blow_tutte K (by omega))
  obtain ⟨A, π, hA, hcard⟩ := aug_extract (blow v d F) K Mt hMt
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm, ← hN] at hcard
  have hne : ∀ a ∈ A, a.1 ≠ (π a).1 := fun a ha => (hA a ha).2.2.1
  have hinF : ∀ a ∈ A, ({a.1, (π a).1} : Finset (Fin v)) ∈ F := by
    intro a ha
    obtain ⟨hne, e, he, h1, h2⟩ := (hA a ha).2.2
    rw [pair_eq_of_card (hF e he) hne h1 h2]; exact he
  let A' := A.filter (fun a => a.1 < (π a).1)
  let f : Fin v × Fin d → Finset (Fin v) := fun a => {a.1, (π a).1}
  let M : Finset (Fin v) → ℕ := fun e => (A'.filter (fun a => f a = e)).card
  refine ⟨M, ?_, ?_⟩
  · intro u
    have hdeg : degM F M u = (A'.filter (fun a => u ∈ f a)).card := by
      unfold degM
      rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := F)]
      · apply Finset.sum_congr rfl
        intro e _
        split_ifs with hu
        · simp only [M]; congr 1; ext a; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨ha, rfl⟩; exact ⟨⟨ha, hu⟩, rfl⟩
          · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨ha, rfl⟩
        · symm; rw [Finset.card_eq_zero]; ext a
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          rintro ⟨_, hua⟩ rfl; exact hu hua
      · intro a ha
        exact hinF a (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
    rw [hdeg]
    calc (A'.filter (fun a => u ∈ f a)).card ≤ (Finset.univ : Finset (Fin d)).card := by
          apply Finset.card_le_card_of_injOn (fun a => if a.1 = u then a.2 else (π a).2)
          · intro _ _; simp
          · intro a ha a' ha' h
            simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_filter, A', f,
              Finset.mem_insert, Finset.mem_singleton] at ha ha'
            obtain ⟨⟨haA, hlt⟩, hua⟩ := ha
            obtain ⟨⟨haA', hlt'⟩, hua'⟩ := ha'
            have pa := hA a haA
            have pa' := hA a' haA'
            simp only at h
            split_ifs at h with h1 h2 h2
            · exact Prod.ext (h1.trans h2.symm) h
            · exfalso
              have hu' : (π a').1 = u := by rcases hua' with h | h; exact absurd h.symm h2; exact h.symm
              have : a = π a' := Prod.ext (h1.trans hu'.symm) h
              rw [this, pa'.2.1] at hlt
              rw [this] at h1
              omega
            · exfalso
              have hu : (π a).1 = u := by rcases hua with h | h; exact absurd h.symm h1; exact h.symm
              have : π a = a' := Prod.ext (hu.trans h2.symm) h
              rw [← this, pa.2.1] at hlt'
              rw [← this] at h2
              omega
            · have hu : (π a).1 = u := by rcases hua with h | h; exact absurd h.symm h1; exact h.symm
              have hu' : (π a').1 = u := by rcases hua' with h | h; exact absurd h.symm h2; exact h.symm
              have : π a = π a' := Prod.ext (hu.trans hu'.symm) h
              have := congrArg π this
              rwa [pa.2.1, pa'.2.1] at this
      _ = d := by simp
  · have hsum : F.sum M = A'.card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := F)]
      intro a ha
      exact hinF a (Finset.mem_filter.mp ha).1
    let A'' := A.filter (fun a => (π a).1 < a.1)
    have hc2 : A''.card = A'.card := by
      apply Finset.card_nbij' π π
      · intro a ha
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, A'', A'] at ha ⊢
        obtain ⟨haA, hlt⟩ := ha
        rw [(hA a haA).2.1]
        exact ⟨(hA a haA).1, hlt⟩
      · intro a ha
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, A'', A'] at ha ⊢
        obtain ⟨haA, hlt⟩ := ha
        rw [(hA a haA).2.1]
        exact ⟨(hA a haA).1, hlt⟩
      · intro a ha
        exact (hA a (Finset.mem_filter.mp ha).1).2.1
      · intro a ha
        exact (hA a (Finset.mem_filter.mp ha).1).2.1
    have hunion : A'.card + A''.card = A.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext a
        simp only [Finset.mem_union, Finset.mem_filter, A', A'']
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (hne a h)) with h' | h'
          · exact Or.inl ⟨h, h'⟩
          · exact Or.inr ⟨h, h'⟩
      · rw [Finset.disjoint_left]
        intro a h1 h2
        have := (Finset.mem_filter.mp h1).2
        have := (Finset.mem_filter.mp h2).2
        omega
    unfold nuS
    rw [← hN, hsum]
    omega

def valM {v : ℕ} (F : Finset (Finset (Fin v))) (d : ℕ) (m : Finset (Fin v) → ℕ) : ℕ :=
  ∑ u, min (degM F m u) d

section valsec
variable {v : ℕ} {F : Finset (Finset (Fin v))}

theorem sum_degM (hF : ∀ e ∈ F, e.card = 2) (m : Finset (Fin v) → ℕ) :
    ∑ u, degM F m u = 2 * F.sum m := by
  unfold degM
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, hF e he]

theorem valM_le_two (hF : ∀ e ∈ F, e.card = 2) (d : ℕ) (m : Finset (Fin v) → ℕ) :
    valM F d m ≤ 2 * F.sum m := by
  rw [← sum_degM hF]
  exact Finset.sum_le_sum (fun u _ => min_le_left _ _)

theorem degM_isol (hF : ∀ e ∈ F, e.card = 2) (m : Finset (Fin v) → ℕ) {u : Fin v}
    (hu : isolS v F ∅ u) : degM F m u = 0 := by
  unfold degM
  apply Finset.sum_eq_zero
  intro e he
  split_ifs with hue
  · exfalso
    obtain ⟨y, hy, hne⟩ := Finset.exists_mem_ne (by rw [hF e he]; norm_num) u
    exact hu.2 y ⟨Finset.notMem_empty u, Finset.notMem_empty y, hne.symm, e, he, hue, hy⟩
  · rfl

theorem exists_edge_of_not_isol {u : Fin v} (hu : ¬ isolS v F ∅ u) : ∃ e ∈ F, u ∈ e := by
  by_contra h
  push Not at h
  exact hu ⟨Finset.notMem_empty u, fun y hy => h _ hy.2.2.2.choose_spec.1 hy.2.2.2.choose_spec.2.1⟩

open Classical in
theorem card_nonisol :
    (∑ u : Fin v, if isolS v F ∅ u then 0 else 1) = v - isoS v F ∅ := by
  classical
  rw [isoS_eq]
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin v)))
    (p := fun x => isolS v F ∅ x)
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [show (∑ u : Fin v, if isolS v F ∅ u then 0 else 1) =
      (Finset.univ.filter (fun x => ¬ isolS v F ∅ x)).card by
    rw [Finset.card_filter]; apply Finset.sum_congr rfl; intro u _; split_ifs <;> simp_all]
  omega

open Classical in
theorem valM_le_iso (hF : ∀ e ∈ F, e.card = 2) (d : ℕ) (m : Finset (Fin v) → ℕ) :
    valM F d m ≤ d * (v - isoS v F ∅) := by
  rw [← card_nonisol, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u _
  split_ifs with h
  · rw [degM_isol hF m h]; simp
  · simp

open Classical in
theorem le_valM_of_sat (d : ℕ) (m : Finset (Fin v) → ℕ)
    (h : ∀ u, ¬ isolS v F ∅ u → d ≤ degM F m u) :
    d * (v - isoS v F ∅) ≤ valM F d m := by
  rw [← card_nonisol, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u _
  split_ifs with hu
  · simp
  · simpa using h u hu

theorem degM_update (m : Finset (Fin v) → ℕ) {e : Finset (Fin v)} (he : e ∈ F) (w : Fin v) :
    degM F (Function.update m e (m e + 1)) w = degM F m w + if w ∈ e then 1 else 0 := by
  classical
  unfold degM
  rw [← Finset.add_sum_erase _ _ he, ← Finset.add_sum_erase _ _ he]
  have : ∑ x ∈ F.erase e, (if w ∈ x then Function.update m e (m e + 1) x else 0) =
      ∑ x ∈ F.erase e, (if w ∈ x then m x else 0) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this]
  simp only [Function.update_self]
  split_ifs <;> omega

theorem sum_update (m : Finset (Fin v) → ℕ) {e : Finset (Fin v)} (he : e ∈ F) :
    F.sum (Function.update m e (m e + 1)) = F.sum m + 1 := by
  classical
  rw [← Finset.add_sum_erase F _ he, ← Finset.add_sum_erase F m he]
  have : ∑ x ∈ F.erase e, Function.update m e (m e + 1) x = ∑ x ∈ F.erase e, m x := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this, Function.update_self]
  omega

theorem exists_sub_sum {α : Type*} [DecidableEq α] (s : Finset α) (M : α → ℕ) (t : ℕ)
    (ht : t ≤ s.sum M) : ∃ m : α → ℕ, (∀ a, m a ≤ M a) ∧ s.sum m = t := by
  induction s using Finset.induction_on generalizing t with
  | empty => exact ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp at ht ⊢; omega⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at ht
    by_cases h : t ≤ ∑ x ∈ s, M x
    · obtain ⟨m, hm, hs⟩ := ih t h
      refine ⟨Function.update m a 0, fun b => ?_, ?_⟩
      · by_cases hb : b = a
        · subst hb; simp
        · rw [Function.update_of_ne hb]; exact hm b
      · rw [Finset.sum_insert ha, Function.update_self, zero_add]
        rw [← hs]
        apply Finset.sum_congr rfl
        intro b hb
        rw [Function.update_of_ne (fun h => ha (by rw [← h]; exact hb))]
    · refine ⟨Function.update M a (t - ∑ x ∈ s, M x), fun b => ?_, ?_⟩
      · by_cases hb : b = a
        · subst hb; simp only [Function.update_self]; omega
        · rw [Function.update_of_ne hb]
      · rw [Finset.sum_insert ha, Function.update_self]
        have : ∑ x ∈ s, Function.update M a (t - ∑ x ∈ s, M x) x = ∑ x ∈ s, M x := by
          apply Finset.sum_congr rfl
          intro b hb
          rw [Function.update_of_ne (fun h => ha (by rw [← h]; exact hb))]
        rw [this]; omega

theorem degM_mono {m m' : Finset (Fin v) → ℕ} (h : ∀ e, m e ≤ m' e) (u : Fin v) :
    degM F m u ≤ degM F m' u := by
  unfold degM
  apply Finset.sum_le_sum
  intro e _
  split_ifs
  · exact h e
  · rfl

theorem valM_of_dmatch (hF : ∀ e ∈ F, e.card = 2) {d : ℕ} {m : Finset (Fin v) → ℕ}
    (h : ∀ u, degM F m u ≤ d) : valM F d m = 2 * F.sum m := by
  rw [← sum_degM hF]
  unfold valM
  apply Finset.sum_congr rfl
  intro u _
  exact min_eq_left (h u)

theorem cover_lower (hF : ∀ e ∈ F, e.card = 2) (d t : ℕ) (hne : 0 < t → F.Nonempty) :
    ∃ m : Finset (Fin v) → ℕ, F.sum m = t ∧
      min (2 * t) (min (t + nuS v F d) (d * (v - isoS v F ∅))) ≤ valM F d m := by
  classical
  obtain ⟨M, hMd, hMnu⟩ := exists_dmatch (d := d) F hF
  by_cases ht : t ≤ F.sum M
  · obtain ⟨m, hm, hs⟩ := exists_sub_sum F M t ht
    refine ⟨m, hs, ?_⟩
    rw [valM_of_dmatch hF (fun u => (degM_mono hm u).trans (hMd u)), hs]
    exact min_le_left _ _
  · push Not at ht
    have key : ∀ j, ∃ m : Finset (Fin v) → ℕ, F.sum m = F.sum M + j ∧
        min (2 * F.sum M + j) (d * (v - isoS v F ∅)) ≤ valM F d m := by
      intro j
      induction j with
      | zero =>
        refine ⟨M, by simp, ?_⟩
        rw [valM_of_dmatch hF hMd]
        exact min_le_left _ _
      | succ j ih =>
        obtain ⟨m, hs, hv⟩ := ih
        obtain ⟨e0, he0⟩ := hne (by omega)
        by_cases hsat : d * (v - isoS v F ∅) ≤ valM F d m
        · refine ⟨Function.update m e0 (m e0 + 1), by rw [sum_update m he0, hs]; ring, ?_⟩
          refine (min_le_right _ _).trans (hsat.trans ?_)
          unfold valM
          apply Finset.sum_le_sum
          intro u _
          rw [degM_update m he0]
          omega
        · have : ∃ u, ¬ isolS v F ∅ u ∧ degM F m u < d := by
            by_contra hc
            push Not at hc
            exact hsat (le_valM_of_sat d m hc)
          obtain ⟨u, hu, hdu⟩ := this
          obtain ⟨e, he, hue⟩ := exists_edge_of_not_isol hu
          refine ⟨Function.update m e (m e + 1), by rw [sum_update m he, hs]; ring, ?_⟩
          have hinc : valM F d m + 1 ≤ valM F d (Function.update m e (m e + 1)) := by
            unfold valM
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
              ← Finset.add_sum_erase _ (fun w => min (degM F (Function.update m e (m e + 1)) w) d)
                (Finset.mem_univ u)]
            have h1 : min (degM F m u) d + 1 ≤
                min (degM F (Function.update m e (m e + 1)) u) d := by
              rw [degM_update m he]; simp only [hue, ↓reduceIte]; omega
            have h2 : ∑ x ∈ Finset.univ.erase u, min (degM F m x) d ≤
                ∑ x ∈ Finset.univ.erase u, min (degM F (Function.update m e (m e + 1)) x) d := by
              apply Finset.sum_le_sum
              intro w _
              rw [degM_update m he]
              omega
            omega
          omega
    obtain ⟨m, hs, hv⟩ := key (t - F.sum M)
    refine ⟨m, by rw [hs]; omega, ?_⟩
    refine le_trans ?_ hv
    have : t + nuS v F d ≤ 2 * F.sum M + (t - F.sum M) := by omega
    exact (min_le_right _ _).trans (min_le_min_right _ this)

end valsec

section weak
variable {v : ℕ} {F : Finset (Finset (Fin v))}

theorem comp_bound (hF : ∀ e ∈ F, e.card = 2) (d : ℕ) (m : Finset (Fin v) → ℕ)
    (S T : Finset (Fin v)) :
    2 * (∑ u ∈ T, min (degM F m u) d) + (if T.card = 1 then d else 0) +
      (if 3 ≤ T.card ∧ T.card % 2 = 1 then d % 2 else 0) ≤
    2 * (∑ e ∈ F, if 0 < (T.filter (· ∈ e)).card then m e else 0) + d * T.card := by
  classical
  set E := ∑ e ∈ F, if (T.filter (· ∈ e)).card = 2 then m e else 0
  set X := ∑ e ∈ F, if (T.filter (· ∈ e)).card = 1 then m e else 0
  have hc2 : ∀ e ∈ F, (T.filter (· ∈ e)).card ≤ 2 := by
    intro e he
    rw [← hF e he]
    apply Finset.card_le_card
    intro x hx; exact (Finset.mem_filter.mp hx).2
  have hdeg : ∑ u ∈ T, degM F m u = 2 * E + X := by
    unfold degM
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e he
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    have := hc2 e he
    interval_cases h : (T.filter (· ∈ e)).card <;> simp
  have hy : (∑ e ∈ F, if 0 < (T.filter (· ∈ e)).card then m e else 0) = E + X := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e he
    have := hc2 e he
    interval_cases h : (T.filter (· ∈ e)).card <;> simp
  rw [hy]
  have hf1 : ∑ u ∈ T, min (degM F m u) d ≤ 2 * E + X := by
    rw [← hdeg]; exact Finset.sum_le_sum (fun u _ => min_le_left _ _)
  have hf2 : ∑ u ∈ T, min (degM F m u) d ≤ d * T.card := by
    calc ∑ u ∈ T, min (degM F m u) d ≤ ∑ u ∈ T, d := Finset.sum_le_sum (fun u _ => min_le_right _ _)
      _ = d * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  split_ifs with h1 h2 h2
  · omega
  · have hE : E = 0 := by
      apply Finset.sum_eq_zero
      intro e _
      have : (T.filter (· ∈ e)).card ≤ 1 := h1 ▸ Finset.card_le_card (Finset.filter_subset _ _)
      simp only [show ¬ ((T.filter (· ∈ e)).card = 2) by omega, ↓reduceIte]
    have : d * T.card = d := by rw [h1, mul_one]
    omega
  · rcases Nat.mod_two_eq_zero_or_one d with hd | hd
    · omega
    · have hP : d * T.card % 2 = 1 := by rw [Nat.mul_mod, hd, h2.2]
      set P := d * T.card
      omega
  · omega

theorem weak_main (hF : ∀ e ∈ F, e.card = 2) (d : ℕ) (m : Finset (Fin v) → ℕ)
    (S : Finset (Fin v)) :
    2 * valM F d m + d * isoS v F S + (d % 2) * oddS v F S ≤
      2 * F.sum m + d * v + d * S.card := by
  classical

  have hmeet : ∑ T ∈ compsS v F S, (∑ e ∈ F, if 0 < (T.filter (· ∈ e)).card then m e else 0) ≤
      F.sum m := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro e he
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have : ((compsS v F S).filter (fun T => 0 < (T.filter (· ∈ e)).card)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro T hT T' hT'
      obtain ⟨hT, hx⟩ := Finset.mem_filter.mp hT
      obtain ⟨hT', hy⟩ := Finset.mem_filter.mp hT'
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hx
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hy
      rw [Finset.mem_filter] at hx hy
      by_cases hxy : x = y
      · subst hxy; exact comps_eq_of_mem hT hT' hx.1 hy.1
      · have hxS := mem_comps_alive hT hx.1
        have hyS := mem_comps_alive hT' hy.1
        have hyT : y ∈ T := by
          rw [eq_clsS hT hx.1, mem_clsS]
          exact ⟨hyS, Relation.ReflTransGen.single ⟨hxS, hyS, hxy, e, he, hx.2, hy.2⟩⟩
        exact comps_eq_of_mem hT hT' hyT hy.1
    calc _ ≤ 1 * m e := Nat.mul_le_mul_right _ this
      _ = m e := one_mul _
  have hiso : d * isoS v F S = ∑ T ∈ compsS v F S, if T.card = 1 then d else 0 := by
    unfold isoS
    rw [Finset.card_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro T _
    split_ifs <;> simp_all
  have hodd : (d % 2) * oddS v F S =
      ∑ T ∈ compsS v F S, if 3 ≤ T.card ∧ T.card % 2 = 1 then d % 2 else 0 := by
    unfold oddS
    rw [Finset.card_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro T _
    split_ifs <;> simp_all
  have hcard : ∑ T ∈ compsS v F S, d * T.card = d * (v - S.card) := by
    rw [← Finset.mul_sum]
    congr 1
    have := sum_comps (F := F) (S := S) (fun _ => 1)
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at this
    rw [← this, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
      Fintype.card_fin]
  have hval : valM F d m ≤ d * S.card + ∑ T ∈ compsS v F S, ∑ u ∈ T, min (degM F m u) d := by
    unfold valM
    rw [← Finset.sum_sdiff (Finset.subset_univ S), sum_comps, add_comm]
    apply Nat.add_le_add_right
    calc ∑ u ∈ S, min (degM F m u) d ≤ ∑ u ∈ S, d := Finset.sum_le_sum (fun u _ => min_le_right _ _)
      _ = d * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hcomp : 2 * (∑ T ∈ compsS v F S, ∑ u ∈ T, min (degM F m u) d) + d * isoS v F S +
      (d % 2) * oddS v F S ≤
      2 * (∑ T ∈ compsS v F S, (∑ e ∈ F, if 0 < (T.filter (· ∈ e)).card then m e else 0)) +
      d * (v - S.card) := by
    rw [hiso, hodd, ← hcard, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun T _ => comp_bound hF d m S T)
  have hSv : S.card ≤ v := by
    have := Finset.card_le_univ S; rwa [Fintype.card_fin] at this
  have : d * (v - S.card) + d * S.card = d * v := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hSv]
  omega

theorem cover_upper (hF : ∀ e ∈ F, e.card = 2) (d : ℕ) (m : Finset (Fin v) → ℕ) :
    valM F d m ≤ F.sum m + nuS v F d := by
  classical
  obtain ⟨S, _, hS⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Finset (Fin v)))
    Finset.univ_nonempty (fun S => d * isoS v F S + (d % 2) * oddS v F S - d * S.card)
  have hdef : defectS v F d = d * isoS v F S + (d % 2) * oddS v F S - d * S.card := by
    unfold defectS; exact hS
  have hw := weak_main hF d m S
  have h2 := valM_le_two hF d m
  have hdv : valM F d m ≤ d * v := by
    unfold valM
    calc ∑ u, min (degM F m u) d ≤ ∑ _u : Fin v, d := Finset.sum_le_sum (fun u _ => min_le_right _ _)
      _ = d * v := by simp [mul_comm]
  unfold nuS
  rw [hdef]
  set N := d * v
  omega

end weak

theorem mem_union' {α : Type*} {inst : DecidableEq α} {s t : Finset α} {a : α} :
    a ∈ @max (Finset α) (@Finset.instMax α inst) s t ↔ a ∈ s ∨ a ∈ t := Finset.mem_union

theorem mem_insert' {α : Type*} {inst : DecidableEq α} {s : Finset α} {a b : α} :
    a ∈ @Insert.insert _ _ (@Finset.instInsert α inst) b s ↔ a = b ∨ a ∈ s := Finset.mem_insert

theorem mem_image' {α β : Type*} {inst : DecidableEq β} {f : α → β} {s : Finset α} {b : β} :
    b ∈ @Finset.image α β inst f s ↔ ∃ a ∈ s, f a = b := Finset.mem_image

theorem mem_sdiff' {α : Type*} {inst : DecidableEq α} {s t : Finset α} {a : α} :
    a ∈ @SDiff.sdiff _ (@Finset.instSDiff α inst) s t ↔ a ∈ s ∧ a ∉ t := Finset.mem_sdiff

noncomputable def keepsS (n : ℕ) (A : Finset (Finset (Fin n))) : Prop :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit
  let need := Finset.univ.image neg
  ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ i : Fin n, i ∈ S) ∧ n-S.card ≤ p

noncomputable def validS (n : ℕ) (D : ℕ) (w : Finset (Fin n) → ℕ) : Prop :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  ∀ lost : Finset (Fin n) → Nat, (∑ x, lost x) < D →
      keepsS n (Finset.univ.filter (fun x => lost x < w x))

theorem inner_congr {n : ℕ} (L L' : List (Finset (Fin n) → Bool)) (hL : L = L')
    (X X' : Finset (Finset (Fin n) → Bool)) (hX : ∀ f, f ∈ X ↔ f ∈ X')
    (A A' : Finset (Finset (Fin n))) (hA : ∀ u, u ∈ A ↔ u ∈ A') (Q Q' : Prop) (hQ : Q ↔ Q')
    (p : ℕ) :
    ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ X, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔ Q) ↔
    ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L'.length C ∧
      C.output < L'.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ X', ∃ j < L'.length+C.size,
        ∀ x ∈ A', (C.wires (L'.map (fun g => g x))).getD j false = f x) ↔ Q') := by
  subst hL
  simp only [hX, hA, hQ]

theorem dec_mem_c {n : ℕ} (a : Fin n) (x : Finset (Fin n)) :
    @decide (a ∈ x) (Classical.propDecidable _) = decide (a ∈ x) := by
  by_cases h : a ∈ x <;> simp [h]

theorem bit_fun_eq {n : ℕ} (a : Fin n) {dec : ∀ x : Finset (Fin n), Decidable (a ∈ x)} :
    (fun x : Finset (Fin n) => @decide (a ∈ x) (dec x)) = (fun u => decide (a ∈ u)) := by
  funext x; by_cases h : a ∈ x <;> simp [h]

theorem neg_fun_eq {n : ℕ} (a : Fin n) {dec : ∀ x : Finset (Fin n), Decidable (a ∈ x)} :
    (fun x : Finset (Fin n) => !(@decide (a ∈ x) (dec x))) = (fun u => decide (a ∉ u)) := by
  funext x; by_cases h : a ∈ x <;> simp [h]

theorem pair_le {n : ℕ} (w : Finset (Fin n) → ℕ) (j : Fin n) (P : Finset (Fin n) → Prop)
    [DecidablePred P] (hP : ∀ u, j ∉ u → P u ∨ P (insert j u)) :
    ∑ u ∈ Finset.univ.filter (fun u => j ∉ u), min (w u) (w (insert j u)) ≤
      ∑ x ∈ (Finset.univ.filter (fun u => 0 < w u)).filter P, w x := by
  classical
  let φ : Finset (Fin n) → Finset (Fin n) := fun u => if P u then u else insert j u
  have hφP : ∀ u, j ∉ u → P (φ u) := by
    intro u hu
    by_cases h : P u
    · simp only [φ, h, ↓reduceIte]
    · simp only [φ, h, ↓reduceIte]; exact (hP u hu).resolve_left h
  have hφinj : Set.InjOn φ ((Finset.univ.filter (fun u : Finset (Fin n) => j ∉ u) : Finset (Finset (Fin n))) : Set (Finset (Fin n))) := by
    intro u hu u' hu' h
    have hu : j ∉ u := (Finset.mem_filter.mp hu).2
    have hu' : j ∉ u' := (Finset.mem_filter.mp hu').2
    have key : ∀ x, j ∉ x → (φ x).erase j = x := by
      intro x hx
      by_cases h : P x
      · simp only [φ, h, ↓reduceIte]; exact Finset.erase_eq_of_notMem hx
      · simp only [φ, h, ↓reduceIte]; exact Finset.erase_insert hx
    rw [← key u hu, ← key u' hu', h]
  calc ∑ u ∈ Finset.univ.filter (fun u => j ∉ u), min (w u) (w (insert j u))
      ≤ ∑ u ∈ Finset.univ.filter (fun u => j ∉ u), w (φ u) := by
        apply Finset.sum_le_sum
        intro u _
        by_cases h : P u
        · simp only [φ, h, ↓reduceIte]; exact min_le_left _ _
        · simp only [φ, h, ↓reduceIte]; exact min_le_right _ _
    _ = ∑ x ∈ (Finset.univ.filter (fun u => j ∉ u)).image φ, w x := (Finset.sum_image hφinj).symm
    _ ≤ ∑ x ∈ Finset.univ.filter P, w x := by
        apply Finset.sum_le_sum_of_subset
        intro x hx
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφP u (Finset.mem_filter.mp hu).2⟩
    _ = ∑ x ∈ (Finset.univ.filter (fun u => 0 < w u)).filter P, w x := by
        apply (Finset.sum_subset _ _).symm
        · intro x hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
        · intro x hx hx'
          by_contra hw
          exact hx' (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Nat.pos_of_ne_zero hw⟩, (Finset.mem_filter.mp hx).2⟩)

theorem valid_iff (n D : ℕ) (hD : 0 < D) (w : Finset (Fin n) → ℕ) :
    validS n D w ↔ ∀ j : Fin n, D ≤ ∑ u ∈ Finset.univ.filter (fun u => j ∉ u),
      min (w u) (w (insert j u)) := by
  have hc := PEqualNP.GraphSampleDistance.criterion n n ∅ id Function.surjective_id (by simp)
    (by intro V; simp) (Finset.univ.filter (fun u => 0 < w u)) w (D-1)
    (fun u hu => (Finset.mem_filter.mp hu).2)
  dsimp only at hc
  refine Iff.trans ?_ (hc.trans ?_)
  · unfold validS keepsS
    dsimp only
    constructor
    · intro h lost hlost S p
      have h2 := h (fun x => if 0 < w x then lost x else 0) ?_ S p
      · refine (inner_congr _ _ ?_ _ _ ?_ _ _ ?_ _ _ ?_ p).mp h2
        · congr 1; ext f
          simp only [mem_union', mem_insert', mem_image', Finset.mem_singleton, Finset.mem_univ,
            true_and, Finset.notMem_empty, false_and, exists_false, or_false, dec_mem_c, decide_not]
        · intro f
          simp only [mem_union', mem_insert', mem_image', Finset.mem_singleton, Finset.mem_univ,
            true_and, Finset.notMem_empty, false_and, exists_false, or_false, dec_mem_c]
          constructor
          · rintro ⟨a, rfl⟩; exact ⟨_, ⟨a, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨a, rfl⟩
        · intro u
          simp only [mem_filter', Finset.mem_univ, true_and]
          split_ifs with h <;> omega
        · simp
      · rw [Finset.sum_filter] at hlost; omega
    · intro h lost hlost S p
      have h2 := h lost ?_ S p
      · refine (inner_congr _ _ ?_ _ _ ?_ _ _ ?_ _ _ ?_ p).mpr h2
        · congr 1; ext f
          simp only [mem_union', mem_insert', mem_image', Finset.mem_singleton, Finset.mem_univ,
            true_and, Finset.notMem_empty, false_and, exists_false, or_false, dec_mem_c, decide_not]
        · intro f
          simp only [mem_union', mem_insert', mem_image', Finset.mem_singleton, Finset.mem_univ,
            true_and, Finset.notMem_empty, false_and, exists_false, or_false, dec_mem_c]
          constructor
          · rintro ⟨a, rfl⟩; exact ⟨_, ⟨a, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨a, rfl⟩
        · intro u
          simp only [mem_filter', Finset.mem_univ, true_and]
          omega
        · simp
      · have h1 : (Finset.univ.filter (fun u => 0 < w u)).sum lost ≤ Finset.univ.sum lost :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        have h2 : Finset.univ.sum lost < D := hlost
        omega
  · have hblock : ∀ j : Fin n, Finset.univ.filter (fun i => id i = j) = {j} := by
      intro j; ext i; simp
    have hpair : ∀ j : Fin n,
        ∑ u ∈ (Finset.univ.filter (fun u => 0 < w u)).filter
          (fun u => Disjoint u (Finset.univ.filter (fun i => id i = j)) ∧
            u ∪ Finset.univ.filter (fun i => id i = j) ∈ Finset.univ.filter (fun u => 0 < w u)),
          min (w u) (w (u ∪ Finset.univ.filter (fun i => id i = j))) =
        ∑ u ∈ Finset.univ.filter (fun u => j ∉ u), min (w u) (w (insert j u)) := by
      intro j
      simp only [hblock, Finset.disjoint_singleton_right]
      have hins : ∀ u : Finset (Fin n), u ∪ {j} = insert j u := by
        intro u; rw [Finset.insert_eq, Finset.union_comm]
      simp only [hins]
      apply Finset.sum_subset
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact hu.2.1
      · intro u hu hu'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hu hu'
        by_cases h1 : 0 < w u
        · have := hu' h1 hu
          simp only [not_lt, Nat.le_zero] at this
          rw [this]; simp
        · simp only [not_lt, Nat.le_zero] at h1
          rw [h1]; simp
    simp only [hpair]
    constructor
    · rintro ⟨h, _, _⟩ j
      have := h j; omega
    · intro h
      refine ⟨fun j => by have := h j; omega, ?_, ?_⟩
      · intro f hf g hg hfg
        simp only [mem_union', mem_image', Finset.mem_univ, true_and, Finset.notMem_empty,
          false_and, exists_false, or_false] at hf hg
        obtain ⟨i, rfl⟩ := hf
        obtain ⟨i', rfl⟩ := hg
        have hii : i ≠ i' := fun h => hfg (by rw [h])
        have := pair_le w i (fun u => (!decide (i ∈ u)) ≠ !decide (i' ∈ u)) (by
          intro u hu
          by_cases h' : i' ∈ u
          · left; simp [hu, h']
          · right; simp [h', Ne.symm hii])
        have := h i
        simp only at *
        omega
      · intro f hf g hg
        simp only [mem_union', mem_insert', mem_image', Finset.mem_singleton, Finset.mem_univ,
          true_and, Finset.notMem_empty, false_and, exists_false, or_false] at hf hg
        obtain ⟨i, rfl⟩ := hf
        have hi := h i
        rcases hg with (rfl | rfl) | ⟨i', rfl⟩
        · have := pair_le w i (fun u => (!decide (i ∈ u)) ≠ false) (by
            intro u hu; left; simp [hu])
          simp only at *
          omega
        · have := pair_le w i (fun u => (!decide (i ∈ u)) ≠ true) (by
            intro u hu; right; simp)
          simp only at *
          omega
        · by_cases hii : i = i'
          · subst hii
            have := pair_le w i (fun u => (!decide (i ∈ u)) ≠ decide (i ∈ u)) (by
              intro u hu; left; simp [hu])
            simp only at *
            omega
          · have := pair_le w i (fun u => (!decide (i ∈ u)) ≠ decide (i' ∈ u)) (by
              intro u hu
              by_cases h' : i' ∈ u
              · right; simp [h']
              · left; simp [hu, h'])
            simp only at *
            omega

theorem valid_iff' (n D : ℕ) (w : Finset (Fin n) → ℕ) :
    validS n D w ↔ ∀ j : Fin n, D ≤ ∑ u ∈ Finset.univ.filter (fun u => j ∉ u),
      min (w u) (w (insert j u)) := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · constructor
    · intro _ j; exact Nat.zero_le _
    · intro _; unfold validS; intro lost h; omega
  · exact valid_iff n D hD w

theorem split_sum {n : ℕ} (j b : Fin n) (hjb : j ≠ b) (G : Finset (Fin n) → ℕ) :
    ∑ u ∈ Finset.univ.filter (fun u => j ∉ u), G u =
      ∑ u ∈ Finset.univ.filter (fun u => j ∉ u ∧ b ∉ u), G u +
      ∑ u ∈ Finset.univ.filter (fun u => j ∉ u ∧ b ∉ u), G (insert b u) := by
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun u => b ∉ u)]
  congr 1
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext u; simp
  · rw [← Finset.sum_image (f := G) (g := insert b)]
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, Finset.mem_image]
      constructor
      · rintro ⟨hj, hb⟩
        refine ⟨u.erase b, ⟨?_, Finset.notMem_erase b u⟩, Finset.insert_erase hb⟩
        intro h; exact hj (Finset.mem_of_mem_erase h)
      · rintro ⟨x, ⟨hj, _⟩, rfl⟩
        refine ⟨?_, Finset.mem_insert_self b x⟩
        rw [Finset.mem_insert]; push Not; exact ⟨hjb, hj⟩
    · intro x hx y hy h
      have hx : b ∉ x := (Finset.mem_filter.mp hx).2.2
      have hy : b ∉ y := (Finset.mem_filter.mp hy).2.2
      rw [← Finset.erase_insert hx, ← Finset.erase_insert hy]
      exact congrArg (fun z => Finset.erase z b) h

theorem flip_crit {n : ℕ} (b : Fin n) (K D : ℕ) (w : Finset (Fin n) → ℕ)
    (hw : ∀ u, b ∉ u → w u + w (insert b u) = K) :
    (∀ j : Fin n, D ≤ ∑ u ∈ Finset.univ.filter (fun u => j ∉ u), min (w u) (w (insert j u))) ↔
      D ≤ ∑ u ∈ Finset.univ.filter (fun u => b ∉ u), min (w u) (w (insert b u)) := by
  constructor
  · intro h; exact h b
  · intro h j
    by_cases hjb : j = b
    · subst hjb; exact h
    refine h.trans ?_
    rw [split_sum j b hjb, split_sum b j (Ne.symm hjb), ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    have hZ : Finset.univ.filter (fun u : Finset (Fin n) => b ∉ u ∧ j ∉ u) =
        Finset.univ.filter (fun u => j ∉ u ∧ b ∉ u) := by
      ext u; simp [and_comm]
    rw [hZ]
    apply Finset.sum_le_sum
    intro u hu
    obtain ⟨hj, hb⟩ := (Finset.mem_filter.mp hu).2
    have h1 := hw u hb
    have h2 := hw (insert j u) (by rw [Finset.mem_insert]; push Not; exact ⟨Ne.symm hjb, hb⟩)
    rw [show insert j (insert b u) = insert b (insert j u) from Finset.insert_comm _ _ _]
    omega

noncomputable def blockS (n : ℕ) (b : Fin n) (row : Fin (2^(n-1)) ≃ {x : Finset (Fin n) // b ∉ x})
    (s : Finset (Fin (2^(n-1)))) : Finset (Finset (Fin n)) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let lo := fun i : Fin (2^(n-1)) => (row i).val
  let hi := fun i : Fin (2^(n-1)) => insert b (lo i)
  s.image lo ∪ (Finset.univ \ s).image hi

noncomputable def realS (n v : ℕ) (e : Finset (Fin v)) : Finset (Fin (2^(n-1))) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  Finset.univ.filter (fun i : Fin (2^(n-1)) => ∃ u ∈ e, u.val = i.val)

noncomputable def guardS (n v : ℕ) : Finset (Fin (2^(n-1))) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  Finset.univ.filter (fun i : Fin (2^(n-1)) => v ≤ i.val)

noncomputable def typesS (n v : ℕ) (F : Finset (Finset (Fin v))) : Finset (Finset (Fin (2^(n-1)))) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  F.image (realS n v) ∪ {Finset.univ, guardS n v}

noncomputable def worksS (n v : ℕ) (b : Fin n) (row : Fin (2^(n-1)) ≃ {x : Finset (Fin n) // b ∉ x})
    (F : Finset (Finset (Fin v))) (K D : ℕ) : Prop :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  ∃ a : Finset (Fin (2^(n-1))) → Nat, (typesS n v F).sum a = K ∧
    validS n D (fun x => (typesS n v F).sum (fun s => if x ∈ blockS n b row s then a s else 0))

theorem insert_inj' {α : Type*} {i1 i2 : DecidableEq α} {b : α} {x y : Finset α}
    (hx : b ∉ x) (hy : b ∉ y)
    (h : @Insert.insert _ _ (@Finset.instInsert α i1) b x =
      @Insert.insert _ _ (@Finset.instInsert α i2) b y) : x = y := by
  ext z
  have := congrArg (z ∈ ·) h
  simp only [mem_insert', eq_iff_iff] at this
  by_cases hz : z = b
  · subst hz; simp [hx, hy]
  · simpa [hz] using this

section blk
variable {n : ℕ} {b : Fin n} {row : Fin (2^(n-1)) ≃ {x : Finset (Fin n) // b ∉ x}}

theorem lo_mem_block (i : Fin (2^(n-1))) (s : Finset (Fin (2^(n-1)))) :
    (row i).val ∈ blockS n b row s ↔ i ∈ s := by
  unfold blockS
  simp only [mem_union', mem_image', mem_sdiff', Finset.mem_univ, true_and]
  constructor
  · rintro (⟨i', hi', h⟩ | ⟨i', _, h⟩)
    · have : i' = i := row.injective (Subtype.ext h)
      rwa [← this]
    · exfalso
      have hb : b ∈ (row i).val := by rw [← h]; exact mem_insert'.mpr (Or.inl rfl)
      exact (row i).2 hb
  · intro h; exact Or.inl ⟨i, h, rfl⟩

theorem hi_mem_block (i : Fin (2^(n-1))) (s : Finset (Fin (2^(n-1)))) :
    insert b (row i).val ∈ blockS n b row s ↔ i ∉ s := by
  unfold blockS
  simp only [mem_union', mem_image', mem_sdiff', Finset.mem_univ, true_and]
  constructor
  · rintro (⟨i', _, h⟩ | ⟨i', hi', h⟩)
    · exfalso
      have hb : b ∈ (row i').val := by rw [h]; exact Finset.mem_insert_self _ _
      exact (row i').2 hb
    · have := insert_inj' (row i').2 (row i).2 h
      have : i' = i := row.injective (Subtype.ext this)
      rwa [← this]
  · intro h
    refine Or.inr ⟨i, h, ?_⟩
    ext z; simp only [mem_insert']

theorem sum_filter_b (G : Finset (Fin n) → ℕ) :
    ∑ u ∈ Finset.univ.filter (fun u => b ∉ u), G u = ∑ i, G (row i).val := by
  rw [Finset.sum_subtype (p := fun u => b ∉ u) _ (fun x => by simp)]
  exact (Equiv.sum_comp row (fun x => G x.val)).symm

theorem works_iff1 (v : ℕ) (F : Finset (Finset (Fin v))) (K D : ℕ) :
    worksS n v b row F K D ↔ ∃ a : Finset (Fin (2^(n-1))) → ℕ, (typesS n v F).sum a = K ∧
      D ≤ ∑ i, min (∑ s ∈ typesS n v F, if i ∈ s then a s else 0)
        (∑ s ∈ typesS n v F, if i ∉ s then a s else 0) := by
  unfold worksS
  apply exists_congr
  intro a
  apply and_congr_right
  intro hK
  rw [valid_iff']
  rw [flip_crit b K D]
  · rw [sum_filter_b (row := row)]
    apply iff_of_eq; congr 1
    apply Finset.sum_congr rfl; intro i _
    congr 1
    · apply Finset.sum_congr rfl; intro s _
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd ((lo_mem_block i s).mp h1) h2
      · exact absurd ((lo_mem_block i s).mpr h2) h1
      · rfl
    · apply Finset.sum_congr rfl; intro s _
      split_ifs with h1 h2 h2
      · exact absurd h2 ((hi_mem_block i s).mp h1)
      · rfl
      · rfl
      · exact absurd ((hi_mem_block i s).mpr h2) h1
  · intro u hu
    obtain ⟨i, hi⟩ := row.surjective ⟨u, hu⟩
    have hu' : u = (row i).val := by rw [hi]
    subst hu'
    rw [← hK, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    split_ifs with h1 h2 h2
    · exact absurd ((hi_mem_block i s).mp h2) (not_not.mpr ((lo_mem_block i s).mp h1))
    · simp
    · simp
    · exact absurd ((hi_mem_block i s).mpr (fun h => h1 ((lo_mem_block i s).mpr h))) h2

end blk

section reparam
variable {n v : ℕ}

theorem mem_realS {e : Finset (Fin v)} {i : Fin (2^(n-1))} :
    i ∈ realS n v e ↔ ∃ u ∈ e, u.val = i.val := by
  unfold realS
  simp only [mem_filter', Finset.mem_univ, true_and]

theorem mem_guardS {i : Fin (2^(n-1))} : i ∈ guardS n v ↔ v ≤ i.val := by
  unfold guardS
  simp only [mem_filter', Finset.mem_univ, true_and]

theorem realS_inj (hvP : v < 2^(n-1)) {e e' : Finset (Fin v)}
    (h : realS n v e = realS n v e') : e = e' := by
  ext u
  have := congrArg (fun s => (⟨u.val, by omega⟩ : Fin (2^(n-1))) ∈ s) h
  simp only [mem_realS, eq_iff_iff] at this
  constructor
  · intro hu
    obtain ⟨u', hu', h'⟩ := this.mp ⟨u, hu, rfl⟩
    have : u' = u := Fin.ext h'
    rwa [← this]
  · intro hu
    obtain ⟨u', hu', h'⟩ := this.mpr ⟨u, hu, rfl⟩
    have : u' = u := Fin.ext h'
    rwa [← this]

theorem not_mem_realS_v (hvP : v < 2^(n-1)) (e : Finset (Fin v)) :
    (⟨v, hvP⟩ : Fin (2^(n-1))) ∉ realS n v e := by
  rw [mem_realS]
  rintro ⟨u, _, h⟩
  have := u.isLt
  simp only at h
  omega

theorem realS_ne_univ (hvP : v < 2^(n-1)) (e : Finset (Fin v)) :
    realS n v e ≠ Finset.univ := by
  intro h
  exact not_mem_realS_v hvP e (h ▸ Finset.mem_univ _)

theorem realS_ne_guard (hvP : v < 2^(n-1)) (e : Finset (Fin v)) :
    realS n v e ≠ guardS n v := by
  intro h
  apply not_mem_realS_v hvP e
  rw [h, mem_guardS]

theorem univ_ne_guard (hv : 0 < v) (hvP : v < 2^(n-1)) :
    (Finset.univ : Finset (Fin (2^(n-1)))) ≠ guardS n v := by
  intro h
  have : (⟨0, by omega⟩ : Fin (2^(n-1))) ∈ guardS n v := h ▸ Finset.mem_univ _
  rw [mem_guardS] at this
  simp only at this
  omega

theorem typesS_eq (F : Finset (Finset (Fin v))) :
    typesS n v F = F.image (realS n v) ∪ {Finset.univ, guardS n v} := by
  ext s
  unfold typesS
  simp only [mem_union', mem_image', mem_insert', Finset.mem_singleton]

theorem sum_types (hv : 0 < v) (hvP : v < 2^(n-1)) (F : Finset (Finset (Fin v)))
    (g : Finset (Fin (2^(n-1))) → ℕ) :
    ∑ s ∈ typesS n v F, g s = ∑ e ∈ F, g (realS n v e) + (g Finset.univ + g (guardS n v)) := by
  rw [typesS_eq, Finset.sum_union, Finset.sum_image, Finset.sum_pair (univ_ne_guard hv hvP)]
  · intro x _ y _ h; exact realS_inj hvP h
  · rw [Finset.disjoint_left]
    intro s hs hs'
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hs
    rcases Finset.mem_insert.mp hs' with h | h
    · exact realS_ne_univ hvP e h
    · exact realS_ne_guard hvP e (Finset.mem_singleton.mp h)

theorem c_lo (hv : 0 < v) (hvP : v < 2^(n-1)) (F : Finset (Finset (Fin v)))
    (A : Finset (Fin (2^(n-1))) → ℕ) (i : Fin (2^(n-1))) (hi : i.val < v) :
    ∑ s ∈ typesS n v F, (if i ∈ s then A s else 0) =
      A Finset.univ + degM F (fun e => A (realS n v e)) ⟨i.val, hi⟩ := by
  rw [sum_types hv hvP]
  have h1 : i ∉ guardS n v := by rw [mem_guardS]; omega
  rw [if_pos (Finset.mem_univ _), if_neg h1]
  unfold degM
  have : ∀ e ∈ F, (if i ∈ realS n v e then A (realS n v e) else 0) =
      (if (⟨i.val, hi⟩ : Fin v) ∈ e then A (realS n v e) else 0) := by
    intro e _
    have hiff : i ∈ realS n v e ↔ (⟨i.val, hi⟩ : Fin v) ∈ e := by
      rw [mem_realS]
      constructor
      · rintro ⟨u, hu, h⟩
        have : u = ⟨i.val, hi⟩ := Fin.ext h
        rwa [← this]
      · intro h; exact ⟨_, h, rfl⟩
    by_cases h : (⟨i.val, hi⟩ : Fin v) ∈ e
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
  rw [Finset.sum_congr rfl this]
  beta_reduce
  omega

theorem c_hi (hv : 0 < v) (hvP : v < 2^(n-1)) (F : Finset (Finset (Fin v)))
    (A : Finset (Fin (2^(n-1))) → ℕ) (i : Fin (2^(n-1))) (hi : v ≤ i.val) :
    ∑ s ∈ typesS n v F, (if i ∈ s then A s else 0) = A Finset.univ + A (guardS n v) := by
  rw [sum_types hv hvP]
  have h1 : i ∈ guardS n v := by rw [mem_guardS]; omega
  rw [if_pos (Finset.mem_univ _), if_pos h1]
  have : ∑ e ∈ F, (if i ∈ realS n v e then A (realS n v e) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    rw [if_neg]
    rw [mem_realS]
    rintro ⟨u, _, h⟩
    have := u.isLt
    omega
  rw [this]
  omega

theorem c_compl (F : Finset (Finset (Fin v))) (A : Finset (Fin (2^(n-1))) → ℕ) (K : ℕ)
    (hK : (typesS n v F).sum A = K) (i : Fin (2^(n-1))) :
    ∑ s ∈ typesS n v F, (if i ∉ s then A s else 0) =
      K - ∑ s ∈ typesS n v F, (if i ∈ s then A s else 0) := by
  have : ∑ s ∈ typesS n v F, (if i ∈ s then A s else 0) +
      ∑ s ∈ typesS n v F, (if i ∉ s then A s else 0) = K := by
    rw [← hK, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : i ∈ s <;> simp [h]
  omega

theorem sum_split (hvP : v < 2^(n-1)) (f : Fin (2^(n-1)) → ℕ) (C : ℕ)
    (hC : ∀ i : Fin (2^(n-1)), v ≤ i.val → f i = C) :
    ∑ i, f i = ∑ u : Fin v, f ⟨u.val, by omega⟩ + (2^(n-1) - v) * C := by
  let G : ℕ → ℕ := fun j => if h : j < 2^(n-1) then f ⟨j, h⟩ else 0
  have e1 : ∑ i, f i = ∑ i : Fin (2^(n-1)), G i.val := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [G, dif_pos i.isLt]
  rw [e1, Fin.sum_univ_eq_sum_range G, ← Finset.sum_range_add_sum_Ico _ hvP.le,
    Finset.sum_range]
  congr 1
  · apply Finset.sum_congr rfl
    intro u _
    have : u.val < 2^(n-1) := by omega
    simp only [G, dif_pos this]
  · rw [Finset.sum_congr rfl (g := fun _ => C), Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    intro j hj
    rw [Finset.mem_Ico] at hj
    simp only [G, dif_pos hj.2]
    exact hC _ hj.1

theorem key_sum (hv : 0 < v) (hvP : v < 2^(n-1)) (F : Finset (Finset (Fin v)))
    (A : Finset (Fin (2^(n-1))) → ℕ) (K : ℕ) (hK : (typesS n v F).sum A = K) :
    ∑ i, min (∑ s ∈ typesS n v F, if i ∈ s then A s else 0)
        (∑ s ∈ typesS n v F, if i ∉ s then A s else 0) =
      ∑ u : Fin v, min (A Finset.univ + degM F (fun e => A (realS n v e)) u)
          (K - (A Finset.univ + degM F (fun e => A (realS n v e)) u)) +
        (2^(n-1) - v) * min (A Finset.univ + A (guardS n v))
          (K - (A Finset.univ + A (guardS n v))) := by
  rw [sum_split hvP _ (min (A Finset.univ + A (guardS n v))
          (K - (A Finset.univ + A (guardS n v))))]
  · congr 1
    apply Finset.sum_congr rfl
    intro u _
    rw [c_compl F A K hK, c_lo hv hvP F A _ u.isLt]
  · intro i hi
    rw [c_compl F A K hK, c_hi hv hvP F A i hi]

theorem total_types (hv : 0 < v) (hvP : v < 2^(n-1)) (F : Finset (Finset (Fin v)))
    (A : Finset (Fin (2^(n-1))) → ℕ) :
    (typesS n v F).sum A = A Finset.univ + A (guardS n v) + F.sum (fun e => A (realS n v e)) := by
  rw [sum_types hv hvP F A]; omega

end reparam

section arith
variable {v : ℕ} {F : Finset (Finset (Fin v))}

theorem degM_le_sum (m : Finset (Fin v) → ℕ) (u : Fin v) : degM F m u ≤ F.sum m := by
  unfold degM
  apply Finset.sum_le_sum
  intro e _
  split_ifs <;> omega

theorem row_id (c k : ℕ) (h : c ≤ 2 * k) : min c (2 * k - c) + ((c - k) + (k - c)) = k := by
  omega

theorem arith_row (hF : ∀ e ∈ F, e.card = 2) (a k : ℕ) (m : Finset (Fin v) → ℕ)
    (h : a + F.sum m ≤ 2 * k) :
    ∑ u, min (a + degM F m u) (2 * k - (a + degM F m u)) + 2 * F.sum m + v * ((a - k) + (k - a)) =
      v * k + 2 * valM F (k - a) m := by
  have hu : ∀ u, min (a + degM F m u) (2 * k - (a + degM F m u)) + degM F m u + ((a - k) + (k - a))
      = k + 2 * min (degM F m u) (k - a) := fun u => by
    have := degM_le_sum (F := F) m u
    omega
  have := Finset.sum_congr rfl (fun u (_ : u ∈ (Finset.univ : Finset (Fin v))) => hu u)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, ← Finset.mul_sum] at this
  rw [sum_degM hF] at this
  unfold valM
  have hj : v * ((a - k) + (k - a)) = v * (a - k) + v * (k - a) := mul_add _ _ _
  omega

end arith

theorem main_final (n v : ℕ) (b : Fin n) (hv : 0 < v) (hvP : v < 2^(n-1))
    (row : Fin (2^(n-1)) ≃ {x : Finset (Fin n) // b ∉ x})
    (F : Finset (Finset (Fin v))) (hF : ∀ e ∈ F, e.card = 2) (k D : ℕ) :
    worksS n v b row F (2*k) D ↔ ∃ a l t : ℕ, a+l+t = 2*k ∧ (0 < t → F.Nonempty) ∧
      D + (2^(n-1)-v)*((a+l-k)+(k-(a+l))) + 2*t + v*((a-k)+(k-a)) ≤
        k*2^(n-1) + 2*min (2*t) (min (t+nuS v F (k-a)) ((k-a)*(v-isoS v F ∅))) := by
  have hP : k * 2^(n-1) = v * k + (2^(n-1) - v) * k := by
    have : v + (2^(n-1) - v) = 2^(n-1) := by omega
    calc k * 2^(n-1) = k * (v + (2^(n-1) - v)) := by rw [this]
      _ = v * k + (2^(n-1) - v) * k := by ring
  rw [works_iff1]
  constructor
  · rintro ⟨A, hK, hD⟩
    rw [key_sum hv hvP F A _ hK] at hD
    rw [total_types hv hvP] at hK
    refine ⟨A Finset.univ, A (guardS n v), F.sum (fun e => A (realS n v e)), by omega, ?_, ?_⟩
    · intro ht
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.sum_empty] at ht
      omega
    · have h1 := arith_row hF (A Finset.univ) k (fun e => A (realS n v e)) (by omega)
      have h2 := row_id (A Finset.univ + A (guardS n v)) k (by omega)
      have h4 : (2^(n-1) - v) * min (A Finset.univ + A (guardS n v))
            (2 * k - (A Finset.univ + A (guardS n v))) +
          (2^(n-1) - v) * ((A Finset.univ + A (guardS n v) - k) +
            (k - (A Finset.univ + A (guardS n v)))) = (2^(n-1) - v) * k := by
        rw [← mul_add, h2]
      have hc := le_min (valM_le_two hF (k - A Finset.univ) (fun e => A (realS n v e)))
        (le_min (cover_upper hF (k - A Finset.univ) (fun e => A (realS n v e)))
          (valM_le_iso hF (k - A Finset.univ) (fun e => A (realS n v e))))
      omega
  · rintro ⟨a, l, t, hsum, hne, hD⟩
    obtain ⟨m, hm, hcov⟩ := cover_lower hF (k - a) t hne
    let A : Finset (Fin (2^(n-1))) → ℕ := fun s =>
      if s = Finset.univ then a else if s = guardS n v then l else
        ∑ e ∈ F, if realS n v e = s then m e else 0
    have hAu : A Finset.univ = a := if_pos rfl
    have hAg : A (guardS n v) = l := by
      simp only [A, (univ_ne_guard hv hvP).symm, ↓reduceIte]
    have hAe : ∀ e ∈ F, A (realS n v e) = m e := by
      intro e he
      simp only [A, realS_ne_univ hvP e, realS_ne_guard hvP e, ↓reduceIte]
      rw [Finset.sum_congr rfl (g := fun e' => if e' = e then m e' else 0), Finset.sum_ite_eq' F e m,
        if_pos he]
      intro e' _
      by_cases h : e' = e
      · subst h; simp
      · rw [if_neg (fun h' => h (realS_inj hvP h')), if_neg h]
    have hdeg : ∀ u, degM F (fun e => A (realS n v e)) u = degM F m u := fun u =>
      Finset.sum_congr rfl (fun e he => by simp only [hAe e he])
    have hFs : F.sum (fun e => A (realS n v e)) = t := by
      rw [← hm]; exact Finset.sum_congr rfl (fun e he => hAe e he)
    have hK : (typesS n v F).sum A = 2 * k := by
      rw [total_types hv hvP, hAu, hAg, hFs]; omega
    refine ⟨A, hK, ?_⟩
    rw [key_sum hv hvP F A _ hK, hAu, hAg]
    simp only [hdeg]
    have h1 := arith_row hF a k m (by omega)
    have h2 := row_id (a + l) k (by omega)
    have h4 : (2^(n-1) - v) * min (a + l) (2 * k - (a + l)) +
        (2^(n-1) - v) * ((a + l - k) + (k - (a + l))) = (2^(n-1) - v) * k := by
      rw [← mul_add, h2]
    omega
end PEqualNP.Outside.L_meta_89562_aux

namespace PEqualNP.Outside.L_meta_89562_aux
section cnd
variable {v : ℕ} {F : Finset (Finset (Fin v))}

def condJ (v : ℕ) (F : Finset (Finset (Fin v))) (j : ℕ) : Prop :=
  ∀ S : Finset (Fin v), j * isoS v F S + (j % 2) * oddS v F S ≤ j * S.card

theorem defect_zero_iff (j : ℕ) : defectS v F j = 0 ↔ condJ v F j := by
  unfold defectS condJ
  rw [← Nat.le_zero, Finset.sup_le_iff]
  simp only [Finset.mem_univ, true_implies, Nat.le_zero, Nat.sub_eq_zero_iff_le]

theorem cond_zero : condJ v F 0 := by
  intro S; simp

theorem cond_of_perfect (hF : ∀ e ∈ F, e.card = 2) (j : ℕ) (m : Finset (Fin v) → ℕ)
    (hdeg : ∀ u, degM F m u = j) : condJ v F j := by
  intro S
  have hw := weak_main hF j m S
  have hval : valM F j m = j * v := by
    unfold valM
    simp only [hdeg, min_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have hsum := sum_degM hF m
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  rw [hval] at hw
  have hc : v * j = j * v := Nat.mul_comm _ _
  omega

theorem iso_empty_of_cond {j : ℕ} (hj : 0 < j) (h : condJ v F j) : isoS v F ∅ = 0 := by
  have h0 := h ∅
  simp only [Finset.card_empty, mul_zero] at h0
  have h1 : j * isoS v F ∅ = 0 := by omega
  rcases Nat.mul_eq_zero.mp h1 with h2 | h2
  · omega
  · exact h2

theorem iso_empty_of_F_empty (hF0 : F = ∅) : isoS v F ∅ = v := by
  classical
  rw [isoS_eq, Finset.filter_true_of_mem, Finset.card_univ, Fintype.card_fin]
  intro x _
  refine ⟨Finset.notMem_empty x, ?_⟩
  rintro y ⟨_, _, _, e, he, _⟩
  rw [hF0] at he; exact Finset.notMem_empty e he

end cnd

theorem full_iff (n v : ℕ) (b : Fin n) (hv : 0 < v) (hvP : v < 2^(n-1))
    (row : Fin (2^(n-1)) ≃ {x : Finset (Fin n) // b ∉ x})
    (F : Finset (Finset (Fin v))) (hF : ∀ e ∈ F, e.card = 2) (hve : v % 2 = 0) (j : ℕ) :
    worksS n v b row F (v*j) (v/2*j*2^(n-1)) ↔ condJ v F j := by
  have hk : v * j = 2 * (v/2*j) := by
    have h2 : v = 2 * (v/2) := by omega
    conv_lhs => rw [h2]
    ring
  rw [hk, main_final n v b hv hvP row F hF (v/2*j) (v/2*j*2^(n-1)), ← defect_zero_iff]
  have hk2 : v * j = 2 * (v/2*j) := hk
  generalize v/2*j = k at hk2 ⊢
  generalize 2^(n-1) = P at hvP ⊢
  constructor
  · rintro ⟨a, l, t, hs, hne, hD⟩
    have c1 := min_le_left (2*t) (min (t + nuS v F (k-a)) ((k-a)*(v-isoS v F ∅)))
    have c2 := (min_le_right (2*t) (min (t + nuS v F (k-a)) ((k-a)*(v-isoS v F ∅)))).trans
      (min_le_left (t + nuS v F (k-a)) ((k-a)*(v-isoS v F ∅)))
    have c3 := (min_le_right (2*t) (min (t + nuS v F (k-a)) ((k-a)*(v-isoS v F ∅)))).trans
      (min_le_right (t + nuS v F (k-a)) ((k-a)*(v-isoS v F ∅)))
    have c3' : (k-a)*(v-isoS v F ∅) ≤ (k-a)*v := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    set c := min (2*t) (min (t + nuS v F (k-a)) ((k-a)*(v-isoS v F ∅))) with hc
    have g1 : (a+l-k)+(k-(a+l)) ≤ (P-v)*((a+l-k)+(k-(a+l))) := Nat.le_mul_of_pos_left _ (by omega)
    have g2 : (a-k)+(k-a) ≤ v*((a-k)+(k-a)) := Nat.le_mul_of_pos_left _ hv
    have hak : a ≤ k := by
      by_contra hak
      have h0 : k - a = 0 := by omega
      rw [h0, zero_mul] at c3
      omega
    have hG2e : (a-k)+(k-a) = k - a := by omega
    rw [hG2e] at hD
    have hcomm : v*(k-a) = (k-a)*v := Nat.mul_comm _ _
    have h2t : 2*t = (k-a)*v := by omega
    have hX : (P-v)*((a+l-k)+(k-(a+l))) = 0 := by omega
    have hG1z : (a+l-k)+(k-(a+l)) = 0 := by omega
    have ht : t = k := by omega
    have hd : k - a = j := by
      have : (k-a)*v = j*v := by rw [Nat.mul_comm j v]; omega
      exact Nat.eq_of_mul_eq_mul_right hv this
    rw [hd] at c2
    unfold nuS at c2
    by_cases hj0 : j = 0
    · subst hj0; exact (defect_zero_iff 0).mpr cond_zero
    · have hjv : v ≤ j * v := Nat.le_mul_of_pos_left _ (by omega)
      have hjv2 : j * v = v * j := Nat.mul_comm _ _
      omega
  · intro hdef
    by_cases hj0 : j = 0
    · subst hj0
      have hk0 : k = 0 := by simp at hk2; omega
      subst hk0
      refine ⟨0, 0, 0, by omega, by intro h; omega, ?_⟩
      simp
    · have hiso : isoS v F ∅ = 0 := iso_empty_of_cond (by omega) ((defect_zero_iff j).mp hdef)
      have h2v : 2 * j ≤ v * j := Nat.mul_le_mul_right j (by omega)
      have hjk : j ≤ k := by omega
      refine ⟨k - j, j, k, by omega, ?_, ?_⟩
      · intro _
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        have := iso_empty_of_F_empty hne
        omega
      · have e1 : k - j + j - k = 0 := by omega
        have e2 : k - (k - j + j) = 0 := by omega
        have e3 : k - j - k = 0 := by omega
        have e4 : k - (k - j) = j := by omega
        rw [e1, e2, e3, e4]
        unfold nuS
        rw [hdef, hiso]
        have e5 : j * v = 2 * k := by rw [Nat.mul_comm]; exact hk2
        simp only [Nat.sub_zero, add_zero, mul_zero, zero_add]
        rw [e5]
        have e6 : k + 2 * k / 2 = 2 * k := by omega
        rw [e6, min_self, min_self]
        omega

section count
variable {v : ℕ} {F : Finset (Finset (Fin v))}

theorem comp_nonempty {S T : Finset (Fin v)} (hT : T ∈ compsS v F S) : 0 < T.card := by
  obtain ⟨x, hx, h⟩ := mem_compsS.mp hT
  exact Finset.card_pos.mpr ⟨x, (h x).mpr ⟨hx, Relation.ReflTransGen.refl⟩⟩

noncomputable def badS (v : ℕ) (F : Finset (Finset (Fin v))) (S : Finset (Fin v)) : ℕ :=
  ∑ T ∈ compsS v F S, if T.card ≠ 1 ∧ T.card ≠ 3 then 1 else 0

theorem isoS_sum (S : Finset (Fin v)) :
    isoS v F S = ∑ T ∈ compsS v F S, if T.card = 1 then 1 else 0 := by
  unfold isoS
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro T _
  by_cases h : T.card = 1 <;> simp [h]

theorem oddS_sum (S : Finset (Fin v)) :
    oddS v F S = ∑ T ∈ compsS v F S, if 3 ≤ T.card ∧ T.card % 2 = 1 then 1 else 0 := by
  unfold oddS
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro T _
  by_cases h : 3 ≤ T.card ∧ T.card % 2 = 1 <;> simp [h]

theorem count_le (S : Finset (Fin v)) :
    S.card + isoS v F S + 3 * oddS v F S + badS v F S ≤ v ∧
    (S.card + isoS v F S + oddS v F S) % 2 = v % 2 := by
  have hsum := sum_comps (F := F) (S := S) (fun _ => 1)
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum
  have hcard : (Finset.univ \ S).card = v - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
  have hSv : S.card ≤ v := by simpa using Finset.card_le_univ S
  rw [isoS_sum, oddS_sum]
  unfold badS
  have hpt : ∀ T ∈ compsS v F S, (if T.card = 1 then 1 else 0) +
      3 * (if 3 ≤ T.card ∧ T.card % 2 = 1 then 1 else 0) +
      (if T.card ≠ 1 ∧ T.card ≠ 3 then 1 else 0) ≤ T.card := by
    intro T hT
    have := comp_nonempty hT
    split_ifs <;> omega
  have hpar : ∀ T ∈ compsS v F S, T.card % 2 = ((if T.card = 1 then 1 else 0) +
      (if 3 ≤ T.card ∧ T.card % 2 = 1 then 1 else 0)) % 2 := by
    intro T hT; have := comp_nonempty hT; split_ifs <;> omega
  constructor
  · have := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at this
    omega
  · have h1 : (∑ T ∈ compsS v F S, T.card) % 2 = (∑ T ∈ compsS v F S,
        ((if T.card = 1 then 1 else 0) + (if 3 ≤ T.card ∧ T.card % 2 = 1 then 1 else 0))) % 2 := by
      rw [Finset.sum_nat_mod, Finset.sum_congr rfl hpar, ← Finset.sum_nat_mod]
    rw [Finset.sum_add_distrib] at h1
    omega

theorem part1 (hve : v % 2 = 0) {h j : ℕ} (hh : h % 2 = 1) (hlt : v < 3*h+7) (hj : j % 2 = 1)
    (hc : condJ v F j) : condJ v F h := by
  intro S
  have h1 := hc S
  obtain ⟨c1, c2⟩ := count_le (F := F) S
  rw [hj, one_mul] at h1
  rw [hh, one_mul]
  have hjpos : 0 < j := by omega
  have his : isoS v F S ≤ S.card := by
    by_contra hc'
    have : j * S.card < j * isoS v F S := Nat.mul_lt_mul_of_pos_left (by omega) hjpos
    omega
  have hjs : j * S.card = j * isoS v F S + j * (S.card - isoS v F S) := by
    rw [← Nat.mul_add, Nat.add_sub_cancel' his]
  have hhs : h * S.card = h * isoS v F S + h * (S.card - isoS v F S) := by
    rw [← Nat.mul_add, Nat.add_sub_cancel' his]
  by_cases hd : S.card - isoS v F S = 0
  · rw [hd, mul_zero] at hjs hhs; omega
  · have hge : h ≤ h * (S.card - isoS v F S) := Nat.le_mul_of_pos_right h (by omega)
    have hpar : (h * (S.card - isoS v F S)) % 2 = (S.card - isoS v F S) % 2 := by
      rw [Nat.mul_mod, hh, one_mul, Nat.mod_mod]
    by_contra hcon
    omega

end count

section hub
variable {v : ℕ} {F : Finset (Finset (Fin v))}

def addF (m1 m2 : Finset (Fin v) → ℕ) : Finset (Fin v) → ℕ := fun e => m1 e + m2 e

def pcF {β : Type*} (B : Finset β) (g : β → Finset (Fin v)) (c : β → ℕ) : Finset (Fin v) → ℕ :=
  fun e => ∑ b ∈ B, if e = g b then c b else 0

theorem degM_addF (m1 m2 : Finset (Fin v) → ℕ) (u : Fin v) :
    degM F (addF m1 m2) u = degM F m1 u + degM F m2 u := by
  unfold degM addF
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> simp

theorem degM_pcF {β : Type*} (B : Finset β) (g : β → Finset (Fin v)) (c : β → ℕ)
    (hg : ∀ b ∈ B, g b ∈ F) (u : Fin v) :
    degM F (pcF B g c) u = ∑ b ∈ B, if u ∈ g b then c b else 0 := by
  unfold degM pcF
  have step : ∀ e ∈ F, (if u ∈ e then ∑ b ∈ B, (if e = g b then c b else 0) else 0) =
      ∑ b ∈ B, (if g b = e then (if u ∈ g b then c b else 0) else 0) := by
    intro e _
    split_ifs with hu
    · apply Finset.sum_congr rfl; intro b _
      by_cases hb : e = g b
      · subst hb; simp [hu]
      · simp [hb, Ne.symm hb]
    · symm; apply Finset.sum_eq_zero; intro b _
      by_cases hb : g b = e
      · subst hb; simp [hu]
      · simp [hb]
  rw [Finset.sum_congr rfl step, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  simp only [Finset.sum_ite_eq, hg b hb, if_true]

theorem hub_perfect (hF : ∀ e ∈ F, e.card = 2) {ι κ : Type*} (z : Fin v)
    (I : Finset ι) (px py pw : ι → Fin v) (J : Finset κ) (pa pb : κ → Fin v)
    (hIF : ∀ i ∈ I, ({z, px i} : Finset (Fin v)) ∈ F ∧ ({px i, py i} : Finset (Fin v)) ∈ F ∧
      ({px i, pw i} : Finset (Fin v)) ∈ F ∧ ({py i, pw i} : Finset (Fin v)) ∈ F)
    (hJF : ∀ q ∈ J, ({pa q, pb q} : Finset (Fin v)) ∈ F)
    (hdist : ∀ i ∈ I, px i ≠ py i ∧ px i ≠ pw i ∧ py i ≠ pw i)
    (hzI : ∀ i ∈ I, z ≠ px i ∧ z ≠ py i ∧ z ≠ pw i)
    (hzJ : ∀ q ∈ J, z ≠ pa q ∧ z ≠ pb q)
    (hII : ∀ i ∈ I, ∀ i' ∈ I, ∀ u, u ∈ ({px i, py i, pw i} : Finset (Fin v)) →
      u ∈ ({px i', py i', pw i'} : Finset (Fin v)) → i = i')
    (hJJ : ∀ q ∈ J, ∀ q' ∈ J, ∀ u, u ∈ ({pa q, pb q} : Finset (Fin v)) →
      u ∈ ({pa q', pb q'} : Finset (Fin v)) → q = q')
    (hIJ : ∀ i ∈ I, ∀ q ∈ J, ∀ u, u ∈ ({px i, py i, pw i} : Finset (Fin v)) →
      u ∉ ({pa q, pb q} : Finset (Fin v)))
    (cover : ∀ u, u = z ∨ (∃ i ∈ I, u ∈ ({px i, py i, pw i} : Finset (Fin v))) ∨
      (∃ q ∈ J, u ∈ ({pa q, pb q} : Finset (Fin v))))
    (i0 : ι) (hi0 : i0 ∈ I) (M : ℕ) (hM : I.card = 2 * M + 1) (s r : ℕ) :
    ∃ m : Finset (Fin v) → ℕ, ∀ u, degM F m u = s * (2 * M + 1) + 2 * r := by
  classical
  let c0 : ι → ℕ := fun i => s + (if i = i0 then 2 * r else 0)
  let c1 : ι → ℕ := fun i => s * M + (if i = i0 then 0 else r)
  let c3 : ι → ℕ := fun i => s * (M + 1) + (if i = i0 then 2 * r else r)
  let cp : ℕ := s * (2 * M + 1) + 2 * r
  refine ⟨addF (addF (addF (addF (pcF I (fun i => {z, px i}) c0) (pcF I (fun i => {px i, py i}) c1))
    (pcF I (fun i => {px i, pw i}) c1)) (pcF I (fun i => {py i, pw i}) c3))
    (pcF J (fun q => {pa q, pb q}) (fun _ => cp)), fun u => ?_⟩
  rw [degM_addF, degM_addF, degM_addF, degM_addF,
    degM_pcF I (fun i => {z, px i}) c0 (fun i hi => (hIF i hi).1),
    degM_pcF I (fun i => {px i, py i}) c1 (fun i hi => (hIF i hi).2.1),
    degM_pcF I (fun i => {px i, pw i}) c1 (fun i hi => (hIF i hi).2.2.1),
    degM_pcF I (fun i => {py i, pw i}) c3 (fun i hi => (hIF i hi).2.2.2),
    degM_pcF J (fun q => {pa q, pb q}) (fun _ => cp) hJF]
  rcases cover u with rfl | ⟨i1, hi1, hu⟩ | ⟨q1, hq1, hu⟩
  ·
    have e0 : (∑ i ∈ I, if u ∈ ({u, px i} : Finset (Fin v)) then c0 i else 0) = s * (2 * M + 1) + 2 * r := by
      rw [Finset.sum_congr rfl (fun i _ => if_pos (Finset.mem_insert_self u {px i}))]
      simp only [c0, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_ite_eq', if_pos hi0, hM]
      ring
    have e1 : ∀ (g : ι → Finset (Fin v)) (c : ι → ℕ), (∀ i ∈ I, u ∉ g i) →
        (∑ i ∈ I, if u ∈ g i then c i else 0) = 0 := by
      intro g c hg
      exact Finset.sum_eq_zero (fun i hi => if_neg (hg i hi))
    rw [e0, e1 _ _ (fun i hi => by have := hzI i hi; simp [this.1, this.2.1]),
      e1 _ _ (fun i hi => by have := hzI i hi; simp [this.1, this.2.2]),
      e1 _ _ (fun i hi => by have := hzI i hi; simp [this.2.1, this.2.2]),
      Finset.sum_eq_zero (fun q hq => if_neg (by have := hzJ q hq; simp [this.1, this.2]))]
    ring
  ·
    have hz : u ≠ z := by
      intro huz; subst huz
      have := hzI i1 hi1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with h | h | h
      · exact this.1 h
      · exact this.2.1 h
      · exact this.2.2 h
    have hother : ∀ i ∈ I, i ≠ i1 → u ∉ ({px i, py i, pw i} : Finset (Fin v)) :=
      fun i hi hne hmem => hne (hII i hi i1 hi1 u hmem hu)
    have single : ∀ (g : ι → Finset (Fin v)) (c : ι → ℕ),
        (∀ i, g i ⊆ insert z ({px i, py i, pw i} : Finset (Fin v))) →
        (∑ i ∈ I, if u ∈ g i then c i else 0) = if u ∈ g i1 then c i1 else 0 := by
      intro g c hg
      apply Finset.sum_eq_single_of_mem i1 hi1
      intro i hi hne
      rw [if_neg]
      intro hmem
      have := hg i hmem
      rw [Finset.mem_insert] at this
      rcases this with h | h
      · exact hz h
      · exact hother i hi hne h
    rw [single (fun i => {z, px i}) c0 (fun i => by intro x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto),
      single (fun i => {px i, py i}) c1 (fun i => by intro x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto),
      single (fun i => {px i, pw i}) c1 (fun i => by intro x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto),
      single (fun i => {py i, pw i}) c3 (fun i => by intro x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto),
      Finset.sum_eq_zero (fun q hq => if_neg (hIJ i1 hi1 q hq u hu))]
    obtain ⟨d1, d2, d3⟩ := hdist i1 hi1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, if_true, d1, d2, hz,
        or_self, if_false, c0, c1]
      split_ifs <;> ring
    · simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, if_true, Ne.symm d1, d3, hz,
        or_self, if_false, c1, c3, add_zero, zero_add]
      split_ifs <;> ring
    · simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, if_true, Ne.symm d2,
        Ne.symm d3, hz, or_self, if_false, c1, c3, add_zero, zero_add]
      split_ifs <;> ring
  ·
    have hz : u ≠ z := by
      intro huz; subst huz
      have := hzJ q1 hq1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with h | h
      · exact this.1 h
      · exact this.2 h
    have e1 : ∀ (g : ι → Finset (Fin v)) (c : ι → ℕ),
        (∀ i, g i ⊆ insert z ({px i, py i, pw i} : Finset (Fin v))) →
        (∑ i ∈ I, if u ∈ g i then c i else 0) = 0 := by
      intro g c hg
      apply Finset.sum_eq_zero
      intro i hi
      rw [if_neg]
      intro hmem
      have := hg i hmem
      rw [Finset.mem_insert] at this
      rcases this with h | h
      · exact hz h
      · exact hIJ i hi q1 hq1 u h hu
    rw [e1 (fun i => {z, px i}) c0 (fun i => by intro x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto),
      e1 (fun i => {px i, py i}) c1 (fun i => by intro x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto),
      e1 (fun i => {px i, pw i}) c1 (fun i => by intro x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto),
      e1 (fun i => {py i, pw i}) c3 (fun i => by intro x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)]
    rw [Finset.sum_eq_single_of_mem q1 hq1 (fun q hq hne => if_neg (fun hmem => hne (hJJ q hq q1 hq1 u hmem hu))),
      if_pos hu]
    simp [cp]

theorem comp_of_closed {S s : Finset (Fin v)} {x : Fin v} (hx : x ∈ s)
    (hreach : ∀ y ∈ s, y ∉ S ∧ Relation.ReflTransGen (adjS v F S) x y)
    (hclosed : ∀ w ∈ s, ∀ y, adjS v F S w y → y ∈ s) : s ∈ compsS v F S := by
  rw [mem_compsS]
  refine ⟨x, (hreach x hx).1, fun y => ⟨fun hy => hreach y hy, ?_⟩⟩
  rintro ⟨-, hxy⟩
  induction hxy with
  | refl => exact hx
  | tail _ hab ih => exact hclosed _ ih _ hab

theorem comp_closed {S T : Finset (Fin v)} (hT : T ∈ compsS v F S) {w y : Fin v} (hw : w ∈ T)
    (hadj : adjS v F S w y) : y ∈ T := by
  rw [eq_clsS hT hw, mem_clsS]
  exact ⟨hadj.2.1, Relation.ReflTransGen.single hadj⟩

theorem lift_reach {S S' T : Finset (Fin v)} (hT : T ∈ compsS v F S) (hdisj : ∀ w ∈ T, w ∉ S')
    {x y : Fin v} (hx : x ∈ T) (hxy : Relation.ReflTransGen (adjS v F S) x y) :
    Relation.ReflTransGen (adjS v F S') x y ∧ y ∈ T := by
  induction hxy with
  | refl => exact ⟨Relation.ReflTransGen.refl, hx⟩
  | tail _ hab ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hb := comp_closed hT ih2 hab
    exact ⟨ih1.tail ⟨hdisj _ ih2, hdisj _ hb, hab.2.2⟩, hb⟩

theorem reach_mono {S S' : Finset (Fin v)} (hsub : S' ⊆ S) {x y : Fin v}
    (h : Relation.ReflTransGen (adjS v F S) x y) : Relation.ReflTransGen (adjS v F S') x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact ih.tail ⟨fun h => hab.1 (hsub h), fun h => hab.2.1 (hsub h), hab.2.2⟩

theorem comp_restrict {S S' T : Finset (Fin v)} (hT : T ∈ compsS v F S) (hsub : S ⊆ S')
    (hdisj : ∀ w ∈ T, w ∉ S') : T ∈ compsS v F S' := by
  obtain ⟨x, hx⟩ : T.Nonempty := Finset.card_pos.mp (comp_nonempty hT)
  apply comp_of_closed hx
  · intro y hy
    refine ⟨hdisj y hy, ?_⟩
    have hy' : y ∈ clsS v F S x := by rw [← eq_clsS hT hx]; exact hy
    rw [mem_clsS] at hy'
    exact (lift_reach hT hdisj hx hy'.2).1
  · intro w hw y hadj
    exact comp_closed hT hw ⟨fun h => hadj.1 (hsub h), fun h => hadj.2.1 (hsub h), hadj.2.2⟩

theorem odd_ge_of_sub {S : Finset (Fin v)} (A : Finset (Finset (Fin v)))
    (hA : ∀ T ∈ A, T ∈ compsS v F S ∧ T.card = 3) : A.card ≤ oddS v F S := by
  rw [oddS_sum, ← Finset.card_filter]
  apply Finset.card_le_card
  intro T hT
  rw [Finset.mem_filter]
  obtain ⟨h1, h2⟩ := hA T hT
  exact ⟨h1, by rw [h2], by rw [h2]⟩

theorem hub_comps {ι : Type*} (z : Fin v) (I : Finset ι) (px py pw : ι → Fin v)
    (hIF : ∀ i ∈ I, ({px i, py i} : Finset (Fin v)) ∈ F ∧ ({px i, pw i} : Finset (Fin v)) ∈ F)
    (hdist : ∀ i ∈ I, px i ≠ py i ∧ px i ≠ pw i ∧ py i ≠ pw i)
    (hzI : ∀ i ∈ I, z ≠ px i ∧ z ≠ py i ∧ z ≠ pw i)
    (hII : ∀ i ∈ I, ∀ i' ∈ I, ∀ u, u ∈ ({px i, py i, pw i} : Finset (Fin v)) →
      u ∈ ({px i', py i', pw i'} : Finset (Fin v)) → i = i')
    (hclosed : ∀ i ∈ I, ∀ e ∈ F, ∀ w ∈ e, ∀ y ∈ e, w ∈ ({px i, py i, pw i} : Finset (Fin v)) →
      y ≠ z → y ∈ ({px i, py i, pw i} : Finset (Fin v))) :
    I.card ≤ oddS v F {z} := by
  have hmem : ∀ i ∈ I, ({px i, py i, pw i} : Finset (Fin v)) ∈ compsS v F {z} := by
    intro i hi
    obtain ⟨d1, d2, d3⟩ := hdist i hi
    obtain ⟨z1, z2, z3⟩ := hzI i hi
    have hpx : px i ∉ ({z} : Finset (Fin v)) := by simp [Ne.symm z1]
    apply comp_of_closed (x := px i) (by simp)
    · intro y hy
      have hyz : y ∉ ({z} : Finset (Fin v)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢
        rcases hy with rfl | rfl | rfl
        · exact Ne.symm z1
        · exact Ne.symm z2
        · exact Ne.symm z3
      refine ⟨hyz, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single ⟨hpx, hyz, d1, _, (hIF i hi).1, by simp, by simp⟩
      · exact Relation.ReflTransGen.single ⟨hpx, hyz, d2, _, (hIF i hi).2, by simp, by simp⟩
    · intro w hw y hadj
      obtain ⟨_, hy, _, e, he, hwe, hye⟩ := hadj
      exact hclosed i hi e he w hwe y hye hw (by simpa using hy)
  have hcard : ∀ i ∈ I, ({px i, py i, pw i} : Finset (Fin v)).card = 3 := by
    intro i hi
    obtain ⟨d1, d2, d3⟩ := hdist i hi
    rw [Finset.card_insert_of_notMem (by simp [d1, d2]), Finset.card_pair d3]
  have hinj : Set.InjOn (fun i => ({px i, py i, pw i} : Finset (Fin v))) I := by
    intro i hi i' hi' heq
    have hmem' : px i ∈ ({px i', py i', pw i'} : Finset (Fin v)) := by
      have : px i ∈ ({px i, py i, pw i} : Finset (Fin v)) := by simp
      simp only at heq
      rwa [heq] at this
    exact hII i hi i' hi' (px i) (by simp) hmem'
  calc I.card = (I.image (fun i => ({px i, py i, pw i} : Finset (Fin v)))).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ oddS v F {z} := by
      apply odd_ge_of_sub
      intro T hT
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hT
      exact ⟨hmem i hi, hcard i hi⟩

end hub

section part3
variable {v : ℕ} {F : Finset (Finset (Fin v))}

theorem part3_fwd (hF : ∀ e ∈ F, e.card = 2) {h j : ℕ} (hv3 : v = 3*h+7) (hh : h % 2 = 1)
    (hj : j % 2 = 1) (hcj : condJ v F j) (hnot : ¬ condJ v F h) :
    ∃ (z : Fin v) (T : Finset (Finset (Fin v))), T.card = h+2 ∧
      (∀ x : Fin v, x ≠ z → ∃! s, s ∈ T ∧ x ∈ s) ∧
      (∀ s ∈ T, s.card = 3 ∧ z ∉ s ∧ (∃ x ∈ s, ({z,x} : Finset (Fin v)) ∈ F) ∧
        ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ({x,y} : Finset (Fin v)) ∈ F) ∧
      ∀ e ∈ F, z ∈ e ∨ ∃ s ∈ T, e ⊆ s := by
  simp only [condJ, not_forall, not_le] at hnot
  obtain ⟨S, hS⟩ := hnot
  rw [hh, one_mul] at hS
  have h1 := hcj S
  rw [hj, one_mul] at h1
  obtain ⟨c1, c2⟩ := count_le (F := F) S
  have hjpos : 0 < j := by omega
  have his : isoS v F S ≤ S.card := by
    by_contra hc'
    have : j * S.card < j * isoS v F S := Nat.mul_lt_mul_of_pos_left (by omega) hjpos
    omega
  have hjs : j * S.card = j * isoS v F S + j * (S.card - isoS v F S) := by
    rw [← Nat.mul_add, Nat.add_sub_cancel' his]
  have hhs : h * S.card = h * isoS v F S + h * (S.card - isoS v F S) := by
    rw [← Nat.mul_add, Nat.add_sub_cancel' his]
  have hd0 : S.card - isoS v F S ≠ 0 := by
    intro hd; rw [hd, mul_zero] at hjs hhs; omega
  have hge : h ≤ h * (S.card - isoS v F S) := Nat.le_mul_of_pos_right h (by omega)
  have hpar : (h * (S.card - isoS v F S)) % 2 = (S.card - isoS v F S) % 2 := by
    rw [Nat.mul_mod, hh, one_mul, Nat.mod_mod]
  have hS1 : S.card = 1 := by omega
  have hiso0 : isoS v F S = 0 := by omega
  have hodd : oddS v F S = h + 2 := by omega
  have hbad : badS v F S = 0 := by omega
  obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp hS1
  have hall3 : ∀ T ∈ compsS v F {z}, T.card = 3 := by
    intro T hT
    have hb := (Finset.sum_eq_zero_iff.mp hbad) T hT
    have hi : (if T.card = 1 then 1 else 0) = 0 := by
      rw [isoS_sum] at hiso0
      exact (Finset.sum_eq_zero_iff.mp hiso0) T hT
    by_contra hne
    by_cases h1 : T.card = 1
    · rw [if_pos h1] at hi; exact absurd hi one_ne_zero
    · rw [if_pos ⟨h1, hne⟩] at hb; exact absurd hb one_ne_zero
  have hTcard : (compsS v F {z}).card = h + 2 := by
    rw [oddS_sum] at hodd
    rw [← hodd, Finset.card_eq_sum_ones]
    apply Finset.sum_congr rfl
    intro T hT
    rw [if_pos (by rw [hall3 T hT]; norm_num)]
  have hzT : ∀ s ∈ compsS v F {z}, z ∉ s := fun s hs hz => by
    have := mem_comps_alive hs hz; simp at this
  refine ⟨z, compsS v F {z}, hTcard, ?_, ?_, ?_⟩
  · intro x hx
    have hxS : x ∉ ({z} : Finset (Fin v)) := by simpa using hx
    refine ⟨clsS v F {z} x, ⟨clsS_mem hxS, self_mem_clsS hxS⟩, ?_⟩
    rintro s ⟨hs, hxs⟩
    exact eq_clsS hs hxs
  · intro s hs
    refine ⟨hall3 s hs, hzT s hs, ?_, ?_⟩
    · by_contra hno
      push Not at hno
      obtain ⟨x0, hx0⟩ : s.Nonempty := Finset.card_pos.mp (by rw [hall3 s hs]; norm_num)
      have hs0 : s ∈ compsS v F ∅ := by
        apply comp_of_closed hx0
        · intro y hy
          refine ⟨Finset.notMem_empty y, ?_⟩
          have hy' : y ∈ clsS v F {z} x0 := by rw [← eq_clsS hs hx0]; exact hy
          rw [mem_clsS] at hy'
          exact reach_mono (Finset.empty_subset _) hy'.2
        · intro w hw y hadj
          obtain ⟨_, _, hwy, e, he, hwe, hye⟩ := hadj
          have hwz : w ≠ z := fun h => hzT s hs (h ▸ hw)
          by_cases hyz : y = z
          · subst hyz
            exact absurd (by rw [pair_eq_of_card (hF e he) (Ne.symm hwy) hye hwe]; exact he) (hno w hw)
          · exact comp_closed hs hw ⟨by simpa using hwz, by simpa using hyz, hwy, e, he, hwe, hye⟩
      have h0 := hcj ∅
      rw [hj, one_mul, Finset.card_empty, mul_zero] at h0
      have : 1 ≤ oddS v F ∅ := by
        have := odd_ge_of_sub (F := F) (S := ∅) {s} (fun T hT => by
          rw [Finset.mem_singleton] at hT; subst hT; exact ⟨hs0, hall3 _ hs⟩)
        simpa using this
      omega
    · intro x hx y hy hxy
      by_contra hno
      have h3 := hall3 s hs
      set S' := insert z ((s.erase x).erase y) with hS'
      have hyx : y ∈ s.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxy, hy⟩
      have hc1 : ((s.erase x).erase y).card = 1 := by
        rw [Finset.card_erase_of_mem hyx, Finset.card_erase_of_mem hx, h3]
      have hzs : z ∉ (s.erase x).erase y := fun hz =>
        hzT s hs (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))
      have hS'c : S'.card = 2 := by rw [hS', Finset.card_insert_of_notMem hzs, hc1]
      have isol : ∀ a c, a ∈ s → c ∈ s → a ≠ c →
          (∀ w ∈ s, w = a ∨ w = c ∨ w ∈ (s.erase x).erase y) → ({a, c} : Finset (Fin v)) ∉ F →
          a ∉ (s.erase x).erase y → isolS v F S' a := by
        intro a c ha hc hac hsplit hnoac han
        have haz : a ≠ z := fun h => hzT s hs (h ▸ ha)
        refine ⟨by simp [hS', haz, han], ?_⟩
        rintro y' ⟨_, hy', hay', e, he, hae, hye⟩
        have hy'z : y' ≠ z := fun h => hy' (by simp [hS', h])
        have hy's : y' ∈ s := comp_closed hs ha
          ⟨by simpa using haz, by simpa using hy'z, hay', e, he, hae, hye⟩
        have hy'n : y' ∉ (s.erase x).erase y := fun h => hy' (by simp [hS', h])
        rcases hsplit y' hy's with h1 | h1 | h1
        · exact hay' h1.symm
        · subst h1; exact hnoac (by rw [pair_eq_of_card (hF e he) hay' hae hye]; exact he)
        · exact hy'n h1
      have hsplit1 : ∀ w ∈ s, w = x ∨ w = y ∨ w ∈ (s.erase x).erase y := by
        intro w hw
        by_cases h1 : w = x
        · exact Or.inl h1
        · by_cases h2 : w = y
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hw⟩⟩))
      have hix := isol x y hx hy hxy hsplit1 hno (by simp)
      have hiy := isol y x hy hx (Ne.symm hxy) (fun w hw => by
          rcases hsplit1 w hw with h1 | h1 | h1
          · exact Or.inr (Or.inl h1)
          · exact Or.inl h1
          · exact Or.inr (Or.inr h1))
        (by rw [Finset.pair_comm]; exact hno) (by simp)
      have hiso2 : 2 ≤ isoS v F S' := by
        classical
        rw [isoS_eq, ← Finset.card_pair hxy]
        apply Finset.card_le_card
        intro w hw
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact hix
        · exact hiy
      have hodd' : h + 1 ≤ oddS v F S' := by
        have := odd_ge_of_sub (F := F) (S := S') ((compsS v F {z}).erase s) (fun T hT => by
          obtain ⟨hTs, hT⟩ := Finset.mem_erase.mp hT
          refine ⟨comp_restrict hT (Finset.singleton_subset_iff.mpr (by rw [hS']; exact Finset.mem_insert_self _ _)) ?_, hall3 T hT⟩
          intro w hw hwS'
          rw [hS', Finset.mem_insert] at hwS'
          rcases hwS' with rfl | hw'
          · exact hzT T hT hw
          · exact hTs (comps_eq_of_mem hT hs hw (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw'))))
        rw [Finset.card_erase_of_mem hs, hTcard] at this
        omega
      have hc := hcj S'
      rw [hj, one_mul, hS'c] at hc
      have : j * 2 ≤ j * isoS v F S' := Nat.mul_le_mul_left j hiso2
      omega
  · intro e he
    by_cases hze : z ∈ e
    · exact Or.inl hze
    · right
      obtain ⟨a, c, hac, rfl⟩ := Finset.card_eq_two.mp (hF e he)
      have haz : a ∉ ({z} : Finset (Fin v)) := by
        simp only [Finset.mem_singleton]; rintro rfl; simp at hze
      have hcz : c ∉ ({z} : Finset (Fin v)) := by
        simp only [Finset.mem_singleton]; rintro rfl; simp at hze
      refine ⟨clsS v F {z} a, clsS_mem haz, ?_⟩
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact self_mem_clsS haz
      · exact comp_closed (clsS_mem haz) (self_mem_clsS haz) ⟨haz, hcz, hac, _, he, by simp, by simp⟩

end part3

section part3b
variable {v : ℕ} {F : Finset (Finset (Fin v))}

theorem part3_bwd (hF : ∀ e ∈ F, e.card = 2) {h : ℕ} (hh : h % 2 = 1) (z : Fin v)
    (T : Finset (Finset (Fin v))) (hTc : T.card = h+2)
    (hpart : ∀ x : Fin v, x ≠ z → ∃! s, s ∈ T ∧ x ∈ s)
    (hT : ∀ s ∈ T, s.card = 3 ∧ z ∉ s ∧ (∃ x ∈ s, ({z,x} : Finset (Fin v)) ∈ F) ∧
        ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ({x,y} : Finset (Fin v)) ∈ F)
    (hE : ∀ e ∈ F, z ∈ e ∨ ∃ s ∈ T, e ⊆ s) :
    (∃ j, j % 2 = 1 ∧ condJ v F j) ∧ ¬ condJ v F h := by
  have key : ∀ s, ∃ x y w : Fin v, s ∈ T → (s = {x, y, w} ∧ x ≠ y ∧ x ≠ w ∧ y ≠ w ∧
      ({z, x} : Finset (Fin v)) ∈ F) := by
    intro s
    by_cases hs : s ∈ T
    · obtain ⟨h3, _, ⟨x, hx, hzx⟩, _⟩ := hT s hs
      have h2 : (s.erase x).card = 2 := by rw [Finset.card_erase_of_mem hx, h3]
      obtain ⟨y, w, hyw, hsyw⟩ := Finset.card_eq_two.mp h2
      have hy : y ∈ s.erase x := by rw [hsyw]; simp
      have hw : w ∈ s.erase x := by rw [hsyw]; simp
      refine ⟨x, y, w, fun _ => ⟨?_, (Finset.ne_of_mem_erase hy).symm,
        (Finset.ne_of_mem_erase hw).symm, hyw, hzx⟩⟩
      rw [← Finset.insert_erase hx, hsyw]
    · exact ⟨z, z, z, fun h => absurd h hs⟩
  choose px py pw hp using key
  have hseq : ∀ s ∈ T, ({px s, py s, pw s} : Finset (Fin v)) = s := fun s hs => ((hp s hs).1).symm
  have hzs : ∀ s ∈ T, z ≠ px s ∧ z ≠ py s ∧ z ≠ pw s := by
    intro s hs
    have hz := (hT s hs).2.1
    rw [← hseq s hs] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    exact hz
  have hpxs : ∀ s ∈ T, px s ∈ s ∧ py s ∈ s ∧ pw s ∈ s := by
    intro s hs
    have a1 : px s ∈ ({px s, py s, pw s} : Finset (Fin v)) := by simp
    have a2 : py s ∈ ({px s, py s, pw s} : Finset (Fin v)) := by simp
    have a3 : pw s ∈ ({px s, py s, pw s} : Finset (Fin v)) := by simp
    rw [hseq s hs] at a1 a2 a3
    exact ⟨a1, a2, a3⟩
  have hII : ∀ s ∈ T, ∀ s' ∈ T, ∀ u, u ∈ ({px s, py s, pw s} : Finset (Fin v)) →
      u ∈ ({px s', py s', pw s'} : Finset (Fin v)) → s = s' := by
    intro s hs s' hs' u hu hu'
    rw [hseq s hs] at hu
    rw [hseq s' hs'] at hu'
    have huz : u ≠ z := fun h => (hT s hs).2.1 (h ▸ hu)
    exact (hpart u huz).unique ⟨hs, hu⟩ ⟨hs', hu'⟩
  have hIF : ∀ s ∈ T, ({z, px s} : Finset (Fin v)) ∈ F ∧ ({px s, py s} : Finset (Fin v)) ∈ F ∧
      ({px s, pw s} : Finset (Fin v)) ∈ F ∧ ({py s, pw s} : Finset (Fin v)) ∈ F := by
    intro s hs
    obtain ⟨_, d1, d2, d3, hzx⟩ := hp s hs
    obtain ⟨a1, a2, a3⟩ := hpxs s hs
    have tri := (hT s hs).2.2.2
    exact ⟨hzx, tri _ a1 _ a2 d1, tri _ a1 _ a3 d2, tri _ a2 _ a3 d3⟩
  have hdist : ∀ s ∈ T, px s ≠ py s ∧ px s ≠ pw s ∧ py s ≠ pw s := fun s hs =>
    ⟨(hp s hs).2.1, (hp s hs).2.2.1, (hp s hs).2.2.2.1⟩
  obtain ⟨s0, hs0⟩ : T.Nonempty := Finset.card_pos.mp (by omega)
  have hM : T.card = 2 * ((h+1)/2) + 1 := by omega
  constructor
  · refine ⟨h+2, by omega, ?_⟩
    obtain ⟨m, hm⟩ := hub_perfect hF z T px py pw (∅ : Finset ℕ) (fun _ => z) (fun _ => z) hIF
      (by simp) hdist hzs (by simp) hII (by simp) (by simp)
      (fun u => by
        by_cases huz : u = z
        · exact Or.inl huz
        · obtain ⟨s, ⟨hs, hus⟩, _⟩ := hpart u huz
          exact Or.inr (Or.inl ⟨s, hs, by rw [hseq s hs]; exact hus⟩))
      s0 hs0 ((h+1)/2) hM 1 0
    apply cond_of_perfect hF (h+2) m
    intro u; rw [hm u]; omega
  · intro hc
    have hle := hub_comps z T px py pw (fun s hs => ⟨(hIF s hs).2.1, (hIF s hs).2.2.1⟩) hdist hzs hII
      (fun s hs e he w hw y hy hws hyz => by
        rw [hseq s hs] at hws ⊢
        have hwz : w ≠ z := fun h => (hT s hs).2.1 (h ▸ hws)
        rcases hE e he with hze | ⟨s', hs', hes'⟩
        · obtain ⟨a, c, hac, rfl⟩ := Finset.card_eq_two.mp (hF e he)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hze hw hy
          have : y = w := by
            rcases hze with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases hy with rfl | rfl <;>
              first | rfl | exact absurd rfl hwz | exact absurd rfl hyz
          rw [this]; exact hws
        · have := (hpart w hwz).unique ⟨hs, hws⟩ ⟨hs', hes' hw⟩
          rw [this]; exact hes' hy)
    have h1 := hc {z}
    rw [hh, one_mul, Finset.card_singleton, mul_one] at h1
    omega

end part3b

def vt (v : ℕ) (hv : 0 < v) (k : ℕ) : Fin v := ⟨min k (v-1), by omega⟩

theorem vt_val (v : ℕ) (hv : 0 < v) (k : ℕ) : (vt v hv k).val = min k (v-1) := rfl

def hubF (v : ℕ) (hv : 0 < v) (h : ℕ) : Finset (Finset (Fin v)) :=
  (Finset.range (h+2)).image (fun i => ({vt v hv 0, vt v hv (3*i+1)} : Finset (Fin v))) ∪
  (Finset.range (h+2)).image (fun i => ({vt v hv (3*i+1), vt v hv (3*i+2)} : Finset (Fin v))) ∪
  (Finset.range (h+2)).image (fun i => ({vt v hv (3*i+1), vt v hv (3*i+3)} : Finset (Fin v))) ∪
  (Finset.range (h+2)).image (fun i => ({vt v hv (3*i+2), vt v hv (3*i+3)} : Finset (Fin v))) ∪
  (Finset.range ((v - (3*h+7))/2)).image
    (fun q => ({vt v hv (3*h+7+2*q), vt v hv (3*h+8+2*q)} : Finset (Fin v)))

theorem part2 {v h : ℕ} (hv : 0 < v) (hve : v % 2 = 0) (hh : h % 2 = 1) (hle : 3*h+7 ≤ v) :
    ∃ F : Finset (Finset (Fin v)), (∀ e ∈ F, e.card = 2) ∧
      ∀ j, condJ v F j ↔ (j % 2 = 0 ∨ h+2 ≤ j) := by
  have hne : ∀ a b : ℕ, a < v → b < v → a ≠ b → vt v hv a ≠ vt v hv b := by
    intro a b ha hb hab heq
    have := congrArg Fin.val heq
    rw [vt_val, vt_val] at this
    omega
  have hF : ∀ e ∈ hubF v hv h, e.card = 2 := by
    intro e he
    simp only [hubF, Finset.mem_union, Finset.mem_image, Finset.mem_range] at he
    rcases he with ((((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) <;>
      exact Finset.card_pair (hne _ _ (by omega) (by omega) (by omega))
  have hIF : ∀ i ∈ Finset.range (h+2),
      ({vt v hv 0, vt v hv (3*i+1)} : Finset (Fin v)) ∈ hubF v hv h ∧
      ({vt v hv (3*i+1), vt v hv (3*i+2)} : Finset (Fin v)) ∈ hubF v hv h ∧
      ({vt v hv (3*i+1), vt v hv (3*i+3)} : Finset (Fin v)) ∈ hubF v hv h ∧
      ({vt v hv (3*i+2), vt v hv (3*i+3)} : Finset (Fin v)) ∈ hubF v hv h := by
    intro i hi
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_image_of_mem
          (fun i => ({vt v hv 0, vt v hv (3*i+1)} : Finset (Fin v))) hi))))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem
          (fun i => ({vt v hv (3*i+1), vt v hv (3*i+2)} : Finset (Fin v))) hi))))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun i => ({vt v hv (3*i+1), vt v hv (3*i+3)} : Finset (Fin v))) hi)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun i => ({vt v hv (3*i+2), vt v hv (3*i+3)} : Finset (Fin v))) hi))
  have hJF : ∀ q ∈ Finset.range ((v - (3*h+7))/2),
      ({vt v hv (3*h+7+2*q), vt v hv (3*h+8+2*q)} : Finset (Fin v)) ∈ hubF v hv h := by
    intro q hq
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem
      (fun q => ({vt v hv (3*h+7+2*q), vt v hv (3*h+8+2*q)} : Finset (Fin v))) hq)
  have hdist : ∀ i ∈ Finset.range (h+2), vt v hv (3*i+1) ≠ vt v hv (3*i+2) ∧
      vt v hv (3*i+1) ≠ vt v hv (3*i+3) ∧ vt v hv (3*i+2) ≠ vt v hv (3*i+3) := by
    intro i hi
    rw [Finset.mem_range] at hi
    exact ⟨hne _ _ (by omega) (by omega) (by omega), hne _ _ (by omega) (by omega) (by omega),
      hne _ _ (by omega) (by omega) (by omega)⟩
  have hzI : ∀ i ∈ Finset.range (h+2), vt v hv 0 ≠ vt v hv (3*i+1) ∧
      vt v hv 0 ≠ vt v hv (3*i+2) ∧ vt v hv 0 ≠ vt v hv (3*i+3) := by
    intro i hi
    rw [Finset.mem_range] at hi
    exact ⟨hne _ _ (by omega) (by omega) (by omega), hne _ _ (by omega) (by omega) (by omega),
      hne _ _ (by omega) (by omega) (by omega)⟩
  have hzJ : ∀ q ∈ Finset.range ((v - (3*h+7))/2), vt v hv 0 ≠ vt v hv (3*h+7+2*q) ∧
      vt v hv 0 ≠ vt v hv (3*h+8+2*q) := by
    intro q hq
    rw [Finset.mem_range] at hq
    exact ⟨hne _ _ (by omega) (by omega) (by omega), hne _ _ (by omega) (by omega) (by omega)⟩
  have hII : ∀ i ∈ Finset.range (h+2), ∀ i' ∈ Finset.range (h+2), ∀ u,
      u ∈ ({vt v hv (3*i+1), vt v hv (3*i+2), vt v hv (3*i+3)} : Finset (Fin v)) →
      u ∈ ({vt v hv (3*i'+1), vt v hv (3*i'+2), vt v hv (3*i'+3)} : Finset (Fin v)) → i = i' := by
    intro i hi i' hi' u hu hu'
    rw [Finset.mem_range] at hi hi'
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, vt_val] at hu hu'
    omega
  have hJJ : ∀ q ∈ Finset.range ((v - (3*h+7))/2), ∀ q' ∈ Finset.range ((v - (3*h+7))/2), ∀ u,
      u ∈ ({vt v hv (3*h+7+2*q), vt v hv (3*h+8+2*q)} : Finset (Fin v)) →
      u ∈ ({vt v hv (3*h+7+2*q'), vt v hv (3*h+8+2*q')} : Finset (Fin v)) → q = q' := by
    intro q hq q' hq' u hu hu'
    rw [Finset.mem_range] at hq hq'
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, vt_val] at hu hu'
    omega
  have hIJ : ∀ i ∈ Finset.range (h+2), ∀ q ∈ Finset.range ((v - (3*h+7))/2), ∀ u,
      u ∈ ({vt v hv (3*i+1), vt v hv (3*i+2), vt v hv (3*i+3)} : Finset (Fin v)) →
      u ∉ ({vt v hv (3*h+7+2*q), vt v hv (3*h+8+2*q)} : Finset (Fin v)) := by
    intro i hi q hq u hu hu'
    rw [Finset.mem_range] at hi hq
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, vt_val] at hu hu'
    omega
  have cover : ∀ u : Fin v, u = vt v hv 0 ∨
      (∃ i ∈ Finset.range (h+2),
        u ∈ ({vt v hv (3*i+1), vt v hv (3*i+2), vt v hv (3*i+3)} : Finset (Fin v))) ∨
      (∃ q ∈ Finset.range ((v - (3*h+7))/2),
        u ∈ ({vt v hv (3*h+7+2*q), vt v hv (3*h+8+2*q)} : Finset (Fin v))) := by
    intro u
    have hu := u.isLt
    by_cases h0 : u.val = 0
    · left; rw [Fin.ext_iff, vt_val]; omega
    · by_cases h1 : u.val ≤ 3*h+6
      · right; left
        refine ⟨(u.val - 1)/3, by rw [Finset.mem_range]; omega, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, vt_val]
        omega
      · right; right
        refine ⟨(u.val - (3*h+7))/2, by rw [Finset.mem_range]; omega, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, vt_val]
        omega
  have hclosed : ∀ i ∈ Finset.range (h+2), ∀ e ∈ hubF v hv h, ∀ w ∈ e, ∀ y ∈ e,
      w ∈ ({vt v hv (3*i+1), vt v hv (3*i+2), vt v hv (3*i+3)} : Finset (Fin v)) → y ≠ vt v hv 0 →
      y ∈ ({vt v hv (3*i+1), vt v hv (3*i+2), vt v hv (3*i+3)} : Finset (Fin v)) := by
    intro i hi e he w hw y hy hwt hyz
    simp only [hubF, Finset.mem_union, Finset.mem_image, Finset.mem_range] at he
    rw [Finset.mem_range] at hi
    rw [Ne, Fin.ext_iff, vt_val] at hyz
    rcases he with ((((⟨i', hi', rfl⟩ | ⟨i', hi', rfl⟩) | ⟨i', hi', rfl⟩) | ⟨i', hi', rfl⟩) | ⟨q, hq, rfl⟩) <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, vt_val] at hw hy hwt ⊢ <;> omega
  have hM : (Finset.range (h+2)).card = 2 * ((h+1)/2) + 1 := by rw [Finset.card_range]; omega
  have h0I : 0 ∈ Finset.range (h+2) := by rw [Finset.mem_range]; omega
  refine ⟨hubF v hv h, hF, fun j => ⟨fun hc => ?_, fun hj => ?_⟩⟩
  · by_contra hcon
    have hle2 := hub_comps (vt v hv 0) (Finset.range (h+2)) (fun i => vt v hv (3*i+1))
      (fun i => vt v hv (3*i+2)) (fun i => vt v hv (3*i+3))
      (fun i hi => ⟨(hIF i hi).2.1, (hIF i hi).2.2.1⟩) hdist hzI hII hclosed
    rw [Finset.card_range] at hle2
    have h1 := hc {vt v hv 0}
    have hj1 : j % 2 = 1 := by omega
    rw [hj1, one_mul, Finset.card_singleton, mul_one] at h1
    omega
  · have hp := hub_perfect hF (vt v hv 0) (Finset.range (h+2)) (fun i => vt v hv (3*i+1))
      (fun i => vt v hv (3*i+2)) (fun i => vt v hv (3*i+3)) (Finset.range ((v - (3*h+7))/2))
      (fun q => vt v hv (3*h+7+2*q)) (fun q => vt v hv (3*h+8+2*q)) hIF hJF hdist hzI hzJ hII hJJ hIJ
      cover 0 h0I ((h+1)/2) hM
    rcases Nat.mod_two_eq_zero_or_one j with hj0 | hj1
    · obtain ⟨m, hm⟩ := hp 0 (j/2)
      exact cond_of_perfect hF j m (fun u => by rw [hm u]; omega)
    · obtain ⟨m, hm⟩ := hp 1 ((j - (h+2))/2)
      exact cond_of_perfect hF j m (fun u => by rw [hm u]; omega)

theorem mem_ins_iff {α : Type*} (i1 i2 : DecidableEq α) (a b : α) (F : Finset (Finset α)) :
    (@Insert.insert _ _ (@Finset.instInsert α i1) a {b}) ∈ F ↔
      (@Insert.insert _ _ (@Finset.instInsert α i2) a {b}) ∈ F := by
  obtain rfl : i1 = i2 := Subsingleton.elim _ _
  exact Iff.rfl

theorem hub_bridge (v h : ℕ) (F : Finset (Finset (Fin v))) :
    (∃ (z : Fin v) (T : Finset (Finset (Fin v))), T.card = h+2 ∧
      (∀ x : Fin v, x ≠ z → ∃! s, s ∈ T ∧ x ∈ s) ∧
      (∀ s ∈ T, s.card = 3 ∧ z ∉ s ∧ (∃ x ∈ s, ({z,x} : Finset (Fin v)) ∈ F) ∧
        ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ({x,y} : Finset (Fin v)) ∈ F) ∧
      ∀ e ∈ F, z ∈ e ∨ ∃ s ∈ T, e ⊆ s) ↔
    (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
     ∃ (z : Fin v) (T : Finset (Finset (Fin v))), T.card = h+2 ∧
      (∀ x : Fin v, x ≠ z → ∃! s, s ∈ T ∧ x ∈ s) ∧
      (∀ s ∈ T, s.card = 3 ∧ z ∉ s ∧ (∃ x ∈ s, ({z,x} : Finset (Fin v)) ∈ F) ∧
        ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ({x,y} : Finset (Fin v)) ∈ F) ∧
      ∀ e ∈ F, z ∈ e ∨ ∃ s ∈ T, e ⊆ s) := by
  constructor
  · rintro ⟨z, T, h1, h2, h3, h4⟩
    refine ⟨z, T, h1, h2, fun s hs => ?_, h4⟩
    obtain ⟨a1, a2, ⟨x, hx, hzx⟩, a4⟩ := h3 s hs
    refine ⟨a1, a2, ⟨x, hx, ?_⟩, fun x hx y hy hxy => ?_⟩
    · exact (mem_ins_iff _ _ z x F).mpr hzx
    · exact (mem_ins_iff _ _ x y F).mpr (a4 x hx y hy hxy)
  · rintro ⟨z, T, h1, h2, h3, h4⟩
    refine ⟨z, T, h1, h2, fun s hs => ?_, h4⟩
    obtain ⟨a1, a2, ⟨x, hx, hzx⟩, a4⟩ := h3 s hs
    refine ⟨a1, a2, ⟨x, hx, ?_⟩, fun x hx y hy hxy => ?_⟩
    · exact (mem_ins_iff _ _ z x F).mp hzx
    · exact (mem_ins_iff _ _ x y F).mp (a4 x hx y hy hxy)

theorem final (n v : ℕ) (b : Fin n) (hv : 0 < v) (hvP : v < 2^(n-1))
    (row : Fin (2^(n-1)) ≃ {x : Finset (Fin n) // b ∉ x}) (hve : v % 2 = 0) (h : ℕ)
    (hh : h % 2 = 1) :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    ((∀ F : Finset (Finset (Fin v)), (∀ e ∈ F, e.card = 2) →
           (∃ j : Nat, j % 2 = 1 ∧ worksS n v b row F (v*j) (v/2*j*2^(n-1))) →
             worksS n v b row F (v*h) (v/2*h*2^(n-1))) ↔ v < 3*h+7) ∧
      (3*h+7 ≤ v → ∃ F : Finset (Finset (Fin v)), (∀ e ∈ F, e.card = 2) ∧
          ∀ j : Nat, worksS n v b row F (v*j) (v/2*j*2^(n-1)) ↔ j % 2 = 0 ∨ h+2 ≤ j) ∧
      (v = 3*h+7 → ∀ F : Finset (Finset (Fin v)), (∀ e ∈ F, e.card = 2) →
          (((∃ j : Nat, j % 2 = 1 ∧ worksS n v b row F (v*j) (v/2*j*2^(n-1))) ∧
              ¬ worksS n v b row F (v*h) (v/2*h*2^(n-1))) ↔
            ∃ (z : Fin v) (T : Finset (Finset (Fin v))), T.card = h+2 ∧
              (∀ x : Fin v, x ≠ z → ∃! s, s ∈ T ∧ x ∈ s) ∧
              (∀ s ∈ T, s.card = 3 ∧ z ∉ s ∧ (∃ x ∈ s, ({z,x} : Finset (Fin v)) ∈ F) ∧
                ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ({x,y} : Finset (Fin v)) ∈ F) ∧
              ∀ e ∈ F, z ∈ e ∨ ∃ s ∈ T, e ⊆ s)) := by
  refine ⟨⟨fun hall => ?_, fun hlt F hF ⟨j, hj, hw⟩ => ?_⟩, fun hge => ?_, fun hv3 F hF => ?_⟩
  · by_contra hge
    push Not at hge
    obtain ⟨F, hF, hiff⟩ := part2 hv hve hh hge
    have h1 := hall F hF ⟨h+2, by omega,
      (full_iff n v b hv hvP row F hF hve (h+2)).mpr ((hiff (h+2)).mpr (Or.inr le_rfl))⟩
    rw [full_iff n v b hv hvP row F hF hve h] at h1
    rcases (hiff h).mp h1 with h2 | h2 <;> omega
  · rw [full_iff n v b hv hvP row F hF hve] at hw ⊢
    exact part1 hve hh hlt hj hw
  · obtain ⟨F, hF, hiff⟩ := part2 hv hve hh hge
    exact ⟨F, hF, fun j => (full_iff n v b hv hvP row F hF hve j).trans (hiff j)⟩
  · refine Iff.trans ?_ (hub_bridge v h F)
    simp only [full_iff n v b hv hvP row F hF hve]
    constructor
    · rintro ⟨⟨j, hj, hcj⟩, hnot⟩
      exact part3_fwd hF hv3 hh hj hcj hnot
    · rintro ⟨z, T, h1, h2, h3, h4⟩
      exact part3_bwd hF hh z T h1 h2 h3 h4

end PEqualNP.Outside.L_meta_89562_aux

theorem PEqualNP.Outside.L_meta_89562 : (∀ n : Nat,
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit
  let need := Finset.univ.image neg
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ i : Fin n, i ∈ S) ∧ n-S.card ≤ p
  let valid := fun (D : Nat) (w : W → Nat) =>
    ∀ lost : W → Nat, (∑ x, lost x) < D →
      keeps (Finset.univ.filter (fun x => lost x < w x))

  ∀ (v : Nat) (b : Fin n), 0 < v →
    let P := 2^(n-1)
    v < P →
    ∀ row : Fin P ≃ {x : W // b ∉ x},
      let lo := fun i : Fin P => (row i).val
      let hi := fun i : Fin P => insert b (lo i)
      let block := fun s : Finset (Fin P) => s.image lo ∪ (Finset.univ \ s).image hi
      let real := fun e : Finset (Fin v) =>
        Finset.univ.filter (fun i : Fin P => ∃ u ∈ e, u.val = i.val)
      let guard := Finset.univ.filter (fun i : Fin P => v ≤ i.val)
      let types := fun F : Finset (Finset (Fin v)) => F.image real ∪ {Finset.univ, guard}
      let works := fun (F : Finset (Finset (Fin v))) (K D : Nat) =>
        ∃ a : Finset (Fin P) → Nat, (types F).sum a = K ∧
          valid D (fun x => (types F).sum (fun s => if x ∈ block s then a s else 0))
      let full := fun (F : Finset (Finset (Fin v))) (h : Nat) => works F (v*h) (v/2*h*P)
      v % 2 = 0 → ∀ h : Nat, h % 2 = 1 →
        ((∀ F : Finset (Finset (Fin v)), (∀ e ∈ F, e.card = 2) →
           (∃ j : Nat, j % 2 = 1 ∧ full F j) → full F h) ↔ v < 3*h+7) ∧
        (3*h+7 ≤ v → ∃ F : Finset (Finset (Fin v)), (∀ e ∈ F, e.card = 2) ∧
          ∀ j : Nat, full F j ↔ j % 2 = 0 ∨ h+2 ≤ j) ∧
        (v = 3*h+7 → ∀ F : Finset (Finset (Fin v)), (∀ e ∈ F, e.card = 2) →
          (((∃ j : Nat, j % 2 = 1 ∧ full F j) ∧ ¬ full F h) ↔
            ∃ (z : Fin v) (T : Finset (Finset (Fin v))), T.card = h+2 ∧
              (∀ x : Fin v, x ≠ z → ∃! s, s ∈ T ∧ x ∈ s) ∧
              (∀ s ∈ T, s.card = 3 ∧ z ∉ s ∧ (∃ x ∈ s, ({z,x} : Finset (Fin v)) ∈ F) ∧
                ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ({x,y} : Finset (Fin v)) ∈ F) ∧
              ∀ e ∈ F, z ∈ e ∨ ∃ s ∈ T, e ⊆ s))) := by
  exact fun n v b hv hvP row hve h hh => PEqualNP.Outside.L_meta_89562_aux.final n v b hv hvP row hve h hh
