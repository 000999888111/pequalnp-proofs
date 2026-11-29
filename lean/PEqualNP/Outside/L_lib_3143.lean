import PEqualNP.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm

namespace PEqualNP.Outside.L_lib_3143_aux

abbrev Occ (m : Nat) := Fin m × Bool
abbrev Site (n m : Nat) := Fin n ⊕ (Occ m × Bool)
abbrev Q := Fin 3

def base {n m : Nat} (i : Fin n) : Site n m := Sum.inl i

def occ {n m : Nat} (o : Occ m) : Site n m := Sum.inr (o, false)

def relay {n m : Nat} (o : Occ m) : Site n m := Sum.inr (o, true)

def owner {n m : Nat} (u v : Fin m → Fin n) (o : Occ m) : Fin n :=
  if o.2 then v o.1 else u o.1

def rank {m : Nat} (o : Occ m) : Nat := 2 * o.1.val + o.2.toNat

theorem rank_injective {m : Nat} : Function.Injective (rank (m := m)) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ heq
  suffices h : i = j ∧ a = b from Prod.ext h.1 h.2
  cases a <;> cases b <;> simp [rank, Bool.toNat] at heq ⊢
  all_goals first | exact Fin.ext (by omega) | omega

def preds {n m : Nat} (u v : Fin m → Fin n) (o : Occ m) : Finset (Occ m) :=
  Finset.univ.filter (fun p => owner u v p = owner u v o ∧ rank p < rank o)

theorem preds_mem {n m : Nat} {u v : Fin m → Fin n} {o p : Occ m} :
    p ∈ preds u v o ↔ owner u v p = owner u v o ∧ rank p < rank o := by
  simp [preds]

private noncomputable def inputPrev {n m : Nat} (u v : Fin m → Fin n) (o : Occ m)
    (h : ((preds u v o).image rank).Nonempty) :
    {p : Occ m // p ∈ preds u v o ∧ rank p = ((preds u v o).image rank).max' h} := by
  let hP := Finset.mem_image.mp (Finset.max'_mem ((preds u v o).image rank) h)
  exact ⟨hP.choose, hP.choose_spec⟩

noncomputable def prev {n m : Nat} (u v : Fin m → Fin n) (o : Occ m) : Site n m :=
  if h : ((preds u v o).image rank).Nonempty then occ (inputPrev u v o h).val
  else base (owner u v o)

theorem prev_spec {n m : Nat} (u v : Fin m → Fin n) (o : Occ m) :
    (prev u v o = base (owner u v o) ∧ ∀ p, p ∉ preds u v o) ∨
      ∃ p ∈ preds u v o, prev u v o = occ p ∧ ∀ q ∈ preds u v o, rank q ≤ rank p := by
  classical
  by_cases h : ((preds u v o).image rank).Nonempty
  · right
    let p := inputPrev u v o h
    refine ⟨p.val, p.property.1, ?_, ?_⟩
    · simp [prev, h, p]
    · intro q hq
      rw [p.property.2]
      exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hq)
  · left
    refine ⟨by simp [prev, h], ?_⟩
    intro p hp
    exact h ⟨rank p, Finset.mem_image_of_mem _ hp⟩

noncomputable def fixed {n m : Nat} (u v : Fin m → Fin n) :
    Finset (Site n m × Site n m) :=
  Finset.univ.biUnion (fun o : Occ m => {(relay o, prev u v o),(relay o, occ o)})

def sw {n m : Nat} (e : Fin m) : Site n m × Site n m :=
  (occ (e,false),occ (e,true))

def switches {n m : Nat} : Finset (Site n m × Site n m) :=
  Finset.univ.image sw

noncomputable def links {n m : Nat} (u v : Fin m → Fin n) :
    Finset (Site n m × Site n m) :=
  fixed u v ∪ switches

def imposed {n m : Nat} (c : Site n m → Equiv.Perm Q) (p : Site n m × Site n m) : Prop :=
  ∀ j : Q, j ≠ 0 → c p.1 1 ≠ c p.2 j

def Actual {n m : Nat} (u v : Fin m → Fin n) (x : Fin m → Bool)
    (d : Fin n → Q) (c : Site n m → Equiv.Perm Q) : Prop :=
  (∀ i : Fin n, c (base i) 0 = d i) ∧ (∀ p ∈ fixed u v, imposed c p) ∧
  ∀ e : Fin m, x e = false → imposed c (sw e)

def Norm {n m : Nat} (u v : Fin m → Fin n) (x : Fin m → Bool)
    (d : Fin n → Q) (c : Site n m → Equiv.Perm Q) : Prop :=
  (∀ i : Fin n, c (base i) 0 = d i) ∧
  (∀ o : Occ m, c (occ o) 0 = d (owner u v o)) ∧
  (∀ o : Occ m, c (relay o) 1 = d (owner u v o)) ∧
  ∀ e : Fin m, x e = false → c (occ (e,false)) 1 = d (v e)

noncomputable def count {α : Type} [Fintype α] (P : α → Prop) : Nat := by
  classical
  exact (Finset.univ.filter P).card

end PEqualNP.Outside.L_lib_3143_aux

namespace PEqualNP.Outside.L_lib_3143_aux

private theorem geoOccInjective {n m : Nat} : Function.Injective (occ (n := n) (m := m)) := by
  intro a b h
  change (Sum.inr (a, false) : Site n m) = Sum.inr (b, false) at h
  exact congrArg Prod.fst (Sum.inr.inj h)

private theorem geoRelayInjective {n m : Nat} :
    Function.Injective (relay (n := n) (m := m)) := by
  intro a b h
  change (Sum.inr (a, true) : Site n m) = Sum.inr (b, true) at h
  exact congrArg Prod.fst (Sum.inr.inj h)

private theorem geoPrevNeOfRankLt {n m : Nat} (u v : Fin m → Fin n)
    {a b : Occ m} (hab : rank a < rank b) : prev u v a ≠ prev u v b := by
  intro heq
  rcases prev_spec u v a with ⟨ha, _⟩ | ⟨p, hp, ha, _⟩
  · rcases prev_spec u v b with ⟨hb, hbnone⟩ | ⟨q, hq, hb, _⟩
    · have hbase := ha.symm.trans (heq.trans hb)
      change (Sum.inl (owner u v a) : Site n m) = Sum.inl (owner u v b) at hbase
      exact hbnone a (preds_mem.mpr ⟨Sum.inl.inj hbase, hab⟩)
    · have hcontra := ha.symm.trans (heq.trans hb)
      change (Sum.inl (owner u v a) : Site n m) = Sum.inr (q, false) at hcontra
      cases hcontra
  · rcases prev_spec u v b with ⟨hb, _⟩ | ⟨q, hq, hb, hmax⟩
    · have hcontra := ha.symm.trans (heq.trans hb)
      change (Sum.inr (p, false) : Site n m) = Sum.inl (owner u v b) at hcontra
      cases hcontra
    · have hpq : p = q := geoOccInjective (ha.symm.trans (heq.trans hb))
      subst q
      have hpa := preds_mem.mp hp
      have hpb := preds_mem.mp hq
      have haMem : a ∈ preds u v b := preds_mem.mpr ⟨hpa.1.symm.trans hpb.1, hab⟩
      exact (Nat.not_lt_of_ge (hmax a haMem)) hpa.2

private theorem geoPrevInjective {n m : Nat} (u v : Fin m → Fin n) :
    Function.Injective (prev u v) := by
  intro a b heq
  rcases lt_trichotomy (rank a) (rank b) with hlt | hsame | hgt
  · exact False.elim (geoPrevNeOfRankLt u v hlt heq)
  · exact rank_injective hsame
  · exact False.elim (geoPrevNeOfRankLt u v hgt heq.symm)

private theorem geoPrevNeOcc {n m : Nat} (u v : Fin m → Fin n) (o : Occ m) :
    prev u v o ≠ occ o := by
  intro heq
  rcases prev_spec u v o with ⟨hbase, _⟩ | ⟨p, hp, hocc, _⟩
  · have hcontra := hbase.symm.trans heq
    change (Sum.inl (owner u v o) : Site n m) = Sum.inr (o, false) at hcontra
    cases hcontra
  · have hpo : p = o := geoOccInjective (hocc.symm.trans heq)
    exact (Nat.ne_of_lt (preds_mem.mp hp).2) (congrArg rank hpo)

private def geoLevel {n m : Nat} : Site n m → Nat
  | .inl _ => 1
  | .inr p => if p.2 then 0 else if p.1.2 then 3 else 2

private theorem geoOccLevelPos {n m : Nat} (o : Occ m) :
    0 < geoLevel (occ (n := n) o) := by
  rcases o with ⟨e, b⟩
  cases b
  · exact (by decide : (0 : Nat) < 2)
  · exact (by decide : (0 : Nat) < 3)

private theorem geoPrevLevelPos {n m : Nat} (u v : Fin m → Fin n) (o : Occ m) :
    0 < geoLevel (prev u v o) := by
  rcases prev_spec u v o with ⟨hbase, _⟩ | ⟨p, _, hocc, _⟩
  · rw [hbase]
    exact (by decide : (0 : Nat) < 1)
  · simpa only [hocc] using (geoOccLevelPos (n := n) p)

private noncomputable def geoPrevEdge {n m : Nat} (u v : Fin m → Fin n) (o : Occ m) :
    Site n m × Site n m :=
  (relay o, prev u v o)

private def geoSelfEdge {n m : Nat} (o : Occ m) : Site n m × Site n m :=
  (relay o, occ o)

private theorem geoFixedSplit {n m : Nat} (u v : Fin m → Fin n) :
    fixed u v = Finset.univ.image (geoPrevEdge u v) ∪ Finset.univ.image (geoSelfEdge (n := n)) := by
  ext p
  simp only [fixed, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_union, Finset.mem_image, geoPrevEdge, geoSelfEdge]
  constructor
  · rintro ⟨o, ho | ho⟩
    · exact Or.inl ⟨o, ho.symm⟩
    · exact Or.inr ⟨o, ho.symm⟩
  · rintro (⟨o, ho⟩ | ⟨o, ho⟩)
    · exact ⟨o, Or.inl ho.symm⟩
    · exact ⟨o, Or.inr ho.symm⟩

private theorem geoFixedDisjoint {n m : Nat} (u v : Fin m → Fin n) :
    Disjoint (Finset.univ.image (geoPrevEdge u v)) (Finset.univ.image (geoSelfEdge (n := n))) := by
  refine Finset.disjoint_left.mpr ?_
  intro p ha hb
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp ha
  obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hb
  have heq := ha.trans hb.symm
  have hab : a = b := geoRelayInjective (congrArg Prod.fst heq)
  subst b
  exact geoPrevNeOcc u v a (congrArg Prod.snd heq)

private theorem geoFixedLevels {n m : Nat} (u v : Fin m → Fin n)
    {p : Site n m × Site n m} (hp : p ∈ fixed u v) :
    geoLevel p.1 = 0 ∧ 0 < geoLevel p.2 := by
  rw [geoFixedSplit u v] at hp
  rcases Finset.mem_union.mp hp with hp | hp
  · obtain ⟨o, _, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨rfl, geoPrevLevelPos u v o⟩
  · obtain ⟨o, _, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨rfl, geoOccLevelPos o⟩

private theorem geoSwitchLevels {n m : Nat} {p : Site n m × Site n m}
    (hp : p ∈ switches) : geoLevel p.1 = 2 ∧ geoLevel p.2 = 3 := by
  change p ∈ Finset.univ.image (sw (n := n) (m := m)) at hp
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hp
  exact ⟨rfl, rfl⟩

private theorem geoLinkIncreasing {n m : Nat} (u v : Fin m → Fin n)
    {p : Site n m × Site n m} (hp : p ∈ links u v) : geoLevel p.1 < geoLevel p.2 := by
  change p ∈ fixed u v ∪ switches at hp
  rcases Finset.mem_union.mp hp with hp | hp
  · obtain ⟨hfirst, hsecond⟩ := geoFixedLevels u v hp
    simpa only [hfirst] using hsecond
  · obtain ⟨hfirst, hsecond⟩ := geoSwitchLevels hp
    simpa only [hfirst, hsecond] using (by decide : (2 : Nat) < 3)

private theorem geoSwitchEndpoint {n m : Nat} {e f : Fin m} {a b : Bool}
    (h : occ (n := n) (e, a) = occ (n := n) (f, b)) : e = f :=
  congrArg Prod.fst (geoOccInjective h)

private theorem geoImageDegree {α β : Type} [Fintype α] [DecidableEq β]
    (g : α → β × β) (hfirst : Function.Injective (fun a => (g a).1))
    (hsecond : Function.Injective (fun a => (g a).2))
    (hcross : ∀ a b, (g a).1 ≠ (g b).2) (i : β) :
    ((Finset.univ.image g).filter (fun p => p.1 = i ∨ p.2 = i)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p hp q hq
  obtain ⟨hp, hpInc⟩ := Finset.mem_filter.mp hp
  obtain ⟨hq, hqInc⟩ := Finset.mem_filter.mp hq
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hq
  rcases hpInc with ha | ha <;> rcases hqInc with hb | hb
  · exact congrArg g (hfirst (ha.trans hb.symm))
  · exact False.elim (hcross a b (ha.trans hb.symm))
  · exact False.elim (hcross b a (hb.trans ha.symm))
  · exact congrArg g (hsecond (ha.trans hb.symm))

theorem geometry {n m : Nat} (u v : Fin m → Fin n) :
    (fixed u v).card = 4 * m ∧
    Disjoint (fixed u v) (switches (n := n) (m := m)) ∧
    (∀ e f : Fin m, e ≠ f →
      Disjoint ({(sw (n := n) e).1, (sw (n := n) e).2} : Finset (Site n m))
        ({(sw (n := n) f).1, (sw (n := n) f).2} : Finset (Site n m))) ∧
    (∀ p ∈ links u v, p.1 ≠ p.2 ∧ (p.2, p.1) ∉ links u v) ∧
    ∀ i : Site n m, ((links u v).filter (fun p => p.1 = i ∨ p.2 = i)).card ≤ 3 := by
  have hprevFirst : Function.Injective (fun o => (geoPrevEdge u v o).1) := geoRelayInjective
  have hselfFirst : Function.Injective (fun o => (geoSelfEdge (n := n) (m := m) o).1) :=
    geoRelayInjective
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  ·
    have hprevEdge : Function.Injective (geoPrevEdge u v) :=
      fun _ _ h => hprevFirst (congrArg Prod.fst h)
    have hselfEdge : Function.Injective (geoSelfEdge (n := n) (m := m)) :=
      fun _ _ h => hselfFirst (congrArg Prod.fst h)
    rw [geoFixedSplit u v, Finset.card_union_of_disjoint (geoFixedDisjoint u v),
      Finset.card_image_of_injective _ hprevEdge, Finset.card_image_of_injective _ hselfEdge]
    simp only [Finset.card_univ, Occ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  · refine Finset.disjoint_left.mpr ?_
    intro p hp hsw
    have hfirst := (geoFixedLevels u v hp).1
    have hswitch := (geoSwitchLevels hsw).1
    omega
  · intro e f hef
    refine Finset.disjoint_left.mpr ?_
    intro i hi hj
    simp only [sw, Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with hi | hi <;> rcases hj with hj | hj <;>
      exact hef (geoSwitchEndpoint (hi.symm.trans hj))
  · intro p hp
    have hinc := geoLinkIncreasing u v hp
    constructor
    · intro heq
      exact (Nat.ne_of_lt hinc) (congrArg geoLevel heq)
    · intro hrev
      have hdec : geoLevel p.2 < geoLevel p.1 := geoLinkIncreasing u v hrev
      exact (Nat.not_lt_of_ge hinc.le) hdec
  · intro i
    have hprev := geoImageDegree (geoPrevEdge u v) hprevFirst (geoPrevInjective u v)
      (fun a b heq => (Nat.ne_of_lt (geoPrevLevelPos u v b)) (congrArg geoLevel heq)) i
    have hself := geoImageDegree (geoSelfEdge (n := n) (m := m)) hselfFirst geoOccInjective
      (fun a b heq => (Nat.ne_of_lt (geoOccLevelPos (n := n) b)) (congrArg geoLevel heq)) i
    have hsw := geoImageDegree (sw (n := n) (m := m))
      (fun _ _ h => geoSwitchEndpoint h) (fun _ _ h => geoSwitchEndpoint h)
      (fun _ _ heq => (by decide : (2 : Nat) ≠ 3) (congrArg geoLevel heq)) i

    rw [links, geoFixedSplit u v, switches, Finset.filter_union, Finset.filter_union]
    refine (Finset.card_union_le _ _).trans ?_
    have hpair := Finset.card_union_le
      ((Finset.univ.image (geoPrevEdge u v)).filter (fun p => p.1 = i ∨ p.2 = i))
      ((Finset.univ.image (geoSelfEdge (n := n))).filter (fun p => p.1 = i ∨ p.2 = i))
    omega

end PEqualNP.Outside.L_lib_3143_aux

namespace PEqualNP.Outside.L_lib_3143_aux

theorem imposed_iff_port_eq {n m : Nat} (c : Site n m → Equiv.Perm Q)
    (p : Site n m × Site n m) : imposed c p ↔ c p.1 1 = c p.2 0 := by

  change (∀ j : Q, j ≠ 0 → c p.1 1 ≠ c p.2 j) ↔ c p.1 1 = c p.2 0
  constructor
  · intro h
    obtain ⟨j, hj⟩ := (c p.2).surjective (c p.1 1)
    by_cases hz : j = 0
    · simpa only [hz] using hj.symm
    · exact (h j hz hj.symm).elim
  · intro h j hj he
    have hz : (0 : Q) = j := (c p.2).injective (h.symm.trans he)
    exact hj hz.symm

private theorem semantics_fixed_mem {n m : Nat} (u v : Fin m → Fin n)
    (p : Site n m × Site n m) :
    p ∈ fixed u v ↔ ∃ o : Occ m, p = (relay o, prev u v o) ∨ p = (relay o, occ o) := by

  simp only [fixed, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]

private theorem semantics_prev_color {n m : Nat} (u v : Fin m → Fin n)
    (d : Fin n → Q) (c : Site n m → Equiv.Perm Q) (o : Occ m)
    (hBase : ∀ i, c (base i) 0 = d i)
    (hEarlier : ∀ p : Occ m, rank p < rank o → c (occ p) 0 = d (owner u v p)) :
    c (prev u v o) 0 = d (owner u v o) := by
  rcases prev_spec u v o with ⟨hPrev, _⟩ | ⟨p, hp, hPrev, _⟩
  · rw [hPrev]
    exact hBase _
  · obtain ⟨hOwner, hRank⟩ := preds_mem.mp hp
    rw [hPrev, ← hOwner]
    exact hEarlier p hRank

theorem actual_iff {n m : Nat} (u v : Fin m → Fin n) (x : Fin m → Bool)
    (d : Fin n → Q) (c : Site n m → Equiv.Perm Q) : Actual u v x d c ↔ Norm u v x d c := by
  unfold Actual Norm
  constructor
  · rintro ⟨hBase, hFixed, hSwitch⟩
    have hPrev (o : Occ m) : c (relay o) 1 = c (prev u v o) 0 := by
      have hMem : (relay o, prev u v o) ∈ fixed u v :=
        (semantics_fixed_mem u v _).mpr ⟨o, Or.inl rfl⟩
      exact (imposed_iff_port_eq c (relay o, prev u v o)).mp (hFixed _ hMem)
    have hOccLink (o : Occ m) : c (relay o) 1 = c (occ o) 0 := by
      have hMem : (relay o, occ o) ∈ fixed u v :=
        (semantics_fixed_mem u v _).mpr ⟨o, Or.inr rfl⟩
      exact (imposed_iff_port_eq c (relay o, occ o)).mp (hFixed _ hMem)
    have hByRank : ∀ k (o : Occ m), rank o = k → c (occ o) 0 = d (owner u v o) := by
      intro k

      refine Nat.strong_induction_on (motive := fun r =>
        ∀ o : Occ m, rank o = r → c (occ o) 0 = d (owner u v o)) k ?_
      intro r ih o ho
      rw [← hOccLink o, hPrev o]
      apply semantics_prev_color u v d c o hBase
      intro p hp
      have hp' : rank p < r := by simpa only [ho] using hp
      exact ih (rank p) hp' p rfl
    have hOcc (o : Occ m) : c (occ o) 0 = d (owner u v o) := hByRank (rank o) o rfl
    refine ⟨hBase, hOcc, fun o => (hOccLink o).trans (hOcc o), ?_⟩
    intro e he
    have hPort : c (occ (e, false)) 1 = c (occ (e, true)) 0 :=
      (imposed_iff_port_eq c (sw e)).mp (hSwitch e he)
    have hTarget : c (occ (e, true)) 0 = d (v e) := by
      simpa [owner] using hOcc (e, true)
    exact hPort.trans hTarget
  · rintro ⟨hBase, hOcc, hRelay, hSwitch⟩
    refine ⟨hBase, ?_, ?_⟩
    · intro p hp
      rcases (semantics_fixed_mem u v p).mp hp with ⟨o, rfl | rfl⟩
      · apply (imposed_iff_port_eq c (relay o, prev u v o)).mpr
        exact (hRelay o).trans (semantics_prev_color u v d c o hBase (fun p _ => hOcc p)).symm
      · apply (imposed_iff_port_eq c (relay o, occ o)).mpr
        exact (hRelay o).trans (hOcc o).symm
    · intro e he
      apply (imposed_iff_port_eq c (sw e)).mpr
      have hTarget : c (occ (e, true)) 0 = d (v e) := by
        simpa [owner] using hOcc (e, true)
      exact (hSwitch e he).trans hTarget.symm

end PEqualNP.Outside.L_lib_3143_aux

namespace PEqualNP.Outside.L_lib_3143_aux

open scoped BigOperators

private def normPerms : Finset (Equiv.Perm Q) := @Finset.univ _ fintypePerm

private theorem norm_onePortTable : ∀ r a : Q,
    (normPerms.filter (fun σ => σ r = a)).card = 2 := by
  decide +kernel

private theorem norm_twoPortTable : ∀ a b : Q, a ≠ b →
    (normPerms.filter (fun σ => σ 0 = a ∧ σ 1 = b)).card = 1 := by
  decide +kernel

private theorem norm_cardOne (r a : Q) :
    Fintype.card {σ : Equiv.Perm Q // σ r = a} = 2 := by
  calc
    _ = (normPerms.filter (fun σ => σ r = a)).card :=
      Fintype.card_of_subtype _ (fun σ => by simp [normPerms])
    _ = 2 := norm_onePortTable r a

private theorem norm_cardTwo (a b : Q) (h : a ≠ b) :
    Fintype.card {σ : Equiv.Perm Q // σ 0 = a ∧ σ 1 = b} = 1 := by
  calc
    _ = (normPerms.filter (fun σ => σ 0 = a ∧ σ 1 = b)).card :=
      Fintype.card_of_subtype _ (fun σ => by simp [normPerms])
    _ = 1 := norm_twoPortTable a b h

private theorem norm_countSubtype {α : Type} [Fintype α] (p : α → Prop)
    [Fintype {a // p a}] : count p = Fintype.card {a // p a} := by
  unfold count
  symm
  exact Fintype.card_of_subtype _ (fun a => by simp)

private def normLocal {n m : Nat} (u v : Fin m → Fin n) (x : Fin m → Bool)
    (d : Fin n → Q) : Site n m → Equiv.Perm Q → Prop
  | .inl i, σ => σ 0 = d i
  | .inr (o, true), σ => σ 1 = d (owner u v o)
  | .inr (o, false), σ =>
    match o.2 with
    | true => σ 0 = d (v o.1)
    | false => σ 0 = d (u o.1) ∧ (x o.1 = false → σ 1 = d (v o.1))

private theorem norm_local_iff {n m : Nat} (u v : Fin m → Fin n) (x : Fin m → Bool)
    (d : Fin n → Q) (c : Site n m → Equiv.Perm Q) :
    Norm u v x d c ↔ ∀ s, normLocal u v x d s (c s) := by
  constructor
  · rintro ⟨hb, ho, hr, hs⟩ (i | ⟨⟨e, t⟩, b⟩)
    · exact hb i
    · cases b
      · cases t
        · exact ⟨ho (e, false), hs e⟩
        · exact ho (e, true)
      · exact hr (e, t)
  · intro h
    refine ⟨fun i => h (base i), ?_, fun o => h (relay o), fun e => (h (occ (e, false))).2⟩
    rintro ⟨e, t⟩
    cases t
    · exact (h (occ (e, false))).1
    · exact h (occ (e, true))

theorem norm_count {n m : Nat} (u v : Fin m → Fin n) (x : Fin m → Bool) (d : Fin n → Q) :
    count (Norm u v x d) =
      if ∀ e : Fin m, x e = false → d (u e) ≠ d (v e) then
        2 ^ (n + 3 * m + (Finset.univ.filter (fun e => x e = true)).card)
      else 0 := by
  classical
  rw [norm_countSubtype (Norm u v x d)]
  by_cases h : ∀ e : Fin m, x e = false → d (u e) ≠ d (v e)
  · rw [if_pos h]
    let k (s : Site n m) := Fintype.card {σ // normLocal u v x d s σ}

    have hcount : Fintype.card {c // Norm u v x d c} = ∏ s, k s := by
      let assignments : {c // Norm u v x d c} ≃
          (∀ s : Site n m, {σ // normLocal u v x d s σ}) :=
        (Equiv.subtypeEquivRight (norm_local_iff u v x d)).trans Equiv.subtypePiEquivPi
      exact (Fintype.card_congr assignments).trans Fintype.card_pi
    have hb (i : Fin n) : k (Sum.inl i) = 2 := by
      let equiv : {σ // normLocal u v x d (Sum.inl i) σ} ≃ {σ : Equiv.Perm Q // σ 0 = d i} :=
        Equiv.subtypeEquivRight (fun _ => Iff.rfl)
      calc
        k (Sum.inl i) = Fintype.card {σ : Equiv.Perm Q // σ 0 = d i} :=
          Fintype.card_congr equiv
        _ = 2 := norm_cardOne _ _
    have hr (o : Occ m) : k (Sum.inr (o, true)) = 2 := by
      let equiv : {σ // normLocal u v x d (Sum.inr (o, true)) σ} ≃ {σ : Equiv.Perm Q // σ 1 = d (owner u v o)} :=
        Equiv.subtypeEquivRight (fun _ => Iff.rfl)
      calc
        k (Sum.inr (o, true)) = Fintype.card {σ : Equiv.Perm Q // σ 1 = d (owner u v o)} :=
          Fintype.card_congr equiv
        _ = 2 := norm_cardOne _ _
    have ht (e : Fin m) : k (Sum.inr ((e, true), false)) = 2 := by
      let equiv : {σ // normLocal u v x d (Sum.inr ((e, true), false)) σ} ≃ {σ : Equiv.Perm Q // σ 0 = d (v e)} :=
        Equiv.subtypeEquivRight (fun _ => Iff.rfl)
      calc
        k (Sum.inr ((e, true), false)) = Fintype.card {σ : Equiv.Perm Q // σ 0 = d (v e)} :=
          Fintype.card_congr equiv
        _ = 2 := norm_cardOne _ _
    have hs (e : Fin m) : k (Sum.inr ((e, false), false)) =
        if x e = true then 2 else 1 := by
      cases hx : x e
      · calc
          _ = Fintype.card {σ : Equiv.Perm Q // σ 0 = d (u e) ∧ σ 1 = d (v e)} :=
            Fintype.card_congr (Equiv.subtypeEquivRight (fun σ => by
              change (σ 0 = d (u e) ∧ (x e = false → σ 1 = d (v e))) ↔ _
              simp [hx]))
          _ = 1 := norm_cardTwo _ _ (h e hx)
          _ = _ := by decide
      · calc
          _ = Fintype.card {σ : Equiv.Perm Q // σ 0 = d (u e)} :=
            Fintype.card_congr (Equiv.subtypeEquivRight (fun σ => by
              change (σ 0 = d (u e) ∧ (x e = false → σ 1 = d (v e))) ↔ _
              simp [hx]))
          _ = 2 := norm_cardOne _ _
          _ = _ := by decide

    have hEdge (e : Fin m) :
        (∏ t : Bool, ∏ b : Bool, k (Sum.inr ((e, t), b))) =
          2 ^ 3 * (if x e = true then 2 else 1) := by
      rw [Fintype.prod_bool]
      rw [Fintype.prod_bool (fun b => k (Sum.inr ((e, true), b))),
        Fintype.prod_bool (fun b => k (Sum.inr ((e, false), b)))]
      simp only [hr, ht, hs, ← mul_assoc, show (2 : Nat) * 2 * 2 = 2 ^ 3 by decide]
    have hBaseProd : (∏ i : Fin n, k (Sum.inl i)) = 2 ^ n := by
      simp_rw [hb]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

    have hReleased : (∏ e : Fin m, if x e = true then (2 : Nat) else 1) =
        2 ^ (Finset.univ.filter (fun e => x e = true)).card := by
      rw [← Finset.prod_filter (s := Finset.univ) (fun e : Fin m => x e = true)
        (fun _ => (2 : Nat)), Finset.prod_const]
    have hEdgeProd : (∏ p : Occ m × Bool, k (Sum.inr p)) =
        2 ^ (3 * m + (Finset.univ.filter (fun e => x e = true)).card) := by
      rw [Fintype.prod_prod_type, Fintype.prod_prod_type]
      simp_rw [hEdge]
      rw [Finset.prod_mul_distrib, hReleased, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← pow_mul, ← pow_add]
    rw [hcount, Fintype.prod_sum_type, hBaseProd, hEdgeProd, ← pow_add, ← Nat.add_assoc]
  · rw [if_neg h]
    apply Fintype.card_eq_zero_iff.mpr
    refine ⟨fun c => h (fun e he heq => ?_)⟩
    have h0 : c.val (occ (e, false)) 0 = d (u e) := c.property.2.1 (e, false)
    have h1 : c.val (occ (e, false)) 1 = d (v e) := c.property.2.2.2 e he
    exact (by decide : (0 : Q) ≠ 1)
      ((c.val (occ (e, false))).injective (h0.trans (heq.trans h1.symm)))

end PEqualNP.Outside.L_lib_3143_aux

namespace PEqualNP.Outside.L_lib_3143_aux

private theorem final_card_of_mem {α β : Type} (e : α ≃ β)
    (s : Finset α) (t : Finset β) (h : ∀ a, e a ∈ t ↔ a ∈ s) :
    t.card = s.card := by
  have hmap : t = s.map e.toEmbedding := by
    apply Finset.ext
    intro b
    rw [Finset.mem_map_equiv]
    simpa only [Equiv.apply_symm_apply] using h (e.symm b)
  rw [hmap, Finset.card_map]

private theorem final_card_le_of_mem {α β : Type} (e : α ≃ β)
    {s : Finset α} {t : Finset β} {k : Nat}
    (hBound : s.card ≤ k) (h : ∀ a, e a ∈ t ↔ a ∈ s) : t.card ≤ k :=
  (final_card_of_mem e s t h).le.trans hBound

private theorem final_ite_congr {α : Type} {P : Prop} (d₁ d₂ : Decidable P)
    (a b z : α) (hab : a = b) :
    @ite α P d₁ a z = @ite α P d₂ b z := by
  subst b
  have hd : d₁ = d₂ := Subsingleton.elim _ _
  cases hd
  rfl

private theorem final_norm_count {n m : Nat} (u v : Fin m → Fin n)
    (x : Fin m → Bool) (d : Fin n → Q)
    (decider : Decidable (∀ e : Fin m, x e = false → d (u e) ≠ d (v e)))
    (released : Finset (Fin m)) (hReleased : ∀ e, e ∈ released ↔ x e = true) :
    count (Norm u v x d) =
      @ite Nat (∀ e : Fin m, x e = false → d (u e) ≠ d (v e)) decider
        (2 ^ (n + 3 * m + released.card)) 0 := by
  have h := norm_count u v x d
  exact h.trans (final_ite_congr _ _ _ _ _ (congrArg
    (fun s : Finset (Fin m) => 2 ^ (n + 3*m + s.card)) (by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hReleased])))

private theorem final_count_exact {n m : Nat} {A : Type} (u v : Fin m → Fin n)
    (x : Fin m → Bool) (d : Fin n → Q)
    (colors : (Site n m → Equiv.Perm Q) ≃ A) (s : Finset A)
    (verdict : Decidable (∀ e : Fin m, x e = false → d (u e) ≠ d (v e)))
    (released : Finset (Fin m))
    (hColors : ∀ c, colors c ∈ s ↔ Norm u v x d c)
    (hReleased : ∀ e, e ∈ released ↔ x e = true) :
    s.card = @ite Nat (∀ e : Fin m, x e = false → d (u e) ≠ d (v e)) verdict
      (2 ^ (n + 3*m + released.card)) 0 := by
  have h : s.card = count (Norm u v x d) := by
    unfold count
    refine final_card_of_mem colors _ _ ?_
    intro c
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hColors c
  exact h.trans (@final_norm_count n m u v x d verdict released hReleased)

end PEqualNP.Outside.L_lib_3143_aux

open PEqualNP.Outside.L_lib_3143_aux in
set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_3143 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ n m : Nat,
      let V := Fin n
      let E := Fin m
      let B := Fin (n + 4 * m)
      let Q := Fin 3
      let I := (Finset.univ : Finset E)
      ∀ u v : E → V,
        ∃ (base : V → B) (fixed : Finset (B × B)) (sw : E → B × B),
          Function.Injective base ∧ fixed.card = 4 * m ∧
          Disjoint fixed (I.image sw) ∧
          (∀ e f : E, e ≠ f →
            Disjoint ({(sw e).1, (sw e).2} : Finset B) ({(sw f).1, (sw f).2} : Finset B)) ∧
          let links := fixed ∪ I.image sw
          (∀ p ∈ links, p.1 ≠ p.2 ∧ (p.2, p.1) ∉ links) ∧
          (∀ i : B, (links.filter (fun p => p.1 = i ∨ p.2 = i)).card ≤ 3) ∧
          let imposed := fun (c : B → Equiv.Perm Q) (p : B × B) =>
            ∀ j : Q, j ≠ 0 → c p.1 1 ≠ c p.2 j
          ∀ (x : E → Bool) (d : V → Q),
            ((Finset.univ : Finset (B → Equiv.Perm Q)).filter (fun c =>
              (∀ i : V, c (base i) 0 = d i) ∧ (∀ p ∈ fixed, imposed c p) ∧
              ∀ e : E, x e = false → imposed c (sw e))).card =
            if ∀ e : E, x e = false → d (u e) ≠ d (v e) then
              2 ^ (n + 3 * m + (I.filter (fun e => x e = true)).card) else 0 := by
  dsimp only
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro n m u v
  let B := Fin (n + 4 * m)
  let index : Site n m ≃ B := Fintype.equivFinOfCardEq (by
    simpa only [Site, Occ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, Nat.mul_assoc] using
      congrArg (fun k : Nat => n + k) (Nat.mul_comm m 4))
  let edge := index.prodCongr index
  let base' : Fin n → B := fun i => index (base i)
  let fixed' : Finset (B × B) := (fixed u v).map edge.toEmbedding
  let sw' : Fin m → B × B := fun e => edge (sw e)
  have hSwitch : (Finset.univ : Finset (Fin m)).image sw' =
      (switches (n := n) (m := m)).map edge.toEmbedding := by
    apply Finset.ext
    intro p
    simp only [switches, Finset.mem_map, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨e, he⟩
      exact ⟨sw e, ⟨e, rfl⟩, he⟩
    · rintro ⟨q, ⟨e, rfl⟩, he⟩
      exact ⟨e, he⟩
  have hLinks : fixed' ∪ (Finset.univ : Finset (Fin m)).image sw' =
      (links u v).map edge.toEmbedding := by
    rw [hSwitch]
    apply Finset.ext
    intro p
    simp only [fixed', links, Finset.mem_map_equiv, Finset.mem_union]
  have hLinkMem (p : Site n m × Site n m) :
      edge p ∈ fixed' ∪ (Finset.univ : Finset (Fin m)).image sw' ↔ p ∈ links u v := by
    rw [hLinks]
    exact Finset.mem_map' edge.toEmbedding
  obtain ⟨hFixed, hDisj, hSep, hOrient, hDegree⟩ := geometry u v
  refine ⟨base', fixed', sw', ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact Sum.inl.inj (index.injective hij)
  · exact (Finset.card_map edge.toEmbedding).trans hFixed
  · rw [hSwitch]
    exact (Finset.disjoint_map edge.toEmbedding).2 hDisj
  · intro e f hef
    apply Finset.disjoint_left.mpr
    intro i hi hj
    apply (Finset.disjoint_left.mp (hSep e f hef)) (a := index.symm i)
    · simpa only [Finset.mem_insert, Finset.mem_singleton, Equiv.symm_apply_eq, sw', edge,
        Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd] using hi
    · simpa only [Finset.mem_insert, Finset.mem_singleton, Equiv.symm_apply_eq, sw', edge,
        Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd] using hj
  · refine ⟨?_, ?_, ?_⟩
    · intro q hq
      obtain ⟨p, rfl⟩ := edge.surjective q
      obtain ⟨hne, hrev⟩ := hOrient p ((hLinkMem p).1 hq)
      exact ⟨fun h => hne (index.injective h), fun h => hrev ((hLinkMem (p.2, p.1)).1 h)⟩
    · intro j
      obtain ⟨i, rfl⟩ := index.surjective j
      refine final_card_le_of_mem edge (hDegree i) ?_
      intro p
      simp only [Finset.mem_filter, hLinkMem]
      change (p ∈ links u v ∧ (index p.1 = index i ∨ index p.2 = index i)) ↔
        (p ∈ links u v ∧ (p.1 = i ∨ p.2 = i))
      simp only [Equiv.apply_eq_iff_eq]
    · intro x d
      let valid : (B → Equiv.Perm Q) → Prop := fun c =>
        let rel := fun p : B × B => ∀ j : Q, j ≠ 0 → c p.1 1 ≠ c p.2 j
        (∀ i, c (base' i) 0 = d i) ∧ (∀ p ∈ fixed', rel p) ∧
          ∀ e, x e = false → rel (sw' e)
      have pull (c : B → Equiv.Perm Q) :
          valid c ↔ Actual u v x d (fun i => c (index i)) := by
        unfold valid Actual
        constructor
        · rintro ⟨hb, hf, hs⟩
          refine ⟨hb, ?_, hs⟩
          intro p hp
          exact hf (edge p) (Finset.mem_map_of_mem edge.toEmbedding hp)
        · rintro ⟨hb, hf, hs⟩
          refine ⟨hb, ?_, hs⟩
          intro p hp
          change p ∈ (fixed u v).map edge.toEmbedding at hp
          obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
          exact hf q hq
      let colors : (Site n m → Equiv.Perm Q) ≃ (B → Equiv.Perm Q) :=
        Equiv.arrowCongr index (Equiv.refl (Equiv.Perm Q))
      have pull_colors (c : Site n m → Equiv.Perm Q) :
          (fun i => colors c (index i)) = c := by
        funext i
        change c (index.symm (index i)) = c i
        rw [Equiv.symm_apply_apply]
      refine final_count_exact u v x d colors _ _ _ ?_ ?_
      · intro c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change valid (colors c) ↔ Norm u v x d c
        rw [pull, pull_colors]
        exact actual_iff u v x d c
      · intro e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
