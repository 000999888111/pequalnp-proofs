import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_487

section GraphHelpers

variable {n : ℕ}

private def degIn (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (A : Finset (Fin n)) (v : Fin n) : ℕ :=
  (A.filter (fun w => H.Adj v w)).card

private def ReachIn (H : SimpleGraph (Fin n)) (A : Finset (Fin n)) : Fin n → Fin n → Prop :=
  Relation.ReflTransGen (fun a b => a ∈ A ∧ b ∈ A ∧ H.Adj a b)

private def Conn (H : SimpleGraph (Fin n)) (A : Finset (Fin n)) : Prop :=
  A.Nonempty ∧ ∀ u ∈ A, ∀ v ∈ A, ReachIn H A u v

private def ListColorable (H : SimpleGraph (Fin n)) (A : Finset (Fin n)) (L : Fin n → Finset (Fin 3)) : Prop :=
  ∃ c : Fin n → Fin 3, (∀ v ∈ A, c v ∈ L v) ∧ ∀ u ∈ A, ∀ v ∈ A, H.Adj u v → c u ≠ c v

private def IsK4 (H : SimpleGraph (Fin n)) (A : Finset (Fin n)) : Prop :=
  A.card = 4 ∧ ∀ u ∈ A, ∀ v ∈ A, u ≠ v → H.Adj u v

private lemma reachIn_symm {H : SimpleGraph (Fin n)} {A : Finset (Fin n)} {u v : Fin n}
    (h : ReachIn H A u v) : ReachIn H A v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, hstep.2.2.symm⟩ ih

private lemma reachIn_mono {H H' : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
    (hAB : A ⊆ B) (hHH : ∀ u v, H.Adj u v → H'.Adj u v) {u v : Fin n}
    (h : ReachIn H A u v) : ReachIn H' B u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.tail ih ⟨hAB hstep.1, hAB hstep.2.1, hHH _ _ hstep.2.2⟩

private lemma reachIn_mem_right {H : SimpleGraph (Fin n)} {A : Finset (Fin n)} {u v : Fin n}
    (hu : u ∈ A) (h : ReachIn H A u v) : v ∈ A := by
  induction h with
  | refl => exact hu
  | tail _ hstep _ => exact hstep.2.1

private lemma reachIn_step {H : SimpleGraph (Fin n)} {A : Finset (Fin n)} {u v : Fin n}
    (hu : u ∈ A) (hv : v ∈ A) (huv : H.Adj u v) : ReachIn H A u v :=
  Relation.ReflTransGen.single ⟨hu, hv, huv⟩

private lemma degIn_mono {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    {A B : Finset (Fin n)} (hAB : A ⊆ B) (v : Fin n) :
    degIn H A v ≤ degIn H B v := by
  apply Finset.card_le_card
  intro w hw
  simp only [Finset.mem_filter] at hw ⊢
  exact ⟨hAB hw.1, hw.2⟩

private lemma degIn_erase_adj {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    {A : Finset (Fin n)} {r u : Fin n} (hr : r ∈ A) (hru : H.Adj r u) :
    degIn H (A.erase r) u + 1 = degIn H A u := by
  have hmem : r ∈ A.filter (fun w => H.Adj u w) := Finset.mem_filter.mpr ⟨hr, hru.symm⟩
  have heq : (A.erase r).filter (fun w => H.Adj u w) = (A.filter (fun w => H.Adj u w)).erase r := by
    ext w
    simp [Finset.mem_filter, Finset.mem_erase]
    tauto
  unfold degIn
  rw [heq, Finset.card_erase_add_one hmem]

private lemma degIn_erase_not_adj {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    {A : Finset (Fin n)} {r u : Fin n} (hru : ¬ H.Adj r u) :
    degIn H (A.erase r) u = degIn H A u := by
  unfold degIn
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hw⟩, hadj⟩; exact ⟨hw, hadj⟩
  · rintro ⟨hw, hadj⟩
    refine ⟨⟨?_, hw⟩, hadj⟩
    rintro rfl
    exact hru hadj.symm

private noncomputable def comp (H : SimpleGraph (Fin n)) (B : Finset (Fin n)) (u : Fin n) : Finset (Fin n) := by
  classical
  exact B.filter (fun v => ReachIn H B u v)

private lemma mem_comp_iff {H : SimpleGraph (Fin n)} {B : Finset (Fin n)} {u v : Fin n} :
    v ∈ comp H B u ↔ v ∈ B ∧ ReachIn H B u v := by
  classical
  simp [comp]

private lemma self_mem_comp {H : SimpleGraph (Fin n)} {B : Finset (Fin n)} {u : Fin n} (hu : u ∈ B) :
    u ∈ comp H B u :=
  mem_comp_iff.mpr ⟨hu, Relation.ReflTransGen.refl⟩

private lemma comp_subset {H : SimpleGraph (Fin n)} {B : Finset (Fin n)} {u : Fin n} :
    comp H B u ⊆ B := by
  intro v hv
  exact (mem_comp_iff.mp hv).1

private lemma comp_eq_of_reach {H : SimpleGraph (Fin n)} {B : Finset (Fin n)} {u v : Fin n}
    (h : ReachIn H B u v) : comp H B u = comp H B v := by
  ext w
  simp only [mem_comp_iff]
  constructor
  · rintro ⟨hw, huw⟩; exact ⟨hw, Relation.ReflTransGen.trans (reachIn_symm h) huw⟩
  · rintro ⟨hw, hvw⟩; exact ⟨hw, Relation.ReflTransGen.trans h hvw⟩

private lemma comp_eq_of_adj {H : SimpleGraph (Fin n)} {B : Finset (Fin n)} {u v : Fin n}
    (hu : u ∈ B) (hv : v ∈ B) (huv : H.Adj u v) : comp H B u = comp H B v :=
  comp_eq_of_reach (reachIn_step hu hv huv)

private lemma comp_conn {H : SimpleGraph (Fin n)} {B : Finset (Fin n)} {u : Fin n} (hu : u ∈ B) :
    Conn H (comp H B u) := by
  refine ⟨⟨u, self_mem_comp hu⟩, fun a ha b hb => ?_⟩
  have ha' := mem_comp_iff.mp ha
  have hb' := mem_comp_iff.mp hb
  have hab : ReachIn H B a b := Relation.ReflTransGen.trans (reachIn_symm ha'.2) hb'.2
  have lift : ∀ {x y}, ReachIn H B u x → ReachIn H B x y → ReachIn H (comp H B u) x y := by
    intro x y hux hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail hxz hstep ih =>
      rename_i z w
      have huz : ReachIn H B u z := Relation.ReflTransGen.trans hux hxz
      have huw : ReachIn H B u w := Relation.ReflTransGen.tail huz hstep
      exact Relation.ReflTransGen.tail ih
        ⟨mem_comp_iff.mpr ⟨hstep.1, huz⟩, mem_comp_iff.mpr ⟨hstep.2.1, huw⟩, hstep.2.2⟩
  exact lift ha'.2 hab

private lemma reach_last_exit {H : SimpleGraph (Fin n)} {A : Finset (Fin n)} {r u : Fin n}
    (hu : u ∈ A.erase r) (hru : ReachIn H A r u) :
    ∃ w ∈ A.erase r, H.Adj r w ∧ ReachIn H (A.erase r) w u := by
  have hur : u ≠ r := (Finset.mem_erase.mp hu).1
  induction hru with
  | refl => exact (hur rfl).elim
  | tail hrx hstep ih =>
    rename_i x y
    have hyA : y ∈ A := hstep.2.1
    by_cases hxr : x = r
    · subst hxr
      exact ⟨y, hu, hstep.2.2, Relation.ReflTransGen.refl⟩
    · have hxE : x ∈ A.erase r := Finset.mem_erase.mpr ⟨hxr, hstep.1⟩
      obtain ⟨w, hwE, hrw, hwx⟩ := ih hxE hxr
      exact ⟨w, hwE, hrw, Relation.ReflTransGen.tail hwx ⟨hxE, hu, hstep.2.2⟩⟩

private lemma comp_erase_has_nbr {H : SimpleGraph (Fin n)} {A : Finset (Fin n)} {r u : Fin n}
    (hconn : Conn H A) (hr : r ∈ A) (hu : u ∈ A.erase r) :
    ∃ w ∈ comp H (A.erase r) u, H.Adj r w := by
  obtain ⟨w, hwE, hrw, hwu⟩ := reach_last_exit hu (hconn.2 r hr u (Finset.mem_erase.mp hu).2)
  exact ⟨w, mem_comp_iff.mpr ⟨hwE, reachIn_symm hwu⟩, hrw⟩

private lemma listColorable_of_comps {H : SimpleGraph (Fin n)} {B : Finset (Fin n)}
    {L : Fin n → Finset (Fin 3)}
    (h : ∀ u ∈ B, ListColorable H (comp H B u) L) : ListColorable H B L := by
  classical
  let colOf : Finset (Fin n) → Fin n → Fin 3 := fun C =>
    if hC : ListColorable H C L then Classical.choose hC else fun _ => 0
  refine ⟨fun u => colOf (comp H B u) u, fun u hu => ?_, fun u hu v hv huv => ?_⟩
  · have hc : ListColorable H (comp H B u) L := h u hu
    simp only [colOf, dif_pos hc]
    exact (Classical.choose_spec hc).1 u (self_mem_comp hu)
  · have heq : comp H B u = comp H B v := comp_eq_of_adj hu hv huv
    have hc : ListColorable H (comp H B u) L := h u hu
    dsimp only
    rw [← heq]
    simp only [colOf, dif_pos hc]
    exact (Classical.choose_spec hc).2 u (self_mem_comp hu) v (heq ▸ self_mem_comp hv) huv

private lemma greedy_of_slack_aux :
    ∀ (m : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
      (A : Finset (Fin n)) (L : Fin n → Finset (Fin 3)),
      A.card ≤ m → Conn H A →
      (∀ v ∈ A, degIn H A v ≤ (L v).card) →
      (∃ r ∈ A, degIn H A r < (L r).card) →
      ListColorable H A L := by
  intro m
  induction m with
  | zero =>
    intro H _ A L hm hconn _ _
    have := Finset.card_pos.mpr hconn.1
    omega
  | succ m ih =>
    intro H _ A L hm hconn hdeg ⟨r, hr, hslack⟩
    classical
    have hcomp : ∀ u ∈ A.erase r, ListColorable H (comp H (A.erase r) u) L := by
      intro u hu
      set C := comp H (A.erase r) u
      have hCsub : C ⊆ A.erase r := comp_subset
      have hCsubA : C ⊆ A := hCsub.trans (Finset.erase_subset r A)
      have hCcard : C.card ≤ m := by
        have h1 := Finset.card_le_card hCsub
        rw [Finset.card_erase_of_mem hr] at h1
        omega
      obtain ⟨w, hwC, hrw⟩ := comp_erase_has_nbr hconn hr hu
      have hwdeg : degIn H C w < (L w).card := by
        have h1 : degIn H C w ≤ degIn H (A.erase r) w := degIn_mono hCsub w
        have h2 : degIn H (A.erase r) w + 1 = degIn H A w := degIn_erase_adj hr hrw
        have h3 : degIn H A w ≤ (L w).card := hdeg w (hCsubA hwC)
        omega
      exact ih H C L hCcard (comp_conn hu)
        (fun v hv => (degIn_mono hCsubA v).trans (hdeg v (hCsubA hv)))
        ⟨w, hwC, hwdeg⟩
    obtain ⟨c0, hc0L, hc0P⟩ := listColorable_of_comps hcomp
    let used : Finset (Fin 3) := (A.filter (fun w => H.Adj r w)).image c0
    have hused : used.card ≤ degIn H A r := Finset.card_image_le
    have hdiff : (L r \ used).Nonempty := by
      rw [← Finset.card_pos]
      have h1 := Finset.card_sdiff_add_card_inter (L r) used
      have h2 : (L r ∩ used).card ≤ used.card := Finset.card_le_card Finset.inter_subset_right
      omega
    obtain ⟨cr, hcr⟩ := hdiff
    have hcrL : cr ∈ L r := (Finset.mem_sdiff.mp hcr).1
    have hcrU : cr ∉ used := (Finset.mem_sdiff.mp hcr).2
    refine ⟨fun v => if v = r then cr else c0 v, fun v hv => ?_, fun u hu v hv huv => ?_⟩
    · by_cases hvr : v = r
      · subst hvr; simp [hcrL]
      · simp [hvr, hc0L v (Finset.mem_erase.mpr ⟨hvr, hv⟩)]
    · by_cases hur : u = r
      · subst hur
        have hvr : v ≠ u := fun h => H.loopless.irrefl u (h ▸ huv)
        simp only [ite_true, if_neg hvr]
        intro heq
        apply hcrU
        exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, huv⟩, heq.symm⟩
      · by_cases hvr : v = r
        · subst hvr
          simp only [if_neg hur, ite_true]
          intro heq
          apply hcrU
          exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, huv.symm⟩, heq⟩
        · simp only [if_neg hur, if_neg hvr]
          exact hc0P u (Finset.mem_erase.mpr ⟨hur, hu⟩) v (Finset.mem_erase.mpr ⟨hvr, hv⟩) huv

private lemma greedy_of_slack {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    {A : Finset (Fin n)} {L : Fin n → Finset (Fin 3)}
    (hconn : Conn H A) (hdeg : ∀ v ∈ A, degIn H A v ≤ (L v).card)
    (hslack : ∃ r ∈ A, degIn H A r < (L r).card) : ListColorable H A L :=
  greedy_of_slack_aux A.card H A L le_rfl hconn hdeg hslack

private lemma shortcut_remove_comp {H : SimpleGraph (Fin n)} {B : Finset (Fin n)}
    {y : Fin n} (hconn : Conn H B) (hy : y ∈ B) {C : Finset (Fin n)}
    (hCcomp : ∃ u ∈ B.erase y, C = comp H (B.erase y) u) :
    Conn H (B \ C) := by
  obtain ⟨u0, hu0, rfl⟩ := hCcomp
  set C := comp H (B.erase y) u0
  have hyC : y ∉ C := fun h => (Finset.mem_erase.mp (mem_comp_iff.mp h).1).1 rfl
  have hyBC : y ∈ B \ C := Finset.mem_sdiff.mpr ⟨hy, hyC⟩
  have hnoEdge : ∀ a ∈ C, ∀ b ∈ B \ C, H.Adj a b → b = y := by
    intro a ha b hb hab
    by_contra hby
    have hbE : b ∈ B.erase y := Finset.mem_erase.mpr ⟨hby, (Finset.mem_sdiff.mp hb).1⟩
    have hbC : b ∈ C := mem_comp_iff.mpr ⟨hbE, Relation.ReflTransGen.tail (mem_comp_iff.mp ha).2
      ⟨(mem_comp_iff.mp ha).1, hbE, hab⟩⟩
    exact (Finset.mem_sdiff.mp hb).2 hbC
  have toY : ∀ a ∈ B \ C, ReachIn H (B \ C) y a := by
    intro a ha
    have hya : ReachIn H B y a := hconn.2 y hy a (Finset.mem_sdiff.mp ha).1
    have lift : ∀ {x}, ReachIn H B y x → x ∈ B \ C → ReachIn H (B \ C) y x := by
      intro x hyx hxBC
      induction hyx with
      | refl => exact Relation.ReflTransGen.refl
      | tail hyz hstep ih =>
        rename_i z w
        by_cases hzC : z ∈ C
        · have hwy : w = y := hnoEdge z hzC w hxBC hstep.2.2
          subst hwy
          exact Relation.ReflTransGen.refl
        · have hzBC : z ∈ B \ C := Finset.mem_sdiff.mpr ⟨hstep.1, hzC⟩
          exact Relation.ReflTransGen.tail (ih hzBC) ⟨hzBC, hxBC, hstep.2.2⟩
    exact lift hya ha
  refine ⟨⟨y, hyBC⟩, fun a ha b hb => Relation.ReflTransGen.trans (reachIn_symm (toY a ha)) (toY b hb)⟩

private lemma reach_in_comp_union {H : SimpleGraph (Fin n)} {B : Finset (Fin n)}
    {y z p : Fin n} (hconn : Conn H B) (hy : y ∈ B) {C : Finset (Fin n)}
    (hu0 : ∃ u0 ∈ B.erase y, C = comp H (B.erase y) u0)
    (hz : z ∈ C) (hp : p ∈ C.erase z)
    (hmin : ∀ w ∈ C, ∀ q ∈ B.erase w, comp H (B.erase w) q ⊆ C.erase w → False) :
    ReachIn H ((C ∪ {y}).erase z) p y := by
  obtain ⟨u0, hu0E, rfl⟩ := hu0
  set C := comp H (B.erase y) u0
  have hpC : p ∈ C := (Finset.mem_erase.mp hp).2
  have hpz : p ≠ z := (Finset.mem_erase.mp hp).1
  have hpB : p ∈ B := (Finset.mem_erase.mp (mem_comp_iff.mp hpC).1).2
  have hzB : z ∈ B := (Finset.mem_erase.mp (mem_comp_iff.mp hz).1).2
  have hzy : z ≠ y := (Finset.mem_erase.mp (mem_comp_iff.mp hz).1).1
  have hpEz : p ∈ B.erase z := Finset.mem_erase.mpr ⟨hpz, hpB⟩
  have hsub_fail : ¬ comp H (B.erase z) p ⊆ C.erase z := fun h => hmin z hz p hpEz h
  have hyReach : ReachIn H (B.erase z) p y := by
    by_contra hny
    apply hsub_fail
    intro w hw
    have hw' := mem_comp_iff.mp hw
    have hwz : w ≠ z := (Finset.mem_erase.mp hw'.1).1
    have hwB : w ∈ B := (Finset.mem_erase.mp hw'.1).2
    have hwy : w ≠ y := fun h => hny (h ▸ hw'.2)
    have hlift : ∀ {q}, ReachIn H (B.erase z) p q → q ∈ C := by
      intro q hpq
      induction hpq with
      | refl => exact hpC
      | tail hpr hstep ih =>
        rename_i r s
        have hrC : r ∈ C := ih
        have hsne : s ≠ y := fun h => hny (h ▸ Relation.ReflTransGen.tail hpr hstep)
        have hsEy : s ∈ B.erase y := Finset.mem_erase.mpr ⟨hsne, (Finset.mem_erase.mp hstep.2.1).2⟩
        exact mem_comp_iff.mpr ⟨hsEy, Relation.ReflTransGen.tail (mem_comp_iff.mp hrC).2
          ⟨(mem_comp_iff.mp hrC).1, hsEy, hstep.2.2⟩⟩
    exact Finset.mem_erase.mpr ⟨hwz, hlift hw'.2⟩
  have hnoOut : ∀ a ∈ C, ∀ b ∈ B, H.Adj a b → b ∈ C ∪ {y} := by
    intro a ha b hb hab
    by_cases hby : b = y
    · subst hby; simp
    · apply Finset.mem_union_left
      have hbE : b ∈ B.erase y := Finset.mem_erase.mpr ⟨hby, hb⟩
      exact mem_comp_iff.mpr ⟨hbE, Relation.ReflTransGen.tail (mem_comp_iff.mp ha).2
        ⟨(mem_comp_iff.mp ha).1, hbE, hab⟩⟩
  have hinv : ∀ {q}, ReachIn H (B.erase z) p q →
      (q ∈ C ∧ ReachIn H ((C ∪ {y}).erase z) p q) ∨ ReachIn H ((C ∪ {y}).erase z) p y := by
    intro q hpq
    induction hpq with
    | refl => exact Or.inl ⟨hpC, Relation.ReflTransGen.refl⟩
    | @tail a b _ hstep ih =>
      rcases ih with ⟨haC, hpa⟩ | hpy
      · have haD : a ∈ (C ∪ {y}).erase z :=
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hstep.1).1, Finset.mem_union_left _ haC⟩
        have hbB : b ∈ B := (Finset.mem_erase.mp hstep.2.1).2
        rcases Finset.mem_union.mp (hnoOut a haC b hbB hstep.2.2) with hbC | hby
        · have hbD : b ∈ (C ∪ {y}).erase z :=
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hstep.2.1).1, Finset.mem_union_left _ hbC⟩
          exact Or.inl ⟨hbC, Relation.ReflTransGen.tail hpa ⟨haD, hbD, hstep.2.2⟩⟩
        · have hby' : b = y := Finset.mem_singleton.mp hby
          subst hby'
          have hyD : b ∈ (C ∪ {b}).erase z :=
            Finset.mem_erase.mpr ⟨hzy.symm, Finset.mem_union_right _ (Finset.mem_singleton_self b)⟩
          exact Or.inr (Relation.ReflTransGen.tail hpa ⟨haD, hyD, hstep.2.2⟩)
      · exact Or.inr hpy
  rcases hinv hyReach with ⟨hyC, _⟩ | hpy
  · exact ((Finset.mem_erase.mp (mem_comp_iff.mp hyC).1).1 rfl).elim
  · exact hpy

private lemma two_conn_of_no_bridge {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    {A : Finset (Fin n)} (hconn : Conn H A)
    (hdeg : ∀ v ∈ A, degIn H A v ≤ 3)
    (hnob : ∀ u ∈ A, ∀ v ∈ A, H.Adj u v → ReachIn (H.deleteEdges {s(u, v)}) A u v) :
    ∀ x ∈ A, 2 ≤ A.card → Conn H (A.erase x) := by
  intro x hx hcard
  have hne : (A.erase x).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hx]; omega
  refine ⟨hne, fun u hu v hv => ?_⟩
  by_contra hnuv
  set C1 := comp H (A.erase x) u
  set C2 := comp H (A.erase x) v
  have hdisj : Disjoint C1 C2 := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    exact hnuv (Relation.ReflTransGen.trans (mem_comp_iff.mp hw1).2 (reachIn_symm (mem_comp_iff.mp hw2).2))
  let N1 := C1.filter (fun w => H.Adj x w)
  let N2 := C2.filter (fun w => H.Adj x w)
  have hN1ne : N1.Nonempty := by
    obtain ⟨w, hwC, hxw⟩ := comp_erase_has_nbr hconn hx hu
    exact ⟨w, Finset.mem_filter.mpr ⟨hwC, hxw⟩⟩
  have hN2ne : N2.Nonempty := by
    obtain ⟨w, hwC, hxw⟩ := comp_erase_has_nbr hconn hx hv
    exact ⟨w, Finset.mem_filter.mpr ⟨hwC, hxw⟩⟩
  have hN12disj : Disjoint N1 N2 :=
    Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj
  have hNsub : N1 ∪ N2 ⊆ A.filter (fun w => H.Adj x w) := by
    intro w hw
    rcases Finset.mem_union.mp hw with hw1 | hw2
    · have h1 := Finset.mem_filter.mp hw1
      exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (mem_comp_iff.mp h1.1).1).2, h1.2⟩
    · have h2 := Finset.mem_filter.mp hw2
      exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (mem_comp_iff.mp h2.1).1).2, h2.2⟩
  have hsum : N1.card + N2.card ≤ 3 := by
    have h1 := Finset.card_le_card hNsub
    rw [Finset.card_union_of_disjoint hN12disj] at h1
    exact h1.trans (hdeg x hx)
  have h1pos : 0 < N1.card := Finset.card_pos.mpr hN1ne
  have h2pos : 0 < N2.card := Finset.card_pos.mpr hN2ne
  have kill_single : ∀ (C : Finset (Fin n)) (u0 : Fin n), u0 ∈ A.erase x → C = comp H (A.erase x) u0 →
      (C.filter (fun w => H.Adj x w)).card = 1 → False := by
    intro C u0 hu0 rfl h1c
    obtain ⟨w0, hw0⟩ := Finset.card_eq_one.mp h1c
    have hw0mem : w0 ∈ (comp H (A.erase x) u0).filter (fun w => H.Adj x w) := by rw [hw0]; simp
    have hw0C : w0 ∈ comp H (A.erase x) u0 := (Finset.mem_filter.mp hw0mem).1
    have hxw0 : H.Adj x w0 := (Finset.mem_filter.mp hw0mem).2
    have hw0A : w0 ∈ A := (Finset.mem_erase.mp (mem_comp_iff.mp hw0C).1).2
    have hreach := hnob x hx w0 hw0A hxw0
    have hstay : ∀ {q}, ReachIn (H.deleteEdges {s(x, w0)}) A w0 q → q ≠ x := by
      intro q hq
      have hsub : ∀ {t}, ReachIn (H.deleteEdges {s(x, w0)}) A w0 t → t ∈ comp H (A.erase x) u0 := by
        intro t ht
        induction ht with
        | refl => exact hw0C
        | @tail a b _ hstep ih =>
          have haC : a ∈ comp H (A.erase x) u0 := ih
          have hab : H.Adj a b := (SimpleGraph.deleteEdges_adj.mp hstep.2.2).1
          have habne : s(a, b) ≠ s(x, w0) := by
            intro heq
            exact (SimpleGraph.deleteEdges_adj.mp hstep.2.2).2 (Set.mem_singleton_iff.mpr heq)
          have hbx : b ≠ x := by
            intro hbx
            have haN : a ∈ (comp H (A.erase x) u0).filter (fun w => H.Adj x w) :=
              Finset.mem_filter.mpr ⟨haC, (hbx ▸ hab).symm⟩
            rw [hw0, Finset.mem_singleton] at haN
            subst haN
            rw [hbx] at habne
            exact habne Sym2.eq_swap
          have hbE : b ∈ A.erase x := Finset.mem_erase.mpr ⟨hbx, hstep.2.1⟩
          exact mem_comp_iff.mpr ⟨hbE, Relation.ReflTransGen.tail (mem_comp_iff.mp haC).2
            ⟨(mem_comp_iff.mp haC).1, hbE, hab⟩⟩
      intro heq
      have hxC := hsub hq
      rw [heq] at hxC
      exact (Finset.mem_erase.mp (mem_comp_iff.mp hxC).1).1 rfl
    exact hstay (reachIn_symm hreach) rfl
  rcases le_or_gt N1.card 1 with hle1 | hgt1
  · exact kill_single C1 u hu rfl (by change N1.card = 1; omega)
  · exact kill_single C2 v hv rfl (by change N2.card = 1; omega)

private lemma exists_deg3_in_2cut {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    {A : Finset (Fin n)} (h2c : ∀ x ∈ A, Conn H (A.erase x))
    (hdeg : ∀ v ∈ A, 2 ≤ degIn H A v ∧ degIn H A v ≤ 3)
    (h3 : ∃ v ∈ A, degIn H A v = 3)
    (hnot3 : ∃ x ∈ A, ∃ y ∈ A.erase x, ¬ Conn H ((A.erase x).erase y)) :
    ∃ x ∈ A, degIn H A x = 3 ∧ ∃ y ∈ A.erase x, ¬ Conn H ((A.erase x).erase y) := by
  classical
  by_contra hno
  push_neg at hno
  let cands : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun C =>
      ∃ x ∈ A, ∃ y ∈ A.erase x, ∃ v ∈ C, degIn H A v = 3 ∧
        ¬ Conn H ((A.erase x).erase y) ∧ ∃ u ∈ (A.erase x).erase y, C = comp H ((A.erase x).erase y) u
  have hcne : cands.Nonempty := by
    obtain ⟨x0, hx0, y0, hy0, hdisc⟩ := hnot3
    obtain ⟨v0, hv0A, hv03⟩ := h3
    have hx02 : degIn H A x0 = 2 := by
      have h1 := hdeg x0 hx0
      have h2 : degIn H A x0 ≠ 3 := fun h3x => hdisc (hno x0 hx0 h3x y0 hy0)
      omega
    have hy0A : y0 ∈ A := (Finset.mem_erase.mp hy0).2
    have hy02 : degIn H A y0 = 2 := by
      have h1 := hdeg y0 hy0A
      have h2 : degIn H A y0 ≠ 3 := by
        intro h3y
        have hx0E : x0 ∈ A.erase y0 := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy0).1.symm, hx0⟩
        have hswap : (A.erase y0).erase x0 = (A.erase x0).erase y0 := Finset.erase_right_comm
        exact hdisc (hswap ▸ hno y0 hy0A h3y x0 hx0E)
      omega
    have hv0xy : v0 ∈ (A.erase x0).erase y0 := by
      refine Finset.mem_erase.mpr ⟨fun h => by subst h; omega, Finset.mem_erase.mpr ⟨fun h => by subst h; omega, hv0A⟩⟩
    refine ⟨comp H ((A.erase x0).erase y0) v0, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      x0, hx0, y0, hy0, v0, self_mem_comp hv0xy, hv03, hdisc, v0, hv0xy, rfl⟩⟩
  obtain ⟨C, hCmem, hCmin⟩ := Finset.exists_min_image cands Finset.card hcne
  obtain ⟨x, hxA, y, hyE, v, hvC, hv3, hdisc, u0, hu0, rfl⟩ := (Finset.mem_filter.mp hCmem).2
  set B := (A.erase x).erase y
  set C := comp H B u0
  have hyA : y ∈ A := (Finset.mem_erase.mp hyE).2
  have hyx : y ≠ x := (Finset.mem_erase.mp hyE).1
  have hx2 : degIn H A x = 2 := by
    have h1 := hdeg x hxA
    have h2 : degIn H A x ≠ 3 := fun h => hdisc (hno x hxA h y hyE)
    omega
  have hConnAy : Conn H (A.erase y) := h2c y hyA
  have hxAy : x ∈ A.erase y := Finset.mem_erase.mpr ⟨hyx.symm, hxA⟩
  have hB_eq : (A.erase y).erase x = B := Finset.erase_right_comm
  have hBne : B.Nonempty := ⟨u0, hu0⟩
  have hCnotAll : ∃ w ∈ B, w ∉ C := by
    by_contra hall
    push_neg at hall
    apply hdisc
    refine ⟨hBne, fun a ha b hb => ?_⟩
    have haC := mem_comp_iff.mp (hall a ha)
    have hbC := mem_comp_iff.mp (hall b hb)
    exact Relation.ReflTransGen.trans (reachIn_symm haC.2) hbC.2
  obtain ⟨w0, hw0B, hw0nC⟩ := hCnotAll
  set C2 := comp H B w0
  have hdisj : Disjoint C C2 := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    apply hw0nC
    exact mem_comp_iff.mpr ⟨hw0B, Relation.ReflTransGen.trans (mem_comp_iff.mp hz1).2
      (reachIn_symm (mem_comp_iff.mp hz2).2)⟩
  have hN1ne : (C.filter (fun w => H.Adj x w)).Nonempty := by
    have hu0' : u0 ∈ (A.erase y).erase x := hB_eq ▸ hu0
    obtain ⟨w, hwC, hxw⟩ := comp_erase_has_nbr hConnAy hxAy hu0'
    rw [hB_eq] at hwC
    exact ⟨w, Finset.mem_filter.mpr ⟨hwC, hxw⟩⟩
  have hN2ne : (C2.filter (fun w => H.Adj x w)).Nonempty := by
    have hw0' : w0 ∈ (A.erase y).erase x := hB_eq ▸ hw0B
    obtain ⟨w, hwC, hxw⟩ := comp_erase_has_nbr hConnAy hxAy hw0'
    rw [hB_eq] at hwC
    exact ⟨w, Finset.mem_filter.mpr ⟨hwC, hxw⟩⟩
  have hN1card : (C.filter (fun w => H.Adj x w)).card = 1 := by
    have hdisjN : Disjoint (C.filter (fun w => H.Adj x w)) (C2.filter (fun w => H.Adj x w)) :=
      Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj
    have hsub : (C.filter (fun w => H.Adj x w)) ∪ (C2.filter (fun w => H.Adj x w)) ⊆
        A.filter (fun w => H.Adj x w) := by
      intro w hw
      rcases Finset.mem_union.mp hw with h | h
      · have h' := Finset.mem_filter.mp h
        exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp (mem_comp_iff.mp h'.1).1).2).2, h'.2⟩
      · have h' := Finset.mem_filter.mp h
        exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp (mem_comp_iff.mp h'.1).1).2).2, h'.2⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisjN] at hle
    have hp1 := Finset.card_pos.mpr hN1ne
    have hp2 := Finset.card_pos.mpr hN2ne
    change _ + _ ≤ degIn H A x at hle
    omega
  obtain ⟨x', hx'eq⟩ := Finset.card_eq_one.mp hN1card
  have hx'mem : x' ∈ C.filter (fun w => H.Adj x w) := by rw [hx'eq]; simp
  have hx'C : x' ∈ C := (Finset.mem_filter.mp hx'mem).1
  have hxx' : H.Adj x x' := (Finset.mem_filter.mp hx'mem).2
  have hx'B : x' ∈ B := (mem_comp_iff.mp hx'C).1
  have hx'y : x' ≠ y := (Finset.mem_erase.mp hx'B).1
  have hx'A : x' ∈ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hx'B).2).2
  have hCsub_ne : (C.erase x').Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hvx' : v = x' := by
      by_contra hne
      have : v ∈ C.erase x' := Finset.mem_erase.mpr ⟨hne, hvC⟩
      rw [hemp] at this; exact Finset.notMem_empty _ this
    have hx'3 : degIn H A x' = 3 := hvx' ▸ hv3
    have hsub : A.filter (fun w => H.Adj x' w) ⊆ {x, y} := by
      intro w hw
      have hw' := Finset.mem_filter.mp hw
      by_cases hwx : w = x
      · subst hwx; simp
      · by_cases hwy : w = y
        · subst hwy; simp
        · have hwB : w ∈ B := Finset.mem_erase.mpr ⟨hwy, Finset.mem_erase.mpr ⟨hwx, hw'.1⟩⟩
          have hwC : w ∈ C := mem_comp_iff.mpr ⟨hwB, Relation.ReflTransGen.tail (mem_comp_iff.mp hx'C).2
            ⟨hx'B, hwB, hw'.2⟩⟩
          have hwne : w ≠ x' := fun h => H.loopless.irrefl x' (h ▸ hw'.2)
          have : w ∈ C.erase x' := Finset.mem_erase.mpr ⟨hwne, hwC⟩
          rw [hemp] at this; exact (Finset.notMem_empty _ this).elim
    have hle := Finset.card_le_card hsub
    have h2 : ({x, y} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    change degIn H A x' ≤ _ at hle
    omega
  set B' := (A.erase x').erase y
  have hxB' : x ∈ B' := Finset.mem_erase.mpr ⟨hyx.symm, Finset.mem_erase.mpr ⟨fun h => H.loopless.irrefl x (h ▸ hxx'), hxA⟩⟩
  have hnoEscape : ∀ a ∈ C.erase x', ∀ b ∈ B', H.Adj a b → b ∈ C.erase x' := by
    intro a ha b hb hab
    have haC : a ∈ C := (Finset.mem_erase.mp ha).2
    have hbx' : b ≠ x' := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
    have hby : b ≠ y := (Finset.mem_erase.mp hb).1
    have hbA : b ∈ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).2
    have hbx : b ≠ x := by
      intro hbx_eq
      have haN : a ∈ C.filter (fun w => H.Adj x w) := Finset.mem_filter.mpr ⟨haC, (hbx_eq ▸ hab).symm⟩
      rw [hx'eq, Finset.mem_singleton] at haN
      exact (Finset.mem_erase.mp ha).1 haN
    have hbB : b ∈ B := Finset.mem_erase.mpr ⟨hby, Finset.mem_erase.mpr ⟨hbx, hbA⟩⟩
    exact Finset.mem_erase.mpr ⟨hbx', mem_comp_iff.mpr ⟨hbB, Relation.ReflTransGen.tail (mem_comp_iff.mp haC).2
      ⟨(mem_comp_iff.mp haC).1, hbB, hab⟩⟩⟩
  have hstay : ∀ {a b}, a ∈ C.erase x' → ReachIn H B' a b → b ∈ C.erase x' := by
    intro a b ha hreach
    induction hreach with
    | refl => exact ha
    | tail _ hstep ih => exact hnoEscape _ ih _ hstep.2.1 hstep.2.2
  have hdisc' : ¬ Conn H B' := by
    intro hconn'
    obtain ⟨p, hp⟩ := hCsub_ne
    have hpB' : p ∈ B' := by
      have hpC := (Finset.mem_erase.mp hp).2
      have hpB := (mem_comp_iff.mp hpC).1
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hpB).1,
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hp).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hpB).2).2⟩⟩
    have hxCe : x ∈ C.erase x' := hstay hp (hconn'.2 p hpB' x hxB')
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp (mem_comp_iff.mp (Finset.mem_erase.mp hxCe).2).1).2).1 rfl
  have hyEx' : y ∈ A.erase x' := Finset.mem_erase.mpr ⟨hx'y.symm, hyA⟩
  have hx'2 : degIn H A x' = 2 := by
    have h1 := hdeg x' hx'A
    have h2 : degIn H A x' ≠ 3 := fun h => hdisc' (hno x' hx'A h y hyEx')
    omega
  have hvx' : v ≠ x' := fun h => by subst h; omega
  have hvCe : v ∈ C.erase x' := Finset.mem_erase.mpr ⟨hvx', hvC⟩
  have hvB' : v ∈ B' := by
    have hvB := (mem_comp_iff.mp hvC).1
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hvB).1,
      Finset.mem_erase.mpr ⟨hvx', (Finset.mem_erase.mp (Finset.mem_erase.mp hvB).2).2⟩⟩
  set C' := comp H B' v
  have hC'sub : C' ⊆ C.erase x' := fun z hz => hstay hvCe (mem_comp_iff.mp hz).2
  have hC'mem : C' ∈ cands := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    x', hx'A, y, hyEx', v, self_mem_comp hvB', hv3, hdisc', v, hvB', rfl⟩
  have hle := hCmin C' hC'mem
  have hlt : C'.card < C.card := by
    have h1 := Finset.card_le_card hC'sub
    rw [Finset.card_erase_of_mem hx'C] at h1
    have hpos : 0 < C.card := Finset.card_pos.mpr ⟨x', hx'C⟩
    omega
  omega

private lemma exists_cherry {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    {A : Finset (Fin n)} (hconn : Conn H A)
    (hdeg : ∀ v ∈ A, 2 ≤ degIn H A v ∧ degIn H A v ≤ 3)
    (hnob : ∀ u ∈ A, ∀ v ∈ A, H.Adj u v → ReachIn (H.deleteEdges {s(u, v)}) A u v)
    (h3 : ∃ v ∈ A, degIn H A v = 3)
    (hnk4 : ¬ IsK4 H A) :
    ∃ u ∈ A, ∃ v ∈ A, ∃ w ∈ A, u ≠ w ∧ H.Adj u v ∧ H.Adj w v ∧ ¬ H.Adj u w ∧
      Conn H ((A.erase u).erase w) := by
  classical
  have hcard4 : 4 ≤ A.card := by
    obtain ⟨v0, hv0, hv03⟩ := h3
    have hsub : insert v0 (A.filter (fun w => H.Adj v0 w)) ⊆ A := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact hv0
      · exact (Finset.mem_filter.mp hw').1
    have hnot : v0 ∉ A.filter (fun w => H.Adj v0 w) := fun h => H.loopless.irrefl v0 (Finset.mem_filter.mp h).2
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot] at h1
    change degIn H A v0 + 1 ≤ A.card at h1
    omega
  have h2c : ∀ x ∈ A, Conn H (A.erase x) := fun x hx =>
    two_conn_of_no_bridge hconn (fun v hv => (hdeg v hv).2) hnob x hx (by omega)
  by_cases h3c : ∀ x ∈ A, ∀ y ∈ A.erase x, Conn H ((A.erase x).erase y)
  · obtain ⟨v, hvA, hv3⟩ := h3
    set N := A.filter (fun w => H.Adj v w)
    have hN3 : N.card = 3 := hv3
    have hnotClq : ∃ u ∈ N, ∃ w ∈ N, u ≠ w ∧ ¬ H.Adj u w := by
      by_contra hclq
      push_neg at hclq
      set K := insert v N
      have hvN : v ∉ N := fun h => H.loopless.irrefl v (Finset.mem_filter.mp h).2
      have hK4 : K.card = 4 := by rw [Finset.card_insert_of_notMem hvN, hN3]
      have hKsub : K ⊆ A := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact hvA
        · exact (Finset.mem_filter.mp hw').1
      have hKadj : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → H.Adj a b := by
        intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact (hab rfl).elim
        · exact (Finset.mem_filter.mp hb').2
        · exact (Finset.mem_filter.mp ha').2.symm
        · exact hclq a ha' b hb' hab
      have hKeqA : K = A := by
        by_contra hne
        have hdiff : (A \ K).Nonempty := by
          rw [Finset.sdiff_nonempty]
          intro hAK
          exact hne (Finset.Subset.antisymm hKsub hAK)
        obtain ⟨z, hz⟩ := hdiff
        have hreach := hconn.2 v hvA z (Finset.mem_sdiff.mp hz).1
        have hstay : ∀ {q}, ReachIn H A v q → q ∈ K := by
          intro q hq
          induction hq with
          | refl => exact Finset.mem_insert_self v N
          | @tail a b _ hstep ih =>
            have haK : a ∈ K := ih
            have hKerase : K.erase a ⊆ A.filter (fun w => H.Adj a w) := by
              intro w hw
              have hw' := Finset.mem_erase.mp hw
              exact Finset.mem_filter.mpr ⟨hKsub hw'.2, hKadj a haK w hw'.2 hw'.1.symm⟩
            have heqN : K.erase a = A.filter (fun w => H.Adj a w) := by
              apply Finset.eq_of_subset_of_card_le hKerase
              have h1 := (hdeg a (hKsub haK)).2
              rw [Finset.card_erase_of_mem haK, hK4]
              exact h1
            have hbN : b ∈ A.filter (fun w => H.Adj a w) := Finset.mem_filter.mpr ⟨hstep.2.1, hstep.2.2⟩
            rw [← heqN] at hbN
            exact (Finset.mem_erase.mp hbN).2
        exact (Finset.mem_sdiff.mp hz).2 (hstay hreach)
      exact hnk4 ⟨hKeqA ▸ hK4, hKeqA ▸ hKadj⟩
    obtain ⟨u, huN, w, hwN, huw, hnadj⟩ := hnotClq
    have huA : u ∈ A := (Finset.mem_filter.mp huN).1
    have hwA : w ∈ A := (Finset.mem_filter.mp hwN).1
    have hwEu : w ∈ A.erase u := Finset.mem_erase.mpr ⟨huw.symm, hwA⟩
    exact ⟨u, huA, v, hvA, w, hwA, huw, (Finset.mem_filter.mp huN).2.symm,
      (Finset.mem_filter.mp hwN).2.symm, hnadj, h3c u huA w hwEu⟩
  · push_neg at h3c
    obtain ⟨x, hxA, hx3, y0, hy0E, hdisc0⟩ := exists_deg3_in_2cut h2c hdeg h3 h3c
    set B := A.erase x
    have hBconn : Conn H B := h2c x hxA
    let cands1 : Finset (Finset (Fin n)) :=
      Finset.univ.filter fun C =>
        ∃ y ∈ B, ¬ Conn H (B.erase y) ∧ ∃ u ∈ B.erase y, C = comp H (B.erase y) u
    have hc1ne : cands1.Nonempty := by
      have hne : (B.erase y0).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hy0E, Finset.card_erase_of_mem hxA]; omega
      obtain ⟨u, hu⟩ := hne
      exact ⟨comp H (B.erase y0) u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y0, hy0E, hdisc0, u, hu, rfl⟩⟩
    obtain ⟨C1, hC1mem, hC1min⟩ := Finset.exists_min_image cands1 Finset.card hc1ne
    obtain ⟨y, hyB, hdiscy, u1, hu1, rfl⟩ := (Finset.mem_filter.mp hC1mem).2
    set C1 := comp H (B.erase y) u1
    have hyC1 : y ∉ C1 := fun h => (Finset.mem_erase.mp (mem_comp_iff.mp h).1).1 rfl
    have hC1subB : C1 ⊆ B := comp_subset.trans (Finset.erase_subset y B)
    have hC1notAll : ∃ w ∈ B.erase y, w ∉ C1 := by
      by_contra hall
      push_neg at hall
      apply hdiscy
      refine ⟨⟨u1, hu1⟩, fun a ha b hb => ?_⟩
      exact Relation.ReflTransGen.trans (reachIn_symm (mem_comp_iff.mp (hall a ha)).2) (mem_comp_iff.mp (hall b hb)).2
    obtain ⟨w1, hw1, hw1nC1⟩ := hC1notAll
    let cands2 : Finset (Finset (Fin n)) :=
      Finset.univ.filter fun C =>
        ∃ y' ∈ B \ C1, ¬ Conn H (B.erase y') ∧ Disjoint C C1 ∧ ∃ u ∈ B.erase y', C = comp H (B.erase y') u
    have hc2ne : cands2.Nonempty := by
      have hdisj : Disjoint (comp H (B.erase y) w1) C1 := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        apply hw1nC1
        exact mem_comp_iff.mpr ⟨hw1, Relation.ReflTransGen.trans (mem_comp_iff.mp hz2).2 (reachIn_symm (mem_comp_iff.mp hz1).2)⟩
      exact ⟨comp H (B.erase y) w1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        y, Finset.mem_sdiff.mpr ⟨hyB, hyC1⟩, hdiscy, hdisj, w1, hw1, rfl⟩⟩
    obtain ⟨C2, hC2mem, hC2min⟩ := Finset.exists_min_image cands2 Finset.card hc2ne
    obtain ⟨y', hy'BC1, hdiscy', hdisj21, u2, hu2, rfl⟩ := (Finset.mem_filter.mp hC2mem).2
    set C2 := comp H (B.erase y') u2
    have hy'B : y' ∈ B := (Finset.mem_sdiff.mp hy'BC1).1
    have hy'nC1 : y' ∉ C1 := (Finset.mem_sdiff.mp hy'BC1).2
    have hy'C2 : y' ∉ C2 := fun h => (Finset.mem_erase.mp (mem_comp_iff.mp h).1).1 rfl
    have hC2subB : C2 ⊆ B := comp_subset.trans (Finset.erase_subset y' B)
    have hynC2 : y ∉ C2 := by
      intro hyC2
      obtain ⟨q, hqC1, hyq⟩ := comp_erase_has_nbr hBconn hyB hu1
      have hqB : q ∈ B := hC1subB hqC1
      have hqy' : q ≠ y' := fun h => hy'nC1 (h ▸ hqC1)
      have hqEy' : q ∈ B.erase y' := Finset.mem_erase.mpr ⟨hqy', hqB⟩
      have hqC2 : q ∈ C2 := mem_comp_iff.mpr ⟨hqEy', Relation.ReflTransGen.tail (mem_comp_iff.mp hyC2).2
        ⟨(mem_comp_iff.mp hyC2).1, hqEy', hyq⟩⟩
      exact Finset.disjoint_left.mp hdisj21 hqC2 hqC1
    have hC1_nbrx : ∃ u ∈ C1, H.Adj x u := by
      have hyA : y ∈ A := (Finset.mem_erase.mp hyB).2
      have hxAy : x ∈ A.erase y := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hyB).1.symm, hxA⟩
      have hu1' : u1 ∈ (A.erase y).erase x := by rwa [Finset.erase_right_comm]
      obtain ⟨u, huC, hxu⟩ := comp_erase_has_nbr (h2c y hyA) hxAy hu1'
      rw [Finset.erase_right_comm] at huC
      exact ⟨u, huC, hxu⟩
    have hC2_nbrx : ∃ w ∈ C2, H.Adj x w := by
      have hy'A : y' ∈ A := (Finset.mem_erase.mp hy'B).2
      have hxAy' : x ∈ A.erase y' := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy'B).1.symm, hxA⟩
      have hu2' : u2 ∈ (A.erase y').erase x := by rwa [Finset.erase_right_comm]
      obtain ⟨w, hwC, hxw⟩ := comp_erase_has_nbr (h2c y' hy'A) hxAy' hu2'
      rw [Finset.erase_right_comm] at hwC
      exact ⟨w, hwC, hxw⟩
    obtain ⟨u, huC1, hxu⟩ := hC1_nbrx
    obtain ⟨w, hwC2, hxw⟩ := hC2_nbrx
    have huB : u ∈ B := hC1subB huC1
    have hwB : w ∈ B := hC2subB hwC2
    have huA : u ∈ A := (Finset.mem_erase.mp huB).2
    have hwA : w ∈ A := (Finset.mem_erase.mp hwB).2
    have huw : u ≠ w := fun h => Finset.disjoint_left.mp hdisj21 (h ▸ hwC2) huC1
    have hnadj : ¬ H.Adj u w := by
      intro hadj
      have hwy : w ≠ y := fun h => hynC2 (h ▸ hwC2)
      have hwEy : w ∈ B.erase y := Finset.mem_erase.mpr ⟨hwy, hwB⟩
      have hwC1 : w ∈ C1 := mem_comp_iff.mpr ⟨hwEy, Relation.ReflTransGen.tail (mem_comp_iff.mp huC1).2
        ⟨(mem_comp_iff.mp huC1).1, hwEy, hadj⟩⟩
      exact Finset.disjoint_left.mp hdisj21 hwC2 hwC1
    have hmin1 : ∀ z ∈ C1, ∀ q ∈ B.erase z, comp H (B.erase z) q ⊆ C1.erase z → False := by
      intro z hzC1 q hqEz hsub
      have hzB : z ∈ B := hC1subB hzC1
      have hdiscz : ¬ Conn H (B.erase z) := by
        intro hc
        have hyEz : y ∈ B.erase z := Finset.mem_erase.mpr ⟨fun h => hyC1 (h ▸ hzC1), hyB⟩
        have hyIn : y ∈ comp H (B.erase z) q := mem_comp_iff.mpr ⟨hyEz, hc.2 q hqEz y hyEz⟩
        exact hyC1 (Finset.mem_erase.mp (hsub hyIn)).2
      have hmem : comp H (B.erase z) q ∈ cands1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hzB, hdiscz, q, hqEz, rfl⟩
      have hle := hC1min _ hmem
      have hlt : (comp H (B.erase z) q).card < C1.card := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hzC1] at h1
        have hpos : 0 < C1.card := Finset.card_pos.mpr ⟨z, hzC1⟩
        omega
      omega
    have hmin2 : ∀ z ∈ C2, ∀ q ∈ B.erase z, comp H (B.erase z) q ⊆ C2.erase z → False := by
      intro z hzC2 q hqEz hsub
      have hzB : z ∈ B := hC2subB hzC2
      have hznC1 : z ∉ C1 := fun h => Finset.disjoint_left.mp hdisj21 hzC2 h
      have hdiscz : ¬ Conn H (B.erase z) := by
        intro hc
        have hy'Ez : y' ∈ B.erase z := Finset.mem_erase.mpr ⟨fun h => hy'C2 (h ▸ hzC2), hy'B⟩
        have hy'In : y' ∈ comp H (B.erase z) q := mem_comp_iff.mpr ⟨hy'Ez, hc.2 q hqEz y' hy'Ez⟩
        exact hy'C2 (Finset.mem_erase.mp (hsub hy'In)).2
      have hdisj' : Disjoint (comp H (B.erase z) q) C1 :=
        Disjoint.mono_left (hsub.trans (Finset.erase_subset z C2)) hdisj21
      have hmem : comp H (B.erase z) q ∈ cands2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        z, Finset.mem_sdiff.mpr ⟨hzB, hznC1⟩, hdiscz, hdisj', q, hqEz, rfl⟩
      have hle := hC2min _ hmem
      have hlt : (comp H (B.erase z) q).card < C2.card := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hzC2] at h1
        have hpos : 0 < C2.card := Finset.card_pos.mpr ⟨z, hzC2⟩
        omega
      omega
    set D := (A.erase u).erase w
    have hB1conn : Conn H (B \ C1) := shortcut_remove_comp hBconn hyB ⟨u1, hu1, rfl⟩
    have hy'B1 : y' ∈ B \ C1 := hy'BC1
    have hu2B1 : u2 ∈ (B \ C1).erase y' := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu2).1,
      Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hu2).2, fun h => Finset.disjoint_left.mp hdisj21 (self_mem_comp hu2) h⟩⟩
    have hC2eqB1 : C2 = comp H ((B \ C1).erase y') u2 := by
      ext z
      simp only [C2, mem_comp_iff]
      constructor
      · rintro ⟨hzEy', hreach⟩
        have hzC2 : z ∈ C2 := mem_comp_iff.mpr ⟨hzEy', hreach⟩
        have hznC1 : z ∉ C1 := fun h => Finset.disjoint_left.mp hdisj21 hzC2 h
        have hzE : z ∈ (B \ C1).erase y' := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hzEy').1,
          Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hzEy').2, hznC1⟩⟩
        have hlift : ∀ {q}, ReachIn H (B.erase y') u2 q → ReachIn H ((B \ C1).erase y') u2 q := by
          intro q hq
          induction hq with
          | refl => exact Relation.ReflTransGen.refl
          | tail h1 hstep ih =>
            rename_i a b
            have haC2 : a ∈ C2 := mem_comp_iff.mpr ⟨hstep.1, h1⟩
            have hbC2 : b ∈ C2 := mem_comp_iff.mpr ⟨hstep.2.1, Relation.ReflTransGen.tail h1 hstep⟩
            have haE : a ∈ (B \ C1).erase y' := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hstep.1).1,
              Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hstep.1).2, fun h => Finset.disjoint_left.mp hdisj21 haC2 h⟩⟩
            have hbE : b ∈ (B \ C1).erase y' := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hstep.2.1).1,
              Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hstep.2.1).2, fun h => Finset.disjoint_left.mp hdisj21 hbC2 h⟩⟩
            exact Relation.ReflTransGen.tail ih ⟨haE, hbE, hstep.2.2⟩
        exact ⟨hzE, hlift hreach⟩
      · rintro ⟨hzE, hreach⟩
        have hsub : (B \ C1).erase y' ⊆ B.erase y' := by
          intro q hq
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hq).1, (Finset.mem_sdiff.mp (Finset.mem_erase.mp hq).2).1⟩
        exact ⟨hsub hzE, reachIn_mono hsub (fun _ _ h => h) hreach⟩
    have hB2conn : Conn H ((B \ C1) \ C2) := shortcut_remove_comp hB1conn hy'B1 ⟨u2, hu2B1, hC2eqB1⟩
    set B2 := (B \ C1) \ C2
    have hB2subD : B2 ⊆ D := by
      intro z hz
      have hz1 := Finset.mem_sdiff.mp hz
      have hz2 := Finset.mem_sdiff.mp hz1.1
      have hzu : z ≠ u := fun h => hz2.2 (h ▸ huC1)
      have hzw : z ≠ w := fun h => hz1.2 (h ▸ hwC2)
      exact Finset.mem_erase.mpr ⟨hzw, Finset.mem_erase.mpr ⟨hzu, (Finset.mem_erase.mp hz2.1).2⟩⟩
    have hyB2 : y ∈ B2 := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hyB, hyC1⟩, hynC2⟩
    have hy'B2 : y' ∈ B2 := Finset.mem_sdiff.mpr ⟨hy'BC1, hy'C2⟩
    have hC1subD : (C1 ∪ {y}).erase u ⊆ D := by
      intro z hz
      have hz' := Finset.mem_erase.mp hz
      have hzw : z ≠ w := by
        rintro rfl
        rcases Finset.mem_union.mp hz'.2 with hw1' | hw2'
        · exact Finset.disjoint_left.mp hdisj21 hwC2 hw1'
        · exact hynC2 (Finset.mem_singleton.mp hw2' ▸ hwC2)
      have hzA : z ∈ A := by
        rcases Finset.mem_union.mp hz'.2 with h1 | h2
        · exact (Finset.mem_erase.mp (hC1subB h1)).2
        · rw [Finset.mem_singleton.mp h2]; exact (Finset.mem_erase.mp hyB).2
      exact Finset.mem_erase.mpr ⟨hzw, Finset.mem_erase.mpr ⟨hz'.1, hzA⟩⟩
    have hC2subD : (C2 ∪ {y'}).erase w ⊆ D := by
      intro z hz
      have hz' := Finset.mem_erase.mp hz
      have hzu : z ≠ u := by
        rintro rfl
        rcases Finset.mem_union.mp hz'.2 with hu1' | hu2'
        · exact Finset.disjoint_left.mp hdisj21 hu1' huC1
        · exact hy'nC1 (Finset.mem_singleton.mp hu2' ▸ huC1)
      have hzA : z ∈ A := by
        rcases Finset.mem_union.mp hz'.2 with h1 | h2
        · exact (Finset.mem_erase.mp (hC2subB h1)).2
        · rw [Finset.mem_singleton.mp h2]; exact (Finset.mem_erase.mp hy'B).2
      exact Finset.mem_erase.mpr ⟨hz'.1, Finset.mem_erase.mpr ⟨hzu, hzA⟩⟩
    have toY_B : ∀ z ∈ D, z ≠ x → ReachIn H D z y := by
      intro z hzD hzx
      have hzA : z ∈ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hzD).2).2
      have hzB : z ∈ B := Finset.mem_erase.mpr ⟨hzx, hzA⟩
      by_cases hz1 : z ∈ C1
      · have hzu : z ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hzD).2).1
        exact reachIn_mono hC1subD (fun _ _ h => h)
          (reach_in_comp_union hBconn hyB ⟨u1, hu1, rfl⟩ huC1 (Finset.mem_erase.mpr ⟨hzu, hz1⟩) hmin1)
      · by_cases hz2 : z ∈ C2
        · have hzw : z ≠ w := (Finset.mem_erase.mp hzD).1
          have hz_to_y' : ReachIn H D z y' := reachIn_mono hC2subD (fun _ _ h => h)
            (reach_in_comp_union hBconn hy'B ⟨u2, hu2, rfl⟩ hwC2 (Finset.mem_erase.mpr ⟨hzw, hz2⟩) hmin2)
          have hy'_to_y : ReachIn H D y' y := reachIn_mono hB2subD (fun _ _ h => h) (hB2conn.2 y' hy'B2 y hyB2)
          exact Relation.ReflTransGen.trans hz_to_y' hy'_to_y
        · have hzB2 : z ∈ B2 := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hzB, hz1⟩, hz2⟩
          exact reachIn_mono hB2subD (fun _ _ h => h) (hB2conn.2 z hzB2 y hyB2)
    have hxD : x ∈ D := Finset.mem_erase.mpr ⟨fun h => H.loopless.irrefl x (h ▸ hxw),
      Finset.mem_erase.mpr ⟨fun h => H.loopless.irrefl x (h ▸ hxu), hxA⟩⟩
    have hx_nbr_D : ∃ z ∈ D, H.Adj x z := by
      set Nx := A.filter (fun q => H.Adj x q)
      have hNx3 : Nx.card = 3 := hx3
      have hsub : (Nx \ {u, w}).Nonempty := by
        rw [← Finset.card_pos]
        have h1 := Finset.card_sdiff_add_card_inter Nx {u, w}
        have h2 : (Nx ∩ {u, w}).card ≤ ({u, w} : Finset (Fin n)).card := Finset.card_le_card Finset.inter_subset_right
        have h3' : ({u, w} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
        omega
      obtain ⟨z, hz⟩ := hsub
      have hzNx := (Finset.mem_sdiff.mp hz).1
      have hznUW := (Finset.mem_sdiff.mp hz).2
      have hzu : z ≠ u := fun h => hznUW (by simp [h])
      have hzw : z ≠ w := fun h => hznUW (by simp [h])
      exact ⟨z, Finset.mem_erase.mpr ⟨hzw, Finset.mem_erase.mpr ⟨hzu, (Finset.mem_filter.mp hzNx).1⟩⟩,
        (Finset.mem_filter.mp hzNx).2⟩
    have toY : ∀ z ∈ D, ReachIn H D z y := by
      intro z hzD
      by_cases hzx : z = x
      · subst hzx
        obtain ⟨q, hqD, hxq⟩ := hx_nbr_D
        have hqx : q ≠ z := fun h => H.loopless.irrefl z (h ▸ hxq)
        exact Relation.ReflTransGen.head ⟨hxD, hqD, hxq⟩ (toY_B q hqD hqx)
      · exact toY_B z hzD hzx
    have hDconn : Conn H D := ⟨⟨y, hB2subD hyB2⟩, fun a ha b hb =>
      Relation.ReflTransGen.trans (toY a ha) (reachIn_symm (toY b hb))⟩
    exact ⟨u, huA, x, hxA, w, hwA, huw, hxu.symm, hxw.symm, hnadj, hDconn⟩

private lemma colorable_of_cherry {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    {A : Finset (Fin n)} {L : Fin n → Finset (Fin 3)}
    (hdeg : ∀ v ∈ A, degIn H A v ≤ (L v).card)
    (hge2 : ∀ v ∈ A, 2 ≤ (L v).card)
    {u v w : Fin n} (hu : u ∈ A) (hv : v ∈ A) (hw : w ∈ A)
    (huw : u ≠ w) (huv : H.Adj u v) (hwv : H.Adj w v) (hnadj : ¬ H.Adj u w)
    (hconnD : Conn H ((A.erase u).erase w)) :
    ListColorable H A L := by
  classical
  have hne : (L u ∩ L w).Nonempty := by
    rw [← Finset.card_pos]
    have h1 := Finset.card_union_add_card_inter (L u) (L w)
    have h2 : (L u ∪ L w).card ≤ 3 := (Finset.card_le_univ _).trans (by simp)
    have h3 := hge2 u hu
    have h4 := hge2 w hw
    omega
  obtain ⟨c0, hc0⟩ := hne
  have hc0u : c0 ∈ L u := (Finset.mem_inter.mp hc0).1
  have hc0w : c0 ∈ L w := (Finset.mem_inter.mp hc0).2
  set D := (A.erase u).erase w
  let L' : Fin n → Finset (Fin 3) := fun z =>
    if H.Adj u z ∨ H.Adj w z then (L z).erase c0 else L z
  have hdeg' : ∀ z ∈ D, degIn H D z ≤ (L' z).card := by
    intro z hzD
    have hzA : z ∈ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hzD).2).2
    have hwu : w ∈ A.erase u := Finset.mem_erase.mpr ⟨huw.symm, hw⟩
    dsimp only [D]
    by_cases huz : H.Adj u z
    · by_cases hwz : H.Adj w z
      · have h1 := degIn_erase_adj hu huz
        have h2 := degIn_erase_adj hwu hwz
        have h3 := hdeg z hzA
        simp only [L', if_pos (Or.inl huz)]
        have h4 : (L z).card - 1 ≤ ((L z).erase c0).card := Finset.pred_card_le_card_erase
        omega
      · have h1 := degIn_erase_adj hu huz
        have h2 := degIn_erase_not_adj (A := A.erase u) hwz
        have h3 := hdeg z hzA
        simp only [L', if_pos (Or.inl huz)]
        have h4 : (L z).card - 1 ≤ ((L z).erase c0).card := Finset.pred_card_le_card_erase
        omega
    · by_cases hwz : H.Adj w z
      · have h1 := degIn_erase_not_adj (A := A) huz
        have h2 := degIn_erase_adj hwu hwz
        have h3 := hdeg z hzA
        simp only [L', if_pos (Or.inr hwz)]
        have h4 : (L z).card - 1 ≤ ((L z).erase c0).card := Finset.pred_card_le_card_erase
        omega
      · have h1 := degIn_erase_not_adj (A := A) huz
        have h2 := degIn_erase_not_adj (A := A.erase u) hwz
        have h3 := hdeg z hzA
        simp only [L', huz, hwz, or_self, ↓reduceIte]
        rw [h2, h1]
        exact h3
  have hvD : v ∈ D := Finset.mem_erase.mpr ⟨fun h => H.loopless.irrefl v (h ▸ hwv),
    Finset.mem_erase.mpr ⟨fun h => H.loopless.irrefl v (h ▸ huv), hv⟩⟩
  have hvslack : degIn H D v < (L' v).card := by
    dsimp only [D]
    have hwu : w ∈ A.erase u := Finset.mem_erase.mpr ⟨huw.symm, hw⟩
    have h1 := degIn_erase_adj hu huv
    have h2 := degIn_erase_adj hwu hwv
    have h3 := hdeg v hv
    simp only [L', if_pos (Or.inl huv)]
    have h4 : (L v).card - 1 ≤ ((L v).erase c0).card := Finset.pred_card_le_card_erase
    omega
  obtain ⟨cD, hcDL, hcDP⟩ := greedy_of_slack hconnD hdeg' ⟨v, hvD, hvslack⟩
  refine ⟨fun z => if z = u ∨ z = w then c0 else cD z, fun z hzA => ?_, fun a ha b hb hab => ?_⟩
  · by_cases hzu : z = u
    · subst hzu; simp [hc0u]
    · by_cases hzw : z = w
      · subst hzw; simp [hc0w]
      · have hzD : z ∈ D := Finset.mem_erase.mpr ⟨hzw, Finset.mem_erase.mpr ⟨hzu, hzA⟩⟩
        have h1 := hcDL z hzD
        dsimp only
        rw [if_neg (by tauto)]
        by_cases hadj : H.Adj u z ∨ H.Adj w z
        · simp only [L', if_pos hadj] at h1; exact Finset.mem_of_mem_erase h1
        · simp only [L', if_neg hadj] at h1; exact h1
  · by_cases haUW : a = u ∨ a = w
    · by_cases hbUW : b = u ∨ b = w
      · rcases haUW with rfl | rfl <;> rcases hbUW with rfl | rfl
        · exact (H.loopless.irrefl _ hab).elim
        · exact (hnadj hab).elim
        · exact (hnadj hab.symm).elim
        · exact (H.loopless.irrefl _ hab).elim
      · have hbD : b ∈ D := Finset.mem_erase.mpr ⟨fun h => hbUW (Or.inr h),
          Finset.mem_erase.mpr ⟨fun h => hbUW (Or.inl h), hb⟩⟩
        have h1 := hcDL b hbD
        have hadj : H.Adj u b ∨ H.Adj w b := by rcases haUW with rfl | rfl; exact Or.inl hab; exact Or.inr hab
        simp only [L', if_pos hadj] at h1
        simp only [if_pos haUW, if_neg hbUW]
        exact (Finset.mem_erase.mp h1).1.symm
    · by_cases hbUW : b = u ∨ b = w
      · have haD : a ∈ D := Finset.mem_erase.mpr ⟨fun h => haUW (Or.inr h),
          Finset.mem_erase.mpr ⟨fun h => haUW (Or.inl h), ha⟩⟩
        have h1 := hcDL a haD
        have hadj : H.Adj u a ∨ H.Adj w a := by rcases hbUW with rfl | rfl; exact Or.inl hab.symm; exact Or.inr hab.symm
        simp only [L', if_pos hadj] at h1
        simp only [if_neg haUW, if_pos hbUW]
        exact (Finset.mem_erase.mp h1).1
      · have haD : a ∈ D := Finset.mem_erase.mpr ⟨fun h => haUW (Or.inr h),
          Finset.mem_erase.mpr ⟨fun h => haUW (Or.inl h), ha⟩⟩
        have hbD : b ∈ D := Finset.mem_erase.mpr ⟨fun h => hbUW (Or.inr h),
          Finset.mem_erase.mpr ⟨fun h => hbUW (Or.inl h), hb⟩⟩
        simp only [if_neg haUW, if_neg hbUW]
        exact hcDP a haD b hbD hab

private lemma two_regular_cycle_odd_or_colorable {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    {A : Finset (Fin n)} {L : Fin n → Finset (Fin 3)}
    (hconn : Conn H A)
    (hdeg2 : ∀ v ∈ A, degIn H A v = 2)
    (hL2 : ∀ v ∈ A, 2 ≤ (L v).card) :
    (3 ≤ A.card ∧ A.card % 2 = 1) ∨ ListColorable H A L := by
  classical
  have hcard3 : 3 ≤ A.card := by
    obtain ⟨v0, hv0⟩ := hconn.1
    have hsub : insert v0 (A.filter (fun w => H.Adj v0 w)) ⊆ A := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact hv0
      · exact (Finset.mem_filter.mp hw').1
    have hnot : v0 ∉ A.filter (fun w => H.Adj v0 w) := fun h => H.loopless.irrefl v0 (Finset.mem_filter.mp h).2
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot] at h1
    have h2 := hdeg2 v0 hv0
    unfold degIn at h2
    omega
  by_cases hodd : A.card % 2 = 1
  · exact Or.inl ⟨hcard3, hodd⟩
  · right
    have heven : A.card % 2 = 0 := by omega
    by_cases hdiff : ∃ u ∈ A, ∃ v ∈ A, H.Adj u v ∧ L u ≠ L v
    · obtain ⟨u, huA, v, hvA, huv, hneL⟩ := hdiff
      have hchoice : (∃ c0 ∈ L u, c0 ∉ L v) ∨ (∃ c0 ∈ L v, c0 ∉ L u) := by
        by_contra hboth
        push_neg at hboth
        apply hneL
        exact Finset.Subset.antisymm (fun c hc => hboth.1 c hc) (fun c hc => hboth.2 c hc)
      have solve_dir : ∀ (a b : Fin n), a ∈ A → b ∈ A → H.Adj a b → (∃ c0 ∈ L a, c0 ∉ L b) →
          ListColorable H A L := by
        intro a b haA hbA hab ⟨c0, hc0a, hc0nb⟩
        have hAea_conn : Conn H (A.erase a) := by
          apply two_conn_of_no_bridge hconn (fun z hz => by have := hdeg2 z hz; omega) _ a haA (by omega)
          intro x hx y hy hxy
          by_contra hbridge
          set H' := H.deleteEdges {s(x, y)}
          set C1 := comp H' A x
          have hsum_even : ∀ S : Finset (Fin n),
              (∑ z ∈ S, degIn H' S z) % 2 = 0 := by
            intro S
            have h1 : ∑ z ∈ S, degIn H' S z =
                (S.biUnion fun z => (S.filter fun w => H'.Adj z w).image fun w => (z, w)).card := by
              rw [Finset.card_biUnion]
              · apply Finset.sum_congr rfl
                intro z _
                rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
                rfl
              · intro z1 _ z2 _ hne
                change Disjoint _ _
                rw [Finset.disjoint_left]
                intro p hp1 hp2
                obtain ⟨w1, _, rfl⟩ := Finset.mem_image.mp hp1
                obtain ⟨w2, _, heq⟩ := Finset.mem_image.mp hp2
                exact hne (Prod.mk.inj heq).1.symm
            let P := (S ×ˢ S).filter (fun p => H'.Adj p.1 p.2)
            let P1 := P.filter (fun p => p.1.val < p.2.val)
            let P2 := P.filter (fun p => p.2.val < p.1.val)
            have hPeq : (S.biUnion fun z => (S.filter fun w => H'.Adj z w).image fun w => (z, w)) = P := by
              ext ⟨z, w⟩
              simp [P, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
              tauto
            have hP12 : P = P1 ∪ P2 := by
              ext ⟨z, w⟩
              simp only [P, P1, P2, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
              constructor
              · rintro ⟨⟨hz, hw⟩, hadj⟩
                have hne : z.val ≠ w.val := fun h => H'.loopless.irrefl z (Fin.ext h ▸ hadj)
                rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
                · exact Or.inl ⟨⟨⟨hz, hw⟩, hadj⟩, hlt⟩
                · exact Or.inr ⟨⟨⟨hz, hw⟩, hadj⟩, hgt⟩
              · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            have hdisjP : Disjoint P1 P2 := by
              rw [Finset.disjoint_left]
              intro p hp1 hp2
              have h1 := (Finset.mem_filter.mp hp1).2
              have h2 := (Finset.mem_filter.mp hp2).2
              omega
            have hswap_card : P1.card = P2.card := by
              apply Finset.card_bij (fun p _ => (p.2, p.1))
              · intro p hp
                have h := Finset.mem_filter.mp hp
                have h' := Finset.mem_filter.mp h.1
                have h'' := Finset.mem_product.mp h'.1
                exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h''.2, h''.1⟩, h'.2.symm⟩, h.2⟩
              · intro p1 _ p2 _ heq
                exact Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1
              · intro p hp
                have h := Finset.mem_filter.mp hp
                have h' := Finset.mem_filter.mp h.1
                have h'' := Finset.mem_product.mp h'.1
                exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h''.2, h''.1⟩, h'.2.symm⟩, h.2⟩, rfl⟩
            rw [h1, hPeq, hP12, Finset.card_union_of_disjoint hdisjP, hswap_card]
            omega
          have hC1deg : ∀ z ∈ C1, degIn H' C1 z = if z = x then 1 else 2 := by
            intro z hzC1
            have hzA : z ∈ A := comp_subset hzC1
            have hzy : z ≠ y := fun h => hbridge (h ▸ (mem_comp_iff.mp hzC1).2)
            have hsame : C1.filter (fun w => H'.Adj z w) = (A.filter (fun w => H.Adj z w)).filter (fun w => s(z, w) ≠ s(x, y)) := by
              ext w
              simp only [Finset.mem_filter]
              constructor
              · rintro ⟨hwC1, hadj'⟩
                have h' := SimpleGraph.deleteEdges_adj.mp hadj'
                exact ⟨⟨comp_subset hwC1, h'.1⟩, fun heq => h'.2 (Set.mem_singleton_iff.mpr heq)⟩
              · rintro ⟨⟨hwA, hadj⟩, hne⟩
                have hadj' : H'.Adj z w := SimpleGraph.deleteEdges_adj.mpr ⟨hadj, fun hm => hne (Set.mem_singleton_iff.mp hm)⟩
                have hwC1 : w ∈ C1 := mem_comp_iff.mpr ⟨hwA, Relation.ReflTransGen.tail (mem_comp_iff.mp hzC1).2 ⟨hzA, hwA, hadj'⟩⟩
                exact ⟨hwC1, hadj'⟩
            unfold degIn
            rw [hsame]
            by_cases hzx : z = x
            · subst hzx
              have hfilt : (A.filter (fun w => H.Adj z w)).filter (fun w => s(z, w) ≠ s(z, y)) =
                  (A.filter (fun w => H.Adj z w)).erase y := by
                ext w
                simp only [Finset.mem_filter, Finset.mem_erase]
                constructor
                · rintro ⟨h1, hne⟩
                  exact ⟨fun h => hne (by subst h; rfl), h1⟩
                · rintro ⟨hwy, h1⟩
                  refine ⟨h1, fun heq => ?_⟩
                  rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨hzy', _⟩
                  · exact hwy rfl
                  · exact H.loopless.irrefl z (hzy' ▸ hxy)
              rw [if_pos rfl, hfilt, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hy, hxy⟩)]
              have hdz : (A.filter (fun w => H.Adj z w)).card = 2 := by
                simpa [degIn] using hdeg2 z hzA
              rw [hdz]
            · have hfilt : (A.filter (fun w => H.Adj z w)).filter (fun w => s(z, w) ≠ s(x, y)) =
                  A.filter (fun w => H.Adj z w) := by
                ext w
                simp only [Finset.mem_filter, and_iff_left_iff_imp]
                intro _ heq
                rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
                · exact hzx rfl
                · exact hzy rfl
              rw [if_neg hzx, hfilt]
              exact hdeg2 z hzA
          have hsum_odd : (∑ z ∈ C1, degIn H' C1 z) % 2 = 1 := by
            have hxC1 : x ∈ C1 := self_mem_comp hx
            rw [Finset.sum_congr rfl hC1deg, ← Finset.add_sum_erase _ _ hxC1]
            simp only [ite_true]
            have hrest : ∑ z ∈ C1.erase x, (if z = x then 1 else 2) = 2 * (C1.erase x).card := by
              rw [Finset.sum_congr rfl (fun z hz => if_neg (Finset.mem_erase.mp hz).1)]
              simp [Nat.mul_comm]
            rw [hrest]
            omega
          have := hsum_even C1
          omega
        let L' : Fin n → Finset (Fin 3) := fun z => if H.Adj a z then (L z).erase c0 else L z
        have hdeg' : ∀ z ∈ A.erase a, degIn H (A.erase a) z ≤ (L' z).card := by
          intro z hzE
          have hzA := (Finset.mem_erase.mp hzE).2
          by_cases haz : H.Adj a z
          · have h1 := degIn_erase_adj haA haz
            have h2 := hdeg2 z hzA
            have h3 := hL2 z hzA
            have h4 : (L z).card - 1 ≤ ((L z).erase c0).card := Finset.pred_card_le_card_erase
            simp only [L', if_pos haz]
            omega
          · have h1 := degIn_erase_not_adj (A := A) haz
            have h2 := hdeg2 z hzA
            have h3 := hL2 z hzA
            simp only [L', if_neg haz]
            omega
        have hbE : b ∈ A.erase a := Finset.mem_erase.mpr ⟨fun h => H.loopless.irrefl a (h ▸ hab), hbA⟩
        have hbslack : degIn H (A.erase a) b < (L' b).card := by
          have h1 := degIn_erase_adj haA hab
          have h2 := hdeg2 b hbA
          have h3 := hL2 b hbA
          simp only [L', if_pos hab, Finset.erase_eq_of_notMem hc0nb]
          omega
        obtain ⟨cE, hcEL, hcEP⟩ := greedy_of_slack hAea_conn hdeg' ⟨b, hbE, hbslack⟩
        refine ⟨fun z => if z = a then c0 else cE z, fun z hzA => ?_, fun x hx y hy hxy => ?_⟩
        · by_cases hza : z = a
          · subst hza; simp [hc0a]
          · simp only [if_neg hza]
            have h1 := hcEL z (Finset.mem_erase.mpr ⟨hza, hzA⟩)
            by_cases haz : H.Adj a z
            · simp only [L', if_pos haz] at h1; exact Finset.mem_of_mem_erase h1
            · simp only [L', if_neg haz] at h1; exact h1
        · by_cases hxa : x = a
          · subst hxa
            have hya : y ≠ x := fun h => H.loopless.irrefl x (h ▸ hxy)
            simp only [ite_true, if_neg hya]
            have h1 := hcEL y (Finset.mem_erase.mpr ⟨hya, hy⟩)
            simp only [L', if_pos hxy] at h1
            exact (Finset.mem_erase.mp h1).1.symm
          · by_cases hya : y = a
            · subst hya
              simp only [if_neg hxa, ite_true]
              have h1 := hcEL x (Finset.mem_erase.mpr ⟨hxa, hx⟩)
              simp only [L', if_pos hxy.symm] at h1
              exact (Finset.mem_erase.mp h1).1
            · simp only [if_neg hxa, if_neg hya]
              exact hcEP x (Finset.mem_erase.mpr ⟨hxa, hx⟩) y (Finset.mem_erase.mpr ⟨hya, hy⟩) hxy
      rcases hchoice with h1 | h2
      · exact solve_dir u v huA hvA huv h1
      · exact solve_dir v u hvA huA huv.symm h2
    · push_neg at hdiff
      obtain ⟨v0, hv0A⟩ := hconn.1
      have hsameL : ∀ v ∈ A, L v = L v0 := by
        intro v hvA
        have hreach := hconn.2 v0 hv0A v hvA
        clear hvA
        induction hreach with
        | refl => rfl
        | @tail a b _ hstep ih => exact (hdiff a hstep.1 b hstep.2.1 hstep.2.2).symm.trans ih
      have hL2v0 : 2 ≤ (L v0).card := hL2 v0 hv0A
      obtain ⟨c0, hc0, c1, hc1, hc01⟩ := Finset.one_lt_card.mp (by omega : 1 < (L v0).card)
      have hA_bip : ∃ col : Fin n → Bool, ∀ u ∈ A, ∀ v ∈ A, H.Adj u v → col u ≠ col v := by
        have hnbr_unique : ∀ u ∈ A, ∀ prev ∈ A, H.Adj u prev →
            ∃ nxt ∈ A, H.Adj u nxt ∧ nxt ≠ prev ∧ ∀ w ∈ A, H.Adj u w → w = prev ∨ w = nxt := by
          intro u huA prev hprev hup
          have h2 := hdeg2 u huA
          unfold degIn at h2
          have hpmem : prev ∈ A.filter (fun w => H.Adj u w) := Finset.mem_filter.mpr ⟨hprev, hup⟩
          have h1 : ((A.filter (fun w => H.Adj u w)).erase prev).card = 1 := by
            rw [Finset.card_erase_of_mem hpmem, h2]
          obtain ⟨nxt, hnxteq⟩ := Finset.card_eq_one.mp h1
          have hmem : nxt ∈ (A.filter (fun w => H.Adj u w)).erase prev := by rw [hnxteq]; simp
          have hne : nxt ≠ prev := (Finset.mem_erase.mp hmem).1
          have hf := Finset.mem_filter.mp (Finset.mem_erase.mp hmem).2
          refine ⟨nxt, hf.1, hf.2, hne, fun w hwA huw => ?_⟩
          by_cases hwp : w = prev
          · exact Or.inl hwp
          · right
            have hwm : w ∈ (A.filter (fun w => H.Adj u w)).erase prev :=
              Finset.mem_erase.mpr ⟨hwp, Finset.mem_filter.mpr ⟨hwA, huw⟩⟩
            rw [hnxteq, Finset.mem_singleton] at hwm
            exact hwm
        have h0ne : (A.filter (fun w => H.Adj v0 w)).Nonempty := by
          rw [← Finset.card_pos]; have := hdeg2 v0 hv0A; unfold degIn at this; omega
        obtain ⟨v1, hv1f⟩ := h0ne
        have hv1A : v1 ∈ A := (Finset.mem_filter.mp hv1f).1
        have hv01 : H.Adj v0 v1 := (Finset.mem_filter.mp hv1f).2
        let step : (Fin n × Fin n) → (Fin n × Fin n) := fun p =>
          if h : p.2 ∈ A ∧ p.1 ∈ A ∧ H.Adj p.2 p.1 then
            (p.2, Classical.choose (hnbr_unique p.2 h.1 p.1 h.2.1 h.2.2))
          else p
        let walk : ℕ → Fin n × Fin n := fun t => step^[t] (v0, v1)
        have hwalk_inv : ∀ t : ℕ, (walk t).1 ∈ A ∧ (walk t).2 ∈ A ∧ H.Adj (walk t).1 (walk t).2 := by
          intro t
          induction t with
          | zero => exact ⟨hv0A, hv1A, hv01⟩
          | succ t ih =>
            have hstep : walk (t + 1) = step (walk t) := Function.iterate_succ_apply' step t (v0, v1)
            rw [hstep]
            have hc : (walk t).2 ∈ A ∧ (walk t).1 ∈ A ∧ H.Adj (walk t).2 (walk t).1 :=
              ⟨ih.2.1, ih.1, ih.2.2.symm⟩
            simp only [step, dif_pos hc]
            have hspec := Classical.choose_spec (hnbr_unique (walk t).2 hc.1 (walk t).1 hc.2.1 hc.2.2)
            exact ⟨hc.1, hspec.1, hspec.2.1⟩
        let seq : ℕ → Fin n := fun t => (walk t).1
        have hseq_mem : ∀ t, seq t ∈ A := fun t => (hwalk_inv t).1
        have hseq_adj : ∀ t, H.Adj (seq t) (seq (t + 1)) := by
          intro t
          have h1 := hwalk_inv t
          have hstep : walk (t + 1) = step (walk t) := Function.iterate_succ_apply' step t (v0, v1)
          have hc : (walk t).2 ∈ A ∧ (walk t).1 ∈ A ∧ H.Adj (walk t).2 (walk t).1 := ⟨h1.2.1, h1.1, h1.2.2.symm⟩
          have h2 : seq (t + 1) = (walk t).2 := by
            simp only [seq, hstep, step, dif_pos hc]
          rw [h2]; exact h1.2.2
        have hseq_ne2 : ∀ t, seq (t + 2) ≠ seq t := by
          intro t
          have h1 := hwalk_inv t
          have hstep1 : walk (t + 1) = step (walk t) := Function.iterate_succ_apply' step t (v0, v1)
          have hstep2 : walk (t + 2) = step (walk (t + 1)) := Function.iterate_succ_apply' step (t + 1) (v0, v1)
          have hc1 : (walk t).2 ∈ A ∧ (walk t).1 ∈ A ∧ H.Adj (walk t).2 (walk t).1 :=
            ⟨h1.2.1, h1.1, h1.2.2.symm⟩
          have hw1 : walk (t + 1) = ((walk t).2, Classical.choose (hnbr_unique (walk t).2 hc1.1 (walk t).1 hc1.2.1 hc1.2.2)) := by
            rw [hstep1]; simp only [step, dif_pos hc1]
          have hspec := Classical.choose_spec (hnbr_unique (walk t).2 hc1.1 (walk t).1 hc1.2.1 hc1.2.2)
          have hc2 : (walk (t + 1)).2 ∈ A ∧ (walk (t + 1)).1 ∈ A ∧ H.Adj (walk (t + 1)).2 (walk (t + 1)).1 := by
            rw [hw1]; exact ⟨hspec.1, hc1.1, hspec.2.1.symm⟩
          have hs2 : seq (t + 2) = (walk (t + 1)).2 := by
            simp only [seq, hstep2, step, dif_pos hc2]
          rw [hs2, hw1]
          exact hspec.2.2.1
        have hstep_inj : ∀ t1 t2, walk (t1 + 1) = walk (t2 + 1) → walk t1 = walk t2 := by
          intro t1 t2 heq
          have h1 := hwalk_inv t1
          have h2 := hwalk_inv t2
          have hstep1 : walk (t1 + 1) = step (walk t1) := Function.iterate_succ_apply' step t1 (v0, v1)
          have hstep2 : walk (t2 + 1) = step (walk t2) := Function.iterate_succ_apply' step t2 (v0, v1)
          have hc1 : (walk t1).2 ∈ A ∧ (walk t1).1 ∈ A ∧ H.Adj (walk t1).2 (walk t1).1 := ⟨h1.2.1, h1.1, h1.2.2.symm⟩
          have hc2 : (walk t2).2 ∈ A ∧ (walk t2).1 ∈ A ∧ H.Adj (walk t2).2 (walk t2).1 := ⟨h2.2.1, h2.1, h2.2.2.symm⟩
          rw [hstep1, hstep2] at heq
          simp only [step, dif_pos hc1, dif_pos hc2] at heq
          have hmid : (walk t1).2 = (walk t2).2 := (Prod.mk.inj heq).1
          have hnxt : Classical.choose (hnbr_unique (walk t1).2 hc1.1 (walk t1).1 hc1.2.1 hc1.2.2) =
              Classical.choose (hnbr_unique (walk t2).2 hc2.1 (walk t2).1 hc2.2.1 hc2.2.2) := (Prod.mk.inj heq).2
          have hsp1 := Classical.choose_spec (hnbr_unique (walk t1).2 hc1.1 (walk t1).1 hc1.2.1 hc1.2.2)
          have hsp2 := Classical.choose_spec (hnbr_unique (walk t2).2 hc2.1 (walk t2).1 hc2.2.1 hc2.2.2)
          have hfirst : (walk t1).1 = (walk t2).1 := by
            rcases hsp1.2.2.2 (walk t2).1 h2.1 (hmid ▸ h2.2.2.symm) with h | h
            · exact h.symm
            · exfalso
              rw [hnxt] at h
              exact hsp2.2.2.1 h.symm
          exact Prod.ext hfirst hmid
        have hper_ex : ∃ p > 0, walk p = walk 0 := by
          have hfin : ¬ Function.Injective (fun k : Fin (n * n + 1) => walk k.val) := by
            intro hinj
            have hle := Fintype.card_le_of_injective _ hinj
            simp only [Fintype.card_prod, Fintype.card_fin] at hle
            omega
          have hpair : ∃ i j : ℕ, i < j ∧ walk i = walk j := by
            by_contra hno
            push_neg at hno
            apply hfin
            intro i j heq
            rcases lt_trichotomy i.val j.val with hlt | heqv | hgt
            · exact (hno i.val j.val hlt heq).elim
            · exact Fin.ext heqv
            · exact (hno j.val i.val hgt heq.symm).elim
          obtain ⟨i, j, hij, heq⟩ := hpair
          have hshift : ∀ d k, walk (k + d) = walk k → walk d = walk 0 := by
            intro d k
            induction k with
            | zero => intro h; simpa using h
            | succ k ih =>
              intro h
              apply ih
              apply hstep_inj
              have : k + 1 + d = (k + d) + 1 := by omega
              rw [← this]; exact h
          exact ⟨j - i, by omega, hshift (j - i) i (by rw [show i + (j - i) = j by omega]; exact heq.symm)⟩
        let p := Nat.find hper_ex
        have hp_pos : 0 < p := (Nat.find_spec hper_ex).1
        have hp_eq : walk p = walk 0 := (Nat.find_spec hper_ex).2
        have hwalk_per : ∀ t, walk (t + p) = walk t := by
          intro t
          induction t with
          | zero => simpa using hp_eq
          | succ t ih =>
            have h1 : walk (t + 1 + p) = step (walk (t + p)) := by
              rw [show t + 1 + p = (t + p) + 1 by omega]; exact Function.iterate_succ_apply' step (t + p) (v0, v1)
            have h2 : walk (t + 1) = step (walk t) := Function.iterate_succ_apply' step t (v0, v1)
            rw [h1, ih, ← h2]
        have hseq_per : ∀ t, seq (t + p) = seq t := fun t => congrArg Prod.fst (hwalk_per t)
        have hseq_surj : ∀ z ∈ A, ∃ t < p, seq t = z := by
          have himg_closed : ∀ t, ∀ w ∈ A, H.Adj (seq t) w → ∃ s, seq s = w := by
            intro t w hwA hadj
            have hstep_prev : seq (t + p) = seq t := hseq_per t
            have htp : 0 < t + p := by omega
            have hprev_adj : H.Adj (seq (t + p - 1)) (seq (t + p)) := by
              have := hseq_adj (t + p - 1)
              rwa [show t + p - 1 + 1 = t + p by omega] at this
            rw [hstep_prev] at hprev_adj
            have hnext_adj : H.Adj (seq t) (seq (t + 1)) := hseq_adj t
            have hne_pn : seq (t + 1) ≠ seq (t + p - 1) := by
              have h1 := hseq_ne2 (t + p - 1)
              have h2 : t + p - 1 + 2 = (t + 1) + p := by omega
              rw [h2, hseq_per] at h1
              exact h1
            obtain ⟨nxt, _, _, _, hall⟩ := hnbr_unique (seq t) (hseq_mem t) (seq (t + p - 1)) (hseq_mem _) hprev_adj.symm
            have hnxt_eq : nxt = seq (t + 1) := by
              rcases hall (seq (t + 1)) (hseq_mem _) hnext_adj with h | h
              · exact (hne_pn h).elim
              · exact h.symm
            rcases hall w hwA hadj with rfl | rfl
            · exact ⟨t + p - 1, rfl⟩
            · exact ⟨t + 1, hnxt_eq.symm⟩
          intro z hzA
          have hreach := hconn.2 v0 hv0A z hzA
          clear hzA
          have hex : ∃ t, seq t = z := by
            induction hreach with
            | refl => exact ⟨0, rfl⟩
            | @tail a b _ hstep ih =>
              obtain ⟨t, rfl⟩ := ih
              exact himg_closed t b hstep.2.1 hstep.2.2
          obtain ⟨t, rfl⟩ := hex
          have hmod : ∀ k, seq (k % p) = seq k := by
            intro k
            have hdiv := Nat.div_add_mod k p
            have hmul : ∀ q r, seq (r + p * q) = seq r := by
              intro q r
              induction q with
              | zero => simp
              | succ q ih =>
                rw [show r + p * (q + 1) = (r + p * q) + p by ring, hseq_per, ih]
            conv_rhs => rw [← hdiv, Nat.add_comm]
            exact (hmul (k / p) (k % p)).symm
          exact ⟨t % p, Nat.mod_lt t hp_pos, hmod t⟩
        have hseq_inj : ∀ i < p, ∀ j < p, seq i = seq j → i = j := by
          by_contra hnot
          push_neg at hnot
          obtain ⟨i, hi, j, hj, heq, hne⟩ := hnot
          have hpair : ∃ a < p, ∃ b < p, a < b ∧ seq a = seq b := by
            rcases lt_or_gt_of_ne hne with h | h
            · exact ⟨i, hi, j, hj, h, heq⟩
            · exact ⟨j, hj, i, hi, h, heq.symm⟩
          obtain ⟨a, ha, b, hb, hab, hseq_ab⟩ := hpair
          have hcard_le : A.card ≤ p - 1 := by
            have hsub : A ⊆ ((Finset.range p).erase b).image seq := by
              intro z hz
              obtain ⟨t, ht, rfl⟩ := hseq_surj z hz
              by_cases htb : t = b
              · subst htb
                exact Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨Nat.ne_of_lt hab, Finset.mem_range.mpr ha⟩, hseq_ab⟩
              · exact Finset.mem_image.mpr ⟨t, Finset.mem_erase.mpr ⟨htb, Finset.mem_range.mpr ht⟩, rfl⟩
            have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
            rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hb), Finset.card_range] at h1
            exact h1
          have hseq_rev_or_fwd : (seq (a + 1) = seq (b + 1)) ∨ (seq (a + 1) = seq (b + p - 1)) := by
            have hprev_b : H.Adj (seq b) (seq (b + p - 1)) := by
              have h1 := hseq_adj (b + p - 1)
              rw [show b + p - 1 + 1 = b + p by omega, hseq_per] at h1
              exact h1.symm
            have hnext_b : H.Adj (seq b) (seq (b + 1)) := hseq_adj b
            have hne_b : seq (b + 1) ≠ seq (b + p - 1) := by
              have h1 := hseq_ne2 (b + p - 1)
              rw [show b + p - 1 + 2 = (b + 1) + p by omega, hseq_per] at h1
              exact h1
            obtain ⟨nxt, _, _, _, hall⟩ := hnbr_unique (seq b) (hseq_mem b) (seq (b + p - 1)) (hseq_mem _) hprev_b
            have hnxt_eq : nxt = seq (b + 1) := by
              rcases hall (seq (b + 1)) (hseq_mem _) hnext_b with h | h
              · exact (hne_b h).elim
              · exact h.symm
            rcases hall (seq (a + 1)) (hseq_mem _) (hseq_ab ▸ hseq_adj a) with h | h
            · exact Or.inr h
            · exact Or.inl (h.trans hnxt_eq)
          rcases hseq_rev_or_fwd with hfwd | hrev
          · have hwalk_eq : walk a = walk b := by
              have h1 : (walk a).2 = seq (a + 1) := by
                have hs := hwalk_inv a
                have hca : (walk a).2 ∈ A ∧ (walk a).1 ∈ A ∧ H.Adj (walk a).2 (walk a).1 := ⟨hs.2.1, hs.1, hs.2.2.symm⟩
                have hst : walk (a + 1) = step (walk a) := Function.iterate_succ_apply' step a (v0, v1)
                simp only [seq, hst, step, dif_pos hca]
              have h2 : (walk b).2 = seq (b + 1) := by
                have hs := hwalk_inv b
                have hcb : (walk b).2 ∈ A ∧ (walk b).1 ∈ A ∧ H.Adj (walk b).2 (walk b).1 := ⟨hs.2.1, hs.1, hs.2.2.symm⟩
                have hst : walk (b + 1) = step (walk b) := Function.iterate_succ_apply' step b (v0, v1)
                simp only [seq, hst, step, dif_pos hcb]
              exact Prod.ext hseq_ab (h1.trans (hfwd.trans h2.symm))
            have hshift : ∀ k, walk (k + (b - a)) = walk k → walk (b - a) = walk 0 := by
              intro k
              induction k with
              | zero => intro h; simpa using h
              | succ k ih =>
                intro h
                apply ih
                apply hstep_inj
                rw [show k + 1 + (b - a) = (k + (b - a)) + 1 by omega] at h
                exact h
            have hba := hshift a (by rw [show a + (b - a) = b by omega]; exact hwalk_eq.symm)
            have hmin := Nat.find_min hper_ex (show b - a < p by omega)
            exact hmin ⟨by omega, hba⟩
          · have hsym : ∀ d, d ≤ b - a → seq (a + d) = seq (b + p - d) := by
              intro d
              induction d using Nat.strong_induction_on with
              | _ d ih =>
                intro hd
                match d with
                | 0 => simp [hseq_ab, hseq_per]
                | 1 => simpa using hrev
                | d + 2 =>
                  have heq0 := ih d (by omega) (by omega)
                  have heq1 := ih (d + 1) (by omega) (by omega)
                  have hadj1 : H.Adj (seq (a + d + 1)) (seq (a + d)) := (hseq_adj (a + d)).symm
                  have hadj2 : H.Adj (seq (a + d + 1)) (seq (a + d + 2)) := hseq_adj (a + d + 1)
                  have hadj3 : H.Adj (seq (b + p - (d + 1))) (seq (b + p - (d + 2))) := by
                    have h1 := hseq_adj (b + p - (d + 2))
                    rw [show b + p - (d + 2) + 1 = b + p - (d + 1) by omega] at h1
                    exact h1.symm
                  have hne_a : seq (a + d + 2) ≠ seq (a + d) := hseq_ne2 (a + d)
                  have hne_b : seq (b + p - (d + 2)) ≠ seq (b + p - d) := by
                    have h1 := hseq_ne2 (b + p - (d + 2))
                    rw [show b + p - (d + 2) + 2 = b + p - d by omega] at h1
                    exact h1.symm
                  obtain ⟨nxt, _, _, _, hall⟩ := hnbr_unique (seq (a + d + 1)) (hseq_mem _) (seq (a + d)) (hseq_mem _) hadj1
                  have hnxt_eq : nxt = seq (a + d + 2) := by
                    rcases hall (seq (a + d + 2)) (hseq_mem _) hadj2 with h | h
                    · exact (hne_a h).elim
                    · exact h.symm
                  rcases hall (seq (b + p - (d + 2))) (hseq_mem _) (heq1 ▸ hadj3) with h | h
                  · exact (hne_b (h.trans heq0)).elim
                  · exact (h.trans hnxt_eq).symm
            have hmid : (b - a) % 2 = 0 ∨ (b - a) % 2 = 1 := by omega
            rcases hmid with hev | hod
            · set d := (b - a) / 2
              have hstep1 := hsym (d - 1) (by omega)
              have hstep2 := hsym (d + 1) (by omega)
              have hd_pos : 0 < d := by omega
              have h2eq : seq (a + d - 1) = seq (a + d + 1) := by
                have h1 : b + p - (d - 1) = (a + d + 1) + p := by omega
                have h2 : a + (d - 1) = a + d - 1 := by omega
                rw [h2, h1, hseq_per] at hstep1
                exact hstep1
              have hne2 := hseq_ne2 (a + d - 1)
              rw [show a + d - 1 + 2 = a + d + 1 by omega] at hne2
              exact hne2 h2eq.symm
            · set d := (b - a) / 2
              have hstep1 := hsym d (by omega)
              have h1 : b + p - d = (a + d + 1) + p := by omega
              rw [h1, hseq_per] at hstep1
              exact H.loopless.irrefl (seq (a + d)) (hstep1 ▸ hseq_adj (a + d))
        have hp_eq_card : p = A.card := by
          have himg : (Finset.range p).image seq = A := by
            ext z
            simp only [Finset.mem_image, Finset.mem_range]
            constructor
            · rintro ⟨t, _, rfl⟩; exact hseq_mem t
            · exact hseq_surj z
          rw [← himg, Finset.card_image_of_injOn (fun i hi j hj heq => hseq_inj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) heq), Finset.card_range]
        let posOf : Fin n → ℕ := fun z =>
          if hz : z ∈ A then Classical.choose (hseq_surj z hz) else 0
        have hpos_spec : ∀ z (hz : z ∈ A), posOf z < p ∧ seq (posOf z) = z := by
          intro z hz
          simp only [posOf, dif_pos hz]
          exact Classical.choose_spec (hseq_surj z hz)
        refine ⟨fun z => decide (posOf z % 2 = 0), fun u hu v hv huv => ?_⟩
        set i := posOf u
        set j := posOf v
        obtain ⟨hi, hsequ⟩ := hpos_spec u hu
        obtain ⟨hj, hseqj⟩ := hpos_spec v hv
        have hi' : i < p := hi
        have hj' : j < p := hj
        have huv' : H.Adj (seq i) v := by rwa [hsequ]
        have hprev_i : H.Adj (seq i) (seq (i + p - 1)) := by
          have h1 := hseq_adj (i + p - 1)
          rw [show i + p - 1 + 1 = i + p by omega, hseq_per] at h1
          exact h1.symm
        have hnext_i : H.Adj (seq i) (seq (i + 1)) := hseq_adj i
        have hne_i : seq (i + 1) ≠ seq (i + p - 1) := by
          have h1 := hseq_ne2 (i + p - 1)
          rw [show i + p - 1 + 2 = (i + 1) + p by omega, hseq_per] at h1
          exact h1
        obtain ⟨nxt, _, _, _, hall⟩ := hnbr_unique (seq i) (hseq_mem i) (seq (i + p - 1)) (hseq_mem _) hprev_i
        have hnxt_eq : nxt = seq (i + 1) := by
          rcases hall (seq (i + 1)) (hseq_mem _) hnext_i with h | h
          · exact (hne_i h).elim
          · exact h.symm
        have hpeven : p % 2 = 0 := by rw [hp_eq_card]; exact heven
        have hp2 : 2 ≤ p := by rw [hp_eq_card]; omega
        rcases hall v hv huv' with hvp | hvn
        · have hj_eq : j = (i + p - 1) % p := by
            apply hseq_inj j hj' ((i + p - 1) % p) (Nat.mod_lt _ hp_pos)
            rw [hseqj, hvp]
            have hmod : ∀ k, seq (k % p) = seq k := by
              intro k
              have hdiv := Nat.div_add_mod k p
              have hmul : ∀ q r, seq (r + p * q) = seq r := by
                intro q r
                induction q with
                | zero => simp
                | succ q ih => rw [show r + p * (q + 1) = (r + p * q) + p by ring, hseq_per, ih]
              conv_rhs => rw [← hdiv, Nat.add_comm]
              exact (hmul (k / p) (k % p)).symm
            exact (hmod _).symm
          have hpar : j % 2 ≠ i % 2 := by
            rw [hj_eq]
            by_cases hi0 : i = 0
            · rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt (show p - 1 < p by omega)]; omega
            · rw [show i + p - 1 = (i - 1) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (show i - 1 < p by omega)]; omega
          intro hdec
          have : (i % 2 = 0) ↔ (j % 2 = 0) := by
            simpa [i, j] using congrArg (fun b => b = true) hdec
          omega
        · rw [hnxt_eq] at hvn
          have hj_eq : j = (i + 1) % p := by
            apply hseq_inj j hj' ((i + 1) % p) (Nat.mod_lt _ hp_pos)
            rw [hseqj, hvn]
            by_cases hi1 : i + 1 < p
            · rw [Nat.mod_eq_of_lt hi1]
            · have : i + 1 = p := by omega
              rw [this, Nat.mod_self]
              have := hseq_per 0; simpa using this
          have hpar : j % 2 ≠ i % 2 := by
            rw [hj_eq]
            by_cases hi1 : i + 1 < p
            · rw [Nat.mod_eq_of_lt hi1]; omega
            · have : i + 1 = p := by omega
              rw [this, Nat.mod_self]; omega
          intro hdec
          have : (i % 2 = 0) ↔ (j % 2 = 0) := by
            simpa [i, j] using congrArg (fun b => b = true) hdec
          omega
      obtain ⟨col, hcol⟩ := hA_bip
      refine ⟨fun z => if col z then c0 else c1, fun z hz => ?_, fun u hu v hv huv => ?_⟩
      · dsimp only
        rw [hsameL z hz]
        by_cases hcz : col z <;> simp [hcz, hc0, hc1]
      · dsimp only
        have hne := hcol u hu v hv huv
        cases hcu : col u <;> cases hcv : col v <;> simp [hcu, hcv, hc01, hc01.symm] at hne ⊢

private lemma bad_comp_bound_aux :
    ∀ (m : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
      (A : Finset (Fin n)) (d : Fin n → ℕ) (L : Fin n → Finset (Fin 3)),
      A.card ≤ m → Conn H A → ¬ IsK4 H A →
      (∀ v ∈ A, degIn H A v + d v ≤ 3) →
      (∀ v ∈ A, 3 - d v ≤ (L v).card) →
      ¬ ListColorable H A L →
      A.card + 6 ≤ 3 * A.sum d := by
  intro m
  induction m with
  | zero =>
    intro H _ A d L hm hconn _ _ _ _
    have := Finset.card_pos.mpr hconn.1
    omega
  | succ m ih =>
    intro H _ A d L hm hconn hnk4 hdeg3 hL hnc
    classical
    have hdegL : ∀ v ∈ A, degIn H A v ≤ (L v).card := fun v hv => by
      have := hdeg3 v hv; have := hL v hv; omega
    have htight : ∀ v ∈ A, degIn H A v = (L v).card := by
      intro v hv
      by_contra hne
      have hlt : degIn H A v < (L v).card := lt_of_le_of_ne (hdegL v hv) hne
      exact hnc (greedy_of_slack hconn hdegL ⟨v, hv, hlt⟩)
    have htight3 : ∀ v ∈ A, degIn H A v + d v = 3 := by
      intro v hv
      have h1 := hdeg3 v hv
      have h2 := hL v hv
      have h3 := htight v hv
      omega
    by_cases hcard1 : A.card = 1
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard1
      have hdeg0 : degIn H {v} v = 0 := by
        unfold degIn
        have : ({v} : Finset (Fin n)).filter (fun w => H.Adj v w) = ∅ := by
          ext w; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]; rintro rfl; exact H.loopless.irrefl _
        rw [this]; rfl
      have hd3 : d v = 3 := by
        have := htight3 v (Finset.mem_singleton_self v); omega
      simp [hd3]
    · have hcard2 : 2 ≤ A.card := by
        have := Finset.card_pos.mpr hconn.1; omega
      have hdeg_pos : ∀ v ∈ A, 1 ≤ degIn H A v := by
        intro v hv
        obtain ⟨w, hwA, hwv⟩ := Finset.exists_mem_ne (by omega : 1 < A.card) v
        have hreach := hconn.2 v hv w hwA
        have hex : ∃ u ∈ A, H.Adj v u := by
          cases hreach using Relation.ReflTransGen.head_induction_on with
          | refl => exact (hwv rfl).elim
          | head hstep _ => exact ⟨_, hstep.2.1, hstep.2.2⟩
        obtain ⟨u, huA, hvu⟩ := hex
        exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huA, hvu⟩⟩
      by_cases hleaf : ∃ v ∈ A, degIn H A v = 1
      · obtain ⟨v, hvA, hv1⟩ := hleaf
        have hvN1 : (A.filter (fun w => H.Adj v w)).card = 1 := hv1
        obtain ⟨u, hueq⟩ := Finset.card_eq_one.mp hvN1
        have humem : u ∈ A.filter (fun w => H.Adj v w) := by rw [hueq]; simp
        have huA : u ∈ A := (Finset.mem_filter.mp humem).1
        have hvu : H.Adj v u := (Finset.mem_filter.mp humem).2
        have huv_ne : u ≠ v := fun h => H.loopless.irrefl v (h ▸ hvu)
        have hLv1 : (L v).card = 1 := by have := htight v hvA; omega
        obtain ⟨c0, hc0eq⟩ := Finset.card_eq_one.mp hLv1
        have hc0v : c0 ∈ L v := by rw [hc0eq]; simp
        set A' := A.erase v
        have hA'card : A'.card ≤ m := by rw [Finset.card_erase_of_mem hvA]; omega
        have hA'conn : Conn H A' := by
          refine ⟨⟨u, Finset.mem_erase.mpr ⟨huv_ne, huA⟩⟩, fun a ha b hb => ?_⟩
          have step_no_v : ∀ {q}, ReachIn H A a q → (q ∈ A' → ReachIn H A' a q) ∧ (q = v → ReachIn H A' a u) := by
            intro q hq
            induction hq with
            | refl => exact ⟨fun _ => Relation.ReflTransGen.refl, fun hav => ((Finset.mem_erase.mp ha).1 hav).elim⟩
            | @tail r s _ hstep ih =>
              by_cases hrv : r = v
              · have hru : ReachIn H A' a u := ih.2 hrv
                have hsu : s = u := by
                  have : s ∈ A.filter (fun w => H.Adj v w) := Finset.mem_filter.mpr ⟨hstep.2.1, hrv ▸ hstep.2.2⟩
                  rw [hueq, Finset.mem_singleton] at this; exact this
                exact ⟨fun _ => hsu ▸ hru, fun hsv => (H.loopless.irrefl v (by simpa [hrv, hsv] using hstep.2.2)).elim⟩
              · have hr' : r ∈ A' := Finset.mem_erase.mpr ⟨hrv, hstep.1⟩
                have hreach_r : ReachIn H A' a r := ih.1 hr'
                refine ⟨fun hs' => Relation.ReflTransGen.tail hreach_r ⟨hr', hs', hstep.2.2⟩, fun hsv => ?_⟩
                have hru : r = u := by
                  have : r ∈ A.filter (fun w => H.Adj v w) := Finset.mem_filter.mpr ⟨hstep.1, (hsv ▸ hstep.2.2).symm⟩
                  rw [hueq, Finset.mem_singleton] at this; exact this
                exact hru ▸ hreach_r
          exact (step_no_v (hconn.2 a (Finset.mem_erase.mp ha).2 b (Finset.mem_erase.mp hb).2)).1 hb
        have hA'nk4 : ¬ IsK4 H A' := by
          intro hk4
          have huA' : u ∈ A' := Finset.mem_erase.mpr ⟨huv_ne, huA⟩
          have h3u : degIn H A' u = 3 := by
            have heq : A'.filter (fun w => H.Adj u w) = A'.erase u := by
              ext w
              simp only [Finset.mem_filter, Finset.mem_erase]
              constructor
              · rintro ⟨hw, hadj⟩; exact ⟨fun h => H.loopless.irrefl u (h ▸ hadj), hw⟩
              · rintro ⟨hne, hw⟩; exact ⟨hw, hk4.2 u huA' w hw hne.symm⟩
            unfold degIn; rw [heq, Finset.card_erase_of_mem huA', hk4.1]
          dsimp only [A'] at h3u
          have h1 := degIn_erase_adj hvA hvu
          have h2 := htight3 u huA
          omega
        let d' : Fin n → ℕ := fun z => if z = u then d u + 1 else d z
        let L' : Fin n → Finset (Fin 3) := fun z => if z = u then (L u).erase c0 else L z
        have hdeg3' : ∀ z ∈ A', degIn H A' z + d' z ≤ 3 := by
          intro z hz
          have hzA := (Finset.mem_erase.mp hz).2
          dsimp only [A']
          by_cases hzu : z = u
          · subst hzu
            have h1 := degIn_erase_adj hvA hvu
            have h2 := hdeg3 z hzA
            simp only [d', ite_true]
            omega
          · have hnvz : ¬ H.Adj v z := by
              intro hadj
              have : z ∈ A.filter (fun w => H.Adj v w) := Finset.mem_filter.mpr ⟨hzA, hadj⟩
              rw [hueq, Finset.mem_singleton] at this; exact hzu this
            have h1 := degIn_erase_not_adj (A := A) hnvz
            have h2 := hdeg3 z hzA
            simp only [d', if_neg hzu]
            omega
        have hL' : ∀ z ∈ A', 3 - d' z ≤ (L' z).card := by
          intro z hz
          have hzA := (Finset.mem_erase.mp hz).2
          by_cases hzu : z = u
          · subst hzu
            have h1 := hL z hzA
            have h2 : (L z).card - 1 ≤ ((L z).erase c0).card := Finset.pred_card_le_card_erase
            simp only [d', L', ite_true]
            omega
          · simp only [d', L', if_neg hzu]; exact hL z hzA
        have hnc' : ¬ ListColorable H A' L' := by
          rintro ⟨c', hc'L, hc'P⟩
          apply hnc
          refine ⟨fun z => if z = v then c0 else c' z, fun z hzA => ?_, fun a ha b hb hab => ?_⟩
          · by_cases hzv : z = v
            · subst hzv; simp [hc0v]
            · simp only [if_neg hzv]
              have h1 := hc'L z (Finset.mem_erase.mpr ⟨hzv, hzA⟩)
              by_cases hzu : z = u
              · subst hzu; simp only [L', ite_true] at h1; exact Finset.mem_of_mem_erase h1
              · simp only [L', if_neg hzu] at h1; exact h1
          · by_cases hav : a = v
            · subst hav
              have hbu : b = u := by
                have : b ∈ A.filter (fun w => H.Adj a w) := Finset.mem_filter.mpr ⟨hb, hab⟩
                rw [hueq, Finset.mem_singleton] at this; exact this
              subst hbu
              simp only [ite_true, if_neg huv_ne]
              have h1 := hc'L b (Finset.mem_erase.mpr ⟨huv_ne, hb⟩)
              simp only [L', ite_true] at h1
              exact (Finset.mem_erase.mp h1).1.symm
            · by_cases hbv : b = v
              · subst hbv
                have hau : a = u := by
                  have : a ∈ A.filter (fun w => H.Adj b w) := Finset.mem_filter.mpr ⟨ha, hab.symm⟩
                  rw [hueq, Finset.mem_singleton] at this; exact this
                subst hau
                simp only [if_neg huv_ne, ite_true]
                have h1 := hc'L a (Finset.mem_erase.mpr ⟨huv_ne, ha⟩)
                simp only [L', ite_true] at h1
                exact (Finset.mem_erase.mp h1).1
              · simp only [if_neg hav, if_neg hbv]
                exact hc'P a (Finset.mem_erase.mpr ⟨hav, ha⟩) b (Finset.mem_erase.mpr ⟨hbv, hb⟩) hab
        have hih := ih H A' d' L' hA'card hA'conn hA'nk4 hdeg3' hL' hnc'
        have hdv : d v = 2 := by have := htight3 v hvA; omega
        have hsum_eq : A'.sum d' + 1 = A.sum d := by
          have huA' : u ∈ A' := Finset.mem_erase.mpr ⟨huv_ne, huA⟩
          have h1 : A'.sum d' = A'.sum d + 1 := by
            rw [← Finset.add_sum_erase _ d' huA', ← Finset.add_sum_erase _ d huA']
            have hrest : (A'.erase u).sum d' = (A'.erase u).sum d :=
              Finset.sum_congr rfl (fun z hz => by simp [d', (Finset.mem_erase.mp hz).1])
            change d' u + (A'.erase u).sum d' = d u + (A'.erase u).sum d + 1
            rw [hrest]
            simp only [d', ite_true]
            omega
          have h2 : A.sum d = d v + A'.sum d := (Finset.add_sum_erase A d hvA).symm
          omega
        have hcard_eq : A'.card + 1 = A.card := Finset.card_erase_add_one hvA
        omega
      · push_neg at hleaf
        have hdeg23 : ∀ v ∈ A, 2 ≤ degIn H A v ∧ degIn H A v ≤ 3 := fun v hv => by
          have h1 := hdeg_pos v hv
          have h2 := hleaf v hv
          have h3 := hdeg3 v hv
          omega
        by_cases hbr : ∃ u ∈ A, ∃ w ∈ A, H.Adj u w ∧ ¬ ReachIn (H.deleteEdges {s(u, w)}) A u w
        · obtain ⟨u, huA, w, hwA, huw, hnob⟩ := hbr
          set H' := H.deleteEdges {s(u, w)}
          set A1 := comp H' A u
          set A2 := comp H' A w
          have hdisj : Disjoint A1 A2 := by
            rw [Finset.disjoint_left]
            intro z hz1 hz2
            exact hnob (Relation.ReflTransGen.trans (mem_comp_iff.mp hz1).2 (reachIn_symm (mem_comp_iff.mp hz2).2))
          have huni : A1 ∪ A2 = A := by
            ext z
            simp only [Finset.mem_union]
            constructor
            · rintro (h | h) <;> exact comp_subset h
            · intro hzA
              have hreach := hconn.2 u huA z hzA
              clear hzA
              induction hreach with
              | refl => exact Or.inl (self_mem_comp huA)
              | @tail a b _ hstep ih =>
                by_cases hba : s(a, b) = s(u, w)
                · rcases Sym2.eq_iff.mp hba with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact Or.inr (self_mem_comp hwA)
                  · exact Or.inl (self_mem_comp huA)
                · have hab' : H'.Adj a b := SimpleGraph.deleteEdges_adj.mpr ⟨hstep.2.2, fun hm => hba (Set.mem_singleton_iff.mp hm)⟩
                  rcases ih with ha1 | ha2
                  · exact Or.inl (mem_comp_iff.mpr ⟨hstep.2.1, Relation.ReflTransGen.tail (mem_comp_iff.mp ha1).2 ⟨hstep.1, hstep.2.1, hab'⟩⟩)
                  · exact Or.inr (mem_comp_iff.mpr ⟨hstep.2.1, Relation.ReflTransGen.tail (mem_comp_iff.mp ha2).2 ⟨hstep.1, hstep.2.1, hab'⟩⟩)
          have huA1 : u ∈ A1 := self_mem_comp huA
          have hwA2 : w ∈ A2 := self_mem_comp hwA
          have hA1card : A1.card ≤ m := by
            have h1 := Finset.card_union_of_disjoint hdisj
            rw [huni] at h1
            have hpos : 0 < A2.card := Finset.card_pos.mpr ⟨w, hwA2⟩
            omega
          have hA2card : A2.card ≤ m := by
            have h1 := Finset.card_union_of_disjoint hdisj
            rw [huni] at h1
            have hpos : 0 < A1.card := Finset.card_pos.mpr ⟨u, huA1⟩
            omega
          have hdeg_A1 : ∀ z ∈ A1, degIn H' A1 z + (if z = u then 1 else 0) = degIn H A z := by
            intro z hz1
            have hzA := comp_subset hz1
            have hzw : z ≠ w := fun h => Finset.disjoint_left.mp hdisj hz1 (h ▸ hwA2)
            have hfilt : A1.filter (fun q => H'.Adj z q) =
                if z = u then (A.filter (fun q => H.Adj z q)).erase w else A.filter (fun q => H.Adj z q) := by
              split_ifs with hzu
              · subst hzu
                ext q
                simp only [Finset.mem_filter, Finset.mem_erase]
                constructor
                · rintro ⟨hq1, hadj'⟩
                  have h' := SimpleGraph.deleteEdges_adj.mp hadj'
                  exact ⟨fun h => h'.2 (by subst h; simp), comp_subset hq1, h'.1⟩
                · rintro ⟨hqw, hqA, hadj⟩
                  have hne : s(z, q) ≠ s(z, w) := by
                    intro heq
                    rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨hzw', rfl⟩
                    · exact hqw rfl
                    · exact H.loopless.irrefl _ (hzw' ▸ huw)
                  have hadj' : H'.Adj z q := SimpleGraph.deleteEdges_adj.mpr ⟨hadj, fun hm => hne (Set.mem_singleton_iff.mp hm)⟩
                  exact ⟨mem_comp_iff.mpr ⟨hqA, Relation.ReflTransGen.tail (mem_comp_iff.mp hz1).2 ⟨hzA, hqA, hadj'⟩⟩, hadj'⟩
              · ext q
                simp only [Finset.mem_filter]
                constructor
                · rintro ⟨hq1, hadj'⟩; exact ⟨comp_subset hq1, (SimpleGraph.deleteEdges_adj.mp hadj').1⟩
                · rintro ⟨hqA, hadj⟩
                  have hne : s(z, q) ≠ s(u, w) := by
                    intro heq
                    rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
                    · exact hzu rfl
                    · exact hzw rfl
                  have hadj' : H'.Adj z q := SimpleGraph.deleteEdges_adj.mpr ⟨hadj, fun hm => hne (Set.mem_singleton_iff.mp hm)⟩
                  exact ⟨mem_comp_iff.mpr ⟨hqA, Relation.ReflTransGen.tail (mem_comp_iff.mp hz1).2 ⟨hzA, hqA, hadj'⟩⟩, hadj'⟩
            unfold degIn
            rw [hfilt]
            split_ifs with hzu
            · subst hzu
              exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hwA, huw⟩)
            · simp
          have hdeg_A2 : ∀ z ∈ A2, degIn H' A2 z + (if z = w then 1 else 0) = degIn H A z := by
            intro z hz2
            have hzA := comp_subset hz2
            have hzu : z ≠ u := fun h => Finset.disjoint_left.mp hdisj (h ▸ huA1) hz2
            have hfilt : A2.filter (fun q => H'.Adj z q) =
                if z = w then (A.filter (fun q => H.Adj z q)).erase u else A.filter (fun q => H.Adj z q) := by
              split_ifs with hzw
              · subst hzw
                ext q
                simp only [Finset.mem_filter, Finset.mem_erase]
                constructor
                · rintro ⟨hq2, hadj'⟩
                  have h' := SimpleGraph.deleteEdges_adj.mp hadj'
                  exact ⟨fun h => h'.2 (by subst h; exact Set.mem_singleton_iff.mpr Sym2.eq_swap), comp_subset hq2, h'.1⟩
                · rintro ⟨hqu, hqA, hadj⟩
                  have hne : s(z, q) ≠ s(u, z) := by
                    intro heq
                    rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
                    · exact H.loopless.irrefl z huw
                    · exact hqu rfl
                  have hadj' : H'.Adj z q := SimpleGraph.deleteEdges_adj.mpr ⟨hadj, fun hm => hne (Set.mem_singleton_iff.mp hm)⟩
                  exact ⟨mem_comp_iff.mpr ⟨hqA, Relation.ReflTransGen.tail (mem_comp_iff.mp hz2).2 ⟨hzA, hqA, hadj'⟩⟩, hadj'⟩
              · ext q
                simp only [Finset.mem_filter]
                constructor
                · rintro ⟨hq2, hadj'⟩; exact ⟨comp_subset hq2, (SimpleGraph.deleteEdges_adj.mp hadj').1⟩
                · rintro ⟨hqA, hadj⟩
                  have hne : s(z, q) ≠ s(u, w) := by
                    intro heq
                    rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
                    · exact hzu rfl
                    · exact hzw rfl
                  have hadj' : H'.Adj z q := SimpleGraph.deleteEdges_adj.mpr ⟨hadj, fun hm => hne (Set.mem_singleton_iff.mp hm)⟩
                  exact ⟨mem_comp_iff.mpr ⟨hqA, Relation.ReflTransGen.tail (mem_comp_iff.mp hz2).2 ⟨hzA, hqA, hadj'⟩⟩, hadj'⟩
            unfold degIn
            rw [hfilt]
            split_ifs with hzw
            · subst hzw
              exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨huA, huw.symm⟩)
            · simp
          have hA1col : ListColorable H' A1 L := greedy_of_slack (comp_conn huA)
            (fun z hz => by have h1 := hdeg_A1 z hz; have h2 := hdegL z (comp_subset hz); omega)
            ⟨u, huA1, by have h1 := hdeg_A1 u huA1; have h2 := hdegL u huA; simp only [ite_true] at h1; omega⟩
          have hA2col : ListColorable H' A2 L := greedy_of_slack (comp_conn hwA)
            (fun z hz => by have h1 := hdeg_A2 z hz; have h2 := hdegL z (comp_subset hz); omega)
            ⟨w, hwA2, by have h1 := hdeg_A2 w hwA2; have h2 := hdegL w hwA; simp only [ite_true] at h1; omega⟩
          obtain ⟨c1, hc1L, hc1P⟩ := hA1col
          obtain ⟨c2, hc2L, hc2P⟩ := hA2col
          have glue : ∀ (f1 f2 : Fin n → Fin 3),
              (∀ z ∈ A1, f1 z ∈ L z) → (∀ a ∈ A1, ∀ b ∈ A1, H'.Adj a b → f1 a ≠ f1 b) →
              (∀ z ∈ A2, f2 z ∈ L z) → (∀ a ∈ A2, ∀ b ∈ A2, H'.Adj a b → f2 a ≠ f2 b) →
              f1 u ≠ f2 w → False := by
            intro f1 f2 hf1L hf1P hf2L hf2P hneuw
            apply hnc
            refine ⟨fun z => if z ∈ A1 then f1 z else f2 z, fun z hzA => ?_, fun a ha b hb hab => ?_⟩
            · rw [← huni] at hzA
              by_cases hz1 : z ∈ A1
              · simp [hz1, hf1L z hz1]
              · have hz2 : z ∈ A2 := (Finset.mem_union.mp hzA).resolve_left hz1
                simp [hz1, hf2L z hz2]
            · rw [← huni] at ha hb
              by_cases ha1 : a ∈ A1
              · by_cases hb1 : b ∈ A1
                · simp only [if_pos ha1, if_pos hb1]
                  have hab' : H'.Adj a b := SimpleGraph.deleteEdges_adj.mpr ⟨hab, fun hm => by
                    have heq := Set.mem_singleton_iff.mp hm
                    rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
                    · exact Finset.disjoint_left.mp hdisj hb1 hwA2
                    · exact Finset.disjoint_left.mp hdisj ha1 hwA2⟩
                  exact hf1P a ha1 b hb1 hab'
                · have hb2 : b ∈ A2 := (Finset.mem_union.mp hb).resolve_left hb1
                  have heq : s(a, b) = s(u, w) := by
                    by_contra hne
                    have hab' : H'.Adj a b := SimpleGraph.deleteEdges_adj.mpr ⟨hab, fun hm => hne (Set.mem_singleton_iff.mp hm)⟩
                    have hb1' : b ∈ A1 := mem_comp_iff.mpr ⟨(comp_subset hb2), Relation.ReflTransGen.tail (mem_comp_iff.mp ha1).2 ⟨comp_subset ha1, comp_subset hb2, hab'⟩⟩
                    exact hb1 hb1'
                  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · simp only [if_pos ha1, if_neg hb1]; exact hneuw
                  · exact (Finset.disjoint_left.mp hdisj ha1 hwA2).elim
              · have ha2 : a ∈ A2 := (Finset.mem_union.mp ha).resolve_left ha1
                by_cases hb1 : b ∈ A1
                · have heq : s(a, b) = s(u, w) := by
                    by_contra hne
                    have hab' : H'.Adj a b := SimpleGraph.deleteEdges_adj.mpr ⟨hab, fun hm => hne (Set.mem_singleton_iff.mp hm)⟩
                    have ha1' : a ∈ A1 := mem_comp_iff.mpr ⟨comp_subset ha2, Relation.ReflTransGen.tail (mem_comp_iff.mp hb1).2 ⟨comp_subset hb1, comp_subset ha2, hab'.symm⟩⟩
                    exact ha1 ha1'
                  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact (ha1 huA1).elim
                  · simp only [if_neg ha1, if_pos hb1]; exact hneuw.symm
                · have hb2 : b ∈ A2 := (Finset.mem_union.mp hb).resolve_left hb1
                  simp only [if_neg ha1, if_neg hb1]
                  have hab' : H'.Adj a b := SimpleGraph.deleteEdges_adj.mpr ⟨hab, fun hm => by
                    have heq := Set.mem_singleton_iff.mp hm
                    rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
                    · exact ha1 huA1
                    · exact hb1 huA1⟩
                  exact hf2P a ha2 b hb2 hab'
          set c0 := c1 u
          let d1 : Fin n → ℕ := fun z => if z = u then d u + 1 else d z
          let d2 : Fin n → ℕ := fun z => if z = w then d w + 1 else d z
          let L1 : Fin n → Finset (Fin 3) := fun z => if z = u then (L u).erase c0 else L z
          let L2 : Fin n → Finset (Fin 3) := fun z => if z = w then (L w).erase c0 else L z
          have hnc2 : ¬ ListColorable H' A2 L2 := by
            rintro ⟨f2, hf2L, hf2P⟩
            have hfw : f2 w ∈ (L w).erase c0 := by simpa [L2] using hf2L w hwA2
            exact glue c1 f2 hc1L hc1P (fun z hz => by
              have h := hf2L z hz; by_cases hzw : z = w
              · subst hzw; simp only [L2, ite_true] at h; exact Finset.mem_of_mem_erase h
              · simp only [L2, if_neg hzw] at h; exact h) hf2P (Finset.mem_erase.mp hfw).1.symm
          have hnc1 : ¬ ListColorable H' A1 L1 := by
            rintro ⟨f1, hf1L, hf1P⟩
            have hfu : f1 u ∈ (L u).erase c0 := by simpa [L1] using hf1L u huA1
            have hne1 : f1 u ≠ c0 := (Finset.mem_erase.mp hfu).1
            by_cases hcw : c2 w = c0
            · exact glue f1 c2 (fun z hz => by
                have h := hf1L z hz; by_cases hzu : z = u
                · subst hzu; simp only [L1, ite_true] at h; exact Finset.mem_of_mem_erase h
                · simp only [L1, if_neg hzu] at h; exact h) hf1P hc2L hc2P (by rw [hcw]; exact hne1)
            · exact glue c1 c2 hc1L hc1P hc2L hc2P (fun h => hcw h.symm)
          have hA1nk4 : ¬ IsK4 H' A1 := by
            intro hk4
            have h3u : degIn H' A1 u = 3 := by
              have heq : A1.filter (fun q => H'.Adj u q) = A1.erase u := by
                ext q; simp only [Finset.mem_filter, Finset.mem_erase]
                constructor
                · rintro ⟨hq, hadj⟩; exact ⟨fun h => H'.loopless.irrefl u (h ▸ hadj), hq⟩
                · rintro ⟨hne, hq⟩; exact ⟨hq, hk4.2 u huA1 q hq hne.symm⟩
              unfold degIn; rw [heq, Finset.card_erase_of_mem huA1, hk4.1]
            have h1 := hdeg_A1 u huA1; have h2 := htight3 u huA; simp at h1; omega
          have hA2nk4 : ¬ IsK4 H' A2 := by
            intro hk4
            have h3w : degIn H' A2 w = 3 := by
              have heq : A2.filter (fun q => H'.Adj w q) = A2.erase w := by
                ext q; simp only [Finset.mem_filter, Finset.mem_erase]
                constructor
                · rintro ⟨hq, hadj⟩; exact ⟨fun h => H'.loopless.irrefl w (h ▸ hadj), hq⟩
                · rintro ⟨hne, hq⟩; exact ⟨hq, hk4.2 w hwA2 q hq hne.symm⟩
              unfold degIn; rw [heq, Finset.card_erase_of_mem hwA2, hk4.1]
            have h1 := hdeg_A2 w hwA2; have h2 := htight3 w hwA; simp at h1; omega
          have hih1 := ih H' A1 d1 L1 hA1card (comp_conn huA) hA1nk4
            (fun z hz => by have h1 := hdeg_A1 z hz; have h2 := hdeg3 z (comp_subset hz); by_cases h : z = u <;> simp [d1, h] at h1 h2 ⊢ <;> omega)
            (fun z hz => by have h1 := hL z (comp_subset hz); by_cases h : z = u
                            · subst h; simp only [d1, L1, ite_true]; have h2 := Finset.pred_card_le_card_erase (s := L z) (a := c0); omega
                            · simp only [d1, L1, if_neg h]; exact h1) hnc1
          have hih2 := ih H' A2 d2 L2 hA2card (comp_conn hwA) hA2nk4
            (fun z hz => by have h1 := hdeg_A2 z hz; have h2 := hdeg3 z (comp_subset hz); by_cases h : z = w <;> simp [d2, h] at h1 h2 ⊢ <;> omega)
            (fun z hz => by have h1 := hL z (comp_subset hz); by_cases h : z = w
                            · subst h; simp only [d2, L2, ite_true]; have h2 := Finset.pred_card_le_card_erase (s := L z) (a := c0); omega
                            · simp only [d2, L2, if_neg h]; exact h1) hnc2
          have hsum1 : A1.sum d1 = A1.sum d + 1 := by
            rw [← Finset.add_sum_erase _ d1 huA1, ← Finset.add_sum_erase _ d huA1]
            have hrest : (A1.erase u).sum d1 = (A1.erase u).sum d :=
              Finset.sum_congr rfl (fun z hz => by simp [d1, (Finset.mem_erase.mp hz).1])
            change d1 u + (A1.erase u).sum d1 = d u + (A1.erase u).sum d + 1
            rw [hrest]; simp only [d1, ite_true]; omega
          have hsum2 : A2.sum d2 = A2.sum d + 1 := by
            rw [← Finset.add_sum_erase _ d2 hwA2, ← Finset.add_sum_erase _ d hwA2]
            have hrest : (A2.erase w).sum d2 = (A2.erase w).sum d :=
              Finset.sum_congr rfl (fun z hz => by simp [d2, (Finset.mem_erase.mp hz).1])
            change d2 w + (A2.erase w).sum d2 = d w + (A2.erase w).sum d + 1
            rw [hrest]; simp only [d2, ite_true]; omega
          have hsumA : A.sum d = A1.sum d + A2.sum d := by
            rw [← huni, Finset.sum_union hdisj]
          have hcardA : A.card = A1.card + A2.card := by
            rw [← huni, Finset.card_union_of_disjoint hdisj]
          omega
        · push_neg at hbr
          by_cases h3 : ∃ v ∈ A, degIn H A v = 3
          · obtain ⟨u, huA, v, hvA, w, hwA, huw, huv, hwv, hnadj, hDconn⟩ :=
              exists_cherry hconn hdeg23 hbr h3 hnk4
            exact (hnc (colorable_of_cherry hdegL
              (fun z hz => by have := hdeg23 z hz; have := hdegL z hz; omega)
              huA hvA hwA huw huv hwv hnadj hDconn)).elim
          · push_neg at h3
            have hdeg2 : ∀ v ∈ A, degIn H A v = 2 := fun v hv => by
              have h1 := hdeg23 v hv; have h2 := h3 v hv; omega
            rcases two_regular_cycle_odd_or_colorable (L := L) hconn hdeg2
              (fun v hv => by have h1 := hdeg2 v hv; have h2 := hdegL v hv; omega) with ⟨hcard3, _⟩ | hcol
            · have hd1 : ∀ v ∈ A, d v = 1 := fun v hv => by
                have := htight3 v hv; have := hdeg2 v hv; omega
              rw [Finset.sum_congr rfl hd1, Finset.sum_const, smul_eq_mul, mul_one]
              omega
            · exact (hnc hcol).elim

private lemma bad_comp_bound {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    {A : Finset (Fin n)} {d : Fin n → ℕ} {L : Fin n → Finset (Fin 3)}
    (hconn : Conn H A) (hnk4 : ¬ IsK4 H A)
    (hdeg3 : ∀ v ∈ A, degIn H A v + d v ≤ 3)
    (hL : ∀ v ∈ A, 3 - d v ≤ (L v).card)
    (hnc : ¬ ListColorable H A L) :
    A.card + 6 ≤ 3 * A.sum d :=
  bad_comp_bound_aux A.card H A d L le_rfl hconn hnk4 hdeg3 hL hnc

end GraphHelpers

section UpperBound

private lemma upper_bound (k : ℕ) (cap : Fin k → ℕ) (colorableOnly : Bool) (s : ℕ)
    (hprice : (if colorableOnly then
        (if (Finset.univ.filter (fun i => 0 < cap i)).card ≤ 1 then 0 else 3 * (Finset.univ.sum cap - 2))
      else max 4 (3 * (Finset.univ.sum cap - 2))) ≤ s)
    (n : ℕ) (G : SimpleGraph (Fin k ⊕ Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin n, (Finset.univ.filter (fun w => G.Adj (Sum.inr v) w)).card ≤ 3)
    (hcap : ∀ i : Fin k, (Finset.univ.filter (fun v : Fin n => G.Adj (Sum.inl i) (Sum.inr v))).card ≤ cap i)
    (hcol : colorableOnly = true → ∃ x : Fin k → Fin 3,
      ∃ c : (Fin k ⊕ Fin n) → Fin 3, (∀ i, c (Sum.inl i) = x i) ∧
        ∀ u v, Sum.elim (fun _ => True) (fun w => w ∈ (Finset.univ : Finset (Fin n))) u →
               Sum.elim (fun _ => True) (fun w => w ∈ (Finset.univ : Finset (Fin n))) v →
               G.Adj u v → c u ≠ c v) :
    ∃ S : Finset (Fin n), S.card ≤ s ∧ ∀ x : Fin k → Fin 3,
      (∃ c : (Fin k ⊕ Fin n) → Fin 3, (∀ i, c (Sum.inl i) = x i) ∧
        ∀ u v, Sum.elim (fun _ => True) (fun w => w ∈ S) u →
               Sum.elim (fun _ => True) (fun w => w ∈ S) v →
               G.Adj u v → c u ≠ c v) ↔
      (∃ c : (Fin k ⊕ Fin n) → Fin 3, (∀ i, c (Sum.inl i) = x i) ∧
        ∀ u v, Sum.elim (fun _ => True) (fun w => w ∈ (Finset.univ : Finset (Fin n))) u →
               Sum.elim (fun _ => True) (fun w => w ∈ (Finset.univ : Finset (Fin n))) v →
               G.Adj u v → c u ≠ c v) := by
  classical
  let b := Finset.univ.sum cap
  let active := Finset.univ.filter (fun i : Fin k => 0 < cap i)
  by_cases htriv : colorableOnly = true ∧ active.card ≤ 1
  · obtain ⟨hct, hact1⟩ := htriv
    obtain ⟨x0, c0, hc0x, hc0p⟩ := hcol hct
    refine ⟨∅, by simp, fun x => ⟨fun ⟨cx, hcx, hcxp⟩ => ?_, fun ⟨c, hcx, hcp⟩ =>
      ⟨c, hcx, fun u v _ _ hadj => hcp u v (by cases u <;> simp) (by cases v <;> simp) hadj⟩⟩⟩
    by_cases hact0 : active = ∅
    · refine ⟨Sum.elim x (fun v => c0 (Sum.inr v)), fun i => rfl, fun u v _ _ hadj => ?_⟩
      cases u with
      | inl i =>
        cases v with
        | inl j =>
          have := hcxp (Sum.inl i) (Sum.inl j) trivial trivial hadj
          simpa [hcx] using this
        | inr v =>
          have hpos : 0 < (Finset.univ.filter (fun w : Fin n => G.Adj (Sum.inl i) (Sum.inr w))).card :=
            Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hadj⟩⟩
          have hcap_pos : 0 < cap i := lt_of_lt_of_le hpos (hcap i)
          have : i ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hcap_pos⟩
          rw [hact0] at this; exact (Finset.notMem_empty _ this).elim
      | inr u =>
        cases v with
        | inl j =>
          have hpos : 0 < (Finset.univ.filter (fun w : Fin n => G.Adj (Sum.inl j) (Sum.inr w))).card :=
            Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hadj.symm⟩⟩
          have hcap_pos : 0 < cap j := lt_of_lt_of_le hpos (hcap j)
          have : j ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcap_pos⟩
          rw [hact0] at this; exact (Finset.notMem_empty _ this).elim
        | inr v => exact hc0p (Sum.inr u) (Sum.inr v) (Finset.mem_univ u) (Finset.mem_univ v) hadj
    · obtain ⟨i0, hi0eq⟩ := Finset.card_eq_one.mp (le_antisymm hact1 (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hact0)))
      let π : Equiv.Perm (Fin 3) := Equiv.swap (c0 (Sum.inl i0)) (x i0)
      refine ⟨Sum.elim x (fun v => π (c0 (Sum.inr v))), fun i => rfl, fun u v _ _ hadj => ?_⟩
      cases u with
      | inl i =>
        cases v with
        | inl j =>
          have := hcxp (Sum.inl i) (Sum.inl j) trivial trivial hadj
          simpa [hcx] using this
        | inr v =>
          have hpos : 0 < (Finset.univ.filter (fun w : Fin n => G.Adj (Sum.inl i) (Sum.inr w))).card :=
            Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hadj⟩⟩
          have hi_act : i ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_of_lt_of_le hpos (hcap i)⟩
          rw [hi0eq, Finset.mem_singleton] at hi_act
          subst hi_act
          change x i ≠ π (c0 (Sum.inr v))
          rw [← Equiv.swap_apply_left (c0 (Sum.inl i)) (x i)]
          exact fun h => hc0p (Sum.inl i) (Sum.inr v) trivial (Finset.mem_univ v) hadj (π.injective h)
      | inr u =>
        cases v with
        | inl j =>
          have hpos : 0 < (Finset.univ.filter (fun w : Fin n => G.Adj (Sum.inl j) (Sum.inr w))).card :=
            Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hadj.symm⟩⟩
          have hj_act : j ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_of_lt_of_le hpos (hcap j)⟩
          rw [hi0eq, Finset.mem_singleton] at hj_act
          subst hj_act
          change π (c0 (Sum.inr u)) ≠ x j
          rw [← Equiv.swap_apply_left (c0 (Sum.inl j)) (x j)]
          exact fun h => hc0p (Sum.inr u) (Sum.inl j) (Finset.mem_univ u) trivial hadj (π.injective h)
        | inr v =>
          exact fun h => hc0p (Sum.inr u) (Sum.inr v) (Finset.mem_univ u) (Finset.mem_univ v) hadj (π.injective h)
  · let H : SimpleGraph (Fin n) := {
      Adj := fun u v => G.Adj (Sum.inr u) (Sum.inr v)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun u h => G.loopless.irrefl (Sum.inr u) h⟩
    }
    let dTerm : Fin n → ℕ := fun v => (Finset.univ.filter (fun i : Fin k => G.Adj (Sum.inl i) (Sum.inr v))).card
    have hdeg_split : ∀ v : Fin n, degIn H Finset.univ v + dTerm v ≤ 3 := by
      intro v
      let S1 : Finset (Fin k ⊕ Fin n) := (Finset.univ.filter (fun w : Fin n => H.Adj v w)).image Sum.inr
      let S2 : Finset (Fin k ⊕ Fin n) := (Finset.univ.filter (fun i : Fin k => G.Adj (Sum.inl i) (Sum.inr v))).image Sum.inl
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hw1
        obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hw2
        cases heq
      have hsub : S1 ∪ S2 ⊆ Finset.univ.filter (fun w => G.Adj (Sum.inr v) w) := by
        intro w hw
        rcases Finset.mem_union.mp hw with h1 | h2
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.symm⟩
      have h1 := (Finset.card_le_card hsub).trans (hdeg v)
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ Sum.inr_injective,
        Finset.card_image_of_injective _ Sum.inl_injective] at h1
      exact h1
    have hdTerm_sum : Finset.univ.sum dTerm ≤ b := by
      have hdouble : Finset.univ.sum dTerm =
          Finset.univ.sum (fun i : Fin k => (Finset.univ.filter (fun v : Fin n => G.Adj (Sum.inl i) (Sum.inr v))).card) := by
        simp only [dTerm, Finset.card_filter]
        exact Finset.sum_comm
      rw [hdouble]
      exact Finset.sum_le_sum (fun i _ => hcap i)
    let allComps : Finset (Finset (Fin n)) := Finset.univ.image (comp H Finset.univ)
    by_cases hk4 : ∃ C ∈ allComps, IsK4 H C
    · obtain ⟨C, hCmem, hCk4⟩ := hk4
      have h4_le_s : 4 ≤ s := by
        by_cases hct : colorableOnly = true
        · exfalso
          obtain ⟨x0, c0, _, hc0p⟩ := hcol hct
          have hinj : Set.InjOn (fun v : Fin n => c0 (Sum.inr v)) (C : Set (Fin n)) := by
            intro u hu v hv heq
            by_contra hne
            exact hc0p (Sum.inr u) (Sum.inr v) (Finset.mem_univ u) (Finset.mem_univ v) (hCk4.2 u hu v hv hne) heq
          have hcard := Finset.card_le_card_of_injOn (fun v : Fin n => c0 (Sum.inr v))
            (fun _ _ => Finset.mem_univ _) hinj
          simp only [hCk4.1, Finset.card_univ, Fintype.card_fin] at hcard
          omega
        · have hcf : colorableOnly = false := by cases colorableOnly <;> simp_all
          simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hprice
          exact (le_max_left 4 _).trans hprice
      refine ⟨C, by rw [hCk4.1]; exact h4_le_s, fun x => ⟨fun ⟨c, _, hcp⟩ => ?_, fun ⟨c, hcx, hcp⟩ =>
        ⟨c, hcx, fun u v _ _ hadj => hcp u v (by cases u <;> simp) (by cases v <;> simp) hadj⟩⟩⟩
      exfalso
      have hinj : Set.InjOn (fun v : Fin n => c (Sum.inr v)) (C : Set (Fin n)) := by
        intro u hu v hv heq
        by_contra hne
        exact hcp (Sum.inr u) (Sum.inr v) hu hv (hCk4.2 u hu v hv hne) heq
      have hcard := Finset.card_le_card_of_injOn (fun v : Fin n => c (Sum.inr v))
        (fun _ _ => Finset.mem_univ _) hinj
      simp only [hCk4.1, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    · push_neg at hk4
      have h3b_le_s : 3 * (b - 2) ≤ s := by
        by_cases hct : colorableOnly = true
        · have hact2 : ¬ active.card ≤ 1 := fun h => htriv ⟨hct, h⟩
          simpa [hct, hact2, b, active] using hprice
        · have hcf : colorableOnly = false := by cases colorableOnly <;> simp_all
          simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hprice
          exact (le_max_right 4 _).trans hprice
      let Lx : (Fin k → Fin 3) → Fin n → Finset (Fin 3) := fun x v =>
        Finset.univ \ (Finset.univ.filter (fun i : Fin k => G.Adj (Sum.inl i) (Sum.inr v))).image x
      have hLx_card : ∀ x v, 3 - dTerm v ≤ (Lx x v).card := by
        intro x v
        have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin 3))
          ((Finset.univ.filter (fun i : Fin k => G.Adj (Sum.inl i) (Sum.inr v))).image x)
        have h2 : ((Finset.univ : Finset (Fin 3)) ∩
            (Finset.univ.filter (fun i : Fin k => G.Adj (Sum.inl i) (Sum.inr v))).image x).card ≤ dTerm v :=
          (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_image_le
        have h3 : (Finset.univ : Finset (Fin 3)).card = 3 := by simp
        dsimp only [Lx]
        omega
      let badComps : Finset (Finset (Fin n)) :=
        allComps.filter (fun C => ∃ x : Fin k → Fin 3, ¬ ListColorable H C (Lx x))
      let S : Finset (Fin n) := badComps.biUnion id
      have hdisj_all : Set.PairwiseDisjoint (allComps : Set (Finset (Fin n))) id := by
        intro C1 hC1 C2 hC2 hne
        obtain ⟨u1, _, rfl⟩ := Finset.mem_image.mp hC1
        obtain ⟨u2, _, rfl⟩ := Finset.mem_image.mp hC2
        rw [Function.onFun, id_eq, id_eq, Finset.disjoint_left]
        intro w hw1 hw2
        exact hne (comp_eq_of_reach (Relation.ReflTransGen.trans (mem_comp_iff.mp hw1).2 (reachIn_symm (mem_comp_iff.mp hw2).2)))
      have hdisj_bad : Set.PairwiseDisjoint (badComps : Set (Finset (Fin n))) id :=
        hdisj_all.subset (Finset.filter_subset _ _)
      have hCbound : ∀ C ∈ badComps, C.card + 6 ≤ 3 * C.sum dTerm := by
        intro C hC
        have hC' := Finset.mem_filter.mp hC
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hC'.1
        obtain ⟨x, hnc⟩ := hC'.2
        exact bad_comp_bound (comp_conn (Finset.mem_univ u)) (hk4 _ hC'.1)
          (fun v _ => by have h1 := hdeg_split v; have h2 := @degIn_mono _ H _ _ _ (comp_subset (H := H) (B := Finset.univ) (u := u)) v; omega)
          (fun v _ => hLx_card x v) hnc
      have hScard : S.card ≤ 3 * (b - 2) := by
        by_cases hbe : badComps = ∅
        · simp [S, hbe]
        · have hbne : badComps.Nonempty := Finset.nonempty_iff_ne_empty.mpr hbe
          have h1 : S.card = ∑ C ∈ badComps, C.card := Finset.card_biUnion hdisj_bad
          have h2 : ∑ C ∈ badComps, (C.card + 6) ≤ ∑ C ∈ badComps, 3 * C.sum dTerm :=
            Finset.sum_le_sum hCbound
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at h2
          have h3 : (∑ C ∈ badComps, C.sum dTerm) ≤ b := by
            have hbi : (badComps.biUnion id).sum dTerm = badComps.sum (fun C => (id C).sum dTerm) :=
              Finset.sum_biUnion hdisj_bad
            have hle : (∑ C ∈ badComps, C.sum dTerm) ≤ Finset.univ.sum dTerm := by
              simpa only [id_eq] using hbi.symm.le.trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
            exact hle.trans hdTerm_sum
          have hpos : 1 ≤ badComps.card := Finset.card_pos.mpr hbne
          have h6 : 6 ≤ badComps.card * 6 := by omega
          omega
      refine ⟨S, hScard.trans h3b_le_s, fun x => ⟨fun ⟨cS, hcSx, hcSp⟩ => ?_, fun ⟨c, hcx, hcp⟩ =>
        ⟨c, hcx, fun u v _ _ hadj => hcp u v (by cases u <;> simp) (by cases v <;> simp) hadj⟩⟩⟩
      have hcomp_col : ∀ u : Fin n, ListColorable H (comp H Finset.univ u) (Lx x) := by
        intro u
        set C := comp H Finset.univ u
        have hCin : C ∈ allComps := Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩
        by_cases hCbad : C ∈ badComps
        · have hCsubS : C ⊆ S := Finset.subset_biUnion_of_mem id hCbad
          refine ⟨fun v => cS (Sum.inr v), fun v hvC => ?_, fun a ha b hb hab => ?_⟩
          · refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun him => ?_⟩
            obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp him
            have hadj : G.Adj (Sum.inl i) (Sum.inr v) := (Finset.mem_filter.mp hi).2
            have hne := hcSp (Sum.inl i) (Sum.inr v) trivial (hCsubS hvC) hadj
            rw [hcSx i] at hne
            exact hne heq
          · exact hcSp (Sum.inr a) (Sum.inr b) (hCsubS ha) (hCsubS hb) hab
        · by_contra hnc
          exact hCbad (Finset.mem_filter.mpr ⟨hCin, x, hnc⟩)
      obtain ⟨cH, hcHL, hcHP⟩ := listColorable_of_comps (B := Finset.univ) (fun u _ => hcomp_col u)
      refine ⟨Sum.elim x cH, fun i => rfl, fun u v _ _ hadj => ?_⟩
      cases u with
      | inl i =>
        cases v with
        | inl j =>
          have := hcSp (Sum.inl i) (Sum.inl j) trivial trivial hadj
          simpa [hcSx] using this
        | inr v =>
          have h1 := hcHL v (Finset.mem_univ v)
          intro heq
          exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hadj⟩, heq⟩)
      | inr u =>
        cases v with
        | inl j =>
          have h1 := hcHL u (Finset.mem_univ u)
          intro heq
          exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hadj.symm⟩, heq.symm⟩)
        | inr v => exact hcHP u (Finset.mem_univ u) v (Finset.mem_univ v) hadj

end UpperBound

section LowerBound

private lemma lower_bound_k4 (k : ℕ) (cap : Fin k → ℕ) (s : ℕ)
    (hAll : ∀ (n : ℕ) (G : SimpleGraph (Fin k ⊕ Fin n)) [DecidableRel G.Adj],
      (∀ v : Fin n, (Finset.univ.filter (fun w => G.Adj (Sum.inr v) w)).card ≤ 3) →
      (∀ i : Fin k, (Finset.univ.filter (fun v : Fin n => G.Adj (Sum.inl i) (Sum.inr v))).card ≤ cap i) →
      ∃ S : Finset (Fin n), S.card ≤ s ∧ ∀ x : Fin k → Fin 3,
        (∃ c : (Fin k ⊕ Fin n) → Fin 3, (∀ i, c (Sum.inl i) = x i) ∧
          ∀ u v, Sum.elim (fun _ => True) (fun w => w ∈ S) u →
                 Sum.elim (fun _ => True) (fun w => w ∈ S) v →
                 G.Adj u v → c u ≠ c v) ↔
        (∃ c : (Fin k ⊕ Fin n) → Fin 3, (∀ i, c (Sum.inl i) = x i) ∧
          ∀ u v, Sum.elim (fun _ => True) (fun w => w ∈ (Finset.univ : Finset (Fin n))) u →
                 Sum.elim (fun _ => True) (fun w => w ∈ (Finset.univ : Finset (Fin n))) v →
                 G.Adj u v → c u ≠ c v)) :
    4 ≤ s := by
  classical
  let G : SimpleGraph (Fin k ⊕ Fin 4) := {
    Adj := fun u v => match u, v with
      | Sum.inr a, Sum.inr b => a ≠ b
      | _, _ => False
    symm := ⟨fun u v h => by cases u <;> cases v <;> simp_all [Ne.symm]⟩
    loopless := ⟨fun u => by cases u <;> simp⟩
  }
  have hdeg : ∀ v : Fin 4, (Finset.univ.filter (fun w => G.Adj (Sum.inr v) w)).card ≤ 3 := by
    intro v
    have hsub : Finset.univ.filter (fun w => G.Adj (Sum.inr v) w) ⊆
        (Finset.univ.erase v).image Sum.inr := by
      intro w hw
      have hw' := (Finset.mem_filter.mp hw).2
      cases w with
      | inl _ => simp [G] at hw'
      | inr b =>
        simp only [G] at hw'
        exact Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hw'.symm, Finset.mem_univ b⟩, rfl⟩
    have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  have hcap : ∀ i : Fin k, (Finset.univ.filter (fun v : Fin 4 => G.Adj (Sum.inl i) (Sum.inr v))).card ≤ cap i := by
    intro i
    have : Finset.univ.filter (fun v : Fin 4 => G.Adj (Sum.inl i) (Sum.inr v)) = ∅ := by
      ext v; simp [G]
    rw [this]; simp
  obtain ⟨S, hScard, hSiff⟩ := @hAll 4 G (fun _ _ => Classical.propDecidable _)
    (fun v => by convert hdeg v)
    (fun i => by convert hcap i using 2; exact Finset.filter_congr_decidable _ _ _)
  by_contra hlt
  have hSlt : S.card < 4 := by omega
  have hne : (Finset.univ \ S).Nonempty := by
    rw [← Finset.card_pos]
    have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin 4)) S
    have h2 : (Finset.univ ∩ S).card = S.card := by simp
    have h3 : (Finset.univ : Finset (Fin 4)).card = 4 := by simp
    omega
  obtain ⟨v0, hv0⟩ := hne
  have hv0nS : v0 ∉ S := (Finset.mem_sdiff.mp hv0).2
  let x0 : Fin k → Fin 3 := fun _ => 0
  have hextS : ∃ c : (Fin k ⊕ Fin 4) → Fin 3, (∀ i, c (Sum.inl i) = x0 i) ∧
      ∀ u v, Sum.elim (fun _ => True) (fun w => w ∈ S) u →
             Sum.elim (fun _ => True) (fun w => w ∈ S) v →
             G.Adj u v → c u ≠ c v := by
    refine ⟨Sum.elim x0 (fun a : Fin 4 =>
      if h : a.val < v0.val then ⟨a.val, by omega⟩
      else if h2 : a.val > v0.val then ⟨a.val - 1, by omega⟩ else 0), fun i => rfl, fun u v hu hv hadj => ?_⟩
    cases u with
    | inl _ => cases v <;> simp [G] at hadj
    | inr a =>
      cases v with
      | inl _ => simp [G] at hadj
      | inr b =>
        simp only [G] at hadj
        have ha : a ≠ v0 := fun h => hv0nS (h ▸ hu)
        have hb : b ≠ v0 := fun h => hv0nS (h ▸ hv)
        have hav : a.val ≠ v0.val := fun h => ha (Fin.ext h)
        have hbv : b.val ≠ v0.val := fun h => hb (Fin.ext h)
        have habv : a.val ≠ b.val := fun h => hadj (Fin.ext h)
        simp only [Sum.elim_inr]
        split_ifs <;> intro heq <;> have hval := congrArg Fin.val heq <;> dsimp at hval <;> omega
  obtain ⟨c, _, hcp⟩ := (hSiff x0).mp hextS
  have hinj : Function.Injective (fun a : Fin 4 => c (Sum.inr a)) := by
    intro a b heq
    by_contra hne
    exact hcp (Sum.inr a) (Sum.inr b) (Finset.mem_univ a) (Finset.mem_univ b) hne heq
  have := Fintype.card_le_of_injective _ hinj
  simp at this

private lemma exists_slot_assign (k : ℕ) (cap : Fin k → ℕ) (hb : 1 ≤ Finset.univ.sum cap) :
    ∃ (i1 : Fin k) (slotTerm : Fin (Finset.univ.sum cap) → Fin k),
      0 < cap i1 ∧
      (∀ i : Fin k, (Finset.univ.filter (fun j => slotTerm j = i)).card = cap i) ∧
      slotTerm ⟨0, by omega⟩ = i1 ∧
      (2 ≤ (Finset.univ.filter (fun i : Fin k => 0 < cap i)).card →
        slotTerm ⟨Finset.univ.sum cap - 1, by omega⟩ ≠ i1) := by
  classical
  set b := Finset.univ.sum cap
  have hact_ne : (Finset.univ.filter (fun i : Fin k => 0 < cap i)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : ∀ i : Fin k, cap i = 0 := by
      intro i
      by_contra hne
      have : i ∈ Finset.univ.filter (fun j : Fin k => 0 < cap j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, Nat.pos_of_ne_zero hne⟩
      rw [hemp] at this; exact Finset.notMem_empty _ this
    have : b = 0 := Finset.sum_eq_zero (fun i _ => h0 i)
    omega
  obtain ⟨i1, hi1m⟩ := hact_ne
  have hi1pos : 0 < cap i1 := (Finset.mem_filter.mp hi1m).2
  let rest : List (Fin k) := (Finset.univ.erase i1).toList.flatMap (fun i => List.replicate (cap i) i)
  let L : List (Fin k) := List.replicate (cap i1) i1 ++ rest
  have hrest_len : rest.length = (Finset.univ.erase i1).sum cap := by
    simp only [rest, List.length_flatMap]
    have h1 : (Finset.univ.erase i1).toList.map (fun a => (List.replicate (cap a) a).length) =
        (Finset.univ.erase i1).toList.map cap := by
      apply List.map_congr_left
      intro i _; simp
    rw [h1]
    change ((Finset.univ.erase i1).toList.map cap).sum = ((Finset.univ.erase i1).val.map cap).sum
    rw [← Finset.coe_toList, Multiset.map_coe, Multiset.sum_coe]
  have hL_len : L.length = b := by
    simp only [L, List.length_append, List.length_replicate, hrest_len]
    exact Finset.add_sum_erase Finset.univ cap (Finset.mem_univ i1)
  have hL_count : ∀ i : Fin k, L.count i = cap i := by
    intro i
    simp only [L, rest, List.count_append, List.count_replicate]
    have hflat : ∀ (l : List (Fin k)), l.Nodup →
        (l.flatMap (fun j => List.replicate (cap j) j)).count i = if i ∈ l then cap i else 0 := by
      intro l hnd
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.flatMap_cons, List.count_append, List.count_replicate, ih hnd.2, List.mem_cons]
        by_cases hia : i = a
        · subst hia; simp [hnd.1]
        · have : (a == i) = false := beq_false_of_ne (Ne.symm hia)
          simp [hia, this]
    rw [hflat _ (Finset.nodup_toList _)]
    simp only [Finset.mem_toList, Finset.mem_erase, Finset.mem_univ, and_true]
    by_cases hii1 : i = i1
    · subst hii1; simp
    · have : (i1 == i) = false := beq_false_of_ne (Ne.symm hii1)
      simp [hii1, this]
  let slotTerm : Fin b → Fin k := fun j => L[j.val]'(by omega)
  have hcard_eq : ∀ i : Fin k, (Finset.univ.filter (fun j : Fin b => slotTerm j = i)).card = cap i := by
    intro i
    rw [← hL_count i]
    have hcount_fin : ∀ (xs : List (Fin k)) (x : Fin k),
        xs.count x = (Finset.univ.filter (fun j : Fin xs.length => xs[j.val] = x)).card := by
      intro xs x
      induction xs with
      | nil => simp
      | cons a t ih =>
        simp only [List.count_cons, ih]
        let f : Fin t.length → Fin (t.length + 1) := Fin.succ
        have heq : Finset.univ.filter (fun j : Fin (a :: t).length => (a :: t)[j.val] = x) =
            (if a = x then {0} else ∅) ∪ (Finset.univ.filter (fun j : Fin t.length => t[j.val] = x)).image Fin.succ := by
          ext j
          refine Fin.cases ?_ ?_ j
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero, List.getElem_cons_zero,
              Finset.mem_union, Finset.mem_image]
            constructor
            · intro h; left; simp [h]
            · rintro (h | ⟨j', _, h⟩)
              · split_ifs at h with hax
                · exact hax
                · exact (Finset.notMem_empty _ h).elim
              · exact (Fin.succ_ne_zero _ h).elim
          · intro j'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, List.getElem_cons_succ,
              Finset.mem_union, Finset.mem_image]
            constructor
            · intro h; right; exact ⟨j', h, rfl⟩
            · rintro (h | ⟨j'', hj'', heq⟩)
              · split_ifs at h with hax
                · exact (Fin.succ_ne_zero _ (Finset.mem_singleton.mp h)).elim
                · exact (Finset.notMem_empty _ h).elim
              · rw [← Fin.succ_inj.mp heq]; exact hj''
        have hdisj : Disjoint (if a = x then ({0} : Finset (Fin (t.length + 1))) else ∅)
            ((Finset.univ.filter (fun j : Fin t.length => t[j.val] = x)).image Fin.succ) := by
          rw [Finset.disjoint_left]
          intro j hj1 hj2
          obtain ⟨j', _, rfl⟩ := Finset.mem_image.mp hj2
          split_ifs at hj1 with hax
          · exact Fin.succ_ne_zero _ (Finset.mem_singleton.mp hj1)
          · exact Finset.notMem_empty _ hj1
        rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (Fin.succ_injective _)]
        by_cases hax : a = x
        · subst hax; simp [Nat.add_comm]
        · have : (a == x) = false := beq_false_of_ne hax
          simp [hax, this]
    rw [hcount_fin L i]
    apply Finset.card_bij (fun j _ => ⟨j.val, by omega⟩)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, slotTerm] at hj ⊢
      exact hj
    · intro j1 _ j2 _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, slotTerm] at hj ⊢
      exact ⟨⟨j.val, by omega⟩, hj, rfl⟩
  have hfirst : slotTerm ⟨0, by omega⟩ = i1 := by
    simp only [slotTerm, L]
    rw [List.getElem_append_left (by simp [hi1pos]), List.getElem_replicate]
  have hlast : 2 ≤ (Finset.univ.filter (fun i : Fin k => 0 < cap i)).card →
      slotTerm ⟨b - 1, by omega⟩ ≠ i1 := by
    intro hact2
    obtain ⟨i2, hi2m, hi2ne⟩ := Finset.exists_mem_ne (by omega : 1 < (Finset.univ.filter (fun i : Fin k => 0 < cap i)).card) i1
    have hi2pos : 0 < cap i2 := (Finset.mem_filter.mp hi2m).2
    have hrest_pos : 0 < rest.length := by
      rw [hrest_len]
      have h1 : cap i2 ≤ (Finset.univ.erase i1).sum cap :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hi2ne, Finset.mem_univ i2⟩)
      omega
    have hmem_rest : slotTerm ⟨b - 1, by omega⟩ ∈ rest := by
      simp only [slotTerm, L]
      have hblen : cap i1 + rest.length = b := by
        have h1 := hL_len
        simp only [L, List.length_append, List.length_replicate] at h1
        exact h1
      have hge : (List.replicate (cap i1) i1).length ≤ b - 1 := by
        simp only [List.length_replicate]; omega
      rw [List.getElem_append_right hge]
      exact List.getElem_mem _
    intro heq
    rw [heq] at hmem_rest
    simp only [rest, List.mem_flatMap, Finset.mem_toList, Finset.mem_erase, List.mem_replicate] at hmem_rest
    obtain ⟨j, ⟨hjne, _⟩, _, rfl⟩ := hmem_rest
    exact hjne rfl
  exact ⟨i1, slotTerm, hi1pos, hcard_eq, hfirst, hlast⟩

private lemma fin3_third_zero {a0 a1 a2 : Fin 3}
    (h0 : a0 ≠ 0) (h1 : a1 ≠ 0) (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    a2 = 0 := by
  fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;> simp_all

private lemma lower_bound_chain (k : ℕ) (cap : Fin k → ℕ) (colorableOnly : Bool) (s : ℕ)
    (hb3 : 3 ≤ Finset.univ.sum cap)
    (hact : colorableOnly = true → 2 ≤ (Finset.univ.filter (fun i : Fin k => 0 < cap i)).card)
    (hAll : ∀ (n : ℕ) (G : SimpleGraph (Fin k ⊕ Fin n)) [DecidableRel G.Adj],
      (∀ v : Fin n, (Finset.univ.filter (fun w => G.Adj (Sum.inr v) w)).card ≤ 3) →
      (∀ i : Fin k, (Finset.univ.filter (fun v : Fin n => G.Adj (Sum.inl i) (Sum.inr v))).card ≤ cap i) →
      (colorableOnly = true → ∃ x : Fin k → Fin 3,
        ∃ c : (Fin k ⊕ Fin n) → Fin 3, (∀ i, c (Sum.inl i) = x i) ∧
          ∀ u v, Sum.elim (fun _ => True) (fun w => w ∈ (Finset.univ : Finset (Fin n))) u →
                 Sum.elim (fun _ => True) (fun w => w ∈ (Finset.univ : Finset (Fin n))) v →
                 G.Adj u v → c u ≠ c v) →
      ∃ S : Finset (Fin n), S.card ≤ s ∧ ∀ x : Fin k → Fin 3,
        (∃ c : (Fin k ⊕ Fin n) → Fin 3, (∀ i, c (Sum.inl i) = x i) ∧
          ∀ u v, Sum.elim (fun _ => True) (fun w => w ∈ S) u →
                 Sum.elim (fun _ => True) (fun w => w ∈ S) v →
                 G.Adj u v → c u ≠ c v) ↔
        (∃ c : (Fin k ⊕ Fin n) → Fin 3, (∀ i, c (Sum.inl i) = x i) ∧
          ∀ u v, Sum.elim (fun _ => True) (fun w => w ∈ (Finset.univ : Finset (Fin n))) u →
                 Sum.elim (fun _ => True) (fun w => w ∈ (Finset.univ : Finset (Fin n))) v →
                 G.Adj u v → c u ≠ c v)) :
    3 * (Finset.univ.sum cap - 2) ≤ s := by
  classical
  set b := Finset.univ.sum cap
  set m := b - 2
  have hm1 : 1 ≤ m := by omega
  have hbm : b = m + 2 := by omega
  obtain ⟨i1, slotTerm, _, hstCard, hst0, hstLast⟩ := exists_slot_assign k cap (by omega)
  let mkV : (t : ℕ) → t < m → (r : ℕ) → r < 3 → Fin (3 * m) := fun t ht r hr => ⟨3 * t + r, by omega⟩
  let slot : Fin b → Fin (3 * m) := fun j =>
    if h0 : j.val = 0 then mkV 0 (by omega) 0 (by omega)
    else if h1 : j.val ≤ m then mkV (j.val - 1) (by omega) 1 (by omega)
    else mkV (m - 1) (by omega) 2 (by omega)
  have hslot_inj : Function.Injective slot := by
    intro j1 j2 heq
    have hval := congrArg Fin.val heq
    have hj1lt := j1.isLt
    have hj2lt := j2.isLt
    simp only [slot, mkV] at hval
    split_ifs at hval <;> dsimp only at hval <;> apply Fin.ext <;> omega
  let G : SimpleGraph (Fin k ⊕ Fin (3 * m)) := {
    Adj := fun u v => match u, v with
      | Sum.inl i, Sum.inr w => ∃ j : Fin b, slot j = w ∧ slotTerm j = i
      | Sum.inr w, Sum.inl i => ∃ j : Fin b, slot j = w ∧ slotTerm j = i
      | Sum.inr a, Sum.inr c =>
          (a.val / 3 = c.val / 3 ∧ a.val % 3 ≠ c.val % 3) ∨
          (a.val % 3 = 2 ∧ c.val % 3 = 0 ∧ a.val / 3 + 1 = c.val / 3) ∨
          (c.val % 3 = 2 ∧ a.val % 3 = 0 ∧ c.val / 3 + 1 = a.val / 3)
      | Sum.inl _, Sum.inl _ => False
    symm := ⟨fun u v h => by
      cases u <;> cases v
      · exact h
      · exact h
      · exact h
      · simp only at h ⊢; rcases h with ⟨h1, h2⟩ | h | h
        · exact Or.inl ⟨h1.symm, h2.symm⟩
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)⟩
    loopless := ⟨fun u h => by
      cases u
      · exact h
      · simp only at h; rcases h with ⟨_, h2⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega⟩
  }
  have hdeg : ∀ v : Fin (3 * m), (Finset.univ.filter (fun w => G.Adj (Sum.inr v) w)).card ≤ 3 := by
    intro v
    set t := v.val / 3
    set r := v.val % 3
    have ht : t < m := by omega
    have hv_eq : v.val = 3 * t + r := by omega
    have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr3 with hr0 | hr1 | hr2
    · let extra : Fin k ⊕ Fin (3 * m) :=
        if ht0 : t = 0 then Sum.inl (slotTerm ⟨0, by omega⟩)
        else Sum.inr (mkV (t - 1) (by omega) 2 (by omega))
      let S3 : Finset (Fin k ⊕ Fin (3 * m)) := {Sum.inr (mkV t ht 1 (by omega)), Sum.inr (mkV t ht 2 (by omega)), extra}
      have hsub : Finset.univ.filter (fun w => G.Adj (Sum.inr v) w) ⊆ S3 := by
        intro w hw
        have hadj := (Finset.mem_filter.mp hw).2
        cases w with
        | inl i =>
          obtain ⟨j, hjv, hji⟩ := hadj
          have hval := congrArg Fin.val hjv
          have hjlt := j.isLt
          simp only [slot, mkV] at hval
          have hj0 : j.val = 0 ∧ t = 0 := by split_ifs at hval <;> dsimp only at hval <;> omega
          have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0.1
          rw [hj_eq] at hji
          simp only [S3, extra, dif_pos hj0.2, Finset.mem_insert, Finset.mem_singleton]
          exact Or.inr (Or.inr (congrArg Sum.inl hji.symm))
        | inr c =>
          simp only [G] at hadj
          simp only [S3, Finset.mem_insert, Finset.mem_singleton]
          rcases hadj with ⟨h1, h2⟩ | ⟨h1, _, _⟩ | ⟨h1, _, h3⟩
          · have hcr : c.val % 3 = 1 ∨ c.val % 3 = 2 := by omega
            rcases hcr with hc1 | hc2
            · exact Or.inl (congrArg Sum.inr (Fin.ext (by dsimp [mkV]; omega)))
            · exact Or.inr (Or.inl (congrArg Sum.inr (Fin.ext (by dsimp [mkV]; omega))))
          · omega
          · have htne : t ≠ 0 := by omega
            exact Or.inr (Or.inr (by simp only [extra, dif_neg htne]; exact congrArg Sum.inr (Fin.ext (by dsimp [mkV]; omega))))
      exact (Finset.card_le_card hsub).trans Finset.card_le_three
    · let S3 : Finset (Fin k ⊕ Fin (3 * m)) :=
        {Sum.inr (mkV t ht 0 (by omega)), Sum.inr (mkV t ht 2 (by omega)), Sum.inl (slotTerm ⟨t + 1, by omega⟩)}
      have hsub : Finset.univ.filter (fun w => G.Adj (Sum.inr v) w) ⊆ S3 := by
        intro w hw
        have hadj := (Finset.mem_filter.mp hw).2
        cases w with
        | inl i =>
          obtain ⟨j, hjv, hji⟩ := hadj
          have hval := congrArg Fin.val hjv
          have hjlt := j.isLt
          simp only [slot, mkV] at hval
          have hj_val : j.val = t + 1 := by split_ifs at hval <;> dsimp only at hval <;> omega
          have hj_eq : j = ⟨t + 1, by omega⟩ := Fin.ext hj_val
          rw [hj_eq] at hji
          simp only [S3, Finset.mem_insert, Finset.mem_singleton]
          exact Or.inr (Or.inr (congrArg Sum.inl hji.symm))
        | inr c =>
          simp only [G] at hadj
          simp only [S3, Finset.mem_insert, Finset.mem_singleton]
          rcases hadj with ⟨h1, h2⟩ | ⟨h1, _, _⟩ | ⟨_, h2, _⟩
          · have hcr : c.val % 3 = 0 ∨ c.val % 3 = 2 := by omega
            rcases hcr with hc0 | hc2
            · exact Or.inl (congrArg Sum.inr (Fin.ext (by dsimp [mkV]; omega)))
            · exact Or.inr (Or.inl (congrArg Sum.inr (Fin.ext (by dsimp [mkV]; omega))))
          · omega
          · omega
      exact (Finset.card_le_card hsub).trans Finset.card_le_three
    · let extra : Fin k ⊕ Fin (3 * m) :=
        if htm : t = m - 1 then Sum.inl (slotTerm ⟨m + 1, by omega⟩)
        else Sum.inr (mkV (t + 1) (by omega) 0 (by omega))
      let S3 : Finset (Fin k ⊕ Fin (3 * m)) := {Sum.inr (mkV t ht 0 (by omega)), Sum.inr (mkV t ht 1 (by omega)), extra}
      have hsub : Finset.univ.filter (fun w => G.Adj (Sum.inr v) w) ⊆ S3 := by
        intro w hw
        have hadj := (Finset.mem_filter.mp hw).2
        cases w with
        | inl i =>
          obtain ⟨j, hjv, hji⟩ := hadj
          have hval := congrArg Fin.val hjv
          have hjlt := j.isLt
          simp only [slot, mkV] at hval
          have hjm : j.val = m + 1 ∧ t = m - 1 := by split_ifs at hval <;> dsimp only at hval <;> omega
          have hj_eq : j = ⟨m + 1, by omega⟩ := Fin.ext hjm.1
          rw [hj_eq] at hji
          simp only [S3, extra, dif_pos hjm.2, Finset.mem_insert, Finset.mem_singleton]
          exact Or.inr (Or.inr (congrArg Sum.inl hji.symm))
        | inr c =>
          simp only [G] at hadj
          simp only [S3, Finset.mem_insert, Finset.mem_singleton]
          rcases hadj with ⟨h1, h2⟩ | ⟨_, h2, h3⟩ | ⟨_, h2, _⟩
          · have hcr : c.val % 3 = 0 ∨ c.val % 3 = 1 := by omega
            rcases hcr with hc0 | hc1
            · exact Or.inl (congrArg Sum.inr (Fin.ext (by dsimp [mkV]; omega)))
            · exact Or.inr (Or.inl (congrArg Sum.inr (Fin.ext (by dsimp [mkV]; omega))))
          · have htne : t ≠ m - 1 := by omega
            exact Or.inr (Or.inr (by simp only [extra, dif_neg htne]; exact congrArg Sum.inr (Fin.ext (by dsimp [mkV]; omega))))
          · omega
      exact (Finset.card_le_card hsub).trans Finset.card_le_three
  have hcap : ∀ i : Fin k, (Finset.univ.filter (fun v : Fin (3 * m) => G.Adj (Sum.inl i) (Sum.inr v))).card ≤ cap i := by
    intro i
    have hsub : Finset.univ.filter (fun v : Fin (3 * m) => G.Adj (Sum.inl i) (Sum.inr v)) ⊆
        (Finset.univ.filter (fun j : Fin b => slotTerm j = i)).image slot := by
      intro v hv
      obtain ⟨j, rfl, hji⟩ := (Finset.mem_filter.mp hv).2
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji⟩, rfl⟩
    exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans (by rw [hstCard i])
  have hcol : colorableOnly = true → ∃ x : Fin k → Fin 3,
      ∃ c : (Fin k ⊕ Fin (3 * m)) → Fin 3, (∀ i, c (Sum.inl i) = x i) ∧
        ∀ u v, Sum.elim (fun _ => True) (fun w => w ∈ (Finset.univ : Finset (Fin (3 * m)))) u →
               Sum.elim (fun _ => True) (fun w => w ∈ (Finset.univ : Finset (Fin (3 * m)))) v →
               G.Adj u v → c u ≠ c v := by
    intro hct
    have hlast_ne : slotTerm ⟨b - 1, by omega⟩ ≠ i1 := hstLast (hact hct)
    let xm : Fin k → Fin 3 := fun i => if i = i1 then 0 else 1
    let cm : (Fin k ⊕ Fin (3 * m)) → Fin 3 := Sum.elim xm (fun v =>
      if v.val % 3 = 0 then 1 else if v.val % 3 = 1 then 2 else 0)
    refine ⟨xm, cm, fun i => rfl, fun u v _ _ hadj => ?_⟩
    have hcross : ∀ (i : Fin k) (w : Fin (3 * m)), (∃ j : Fin b, slot j = w ∧ slotTerm j = i) →
        xm i ≠ (if w.val % 3 = 0 then (1 : Fin 3) else if w.val % 3 = 1 then 2 else 0) := by
      intro i w ⟨j, hjw, hji⟩
      subst hji
      have hval := congrArg Fin.val hjw
      simp only [slot, mkV] at hval
      by_cases hj0 : j.val = 0
      · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
        rw [hj_eq, hst0]
        simp only [xm, ite_true]
        have hw0 : w.val % 3 = 0 := by simp only [dif_pos hj0] at hval; omega
        rw [if_pos hw0]; decide
      · by_cases hj1 : j.val ≤ m
        · have hw1 : w.val % 3 = 1 := by simp only [dif_neg hj0, dif_pos hj1] at hval; omega
          rw [if_neg (by omega), if_pos hw1]
          simp only [xm]; split_ifs <;> decide
        · have hjlt := j.isLt
          have hj_eq : j = ⟨b - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hj_eq]
          have hw2 : w.val % 3 = 2 := by simp only [dif_neg hj0, dif_neg hj1] at hval; omega
          rw [if_neg (by omega), if_neg (by omega)]
          simp only [xm, if_neg hlast_ne]; decide
    cases u with
    | inl i =>
      cases v with
      | inl _ => exact hadj.elim
      | inr w => exact hcross i w hadj
    | inr w =>
      cases v with
      | inl i => exact (hcross i w hadj).symm
      | inr c =>
        simp only [G] at hadj
        simp only [cm, Sum.elim_inr]
        rcases hadj with ⟨_, h2⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
        · have ha : w.val % 3 = 0 ∨ w.val % 3 = 1 ∨ w.val % 3 = 2 := by omega
          have hc : c.val % 3 = 0 ∨ c.val % 3 = 1 ∨ c.val % 3 = 2 := by omega
          rcases ha with ha | ha | ha <;> rcases hc with hc | hc | hc <;> simp [ha, hc] at h2 ⊢
        · simp [h1, h2]
        · simp [h1, h2]
  obtain ⟨S, hScard, hSiff⟩ := @hAll (3 * m) G (fun _ _ => Classical.propDecidable _)
    (fun v => by convert hdeg v)
    (fun i => by convert hcap i using 2; exact Finset.filter_congr_decidable _ _ _) hcol
  by_contra hlt
  have hSlt : S.card < 3 * m := by omega
  have hne : (Finset.univ \ S).Nonempty := by
    rw [← Finset.card_pos]
    have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin (3 * m))) S
    have h2 : (Finset.univ ∩ S).card = S.card := by simp
    have h3 : (Finset.univ : Finset (Fin (3 * m))).card = 3 * m := by simp
    omega
  obtain ⟨v0, hv0⟩ := hne
  have hv0nS : v0 ∉ S := (Finset.mem_sdiff.mp hv0).2
  let x0 : Fin k → Fin 3 := fun _ => 0
  have hextS : ∃ c : (Fin k ⊕ Fin (3 * m)) → Fin 3, (∀ i, c (Sum.inl i) = x0 i) ∧
      ∀ u v, Sum.elim (fun _ => True) (fun w => w ∈ S) u →
             Sum.elim (fun _ => True) (fun w => w ∈ S) v →
             G.Adj u v → c u ≠ c v := by
    set t0 := v0.val / 3
    set r0 := v0.val % 3
    let colV : Fin (3 * m) → Fin 3 := fun v =>
      if v.val / 3 < t0 then (if v.val % 3 = 0 then 1 else if v.val % 3 = 1 then 2 else 0)
      else if t0 < v.val / 3 then (if v.val % 3 = 0 then 0 else if v.val % 3 = 1 then 1 else 2)
      else if r0 = 0 then (if v.val % 3 = 0 then 0 else if v.val % 3 = 1 then 1 else 2)
      else if r0 = 1 then (if v.val % 3 = 0 then 1 else if v.val % 3 = 1 then 0 else 2)
      else (if v.val % 3 = 0 then 1 else if v.val % 3 = 1 then 2 else 0)
    have hcross : ∀ (w : Fin (3 * m)), w ≠ v0 → (∃ j : Fin b, slot j = w) → colV w ≠ 0 := by
      intro w hne ⟨j, hjw⟩
      have hval := congrArg Fin.val hjw
      simp only [slot, mkV] at hval
      have hw_ne : w.val / 3 ≠ t0 ∨ w.val % 3 ≠ r0 := by
        by_contra hboth
        push_neg at hboth
        exact hne (Fin.ext (by omega))
      by_cases hj0 : j.val = 0
      · have hw0 : w.val / 3 = 0 ∧ w.val % 3 = 0 := by simp only [dif_pos hj0] at hval; omega
        simp only [colV, hw0.1, hw0.2]
        by_cases ht0 : 0 < t0
        · simp [ht0]
        · have ht0z : t0 = 0 := by omega
          have hr0ne : r0 ≠ 0 := by omega
          have hr012 : r0 = 1 ∨ r0 = 2 := by omega
          rcases hr012 with hr | hr <;> simp [ht0z, hr]
      · by_cases hj1 : j.val ≤ m
        · have hw1 : w.val % 3 = 1 := by simp only [dif_neg hj0, dif_pos hj1] at hval; omega
          simp only [colV, hw1]
          by_cases hlt1 : w.val / 3 < t0
          · simp [hlt1]
          · by_cases hgt1 : t0 < w.val / 3
            · simp [hlt1, hgt1]
            · have heqt : w.val / 3 = t0 := by omega
              have hr0ne : r0 ≠ 1 := by omega
              have hr002 : r0 = 0 ∨ r0 = 2 := by omega
              rcases hr002 with hr | hr <;> simp [heqt, hr]
        · have hw2 : w.val / 3 = m - 1 ∧ w.val % 3 = 2 := by simp only [dif_neg hj0, dif_neg hj1] at hval; omega
          simp only [colV, hw2.1, hw2.2]
          have hnotlt : ¬ m - 1 < t0 := by omega
          by_cases hgt2 : t0 < m - 1
          · simp [hnotlt, hgt2]
          · have heqt : t0 = m - 1 := by omega
            have hr0ne : r0 ≠ 2 := by omega
            have hr001 : r0 = 0 ∨ r0 = 1 := by omega
            rcases hr001 with hr | hr <;> simp [heqt, hr]
    refine ⟨Sum.elim x0 colV, fun i => rfl, fun u v hu hv hadj => ?_⟩
    cases u with
    | inl i =>
      cases v with
      | inl _ => exact hadj.elim
      | inr w =>
        obtain ⟨j, hjw, _⟩ := hadj
        exact (hcross w (fun h => hv0nS (h ▸ hv)) ⟨j, hjw⟩).symm
    | inr w =>
      cases v with
      | inl i =>
        obtain ⟨j, hjw, _⟩ := hadj
        exact hcross w (fun h => hv0nS (h ▸ hu)) ⟨j, hjw⟩
      | inr c =>
        simp only [G] at hadj
        simp only [Sum.elim_inr]
        have hwne : w ≠ v0 := fun h => hv0nS (h ▸ hu)
        have hcne : c ≠ v0 := fun h => hv0nS (h ▸ hv)
        have hwr : w.val % 3 = 0 ∨ w.val % 3 = 1 ∨ w.val % 3 = 2 := by omega
        have hcr : c.val % 3 = 0 ∨ c.val % 3 = 1 ∨ c.val % 3 = 2 := by omega
        have hr0c : r0 = 0 ∨ r0 = 1 ∨ r0 = 2 := by omega
        rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · by_cases hlt1 : w.val / 3 < t0
          · have hlt2 : c.val / 3 < t0 := by omega
            simp only [colV, if_pos hlt1, if_pos hlt2]
            rcases hwr with hw | hw | hw <;> rcases hcr with hc | hc | hc <;> simp [hw, hc] at h2 ⊢
          · by_cases hgt1 : t0 < w.val / 3
            · have hgt2 : t0 < c.val / 3 := by omega
              have hnl2 : ¬ c.val / 3 < t0 := by omega
              simp only [colV, if_neg hlt1, if_pos hgt1, if_neg hnl2, if_pos hgt2]
              rcases hwr with hw | hw | hw <;> rcases hcr with hc | hc | hc <;> simp [hw, hc] at h2 ⊢
            · have heq1 : w.val / 3 = t0 := by omega
              have heq2 : c.val / 3 = t0 := by omega
              have hwrne : w.val % 3 ≠ r0 := fun h => hwne (Fin.ext (by omega))
              have hcrne : c.val % 3 ≠ r0 := fun h => hcne (Fin.ext (by omega))
              simp only [colV, heq1, heq2, lt_irrefl, ↓reduceIte]
              rcases hr0c with hr | hr | hr <;> rcases hwr with hw | hw | hw <;> rcases hcr with hc | hc | hc <;>
                simp [hr, hw, hc] at h2 hwrne hcrne ⊢
        · have hne_t : w.val / 3 < t0 ∨ w.val / 3 = t0 ∨ t0 < w.val / 3 := by omega
          rcases hne_t with hlt1 | heq1 | hgt1
          · by_cases hlt2 : c.val / 3 < t0
            · simp [colV, hlt1, hlt2, h1, h2]
            · have heq2 : c.val / 3 = t0 := by omega
              have hcrne : r0 ≠ 0 := fun h => hcne (Fin.ext (by omega))
              rcases hr0c with hr | hr | hr <;> simp [colV, hlt1, heq2, h1, h2, hr] at hcrne ⊢
          · have hgt2 : t0 < c.val / 3 := by omega
            have hnl2 : ¬ c.val / 3 < t0 := by omega
            have hwrne : r0 ≠ 2 := fun h => hwne (Fin.ext (by omega))
            rcases hr0c with hr | hr | hr <;> simp [colV, heq1, hgt2, hnl2, h1, h2, hr] at hwrne ⊢
          · have hgt2 : t0 < c.val / 3 := by omega
            have hnl1 : ¬ w.val / 3 < t0 := by omega
            have hnl2 : ¬ c.val / 3 < t0 := by omega
            simp [colV, hnl1, hgt1, hnl2, hgt2, h1, h2]
        · have hne_t : c.val / 3 < t0 ∨ c.val / 3 = t0 ∨ t0 < c.val / 3 := by omega
          rcases hne_t with hlt1 | heq1 | hgt1
          · by_cases hlt2 : w.val / 3 < t0
            · simp [colV, hlt1, hlt2, h1, h2]
            · have heq2 : w.val / 3 = t0 := by omega
              have hwrne : r0 ≠ 0 := fun h => hwne (Fin.ext (by omega))
              rcases hr0c with hr | hr | hr <;> simp [colV, hlt1, heq2, h1, h2, hr] at hwrne ⊢
          · have hgt2 : t0 < w.val / 3 := by omega
            have hnl2 : ¬ w.val / 3 < t0 := by omega
            have hcrne : r0 ≠ 2 := fun h => hcne (Fin.ext (by omega))
            rcases hr0c with hr | hr | hr <;> simp [colV, heq1, hgt2, hnl2, h1, h2, hr] at hcrne ⊢
          · have hgt2 : t0 < w.val / 3 := by omega
            have hnl1 : ¬ c.val / 3 < t0 := by omega
            have hnl2 : ¬ w.val / 3 < t0 := by omega
            simp [colV, hnl1, hgt1, hnl2, hgt2, h1, h2]
  obtain ⟨c, hcx, hcp⟩ := (hSiff x0).mp hextS
  have hforce : ∀ (t : ℕ) (ht : t < m), c (Sum.inr (mkV t ht 2 (by omega))) = 0 := by
    intro t
    induction t with
    | zero =>
      intro ht
      have h0ne : c (Sum.inr (mkV 0 ht 0 (by omega))) ≠ 0 := by
        have hadj : G.Adj (Sum.inl (slotTerm ⟨0, by omega⟩)) (Sum.inr (mkV 0 ht 0 (by omega))) :=
          ⟨⟨0, by omega⟩, by simp [slot], rfl⟩
        have h := hcp (Sum.inl (slotTerm ⟨0, by omega⟩)) (Sum.inr (mkV 0 ht 0 (by omega))) trivial (Finset.mem_univ _) hadj
        rw [hcx] at h; exact h.symm
      have h1ne : c (Sum.inr (mkV 0 ht 1 (by omega))) ≠ 0 := by
        have hadj : G.Adj (Sum.inl (slotTerm ⟨1, by omega⟩)) (Sum.inr (mkV 0 ht 1 (by omega))) :=
          ⟨⟨1, by omega⟩, by simp [slot, hm1], rfl⟩
        have h := hcp (Sum.inl (slotTerm ⟨1, by omega⟩)) (Sum.inr (mkV 0 ht 1 (by omega))) trivial (Finset.mem_univ _) hadj
        rw [hcx] at h; exact h.symm
      have h01 : c (Sum.inr (mkV 0 ht 0 (by omega))) ≠ c (Sum.inr (mkV 0 ht 1 (by omega))) :=
        hcp (Sum.inr (mkV 0 ht 0 (by omega))) (Sum.inr (mkV 0 ht 1 (by omega))) (Finset.mem_univ _) (Finset.mem_univ _)
          (Or.inl ⟨by dsimp [mkV], by dsimp [mkV]; omega⟩)
      have h02 : c (Sum.inr (mkV 0 ht 0 (by omega))) ≠ c (Sum.inr (mkV 0 ht 2 (by omega))) :=
        hcp (Sum.inr (mkV 0 ht 0 (by omega))) (Sum.inr (mkV 0 ht 2 (by omega))) (Finset.mem_univ _) (Finset.mem_univ _)
          (Or.inl ⟨by dsimp [mkV], by dsimp [mkV]; omega⟩)
      have h12 : c (Sum.inr (mkV 0 ht 1 (by omega))) ≠ c (Sum.inr (mkV 0 ht 2 (by omega))) :=
        hcp (Sum.inr (mkV 0 ht 1 (by omega))) (Sum.inr (mkV 0 ht 2 (by omega))) (Finset.mem_univ _) (Finset.mem_univ _)
          (Or.inl ⟨by dsimp [mkV], by dsimp [mkV]; omega⟩)
      exact fin3_third_zero h0ne h1ne h01 h02 h12
    | succ t ih =>
      intro ht
      have hprev : c (Sum.inr (mkV t (by omega) 2 (by omega))) = 0 := ih (by omega)
      have h0ne : c (Sum.inr (mkV (t + 1) ht 0 (by omega))) ≠ 0 := by
        have hadj : G.Adj (Sum.inr (mkV t (by omega) 2 (by omega))) (Sum.inr (mkV (t + 1) ht 0 (by omega))) :=
          Or.inr (Or.inl ⟨by dsimp [mkV]; omega, by dsimp [mkV]; omega, by dsimp [mkV]; omega⟩)
        have h := hcp (Sum.inr (mkV t (by omega) 2 (by omega))) (Sum.inr (mkV (t + 1) ht 0 (by omega))) (Finset.mem_univ _) (Finset.mem_univ _) hadj
        rw [hprev] at h; exact h.symm
      have h1ne : c (Sum.inr (mkV (t + 1) ht 1 (by omega))) ≠ 0 := by
        have hadj : G.Adj (Sum.inl (slotTerm ⟨t + 2, by omega⟩)) (Sum.inr (mkV (t + 1) ht 1 (by omega))) :=
          ⟨⟨t + 2, by omega⟩, by simp only [slot, show t + 2 ≠ 0 by omega, ↓reduceDIte, show t + 2 ≤ m by omega]; rfl, rfl⟩
        have h := hcp (Sum.inl (slotTerm ⟨t + 2, by omega⟩)) (Sum.inr (mkV (t + 1) ht 1 (by omega))) trivial (Finset.mem_univ _) hadj
        rw [hcx] at h; exact h.symm
      have h01 : c (Sum.inr (mkV (t + 1) ht 0 (by omega))) ≠ c (Sum.inr (mkV (t + 1) ht 1 (by omega))) :=
        hcp (Sum.inr (mkV (t + 1) ht 0 (by omega))) (Sum.inr (mkV (t + 1) ht 1 (by omega))) (Finset.mem_univ _) (Finset.mem_univ _)
          (Or.inl ⟨by dsimp [mkV]; omega, by dsimp [mkV]; omega⟩)
      have h02 : c (Sum.inr (mkV (t + 1) ht 0 (by omega))) ≠ c (Sum.inr (mkV (t + 1) ht 2 (by omega))) :=
        hcp (Sum.inr (mkV (t + 1) ht 0 (by omega))) (Sum.inr (mkV (t + 1) ht 2 (by omega))) (Finset.mem_univ _) (Finset.mem_univ _)
          (Or.inl ⟨by dsimp [mkV]; omega, by dsimp [mkV]; omega⟩)
      have h12 : c (Sum.inr (mkV (t + 1) ht 1 (by omega))) ≠ c (Sum.inr (mkV (t + 1) ht 2 (by omega))) :=
        hcp (Sum.inr (mkV (t + 1) ht 1 (by omega))) (Sum.inr (mkV (t + 1) ht 2 (by omega))) (Finset.mem_univ _) (Finset.mem_univ _)
          (Or.inl ⟨by dsimp [mkV]; omega, by dsimp [mkV]; omega⟩)
      exact fin3_third_zero h0ne h1ne h01 h02 h12
  have hlast0 : c (Sum.inr (mkV (m - 1) (by omega) 2 (by omega))) = 0 := hforce (m - 1) (by omega)
  have hlast_ne0 : c (Sum.inr (mkV (m - 1) (by omega) 2 (by omega))) ≠ 0 := by
    have hadj : G.Adj (Sum.inl (slotTerm ⟨m + 1, by omega⟩)) (Sum.inr (mkV (m - 1) (by omega) 2 (by omega))) :=
      ⟨⟨m + 1, by omega⟩, by simp only [slot, show m + 1 ≠ 0 by omega, ↓reduceDIte, show ¬ m + 1 ≤ m by omega], rfl⟩
    have h := hcp (Sum.inl (slotTerm ⟨m + 1, by omega⟩)) (Sum.inr (mkV (m - 1) (by omega) 2 (by omega))) trivial (Finset.mem_univ _) hadj
    rw [hcx] at h; exact h.symm
  exact hlast_ne0 hlast0

end LowerBound

private theorem main_proof :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ (k : Nat) (cap : Fin k → Nat) (colorableOnly : Bool) (s : Nat),
      let b := Finset.univ.sum cap
      let active := Finset.univ.filter (fun i => 0 < cap i)
      let price := if colorableOnly then
          (if active.card ≤ 1 then 0 else 3 * (b - 2))
        else max 4 (3 * (b - 2))
      (∀ (n : Nat) (G : SimpleGraph (Fin k ⊕ Fin n)),
        (∀ v : Fin n, (Finset.univ.filter (fun w => G.Adj (Sum.inr v) w)).card ≤ 3) →
        (∀ i : Fin k, (Finset.univ.filter (fun v : Fin n => G.Adj (Sum.inl i) (Sum.inr v))).card ≤ cap i) →
        let ext := fun (S : Finset (Fin n)) (x : Fin k → Fin 3) =>
          let keep : (Fin k ⊕ Fin n) → Prop := Sum.elim (fun _ => True) (fun v => v ∈ S)
          ∃ c : (Fin k ⊕ Fin n) → Fin 3, (∀ i, c (Sum.inl i) = x i) ∧
            ∀ u v, keep u → keep v → G.Adj u v → c u ≠ c v
        (colorableOnly = true → ∃ x, ext Finset.univ x) →
        ∃ S : Finset (Fin n), S.card ≤ s ∧ ∀ x, ext S x ↔ ext Finset.univ x) ↔
      price ≤ s := by
  dsimp only
  intro k cap colorableOnly s
  have hact_eq :
      @Finset.filter (Fin k) (fun i => 0 < cap i) (fun i => Classical.propDecidable _) Finset.univ =
      Finset.univ.filter (fun i => 0 < cap i) :=
    Finset.filter_congr_decidable _ _ _
  rw [hact_eq]
  constructor
  · intro hAll
    have hAll' : ∀ (n : ℕ) (G : SimpleGraph (Fin k ⊕ Fin n)) [DecidableRel G.Adj],
        (∀ v : Fin n, (Finset.univ.filter (fun w => G.Adj (Sum.inr v) w)).card ≤ 3) →
        (∀ i : Fin k, (Finset.univ.filter (fun v : Fin n => G.Adj (Sum.inl i) (Sum.inr v))).card ≤ cap i) →
        (colorableOnly = true → ∃ x : Fin k → Fin 3,
          ∃ c : (Fin k ⊕ Fin n) → Fin 3, (∀ i, c (Sum.inl i) = x i) ∧
            ∀ u v, Sum.elim (fun _ => True) (fun w => w ∈ (Finset.univ : Finset (Fin n))) u →
                   Sum.elim (fun _ => True) (fun w => w ∈ (Finset.univ : Finset (Fin n))) v →
                   G.Adj u v → c u ≠ c v) →
        ∃ S : Finset (Fin n), S.card ≤ s ∧ ∀ x : Fin k → Fin 3,
          (∃ c : (Fin k ⊕ Fin n) → Fin 3, (∀ i, c (Sum.inl i) = x i) ∧
            ∀ u v, Sum.elim (fun _ => True) (fun w => w ∈ S) u →
                   Sum.elim (fun _ => True) (fun w => w ∈ S) v →
                   G.Adj u v → c u ≠ c v) ↔
          (∃ c : (Fin k ⊕ Fin n) → Fin 3, (∀ i, c (Sum.inl i) = x i) ∧
            ∀ u v, Sum.elim (fun _ => True) (fun w => w ∈ (Finset.univ : Finset (Fin n))) u →
                   Sum.elim (fun _ => True) (fun w => w ∈ (Finset.univ : Finset (Fin n))) v →
                   G.Adj u v → c u ≠ c v) := by
      intro n G _ hdeg hcap hcol
      exact hAll n G
        (fun v => by convert hdeg v using 2; exact Finset.filter_congr_decidable _ _ _)
        (fun i => by convert hcap i using 2; exact Finset.filter_congr_decidable _ _ _) hcol
    cases colorableOnly with
    | true =>
      simp only [↓reduceIte]
      by_cases hact1 : (Finset.univ.filter (fun i : Fin k => 0 < cap i)).card ≤ 1
      · simp [hact1]
      · simp only [if_neg hact1]
        by_cases hb3 : 3 ≤ Finset.univ.sum cap
        · exact lower_bound_chain k cap true s hb3 (fun _ => by omega) hAll'
        · omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, max_le_iff]
      refine ⟨lower_bound_k4 k cap s (fun n G _ hdeg hcap => hAll' n G hdeg hcap (fun h => by cases h)), ?_⟩
      by_cases hb3 : 3 ≤ Finset.univ.sum cap
      · exact lower_bound_chain k cap false s hb3 (fun h => by cases h) hAll'
      · omega
  · intro hprice n G hdeg hcap hcol
    have hprice' : (if colorableOnly then
        (if (Finset.univ.filter (fun i => 0 < cap i)).card ≤ 1 then 0 else 3 * (Finset.univ.sum cap - 2))
      else max 4 (3 * (Finset.univ.sum cap - 2))) ≤ s := by
      split_ifs at hprice ⊢ <;> exact hprice
    exact @upper_bound k cap colorableOnly s hprice' n G (fun _ _ => Classical.propDecidable _) hdeg hcap hcol

end PEqualNP.Outside.L_pcx_487

theorem PEqualNP.Outside.L_pcx_487 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (k : Nat) (cap : Fin k → Nat) (colorableOnly : Bool) (s : Nat),
  let b := Finset.univ.sum cap
  let active := Finset.univ.filter (fun i => 0 < cap i)
  let price := if colorableOnly then
      (if active.card ≤ 1 then 0 else 3 * (b - 2))
    else max 4 (3 * (b - 2))
  (∀ (n : Nat) (G : SimpleGraph (Fin k ⊕ Fin n)),
    (∀ v : Fin n, (Finset.univ.filter (fun w => G.Adj (Sum.inr v) w)).card ≤ 3) →
    (∀ i : Fin k, (Finset.univ.filter (fun v : Fin n => G.Adj (Sum.inl i) (Sum.inr v))).card ≤ cap i) →
    let ext := fun (S : Finset (Fin n)) (x : Fin k → Fin 3) =>
      let keep : (Fin k ⊕ Fin n) → Prop := Sum.elim (fun _ => True) (fun v => v ∈ S)
      ∃ c : (Fin k ⊕ Fin n) → Fin 3, (∀ i, c (Sum.inl i) = x i) ∧
        ∀ u v, keep u → keep v → G.Adj u v → c u ≠ c v
    (colorableOnly = true → ∃ x, ext Finset.univ x) →
    ∃ S : Finset (Fin n), S.card ≤ s ∧ ∀ x, ext S x ↔ ext Finset.univ x) ↔
  price ≤ s) :=
  PEqualNP.Outside.L_pcx_487.main_proof
