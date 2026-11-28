import PEqualNP.Defs

open Finset

namespace PEqualNP.Outside.L_lib_1592_aux

variable {α : Type} [DecidableEq α]

def layer (r : Finset α → ℤ) (X : Finset α) : Finset (Finset α) :=
  X.powerset.filter fun U => r U = r X

def aggregate (r f : Finset α → ℤ) (X : Finset α) : ℤ :=
  (layer r X).sum f

def difference (r f : Finset α → ℤ) (X : Finset α) : ℤ :=
  (layer r X).sum fun U => (-1 : ℤ) ^ (X.card - U.card) * f U

lemma interval_cancel {U X : Finset α} (h : U ⊆ X) :
    (∑ V ∈ X.powerset with U ⊆ V, (-1 : ℤ) ^ (X.card - V.card)) =
      if X = U then 1 else 0 := by
  calc
    _ = ∑ A ∈ (X \ U).powerset, (-1 : ℤ) ^ A.card := by
      refine sum_bij' (fun V _ => X \ V) (fun A _ => X \ A) ?_ ?_ ?_ ?_ ?_
      · intro V hv
        obtain ⟨hVX,hUV⟩ := mem_filter.mp hv
        apply mem_powerset.mpr
        intro i hi
        obtain ⟨hiX,hiV⟩ := mem_sdiff.mp hi
        exact mem_sdiff.mpr ⟨hiX,fun hiU => hiV (hUV hiU)⟩
      · intro A ha
        apply mem_filter.mpr
        refine ⟨mem_powerset.mpr sdiff_subset, ?_⟩
        intro i hi
        exact mem_sdiff.mpr ⟨h hi,fun hiA => (mem_sdiff.mp (mem_powerset.mp ha hiA)).2 hi⟩
      · intro V hv
        exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp (mem_filter.mp hv).1)
      · intro A ha
        exact Finset.sdiff_sdiff_eq_self ((mem_powerset.mp ha).trans sdiff_subset)
      · intro V hv
        rw [card_sdiff_of_subset (mem_powerset.mp (mem_filter.mp hv).1)]
    _ = _ := by
      rw [sum_powerset_neg_one_pow_card]
      have hp : X \ U = ∅ ↔ X = U := by
        constructor
        · intro equ
          refine Subset.antisymm ?_ h
          intro i hi
          by_contra hn
          have mem : i ∈ X \ U := mem_sdiff.mpr ⟨hi,hn⟩
          rw [equ] at mem
          exact notMem_empty i mem
        · intro equ
          simp [equ]
      rw [if_congr hp rfl rfl]

lemma difference_aggregate (r f : Finset α → ℤ)
    (anti : ∀ {X Y}, X ⊆ Y → r Y ≤ r X) (X : Finset α) :
    difference r (aggregate r f) X = f X := by
  let between : Finset α → Finset (Finset α) :=
    fun U => (layer r X).filter fun V => U ⊆ V
  have swapped :
      (∑ V ∈ layer r X, ∑ U ∈ layer r V, (-1 : ℤ) ^ (X.card-V.card) * f U) =
        ∑ U ∈ layer r X, ∑ V ∈ between U, (-1 : ℤ) ^ (X.card-V.card) * f U := by
    apply sum_comm'
    intro V U
    simp only [between, layer, mem_filter, mem_powerset]
    constructor
    · rintro ⟨⟨hVX,hv⟩,⟨hUV,hu⟩⟩
      exact ⟨⟨⟨hVX,hv⟩,hUV⟩,⟨hUV.trans hVX,hu.trans hv⟩⟩
    · rintro ⟨⟨⟨hVX,hv⟩,hUV⟩,⟨hUX,hu⟩⟩
      exact ⟨⟨hVX,hv⟩,⟨hUV,hu.trans hv.symm⟩⟩
  have simplify (U : Finset α) (hu : U ∈ layer r X) :
      between U = X.powerset.filter fun V => U ⊆ V := by
    have eq := (mem_filter.mp hu).2
    ext V
    simp only [between, layer, mem_filter, mem_powerset]
    constructor
    · rintro ⟨⟨hVX,_⟩,hUV⟩
      exact ⟨hVX,hUV⟩
    · rintro ⟨hVX,hUV⟩
      exact ⟨⟨hVX,le_antisymm ((anti hUV).trans_eq eq) (anti hVX)⟩,hUV⟩
  unfold difference aggregate
  simp_rw [mul_sum]
  rw [swapped]
  have term (U : Finset α) (hu : U ∈ layer r X) :
      (∑ V ∈ between U, (-1 : ℤ) ^ (X.card - V.card) * f U) =
        (if X = U then 1 else 0) * f U := by
    rw [← sum_mul, simplify U hu, interval_cancel (mem_powerset.mp (mem_filter.mp hu).1)]
  rw [sum_congr rfl term, sum_eq_single X]
  · simp
  · intro U hu ne
    simp [Ne.symm ne]
  · intro no
    exact False.elim (no (by simp [layer]))

lemma difference_injective (r : Finset α → ℤ) : Function.Injective (difference r) := by
  intro f g equ
  funext X
  induction X using Finset.strongInduction with
  | H X ih =>
    have on : X ∈ layer r X := by simp [layer]
    have trimmed :
        (∑ U ∈ (layer r X).erase X, (-1 : ℤ) ^ (X.card-U.card) * f U) =
          ∑ U ∈ (layer r X).erase X, (-1 : ℤ) ^ (X.card-U.card) * g U := by
      apply sum_congr rfl
      intro U hu
      obtain ⟨une,mem⟩ := mem_erase.mp hu
      have sub : U ⊆ X := mem_powerset.mp (mem_filter.mp mem).1
      rw [ih U (lt_of_le_of_ne sub une)]
    have a := congrFun equ X
    unfold difference at a
    rw [← sum_erase_add _ _ on, ← sum_erase_add _ _ on, trimmed] at a
    simp only [Nat.sub_self,pow_zero,one_mul] at a
    exact add_left_cancel a

lemma aggregate_difference (r f : Finset α → ℤ)
    (anti : ∀ {X Y}, X ⊆ Y → r Y ≤ r X) :
    aggregate r (difference r f) = f := by
  apply difference_injective r
  funext X
  exact difference_aggregate r (difference r f) anti X

lemma difference_unfiltered (r f : Finset α → ℤ) (X : Finset α) :
    difference r f X =
      ∑ U ∈ X.powerset, if r U = r X then (-1 : ℤ) ^ (X.card-U.card) * f U else 0 := by
  simp [difference, layer, sum_filter]

lemma difference_classical (r f : Finset α → ℤ) (X : Finset α) :
    difference r f X =
      ∑ U ∈ X.powerset, @ite ℤ (r U = r X) (Classical.propDecidable _)
        ((-1 : ℤ) ^ (X.card-U.card) * f U) 0 := by
  rw [difference_unfiltered]
  apply sum_congr rfl
  intro U _
  by_cases eq : r U = r X <;> simp [eq]

end PEqualNP.Outside.L_lib_1592_aux
namespace PEqualNP.Outside.L_lib_1592_aux

open Finset

variable {A V : Type} [Fintype A] [Fintype V] [DecidableEq A] [DecidableEq V]

def visible (p : A ↪ V) (X : Finset A) : Finset V := X.map p
def portSet (p : A ↪ V) : Finset V := visible p univ
def hidden (p : A ↪ V) (C : Finset V) : Finset V := C \ portSet p
def assemble (p : A ↪ V) (H : Finset V) (X : Finset A) : Finset V :=
  H ∪ visible p X

def Cover (G : SimpleGraph V) (C : Finset V) : Prop :=
  ∀ v z, G.Adj v z → v ∈ C ∨ z ∈ C

def Fits (p : A ↪ V) (G : SimpleGraph V) (I O : Finset V) (X : Finset A) (C : Finset V) : Prop :=
  I ⊆ C ∧ Disjoint C O ∧ Cover G C ∧ ∀ i, i ∈ X ↔ p i ∈ C

noncomputable def winners (p : A ↪ V) (G : SimpleGraph V) (I O : Finset V)
    (w : V → Nat) (c : Nat) (F : Finset A → Nat) (X : Finset A) : Finset (Finset V) := by
  classical
  exact univ.filter (fun C => Fits p G I O X C ∧ C.sum w = c + F X)

def Realizes (p : A ↪ V) (G : SimpleGraph V) (I O : Finset V)
    (w : V → Nat) (c : Nat) (F N : Finset A → Nat) : Prop :=
  ∀ X, (∀ C, Fits p G I O X C → c + F X ≤ C.sum w) ∧
    (winners p G I O w c F X).card = N X

def reduced (u : A → Nat) (F : Finset A → Nat) (X : Finset A) : ℤ :=
  (F X : ℤ) - (X.sum u : Nat)

lemma port_visible (p : A ↪ V) (X : Finset A) (i : A) :
    p i ∈ visible p X ↔ i ∈ X := by
  simp [visible]

lemma visible_mono (p : A ↪ V) {X Y : Finset A} (h : X ⊆ Y) :
    visible p X ⊆ visible p Y := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
  exact mem_map.mpr ⟨i,h hi,rfl⟩

lemma port_mem (p : A ↪ V) (i : A) : p i ∈ portSet p := by
  simp [portSet, port_visible]

lemma vis_port (p : A ↪ V) (X : Finset A) : visible p X ⊆ portSet p :=
  visible_mono p (subset_univ X)

lemma hidden_disj (p : A ↪ V) (C : Finset V) : Disjoint (hidden p C) (portSet p) := by
  rw [disjoint_left]
  exact fun _ h => (mem_sdiff.mp h).2

lemma assemble_port (p : A ↪ V) {H : Finset V} (dh : Disjoint H (portSet p))
    (X : Finset A) (i : A) : p i ∈ assemble p H X ↔ i ∈ X := by
  have notH : p i ∉ H := fun hin => disjoint_left.mp dh hin (port_mem p i)
  simp [assemble, notH, port_visible]

lemma hidden_assemble (p : A ↪ V) {H : Finset V} (dh : Disjoint H (portSet p))
    (X : Finset A) : hidden p (assemble p H X) = H := by
  ext x
  simp only [hidden, assemble, mem_sdiff, mem_union]
  constructor
  · rintro ⟨hx | hx,notP⟩
    · exact hx
    · exact False.elim (notP (vis_port p X hx))
  · exact fun hx => ⟨Or.inl hx,disjoint_left.mp dh hx⟩

lemma assemble_hidden (p : A ↪ V) {G : SimpleGraph V} {I O : Finset V} {X : Finset A}
    {C : Finset V} (fit : Fits p G I O X C) : assemble p (hidden p C) X = C := by
  ext x
  simp only [assemble,hidden,mem_union,mem_sdiff]
  constructor
  · rintro (h | h)
    · exact h.1
    · obtain ⟨i,hi,rfl⟩ := mem_map.mp h
      exact (fit.2.2.2 i).mp hi
  · intro hx
    by_cases h : x ∈ portSet p
    · obtain ⟨i,_,rfl⟩ := mem_map.mp h
      exact Or.inr ((port_visible p X i).mpr ((fit.2.2.2 i).mpr hx))
    · exact Or.inl ⟨hx,h⟩

lemma assemble_cost (p : A ↪ V) (u : A → ℕ) (w : V → ℕ) (weight : ∀ i, w (p i) = u i)
    {H : Finset V} (dh : Disjoint H (portSet p)) (X : Finset A) :
    (assemble p H X).sum w = H.sum w + X.sum u := by
  have dv : Disjoint H (visible p X) := dh.mono_right (vis_port p X)
  rw [assemble,sum_union dv,visible,sum_map]
  simp only [weight]

lemma extend_fits (p : A ↪ V) {G : SimpleGraph V} {I O : Finset V}
    (allowed : Disjoint (portSet p) O)
    {H : Finset V} (dh : Disjoint H (portSet p)) {X Y : Finset A} (xy : X ⊆ Y)
    (fit : Fits p G I O X (assemble p H X)) : Fits p G I O Y (assemble p H Y) := by
  have up : assemble p H X ⊆ assemble p H Y := union_subset_union Subset.rfl (visible_mono p xy)
  refine ⟨fit.1.trans up, ?_, fun a b edge => (fit.2.2.1 a b edge).imp (fun h => up h) (fun h => up h),
    fun i => (assemble_port p dh Y i).symm⟩
  rw [disjoint_left]
  intro v hv
  rcases mem_union.mp hv with hidden | port
  · exact disjoint_left.mp fit.2.1 (mem_union_left _ hidden)
  · exact disjoint_left.mp allowed (vis_port p Y port)

noncomputable def required (p : A ↪ V) (G : SimpleGraph V) (H : Finset V) : Finset A := by
  classical
  exact univ.filter (fun i => ∃ v, v ∉ portSet p ∧ G.Adj (p i) v ∧ v ∉ H)

lemma minimize_fits (p : A ↪ V) {G : SimpleGraph V} {I O : Finset V}
    (noForced : Disjoint I (portSet p)) (noEdges : ∀ i j, ¬ G.Adj (p i) (p j))
    {H : Finset V} (dh : Disjoint H (portSet p)) {X : Finset A}
    (fit : Fits p G I O X (assemble p H X)) :
    required p G H ⊆ X ∧ Fits p G I O (required p G H) (assemble p H (required p G H)) := by
  classical
  have sub : required p G H ⊆ X := by
    intro i hi
    obtain ⟨v,hv,edge,out⟩ := (mem_filter.mp hi).2
    rcases fit.2.2.1 _ _ edge with inside | inside
    · exact (assemble_port p dh X i).mp inside
    · rcases mem_union.mp inside with h | h
      · exact False.elim (out h)
      · exact False.elim (hv (vis_port p X h))
  have small : assemble p H (required p G H) ⊆ assemble p H X :=
    union_subset_union Subset.rfl (visible_mono p sub)
  refine ⟨sub, ?_, fit.2.1.mono_left small, ?_, fun i => (assemble_port p dh _ i).symm⟩
  · intro x hx
    rcases mem_union.mp (fit.1 hx) with hh | hv
    · exact mem_union_left _ hh
    · exact False.elim (disjoint_left.mp noForced hx (vis_port p X hv))
  · have boundary (i : A) (z : V) (edge : G.Adj (p i) z) :
        p i ∈ assemble p H (required p G H) ∨ z ∈ assemble p H (required p G H) := by
      by_cases hin : z ∈ H
      · exact Or.inr (mem_union_left _ hin)
      · have hn : z ∉ portSet p := by
          intro hz
          obtain ⟨j,_,rfl⟩ := mem_map.mp hz
          exact noEdges i j edge
        exact Or.inl ((assemble_port p dh _ i).mpr (mem_filter.mpr ⟨mem_univ _,z,hn,edge,hin⟩))
    intro v z edge
    by_cases vp : v ∈ portSet p
    · obtain ⟨i,_,rfl⟩ := mem_map.mp vp
      exact boundary i z edge
    by_cases zp : z ∈ portSet p
    · obtain ⟨i,_,rfl⟩ := mem_map.mp zp
      exact (boundary i v (edge.symm)).symm
    rcases fit.2.2.1 _ _ edge with hv | hz
    · rcases mem_union.mp hv with hv | hv
      · exact Or.inl (mem_union_left _ hv)
      · exact False.elim (vp (vis_port p X hv))
    · rcases mem_union.mp hz with hz | hz
      · exact Or.inr (mem_union_left _ hz)
      · exact False.elim (zp (vis_port p X hz))

lemma winners_mem (p : A ↪ V) (G : SimpleGraph V) (I O : Finset V)
    (w : V → Nat) (c : Nat) (F : Finset A → Nat) (X : Finset A) (C : Finset V) :
    C ∈ winners p G I O w c F X ↔ Fits p G I O X C ∧ C.sum w = c + F X := by
  classical
  simp [winners]

lemma fit_exists (p : A ↪ V) {G : SimpleGraph V} {I O : Finset V}
    {w : V → Nat} {c : Nat} {F N : Finset A → Nat}
    (r : Realizes p G I O w c F N) (pos : ∀ X, 0 < N X) (X : Finset A) :
    ∃ C, Fits p G I O X C ∧ C.sum w = c + F X := by
  have h : 0 < (winners p G I O w c F X).card := by rw [(r X).2]; exact pos X
  obtain ⟨C,hm⟩ := card_pos.mp h
  exact ⟨C,(winners_mem p G I O w c F X C).mp hm⟩

lemma validity (p : A ↪ V) {G : SimpleGraph V} {I O : Finset V}
    {w : V → Nat} {c : Nat} {F N : Finset A → Nat}
    (r : Realizes p G I O w c F N) (pos : ∀ X, 0 < N X) :
    Disjoint (portSet p) O ∧ Disjoint I (portSet p) ∧ ∀ i j, ¬ G.Adj (p i) (p j) := by
  obtain ⟨B,fB,_⟩ := fit_exists p r pos univ
  obtain ⟨E,fE,_⟩ := fit_exists p r pos ∅
  have no (i : A) : p i ∉ E := by simpa using (fE.2.2.2 i).symm
  refine ⟨?_,?_,fun i j edge => (fE.2.2.1 _ _ edge).elim (no i) (no j)⟩
  · rw [disjoint_left]
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    exact disjoint_left.mp fB.2.1 ((fB.2.2.2 i).mp hi)
  · rw [disjoint_left]
    intro x hx hp
    obtain ⟨i,_,rfl⟩ := mem_map.mp hp
    exact no i (fE.1 hx)

lemma reduced_anti (p : A ↪ V) {G : SimpleGraph V} {I O : Finset V}
    {w : V → Nat} {u : A → Nat} {c : Nat} {F N : Finset A → Nat}
    (weight : ∀ i, w (p i) = u i)
    (r : Realizes p G I O w c F N) (pos : ∀ X, 0 < N X) :
    ∀ {X Y}, X ⊆ Y → reduced u F Y ≤ reduced u F X := by
  intro X Y xy
  obtain ⟨C,fit,opt⟩ := fit_exists p r pos X
  let H := hidden p C
  have dh : Disjoint H (portSet p) := hidden_disj p C
  have same : assemble p H X = C := assemble_hidden p fit
  have fX : Fits p G I O X (assemble p H X) := same ▸ fit
  have fY := extend_fits p (validity p r pos).1 dh xy fX
  have cut := (r Y).1 _ fY
  rw [assemble_cost p u w weight dh] at cut
  rw [← same,assemble_cost p u w weight dh] at opt
  unfold reduced
  omega

end PEqualNP.Outside.L_lib_1592_aux
namespace PEqualNP.Outside.L_lib_1592_aux

open Finset

variable {A V : Type} [Fintype A] [Fintype V] [DecidableEq A] [DecidableEq V]

noncomputable def seeds (p : A ↪ V) (G : SimpleGraph V) (I O : Finset V)
    (u : A → Nat) (w : V → Nat) (c : Nat) (F : Finset A → Nat) (U : Finset A) :
    Finset (Finset V) := by
  classical
  exact univ.filter (fun H => Disjoint H (portSet p) ∧ required p G H = U ∧
    Fits p G I O U (assemble p H U) ∧ ((H.sum w : Nat) : ℤ) = (c : ℤ) + reduced u F U)

lemma count_from_seeds (p : A ↪ V) {G : SimpleGraph V} {I O : Finset V}
    {w : V → Nat} {u : A → Nat} {c : Nat} {F N : Finset A → Nat}
    (weight : ∀ i, w (p i) = u i) (r : Realizes p G I O w c F N)
    (pos : ∀ X, 0 < N X) (X : Finset A) :
    N X = ∑ U ∈ layer (reduced u F) X, (seeds p G I O u w c F U).card := by
  classical
  obtain ⟨allowed,noForced,noEdges⟩ := validity p r pos
  let bank := (univ : Finset (Finset V)).filter fun H =>
    H ∈ seeds p G I O u w c F (required p G H)
  let chosen := bank.filter fun H => required p G H ∈ layer (reduced u F) X
  have count : (winners p G I O w c F X).card = chosen.card := by
    refine card_bij' (fun C _ => hidden p C) (fun H _ => assemble p H X) ?_ ?_ ?_ ?_
    · intro C hc
      obtain ⟨fit,opt⟩ := (winners_mem p G I O w c F X C).mp hc
      let H := hidden p C
      have dh : Disjoint H (portSet p) := hidden_disj p C
      have rebuilt : assemble p H X = C := assemble_hidden p fit
      have fitX : Fits p G I O X (assemble p H X) := by rw [rebuilt]; exact fit
      obtain ⟨need,fitU⟩ := minimize_fits p noForced noEdges dh fitX
      let U := required p G H
      have test := (r U).1 _ fitU
      rw [assemble_cost p u w weight dh] at test
      change c + F U ≤ H.sum w + U.sum u at test
      rw [← rebuilt,assemble_cost p u w weight dh] at opt
      have anti := reduced_anti p weight r pos need
      have eq : reduced u F U = reduced u F X := by
        change reduced u F X ≤ reduced u F U at anti
        unfold reduced at anti ⊢
        omega
      have eqCost : ((H.sum w : Nat) : ℤ) = (c : ℤ) + reduced u F U := by
        rw [eq]
        unfold reduced
        omega
      apply mem_filter.mpr
      refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,mem_filter.mpr ⟨mem_powerset.mpr need,eq⟩⟩
      exact mem_filter.mpr ⟨mem_univ _,dh,rfl,fitU,eqCost⟩
    · intro H hm
      obtain ⟨hb,hactive⟩ := mem_filter.mp hm
      obtain ⟨_,dh,_,hfit,hcost⟩ := mem_filter.mp (mem_filter.mp hb).2
      obtain ⟨hsub,hprice⟩ := mem_filter.mp hactive
      have fitX := extend_fits p allowed dh (mem_powerset.mp hsub) hfit
      apply (winners_mem p G I O w c F X (assemble p H X)).mpr
      refine ⟨fitX,?_⟩
      rw [assemble_cost p u w weight dh]
      rw [hprice] at hcost
      unfold reduced at hcost
      omega
    · intro C hc
      exact assemble_hidden p ((winners_mem p G I O w c F X C).mp hc).1
    · intro H hm
      have seed := (mem_filter.mp (mem_filter.mp hm).1).2
      exact hidden_assemble p (mem_filter.mp seed).2.1 X
  have fibers (U : Finset A) :
      bank.filter (fun H => required p G H = U) = seeds p G I O u w c F U := by
    ext H
    simp only [bank,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨hb,eq⟩
      simpa only [eq] using hb
    · intro h
      have eq : required p G H = U := (mem_filter.mp h).2.2.1
      exact ⟨eq.symm ▸ h,eq⟩
  rw [← (r X).2,count,← sum_card_fiberwise_eq_card_filter]
  apply sum_congr rfl
  intro U _
  rw [fibers]

lemma necessary (p : A ↪ V) {G : SimpleGraph V} {I O : Finset V}
    {w : V → Nat} {u : A → Nat} {c : Nat} {F N : Finset A → Nat}
    (weight : ∀ i, w (p i) = u i) (r : Realizes p G I O w c F N)
    (pos : ∀ X, 0 < N X) :
    (∀ X Y, X ⊆ Y → reduced u F Y ≤ reduced u F X) ∧
      ∀ X, 0 ≤ difference (reduced u F) (fun U => (N U : ℤ)) X := by
  have anti : ∀ {X Y}, X ⊆ Y → reduced u F Y ≤ reduced u F X := reduced_anti p weight r pos
  refine ⟨fun _ _ h => anti h,?_⟩
  let f : Finset A → ℤ := fun U => ((seeds p G I O u w c F U).card : ℤ)
  have sumEq : (fun X => (N X : ℤ)) = aggregate (reduced u F) f := by
    funext X
    have hh := count_from_seeds p weight r pos X
    unfold aggregate f
    exact_mod_cast hh
  intro X
  rw [sumEq,difference_aggregate _ _ anti]
  exact Int.ofNat_nonneg _

end PEqualNP.Outside.L_lib_1592_aux
namespace PEqualNP.Outside.L_lib_1592_aux

open Finset

abbrev GadgetVertex (A S : Type) (b : Nat) := A ⊕ (S ⊕ ((Fin b × Bool) ⊕ Bool))

def gPort {A S : Type} {b : Nat} : A ↪ GadgetVertex A S b :=
  ⟨Sum.inl,Sum.inl_injective⟩

def gSelect {A S : Type} {b : Nat} (s : S) : GadgetVertex A S b := .inr (.inl s)
def gUnit {A S : Type} {b : Nat} (i : Fin b) (d : Bool) : GadgetVertex A S b :=
  .inr (.inr (.inl (i,d)))
def gBonus {A S : Type} {b : Nat} (d : Bool) : GadgetVertex A S b := .inr (.inr (.inr d))

variable {A S : Type} {b : Nat} [Fintype A] [Fintype S] [DecidableEq A] [DecidableEq S]

def gadgetAdj (part : S → Finset A) (digit : S → Fin b) :
    GadgetVertex A S b → GadgetVertex A S b → Prop
  | .inl i, .inr (.inl s) => i ∈ part s
  | .inr (.inl s), .inl i => i ∈ part s
  | .inr (.inl s), .inr (.inl t) => s ≠ t
  | .inr (.inl s), .inr (.inr (.inl (j,d))) => (digit s).val ≤ j.val ∧ d = false
  | .inr (.inr (.inl (j,d))), .inr (.inl s) => (digit s).val ≤ j.val ∧ d = false
  | .inr (.inr (.inl (i,d))), .inr (.inr (.inl (j,e))) => i = j ∧ d ≠ e
  | .inr (.inr (.inr d)), .inr (.inr (.inr e)) => d ≠ e
  | _, _ => False

def gadgetGraph (part : S → Finset A) (digit : S → Fin b) : SimpleGraph (GadgetVertex A S b) where
  Adj := gadgetAdj part digit
  symm := by
    constructor
    rintro (a | s | ⟨i,d⟩ | d) (a' | s' | ⟨j,e⟩ | e) <;>
      simp [gadgetAdj,eq_comm]
  loopless := by
    constructor
    rintro (a | s | ⟨i,d⟩ | d) <;> simp [gadgetAdj]

def gadgetWeight (u : A → Nat) (W : S → Nat) (K : Nat) : GadgetVertex A S b → Nat
  | .inl i => u i
  | .inr (.inl s) => W s
  | .inr (.inr (.inl _)) => 1
  | .inr (.inr (.inr false)) => K
  | .inr (.inr (.inr true)) => K+1

def unitCost (C : Finset (GadgetVertex A S b)) (i : Fin b) : Nat :=
  (if gUnit i false ∈ C then 1 else 0) + (if gUnit i true ∈ C then 1 else 0)

def bonusCost (K : Nat) (C : Finset (GadgetVertex A S b)) : Nat :=
  (if gBonus false ∈ C then K else 0) + (if gBonus true ∈ C then K+1 else 0)

def selectorCost (W : S → Nat) (C : Finset (GadgetVertex A S b)) : Nat :=
  ∑ s : S, if gSelect s ∈ C then W s else 0

lemma gadget_cost (u : A → Nat) (W : S → Nat) (K : Nat)
    {part : S → Finset A} {digit : S → Fin b} {X : Finset A} {C : Finset (GadgetVertex A S b)}
    (fit : Fits gPort (gadgetGraph part digit) ∅ ∅ X C) :
    C.sum (gadgetWeight u W K) =
      X.sum u + selectorCost W C + (∑ i : Fin b, unitCost C i) + bonusCost K C := by
  have hfull : univ.filter (fun x : GadgetVertex A S b => x ∈ C) = C := by simp
  have entry (i : A) : gPort i ∈ C ↔ i ∈ X := (fit.2.2.2 i).symm
  have ports : (∑ i : A, if gPort i ∈ C then u i else 0) = X.sum u := by
    have hX : univ.filter (fun i : A => i ∈ X) = X := by simp
    rw [← hX,sum_filter]
    exact sum_congr rfl (fun i _ => if_congr (entry i) rfl rfl)
  have eq : C.sum (gadgetWeight u W K) =
      ∑ x : GadgetVertex A S b, if x ∈ C then gadgetWeight u W K x else 0 := by
    rw [← sum_filter,hfull]
  rw [eq]
  simp only [GadgetVertex, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, gadgetWeight, selectorCost, unitCost, bonusCost]
  change (∑ i : A, if gPort i ∈ C then u i else 0) + _ = _
  rw [ports]
  ac_rfl

lemma unit_lower {part : S → Finset A} {digit : S → Fin b} {C : Finset (GadgetVertex A S b)}
    (h : Cover (gadgetGraph part digit) C) (i : Fin b) : 1 ≤ unitCost C i := by
  have edge : (gadgetGraph part digit).Adj (gUnit i false) (gUnit i true) := by
    simp [gadgetGraph,gadgetAdj,gUnit]
  rcases h _ _ edge with h0 | h1
  · simp [unitCost,h0]
  · simp [unitCost,h1]

lemma bonus_lower (K : Nat) {part : S → Finset A} {digit : S → Fin b} {C : Finset (GadgetVertex A S b)}
    (h : Cover (gadgetGraph part digit) C) : K ≤ bonusCost K C := by
  have edge : (gadgetGraph part digit).Adj (gBonus false) (gBonus true) := by
    simp [gadgetGraph,gadgetAdj,gBonus]
  rcases h _ _ edge with h0 | h1
  · simp [bonusCost,h0]
  · simp [bonusCost,h1]
    omega

lemma bonus_exact (K : Nat) {C : Finset (GadgetVertex A S b)} (eq : bonusCost K C = K)
    (someEnd : gBonus false ∈ C ∨ gBonus true ∈ C) : gBonus false ∈ C ∧ gBonus true ∉ C := by
  unfold bonusCost at eq
  split at eq <;> split at eq <;> simp_all <;> omega

lemma selector_present {part : S → Finset A} {digit : S → Fin b} {C : Finset (GadgetVertex A S b)}
    (cover : Cover (gadgetGraph part digit) C) {s : S} (absent : gSelect s ∉ C)
    {t : S} (other : t ≠ s) : gSelect t ∈ C := by
  have edge : (gadgetGraph part digit).Adj (gSelect s) (gSelect t) := by
    simpa [gadgetGraph,gadgetAdj,gSelect] using Ne.symm other
  exact (cover _ _ edge).resolve_left absent

lemma selector_sum_one (W : S → Nat) {part : S → Finset A} {digit : S → Fin b}
    {C : Finset (GadgetVertex A S b)} (cover : Cover (gadgetGraph part digit) C)
    {s : S} (absent : gSelect s ∉ C) :
    selectorCost W C + W s = ∑ t : S, W t := by
  unfold selectorCost
  rw [← sum_erase_add _ _ (mem_univ s), if_neg absent, add_zero]
  rw [← sum_erase_add _ _ (mem_univ s)]
  congr 1
  apply sum_congr rfl
  intro t ht
  exact if_pos (selector_present cover absent (mem_erase.mp ht).1)

lemma selector_ports {part : S → Finset A} {digit : S → Fin b} {X : Finset A}
    {C : Finset (GadgetVertex A S b)} (fit : Fits gPort (gadgetGraph part digit) ∅ ∅ X C)
    {s : S} (absent : gSelect s ∉ C) : part s ⊆ X := by
  intro i hi
  have edge : (gadgetGraph part digit).Adj (gSelect s) (gPort i) := by
    exact hi
  exact (fit.2.2.2 i).mpr ((fit.2.2.1 _ _ edge).resolve_left absent)

lemma selector_unit {part : S → Finset A} {digit : S → Fin b} {C : Finset (GadgetVertex A S b)}
    (cover : Cover (gadgetGraph part digit) C) {s : S} (absent : gSelect s ∉ C)
    (i : Fin b) (above : (digit s).val ≤ i.val) : gUnit i false ∈ C := by
  have edge : (gadgetGraph part digit).Adj (gSelect s) (gUnit i false) := ⟨above,rfl⟩
  exact (cover _ _ edge).resolve_left absent

end PEqualNP.Outside.L_lib_1592_aux
namespace PEqualNP.Outside.L_lib_1592_aux

open Finset

variable {A S : Type} {b : Nat} [Fintype A] [Fintype S] [DecidableEq A] [DecidableEq S]

def gadgetOffset (W : S → Nat) (b : Nat) : Nat := (∑ s : S, W s) + b

lemma units_total {part : S → Finset A} {digit : S → Fin b} {C : Finset (GadgetVertex A S b)}
    (cover : Cover (gadgetGraph part digit) C) : b ≤ ∑ i : Fin b, unitCost C i := by
  simpa using (sum_le_sum fun i _ => unit_lower cover i :
    (∑ _i : Fin b, 1) ≤ ∑ i : Fin b, unitCost C i)

lemma units_exact {part : S → Finset A} {digit : S → Fin b} {C : Finset (GadgetVertex A S b)}
    (cover : Cover (gadgetGraph part digit) C) (sumEq : (∑ i : Fin b, unitCost C i) = b)
    (i : Fin b) : unitCost C i = 1 := by
  by_contra ne
  have lt : 1 < unitCost C i := lt_of_le_of_ne (unit_lower cover i) (Ne.symm ne)
  have absurd : (∑ _i : Fin b, 1) < ∑ i : Fin b, unitCost C i :=
    sum_lt_sum (fun j _ => unit_lower cover j) ⟨i,mem_univ _,lt⟩
  simpa [sumEq] using absurd

lemma gadget_lower (part : S → Finset A) (digit : S → Fin b)
    (u : A → Nat) (F : Finset A → Nat) (W : S → Nat) (K : Nat)
    (weights : ∀ s, (W s : ℤ) = (K : ℤ) - reduced u F (part s))
    (large : ∀ X, reduced u F X < (K : ℤ))
    (anti : ∀ {X Y}, X ⊆ Y → reduced u F Y ≤ reduced u F X)
    {X : Finset A} {C : Finset (GadgetVertex A S b)}
    (fit : Fits gPort (gadgetGraph part digit) ∅ ∅ X C) :
    gadgetOffset W b + F X ≤ C.sum (gadgetWeight u W K) := by
  classical
  have cost := gadget_cost u W K fit
  have ul := units_total fit.2.2.1
  have bl := bonus_lower K fit.2.2.1
  unfold gadgetOffset
  by_cases some : ∃ s : S, gSelect s ∉ C
  · obtain ⟨s,omitted⟩ := some
    have pick := selector_ports fit omitted
    have eq := selector_sum_one W fit.2.2.1 omitted
    have h := weights s
    have mono := anti pick
    unfold reduced at h mono
    omega
  · have all : ∀ s : S, gSelect s ∈ C := by simpa using some
    have eq : selectorCost W C = ∑ s : S, W s := by simp [selectorCost,all]
    have hi := large X
    unfold reduced at hi
    omega

lemma gadget_optimal_form (part : S → Finset A) (digit : S → Fin b)
    (u : A → Nat) (F : Finset A → Nat) (W : S → Nat) (K : Nat)
    (weights : ∀ s, (W s : ℤ) = (K : ℤ) - reduced u F (part s))
    (large : ∀ X, reduced u F X < (K : ℤ))
    (anti : ∀ {X Y}, X ⊆ Y → reduced u F Y ≤ reduced u F X)
    {X : Finset A} {C : Finset (GadgetVertex A S b)}
    (fit : Fits gPort (gadgetGraph part digit) ∅ ∅ X C)
    (opt : C.sum (gadgetWeight u W K) = gadgetOffset W b + F X) :
    ∃ s, gSelect s ∉ C ∧ part s ⊆ X ∧ reduced u F (part s) = reduced u F X ∧
      (∀ i : Fin b, unitCost C i = 1) ∧ gBonus false ∈ C ∧ gBonus true ∉ C := by
  classical
  have cost := gadget_cost u W K fit
  have ul := units_total fit.2.2.1
  have bl := bonus_lower K fit.2.2.1
  unfold gadgetOffset at opt
  have some : ∃ s : S, gSelect s ∉ C := by
    by_contra none
    have all : ∀ s : S, gSelect s ∈ C := by simpa using none
    have eq : selectorCost W C = ∑ s : S, W s := by simp [selectorCost,all]
    have hi := large X
    unfold reduced at hi
    omega
  obtain ⟨s,omitted⟩ := some
  have sub := selector_ports fit omitted
  have eq := selector_sum_one W fit.2.2.1 omitted
  have hb := weights s
  have hanti := anti sub
  have price : reduced u F (part s) = reduced u F X := by
    unfold reduced at *
    omega
  have sumEq : (∑ i : Fin b, unitCost C i) = b := by
    unfold reduced at hb price
    omega
  have bonusEq : bonusCost K C = K := by
    unfold reduced at hb price
    omega
  have edge : (gadgetGraph part digit).Adj (gBonus false) (gBonus true) := by
    simp [gadgetGraph,gadgetAdj,gBonus]
  exact ⟨s,omitted,sub,price,units_exact fit.2.2.1 sumEq,
    bonus_exact K bonusEq (fit.2.2.1 _ _ edge)⟩

noncomputable def madeCover (X : Finset A) (s : S) (f : Fin b → Bool) :
    Finset (GadgetVertex A S b) := by
  classical
  exact univ.filter fun v => match v with
    | .inl i => i ∈ X
    | .inr (.inl t) => t ≠ s
    | .inr (.inr (.inl (i,d))) => d = f i
    | .inr (.inr (.inr d)) => d = false

lemma made_port (X : Finset A) (s : S) (f : Fin b → Bool) (i : A) :
    gPort i ∈ madeCover X s f ↔ i ∈ X := by simp [madeCover,gPort]
lemma made_select (X : Finset A) (s : S) (f : Fin b → Bool) (t : S) :
    gSelect t ∈ madeCover X s f ↔ t ≠ s := by simp [madeCover,gSelect]
lemma made_unit (X : Finset A) (s : S) (f : Fin b → Bool) (i : Fin b) (d : Bool) :
    gUnit i d ∈ madeCover X s f ↔ d = f i := by simp [madeCover,gUnit]
lemma made_bonus (X : Finset A) (s : S) (f : Fin b → Bool) (d : Bool) :
    gBonus d ∈ madeCover X s f ↔ d = false := by simp [madeCover,gBonus]

lemma made_fits (part : S → Finset A) (digit : S → Fin b) {X : Finset A} {s : S}
    (sub : part s ⊆ X) {f : Fin b → Bool} (rule : ∀ i, (digit s).val ≤ i.val → f i = false) :
    Fits gPort (gadgetGraph part digit) ∅ ∅ X (madeCover X s f) := by
  refine ⟨empty_subset _ ,by simp,?_,fun i => (made_port X s f i).symm⟩
  have portSide (i : A) (t : S) (h : i ∈ part t) :
      gPort i ∈ madeCover X s f ∨ gSelect t ∈ madeCover X s f := by
    by_cases eq : t = s
    · subst t
      exact Or.inl ((made_port X s f i).mpr (sub h))
    · exact Or.inr ((made_select X s f t).mpr eq)
  have unitSide (t : S) (i : Fin b) (d : Bool) (h : (digit t).val ≤ i.val ∧ d = false) :
      gSelect t ∈ madeCover X s f ∨ gUnit i d ∈ madeCover X s f := by
    by_cases eq : t = s
    · subst t
      exact Or.inr ((made_unit X s f i d).mpr (h.2.trans (rule i h.1).symm))
    · exact Or.inl ((made_select X s f t).mpr eq)
  rintro (a | t | ⟨i,d⟩ | d) (a' | t' | ⟨i',d'⟩ | d') edge
  all_goals try solve | exact False.elim edge
  · exact portSide a t' edge
  · exact (portSide a' t edge).symm
  · change t ≠ t' at edge
    change gSelect t ∈ _ ∨ gSelect t' ∈ _
    simp only [made_select]
    by_cases t0 : t = s
    · exact Or.inr (fun t1 => edge (t0.trans t1.symm))
    · exact Or.inl t0
  · exact unitSide t i' d' edge
  · exact (unitSide t' i d edge).symm
  · change i = i' ∧ d ≠ d' at edge
    obtain ⟨rfl,ne⟩ := edge
    change gUnit i d ∈ _ ∨ gUnit i d' ∈ _
    simp only [made_unit]
    cases d <;> cases d' <;> cases (f i) <;> simp_all
  · change d ≠ d' at edge
    change gBonus d ∈ _ ∨ gBonus d' ∈ _
    simp only [made_bonus]
    cases d <;> cases d' <;> simp_all

lemma made_optimal (part : S → Finset A) (digit : S → Fin b)
    (u : A → Nat) (F : Finset A → Nat) (W : S → Nat) (K : Nat)
    (weights : ∀ s, (W s : ℤ) = (K : ℤ) - reduced u F (part s))
    {X : Finset A} {s : S} (sub : part s ⊆ X) (price : reduced u F (part s) = reduced u F X)
    {f : Fin b → Bool} (rule : ∀ i, (digit s).val ≤ i.val → f i = false) :
    madeCover X s f ∈ winners gPort (gadgetGraph part digit) ∅ ∅ (gadgetWeight u W K)
      (gadgetOffset W b) F X := by
  have fit := made_fits part digit sub rule
  apply (winners_mem _ _ _ _ _ _ _ _ _).mpr
  refine ⟨fit,?_⟩
  have no : gSelect s ∉ madeCover X s f := by simp [made_select]
  have selectorEq := selector_sum_one W fit.2.2.1 no
  have unitEq (i : Fin b) : unitCost (madeCover (b := b) X s f) i = 1 := by
    simp only [unitCost,made_unit]
    cases f i <;> decide
  rw [gadget_cost u W K fit]
  simp only [unitEq, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    bonusCost, made_bonus, ite_true, Bool.true_eq_false, ite_false, add_zero, gadgetOffset]
  have hv := weights s
  rw [price] at hv
  unfold reduced at hv
  omega

end PEqualNP.Outside.L_lib_1592_aux
namespace PEqualNP.Outside.L_lib_1592_aux

open Finset

variable {A S : Type} {b : Nat} [Fintype A] [Fintype S] [DecidableEq A] [DecidableEq S]

abbrev Depends (j : Fin b) := {f : Fin b → Bool // ∀ i, j.val ≤ i.val → f i = false}

def dependsEquiv (j : Fin b) : Depends j ≃ (Fin j.val → Bool) where
  toFun f i := f.val ⟨i.val,i.isLt.trans j.isLt⟩
  invFun f := ⟨fun i => if h : i.val < j.val then f ⟨i.val,h⟩ else false,
    fun i h => dif_neg (Nat.not_lt.mpr h)⟩
  left_inv := by
    intro f
    apply Subtype.ext
    funext i
    by_cases h : i.val < j.val
    · simp [h]
    · simp [h,f.property i (Nat.le_of_not_gt h)]
  right_inv := by
    intro f
    funext i
    simp [i.isLt]

noncomputable def chosenUnit (C : Finset (GadgetVertex A S b)) (i : Fin b) : Bool := by
  classical
  exact decide (gUnit i true ∈ C)

lemma unit_choice {C : Finset (GadgetVertex A S b)} (i : Fin b) (d : Bool)
    (eq : unitCost C i = 1) : gUnit i d ∈ C ↔ d = chosenUnit C i := by
  classical
  by_cases h0 : gUnit i false ∈ C <;> by_cases h1 : gUnit i true ∈ C <;>
    cases d <;> simp_all [chosenUnit,unitCost]

abbrev Active (part : S → Finset A) (r : Finset A → ℤ) (X : Finset A) :=
  {s : S // part s ⊆ X ∧ r (part s) = r X}

lemma gadget_count (part : S → Finset A) (digit : S → Fin b)
    (u : A → Nat) (F : Finset A → Nat) (W : S → Nat) (K : Nat)
    (weights : ∀ s, (W s : ℤ) = (K : ℤ) - reduced u F (part s))
    (large : ∀ X, reduced u F X < (K : ℤ))
    (anti : ∀ {X Y}, X ⊆ Y → reduced u F Y ≤ reduced u F X)
    (X : Finset A) :
    (winners gPort (gadgetGraph part digit) ∅ ∅ (gadgetWeight u W K) (gadgetOffset W b) F X).card =
      ∑ s : Active part (reduced u F) X, 2 ^ (digit s.val).val := by
  classical
  let result := winners gPort (gadgetGraph part digit) ∅ ∅ (gadgetWeight u W K) (gadgetOffset W b) F X
  let code := Σ s : Active part (reduced u F) X, Depends (digit s.val)
  let realize : code → ↥result :=
    fun ⟨s,f⟩ => ⟨madeCover X s.val f.val,
      made_optimal part digit u F W K weights s.property.1 s.property.2 f.property⟩
  have inj : Function.Injective realize := by
    rintro ⟨⟨s,hs⟩,f⟩ ⟨⟨t,ht⟩,g⟩ h
    have eq : madeCover X s f.val = madeCover X t g.val := congrArg Subtype.val h
    have same : s = t := by
      by_contra different
      have mem := (made_select X t g.val s).mpr different
      rw [← eq] at mem
      exact (made_select X s f.val s).mp mem rfl
    subst t
    have hg : f = g := by
      apply Subtype.ext
      funext i
      have mem := (made_unit X s f.val i (f.val i)).mpr rfl
      rw [eq] at mem
      exact (made_unit X s g.val i (f.val i)).mp mem
    cases hg
    rfl
  have surj : Function.Surjective realize := by
    rintro ⟨C,hC⟩
    obtain ⟨fit,opt⟩ := (winners_mem _ _ _ _ _ _ _ _ _).mp hC
    obtain ⟨s,absent,allowed,price,units,cold,hot⟩ :=
      gadget_optimal_form part digit u F W K weights large anti fit opt
    let f : Depends (digit s) := ⟨chosenUnit C,fun i hi =>
      ((unit_choice i false (units i)).mp (selector_unit fit.2.2.1 absent i hi)).symm⟩
    refine ⟨⟨⟨s,allowed,price⟩,f⟩,Subtype.ext ?_⟩
    change madeCover X s f.val = C
    ext v
    rcases v with (i | t | ⟨i,d⟩ | d)
    · exact (made_port X s f.val i).trans (fit.2.2.2 i)
    · change gSelect t ∈ madeCover X s f.val ↔ gSelect t ∈ C
      rw [made_select]
      exact ⟨selector_present fit.2.2.1 absent, fun mem eq => absent (eq ▸ mem)⟩
    · exact (made_unit X s f.val i d).trans (unit_choice i d (units i)).symm
    · rw [show (Sum.inr (Sum.inr (Sum.inr d)) : GadgetVertex A S b) = gBonus d from rfl,
        made_bonus]
      cases d <;> simp [cold,hot]
  change result.card = _
  calc
    _ = Fintype.card ↥result := by simp
    _ = Fintype.card code := (Fintype.card_congr (Equiv.ofBijective realize ⟨inj,surj⟩)).symm
    _ = _ := by
      unfold code
      rw [Fintype.card_sigma]
      apply sum_congr rfl
      intro s _
      rw [Fintype.card_congr (dependsEquiv (digit s.val)), Fintype.card_fun]
      simp

end PEqualNP.Outside.L_lib_1592_aux
namespace PEqualNP.Outside.L_lib_1592_aux

open Finset

variable {A V B : Type} [Fintype A] [Fintype V] [Fintype B]
  [DecidableEq A] [DecidableEq V] [DecidableEq B]

lemma transport_realizes (e : V ≃ B) (p : A ↪ V) (G : SimpleGraph V)
    (w : V → Nat) (c : Nat) (F N : Finset A → Nat)
    (r : Realizes p G ∅ ∅ w c F N) :
    Realizes (p.trans e.toEmbedding) (G.comap e.symm) ∅ ∅ (fun y => w (e.symm y)) c F N := by
  classical
  let mapBack : Finset B → Finset V := fun C => C.map e.symm.toEmbedding
  let mapOver : Finset V → Finset B := fun C => C.map e.toEmbedding
  have back_mem (C : Finset B) (x : V) : x ∈ mapBack C ↔ e x ∈ C := by
    simp [mapBack]
  have over_mem (C : Finset V) (y : B) : y ∈ mapOver C ↔ e.symm y ∈ C := by
    simp [mapOver]
  have back_over (C : Finset V) : mapBack (mapOver C) = C := by
    ext x
    simp [back_mem,over_mem]
  have over_back (C : Finset B) : mapOver (mapBack C) = C := by
    ext y
    simp [back_mem,over_mem]
  have property (X : Finset A) (C : Finset B) :
      Fits (p.trans e.toEmbedding) (G.comap e.symm) ∅ ∅ X C ↔ Fits p G ∅ ∅ X (mapBack C) := by
    constructor
    · intro fit
      refine ⟨empty_subset _,by simp,?_,fun i => (fit.2.2.2 i).trans (back_mem C (p i)).symm⟩
      intro v z edge
      have h : (G.comap e.symm).Adj (e v) (e z) := by
        simpa only [SimpleGraph.comap_adj, e.symm_apply_apply] using edge
      exact (fit.2.2.1 _ _ h).imp ((back_mem C v).mpr) ((back_mem C z).mpr)
    · intro fit
      refine ⟨empty_subset _,by simp,?_,fun i => (fit.2.2.2 i).trans (back_mem C (p i))⟩
      intro v z edge
      have h : G.Adj (e.symm v) (e.symm z) := edge
      exact (fit.2.2.1 _ _ h).imp
        (fun mem => by simpa only [back_mem,e.apply_symm_apply] using mem)
        (fun mem => by simpa only [back_mem,e.apply_symm_apply] using mem)
  have price (C : Finset B) : (mapBack C).sum w = C.sum (fun y => w (e.symm y)) := by
    change (C.map e.symm.toEmbedding).sum w = _
    rw [sum_map]
    rfl
  intro X
  refine ⟨?_,?_⟩
  · intro C fit
    rw [← price C]
    exact (r X).1 _ ((property X C).mp fit)
  · rw [← (r X).2]
    refine card_bij' (fun C _ => mapBack C) (fun C _ => mapOver C) ?_ ?_
      (fun C _ => over_back C) (fun C _ => back_over C)
    · intro C mem
      obtain ⟨fit,cost⟩ := (winners_mem _ _ _ _ _ _ _ _ _).mp mem
      exact (winners_mem _ _ _ _ _ _ _ _ _).mpr ⟨(property X C).mp fit,(price C).trans cost⟩
    · intro C mem
      obtain ⟨fit,cost⟩ := (winners_mem _ _ _ _ _ _ _ _ _).mp mem
      apply (winners_mem _ _ _ _ _ _ _ _ _).mpr
      refine ⟨(property X (mapOver C)).mpr ?_,?_⟩
      · rwa [back_over]
      · rw [← price,back_over]
        exact cost

end PEqualNP.Outside.L_lib_1592_aux
namespace PEqualNP.Outside.L_lib_1592_aux

open Finset

lemma binary_sum (b n : Nat) (bound : n < 2^b) :
    (∑ i : Fin b, if n.testBit i.val then 2^i.val else 0) = n := by
  induction b generalizing n with
  | zero =>
    have eq : n = 0 := by simpa using bound
    simp [eq]
  | succ b ih =>
    have lo : n.bodd.toNat + 2*n.div2 = n := Nat.bodd_add_div2 n
    have bound' : n.div2 < 2^b := by
      rw [pow_succ] at bound
      omega
    have bits (i : Nat) : n.testBit (i+1) = n.div2.testBit i := by
      conv_lhs => rw [← Nat.bit_bodd_div2 n]
      exact Nat.testBit_bit_succ i _ _
    have lifted :
        (∑ i : Fin b, if n.testBit i.succ.val then 2^i.succ.val else 0) =
          ∑ i : Fin b, 2 * (if n.div2.testBit i.val then 2^i.val else 0) := by
      apply sum_congr rfl
      intro i _
      rw [Fin.val_succ,bits,pow_succ]
      cases n.div2.testBit i.val <;> simp [Nat.mul_comm]
    have low : (if n.testBit 0 then 1 else 0) = n.bodd.toNat := by
      cases h : n.testBit 0 <;> simp [Nat.bodd,h]
    rw [Fin.sum_univ_succ,lifted,← mul_sum,ih n.div2 bound']
    simpa only [Fin.val_zero,pow_zero,low] using lo

variable {A : Type} [Fintype A] [DecidableEq A]

abbrev Digits (b : Nat) (m : Finset A → Nat) :=
  {q : Finset A × Fin b // (m q.1).testBit q.2.val = true}

def digitSet {b : Nat} {m : Finset A → Nat} (s : Digits b m) : Finset A := s.val.1
def digitIndex {b : Nat} {m : Finset A → Nat} (s : Digits b m) : Fin b := s.val.2

lemma digit_counts (b : Nat) (r : Finset A → ℤ) (m : Finset A → Nat)
    (bound : ∀ U, m U < 2^b) (X : Finset A) :
    (∑ s : Active (digitSet (b := b) (m := m)) r X, 2^(digitIndex s.val).val) =
      ∑ U ∈ layer r X, m U := by
  classical
  let keys := ((layer r X).product (univ : Finset (Fin b))).filter
    fun q => (m q.1).testBit q.2.val = true
  have keyMem (q : Finset A × Fin b) :
      q ∈ keys ↔ (q.1 ⊆ X ∧ r q.1 = r X) ∧ (m q.1).testBit q.2.val = true := by
    simp [keys,layer]
  calc
    _ = ∑ q ∈ keys, 2^q.2.val := by
      refine sum_bij' (fun s _ => s.val.val)
        (fun q h => ⟨⟨q,((keyMem q).mp h).2⟩,((keyMem q).mp h).1⟩)
        ?_ (fun _ _ => mem_univ _) ?_ ?_ ?_
      · intro s _
        exact (keyMem _).mpr ⟨s.property,s.val.property⟩
      · intro s _
        rfl
      · intro q _
        rfl
      · intro s _
        rfl
    _ = _ := by
      simp only [keys,sum_filter]
      trans ∑ U ∈ layer r X, ∑ j : Fin b, if (m U).testBit j.val then 2^j.val else 0
      · exact Finset.sum_product (layer r X) univ
          (fun q : Finset A × Fin b => if (m q.1).testBit q.2.val then 2^q.2.val else 0)
      · apply sum_congr rfl
        intro U _
        exact binary_sum b (m U) (bound U)

lemma realizable_small (k b : Nat) (u : Fin k → Nat) (F N : Finset (Fin k) → Nat)
    (upper : ∀ X, N X < 2^b)
    (anti : ∀ {X Y}, X ⊆ Y → reduced u F Y ≤ reduced u F X)
    (nonneg : ∀ X, 0 ≤ difference (reduced u F) (fun U => (N U : ℤ)) X) :
    ∃ (n c : Nat) (G : SimpleGraph (Fin n)) (w : Fin n → Nat) (p : Fin k ↪ Fin n),
      (∀ i, w (p i) = u i) ∧ n ≤ k + 2^k*b + 2*b + 2 ∧ Realizes p G ∅ ∅ w c F N := by
  classical
  let r := reduced u F
  let d : Finset (Fin k) → ℤ := difference r (fun U => (N U : ℤ))
  let m : Finset (Fin k) → Nat := fun U => (d U).toNat
  have castM (U : Finset (Fin k)) : (m U : ℤ) = d U := Int.toNat_of_nonneg (nonneg U)
  have sums (X : Finset (Fin k)) : (∑ U ∈ layer r X, m U) = N X := by
    have h : aggregate r d X = (N X : ℤ) :=
      congrFun (aggregate_difference r (fun U => (N U : ℤ)) anti) X
    unfold aggregate at h
    exact_mod_cast (show ((∑ U ∈ layer r X, m U : Nat) : ℤ) = (N X : ℤ) by
      rw [Nat.cast_sum]
      simpa only [castM] using h)
  have mBound (X : Finset (Fin k)) : m X < 2^b := by
    have hm : m X ≤ ∑ U ∈ layer r X, m U :=
      single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (by simp [layer])
    rw [sums] at hm
    exact hm.trans_lt (upper X)
  let S := Digits b m
  let D := GadgetVertex (Fin k) S b
  let p : Fin k ↪ D := gPort
  let K := 1 + ∑ X : Finset (Fin k), F X
  let W : S → Nat := fun s => ((K : ℤ) - r (digitSet s)).toNat
  have large (X : Finset (Fin k)) : r X < (K : ℤ) := by
    have lb : F X ≤ ∑ Y : Finset (Fin k), F Y :=
      single_le_sum (f := F) (fun _ _ => Nat.zero_le _) (mem_univ X)
    change (F X : ℤ) - (X.sum u : Nat) < (K : ℤ)
    unfold K
    omega
  have weights (s : S) : (W s : ℤ) = (K : ℤ) - r (digitSet s) :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (large (digitSet s)).le)
  let G : SimpleGraph D := gadgetGraph digitSet digitIndex
  let w : D → Nat := gadgetWeight u W K
  let c := gadgetOffset W b
  have made : Realizes p G ∅ ∅ w c F N := by
    intro X
    refine ⟨?_,?_⟩
    · intro C h
      exact gadget_lower digitSet digitIndex u F W K weights large anti h
    · rw [gadget_count digitSet digitIndex u F W K weights large anti,
        digit_counts b r m mBound X,sums X]
  let e := Fintype.equivFin D
  refine ⟨Fintype.card D,c,G.comap e.symm,fun x => w (e.symm x),p.trans e.toEmbedding,?_,?_,?_⟩
  · intro i
    change w (e.symm (e (p i))) = u i
    rw [e.symm_apply_apply]
    rfl
  · have cap : Fintype.card S ≤ 2^k*b := by
      have h := Fintype.card_subtype_le
        (fun q : Finset (Fin k) × Fin b => (m q.1).testBit q.2.val = true)
      simpa [S,Fintype.card_prod,Fintype.card_finset] using h
    simp only [D,GadgetVertex,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    omega
  · exact transport_realizes e p G w c F N made

end PEqualNP.Outside.L_lib_1592_aux

open PEqualNP.Outside.L_lib_1592_aux

theorem PEqualNP.Outside.L_lib_1592 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (k b : Nat) (u : Fin k → Nat) (F N : Finset (Fin k) → Nat),
  (∀ X, 0 < N X ∧ N X < 2^b) →
  let red := fun X : Finset (Fin k) => (F X : Int) - ((X.sum u : Nat) : Int)
  let mult := fun X : Finset (Fin k) =>
    ∑ U ∈ X.powerset, if red U = red X
      then (-1 : Int) ^ (X.card - U.card) * (N U : Int) else 0
  let criterion := (∀ X Y, X ⊆ Y → red Y ≤ red X) ∧ ∀ X, 0 ≤ mult X
  let possible := fun (small : Bool) =>
    ∃ (n c : Nat) (G : SimpleGraph (Fin n)) (w : Fin n → Nat)
      (p : Fin k → Fin n) (I O : Finset (Fin n)),
      Function.Injective p ∧ (∀ i, w (p i) = u i) ∧
      (small = true → I = ∅ ∧ O = ∅ ∧ n ≤ k + 2^k*b + 2*b + 2) ∧
      ∀ X : Finset (Fin k),
        let fits := fun C : Finset (Fin n) => I ⊆ C ∧ Disjoint C O ∧
          (∀ v z, G.Adj v z → v ∈ C ∨ z ∈ C) ∧ (∀ i, i ∈ X ↔ p i ∈ C)
        (∀ C, fits C → c + F X ≤ C.sum w) ∧
        (Finset.univ.filter (fun C => fits C ∧ C.sum w = c + F X)).card = N X
  (possible false ↔ criterion) ∧ (criterion → possible true)) := by
  classical
  intro k b u F N positive
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  have construction (small : Bool)
      (criteria : (∀ X Y, X ⊆ Y → reduced u F Y ≤ reduced u F X) ∧
        ∀ X, 0 ≤ ∑ U ∈ X.powerset, if reduced u F U = reduced u F X
          then (-1 : ℤ) ^ (X.card-U.card) * (N U : ℤ) else 0) :
      ∃ (n c : Nat) (G : SimpleGraph (Fin n)) (w : Fin n → Nat)
        (p : Fin k → Fin n) (I O : Finset (Fin n)),
        Function.Injective p ∧ (∀ i, w (p i) = u i) ∧
        (small = true → I = ∅ ∧ O = ∅ ∧ n ≤ k + 2^k*b + 2*b + 2) ∧
        ∀ X : Finset (Fin k),
          let fits := fun C : Finset (Fin n) => I ⊆ C ∧ Disjoint C O ∧
            (∀ v z, G.Adj v z → v ∈ C ∨ z ∈ C) ∧ (∀ i, i ∈ X ↔ p i ∈ C)
          (∀ C, fits C → c + F X ≤ C.sum w) ∧
          (Finset.univ.filter (fun C => fits C ∧ C.sum w = c + F X)).card = N X := by
    have nonneg (X : Finset (Fin k)) :
        0 ≤ difference (reduced u F) (fun U => (N U : ℤ)) X := by
      rw [difference_classical]
      exact criteria.2 X
    obtain ⟨n,c,G,w,p,weights,cap,realized⟩ :=
      realizable_small k b u F N (fun X => (positive X).2)
        (fun {_ _} h => criteria.1 _ _ h) nonneg
    refine ⟨n,c,G,w,p,∅,∅,p.injective,weights,fun _ => ⟨rfl,rfl,cap⟩,?_⟩
    intro X
    refine ⟨(realized X).1,?_⟩
    rw [← (realized X).2]
    congr 1
    ext C
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,winners_mem]
    rfl
  refine ⟨⟨?_,construction false⟩,construction true⟩
  rintro ⟨n,c,G,w,p,I,O,injective,weights,_,proof⟩
  let q : Fin k ↪ Fin n := ⟨p,injective⟩
  have realized : Realizes q G I O w c F N := by
    intro X
    refine ⟨(proof X).1,?_⟩
    rw [← (proof X).2]
    congr 1
    ext C
    simp only [winners_mem,Finset.mem_filter,Finset.mem_univ,true_and]
    rfl
  obtain ⟨anti,nonneg⟩ := necessary q weights realized (fun X => (positive X).1)
  refine ⟨anti,?_⟩
  intro X
  convert nonneg X using 1
  rw [difference_classical]
  apply Finset.sum_congr rfl
  intro U _
  by_cases eq : (F U : ℤ) - (U.sum u : Nat) = (F X : ℤ) - (X.sum u : Nat) <;>
    simp [reduced,eq]
