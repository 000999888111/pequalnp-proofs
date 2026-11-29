import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2521_aux
abbrev Fn := ℕ → ℤ
def delta (f : Fn) (j : ℕ) := f (j+1)-f j
def convex (N : ℕ) (f : Fn) := ∀ j, j+2 ≤ N → delta f j ≤ delta f (j+1)
def tilt (f : Fn) (p : ℤ) (j : ℕ) := f j-p*(j:ℤ)
def support (N : ℕ) (f : Fn) (i : ℕ) (p : ℤ) := ∀ j, j ≤ N → tilt f p i ≤ tilt f p j
lemma deltaMono {N : ℕ} {f : Fn} (cv : convex N f) {a b : ℕ} (ab : a ≤ b) (hi : b < N) :
    delta f a ≤ delta f b := by
  induction b,ab using Nat.le_induction with
  | base => rfl
  | succ b ab ih => exact (ih (by omega)).trans (cv b (by omega))
lemma neighborSupport {N i : ℕ} {f : Fn} {p : ℤ} (cv : convex N f) (cap : i ≤ N)
    (left : 0 < i → delta f (i-1) ≤ p) (right : i < N → p ≤ delta f i) : support N f i p := by
  intro j hj
  rcases le_total i j with up|dn
  · induction j,up using Nat.le_induction with
    | base => rfl
    | succ j le ih =>
      have g := (right (by omega)).trans (deltaMono cv le (by omega))
      have h := ih (by omega)
      unfold tilt at *
      unfold delta at g
      push_cast
      linarith
  · obtain ⟨t,eq⟩ := Nat.exists_eq_add_of_le dn
    subst i
    have walk (u : ℕ) (lim : u ≤ t) : tilt f p (j+u) ≤ tilt f p j := by
      induction u with
      | zero => simp
      | succ u ih =>
        have z : 0 < j+t := by omega
        have g := (deltaMono cv (show j+u ≤ j+t-1 by omega) (by omega)).trans (left z)
        have h := ih (by omega)
        unfold tilt at *
        unfold delta at g
        simp only [Nat.add_succ,Nat.cast_succ]
        linarith
    exact walk t le_rfl
lemma supportLeft {N i : ℕ} {f : Fn} {p : ℤ} (hi : i ≤ N) (s : support N f i p) (pos : 0 < i) : delta f (i-1) ≤ p := by
  have h := s (i-1) (by omega)
  unfold tilt at h
  unfold delta
  have e : i-1+1=i := by omega
  have cast : ((i-1:ℕ):ℤ)=(i:ℤ)-1 := by omega
  rw [e];rw [cast] at h
  linarith
lemma supportRight {N i : ℕ} {f : Fn} {p : ℤ} (s : support N f i p) (cap : i < N) : p ≤ delta f i := by
  have h := s (i+1) (by omega)
  unfold tilt at h
  unfold delta
  push_cast at h
  linarith
lemma sandwich (a b c d : ℤ) (A B C D : Prop)
    (ac : A → C → a ≤ c) (ad : A → D → a ≤ d) (bc : B → C → b ≤ c) (bd : B → D → b ≤ d) :
    ∃ p : ℤ, (A → a ≤ p) ∧ (B → b ≤ p) ∧ (C → p ≤ c) ∧ (D → p ≤ d) := by
  classical
  refine ⟨if A then (if B then max a b else a) else if B then b else min c d,?_⟩
  split_ifs <;> simp_all [max_le_iff] <;> omega
lemma someSupport {N i : ℕ} {f : Fn} (cv : convex N f) (cap : i ≤ N) : ∃ p, support N f i p := by
  obtain ⟨p,l,_,r,_⟩ := sandwich (delta f (i-1)) 0 (delta f i) 0 (0 < i) False (i < N) False
    (fun lo hi => deltaMono cv (by omega) hi) (by tauto) (by tauto) (by tauto)
  exact ⟨p,neighborSupport cv cap l r⟩
lemma supportConvex {N : ℕ} {f : Fn} (all : ∀ i ≤ N, ∃ p, support N f i p) : convex N f := by
  intro j hj
  obtain ⟨p,hp⟩ := all (j+1) (by omega)
  have l := supportLeft (by omega) hp (by omega)
  have r := supportRight hp (by omega)
  simpa using l.trans r
lemma splitSupport {N i : ℕ} {f g : Fn} {p : ℤ} (cf : convex N f) (cg : convex N g) (hi : i ≤ N)
    (hp : support N (fun j => f j+g j) i p) :
    ∃ q, support N f i q ∧ support N g i (p-q) := by
  have l (pos : 0 < i) := supportLeft hi hp pos
  have r (cap : i < N) := supportRight hp cap
  obtain ⟨q,fl,gu,fu,gl⟩ := sandwich (delta f (i-1)) (p-delta g i) (delta f i) (p-delta g (i-1))
    (0 < i) (i < N) (i < N) (0 < i)
    (fun _ h => deltaMono cf (by omega) h)
    (fun h _ => by have H := l h;unfold delta at *;linarith)
    (fun h _ => by have H := r h;unfold delta at *;linarith)
    (fun h _ => by have H := deltaMono cg (show i-1 ≤ i by omega) h;omega)
  exact ⟨q,neighborSupport cf hi fl fu,neighborSupport cg hi (fun h => by have := gl h;omega)
    (fun h => by have := gu h;omega)⟩
lemma minInterval {N : ℕ} {f : Fn} (cv : convex N f) {l j r : ℕ} {p : ℤ} (lc : l ≤ j) (rc : j ≤ r) (hi : r ≤ N)
    (sl : support N f l p) (sr : support N f r p) : support N f j p := by
  apply neighborSupport cv (by omega)
  · intro pos
    rcases eq_or_lt_of_le rc with rfl|lt
    · exact supportLeft hi sr pos
    · exact (deltaMono cv (show j-1 ≤ r-1 by omega) (by omega)).trans (supportLeft hi sr (by omega))
  · intro small
    exact (supportRight sl (by omega)).trans (deltaMono cv lc small)
end PEqualNP.Outside.L_lib_2521_aux

namespace PEqualNP.Outside.L_lib_2521_aux
variable {α : Type*} [DecidableEq α]
abbrev Cost (α : Type*) := Finset α → ℤ
def adjusted (f : Cost α) (p : ℤ) (s : Finset α) := f s-p*(s.card:ℤ)
def least (U : Finset α) (f : Cost α) (p : ℤ) (s : Finset α) :=
  s⊆U ∧ ∀ t⊆U, adjusted f p s ≤ adjusted f p t
def ranks (U : Finset α) (f : Cost α) (k : ℕ) (s : Finset α) :=
  s⊆U ∧ s.card=k ∧ ∀ t⊆U, t.card=k → f s ≤ f t
lemma existsRank (U : Finset α) (f : Cost α) {k : ℕ} (cap : k ≤ U.card) : ∃ s, ranks U f k s := by
  classical
  obtain ⟨s,mem,low⟩ := Finset.exists_min_image (U.powersetCard k) f (Finset.powersetCard_nonempty.mpr cap)
  obtain ⟨sub,eq⟩ := Finset.mem_powersetCard.mp mem
  exact ⟨s,sub,eq,fun t ht tk => low t (Finset.mem_powersetCard.mpr ⟨ht,tk⟩)⟩
structure Profile (U : Finset α) (f : Cost α) where
  atRank : Fn
  low : ∀ s⊆U, atRank s.card ≤ f s
  hit : ∀ k ≤ U.card, ∃ s⊆U, s.card=k ∧ f s=atRank k
noncomputable def chosenProfile (U : Finset α) (f : Cost α) : Profile U f := by
  classical
  let v (k : ℕ) := if h : k ≤ U.card then f (Classical.choose (existsRank U f h)) else 0
  refine ⟨v,?_,?_⟩
  · intro s hs
    have h := Finset.card_le_card hs
    simp only [v,dif_pos h]
    exact (Classical.choose_spec (existsRank U f h)).2.2 s hs rfl
  · intro k hk
    obtain ⟨sub,eq,_⟩ := Classical.choose_spec (existsRank U f hk)
    exact ⟨_,sub,eq,by simp [v,hk]⟩
lemma profRank {U : Finset α} {f : Cost α} (F : Profile U f) {s : Finset α} (hs : s⊆U) :
    ranks U f s.card s ↔ f s=F.atRank s.card := by
  constructor
  · intro o
    obtain ⟨x,hx,card,z⟩ := F.hit s.card (Finset.card_le_card hs)
    exact le_antisymm ((o.2.2 _ hx card).trans_eq z) (F.low s hs)
  · exact fun h => ⟨hs,rfl,fun t sub eq => h.trans_le (eq ▸ F.low t sub)⟩
lemma profLeast {U : Finset α} {f : Cost α} (F : Profile U f) {p : ℤ} {s : Finset α} (hs : s⊆U) :
    least U f p s ↔ f s=F.atRank s.card ∧ support U.card F.atRank s.card p := by
  constructor
  · intro h
    have opt : ranks U f s.card s := by
      refine ⟨hs,rfl,?_⟩
      intro t ht eq
      have w := h.2 t ht
      simpa only [adjusted,eq,sub_le_sub_iff_right] using w
    have z := (profRank F hs).mp opt
    refine ⟨z,?_⟩
    intro j hj
    obtain ⟨x,hx,card,ex⟩ := F.hit j hj
    have w := h.2 _ hx
    simpa only [adjusted,z,card,ex,tilt] using w
  · rintro ⟨z,sup⟩
    refine ⟨hs,?_⟩
    intro t ht
    have w := sup t.card (Finset.card_le_card ht)
    have l := F.low t ht
    unfold adjusted
    unfold tilt at w
    rw [z]
    linarith
def bracket (U : Finset α) (f : Cost α) (O : Finset α → Prop) (p : ℤ) (s : Finset α) :=
  ∀ A, O A → ∃ X Y, least U f p X ∧ least U f p Y ∧
    (X∩A).card ≤ (s∩A).card ∧ (s∩A).card ≤ (Y∩A).card
structure Model (U : Finset α) (f : Cost α) (O : Finset α → Prop) extends Profile U f where
  curved : convex U.card atRank
  inside : ∀ A, O A → A⊆U
  box : ∀ p s, s⊆U → bracket U f O p s → least U f p s
noncomputable def transfer {U : Finset α} {f g : Cost α} {O P : Finset α → Prop} (M : Model U f O)
    (eq : ∀ s⊆U, f s=g s) (obs : ∀ A, O A ↔ P A) : Model U g P := by
  have ex (p : ℤ) (s : Finset α) : least U f p s ↔ least U g p s := by
    constructor <;> rintro ⟨sub,mini⟩ <;> refine ⟨sub,?_⟩ <;> intro t ht <;>
      simpa only [adjusted,eq s sub,eq t ht] using mini t ht
  refine ⟨⟨M.atRank,fun s hs => (M.low s hs).trans_eq (eq _ hs),?_⟩,M.curved,fun A h => M.inside A ((obs A).mpr h),?_⟩
  · intro k hk
    obtain ⟨s,hs,e,z⟩ := M.hit k hk
    exact ⟨s,hs,e,(eq _ hs).symm.trans z⟩
  · intro p s hs h
    apply (ex p s).mp
    apply M.box p s hs
    intro A hA
    obtain ⟨x,y,l,r,b⟩ := h A ((obs A).mp hA)
    exact ⟨x,y,(ex p x).mpr l,(ex p y).mpr r,b⟩
end PEqualNP.Outside.L_lib_2521_aux

namespace PEqualNP.Outside.L_lib_2521_aux
variable {α : Type*} [DecidableEq α]
def singleObs (U A : Finset α) := ∃ i ∈ U, A = {i}
noncomputable def constantModel (U : Finset α) (c : ℤ) : Model U (fun _ => c) (singleObs U) := by
  classical
  refine ⟨⟨fun _ => c,fun _ _ => le_rfl,?_⟩,?_,?_,?_⟩
  · intro k hk
    obtain ⟨s,hs,eq⟩ := Finset.exists_subset_card_eq hk
    exact ⟨s,hs,eq,rfl⟩
  · intro j _
    exact le_rfl
  · rintro _ ⟨i,hi,rfl⟩
    exact Finset.singleton_subset_iff.mpr hi
  · intro p s hs hb
    rcases lt_trichotomy p 0 with neg|rfl|pos
    · have empty (z : Finset α) (hz : least U (fun _ => c) p z) : z = ∅ := by
        by_contra ne
        have card : 0 < (z.card : ℤ) := by exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ne)
        have w := hz.2 ∅ (Finset.empty_subset _)
        simp only [adjusted,Finset.card_empty,Nat.cast_zero,mul_zero,sub_zero] at w
        have := mul_neg_of_neg_of_pos neg card
        omega
      have es : s = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨x,y,_,hy,_,right⟩ := hb {i} ⟨i,hs hi,rfl⟩
        simp [empty y hy,Finset.inter_singleton_of_mem hi] at right
      subst s
      refine ⟨Finset.empty_subset _,?_⟩
      intro t _
      simp only [adjusted,Finset.card_empty,Nat.cast_zero,mul_zero,sub_zero]
      have := mul_nonpos_of_nonpos_of_nonneg neg.le (show 0 ≤ (t.card : ℤ) by positivity)
      omega
    · exact ⟨hs,fun t _ => by simp [adjusted]⟩
    · have full (z : Finset α) (hz : least U (fun _ => c) p z) : z = U := by
        by_contra ne
        have card : (z.card : ℤ) < (U.card : ℤ) := by
          exact_mod_cast Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hz.1,ne⟩)
        have w := hz.2 U Finset.Subset.rfl
        simp only [adjusted] at w
        have := mul_lt_mul_of_pos_left card pos
        omega
      have es : s = U := by
        apply Finset.Subset.antisymm hs
        intro i hi
        by_contra absent
        obtain ⟨x,y,hx,_,left,_⟩ := hb {i} ⟨i,hi,rfl⟩
        simp [full x hx,Finset.inter_singleton_of_mem hi,Finset.inter_singleton_of_notMem absent] at left
      subst s
      refine ⟨Finset.Subset.rfl,?_⟩
      intro t ht
      have card : (t.card : ℤ) ≤ (U.card : ℤ) := by exact_mod_cast Finset.card_le_card ht
      have := mul_le_mul_of_nonneg_left card pos.le
      simp only [adjusted]
      omega
end PEqualNP.Outside.L_lib_2521_aux

namespace PEqualNP.Outside.L_lib_2521_aux
variable {α : Type*} [DecidableEq α]
def charged (f : Cost α) (g : Fn) (s : Finset α) := f s + g s.card
lemma chargeIdentity (f : Cost α) (g : Fn) (p q : ℤ) (s : Finset α) :
    adjusted (charged f g) p s = adjusted f q s + tilt g (p-q) s.card := by
  unfold adjusted charged tilt
  ring
lemma chargeCombine {U : Finset α} {f : Cost α} {g : Fn} {p q : ℤ} {s : Finset α}
    (hs : least U f q s) (hg : support U.card g s.card (p-q)) : least U (charged f g) p s := by
  refine ⟨hs.1,?_⟩
  intro t ht
  rw [chargeIdentity f g p q s,chargeIdentity f g p q t]
  exact add_le_add (hs.2 t ht) (hg t.card (Finset.card_le_card ht))
lemma chargeSeparate {U : Finset α} {f : Cost α} {g : Fn} {p q : ℤ} {x z : Finset α}
    (xf : least U f q x) (xg : support U.card g x.card (p-q)) (hz : least U (charged f g) p z) :
    least U f q z ∧ support U.card g z.card (p-q) := by
  have w := hz.2 x xf.1
  rw [chargeIdentity f g p q z,chargeIdentity f g p q x] at w
  have fl := xf.2 z hz.1
  have gl := xg z.card (Finset.card_le_card hz.1)
  exact ⟨⟨hz.1,fun t ht => (show adjusted f q z ≤ adjusted f q x by omega).trans (xf.2 t ht)⟩,
    fun j hj => (show tilt g (p-q) z.card ≤ tilt g (p-q) x.card by omega).trans (xg j hj)⟩
noncomputable def charge {U : Finset α} {f : Cost α} {O : Finset α → Prop} (M : Model U f O)
    (g : Fn) (cg : convex U.card g) : Model U (charged f g) (fun A => O A ∨ A=U) := by
  let F : Profile U (charged f g) := {
    atRank := fun j => M.atRank j + g j
    low := fun s hs => add_le_add (M.low s hs) (le_refl (g s.card))
    hit := by
      intro k hk
      obtain ⟨s,hs,c,z⟩ := M.hit k hk
      exact ⟨s,hs,c,by simp only [charged,c,z]⟩ }
  refine ⟨F,?_,?_,?_⟩
  · intro j hj
    have h := M.curved j hj
    have h' := cg j hj
    change delta (fun j => M.atRank j + g j) j ≤ _
    change _ ≤ delta (fun j => M.atRank j + g j) (j+1)
    simp only [delta] at *
    omega
  · rintro A (ha|rfl)
    · exact M.inside _ ha
    · exact Finset.Subset.rfl
  · intro p s hs hb
    obtain ⟨x,y,hx,hy,lc,rc⟩ := hb U (Or.inr rfl)
    rw [Finset.inter_eq_left.mpr hx.1,Finset.inter_eq_left.mpr hs] at lc
    rw [Finset.inter_eq_left.mpr hy.1,Finset.inter_eq_left.mpr hs] at rc
    obtain ⟨xm,xsup⟩ := (profLeast F hx.1).mp hx
    change f x + g x.card = M.atRank x.card + g x.card at xm
    obtain ⟨q,fx,gx⟩ := splitSupport M.curved cg (Finset.card_le_card hx.1) xsup
    have xf := (profLeast M.toProfile hx.1).mpr ⟨by omega,fx⟩
    have sep := fun z (hz : least U (charged f g) p z) => chargeSeparate xf gx hz
    apply chargeCombine (q:=q)
    · apply M.box q s hs
      intro A obs
      obtain ⟨u,v,hu,hv,b⟩ := hb A (Or.inl obs)
      exact ⟨u,v,(sep u hu).1,(sep v hv).1,b⟩
    · exact minInterval cg lc rc (Finset.card_le_card hy.1) gx (sep y hy).2
end PEqualNP.Outside.L_lib_2521_aux

namespace PEqualNP.Outside.L_lib_2521_aux
variable {α : Type*} [DecidableEq α]
def separate (U W : Finset α) (f g : Cost α) (s : Finset α) := f (s∩U) + g (s∩W)
lemma splitSet {s U W : Finset α} (hs : s ⊆ U∪W) : (s∩U)∪(s∩W) = s := by
  ext i
  simp only [Finset.mem_union,Finset.mem_inter]
  constructor
  · tauto
  · intro hi
    have := Finset.mem_union.mp (hs hi)
    tauto
lemma splitCard {s U W : Finset α} (D : Disjoint U W) (hs : s ⊆ U∪W) :
    (s∩U).card + (s∩W).card = s.card := by
  rw [←Finset.card_union_of_disjoint (D.mono Finset.inter_subset_right Finset.inter_subset_right),splitSet hs]
lemma joinL {a b U W : Finset α} (D : Disjoint U W) (ha : a⊆U) (hb : b⊆W) : (a∪b)∩U=a := by
  ext i
  simp only [Finset.mem_inter,Finset.mem_union]
  constructor
  · rintro ⟨h,hu⟩
    rcases h with h|h
    · exact h
    · exact (Finset.disjoint_left.mp D hu (hb h)).elim
  · exact fun h => ⟨Or.inl h,ha h⟩
lemma joinR {a b U W : Finset α} (D : Disjoint U W) (ha : a⊆U) (hb : b⊆W) : (a∪b)∩W=b := by
  rw [Finset.union_comm]
  exact joinL D.symm hb ha
lemma joinVal {a b U W : Finset α} (D : Disjoint U W) (ha : a⊆U) (hb : b⊆W) (f g : Cost α) :
    separate U W f g (a∪b)=f a+g b := by simp only [separate,joinL D ha hb,joinR D ha hb]
lemma splitAdjusted {s U W : Finset α} (D : Disjoint U W) (hs : s ⊆ U∪W) (f g : Cost α) (p : ℤ) :
    adjusted (separate U W f g) p s = adjusted f p (s∩U) + adjusted g p (s∩W) := by
  unfold adjusted separate
  rw [←splitCard D hs,Nat.cast_add]
  ring
lemma splitLeast {s U W : Finset α} {f g : Cost α} {p : ℤ} (D : Disjoint U W) (hs : s⊆U∪W) :
    least (U∪W) (separate U W f g) p s ↔ least U f p (s∩U) ∧ least W g p (s∩W) := by
  constructor
  · intro h
    constructor
    · refine ⟨Finset.inter_subset_right,?_⟩
      intro t ht
      have right : s∩W ⊆ W := Finset.inter_subset_right
      have sub := Finset.union_subset_union ht right
      have l := h.2 (t∪(s∩W)) sub
      rw [splitAdjusted D hs,splitAdjusted D sub,joinL D ht right,joinR D ht right] at l
      omega
    · refine ⟨Finset.inter_subset_right,?_⟩
      intro t ht
      have left : s∩U ⊆ U := Finset.inter_subset_right
      have sub := Finset.union_subset_union left ht
      have l := h.2 ((s∩U)∪t) sub
      rw [splitAdjusted D hs,splitAdjusted D sub,joinL D left ht,joinR D left ht] at l
      omega
  · rintro ⟨l,r⟩
    refine ⟨hs,?_⟩
    intro t ht
    rw [splitAdjusted D hs,splitAdjusted D ht]
    exact add_le_add (l.2 _ Finset.inter_subset_right) (r.2 _ Finset.inter_subset_right)
lemma observeInter {A U : Finset α} (h : A⊆U) (s : Finset α) : (s∩U)∩A=s∩A := by
  rw [Finset.inter_assoc,Finset.inter_eq_right.mpr h]
lemma splitBox {U W : Finset α} {f g : Cost α} {O P : Finset α → Prop} (D : Disjoint U W)
    (M : Model U f O) (N : Model W g P) (p : ℤ) (s : Finset α) (hs : s⊆U∪W)
    (h : bracket (U∪W) (separate U W f g) (fun A => O A ∨ P A) p s) :
    least (U∪W) (separate U W f g) p s := by
  apply (splitLeast D hs).mpr
  constructor
  · apply M.box _ _ Finset.inter_subset_right
    intro A obs
    obtain ⟨x,y,l,r,bd⟩ := h A (Or.inl obs)
    refine ⟨x∩U,y∩U,((splitLeast D l.1).mp l).1,((splitLeast D r.1).mp r).1,?_⟩
    simpa only [observeInter (M.inside A obs)] using bd
  · apply N.box _ _ Finset.inter_subset_right
    intro A obs
    obtain ⟨x,y,l,r,bd⟩ := h A (Or.inr obs)
    refine ⟨x∩W,y∩W,((splitLeast D l.1).mp l).2,((splitLeast D r.1).mp r).2,?_⟩
    simpa only [observeInter (N.inside A obs)] using bd
end PEqualNP.Outside.L_lib_2521_aux

namespace PEqualNP.Outside.L_lib_2521_aux
variable {α : Type*} [DecidableEq α]
lemma pairPrice {m n i j : ℕ} {f g : Fn} (cf : convex m f) (cg : convex n g)
    (hi : i ≤ m) (hj : j ≤ n)
    (best : ∀ a ≤ m, ∀ b ≤ n, a+b=i+j → f i+g j ≤ f a+g b) :
    ∃ p, support m f i p ∧ support n g j p := by
  obtain ⟨p,fl,gl,fr,gr⟩ := sandwich (delta f (i-1)) (delta g (j-1)) (delta f i) (delta g j)
    (0 < i) (0 < j) (i < m) (j < n)
    (fun _ h => deltaMono cf (by omega) h)
    (fun l h => by
      have w := best (i-1) (by omega) (j+1) (by omega) (by omega)
      have eq : i-1+1=i := by omega
      simp only [delta,eq]
      omega)
    (fun l h => by
      have w := best (i+1) (by omega) (j-1) (by omega) (by omega)
      have eq : j-1+1=j := by omega
      simp only [delta,eq]
      omega)
    (fun _ h => deltaMono cg (by omega) h)
  exact ⟨p,neighborSupport cf hi fl fr,neighborSupport cg hj gl gr⟩
lemma mergePrice {U W : Finset α} {f g : Cost α} {O P : Finset α → Prop} (D : Disjoint U W)
    (M : Model U f O) (N : Model W g P) (s : Finset α) (opt : ranks (U∪W) (separate U W f g) s.card s) :
    ∃ p, least (U∪W) (separate U W f g) p s := by
  let x := s∩U
  let y := s∩W
  have hx : x⊆U := Finset.inter_subset_right
  have hy : y⊆W := Finset.inter_subset_right
  have e : x.card+y.card=s.card := splitCard D opt.1
  have compete (a : ℕ) (ac : a ≤ U.card) (b : ℕ) (bc : b ≤ W.card) (ab : a+b=x.card+y.card) :
      f x + g y ≤ M.atRank a + N.atRank b := by
    obtain ⟨u,hu,cu,vu⟩ := M.hit a ac
    obtain ⟨v,hv,cv,vv⟩ := N.hit b bc
    have card : (u∪v).card = s.card := by
      rw [Finset.card_union_of_disjoint (D.mono hu hv),cu,cv,ab,e]
    have z := opt.2.2 (u∪v) (Finset.union_subset_union hu hv) card
    rw [joinVal D hu hv,vu,vv] at z
    exact z
  have xl := M.low x hx
  have yl := N.low y hy
  have same := compete _ (Finset.card_le_card hx) _ (Finset.card_le_card hy) rfl
  have ex : f x = M.atRank x.card := by omega
  have ey : g y = N.atRank y.card := by omega
  obtain ⟨p,px,py⟩ := pairPrice M.curved N.curved (Finset.card_le_card hx) (Finset.card_le_card hy)
    (fun a ac b bc h => by simpa only [←ex,←ey] using compete a ac b bc h)
  exact ⟨p,(splitLeast D opt.1).mpr ⟨(profLeast M.toProfile hx).mpr ⟨ex,px⟩,
    (profLeast N.toProfile hy).mpr ⟨ey,py⟩⟩⟩
noncomputable def merge {U W : Finset α} {f g : Cost α} {O P : Finset α → Prop} (D : Disjoint U W)
    (M : Model U f O) (N : Model W g P) : Model (U∪W) (separate U W f g) (fun A => O A ∨ P A) := by
  let F := chosenProfile (U∪W) (separate U W f g)
  refine ⟨F,?_,?_,splitBox D M N⟩
  · apply supportConvex
    intro k hk
    obtain ⟨s,hs,cs,eq⟩ := F.hit k hk
    subst k
    obtain ⟨p,hp⟩ := mergePrice D M N s ((profRank F hs).mpr eq)
    exact ⟨p,((profLeast F hs).mp hp).2⟩
  · rintro A (ha|ha)
    · exact (M.inside A ha).trans Finset.subset_union_left
    · exact (N.inside A ha).trans Finset.subset_union_right
end PEqualNP.Outside.L_lib_2521_aux

namespace PEqualNP.Outside.L_lib_2521_aux
variable {α : Type*} [DecidableEq α]
def familyVal (C : Finset (Finset α)) (g : Finset α → Fn) (s : Finset α) : ℤ :=
  ∑ A ∈ C, g A (s∩A).card
def observes (U : Finset α) (C : Finset (Finset α)) (A : Finset α) := A∈C ∨ singleObs U A
def laminar (C : Finset (Finset α)) := ∀ A∈C, ∀ B∈C, A⊆B ∨ B⊆A ∨ Disjoint A B
def priced (C : Finset (Finset α)) (g : Finset α → Fn) := ∀ A∈C, convex A.card (g A)
lemma obsInside {U : Finset α} {C : Finset (Finset α)} (sub : ∀ A∈C,A⊆U) :
    ∀ A, observes U C A → A⊆U := by
  rintro A (h|⟨i,hi,rfl⟩)
  · exact sub _ h
  · exact Finset.singleton_subset_iff.mpr hi
noncomputable def widen {U : Finset α} {f : Cost α} {O P : Finset α → Prop}
    (M : Model U f O) (more : ∀ A, O A → P A) (sub : ∀ A, P A → A⊆U) : Model U f P := by
  refine ⟨M.toProfile,M.curved,sub,?_⟩
  intro p s hs h
  exact M.box _ _ hs (fun A ha => h A (more A ha))
lemma lamSub {C D : Finset (Finset α)} (lam : laminar C) (sub : D⊆C) : laminar D :=
  fun A ha B hb => lam A (sub ha) B (sub hb)
lemma priceSub {C D : Finset (Finset α)} {g : Finset α → Fn} (cv : priced C g) (sub : D⊆C) : priced D g :=
  fun A ha => cv A (sub ha)
lemma partitionVal (B W : Finset α) (C : Finset (Finset α)) (g : Finset α → Fn)
    (out : ∀ A∈C, ¬A⊆B → A⊆W) (s : Finset α) :
    separate B W (familyVal (C.filter (·⊆B)) g) (familyVal (C.filter (fun A => ¬A⊆B)) g) s = familyVal C g s := by
  classical
  unfold separate familyVal
  have e₁ : (∑ A ∈ C.filter (·⊆B), g A ((s∩B)∩A).card) = ∑ A ∈ C.filter (·⊆B), g A (s∩A).card := by
    apply Finset.sum_congr rfl
    intro A h
    rw [observeInter (Finset.mem_filter.mp h).2]
  have e₂ : (∑ A ∈ C.filter (fun A => ¬A⊆B), g A ((s∩W)∩A).card) = ∑ A ∈ C.filter (fun A => ¬A⊆B), g A (s∩A).card := by
    apply Finset.sum_congr rfl
    intro A h
    obtain ⟨ha,no⟩ := Finset.mem_filter.mp h
    rw [observeInter (out A ha no)]
  rw [e₁,e₂]
  exact Finset.sum_filter_add_sum_filter_not _ _ _
lemma splitObs {B W U : Finset α} (un : B∪W=U) (C : Finset (Finset α)) (A : Finset α) :
    (observes B (C.filter (·⊆B)) A ∨ observes W (C.filter (fun X => ¬X⊆B)) A) ↔ observes U C A := by
  classical
  subst U
  simp only [observes,singleObs,Finset.mem_filter,Finset.mem_union]
  constructor
  · rintro ((⟨h,_⟩|⟨i,b,rfl⟩)|(⟨h,_⟩|⟨i,w,rfl⟩))
    · exact Or.inl h
    · exact Or.inr ⟨i,Or.inl b,rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨i,Or.inr w,rfl⟩
  · rintro (h|⟨i,b|w,rfl⟩)
    · by_cases sub : A⊆B
      · exact Or.inl (Or.inl ⟨h,sub⟩)
      · exact Or.inr (Or.inl ⟨h,sub⟩)
    · exact Or.inl (Or.inr ⟨_,b,rfl⟩)
    · exact Or.inr (Or.inr ⟨_,w,rfl⟩)
end PEqualNP.Outside.L_lib_2521_aux

namespace PEqualNP.Outside.L_lib_2521_aux
variable {α : Type*} [DecidableEq α]
lemma forestExists (g : Finset α → Fn) (N : ℕ) : ∀ (U : Finset α) (C : Finset (Finset α)),
    U.card + C.card ≤ N → (∀ A∈C, A⊆U) → laminar C → priced C g →
    Nonempty (Model U (familyVal C g) (observes U C)) := by
  classical
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro U C lim sub lam cv
    by_cases root : U∈C
    · have small := Finset.card_erase_lt_of_mem root
      have incl : C.erase U ⊆ C := Finset.erase_subset _ _
      obtain ⟨M⟩ := ih (U.card+(C.erase U).card) (by omega) U (C.erase U) le_rfl
        (fun A ha => sub A (incl ha)) (lamSub lam incl) (priceSub cv incl)
      refine ⟨transfer (charge M (g U) (cv U root)) ?_ ?_⟩
      · intro s hs
        have w := Finset.sum_erase_add C (fun A => g A (s∩A).card) root
        simpa only [charged,familyVal,Finset.inter_eq_left.mpr hs] using w
      · intro A
        simp only [observes,Finset.mem_erase]
        by_cases e : A=U
        · subst A
          simp [root]
        · tauto
    · by_cases active : ∃ A∈C, A.Nonempty
      · obtain ⟨A,hA,nonempty⟩ := active
        obtain ⟨B,hB,maximal⟩ := Finset.exists_max_image C Finset.card ⟨A,hA⟩
        have pos : 0 < B.card := (Finset.card_pos.mpr nonempty).trans_le (maximal A hA)
        have bu := sub B hB
        have blt : B.card < U.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨bu,fun eq => root (eq ▸ hB)⟩)
        let W := U \ B
        have wu : B∪W=U := Finset.union_sdiff_of_subset bu
        have dis : Disjoint B W := Finset.disjoint_sdiff
        have wcard : W.card=U.card-B.card := Finset.card_sdiff_of_subset bu
        let L := C.filter (·⊆B)
        let R := C.filter (fun A => ¬A⊆B)
        have out (T : Finset α) (ht : T∈C) (no : ¬T⊆B) : T⊆W := by
          apply Finset.subset_sdiff.mpr
          refine ⟨sub T ht,?_⟩
          rcases lam T ht B hB with l|r|d
          · exact (no l).elim
          · have eq := Finset.eq_of_subset_of_card_le r (maximal T ht)
            exact (no (eq ▸ Finset.Subset.rfl)).elim
          · exact d
        have li : L⊆C := Finset.filter_subset _ _
        have ri : R⊆C := Finset.filter_subset _ _
        have lc := Finset.card_le_card li
        have rc := Finset.card_le_card ri
        obtain ⟨M⟩ := ih (B.card+L.card) (by omega) B L le_rfl
          (fun _ h => (Finset.mem_filter.mp h).2) (lamSub lam li) (priceSub cv li)
        obtain ⟨P⟩ := ih (W.card+R.card) (by omega) W R le_rfl
          (fun T h => out T (ri h) (Finset.mem_filter.mp h).2) (lamSub lam ri) (priceSub cv ri)
        have merged := merge dis M P
        have adjustedModel := transfer merged (g:=familyVal C g) (P:=observes U C)
          (fun s _ => partitionVal B W C g out s) (splitObs wu C)
        exact ⟨wu ▸ adjustedModel⟩
      · have zero (A : Finset α) (h : A∈C) : A=∅ := by
          by_contra ne
          exact active ⟨A,h,Finset.nonempty_iff_ne_empty.mpr ne⟩
        let c := familyVal C g ∅
        have M := widen (constantModel U c) (P:=observes U C)
          (fun _ h => Or.inr h) (obsInside sub)
        refine ⟨transfer M ?_ (fun _ => Iff.rfl)⟩
        intro s _
        change (∑ A ∈ C, g A ((∅ : Finset α)∩A).card) = ∑ A ∈ C, g A (s∩A).card
        apply Finset.sum_congr rfl
        intro A ha
        simp [zero A ha]
end PEqualNP.Outside.L_lib_2521_aux

namespace PEqualNP.Outside.L_lib_2521_aux
variable {α : Type*} [DecidableEq α]
lemma rankBox {U : Finset α} {f : Cost α} {O : Finset α → Prop} (M : Model U f O)
    (s : Finset α) (hs : s⊆U)
    (h : ∀ A, O A → ∃ X Y, ranks U f s.card X ∧ ranks U f s.card Y ∧
      (X∩A).card ≤ (s∩A).card ∧ (s∩A).card ≤ (Y∩A).card) : ranks U f s.card s := by
  obtain ⟨p,hp⟩ := someSupport M.curved (Finset.card_le_card hs)
  have lift (x : Finset α) (r : ranks U f s.card x) : least U f p x := by
    have c := r.2.1
    apply (profLeast M.toProfile r.1).mpr
    exact ⟨(profRank M.toProfile r.1).mp (by simpa only [c] using r),by simpa only [c] using hp⟩
  have z := M.box p s hs (by
    intro A obs
    obtain ⟨x,y,l,r,bd⟩ := h A obs
    exact ⟨x,y,lift x l,lift y r,bd⟩)
  exact (profRank M.toProfile hs).mpr ((profLeast M.toProfile hs).mp z).1
end PEqualNP.Outside.L_lib_2521_aux

open PEqualNP.Outside.L_lib_2521_aux

theorem PEqualNP.Outside.L_lib_2521 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n k : Nat, ∀ (C : Finset (Finset (Fin n))) (g : Finset (Fin n) → Nat → Int),
  (∀ A ∈ C, ∀ B ∈ C, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) →
  (∀ A ∈ C, ∀ j : Nat, j+2 ≤ A.card →
    g A (j+1) - g A j ≤ g A (j+2) - g A (j+1)) →
  let val := fun S : Finset (Fin n) => ∑ A ∈ C, g A (S ∩ A).card
  let opt := fun S : Finset (Fin n) =>
    S.card = k ∧ ∀ T : Finset (Fin n), T.card = k → val S ≤ val T
  ∀ S : Finset (Fin n), opt S ↔ S.card = k ∧ ∀ A ∈ C ∪ (Finset.univ.image (fun i : Fin n => ({i} : Finset (Fin n)))),
    ∃ X Y : Finset (Fin n), opt X ∧ opt Y ∧
      (X ∩ A).card ≤ (S ∩ A).card ∧ (S ∩ A).card ≤ (Y ∩ A).card) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro n k C g lam cv
  dsimp only
  intro s
  constructor
  · intro h
    exact ⟨h.1,fun _ _ => ⟨s,s,h,h,le_rfl,le_rfl⟩⟩
  · rintro ⟨size,boxes⟩
    subst k
    let U := (Finset.univ : Finset (Fin n))
    obtain ⟨M⟩ := forestExists g (U.card+C.card) U C le_rfl (fun _ _ => Finset.subset_univ _)
      lam (fun A ha j hj => cv A ha j hj)
    have convertOpt (x : Finset (Fin n)) :
        (x.card = s.card ∧ ∀ t : Finset (Fin n), t.card=s.card → familyVal C g x ≤ familyVal C g t) ↔
        ranks U (familyVal C g) s.card x := by
      constructor
      · rintro ⟨card,minimal⟩
        exact ⟨Finset.subset_univ _,card,fun t _ eq => minimal t eq⟩
      · rintro ⟨_,card,minimal⟩
        exact ⟨card,fun t eq => minimal t (Finset.subset_univ _) eq⟩
    refine (convertOpt s).mpr ?_
    apply rankBox M s (Finset.subset_univ _)
    intro A obs
    have mem : A ∈ C ∪ Finset.univ.image (fun i : Fin n => ({i} : Finset (Fin n))) := by
      apply Finset.mem_union.mpr
      rcases obs with ha|⟨i,hi,rfl⟩
      · exact Or.inl ha
      · exact Or.inr (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
    obtain ⟨x,y,l,r,bd⟩ := boxes A mem
    exact ⟨x,y,(convertOpt x).mp l,(convertOpt y).mp r,bd⟩
