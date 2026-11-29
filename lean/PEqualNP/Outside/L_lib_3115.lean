import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3115

open Finset
noncomputable section

variable {V Q : Type} [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q]
variable {a r : Nat}
abbrev Row (s : (Fin a × Fin r) ↪ V) (i : Fin a) : Set V :=
  Set.range (fun j => s (i,j))
abbrev Sites (s : (Fin a × Fin r) ↪ V) : Set V := Set.range s
abbrev Proper (H : SimpleGraph V) (c : V → Q) := ∀ v w, H.Adj v w → c v ≠ c w
abbrev Align (s : (Fin a × Fin r) ↪ V) (c : V → Q) :=
  (∀ i : Fin a, Function.Injective (fun j : Fin r => c (s (i,j)))) ∧
  ∀ i i' : Fin a, c '' Row s i = c '' Row s i'
def pal (s : (Fin a × Fin r) ↪ V) (c : V → Q) (i : Fin a) : Finset Q :=
  univ.image (fun j : Fin r => c (s (i,j)))
lemma mem_pal {s : (Fin a × Fin r) ↪ V} {c : V → Q} {i : Fin a} {t : Q} :
    t ∈ pal s c i ↔ ∃ j : Fin r, c (s (i,j)) = t := by simp [pal]
lemma coe_pal (s : (Fin a × Fin r) ↪ V) (c : V → Q) (i : Fin a) :
    (pal s c i : Set Q) = c '' Row s i := by ext; simp [pal,Row]
lemma pal_eq {s : (Fin a × Fin r) ↪ V} {c : V → Q} (al : Align s c) (i i' : Fin a) :
    pal s c i = pal s c i' := Finset.coe_injective (by rw [coe_pal,coe_pal,al.2 i i'])
lemma pal_card {s : (Fin a × Fin r) ↪ V} {c : V → Q} (al : Align s c) (i : Fin a) :
    (pal s c i).card = r := by simp [pal,Finset.card_image_of_injective _ (al.1 i)]
lemma recolor {H : SimpleGraph V} {c : V → Q} (hc : Proper H c) (x : V) (t : Q)
    (safe : ∀ y, H.Adj x y → c y ≠ t) : Proper H (Function.update c x t) := by
  intro u v huv
  by_cases hu : u=x
  · subst u
    have hv := huv.ne.symm
    simpa [hv] using (safe v huv).symm
  by_cases hv : v=x
  · subst v; simpa [hu] using (safe u huv.symm)
  simpa [hu,hv] using hc u v huv

lemma saturated {H : SimpleGraph V} {s : (Fin a × Fin r) ↪ V} (ha : 2 ≤ a)
    (rule : ∀ c : V → Q, Proper H c → Align s c) {c : V → Q} (hc : Proper H c)
    (i : Fin a) (j : Fin r) (t : Q) (hnt : c (s (i,j)) ≠ t) :
    ∃ y, H.Adj (s (i,j)) y ∧ c y = t := by
  classical
  by_contra! bad
  let x := s (i,j)
  let c' := Function.update c x t
  have good : Proper H c' := recolor hc x t bad
  have hhere : c' x = t := Function.update_self ..
  letI : Nontrivial (Fin a) := Fin.nontrivial_iff_two_le.mpr ha
  obtain ⟨i', hne⟩ := exists_ne i
  have away : ∀ k : Fin r, c' (s (i',k)) = c (s (i',k)) := by
    intro k; apply Function.update_of_ne
    intro h; exact hne (congrArg Prod.fst (s.injective h))
  have transfer : t ∈ pal s c i := by
    have tmem : t ∈ pal s c' i := mem_pal.mpr ⟨j,hhere⟩
    rw [pal_eq (rule c' good) i i'] at tmem
    obtain ⟨k,hk⟩ := mem_pal.mp tmem
    rw [pal_eq (rule c hc) i i']; exact mem_pal.mpr ⟨k,(away k).symm.trans hk⟩
  obtain ⟨k,hk⟩ := mem_pal.mp transfer
  have hkj : k ≠ j := fun h => hnt (h ▸ hk)
  have hx : s (i,k) ≠ x := fun h => hkj (congrArg Prod.snd (s.injective h))
  have old : c' (s (i,k)) = t := (Function.update_of_ne hx ..).trans hk
  exact hkj ((rule c' good).1 i (old.trans hhere.symm))

def edgeColors (c : V → Q) (e : Sym2 V) : Finset Q := (e.map c).toFinset
@[simp] lemma edgeColors_mk (c : V → Q) (x y : V) : edgeColors c s(x,y) = {c x,c y} := by
  simp [edgeColors,Sym2.toFinset_mk_eq]
noncomputable def bucket (H : SimpleGraph V) (c : V → Q) (P : Finset Q) : Finset (Sym2 V) := by
  classical exact H.edgeFinset.filter (fun e => edgeColors c e = P)
lemma mk_mem_bucket {H : SimpleGraph V} {c : V → Q} {P : Finset Q} {x y : V} :
    s(x,y) ∈ bucket H c P ↔ H.Adj x y ∧ {c x,c y}=P := by
  classical simp [bucket,SimpleGraph.mem_edgeFinset]
lemma orient_eq {c : V → Q} {x y x' y' : V} (hx : c x = c x') (hxy : c x' ≠ c y')
    (h : s(x,y) = s(x',y')) : x=x' ∧ y=y' := by
  rcases (Sym2.mk_eq_mk_iff (p:=(x,y)) (q:=(x',y'))).mp h with h | h
  · exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
  · exact (hxy (hx.symm.trans (congrArg c (congrArg Prod.fst h)))).elim

lemma pack {H : SimpleGraph V} {c : V → Q} {t u : Q} (htu : t ≠ u)
    (x : Fin a → V) (hinj : Function.Injective x) (hx : ∀ i, c (x i) = t)
    (neighbors : ∀ i, ∃ z, H.Adj (x i) z ∧ c z = u) :
    a ≤ (bucket H c {t,u}).card ∧
    ((bucket H c {t,u}).card ≤ a → ∀ i y z, H.Adj (x i) y → c y = u →
      H.Adj (x i) z → c z = u → y = z) := by
  classical
  choose y hy hcol using neighbors
  let F : Fin a → ↥(bucket H c {t,u}) := fun i =>
    ⟨s(x i,y i),mk_mem_bucket.mpr ⟨hy i,by rw [hx,hcol]⟩⟩
  have inj : Function.Injective F := by
    intro i j h
    exact hinj (orient_eq ((hx i).trans (hx j).symm) (by rw [hx,hcol]; exact htu)
      (congrArg Subtype.val h)).1
  have low := Fintype.card_le_of_injective F inj
  simp only [Fintype.card_fin,Fintype.card_coe] at low
  refine ⟨low,?_⟩
  intro le
  have onto : Function.Surjective F := ((Fintype.bijective_iff_injective_and_card F).mpr
    ⟨inj,by simpa using le_antisymm low le⟩).2
  have all : ∀ i v, H.Adj (x i) v → c v = u → v=y i := by
    intro i v hv hvu
    obtain ⟨j,hj⟩ := onto ⟨s(x i,v),mk_mem_bucket.mpr ⟨hv,by rw [hx,hvu]⟩⟩
    have hpair := orient_eq ((hx j).trans (hx i).symm) (by rw [hx,hvu]; exact htu)
      (congrArg Subtype.val hj)
    have hji := hinj hpair.1
    simpa [hji] using hpair.2.symm
  intro i v w hv hvu hw hwu
  exact (all i v hv hvu).trans (all i w hw hwu).symm

end

open Finset
noncomputable section
variable {V Q : Type} [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q]
variable {a r p : Nat}

lemma site_pack {H : SimpleGraph V} {s : (Fin a × Fin r) ↪ V} (ha : 2 ≤ a)
    (rule : ∀ c : V → Q, Proper H c → Align s c) {c : V → Q} (hc : Proper H c)
    (i₀ : Fin a) {t u : Q} (ht : t ∈ pal s c i₀) (htu : t ≠ u) :
    a ≤ (bucket H c {t,u}).card ∧
    ((bucket H c {t,u}).card ≤ a → ∀ i j y z, c (s (i,j)) = t →
      H.Adj (s (i,j)) y → c y = u → H.Adj (s (i,j)) z → c z = u → y=z) := by
  classical
  have al := rule c hc
  have h : ∀ i : Fin a, ∃ j : Fin r, c (s (i,j)) = t := by
    intro i; apply mem_pal.mp; rwa [pal_eq al i i₀]
  choose pos hp using h
  let x (i : Fin a) := s (i,pos i)
  have hi : Function.Injective x := fun _ _ e => congrArg Prod.fst (s.injective e)
  have q := pack htu x hi hp (fun i => saturated ha rule hc i (pos i) u (by rw [hp];exact htu))
  refine ⟨q.1,?_⟩
  intro le i j y z hj h1 h2 h3 h4
  have he : j = pos i := al.1 i (hj.trans (hp i).symm)
  subst j; exact q.2 le i y z h1 h2 h3 h4

lemma different_edge {H : SimpleGraph V} {s : (Fin a × Fin r) ↪ V} (ha : 2 ≤ a)
    (rule : ∀ c : V → Q, Proper H c → Align s c) {c : V → Q} (hc : Proper H c)
    (i₀ : Fin a) (j₀ : Fin r) {t u : Q} (htu : t ≠ u) :
    ∃ x y, H.Adj x y ∧ c x=t ∧ c y=u := by
  classical
  by_contra! h
  let f (x : V) := if c x=t then u else c x
  have hf : Proper H f := by
    intro x y hxy
    have h1 := h x y hxy
    have h2 := h y x hxy.symm
    have h3 := hc x y hxy
    dsimp [f]; split_ifs <;> grind
  have hn (x : V) : f x ≠ t := by dsimp [f]; split_ifs <;> grind
  obtain ⟨y,_,hy⟩ := saturated ha rule hf i₀ j₀ t (hn _)
  exact hn y hy

def pairPrice (A : Finset Q) (a : Nat) (P : Finset Q) : Nat := if P ⊆ Aᶜ then 1 else a

lemma sum_buckets {H : SimpleGraph V} {c : V → Q} (hc : Proper H c) :
    (by classical exact H.edgeFinset.card) =
      ∑ P ∈ (univ : Finset Q).powersetCard 2, (bucket H c P).card := by
  classical
  apply Finset.card_eq_sum_card_fiberwise (f:=edgeColors c)
  intro e
  induction e using Sym2.inductionOn with
  | _ x y =>
    intro he
    have hxy : H.Adj x y := SimpleGraph.mem_edgeFinset.mp he
    simp [Finset.mem_powersetCard,hc x y hxy]

lemma add_choose_two (m n : Nat) :
    (m+n).choose 2 = m.choose 2 + m*n + n.choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ,Nat.choose_succ_succ,Nat.choose_succ_succ,ih,Nat.mul_succ]
    simp only [Nat.choose_one_right, Nat.reduceSucc];omega

lemma price_sum (A : Finset Q) (a r p : Nat) (hA : A.card=r) (hQ : Fintype.card Q=r+p) :
    ∑ P ∈ (univ : Finset Q).powersetCard 2, pairPrice A a P =
      a*r*p+a*Nat.choose r 2+Nat.choose p 2 := by
  classical
  let U := (univ : Finset Q).powersetCard 2
  let O := Aᶜ.powersetCard 2
  have sub : O ⊆ U := by
    intro P h; exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp h).2⟩
  have hO : O.card = p.choose 2 := by simp [O,Finset.card_compl,hQ,hA]
  have hU : U.card = r.choose 2+r*p+p.choose 2 := by simp [U,hQ,add_choose_two]
  have hD : (U \ O).card = r.choose 2+r*p := by rw [card_sdiff_of_subset sub,hO,hU];omega
  have pO : ∀ P ∈ O, pairPrice A a P = 1 := fun P h => if_pos (mem_powersetCard.mp h).1
  have pD : ∀ P ∈ U \ O, pairPrice A a P = a := by
    intro P h; apply if_neg; intro hs
    exact (mem_sdiff.mp h).2 (mem_powersetCard.mpr ⟨hs,(mem_powersetCard.mp (mem_sdiff.mp h).1).2⟩)
  change ∑ P ∈ U, pairPrice A a P = _
  rw [← Finset.sum_sdiff sub]
  rw [Finset.sum_congr rfl pD,Finset.sum_congr rfl pO];simp [hO,hD];ring

lemma exact_buckets {H : SimpleGraph V} {s : (Fin a × Fin r) ↪ V} (ha : 2 ≤ a)
    (rule : ∀ c : V → Q, Proper H c → Align s c) {c : V → Q} (hc : Proper H c)
    (i₀ : Fin a) (j₀ : Fin r) (hQ : Fintype.card Q=r+p)
    (budget : (by classical exact H.edgeFinset.card) ≤ a*r*p+a*Nat.choose r 2+Nat.choose p 2)
    {t u : Q} (htu : t ≠ u) :
    (bucket H c {t,u}).card = pairPrice (pal s c i₀) a {t,u} := by
  classical
  let A := pal s c i₀
  let U := (univ : Finset Q).powersetCard 2
  have lower : ∀ P ∈ U, pairPrice A a P ≤ (bucket H c P).card := by
    intro P hP
    obtain ⟨v,w,hvw,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hP).2
    by_cases hv : v∈A
    · rw [pairPrice,if_neg (fun sub => (Finset.mem_compl.mp (sub (by simp : v∈({v,w}:Finset Q)))) hv)]
      exact (site_pack ha rule hc i₀ hv hvw).1
    by_cases hw : w∈A
    · rw [pairPrice,if_neg (fun sub => (Finset.mem_compl.mp (sub (by simp : w∈({v,w}:Finset Q)))) hw)]
      rw [Finset.pair_comm];exact (site_pack ha rule hc i₀ hw hvw.symm).1
    · have hs : ({v,w} : Finset Q) ⊆ Aᶜ := by
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
        · exact Finset.mem_compl.mpr hv
        · rw [Finset.mem_singleton] at hz;exact Finset.mem_compl.mpr (hz ▸ hw)
      rw [pairPrice,if_pos hs]
      obtain ⟨x,y,hxy,hx,hy⟩ := different_edge ha rule hc i₀ j₀ hvw
      exact Finset.card_pos.mpr ⟨s(x,y),mk_mem_bucket.mpr ⟨hxy,by rw [hx,hy]⟩⟩
  have hm : ({t,u}:Finset Q) ∈ U := by simp [U,mem_powersetCard,htu]
  apply le_antisymm _ (lower _ hm)
  by_contra! big
  have hh := Finset.sum_lt_sum lower ⟨_,hm,big⟩
  have hp := price_sum A a r p (pal_card (rule c hc) i₀) hQ
  have he := sum_buckets hc
  change ∑ P ∈ U, pairPrice A a P = _ at hp
  change _ = ∑ P ∈ U, (bucket H c P).card at he
  omega
end

open Finset
noncomputable section
variable {V Q : Type} [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q]
variable {a r p : Nat} {H : SimpleGraph V} {s : (Fin a × Fin r) ↪ V} {c : V → Q} {i₀ : Fin a}

lemma covered {t u : Q} (htu : t ≠ u) (x : Fin a → V) (hi : Function.Injective x)
    (hx : ∀ i, c (x i)=t) (h : ∀ i, ∃ z,H.Adj (x i) z ∧ c z=u)
    (le : (bucket H c {t,u}).card ≤ a) {v w : V} (hvw : H.Adj v w)
    (hvt : c v=t) (hwu : c w=u) : ∃ i, x i=v := by
  classical
  choose y hy hz using h
  let F : Fin a → ↥(bucket H c {t,u}) := fun i =>
    ⟨s(x i,y i),mk_mem_bucket.mpr ⟨hy i,by rw [hx,hz]⟩⟩
  have inj : Function.Injective F := by
    intro i j h
    exact hi (orient_eq ((hx i).trans (hx j).symm) (by rw [hx,hz];exact htu)
      (congrArg Subtype.val h)).1
  have onto : Function.Surjective F := ((Fintype.bijective_iff_injective_and_card F).mpr
    ⟨inj,Nat.le_antisymm (Fintype.card_le_of_injective F inj) (by simpa using le)⟩).2
  obtain ⟨i,he⟩ := onto ⟨s(v,w),mk_mem_bucket.mpr ⟨hvw,by rw [hvt,hwu]⟩⟩
  exact ⟨i,(orient_eq ((hx i).trans hvt.symm) (by rw [hvt,hwu]; exact htu)
    (congrArg Subtype.val he)).1⟩

structure Fixed (H : SimpleGraph V) (s : (Fin a × Fin r) ↪ V) (c : V → Q) (i₀ : Fin a) : Prop where
  proper : Proper H c
  rule : ∀ d : V → Q, Proper H d → Align s d
  sat : ∀ d : V → Q, Proper H d → ∀ i j t, d (s (i,j)) ≠ t → ∃ z,H.Adj (s (i,j)) z ∧ d z=t
  only : ∀ i j v w, H.Adj (s (i,j)) v → H.Adj (s (i,j)) w → c v=c w → v=w
  used : ∀ v w, H.Adj v w → c v∈pal s c i₀ → v∈Sites s
  spare : ∀ v w x y, H.Adj v w → H.Adj x y → c v∉pal s c i₀ → c w∉pal s c i₀ →
    c v=c x → c w=c y → v=x ∧ w=y

lemma siteColor (al : Align s c) (i₀ i : Fin a) (j : Fin r) : c (s (i,j)) ∈ pal s c i₀ := by
  rw [pal_eq al i₀ i]; exact mem_pal.mpr ⟨j,rfl⟩

lemma fixedOf (ha : 2 ≤ a) (rule : ∀ d : V → Q, Proper H d → Align s d)
    (hc : Proper H c) (i₀ : Fin a) (j₀ : Fin r) (hQ : Fintype.card Q=r+p)
    (budget : (by classical exact H.edgeFinset.card) ≤ a*r*p+a*Nat.choose r 2+Nat.choose p 2) :
    Fixed H s c i₀ := by
  classical
  have al := rule c hc
  have eqn := @exact_buckets V Q _ _ _ _ a r p H s ha rule c hc i₀ j₀ hQ budget
  have bound : ∀ {t u : Q}, t∈pal s c i₀ → t≠u → (bucket H c {t,u}).card ≤ a := by
    intro t u ht htu; rw [eqn htu,pairPrice,if_neg (fun sub => (mem_compl.mp (sub (by simp : t∈({t,u}:Finset Q)))) ht)]
  refine ⟨hc,rule,fun _ hd => saturated ha rule hd,?_,?_,?_⟩
  · intro i j v w hjv hjw hvw
    have ht := siteColor al i₀ i j
    have hne := hc _ _ hjv
    exact (site_pack ha rule hc i₀ ht hne).2 (bound ht hne) i j v w rfl hjv rfl hjw hvw.symm
  · intro v w hvw ht
    have h : ∀ i : Fin a, ∃ j : Fin r,c (s (i,j))=c v := fun i =>
      mem_pal.mp (by rwa [pal_eq al i i₀])
    choose pos hp using h
    let x (i : Fin a) := s (i,pos i)
    have hi : Function.Injective x := fun _ _ h => congrArg Prod.fst (s.injective h)
    have hn := hc _ _ hvw
    obtain ⟨i,e⟩ := covered hn x hi hp
      (fun i => saturated ha rule hc i (pos i) (c w) (by rw [hp];exact hn)) (bound ht hn) hvw rfl rfl
    exact ⟨(i,pos i),e⟩
  · intro v w x y hvw hxy hv hw ev ew
    have hn := hc _ _ hvw
    have sub : ({c v,c w}:Finset Q) ⊆ (pal s c i₀)ᶜ := by
      intro z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact mem_compl.mpr hv
      · exact mem_compl.mpr hw
    have one : (bucket H c {c v,c w}).card=1 := by rw [eqn hn,pairPrice,if_pos sub]
    obtain ⟨B,hB⟩ := Finset.card_eq_one.mp one
    have a1 : s(v,w)∈bucket H c {c v,c w} := mk_mem_bucket.mpr ⟨hvw,rfl⟩
    have a2 : s(x,y)∈bucket H c {c v,c w} := mk_mem_bucket.mpr ⟨hxy,by rw [ev,ew]⟩
    rw [hB,Finset.mem_singleton] at a1 a2
    exact orient_eq ev (hc _ _ hxy) (a1.trans a2.symm)

def switch (c : V → Q) (x z : V) (v : V) := if v=x then c z else if v=z then c x else c v
lemma switch_proper (hc : Proper H c) {x z : V} (hxz : H.Adj x z)
    (hx : ∀ v, H.Adj x v → c v=c z → v=z)
    (hz : ∀ v, H.Adj z v → c v=c x → v=x) : Proper H (switch c x z) := by
  intro v w hvw
  have := hc _ _ hvw;have := hc _ _ hxz
  have hrev := hvw.symm
  dsimp [switch]
  split_ifs <;> grind [SimpleGraph.ne_of_adj]

lemma rowEdge (F : Fixed H s c i₀) (i : Fin a) {j k : Fin r} (hjk : j ≠ k) :
    H.Adj (s (i,j)) (s (i,k)) := by
  classical
  let x := s (i,j);let y := s (i,k)
  have hinj := (F.rule c F.proper).1 i
  have hn : c x ≠ c y := fun h => hjk (hinj h)
  have hyx : y ≠ x := fun e => hn (congrArg c e.symm)
  obtain ⟨z,hxz,hz⟩ := F.sat c F.proper i j (c y) hn
  change H.Adj x z at hxz
  by_contra hxy
  change ¬ H.Adj x y at hxy
  have hyz : y ≠ z := fun e => hxy (e.symm ▸ hxz)
  have hzsite : z∈Sites s := F.used z x hxz.symm (hz ▸ siteColor (F.rule c F.proper) i₀ i k)
  obtain ⟨⟨i',j'⟩,hpos⟩ := hzsite
  have hnew := switch_proper F.proper hxz
    (fun v hv ec => F.only i j v z hv hxz ec)
    (fun v hv ec => by rw [←hpos] at hv hxz;exact F.only i' j' v x hv hxz.symm ec)
  have hm := (F.rule _ hnew).1 i
  apply hjk (hm ?_)
  change switch c x z x = switch c x z y
  simp [switch,hyx,hyz,hz]

end

open Finset
noncomputable section
variable {V Q : Type} [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q]
variable {a r p : Nat} {H : SimpleGraph V} {s : (Fin a × Fin r) ↪ V} {c : V → Q} {i₀ : Fin a}
def Hub (H : SimpleGraph V) (s : (Fin a × Fin r) ↪ V) (c : V → Q) (i₀ : Fin a) (v : V) :=
  c v ∉ pal s c i₀ ∧ ∃ i j, H.Adj (s (i,j)) v

lemma hubOfColor (F : Fixed H s c i₀) (j₀ : Fin r) {t : Q} (ht : t∉pal s c i₀) :
    ∃ w, Hub H s c i₀ w ∧ c w=t := by
  have hn : c (s (i₀,j₀)) ≠ t := fun h => ht (h ▸ siteColor (F.rule c F.proper) i₀ i₀ j₀)
  obtain ⟨w,hw,hc⟩ := F.sat c F.proper i₀ j₀ t hn
  exact ⟨w,⟨by simpa [hc] using ht,i₀,j₀,hw⟩,hc⟩

lemma hubSees (F : Fixed H s c i₀) {v : V} (hv : Hub H s c i₀ v) {t : Q} (ht : c v ≠ t) :
    ∃ y,H.Adj v y ∧ c y=t := by
  classical
  by_contra! hn
  obtain ⟨hv,i,j,hxv⟩ := hv
  let d := Function.update c v t
  have hd : Proper H d := recolor F.proper v t hn
  have hx : d (s (i,j)) = c (s (i,j)) := Function.update_of_ne hxv.ne ..
  obtain ⟨y,hy,hdc⟩ := F.sat d hd i j (c v) (hx ▸ F.proper _ _ hxv)
  have hdv : d v=t := Function.update_self ..
  have hyne : y ≠ v := fun h => ht ((h ▸ hdc).symm.trans hdv)
  have hcy : c y=c v := by simpa [d,hyne] using hdc
  exact hyne (F.only i j y v hy hxv hcy)

lemma hubUnique (F : Fixed H s c i₀) (hp : 2 ≤ (pal s c i₀)ᶜ.card)
    {v w : V} (hv : Hub H s c i₀ v) (hw : Hub H s c i₀ w) (h : c v=c w) : v=w := by
  obtain ⟨t,ht,hne⟩ := Finset.exists_mem_ne hp (c v)
  obtain ⟨x,hx,hcx⟩ := hubSees F hv hne.symm
  obtain ⟨y,hy,hcy⟩ := hubSees F hw (h ▸ hne.symm)
  exact (F.spare v x w y hx hy hv.1 (by rw [hcx]; exact mem_compl.mp ht) h (hcx.trans hcy.symm)).1

lemma spareHub (F : Fixed H s c i₀) (j₀ : Fin r) {v w : V} (adj : H.Adj v w)
    (hv : c v∉pal s c i₀) (hw : c w∉pal s c i₀) : Hub H s c i₀ v := by
  obtain ⟨x,hx,hcx⟩ := hubOfColor F j₀ hv
  have hn : c x ≠ c w := hcx ▸ F.proper _ _ adj
  obtain ⟨y,hy,hcy⟩ := hubSees F hx hn
  have hh := (F.spare v w x y adj hy hv hw hcx.symm hcy.symm).1
  exact hh ▸ hx

lemma sameRowOfColor (F : Fixed H s c i₀) (i : Fin a) (j : Fin r) {w : V}
    (hw : H.Adj (s (i,j)) w) (hcol : c w∈pal s c i₀) : w∈Row s i := by
  rw [pal_eq (F.rule c F.proper) i₀ i] at hcol
  obtain ⟨k,hk⟩ := mem_pal.mp hcol
  have hjk : j≠k := fun h => F.proper _ _ hw (h ▸ hk)
  exact ⟨k,F.only i j _ w (rowEdge F i hjk) hw hk⟩

lemma shape (F : Fixed H s c i₀) (j₀ : Fin r) (hp : 2 ≤ (pal s c i₀)ᶜ.card) (v w : V) :
    H.Adj v w ↔ v ≠ w ∧ ((Hub H s c i₀ v ∧ Hub H s c i₀ w) ∨
      (Hub H s c i₀ v ∧ w∈Sites s) ∨ (Hub H s c i₀ w ∧ v∈Sites s) ∨
      ∃ i, v∈Row s i ∧ w∈Row s i) := by
  classical
  have onSite : ∀ x∈Sites s, c x∈pal s c i₀ := by
    rintro _ ⟨⟨i,j⟩,rfl⟩; exact siteColor (F.rule c F.proper) i₀ i j
  constructor
  · intro h;refine ⟨h.ne,?_⟩
    by_cases hv : c v∈pal s c i₀
    · obtain ⟨⟨i,j⟩,rfl⟩ := F.used v w h hv
      by_cases hw : c w∈pal s c i₀
      · exact Or.inr (Or.inr (Or.inr ⟨i,⟨j,rfl⟩,sameRowOfColor F i j h hw⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨⟨hw,i,j,h⟩,⟨(i,j),rfl⟩⟩))
    · by_cases hw : c w∈pal s c i₀
      · obtain ⟨⟨i,j⟩,rfl⟩ := F.used w v h.symm hw
        exact Or.inr (Or.inl ⟨⟨hv,i,j,h.symm⟩,⟨(i,j),rfl⟩⟩)
      · exact Or.inl ⟨spareHub F j₀ h hv hw,spareHub F j₀ h.symm hw hv⟩
  · have cross : ∀ {u v : V}, Hub H s c i₀ v → u∈Sites s → H.Adj u v := by
      rintro u v hv hu
      have hn : c u ≠ c v := fun h => hv.1 (h ▸ onSite u hu)
      obtain ⟨⟨i,j⟩,rfl⟩ := hu
      obtain ⟨y,hy,hcy⟩ := F.sat c F.proper i j (c v) hn
      have hh : Hub H s c i₀ y := ⟨by rw [hcy];exact hv.1, i,j,hy⟩
      exact hubUnique F hp hh hv hcy ▸ hy
    rintro ⟨hne,⟨hv,hw⟩|⟨hv,hw⟩|⟨hw,hv⟩|⟨i,⟨j,rfl⟩,⟨k,rfl⟩⟩⟩
    · have hn : c v≠c w := fun h => hne (hubUnique F hp hv hw h)
      obtain ⟨y,hy,hcy⟩ := hubSees F hv hn
      obtain ⟨x,hx,hcx⟩ := hubSees F hw hn.symm
      have he := (F.spare v y x w hy hx.symm hv.1 (by rw [hcy];exact hw.1) hcx.symm hcy).2
      exact he ▸ hy
    · exact (cross hv hw).symm
    · exact cross hw hv
    · exact rowEdge F i (fun e => hne (congrArg (fun k => s (i,k)) e))

lemma forward (F : Fixed H s c i₀) (j₀ : Fin r) (hQ : Fintype.card Q = r+p) (hp : 2 ≤ p) :
    ∃ B : Finset V, B.card=p ∧ Disjoint (B : Set V) (Sites s) ∧
      ∀ v w, H.Adj v w ↔ v ≠ w ∧ ((v∈B ∧ w∈B) ∨ (v∈B ∧ w∈Sites s) ∨
        (w∈B ∧ v∈Sites s) ∨ ∃ i, v∈Row s i ∧ w∈Row s i) := by
  classical
  let B := univ.filter (Hub H s c i₀)
  have hB (v : V) : v∈B ↔ Hub H s c i₀ v := by simp [B]
  have co : (pal s c i₀)ᶜ.card=p := by simp [Finset.card_compl,hQ,pal_card (F.rule c F.proper) i₀]
  have hp' : 2≤(pal s c i₀)ᶜ.card := co ▸ hp
  have im : B.image c=(pal s c i₀)ᶜ := by
    ext t
    constructor
    · rintro h;obtain ⟨v,hv,rfl⟩ := mem_image.mp h;exact mem_compl.mpr ((hB v).mp hv).1
    · intro ht;obtain ⟨v,hv,e⟩ := hubOfColor F j₀ (mem_compl.mp ht);exact mem_image.mpr ⟨v,(hB v).mpr hv,e⟩
  have inj : Set.InjOn c (B : Set V) := fun v hv w hw e => hubUnique F hp' ((hB v).mp hv) ((hB w).mp hw) e
  refine ⟨B,by rw [←card_image_of_injOn inj,im,co],?_,?_⟩
  · apply Set.disjoint_left.mpr
    rintro v hv ⟨⟨i,j⟩,rfl⟩;exact ((hB _).mp hv).1 (siteColor (F.rule c F.proper) i₀ i j)
  · intro v w;simpa only [hB] using shape F j₀ hp' v w

end

open Finset
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
variable {a r p : Nat} {H : SimpleGraph V} {s : (Fin a × Fin r) ↪ V} {B : Finset V}
abbrev Layout (H : SimpleGraph V) (s : (Fin a × Fin r) ↪ V) (B : Finset V) :=
  ∀ v w, H.Adj v w ↔ v ≠ w ∧ ((v∈B ∧ w∈B) ∨ (v∈B ∧ w∈Sites s) ∨
    (w∈B ∧ v∈Sites s) ∨ ∃ i, v∈Row s i ∧ w∈Row s i)

lemma backAlign (hb : B.card=p) (sep : Disjoint (B : Set V) (Sites s)) (lay : Layout H s B)
    {d : V → Fin (r+p)} (hd : Proper H d) : Align s d := by
  classical
  have ri (i : Fin a) : Function.Injective (fun j : Fin r => d (s (i,j))) := by
    intro j k e;by_contra hjk
    have hn : s (i,j) ≠ s (i,k) := fun h => hjk (congrArg Prod.snd (s.injective h))
    exact hd _ _ ((lay _ _).mpr ⟨hn,Or.inr (Or.inr (Or.inr ⟨i,⟨j,rfl⟩,⟨k,rfl⟩⟩))⟩) e
  have bi : Set.InjOn d (B : Set V) := by
    intro v hv w hw e;by_contra hn
    exact hd _ _ ((lay _ _).mpr ⟨hn,Or.inl ⟨hv,hw⟩⟩) e
  have bcard : (B.image d).card=p := (card_image_of_injOn bi).trans hb
  have pe (i : Fin a) : pal s d i = (B.image d)ᶜ := by
    apply Finset.eq_of_subset_of_card_le
    · intro t ht;obtain ⟨j,rfl⟩ := mem_pal.mp ht
      apply Finset.mem_compl.mpr;intro h
      obtain ⟨v,hv,he⟩ := mem_image.mp h
      have hx : s (i,j)∈Sites s := ⟨(i,j),rfl⟩
      have hne : v≠s (i,j) := fun h => Set.disjoint_left.mp sep hv (h ▸ hx)
      exact hd _ _ ((lay _ _).mpr ⟨hne,Or.inr (Or.inl ⟨hv,hx⟩)⟩) he
    · simp [pal,Finset.card_compl,bcard,card_image_of_injective _ (ri i)]
  refine ⟨ri,fun i j => ?_⟩;rw [←coe_pal,←coe_pal,pe i,pe j]

lemma backColor (j₀ : Fin r) (hb : B.card=p) (sep : Disjoint (B : Set V) (Sites s))
    (lay : Layout H s B) : ∃ d : V → Fin (r+p), Proper H d := by
  classical
  let idx (v : V) : Fin r := if h : v∈Sites s then (Classical.choose h).2 else j₀
  have atSite (i : Fin a) (j : Fin r) : idx (s (i,j))=j := by
    have hs : s (i,j)∈Sites s := ⟨(i,j),rfl⟩
    simpa [idx,hs] using congrArg Prod.snd (s.injective (Classical.choose_spec hs))
  let eqv : B ≃ Fin p := Fintype.equivFinOfCardEq (by simpa using hb)
  let paint (v : V) : Fin r ⊕ Fin p := if h : v∈B then Sum.inr (eqv ⟨v,h⟩) else Sum.inl (idx v)
  have pb (v : V) (h : v∈B) : paint v = Sum.inr (eqv ⟨v,h⟩) := by simp [paint,h]
  have pr (i : Fin a) (j : Fin r) : paint (s (i,j))=Sum.inl j := by
    have h : s (i,j)∉B := fun h => Set.disjoint_left.mp sep h ⟨(i,j),rfl⟩
    simp [paint,h,atSite]
  refine ⟨fun v => finSumFinEquiv (paint v),?_⟩
  intro v w h he
  have e : paint v=paint w := finSumFinEquiv.injective he
  rcases (lay v w).mp h with ⟨hn,⟨hv,hw⟩|⟨hv,⟨⟨i,j⟩,rfl⟩⟩|⟨hw,⟨⟨i,j⟩,rfl⟩⟩|⟨i,⟨j,rfl⟩,⟨k,rfl⟩⟩⟩
  · rw [pb _ hv,pb _ hw] at e
    exact hn (congrArg Subtype.val (eqv.injective (Sum.inr.inj e)))
  · rw [pb _ hv,pr] at e;cases e
  · rw [pr,pb _ hw] at e;cases e
  · rw [pr,pr] at e;exact hn (congrArg (fun k => s (i,k)) (Sum.inl.inj e))

lemma backBudget (hb : B.card=p) (lay : Layout H s B) :
    (by classical exact H.edgeFinset.card) ≤ a*r*p+a*Nat.choose r 2+Nat.choose p 2 := by
  classical
  let W := (univ : Finset (Fin a × Fin r)).image s
  let R (i : Fin a) := univ.image (fun j : Fin r => s (i,j))
  let M := Finset.image₂ (fun v w : V => ({v,w} : Finset V)) B W
  let U := (univ : Finset (Fin a)).biUnion (fun i => (R i).powersetCard 2)
  have cw : W.card = a*r := by simp [W,card_image_of_injective _ s.injective]
  have cr (i : Fin a) : (R i).card=r := by
    have hinj : Function.Injective (fun j : Fin r => s (i,j)) := fun _ _ e => congrArg Prod.snd (s.injective e)
    simp [R,card_image_of_injective _ hinj]
  have cu : U.card ≤ a*r.choose 2 := by
    calc _ ≤ ∑ i : Fin a, ((R i).powersetCard 2).card := card_biUnion_le
         _ = _ := by simp [cr]
  have cm : M.card ≤ a*r*p := by
    simpa [W,hb,cw,Nat.mul_comm] using (Finset.card_image₂_le (fun v w : V => ({v,w} : Finset V)) B W)
  have inj : Function.Injective (Sym2.toFinset : Sym2 V → Finset V) := by
    intro e f ef;ext v;simpa only [←Sym2.mem_toFinset,ef]
  have inside : H.edgeFinset.image Sym2.toFinset ⊆ (B.powersetCard 2 ∪ M) ∪ U := by
    intro P hP;obtain ⟨e,he,rfl⟩ := mem_image.mp hP
    induction e using Sym2.inductionOn with
    | _ v w =>
      have hadj : H.Adj v w := SimpleGraph.mem_edgeFinset.mp he
      rw [Sym2.toFinset_mk_eq]
      obtain ⟨hn,⟨hv,hw⟩|⟨hv,⟨ij,rfl⟩⟩|⟨hw,⟨ij,rfl⟩⟩|⟨i,⟨j,rfl⟩,⟨k,rfl⟩⟩⟩ := (lay _ _).mp hadj
      · apply mem_union_left;apply mem_union_left
        apply mem_powersetCard.mpr;exact ⟨by intro z hz;simp at hz;rcases hz with rfl|rfl <;> assumption,by simp [hn]⟩
      · apply mem_union_left;apply mem_union_right
        exact Finset.mem_image₂.mpr ⟨v,hv,_,mem_image.mpr ⟨ij,mem_univ _,rfl⟩,rfl⟩
      · apply mem_union_left;apply mem_union_right
        exact Finset.mem_image₂.mpr ⟨w,hw,_,mem_image.mpr ⟨ij,mem_univ _,rfl⟩,Finset.pair_comm ..⟩
      · apply mem_union_right;apply mem_biUnion.mpr
        refine ⟨i,mem_univ _,mem_powersetCard.mpr ⟨?_,by simp [hn]⟩⟩
        intro z hz;simp at hz;rcases hz with rfl|rfl
        · exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
        · exact mem_image.mpr ⟨k,mem_univ _,rfl⟩
  have he := card_le_card inside
  rw [card_image_of_injective _ inj] at he
  have u1 := Finset.card_union_le (B.powersetCard 2 ∪ M) U
  have u2 := Finset.card_union_le (B.powersetCard 2) M
  rw [card_powersetCard,hb] at u2
  omega

end

end PEqualNP.Outside.L_lib_3115

theorem PEqualNP.Outside.L_lib_3115 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ a r p n : Nat, 2 ≤ a → 1 ≤ r → 2 ≤ p →
  let V := Fin n
  let Q := Fin (r+p)
  ∀ site : (Fin a × Fin r) ↪ V,
    let W := Set.range site
    let row := fun i : Fin a => Set.range (fun j : Fin r => site (i,j))
    let cost := a*r*p + a*Nat.choose r 2 + Nat.choose p 2
    ∀ H : SimpleGraph V,
      let proper := fun c : V → Q => ∀ v w, H.Adj v w → c v ≠ c w
      ((∃ c, proper c) ∧
        (∀ c, proper c →
          (∀ i : Fin a, Function.Injective (fun j : Fin r => c (site (i,j)))) ∧
          (∀ i i' : Fin a, Set.image c (row i) = Set.image c (row i'))) ∧
        H.edgeFinset.card ≤ cost) ↔
      ∃ B : Finset V, B.card = p ∧ Disjoint (B : Set V) W ∧
        ∀ v w : V, H.Adj v w ↔ v ≠ w ∧
          ((v ∈ B ∧ w ∈ B) ∨ (v ∈ B ∧ w ∈ W) ∨ (w ∈ B ∧ v ∈ W) ∨
           ∃ i : Fin a, v ∈ row i ∧ w ∈ row i)) := by
  classical
  dsimp only
  intro a r p n ha hr hp s H
  let i₀ : Fin a := ⟨0,by omega⟩
  let j₀ : Fin r := ⟨0,by omega⟩
  constructor
  · rintro ⟨⟨c,hc⟩,rule,budget⟩
    have F := PEqualNP.Outside.L_lib_3115.fixedOf (p:=p) ha rule hc i₀ j₀ (by simp) budget
    exact PEqualNP.Outside.L_lib_3115.forward F j₀ (by simp) hp
  · rintro ⟨B,hb,hsep,lay⟩
    exact ⟨PEqualNP.Outside.L_lib_3115.backColor j₀ hb hsep lay,
      fun _ hc => PEqualNP.Outside.L_lib_3115.backAlign hb hsep lay hc,
      PEqualNP.Outside.L_lib_3115.backBudget hb lay⟩
