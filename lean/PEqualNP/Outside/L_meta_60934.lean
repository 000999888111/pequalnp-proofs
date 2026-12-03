import PEqualNP.Defs
import Mathlib.Combinatorics.Hall.Basic

namespace PEqualNP.Outside.L_meta_60934_aux

variable {n : Nat}
abbrev V (n : Nat) := Fin n
abbrev Mask (n : Nat) := Finset (V n × V n)
abbrev Perm (n : Nat) := Equiv.Perm (V n)

def good (E X : Mask n) (p : Perm n) := ∀ i, (i,p i) ∈ E ∪ X

def perms (E X : Mask n) := Finset.univ.filter (fun p : Perm n => ∀ i, (i,p i) ∈ E ∪ X)

theorem memp {E X : Mask n} {p : Perm n} : p ∈ perms E X ↔ good E X p := by
  simp [perms, good]

theorem noPerm {E : Mask n} : (perms E ∅).card = 0 ↔ ∀ p : Perm n, ¬ good E ∅ p := by
  simp [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem, memp]

theorem onePerm {E X : Mask n} : (perms E X).card = 1 ↔ ∃! p, good E X p := by
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨p,h⟩
    exact ⟨p, memp.mp (h ▸ Finset.mem_singleton_self _), fun q hq => by
      have := memp.mpr hq
      simpa [h] using this⟩
  · rintro ⟨p,h,hu⟩
    exact ⟨p, by ext q; simp only [memp, Finset.mem_singleton]; exact ⟨hu q, fun e => e ▸ h⟩⟩

theorem forced {E : Mask n} (h0 : (perms E ∅).card = 0) {a : V n × V n}
    {p : Perm n} (hp : good E {a} p) : p a.1 = a.2 ∧ a ∉ E := by
  have hx : ∃ i, (i,p i) ∉ E := by
    by_contra! h
    exact noPerm.mp h0 p (by simpa [good] using h)
  obtain ⟨i,hi⟩ := hx
  have eq := Finset.mem_singleton.mp ((Finset.mem_union.mp (hp i)).resolve_left hi)
  obtain rfl := eq.symm
  exact ⟨rfl, hi⟩

theorem monoGood {E X Y : Mask n} {p : Perm n} (h : X ⊆ Y) (hp : good E X p) :
    good E Y p := fun i => Finset.union_subset_union_right h (hp i)

theorem counted {E X : Mask n} (h0 : (perms E ∅).card = 0)
    (h1 : ∀ a ∈ X, (perms E {a}).card = 1) :
    (perms E X).card = X.card ↔ ∀ p, good E X p → ∃ a ∈ X, good E {a} p := by
  classical
  choose f hf hu using fun a : X => (onePerm.mp (h1 a.val a.property))
  let S := X.attach.image f
  have inj : Function.Injective f := by
    intro a b hab
    by_contra hn
    have he := (forced h0 (hf a)).2
    have ha := (forced h0 (hf a)).1
    have hb := hf b a.val.1
    rw [← hab, ha] at hb
    exact hn (Subtype.ext (Finset.mem_singleton.mp ((Finset.mem_union.mp hb).resolve_left he)))
  have hs : S.card = X.card := by simp [S, Finset.card_image_of_injective _ inj]
  have hsub : S ⊆ perms E X := by
    intro p hp
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hp
    exact memp.mpr (monoGood (Finset.singleton_subset_iff.mpr a.property) (hf a))
  constructor
  · intro hc p hp
    have eq := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hm : p ∈ S := eq.symm ▸ memp.mpr hp
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hm
    exact ⟨a,a.property,hf a⟩
  · intro hall
    suffices S = perms E X by rwa [← this]
    apply Finset.Subset.antisymm hsub
    intro p hp
    obtain ⟨a,ha,hsing⟩ := hall p (memp.mp hp)
    exact Finset.mem_image.mpr ⟨⟨a,ha⟩, X.mem_attach _, (hu ⟨a,ha⟩ p hsing).symm⟩

theorem cut {E : Mask n} (h0 : (perms E ∅).card = 0) :
    ∃ A B : Finset (V n), (∀ i ∈ A, ∀ j, (i,j) ∈ E → j ∈ B) ∧
      ∀ a : V n × V n, (perms E {a}).card = 1 → a.1 ∈ A ∧ a.2 ∉ B := by
  classical
  let r := fun i j : V n => (i,j) ∈ E
  have hn : ¬ ∃ f : V n → V n, Function.Injective f ∧ ∀ i, r i (f i) := by
    rintro ⟨f,hi,h⟩
    let p := Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩
    exact noPerm.mp h0 p (fun i => Finset.mem_union_left _ (h i))
  have h := (Fintype.all_card_le_filter_rel_iff_exists_injective r).not.mpr hn
  push Not at h
  obtain ⟨A,hA⟩ := h
  let B := Finset.univ.filter (fun j => ∃ i ∈ A, r i j)
  have hlt : B.card < A.card := by
    convert hA using 1
    congr 1
    ext j
    simp [B]
  have sub : ∀ i ∈ A, ∀ j, (i,j) ∈ E → j ∈ B := by
    intro i hi j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hi, hj⟩
  refine ⟨A,B,sub,?_⟩
  intro a ha
  obtain ⟨p,hp,_⟩ := onePerm.mp ha
  by_contra hn
  apply (Nat.not_le_of_gt hlt)
  apply Finset.card_le_card_of_injOn p _ p.injective.injOn
  intro i hi
  rcases Finset.mem_union.mp (hp i) with he|he
  · exact sub i hi _ he
  · obtain rfl := (Finset.mem_singleton.mp he).symm
    by_contra hB
    exact hn ⟨hi,hB⟩

def boundary (s : V n) (L R : Finset (V n)) :=
  (L.product R).filter (fun e => e.1 = s ∨ e.2 = s)

theorem memB {s : V n} {L R : Finset (V n)} {i j : V n} :
    (i,j) ∈ boundary s L R ↔ i ∈ L ∧ j ∈ R ∧ (i = s ∨ j = s) := by
  simp [boundary, and_assoc]

theorem triangle {s u v : V n} (hu : u ≠ s) (hv : v ≠ s) (huv : u ≠ v) :
    ∃ p : Perm n, p s = v ∧ p v = u ∧ p u = s ∧ ∀ i, i ≠ s → i ≠ u → i ≠ v → p i = i := by
  refine ⟨(Equiv.swap s v).trans (Equiv.swap s u), ?_⟩
  simp [Equiv.swap_apply_def, hu, hv, huv, Ne.symm huv]
  intro i h1 h2 h3
  simp [h1,h2,h3]

theorem obstruct {s u v : V n} {E Q : Mask n} (hu : u ≠ s) (hv : v ≠ s) (huv : u ≠ v)
    (hd : ∀ i, i ≠ s → (i,i) ∈ E) (he : (v,u) ∈ E)
    (hc : (u,s) ∉ E) (hr : (s,v) ∉ E)
    (h0 : (perms E ∅).card = 0) (h1 : ∀ a ∈ Q, (perms E {a}).card = 1)
    (hQ : (u,s) ∈ Q) (hQ' : (s,v) ∈ Q) : (perms E Q).card ≠ Q.card := by
  intro h
  obtain ⟨p,hs,hv',hu',ho⟩ := triangle hu hv huv
  have hp : good E Q p := by
    intro i
    by_cases his : i = s
    · simpa [his,hs] using Finset.mem_union_right E hQ'
    by_cases hiu : i = u
    · simpa [hiu,hu'] using Finset.mem_union_right E hQ
    by_cases hiv : i = v
    · simpa [hiv,hv'] using Finset.mem_union_left Q he
    rw [ho i his hiu hiv]
    exact Finset.mem_union_left _ (hd i his)
  obtain ⟨a,_,ha⟩ := (counted h0 h1).mp h p hp
  have hA := ha u
  have hB := ha s
  rw [hu'] at hA
  rw [hs] at hB
  have ea := Finset.mem_singleton.mp ((Finset.mem_union.mp hA).resolve_left hc)
  have eb := Finset.mem_singleton.mp ((Finset.mem_union.mp hB).resolve_left hr)
  exact hu (congrArg Prod.fst (ea.trans eb.symm))

theorem singleCross {L R : Finset (V n)} {s : V n} (sR : s ∈ R)
    (part : ∀ i, i ∉ L ↔ i ∈ R.erase s) {E X : Mask n} (hX : X ⊆ L.product R)
    (h0 : (perms E ∅).card = 0) (back : ∀ i j, i ∉ L → (i,j) ∈ E → j ∈ R)
    {p : Perm n} (hp : good E X p) :
    ∃ u, u ∈ L ∧ p u ∈ R ∧ (u,p u) ∈ X ∧ good E {(u,p u)} p ∧
      (∀ i ∈ L, i ≠ u → p i ∉ R) ∧ ∀ i, i ∉ L → p i ∈ R := by
  classical
  have hcross : ∃ u, (u,p u) ∉ E := by
    by_contra! h
    exact noPerm.mp h0 p (by simpa [good] using h)
  obtain ⟨u,hu⟩ := hcross
  have hx := (Finset.mem_union.mp (hp u)).resolve_left hu
  obtain ⟨ul,pr⟩ := Finset.mem_product.mp (hX hx)
  have hr : ∀ i, i ∉ L → p i ∈ R := by
    intro i hi
    rcases Finset.mem_union.mp (hp i) with he|he
    · exact back _ _ hi he
    · exact (hi (Finset.mem_product.mp (hX he)).1).elim
  have eq : (R.erase s).image p = R.erase (p u) := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
      have hni := (part i).mpr hi
      exact Finset.mem_erase.mpr ⟨fun h => hni (p.injective h ▸ ul),hr _ hni⟩
    · rw [Finset.card_image_of_injective _ p.injective, Finset.card_erase_of_mem pr,
        Finset.card_erase_of_mem sR]
  have hl : ∀ i ∈ L, i ≠ u → p i ∉ R := by
    intro i hi hne hpr
    have hm : p i ∈ R.erase (p u) := Finset.mem_erase.mpr ⟨fun h => hne (p.injective h), hpr⟩
    rw [← eq] at hm
    obtain ⟨j,hj,hij⟩ := Finset.mem_image.mp hm
    exact ((part j).mpr hj) (p.injective hij ▸ hi)
  refine ⟨u,ul,pr,hx,?_,hl,hr⟩
  intro i
  rcases Finset.mem_union.mp (hp i) with h|h
  · exact Finset.mem_union_left _ h
  obtain ⟨hi,hpi⟩ := Finset.mem_product.mp (hX h)
  have : i = u := by by_contra hn; exact hl i hi hn hpi
  simp [this]

theorem splice {L R : Finset (V n)} {u v z : V n} {p q : Perm n}
    (ul : u ∈ L) (vr : v ∈ R) (zl : z ∈ L) (qz : q z = v)
    (pl : ∀ i ∈ L, i ≠ u → p i ∉ R) (qr : ∀ i, i ∉ L → q i ∈ R) :
    ∃ t : Perm n, t u = v ∧ (∀ i ∈ L, i ≠ u → t i = p i) ∧ ∀ i, i ∉ L → t i = q i := by
  classical
  let f := fun i : V n => if i = u then v else if i ∈ L then p i else q i
  have hinj : Function.Injective f := by
    intro a b hab
    have ip := @p.injective
    have iq := @q.injective
    simp only [f] at hab
    split_ifs at hab <;> grind
  refine ⟨Equiv.ofBijective f ⟨hinj,Finite.surjective_of_injective hinj⟩, ?_⟩
  change f u = v ∧ _
  refine ⟨by simp [f],fun i hi hn => by change f i = _; simp [f,hi,hn],fun i hi => ?_⟩
  have hn : i ≠ u := fun e => hi (e ▸ ul)
  change f i = _
  simp [f,hn,hi]

def fit (E : Mask n) (u v : V n) (p : Perm n) := p u = v ∧ ∀ i, i ≠ u → (i,p i) ∈ E

theorem fit_iff {E : Mask n} (h0 : (perms E ∅).card = 0) {u v : V n} {p : Perm n} :
    fit E u v p ↔ good E {(u,v)} p := by
  constructor
  · rintro ⟨hu,h⟩ i
    by_cases hi : i = u
    · simp [hi,hu]
    · exact Finset.mem_union_left _ (h i hi)
  · intro h
    refine ⟨(forced h0 h).1,fun i hi => ?_⟩
    exact (Finset.mem_union.mp (h i)).resolve_right (by simp [hi])

theorem combine {E : Mask n} {L R : Finset (V n)}
    (front : ∀ i ∈ L, ∀ j ∈ R, (i,j) ∉ E)
    (back : ∀ i j, i ∉ L → (i,j) ∈ E → j ∈ R)
    {u v z y : V n} {p q : Perm n} (ul : u ∈ L) (vr : v ∈ R) (zl : z ∈ L)
    (hp : fit E u y p) (hq : fit E z v q) :
    ∃ t : Perm n, fit E u v t ∧ (∀ i ∈ L, i ≠ u → t i = p i) ∧ ∀ i, i ∉ L → t i = q i := by
  have hl : ∀ i ∈ L, i ≠ u → p i ∉ R := fun i hi hn hj => front _ hi _ hj (hp.2 _ hn)
  have hz : ∀ i, i ∉ L → i ≠ z := fun i hi e => hi (e ▸ zl)
  obtain ⟨t,ht,hl',hr'⟩ := splice ul vr zl hq.1 hl (fun i hi => back _ _ hi (hq.2 i (hz i hi)))
  refine ⟨t,⟨ht,?_⟩,hl',hr'⟩
  intro i hn
  by_cases hi : i ∈ L
  · rw [hl' i hi hn]
    exact hp.2 i hn
  · rw [hr' i hi]
    exact hq.2 i (hz i hi)

theorem interior {s : V n} {E : Mask n} {L R : Finset (V n)} (sl : s ∈ L) (sr : s ∈ R)
    (front : ∀ i ∈ L, ∀ j ∈ R, (i,j) ∉ E)
    (back : ∀ i j, i ∉ L → (i,j) ∈ E → j ∈ R)
    (hd : ∀ i, i ≠ s → (i,i) ∈ E) (h0 : (perms E ∅).card = 0)
    (h1 : ∀ a ∈ boundary s L R, (perms E {a}).card = 1) (u v : V n)
    (ul : u ∈ L) (vr : v ∈ R) : (perms E {(u,v)}).card = 1 := by
  have hs : fit E s s (Equiv.refl _) := ⟨rfl,hd⟩
  have ex (a b : V n) (h : (a,b) ∈ boundary s L R) : ∃! p, fit E a b p := by
    simpa only [fit_iff h0] using onePerm.mp (h1 _ h)
  obtain ⟨l,hl,hlu⟩ := ex u s (memB.mpr ⟨ul,sr,Or.inr rfl⟩)
  obtain ⟨r,hr,hru⟩ := ex s v (memB.mpr ⟨sl,vr,Or.inl rfl⟩)
  obtain ⟨t,ht,htl,htr⟩ := combine front back ul vr sl hl hr
  apply onePerm.mpr
  refine ⟨t,(fit_iff h0).mp ht,?_⟩
  intro p hp
  have fp := (fit_iff h0).mpr hp
  obtain ⟨l',fl',hll,_⟩ := combine front back ul sr sl fp hs
  obtain ⟨r',fr',_,hrr⟩ := combine front back sl vr ul hs fp
  obtain rfl := hlu l' fl'
  obtain rfl := hru r' fr'
  apply Equiv.ext
  intro i
  by_cases hi : i = u
  · simpa only [hi] using fp.1.trans ht.1.symm
  by_cases hil : i ∈ L
  · exact (hll i hil hi).symm.trans (htl i hil hi).symm
  · exact (hrr i hil).symm.trans (htr i hil).symm

theorem sufficient {s : V n} {L R : Finset (V n)} (sl : s ∈ L) (sr : s ∈ R)
    (both : ∀ i ∈ L, i ∈ R → i = s) (allV : ∀ i, i ∈ L ∨ i ∈ R)
    {menu : Finset (Mask n)} (hm : ∀ Q ∈ menu, Q ⊆ boundary s L R)
    (cover : ∀ u ∈ L, u ≠ s → ∀ v ∈ R, v ≠ s → ∃ Q ∈ menu, (u,s) ∈ Q ∧ (s,v) ∈ Q)
    (E : Mask n) (hd : ∀ i, (i,i) ∈ E ↔ i ≠ s) (h0 : (perms E ∅).card = 0)
    (h1 : ∀ a ∈ boundary s L R, (perms E {a}).card = 1)
    (hQ : ∀ Q ∈ menu, (perms E Q).card = Q.card) (X : Mask n) (hX : X ⊆ L.product R) :
    (perms E X).card = X.card := by
  obtain ⟨A,B,hab,hcut⟩ := cut h0
  have front : ∀ i ∈ L, ∀ j ∈ R, (i,j) ∉ E := by
    intro i hi j hj he
    have hiA := (hcut (i,s) (h1 _ (memB.mpr ⟨hi,sr,Or.inr rfl⟩))).1
    have hjB := (hcut (s,j) (h1 _ (memB.mpr ⟨sl,hj,Or.inl rfl⟩))).2
    exact hjB (hab i hiA j he)
  have back : ∀ i j, i ∉ L → (i,j) ∈ E → j ∈ R := by
    intro v u vnl he
    by_contra unr
    have ul := (allV u).resolve_right unr
    have vr := (allV v).resolve_left vnl
    have un : u ≠ s := fun e => unr (e ▸ sr)
    have vn : v ≠ s := fun e => vnl (e ▸ sl)
    obtain ⟨Q,hqm,hc,hr⟩ := cover u ul un v vr vn
    exact obstruct un vn (fun e => vnl (e ▸ ul)) (fun i => (hd i).mpr) he
      (front _ ul _ sr) (front _ sl _ vr) h0 (fun a ha => h1 a (hm _ hqm ha)) hc hr (hQ _ hqm)
  apply (counted h0 ?_).mpr
  · intro p hp
    have part : ∀ i, i ∉ L ↔ i ∈ R.erase s := by
      intro i
      rw [Finset.mem_erase]
      exact ⟨fun h => ⟨fun e => h (e ▸ sl),(allV i).resolve_left h⟩, fun ⟨hne,hr⟩ hl => hne (both i hl hr)⟩
    obtain ⟨u,_,_,hx,hp',_⟩ := singleCross sr part hX h0 back hp
    exact ⟨_,hx,hp'⟩
  · rintro ⟨u,v⟩ ha
    obtain ⟨ul,vr⟩ := Finset.mem_product.mp (hX ha)
    exact interior sl sr front back (fun i => (hd i).mpr) h0 h1 u v ul vr
def model (s u v : V n) (L R : Finset (V n)) :=
  Finset.univ.filter (fun e : V n × V n => (e.1 = e.2 ∧ e.1 ≠ s) ∨
    ((e.2,e.1) ∈ boundary s L R ∧ e.1 ≠ e.2) ∨ (e.1 = v ∧ e.2 = u))

theorem memModel {s u v i j : V n} {L R : Finset (V n)} :
    (i,j) ∈ model s u v L R ↔ (i = j ∧ i ≠ s) ∨
      ((j,i) ∈ boundary s L R ∧ i ≠ j) ∨ (i = v ∧ j = u) := by simp [model]

theorem canonical {s u v : V n} {L R : Finset (V n)} {a b : V n}
    (hab : (a,b) ∈ boundary s L R) : good (model s u v L R) {(a,b)} (Equiv.swap a b) := by
  intro i
  have habs := (memB.mp hab).2.2
  by_cases hia : i = a
  · simp [hia]
  apply Finset.mem_union_left
  apply memModel.mpr
  by_cases hib : i = b
  · subst i
    exact Or.inr (Or.inl (by simpa using And.intro hab hia))
  · rw [Equiv.swap_apply_of_ne_of_ne hia hib]
    grind

theorem star {s : V n} (p : Perm n) (h : ∀ i, i = s ∨ p i = s ∨ p i = i) :
    p = Equiv.swap s (p s) := by
  have hi := @p.injective
  have ht : p (p s) = s := by
    rcases h (p s) with he|he|he
    · rwa [he]
    · exact he
    · have e := hi he
      rw [e]
      exact e
  apply Equiv.ext
  intro i
  by_cases hs : i = s
  · simp [hs]
  by_cases hp : i = p s
  · simpa [hp] using ht
  rw [Equiv.swap_apply_of_ne_of_ne hs hp]
  rcases h i with he|he|he
  · exact (hs he).elim
  · exact (hp (hi (he.trans ht.symm))).elim
  · exact he

theorem modelClass {s u v : V n} {L R : Finset (V n)} (sl : s ∈ L) (sr : s ∈ R)
    (both : ∀ i ∈ L, i ∈ R → i = s) (allV : ∀ i, i ∈ L ∨ i ∈ R)
    (ul : u ∈ L) (un : u ≠ s) (vr : v ∈ R) (vn : v ≠ s)
    {Q : Mask n} (hb : Q ⊆ boundary s L R) (miss : ¬ ((u,s) ∈ Q ∧ (s,v) ∈ Q))
    {p : Perm n} (hp : good (model s u v L R) Q p) :
    ∃ a ∈ Q, p = Equiv.swap a.1 a.2 := by
  have uv : u ≠ v := by rintro rfl; exact un (both _ ul vr)
  have ur : u ∉ R := fun h => un (both _ ul h)
  have vl : v ∉ L := fun h => vn (both _ h vr)
  have front (i j : V n) (il : i ∈ L) (jr : j ∈ R) : (i,j) ∉ model s u v L R := by
    rw [memModel, memB]
    grind
  have pi := @p.injective
  have noExtra : p v ≠ u := by
    intro he
    have huv : p u ≠ u := fun h => uv (pi (h.trans he.symm))
    have get (i : V n) := Finset.mem_union.mp (hp i)
    have huc : (u,s) ∈ Q := by
      rcases get u with hm|hm
      · rw [memModel,memB] at hm
        grind
      · have := memB.mp (hb hm)
        grind
    have hin := p.apply_symm_apply v
    have hpre : p.symm v ≠ v := by
      intro h
      rw [h,he] at hin
      exact uv hin
    have hh := get (p.symm v)
    rw [hin] at hh
    apply miss ⟨huc,?_⟩
    rcases hh with hm|hm
    · rw [memModel,memB] at hm
      grind
    · have := memB.mp (hb hm)
      grind
  have ps := star p (s := s) (by
    intro i
    rcases Finset.mem_union.mp (hp i) with hm|hm
    · rw [memModel,memB] at hm
      grind
    · have := memB.mp (hb hm)
      grind)
  have ht : p (p s) = s := by
    conv_lhs => arg 1; rw [ps]
    exact Equiv.swap_apply_right _ _
  rcases allV (p s) with htl|htr
  · have hh := hp (p s)
    rw [ht] at hh
    exact ⟨(p s,s),(Finset.mem_union.mp hh).resolve_left (front _ _ htl sr),ps.trans (Equiv.swap_comm _ _)⟩
  · exact ⟨(s,p s),(Finset.mem_union.mp (hp s)).resolve_left (front _ _ sl htr),ps⟩

theorem necessary {s : V n} {L R : Finset (V n)} (sl : s ∈ L) (sr : s ∈ R)
    (both : ∀ i ∈ L, i ∈ R → i = s) (allV : ∀ i, i ∈ L ∨ i ∈ R)
    {menu : Finset (Mask n)} (hm : ∀ Q ∈ menu, Q ⊆ boundary s L R)
    (hall : ∀ E : Mask n, Disjoint E (boundary s L R) → (∀ i, (i,i) ∈ E ↔ i ≠ s) →
      (perms E ∅).card = 0 → (∀ a ∈ boundary s L R, (perms E {a}).card = 1) →
      (∀ Q ∈ menu, (perms E Q).card = Q.card) →
      ∀ X : Mask n, X ⊆ L.product R → (perms E X).card = X.card)
    (u : V n) (ul : u ∈ L) (un : u ≠ s) (v : V n) (vr : v ∈ R) (vn : v ≠ s) :
    ∃ Q ∈ menu, (u,s) ∈ Q ∧ (s,v) ∈ Q := by
  classical
  by_contra! miss
  let E := model s u v L R
  have uv : u ≠ v := by rintro rfl; exact un (both _ ul vr)
  have hc := @modelClass n s u v L R sl sr both allV ul un vr vn
  have hdis : Disjoint E (boundary s L R) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨i,j⟩ hE hB
    have := memB.mp hB
    change (i,j) ∈ model s u v L R at hE
    rw [memModel,memB] at hE
    grind
  have hd : ∀ i, (i,i) ∈ E ↔ i ≠ s := by
    intro i
    change (i,i) ∈ model s u v L R ↔ _
    rw [memModel]
    grind
  have h0 : (perms E ∅).card = 0 := by
    apply noPerm.mpr
    intro p hp
    obtain ⟨a,ha,_⟩ := hc (Finset.empty_subset _) (by simp) hp
    exact Finset.notMem_empty a ha
  have h1 : ∀ a ∈ boundary s L R, (perms E {a}).card = 1 := by
    rintro ⟨i,j⟩ hij
    apply onePerm.mpr
    refine ⟨_,canonical hij,?_⟩
    intro p hp
    have hh : ¬ ((u,s) ∈ ({(i,j)} : Mask n) ∧ (s,v) ∈ ({(i,j)} : Mask n)) := by
      simp only [Finset.mem_singleton,Prod.mk.injEq]
      grind
    obtain ⟨a,ha,he⟩ := hc (Finset.singleton_subset_iff.mpr hij) hh hp
    simpa [Finset.mem_singleton.mp ha] using he
  have hQ : ∀ Q ∈ menu, (perms E Q).card = Q.card := by
    intro Q hqm
    apply (counted h0 (fun a ha => h1 a (hm _ hqm ha))).mpr
    intro p hp
    obtain ⟨⟨i,j⟩,ha,he⟩ := hc (hm _ hqm) (fun ⟨h,h'⟩ => miss Q hqm h h') hp
    exact ⟨_,ha,he ▸ canonical (hm _ hqm ha)⟩
  have huB : (u,s) ∈ boundary s L R := memB.mpr ⟨ul,sr,Or.inr rfl⟩
  have hvB : (s,v) ∈ boundary s L R := memB.mpr ⟨sl,vr,Or.inl rfl⟩
  let X : Mask n := {(u,s),(s,v)}
  have hx : X ⊆ boundary s L R := by
    intro a ha
    simp only [X,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl
    exacts [huB,hvB]
  have he : (v,u) ∈ E := memModel.mpr (Or.inr (Or.inr ⟨rfl,rfl⟩))
  exact obstruct un vn uv (fun i => (hd i).mpr) he (fun h => Finset.disjoint_left.mp hdis h huB)
    (fun h => Finset.disjoint_left.mp hdis h hvB) h0 (fun a ha => h1 a (hx ha))
    (by simp [X]) (by simp [X]) (hall E hdis hd h0 h1 hQ X (hx.trans (Finset.filter_subset _ _)))

end PEqualNP.Outside.L_meta_60934_aux

theorem PEqualNP.Outside.L_meta_60934 :
∀ (n : Nat) (s : Fin n) (L R : Finset (Fin n)), L ∩ R = {s} → L ∪ R = Finset.univ →
  let I := Fin n
  let B := Finset (I × I)
  let full := L.product R
  let boundary := full.filter (fun e => e.1 = s ∨ e.2 = s)
  let count := fun (E X : B) =>
    (Finset.univ.filter (fun π : Equiv.Perm I => ∀ i, (i,π i) ∈ E ∪ X)).card
  ∀ menu : Finset B, (∀ Q ∈ menu, Q ⊆ boundary) →
    ((∀ E : B, Disjoint E boundary → (∀ i, (i,i) ∈ E ↔ i ≠ s) →
      count E ∅ = 0 → (∀ a ∈ boundary, count E {a} = 1) →
      (∀ Q ∈ menu, count E Q = Q.card) →
      ∀ X : B, X ⊆ full → count E X = X.card) ↔
    ∀ u ∈ L, u ≠ s → ∀ v ∈ R, v ≠ s →
      ∃ Q ∈ menu, (u,s) ∈ Q ∧ (s,v) ∈ Q) := by
  intro n s L R hi hu
  dsimp only
  intro menu hm
  have hs : s ∈ L ∩ R := hi ▸ Finset.mem_singleton_self _
  obtain ⟨sl,sr⟩ := Finset.mem_inter.mp hs
  have both : ∀ i ∈ L, i ∈ R → i = s := by
    intro i h h'
    have hmem := Finset.mem_inter.mpr (And.intro h h')
    rwa [hi,Finset.mem_singleton] at hmem
  have allV : ∀ i, i ∈ L ∨ i ∈ R := fun i => Finset.mem_union.mp (hu ▸ Finset.mem_univ i)
  constructor
  · exact L_meta_60934_aux.necessary sl sr both allV hm
  · intro cover E _ hd h0 h1 hQ X hX
    exact L_meta_60934_aux.sufficient sl sr both allV hm cover E hd h0 h1 hQ X hX
