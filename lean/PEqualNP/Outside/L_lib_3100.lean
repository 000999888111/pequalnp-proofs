import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_lib_3100
open Finset
private noncomputable def palette {q n m : Nat} (block : Fin n → Fin m) (c : Fin n → Fin q) (i : Fin m) : Finset (Fin q) := by
  classical exact (univ.filter (fun v => block v=i)).image c
private noncomputable def common {q n m : Nat} (block : Fin n → Fin m) (c : Fin n → Fin q) : Finset (Fin q) := by
  classical exact univ.filter (fun a => ∀ i, a∈palette block c i)
private def proper {n m q : Nat} (block : Fin n → Fin m) (c : Fin n → Fin q) := ∀ v w, block v=block w → c v=c w → v=w
private def extOk {n m q t : Nat} (block : Fin n → Fin m) (H : Finset (Fin t × Fin t)) (X : Finset (Fin n × Fin t)) (d : Fin n → Fin q) (a : Fin t → Fin q) :=
  proper block d ∧ (∀ e∈H, a e.1≠a e.2) ∧ ∀ e∈X, d e.1≠a e.2
private def robust {n m q t : Nat} (D : Nat) (block : Fin n → Fin m) (c : Fin n → Fin q)
    (H : Finset (Fin t × Fin t)) (X : Finset (Fin n × Fin t)) :=
  (∀ e ∈ H, e.1<e.2) ∧ ∀ R : Finset (Fin n × Fin t), R⊆X → R.card<D →
    ∀ d : Fin n → Fin q, (∃ a : Fin t → Fin q, extOk block H (X\R) d a) ↔ ∃ σ : Equiv.Perm (Fin q), ∀ v, d v=σ (c v)
private noncomputable def links {n m q : Nat} (D : Nat) (block : Fin n → Fin m) (c : Fin n → Fin q) :=
  D * ∑ i : Fin m, ((palette block c i).card*(q-(palette block c i).card)+Nat.choose (palette block c i).card 2)
private def fits {n m q : Nat} (D : Nat) (block : Fin n → Fin m) (c : Fin n → Fin q) (cap : Fin q → Nat) (b : Nat) : Prop :=
  ∃ t : Nat, ∃ H : Finset (Fin t × Fin t), ∃ X : Finset (Fin n × Fin t), ∃ a : Fin t → Fin q,
    X.card≤b ∧ extOk block H X c a ∧ robust D block c H X ∧ ∀ z, (univ.filter (fun v => a v=z)).card ≤ cap z
private def enough {n m q : Nat} (D : Nat) (block : Fin n → Fin m) (c : Fin n → Fin q) (cap : Fin q → Nat) (b : Nat) :=
  links D block c≤b ∧ (∀ z, z∉common block c → D≤cap z) ∧ ∀ z∈common block c, ∀ w∈common block c, z≠w → D≤cap z+cap w
private lemma palette_iff {n m q : Nat} {block : Fin n → Fin m} {c : Fin n → Fin q} {i : Fin m} {a : Fin q} :
    a∈palette block c i ↔ ∃ v, block v=i ∧ c v=a := by classical simp [palette]
private lemma common_iff {n m q : Nat} {block : Fin n → Fin m} {c : Fin n → Fin q} {a : Fin q} :
    a∈common block c ↔ ∀ i, a∈palette block c i := by classical simp [common]

private def rank {q} (r x : Fin q) := if x=r then 0 else x.val+1
private lemma rank_inj {q} (r : Fin q) : Function.Injective (rank r) := by
  intro x y eq
  by_cases a : x=r <;> by_cases b : y=r <;> simp [rank,a,b] at eq <;> first | exact a.trans b.symm | exact Fin.ext eq
private def inside {q} (r : Fin q) (D k : Nat) (x y : Fin q) :=
  if rank r x < rank r y then D-k else if rank r y < rank r x then k else 0
private def weight {q} (r : Fin q) (D k : Nat) (A : Finset (Fin q)) (x y : Fin q) :=
  if y∈A then inside r D k x y else D
private lemma pair_weight {q} (r : Fin q) {D k : Nat} (hk : k≤D) (x y : Fin q) (ne : x≠y) : inside r D k x y+inside r D k y x=D := by
  have diff := (rank_inj r).ne ne
  unfold inside
  split_ifs <;> omega
private lemma self_weight {q} (r x : Fin q) (D k) : inside r D k x x=0 := by simp [inside]
private lemma inside_count {q} (r : Fin q) {D k : Nat} (hk : k≤D) (A : Finset (Fin q)) :
    (∑ x ∈ A, ∑ y ∈ A, inside r D k x y)=D*(A.card.choose 2) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x A fresh ih =>
    have pairs : (∑ y ∈ A, inside r D k x y)+(∑ y ∈ A, inside r D k y x)=D*A.card := by
      rw [←sum_add_distrib]
      calc
        _ = ∑ _ ∈ A, D := sum_congr rfl (fun y hy => pair_weight r hk x y (fun eq => fresh (eq ▸ hy)))
        _ = _ := by simp [Nat.mul_comm]
    simp only [sum_insert fresh,self_weight,Nat.zero_add,sum_add_distrib,ih,card_insert_of_notMem fresh,Nat.choose_succ_succ,Nat.choose_one_right]
    rw [Nat.mul_add]
    change _ = D*A.card+D*(A.card.choose 2)
    omega
private lemma weight_count {q} (r : Fin q) {D k : Nat} (hk : k≤D) (A : Finset (Fin q)) :
    (∑ x∈A, ∑ y : Fin q, weight r D k A x y)=D*(A.card*(q-A.card)+A.card.choose 2) := by
  classical
  have row (x : Fin q) : (∑ y : Fin q, weight r D k A x y) = (∑ y∈A, inside r D k x y)+(q-A.card)*D := by
    rw [←Finset.sum_add_sum_compl A]
    congr 1
    · exact sum_congr rfl (fun y hy => by simp [weight,hy])
    · calc
        _ = ∑ _ ∈ Aᶜ, D := sum_congr rfl (fun y hy => by simp [weight,Finset.mem_compl.mp hy])
        _ = _ := by simp [card_compl]
  simp only [row,sum_add_distrib,inside_count r hk,sum_const,nsmul_eq_mul]
  simp only [Nat.cast_id]
  ring
private lemma weight_total {n m q D k : Nat} {block : Fin n → Fin m} {c : Fin n → Fin q} (pc : proper block c)
    (r : Fin q) (hk : k≤D) :
    (∑ v : Fin n, ∑ y : Fin q, weight r D k (palette block c (block v)) (c v) y)=links D block c := by
  classical
  let row (v : Fin n) := ∑ y : Fin q, weight r D k (palette block c (block v)) (c v) y
  have atBlock (i : Fin m) : (∑ v∈univ.filter (fun w => block w=i), row v)=D*((palette block c i).card*(q-(palette block c i).card)+(palette block c i).card.choose 2) := by
    rw [←weight_count r hk]
    unfold palette
    rw [sum_image]
    · apply sum_congr rfl
      intro v hv
      dsimp only [row]
      rw [(mem_filter.mp hv).2]
      rfl
    · intro v hv w hw eq
      exact pc v w ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm) eq
  calc
    (∑ v : Fin n, row v) = ∑ i : Fin m, ∑ v ∈ univ.filter (fun w => block w=i),row v := by
      symm
      exact sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _
    _ = _ := by simp only [atBlock,links,Finset.mul_sum]

private lemma find_budgets {n m q D b : Nat} (hq : 2≤q) {block : Fin n → Fin m} {c : Fin n → Fin q}
    {cap : Fin q → Nat} (en : enough D block c cap b) :
    ∃ r : Fin q, ∃ k : Nat, k≤D/2 ∧ k≤cap r ∧ (∀ y, y≠r → D-k≤cap y) ∧
      (∀ i x y, x∈palette block c i → weight r D k (palette block c i) x y≤cap y) := by
  classical
  have non : (univ : Finset (Fin q)).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
  obtain ⟨r,_,small⟩ := univ.exists_min_image cap non
  let k := min (cap r) (D/2)
  have hl : k≤D/2 := min_le_right ..
  have hr : k≤cap r := min_le_left ..
  have other (y) (hy : y≠r) : D-k≤cap y := by
    have cmp := small y (mem_univ _)
    have total : D≤cap r+cap y := by
      by_cases cr : r∈common block c
      · by_cases cy : y∈common block c
        · exact en.2.2 r cr y cy hy.symm
        · have := en.2.1 y cy; omega
      · have := en.2.1 r cr; omega
    dsimp [k]; omega
  refine ⟨r,k,hl,hr,other,?_⟩
  intro i x y _
  by_cases h : y∈palette block c i
  · unfold weight inside
    rw [ite_eq_left h]
    by_cases yr : y=r
    · subst y; simp [rank]; split_ifs <;> omega
    · have := other y yr
      split_ifs <;> omega
  · have missing : y∉common block c := fun hy => h ((common_iff.mp hy) i)
    simpa [weight,h] using en.2.1 y missing

private lemma weighted_rigid {n m q D k : Nat} {block : Fin n → Fin m} {c g : Fin n → Fin q}
    (pc : proper block c) (pg : proper block g) (r : Fin q) (hk : k≤D)
    (budget : (∑ v : Fin n, weight r D k (palette block c (block v)) (c v) (g v)) < D) : ∀ v, g v=c v := by
  classical
  let W (v : Fin n) := weight r D k (palette block c (block v)) (c v) (g v)
  have total : (∑ v, W v)<D := budget
  have allowed (v : Fin n) : g v∈palette block c (block v) := by
    by_contra h
    have low := single_le_sum (f:=W) (s:=univ) (fun i _ => Nat.zero_le (W i)) (mem_univ v)
    have bad : W v=D := by simp [W,weight,h]
    omega
  intro v
  by_contra diff
  let S := univ.filter (fun w : Fin n => block w=block v)
  have vs : v∈S := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have same (x : Fin n) (hx : x∈S) : block x=block v := (mem_filter.mp hx).2
  have inj (f : Fin n → Fin q) (hf : proper block f) : Set.InjOn f (↑S) := by
    intro x hx y hy e
    exact hf x y ((same x hx).trans (same y hy).symm) e
  have sub : S.image g ⊆ S.image c := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have a := allowed x
    rw [same x hx] at a
    exact a
  have eqim : S.image g=S.image c := by
    apply eq_of_subset_of_card_le sub
    rw [card_image_of_injOn (inj g pg),card_image_of_injOn (inj c pc)]
  have sums : (∑ x∈S,rank r (g x))=(∑ x∈S,rank r (c x)) := by
    calc
      _ = ∑ y∈S.image g,rank r y := (sum_image (inj g pg)).symm
      _ = ∑ y∈S.image c,rank r y := by rw [eqim]
      _ = _ := sum_image (inj c pc)
  have nv : rank r (g v)≠rank r (c v) := (rank_inj r).ne diff
  have changeUp (a b : Fin n→Nat) (eq : (∑ z∈S,a z)=(∑ z∈S,b z)) (ne : a v ≠ b v) : ∃ x∈S, a x < b x := by
    by_contra! no
    have lt : b v < a v := lt_of_le_of_ne (no v vs) ne.symm
    have sumlt := sum_lt_sum no ⟨v,vs,lt⟩
    omega
  obtain ⟨x,_,up⟩ := changeUp (fun x=>rank r (c x)) (fun x=>rank r (g x)) sums.symm nv.symm
  obtain ⟨y,_,dn⟩ := changeUp (fun x=>rank r (g x)) (fun x=>rank r (c x)) sums nv
  have wx : W x=D-k := by simp [W,weight,allowed x,inside,up]
  have wy : W y=k := by simp [W,weight,allowed y,inside,not_lt_of_gt dn,dn]
  have xy : x≠y := by rintro rfl; exact (not_lt_of_gt up) dn
  have low : W x+W y≤∑ z, W z := by
    calc
      _ = ∑ z∈({x,y} : Finset (Fin n)),W z := by simp [xy]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  omega

private abbrev Aux {q} (cap : Fin q → Nat) := (z : Fin q) × Fin (cap z)
private abbrev Hub {q} (cap : Fin q → Nat) := Fin (Fintype.card (Aux cap))
private noncomputable def indexHub {q} (cap : Fin q → Nat) : Aux cap ≃ Hub cap := Fintype.equivFin _
private noncomputable def hue {q} (cap : Fin q → Nat) (u : Hub cap) : Fin q := ((indexHub cap).symm u).1
private noncomputable def clique {q} (cap : Fin q → Nat) : Finset (Hub cap × Hub cap) := by
  classical exact univ.filter (fun p => p.1<p.2 ∧ hue cap p.1 ≠ hue cap p.2)
private noncomputable def linksTo {n q} (cap : Fin q → Nat) (W : Fin n → Fin q → Nat)
    (bound : ∀ v z, W v z≤cap z) (p : (v : Fin n) × (z : Fin q) × Fin (W v z)) : Fin n × Hub cap :=
  (p.1,indexHub cap ⟨p.2.1,⟨p.2.2.val,lt_of_lt_of_le p.2.2.isLt (bound ..)⟩⟩)
private lemma links_inj {n q} {cap : Fin q → Nat} {W : Fin n → Fin q → Nat} (bound : ∀ v z, W v z≤cap z) : Function.Injective (linksTo cap W bound) := by
  rintro ⟨v,z,i⟩ ⟨w,y,j⟩ eq
  have vw : v=w := congrArg Prod.fst eq
  subst w
  have hubs := (indexHub cap).injective (congrArg Prod.snd eq)
  have zy : z=y := congrArg Sigma.fst hubs
  subst y
  have ij : i=j := Fin.ext (congrArg (fun p : Aux cap => p.2.val) hubs)
  subst j; rfl
private noncomputable def crossing {n q} (cap : Fin q → Nat) (W : Fin n → Fin q → Nat) (bd : ∀ v z, W v z ≤ cap z) :=
  univ.image (linksTo cap W bd)
private lemma crossing_card {n q} (cap : Fin q → Nat) (W : Fin n → Fin q → Nat) (bd : ∀ v z, W v z≤cap z) :
    (crossing cap W bd).card=∑ v, ∑ z, W v z := by
  unfold crossing
  rw [card_image_of_injective _ (links_inj bd)]
  simp [Fintype.card_sigma]
private lemma in_cross {n q} {cap : Fin q → Nat} {W : Fin n → Fin q → Nat} (bd : ∀ v z, W v z≤cap z)
    (v : Fin n) (y : Fin q) (i : Fin (cap y)) (hi : i.val<W v y) : (v,indexHub cap ⟨y,i⟩) ∈ crossing cap W bd :=
  mem_image.mpr ⟨⟨v,y,⟨i.val,hi⟩⟩,mem_univ _,rfl⟩
private lemma hue_index {q} (cap : Fin q → Nat) (y : Fin q) (i : Fin (cap y)) : hue cap (indexHub cap ⟨y,i⟩)=y := by simp [hue]
private lemma color_capacity {q} (cap : Fin q → Nat) (z : Fin q) : (univ.filter (fun u => hue cap u=z)).card≤cap z := by
  classical
  let S := univ.filter (fun u => hue cap u=z)
  let idx (u : Hub cap) := ((indexHub cap).symm u).2.val
  apply le_trans _ (card_range (cap z)).le
  apply card_le_card_of_injOn idx
  · intro u hu
    have eq := (mem_filter.mp hu).2
    have h := ((indexHub cap).symm u).2.isLt
    change ((indexHub cap).symm u).1=z at eq
    exact mem_range.mpr (h.trans_eq (congrArg cap eq))
  · intro u hu u' hu' heq
    apply (indexHub cap).symm.injective
    have a : ((indexHub cap).symm u).1=z := (mem_filter.mp hu).2
    have b : ((indexHub cap).symm u').1=z := (mem_filter.mp hu').2
    exact Sigma.ext (a.trans b.symm) ((Fin.heq_ext_iff (congrArg cap (a.trans b.symm))).mpr heq)
private lemma adjacentColors {q} {cap : Fin q→Nat} {a : Hub cap→Fin q}
    (ok : ∀ e∈clique cap, a e.1 ≠ a e.2) (x y : Hub cap) (ne : hue cap x≠hue cap y) : a x≠a y := by
  rcases lt_trichotomy x y with h|eq|h
  · exact ok (x,y) (mem_filter.mpr ⟨mem_univ _,h,ne⟩)
  · exact False.elim (ne (congrArg (hue cap) eq))
  · exact Ne.symm (ok (y,x) (mem_filter.mpr ⟨mem_univ _,h,ne.symm⟩))
private lemma positive_class {q} {cap : Fin q→Nat} {a : Hub cap→Fin q} (pos : ∀ z,0<cap z)
    (ok : ∀ e∈clique cap, a e.1≠a e.2) : ∃ σ : Equiv.Perm (Fin q), ∀ u, a u=σ (hue cap u) := by
  classical
  let rep (z : Fin q) := indexHub cap ⟨z,⟨0,pos z⟩⟩
  let f (z : Fin q) := a (rep z)
  have labels (z) : hue cap (rep z)=z := hue_index ..
  have inj : Function.Injective f := by
    intro x y eq
    by_contra ne
    exact adjacentColors ok (rep x) (rep y) (by simpa [labels] using ne) eq
  let σ := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp inj)
  refine ⟨σ,?_⟩
  intro u
  obtain ⟨x,ex⟩ := σ.surjective (a u)
  by_contra bad
  have diff : hue cap u≠hue cap (rep x) := by
    rw [labels]
    intro e
    exact bad (e ▸ ex.symm)
  exact adjacentColors ok u (rep x) diff ex.symm
private lemma deficient_cost {n q} {cap : Fin q→Nat} {W : Fin n→Fin q→Nat} (bd : ∀ v z, W v z≤cap z)
    {R : Finset (Fin n × Hub cap)} {d : Fin n→Fin q} {a : Hub cap→Fin q} (σ : Equiv.Perm (Fin q))
    (labels : ∀ u, a u=σ (hue cap u)) (safe : ∀ e∈crossing cap W bd \ R, d e.1≠a e.2) :
    (∑ v, W v (σ.symm (d v))) ≤ R.card := by
  classical
  let g (v : Fin n) := σ.symm (d v)
  let f (p : (v : Fin n) × Fin (W v (g v))) := (p.1,indexHub cap ⟨g p.1,⟨p.2.val,lt_of_lt_of_le p.2.isLt (bd ..)⟩⟩)
  have sub : univ.image f ⊆ R := by
    intro e he
    obtain ⟨⟨v,i⟩,_,rfl⟩ := mem_image.mp he
    have ix : f ⟨v,i⟩ ∈ crossing cap W bd := in_cross bd v (g v) _ i.isLt
    by_contra hr
    have neq := safe _ (mem_sdiff.mpr ⟨ix,hr⟩)
    apply neq
    simp [f,labels,hue_index,g]
  have inj : Function.Injective f := by
    rintro ⟨v,i⟩ ⟨w,j⟩ eq
    have vw : v=w := congrArg Prod.fst eq
    subst w
    have pair := (indexHub cap).injective (congrArg Prod.snd eq)
    have ij : i=j := Fin.ext (congrArg (fun p : Aux cap => p.2.val) pair)
    subst j; rfl
  have h := card_le_card sub
  rw [card_image_of_injective _ inj] at h
  simpa [Fintype.card_sigma,g] using h

private lemma complete_partial {q : Nat} (r : Fin q) (f : (z : Fin q) → z≠r → Fin q)
    (inj : ∀ x y hx hy, f x hx=f y hy → x=y) : ∃ σ : Equiv.Perm (Fin q), ∀ z hz, σ z=f z hz := by
  classical
  let a (z : Fin q) := if h : z=r then r else f z h
  let S := (univ : Finset (Fin q)).erase r
  have hpos := card_erase_add_one (mem_univ r)
  have less : (S.image a).card < q := by
    have lb := card_image_le (s:=S) (f:=a)
    change S.card+1=(univ : Finset (Fin q)).card at hpos
    rw [card_fin] at hpos
    omega
  have missing : ∃ y, y∉S.image a := by
    by_contra! all
    have eq := eq_univ_iff_forall.mpr all
    rw [eq,card_fin] at less
    omega
  obtain ⟨y,hy⟩ := missing
  let b (z : Fin q) := if z=r then y else a z
  have nor (z : Fin q) (hz : z≠r) : a z≠y := fun eq => hy (mem_image.mpr ⟨z,mem_erase.mpr ⟨hz,mem_univ _⟩,eq⟩)
  have uniq : Function.Injective b := by
    intro x z h
    by_cases hx : x=r <;> by_cases hz : z=r
    · exact hx.trans hz.symm
    · exact False.elim ((nor z hz) (by simpa [b,hx,hz] using h.symm))
    · exact False.elim ((nor x hx) (by simpa [b,hx,hz] using h))
    · exact inj _ _ hx hz (by simpa [b,a,hx,hz] using h)
  exact ⟨Equiv.ofBijective b (Finite.injective_iff_bijective.mp uniq), fun z h => by change b z=f z h; simp [b,a,h]⟩
private lemma zero_class {n q D : Nat} {cap : Fin q→Nat} (r : Fin q) (empty : cap r=0) (other : ∀ z, z≠r → D≤cap z)
    {W : Fin n→Fin q→Nat} (bd : ∀ v z, W v z≤cap z) (binary : ∀ v z, W v z=0 ∨ W v z=D)
    {R : Finset (Fin n × Hub cap)} (er : R.card<D) {d : Fin n→Fin q} {a : Hub cap→Fin q}
    (ok : ∀ e∈clique cap, a e.1≠a e.2) (safe : ∀ e∈crossing cap W bd \ R, d e.1≠a e.2) :
    ∃ σ : Equiv.Perm (Fin q), (∑ v, W v (σ.symm (d v)))=0 := by
  classical
  let idx (e : Fin n × Hub cap) := ((indexHub cap).symm e.2).2.val
  have fresh : ∃ j, j<D ∧ j∉R.image idx := by
    by_contra! h
    have sub : range D⊆R.image idx := fun _ he => h _ (mem_range.mp he)
    have bound := (card_le_card sub).trans card_image_le
    rw [card_range] at bound
    omega
  obtain ⟨j,hj,clean⟩ := fresh
  let hub (z : Fin q) (hz : z≠r) := indexHub cap ⟨z,⟨j,lt_of_lt_of_le hj (other z hz)⟩⟩
  obtain ⟨σ,hs⟩ := complete_partial r (fun z hz => a (hub z hz)) (by
    intro x y hx hy eq
    by_contra ne
    exact adjacentColors ok (hub x hx) (hub y hy) (by simpa [hub,hue_index] using ne) eq)
  refine ⟨σ,sum_eq_zero fun v _ => ?_⟩
  let z := σ.symm (d v)
  rcases binary v z with h|h
  · exact h
  · have nz : z≠r := by
      intro eq
      have b : W v z≤0 := (bd v z).trans_eq ((congrArg cap eq).trans empty)
      omega
    let p := (v,hub z nz)
    have present : p∈crossing cap W bd := in_cross bd v z _ (h ▸ hj)
    have untouched : p∉R := fun hp => clean (mem_image.mpr ⟨p,hp,by
      exact congrArg (fun w : Aux cap => w.2.val) ((indexHub cap).symm_apply_apply _)⟩)
    have clash := safe p (mem_sdiff.mpr ⟨present,untouched⟩)
    exact False.elim (clash ((σ.apply_symm_apply (d v)).symm.trans (hs z nz)))

private theorem sufficient {q n m D b : Nat} (hq : 2≤q) (hD : 0<D) (block : Fin n→Fin m) (c : Fin n→Fin q)
    (pc : proper block c) (cap : Fin q→Nat) (en : enough D block c cap b) : fits D block c cap b := by
  classical
  obtain ⟨r,k,half,root,other,covers⟩ := find_budgets hq en
  let W (v : Fin n) (y : Fin q) := weight r D k (palette block c (block v)) (c v) y
  have colorIn (v : Fin n) : c v∈palette block c (block v) := palette_iff.mpr ⟨v,rfl,rfl⟩
  have bound (v : Fin n) (y : Fin q) : W v y≤cap y := covers _ _ _ (colorIn v)
  let X := crossing cap W bound
  let H := clique cap
  have self (v) : W v (c v)=0 := by simp [W,weight,colorIn,self_weight]
  have vertexOk : extOk block H X c (hue cap) := by
    refine ⟨pc,fun e h => (mem_filter.mp h).2.2,?_⟩
    intro e he
    obtain ⟨⟨v,z,i⟩,_,rfl⟩ := mem_image.mp he
    change c v≠hue cap (indexHub cap ⟨z,_⟩)
    rw [hue_index]
    intro eq
    have zero : W v z=0 := (congrArg (W v) eq.symm).trans (self v)
    exact (Nat.not_lt_zero _) (i.isLt.trans_eq zero)
  refine ⟨_,H,X,hue cap,?_,vertexOk,?_,color_capacity cap⟩
  · calc
      X.card=∑ v,∑ y,W v y := crossing_card cap W bound
      _ = links D block c := weight_total pc r (by omega)
      _ ≤ b := en.1
  · refine ⟨fun e he => (mem_filter.mp he).2.1,?_⟩
    intro R _ er d
    constructor
    · rintro ⟨a,pd,ok,safe⟩
      have small : ∃ σ : Equiv.Perm (Fin q), (∑ v, W v (σ.symm (d v)))<D := by
        by_cases pos : ∀ z, 0<cap z
        · obtain ⟨σ,lab⟩ := positive_class pos ok
          exact ⟨σ,lt_of_le_of_lt (deficient_cost bound σ lab safe) er⟩
        · have empty : cap r=0 := by
            push Not at pos
            obtain ⟨z,no⟩ := pos
            by_cases eq : z=r
            · simpa [eq] using no
            · have := other z eq; omega
          have k0 : k=0 := by omega
          have rest (z) (nz : z≠r) : D≤cap z := by simpa [k0] using other z nz
          have binary (v z) : W v z=0 ∨ W v z=D := by unfold W weight inside; split_ifs <;> omega
          obtain ⟨σ,cost⟩ := zero_class r empty rest bound binary er ok safe
          exact ⟨σ,by omega⟩
      obtain ⟨σ,little⟩ := small
      have pg : proper block (fun v => σ.symm (d v)) := fun x y h eq => pd x y h (σ.symm.injective eq)
      have rigid := weighted_rigid pc pg r (by omega : k≤D) little
      exact ⟨σ,fun v => by simpa using congrArg σ (rigid v)⟩
    · rintro ⟨σ,eq⟩
      refine ⟨fun v => σ (hue cap v),?_,?_,?_⟩
      · intro x y blk same
        rw [eq x,eq y] at same
        exact pc x y blk (σ.injective same)
      · intro e hit
        exact σ.injective.ne (vertexOk.2.1 e hit)
      · intro e hit
        rw [eq]
        exact σ.injective.ne (vertexOk.2.2 e (mem_sdiff.mp hit).1)

private lemma perm_fixed_outside {q : Nat} (T : Finset (Fin q)) (cover : q ≤ T.card+1)
    (p : Equiv.Perm (Fin q)) (fixed : ∀ z∈T,p z=z) : ∀ z,p z=z := by
  classical
  intro z
  by_contra moved
  have nz : z∉T := fun hz => moved (fixed z hz)
  have np : p z∉T := by
    intro hz
    exact moved (p.injective (fixed _ hz))
  have hs : insert (p z) (insert z T) ⊆ (univ : Finset (Fin q)) := subset_univ _
  have hc := card_le_card hs
  have ne : p z ∉ insert z T := by simp [moved,np]
  rw [card_insert_of_notMem ne,card_insert_of_notMem nz,card_univ,Fintype.card_fin] at hc
  omega

private lemma move_cost {n m q t D : Nat} {block : Fin n → Fin m} {c : Fin n → Fin q}
    {H : Finset (Fin t × Fin t)} {X : Finset (Fin n × Fin t)} {a : Fin t → Fin q}
    (ext : extOk block H X c a) (rob : robust D block c H X)
    (i : Fin m) (outside : q≤((univ.filter (fun v => block v ≠ i)).image c).card+1)
    (z w : Fin q) (zw : z≠w) (zmem : z ∈ palette block c i) :
    D≤(X.filter (fun e => block e.1=i ∧
        ((c e.1=z ∧ a e.2=w) ∨ (c e.1=w ∧ a e.2=z)))).card := by
  classical
  let R := X.filter (fun e => block e.1=i ∧ ((c e.1=z ∧ a e.2=w) ∨ (c e.1=w ∧ a e.2=z)))
  let d (v : Fin n) := if block v=i then Equiv.swap z w (c v) else c v
  by_contra! small
  have hd : proper block d := by
    intro v u hb eq
    by_cases hi : block v=i
    · have hu : block u=i := hb ▸ hi
      exact ext.1 v u hb ((Equiv.swap z w).injective (by simpa [d,hi,hu] using eq))
    · have hu : block u≠i := hb ▸ hi
      exact ext.1 v u hb (by simpa [d,hi,hu] using eq)
  have hx : extOk block H (X\R) d a := by
    refine ⟨hd,ext.2.1,?_⟩
    intro e he eq
    obtain ⟨hx,hr⟩ := mem_sdiff.mp he
    by_cases hi : block e.1=i
    · by_cases hz : c e.1=z
      · exact hr (mem_filter.mpr ⟨hx,hi,Or.inl ⟨hz,by simpa [d,hi,hz] using eq.symm⟩⟩)
      · by_cases hw : c e.1=w
        · exact hr (mem_filter.mpr ⟨hx,hi,Or.inr ⟨hw,by simpa [d,hi,hw] using eq.symm⟩⟩)
        · exact ext.2.2 e hx (by simpa [d,hi,Equiv.swap_apply_of_ne_of_ne hz hw] using eq)
    · exact ext.2.2 e hx (by simpa [d,hi] using eq)
  obtain ⟨p,hp⟩ := (rob.2 R (filter_subset _ _) small d).mp ⟨a,hx⟩
  have fixed := perm_fixed_outside _ outside p (by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    simpa [d,(mem_filter.mp hu).2] using (hp u).symm)
  obtain ⟨v,hv,hz⟩ := palette_iff.mp zmem
  have contra := (hp v).trans (fixed _)
  exact zw (by simpa [d,hv,hz] using contra.symm)

private def cells {n m q t : Nat} (block : Fin n → Fin m) (c : Fin n → Fin q)
    (a : Fin t → Fin q) (X : Finset (Fin n × Fin t)) (i : Fin m) (x y : Fin q) :=
  X.filter (fun e => block e.1=i ∧ c e.1=x ∧ a e.2=y)

private lemma cell_cap {n m q t : Nat} {block : Fin n → Fin m} {c : Fin n → Fin q}
    (pc : proper block c) (a : Fin t → Fin q) (X : Finset (Fin n × Fin t)) (i : Fin m) (x y : Fin q) :
    (cells block c a X i x y).card ≤ (univ.filter (fun v => a v=y)).card := by
  classical
  apply card_le_card_of_injOn Prod.snd
  · intro e he
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2.2.2⟩
  · intro e he f hf eq
    have h := (mem_filter.mp he).2
    have g := (mem_filter.mp hf).2
    exact Prod.ext (pc _ _ (h.1.trans g.1.symm) (h.2.1.trans g.2.1.symm)) eq

private lemma cell_absent {n m q t : Nat} {block : Fin n → Fin m} {c : Fin n → Fin q}
    (a : Fin t → Fin q) (X : Finset (Fin n × Fin t)) (i : Fin m) (x y : Fin q)
    (absent : x∉palette block c i) : (cells block c a X i x y).card=0 := by
  classical
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  have h := (mem_filter.mp he).2
  exact absent (palette_iff.mpr ⟨e.1,h.1,h.2.1⟩)

private lemma pair_cost {n m q t D : Nat} {block : Fin n → Fin m} {c : Fin n → Fin q}
    {H : Finset (Fin t × Fin t)} {X : Finset (Fin n × Fin t)} {a : Fin t → Fin q}
    (ext : extOk block H X c a) (rob : robust D block c H X)
    (i : Fin m) (outside : q≤((univ.filter (fun v => block v ≠ i)).image c).card+1)
    (z w : Fin q) (zw : z≠w) (zmem : z ∈ palette block c i) :
    D≤(cells block c a X i z w).card+(cells block c a X i w z).card := by
  classical
  apply le_trans (move_cost ext rob i outside z w zw zmem)
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro e he
  obtain ⟨hx,hi,h|h⟩ := mem_filter.mp he
  · exact mem_union_left _ (mem_filter.mpr ⟨hx,hi,h⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨hx,hi,h⟩)

private lemma palette_lower {q D : Nat} (A : Finset (Fin q)) (u : Fin q → Fin q → Nat)
    (pair : ∀ x∈A,∀ y∈A,x≠y → D≤u x y+u y x) :
    D*(A.card.choose 2)≤∑ x∈A,∑ y∈A,u x y := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x A fresh ih =>
    have sub (y) (hy : y∈A) : y ∈ insert x A := mem_insert_of_mem hy
    have lower := ih (fun i hi j hj ne => pair _ (sub i hi) _ (sub j hj) ne)
    have bump : D*A.card≤(∑ y∈A,u x y)+(∑ y∈A,u y x) := by
      rw [←sum_add_distrib]
      calc
        _ = ∑ _∈A,D := by simp [Nat.mul_comm]
        _ ≤ _ := sum_le_sum (fun y hy => pair _ (mem_insert_self _ _) _ (sub y hy) (fun eq => fresh (eq ▸ hy)))
    simp only [sum_insert fresh,Finset.sum_add_distrib,card_insert_of_notMem fresh,Nat.choose_succ_succ,Nat.choose_one_right,Nat.mul_add]
    change D*A.card + D*(A.card.choose 2) ≤ _
    omega

private lemma cells_total {n m q t : Nat} (block : Fin n → Fin m) (c : Fin n → Fin q)
    (a : Fin t → Fin q) (X : Finset (Fin n × Fin t)) :
    (∑ i : Fin m, ∑ x∈palette block c i, ∑ y : Fin q, (cells block c a X i x y).card)=X.card := by
  classical
  symm
  calc
    X.card = ∑ i : Fin m,(X.filter fun e => block e.1=i).card :=
      card_eq_sum_card_fiberwise (f:=fun e : Fin n × Fin t => block e.1) (fun _ _ => mem_univ _)
    _ = _ := by
      apply sum_congr rfl
      intro i _
      rw [card_eq_sum_card_fiberwise (f:=fun e : Fin n × Fin t => c e.1) (t:=palette block c i)
        (fun e he => palette_iff.mpr ⟨e.1,(mem_filter.mp he).2,rfl⟩)]
      apply sum_congr rfl
      intro x _
      rw [card_eq_sum_card_fiberwise (f:=fun e : Fin n × Fin t => a e.2) (t:=univ) (fun _ _ => mem_univ _)]
      apply sum_congr rfl
      intro y _
      congr 1
      ext e
      simp [cells,and_assoc]

private theorem necessary {q n m D b : Nat} (hq : 2 ≤ q) (hm : 0 < m) (hD : 0 < D)
    (block : Fin n → Fin m) (c : Fin n → Fin q) (pc : proper block c)
    (non : ∀ i, (palette block c i).Nonempty)
    (outside : ∀ i : Fin m, q ≤ ((univ.filter (fun v => block v ≠ i)).image c).card+1)
    (cap : Fin q → Nat) (f : fits D block c cap b) : enough D block c cap b := by
  classical
  obtain ⟨t,H,X,a,budget,ex,rob,capOK⟩ := f
  let u (i : Fin m) (x y : Fin q) := (cells block c a X i x y).card
  have p (i x y) (ne : x≠y) (mem : x∈palette block c i) : D≤u i x y+u i y x :=
    pair_cost ex rob i (outside i) x y ne mem
  have no (i x y) (absent : y∉palette block c i) (hx : x∈palette block c i) : D≤u i x y := by
    have z : u i y x=0 := cell_absent a X i y x absent
    have h := p i x y (fun eq => absent (eq ▸ hx)) hx
    omega
  have upper (i x y) : u i x y≤cap y := le_trans (cell_cap pc a X i x y) (capOK y)
  refine ⟨?_,?_,?_⟩
  · apply le_trans _ budget
    rw [←cells_total block c a X]
    unfold links
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i _
    let A := palette block c i
    change D*(A.card*(q-A.card)+A.card.choose 2)≤∑ x∈A,∑ y : Fin q,u i x y
    have inner := palette_lower A (u i) (fun x hx y _ ne => p i x y ne hx)
    have outer : A.card*((q-A.card)*D)≤∑ x∈A,∑ y∈Aᶜ,u i x y := by
      calc
        _ = ∑ _∈A,∑ _∈Aᶜ,D := by simp [card_compl]
        _ ≤ _ := sum_le_sum (fun x hx => sum_le_sum (fun y hy => no i x y (mem_compl.mp hy) hx))
    have split (x : Fin q) := Finset.sum_add_sum_compl A (u i x)
    simp_rw [←split]
    rw [sum_add_distrib]
    calc
      _ = D*(A.card.choose 2)+A.card*((q-A.card)*D) := by ring
      _ ≤ _ := Nat.add_le_add inner outer
  · intro y hy
    rw [common_iff] at hy
    push_neg at hy
    obtain ⟨i,miss⟩ := hy
    obtain ⟨x,hx⟩ := non i
    exact le_trans (no i x y miss hx) (upper i x y)
  · intro z hz w _ ne
    let i : Fin m := ⟨0,hm⟩
    have h := p i z w ne ((common_iff.mp hz) i)
    have a1 := upper i z w
    have a2 := upper i w z
    omega

private theorem normFilter {α : Type*} (p : α → Prop) [d : DecidablePred p] (s : Finset α) :
    @Finset.filter α p d s = @Finset.filter α p (fun a => Classical.propDecidable (p a)) s := by
  rw [Subsingleton.elim d (fun a => Classical.propDecidable (p a))]
private theorem normImage {α β : Type*} [d : DecidableEq β] (f : α → β) (s : Finset α) :
    s.image f = (letI : DecidableEq β := fun a b => Classical.propDecidable (a=b); s.image f) := by
  have h : d=(fun a b : β => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  subst d; rfl
private theorem normDiff {α : Type*} [d : DecidableEq α] (x y : Finset α) :
    x \ y = (letI : DecidableEq α := fun a b => Classical.propDecidable (a=b); x \ y) := by
  have h : d=(fun a b : α => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  subst d; rfl

end PEqualNP.Outside.L_lib_3100

open PEqualNP.Outside.L_lib_3100 in
theorem PEqualNP.Outside.L_lib_3100 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ q n m D : Nat, 2 ≤ q → 0 < m → 0 < D →
  let Q := Fin q
  let V := Fin n
  let J := Fin m
  ∀ (block : V → J) (c : V → Q),
    let U := (Finset.univ : Finset V)
    let K := (Finset.univ : Finset Q)
    let palette := fun (i : J) => (U.filter (fun v => block v = i)).image c
    let common := K.filter (fun a => ∀ i : J, a ∈ palette i)
    let proper := fun (d : V → Q) => ∀ v w : V, block v = block w → d v = d w → v = w
    let ext := fun (t : Nat) (H : Finset (Fin t × Fin t)) (X : Finset (V × Fin t))
      (d : V → Q) (a : Fin t → Q) =>
      proper d ∧ (∀ e ∈ H, a e.1 ≠ a e.2) ∧ ∀ e ∈ X, d e.1 ≠ a e.2
    let robust := fun (t : Nat) (H : Finset (Fin t × Fin t)) (X : Finset (V × Fin t)) =>
      (∀ e ∈ H, e.1 < e.2) ∧ ∀ R : Finset (V × Fin t), R ⊆ X → R.card < D →
        ∀ d : V → Q, ((∃ a : Fin t → Q, ext t H (X \ R) d a) ↔
          ∃ s : Equiv.Perm Q, ∀ v : V, d v = s (c v))
    let links := D * (Finset.univ : Finset J).sum (fun i =>
      (palette i).card * (q - (palette i).card) + Nat.choose (palette i).card 2)
    proper c → (∀ i : J, (palette i).Nonempty) →
    (∀ i : J, q ≤ ((U.filter (fun v => block v ≠ i)).image c).card + 1) →
    ∀ (cap : Q → Nat) (b : Nat),
      ((∃ (t : Nat) (H : Finset (Fin t × Fin t)) (X : Finset (V × Fin t)) (a : Fin t → Q),
        X.card ≤ b ∧ ext t H X c a ∧ robust t H X ∧
        ∀ z : Q, ((Finset.univ : Finset (Fin t)).filter (fun v => a v = z)).card ≤ cap z) ↔
      links ≤ b ∧ (∀ z : Q, z ∉ common → D ≤ cap z) ∧
        ∀ z ∈ common, ∀ w ∈ common, z ≠ w → D ≤ cap z + cap w) := by
  intro q n m D hq hm hD Q V J block c U K paletteL commonL properL extL robustL linksL pc non outside cap b
  have p : proper block c := pc
  have pa : ∀ i, (palette block c i).Nonempty := by
    simpa only [paletteL,palette,U,V,Q,J,normFilter,normImage] using non
  have o : ∀ i : Fin m, q ≤ ((Finset.univ.filter (fun v => block v ≠ i)).image c).card+1 := by
    simpa only [U,V,Q,J,normFilter,normImage] using outside
  have iff : fits D block c cap b ↔ enough D block c cap b :=
    ⟨necessary hq hm hD block c p pa o cap,sufficient hq hD block c p cap⟩
  simpa only [fits,enough,links,linksL,extOk,extL,robust,robustL,proper,properL,common,commonL,palette,paletteL,U,K,Q,V,J,normFilter,normImage,normDiff] using iff
