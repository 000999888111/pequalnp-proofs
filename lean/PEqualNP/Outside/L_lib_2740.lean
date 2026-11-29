import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2740_aux

abbrev Pins (k : ℕ) := Finset (Fin k)

structure Sweep (k : ℕ) where
  c : ℕ
  x : Fin k → ℕ
  w : Fin k → ℕ
  β : Fin k → ℚ
  R : Fin k → Fin k → Prop
  wpos : ∀ i, 0 < w i
  refl : ∀ i, R i i
  trans : ∀ {i j z}, R i j → R j z → R i z
  track : ∀ {i j}, R i j → β i = β j

variable {k : ℕ} (d : Sweep k)

def h (i : Fin k) : ℚ := (d.x i : ℚ) + d.β i * (d.w i : ℚ)

def closed (X : Pins k) := ∀ i j, d.R i j → i ∈ X → j ∈ X

noncomputable def cls (i : Fin k) : Pins k := by
  classical
  exact Finset.univ.filter (fun j => d.R i j ∧ d.R j i)

theorem memCls {i j : Fin k} : j ∈ cls d i ↔ d.R i j ∧ d.R j i := by
  classical
  simp [cls]

theorem clsSelf (i : Fin k) : i ∈ cls d i :=
  (memCls d).mpr ⟨d.refl i,d.refl i⟩

theorem clsCongr {i j : Fin k} (a : d.R i j) (b : d.R j i) : cls d i = cls d j := by
  ext z
  simp only [memCls]
  exact ⟨fun ⟨p,q⟩ => ⟨d.trans b p,d.trans q a⟩,
    fun ⟨p,q⟩ => ⟨d.trans a p,d.trans q b⟩⟩

noncomputable def classes : Finset (Pins k) := Finset.univ.image (cls d)

theorem clsIn (i : Fin k) : cls d i ∈ classes d := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

theorem classNonempty {C : Pins k} (hC : C ∈ classes d) : C.Nonempty := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hC
  exact ⟨i,clsSelf d i⟩

theorem clsMem {C : Pins k} (hC : C ∈ classes d) {i : Fin k} (hi : i ∈ C) :
    cls d i = C := by
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hC
  exact clsCongr d ((memCls d).mp hi).2 ((memCls d).mp hi).1

theorem inClassMutual {C : Pins k} (hC : C ∈ classes d) {i j : Fin k} (hi : i ∈ C) (hj : j ∈ C) :
    d.R i j ∧ d.R j i := by
  exact (memCls d).mp ((clsMem d hC hi).symm ▸ hj)

theorem classSum {M : Type*} [AddCommMonoid M] (X : Pins k) (f : Fin k → M) :
    X.sum f = ∑ C ∈ classes d, (C ∩ X).sum f := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g:=cls d) (fun i _ => clsIn d i)]
  apply Finset.sum_congr rfl
  intro C hC
  congr 1
  apply Finset.ext
  intro i
  rw [Finset.mem_filter,Finset.mem_inter]
  constructor
  · intro ⟨hi,eq⟩
    exact ⟨eq ▸ clsSelf d i,hi⟩
  · intro ⟨hi,hx⟩
    exact ⟨hx,clsMem d hC hi⟩

def strict (i j : Fin k) := d.R i j ∧ ¬ d.R j i

theorem strictTrans {a b c : Fin k} (ab : strict d a b) (bc : strict d b c) : strict d a c :=
  ⟨d.trans ab.1 bc.1,fun rev => ab.2 (d.trans bc.1 rev)⟩

def less (C D : Pins k) := ∃ i ∈ C, ∃ j ∈ D, strict d i j

theorem lessRep {C D : Pins k} (hC : C ∈ classes d) (hD : D ∈ classes d)
    {i j : Fin k} (hi : i ∈ C) (hj : j ∈ D) (lt : less d C D) : strict d i j := by
  obtain ⟨a,ha,b,hb,ab⟩ := lt
  have ia := inClassMutual d hC hi ha
  have bj := inClassMutual d hD hb hj
  exact ⟨d.trans (d.trans ia.1 ab.1) bj.1,fun rev => ab.2 (d.trans (d.trans bj.1 rev) ia.1)⟩

theorem lessIrrefl {C : Pins k} (hC : C ∈ classes d) : ¬less d C C := by
  intro ⟨i,hi,j,hj,lt⟩
  exact lt.2 (inClassMutual d hC hi hj).2

theorem lessTrans {C D F : Pins k} (hD : D ∈ classes d)
    (CD : less d C D) (DF : less d D F) : less d C F := by
  obtain ⟨a,ha,b,hb,ab⟩ := CD
  obtain ⟨i,hi,j,hj,ij⟩ := DF
  have bi := inClassMutual d hD hb hi
  exact ⟨a,ha,j,hj,⟨d.trans (d.trans ab.1 bi.1) ij.1,
    fun rev => ij.2 (d.trans (d.trans rev ab.1) bi.1)⟩⟩

def immediate (C D : Pins k) :=
  less d C D ∧ ¬∃ M ∈ classes d, less d C M ∧ less d M D

noncomputable def links : Finset (Pins k × Pins k) := by
  classical
  exact ((classes d) ×ˢ (classes d)).filter (fun e => immediate d e.1 e.2)

theorem linkMem {C D : Pins k} :
    (C,D) ∈ links d ↔ C ∈ classes d ∧ D ∈ classes d ∧ immediate d C D := by
  classical
  simp [links,and_assoc]

def positivePins : Pins k := Finset.univ.filter (fun i => 0 < h d i)

theorem positivePinMem (i : Fin k) : i ∈ positivePins d ↔ 0 < h d i := by
  simp [positivePins]

noncomputable def positive : Finset (Pins k) :=
  (positivePins d).image (cls d)

theorem memPositive {C : Pins k} :
    C ∈ positive d ↔ C ∈ classes d ∧ ∃ i ∈ C, 0 < h d i := by
  constructor
  · intro hc
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hc
    exact ⟨clsIn d i,i,clsSelf d i,(positivePinMem d i).mp hi⟩
  · rintro ⟨hC,i,hi,hp⟩
    exact Finset.mem_image.mpr ⟨i,(positivePinMem d i).mpr hp,clsMem d hC hi⟩

theorem strictPositive (hn : ∀ i, 0 ≤ h d i) (zero : ∀ i, h d i = 0 → ∀ j, d.R i j → i = j)
    {C : Pins k} (hC : C ∈ positive d) {i : Fin k} (hi : i ∈ C) : 0 < h d i := by
  obtain ⟨hc,j,hj,hjp⟩ := (memPositive d).mp hC
  by_contra no
  have z : h d i = 0 := le_antisymm (le_of_not_gt no) (hn i)
  have ij := zero i z j (inClassMutual d hc hi hj).1
  exact (ne_of_gt hjp) (ij ▸ z)

theorem zeroClass (zero : ∀ i, h d i = 0 → ∀ j, d.R i j → i = j)
    {i : Fin k} (z : h d i = 0) : cls d i = {i} := by
  ext j
  rw [Finset.mem_singleton]
  constructor
  · intro hj
    exact (zero i z j ((memCls d).mp hj).1).symm
  · rintro rfl
    exact clsSelf d j

noncomputable def above (C : Pins k) : Finset (Pins k) := by
  classical
  exact (classes d).filter (less d C)

theorem aboveStrict {C D : Pins k} (hD : D ∈ classes d) (lt : less d C D) :
    (above d D).card < (above d C).card := by
  classical
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro F hF
    obtain ⟨hf,df⟩ := Finset.mem_filter.mp hF
    exact Finset.mem_filter.mpr ⟨hf,lessTrans d hD lt df⟩
  · intro eq
    have h : D ∈ above d C := Finset.mem_filter.mpr ⟨hD,lt⟩
    rw [← eq] at h
    exact lessIrrefl d hD (Finset.mem_filter.mp h).2

theorem closedFromLinks {X : Pins k}
    (full : ∀ i, i ∈ X → cls d i ⊆ X)
    (follow : ∀ C D, (C,D) ∈ links d → C ⊆ X → D ⊆ X) :
    closed d X := by
  classical
  have transClosure : ∀ n : ℕ, ∀ C ∈ classes d, (above d C).card = n →
      ∀ D ∈ classes d, less d C D → C ⊆ X → D ⊆ X := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro C hC hsize D hD CD onC
      let candidates := (classes d).filter (fun M => less d C M ∧ (M = D ∨ less d M D))
      have here : D ∈ candidates := Finset.mem_filter.mpr ⟨hD,CD,Or.inl rfl⟩
      obtain ⟨M,hM,largest⟩ := Finset.exists_max_image candidates (fun F => (above d F).card) ⟨D,here⟩
      obtain ⟨mClass,CM,mEnd⟩ := Finset.mem_filter.mp hM
      have direct : immediate d C M := by
        refine ⟨CM,?_⟩
        rintro ⟨F,fClass,CF,FM⟩
        have FD : less d F D := mEnd.elim (fun eq => eq ▸ FM) (lessTrans d mClass FM)
        have fCand : F ∈ candidates := Finset.mem_filter.mpr ⟨fClass,CF,Or.inr FD⟩
        exact (not_le_of_gt (aboveStrict d mClass FM)) (largest F fCand)
      have onM := follow C M ((linkMem d).mpr ⟨hC,mClass,direct⟩) onC
      rcases mEnd with eq | MD
      · exact eq ▸ onM
      · exact ih _ ((aboveStrict d mClass CM).trans_eq hsize) M mClass rfl D hD MD onM
  intro i j ij hi
  by_cases ji : d.R j i
  · exact full i hi ((memCls d).mpr ⟨ij,ji⟩)
  · have lt : less d (cls d i) (cls d j) :=
      ⟨i,clsSelf d i,j,clsSelf d j,ij,ji⟩
    exact transClosure _ (cls d i) (clsIn d i) rfl (cls d j) (clsIn d j) lt
      (full i hi) (clsSelf d j)

section SweepIdentities
variable {k l : ℕ} (d : Sweep k) (N : Fin l → Pins k) (u : Fin l → ℕ)

def paidStars (X : Pins k) : Finset (Fin l) :=
  Finset.univ.filter (fun a => (N a).Nonempty ∧ N a ⊆ X)

def realStars : Finset (Fin l) := Finset.univ.filter (fun a => (N a).Nonempty)

def mass : ℕ := (realStars N).sum u

def credit (X : Pins k) : ℕ := (paidStars N X).sum u

def cost (X : Pins k) : ℕ :=
  X.sum d.x + (Finset.univ.filter (fun a => ¬N a ⊆ X)).sum u

def price (t : ℚ) (X : Pins k) : ℚ :=
  (cost d N u X : ℚ) + t * ((X.sum d.w : ℕ) : ℚ)

def targetPrice (t : ℚ) : ℚ :=
  d.c + ∑ i : Fin k, (d.w i : ℚ) * min 0 (t-d.β i)

def threshold (t : ℚ) (X : Pins k) :=
  (∀ i, t < d.β i → i ∈ X) ∧ (∀ i, d.β i < t → i ∉ X)

def menu (t : ℚ) (X : Pins k) := threshold d t X ∧ closed d X

def agrees :=
  ∀ t X, ((∀ Y, price d N u t X ≤ price d N u t Y) ↔ menu d t X) ∧
    (menu d t X → price d N u t X = targetPrice d t)

theorem paidMem {X : Pins k} {a : Fin l} :
    a ∈ paidStars N X ↔ (N a).Nonempty ∧ N a ⊆ X := by simp [paidStars]

theorem realMem {a : Fin l} : a ∈ realStars N ↔ (N a).Nonempty := by simp [realStars]

theorem paidMono {X Y : Pins k} (xy : X ⊆ Y) : paidStars N X ⊆ paidStars N Y := by
  intro a ha
  obtain ⟨hne,hs⟩ := (paidMem N).mp ha
  exact (paidMem N).mpr ⟨hne,hs.trans xy⟩

theorem paidReal (X : Pins k) : paidStars N X ⊆ realStars N := by
  intro a ha
  exact (realMem N).mpr ((paidMem N).mp ha).1

theorem creditEmpty : credit N u ∅ = 0 := by
  apply Finset.sum_eq_zero
  intro a ha
  obtain ⟨⟨j,hj⟩,sub⟩ := (paidMem N).mp ha
  exact (Finset.notMem_empty j (sub hj)).elim

theorem costCredit (X : Pins k) : cost d N u X + credit N u X = X.sum d.x + mass N u := by
  have eq : Finset.univ.filter (fun a => ¬N a ⊆ X) = realStars N \ paidStars N X := by
    apply Finset.ext
    intro a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_sdiff,realMem,paidMem]
    constructor
    · intro no
      have ne : (N a).Nonempty := by
        by_contra hn
        exact no ((Finset.not_nonempty_iff_eq_empty.mp hn).symm ▸ Finset.empty_subset X)
      exact ⟨ne,fun h => no h.2⟩
    · rintro ⟨ne,no⟩ sub
      exact no ⟨ne,sub⟩
  unfold cost credit mass
  rw [eq,add_assoc,Finset.sum_sdiff (paidReal N X)]

def high (t : ℚ) : Pins k := Finset.univ.filter (fun i => t < d.β i)

theorem highMem {t : ℚ} {i : Fin k} : i ∈ high d t ↔ t < d.β i := by simp [high]

theorem highMenu (t : ℚ) : menu d t (high d t) := by
  refine ⟨⟨fun i hi => (highMem d).mpr hi,fun i hi hm => hi.not_gt ((highMem d).mp hm)⟩,?_⟩
  intro i j ij hi
  exact (highMem d).mpr ((d.track ij) ▸ (highMem d).mp hi)

theorem massOfAgree (ag : agrees d N u) : mass N u = d.c := by
  let t : ℚ := 1 + ∑ i : Fin k, |d.β i|
  have top (i : Fin k) : d.β i < t := by
    have hb : |d.β i| ≤ ∑ j : Fin k, |d.β j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (d.β j)) (Finset.mem_univ i)
    unfold t
    linarith [le_abs_self (d.β i)]
  have m : menu d t (∅ : Pins k) := by
    refine ⟨⟨fun i hi => ((top i).asymm hi).elim,by simp⟩,?_⟩
    simp [closed]
  have eq := (ag t ∅).2 m
  have tgt : targetPrice d t = (d.c : ℚ) := by
    unfold targetPrice
    have shift : (∑ i : Fin k, (d.w i : ℚ) * min 0 (t-d.β i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [min_eq_left (sub_nonneg.mpr (top i).le),mul_zero]
    rw [shift,add_zero]
  rw [tgt] at eq
  simp only [price,Finset.sum_empty,Nat.cast_zero,mul_zero,add_zero] at eq
  have partition := costCredit d N u (∅ : Pins k)
  rw [creditEmpty,Finset.sum_empty,zero_add,add_zero] at partition
  exact_mod_cast partition ▸ eq

def localLoss (t : ℚ) (X : Pins k) (i : Fin k) : ℚ :=
  (d.w i : ℚ) * ((if i ∈ X then t-d.β i else 0) - min 0 (t-d.β i))

def loss (t : ℚ) (X : Pins k) : ℚ := ∑ i : Fin k, localLoss d t X i

theorem localLossNonneg (t : ℚ) (X : Pins k) (i : Fin k) : 0 ≤ localLoss d t X i := by
  unfold localLoss
  apply mul_nonneg (by positivity)
  split
  · exact sub_nonneg.mpr (min_le_right _ _)
  · exact sub_nonneg.mpr (min_le_left _ _)

theorem lossNonneg (t : ℚ) (X : Pins k) : 0 ≤ loss d t X :=
  Finset.sum_nonneg (fun i _ => localLossNonneg d t X i)

theorem lossZero (t : ℚ) (X : Pins k) : loss d t X = 0 ↔ threshold d t X := by
  unfold loss
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => localLossNonneg d t X i)]
  constructor
  · intro lz
    have loc (i : Fin k) : (if i ∈ X then t-d.β i else 0) = min 0 (t-d.β i) := by
      have wp : 0 < (d.w i : ℚ) := by exact_mod_cast d.wpos i
      exact sub_eq_zero.mp ((mul_eq_zero.mp (lz i (Finset.mem_univ _))).resolve_left (ne_of_gt wp))
    constructor
    · intro i lt
      by_contra no
      have z := loc i
      rw [ite_eq_right no,min_eq_right (sub_nonpos.mpr lt.le)] at z
      linarith
    · intro i lt inc
      have z := loc i
      rw [ite_eq_left inc,min_eq_left (sub_nonneg.mpr lt.le)] at z
      linarith
  · rintro ⟨someOn,someOff⟩ i _
    by_cases inX : i ∈ X
    · have hβ : t ≤ d.β i := le_of_not_gt (fun lt => someOff i lt inX)
      simp [localLoss,inX,min_eq_right (sub_nonpos.mpr hβ)]
    · have hβ : d.β i ≤ t := le_of_not_gt (fun lt => inX (someOn i lt))
      simp [localLoss,inX,min_eq_left (sub_nonneg.mpr hβ)]

theorem priceDelta (mc : mass N u = d.c) (t : ℚ) (X : Pins k) :
    price d N u t X - targetPrice d t =
      X.sum (h d) - (credit N u X : ℚ) + loss d t X := by
  have costEq : (cost d N u X : ℚ) + (credit N u X : ℚ) =
      ((X.sum d.x : ℕ) : ℚ) + (d.c : ℚ) := by
    exact_mod_cast (costCredit d N u X).trans (congrArg (fun z => X.sum d.x + z) mc)
  have sel : (∑ i : Fin k, (d.w i : ℚ) * (if i ∈ X then t-d.β i else 0)) =
      ∑ i ∈ X, (d.w i : ℚ) * (t-d.β i) := by
    simp_rw [mul_ite,mul_zero]
    rw [← Finset.sum_filter]
    simp
  have drift : X.sum (h d) + (∑ i ∈ X, (d.w i : ℚ) * (t-d.β i)) =
      ((X.sum d.x : ℕ) : ℚ) + t * ((X.sum d.w : ℕ) : ℚ) := by
    unfold h
    push_cast
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  unfold loss localLoss
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib,sel]
  unfold price targetPrice
  linarith only [costEq,drift]

theorem creditRead (ag : agrees d N u) (mc : mass N u = d.c) (t : ℚ) {X : Pins k}
    (tx : threshold d t X) :
    (closed d X → (credit N u X : ℚ) = X.sum (h d)) ∧
    (¬closed d X → (credit N u X : ℚ) < X.sum (h d)) := by
  have lossGone := (lossZero d t X).mpr tx
  have diff := priceDelta d N u mc t X
  rw [lossGone,add_zero] at diff
  constructor
  · intro cl
    have eq := (ag t X).2 ⟨tx,cl⟩
    linarith
  · intro notCl
    have refMenu := highMenu d t
    have refEq := (ag t (high d t)).2 refMenu
    have cmp (Y : Pins k) : targetPrice d t ≤ price d N u t Y := by
      rw [← refEq]
      exact ((ag t (high d t)).1.mpr refMenu) Y
    have ne : targetPrice d t ≠ price d N u t X := by
      intro eq
      apply notCl
      exact ((ag t X).1.mp (fun Y => eq ▸ cmp Y)).2
    linarith [lt_of_le_of_ne (cmp X) ne]

theorem agreeFromCredit (mc : mass N u = d.c)
    (bound : ∀ X, (credit N u X : ℚ) ≤ X.sum (h d))
    (exactClosed : ∀ X, (credit N u X : ℚ) = X.sum (h d) ↔ closed d X) :
    agrees d N u := by
  intro t X
  have compare (Y : Pins k) : targetPrice d t ≤ price d N u t Y := by
    linarith [priceDelta d N u mc t Y,bound Y,lossNonneg d t Y]
  have ties (Y : Pins k) : price d N u t Y = targetPrice d t ↔ menu d t Y := by
    have split' := priceDelta d N u mc t Y
    constructor
    · intro eq
      have ll := lossNonneg d t Y
      have b := bound Y
      exact ⟨(lossZero d t Y).mp (by linarith),
        (exactClosed Y).mp (by linarith)⟩
    · rintro ⟨tx,cl⟩
      have z := (lossZero d t Y).mpr tx
      have v := (exactClosed Y).mpr cl
      linarith
  refine ⟨⟨?_,fun mm Y => (ties X).mpr mm ▸ compare Y⟩,(ties X).mpr⟩
  intro opt
  have refEq := (ties (high d t)).mpr (highMenu d t)
  exact (ties X).mp (le_antisymm (refEq ▸ opt _) (compare X))

end SweepIdentities

section Regions
variable {k : ℕ} (d : Sweep k)

noncomputable def successor (i : Fin k) : Pins k := by
  classical
  exact Finset.univ.filter (strict d i)

noncomputable def baseWord (i : Fin k) := high d (d.β i) ∪ successor d i

noncomputable def rootWord (i : Fin k) := baseWord d i ∪ cls d i

theorem succMem {i j : Fin k} : j ∈ successor d i ↔ strict d i j := by
  classical
  simp [successor]

theorem baseMem {i j : Fin k} : j ∈ baseWord d i ↔ d.β i < d.β j ∨ strict d i j := by
  simp only [baseWord,Finset.mem_union,highMem,succMem]

theorem rootWordMem {i j : Fin k} : j ∈ rootWord d i ↔ d.β i < d.β j ∨ d.R i j := by
  classical
  simp only [rootWord,Finset.mem_union,baseMem,memCls]
  unfold strict
  tauto

theorem baseDisjoint (i : Fin k) : Disjoint (baseWord d i) (cls d i) := by
  apply Finset.disjoint_left.mpr
  intro j hb hc
  obtain ⟨ij,ji⟩ := (memCls d).mp hc
  exact ((baseMem d).mp hb).elim (fun h => h.ne (d.track ij)) (fun h => h.2 ji)

theorem baseClosed (i : Fin k) : closed d (baseWord d i) := by
  intro a b ab ha
  apply (baseMem d).mpr
  rcases (baseMem d).mp ha with lt | is
  · exact Or.inl ((d.track ab) ▸ lt)
  · exact Or.inr ⟨d.trans is.1 ab,fun ba => is.2 (d.trans ab ba)⟩

theorem rootClosed (i : Fin k) : closed d (rootWord d i) := by
  intro a b ab ha
  apply (rootWordMem d).mpr
  exact ((rootWordMem d).mp ha).elim (fun h => Or.inl ((d.track ab) ▸ h))
    (fun h => Or.inr (d.trans h ab))

theorem betweenThreshold {i : Fin k} {Y : Pins k}
    (hi : high d (d.β i) ⊆ Y) (lo : Y ⊆ rootWord d i) : threshold d (d.β i) Y := by
  refine ⟨fun j lt => hi ((highMem d).mpr lt),?_⟩
  intro j lt hj
  exact ((rootWordMem d).mp (lo hj)).elim (fun rev => lt.asymm rev) (fun ij => lt.ne (d.track ij).symm)

theorem cutBaseClosed {i : Fin k} {D : Pins k} (edge : (cls d i,D) ∈ links d) :
    closed d (baseWord d i \ D) := by
  obtain ⟨ci,dClass,direct⟩ := (linkMem d).mp edge
  intro a b ab ha
  obtain ⟨haBase,haNot⟩ := Finset.mem_sdiff.mp ha
  refine Finset.mem_sdiff.mpr ⟨baseClosed d i a b ab haBase,?_⟩
  intro hb
  have ib := lessRep d ci dClass (clsSelf d i) hb direct.1
  have ia : strict d i a := by
    rcases (baseMem d).mp haBase with higher | strict'
    · have eq := (d.track ab).trans (d.track ib.1).symm
      exact (higher.ne eq.symm).elim
    · exact strict'
  have strictAB : strict d a b := ⟨ab,fun ba => haNot ((clsMem d dClass hb) ▸ (memCls d).mpr ⟨ba,ab⟩)⟩
  exact direct.2 ⟨cls d a,clsIn d a,⟨i,clsSelf d i,a,clsSelf d a,ia⟩,
    ⟨a,clsSelf d a,b,hb,strictAB⟩⟩

theorem cutHigh {i : Fin k} {D : Pins k} (edge : (cls d i,D) ∈ links d) :
    high d (d.β i) ⊆ baseWord d i \ D := by
  obtain ⟨ci,cd,lt⟩ := (linkMem d).mp edge
  intro j hj
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hj,?_⟩
  intro jd
  have reach := lessRep d ci cd (clsSelf d i) jd lt.1
  exact ((highMem d).mp hj).ne (d.track reach.1)

end Regions

section Partition
variable {k l : ℕ} (d : Sweep k) (N : Fin l → Pins k) (u : Fin l → ℕ)

noncomputable def rootGroup (i : Fin k) := paidStars N (rootWord d i) \ paidStars N (baseWord d i)

theorem rootGroupMem {i : Fin k} {a : Fin l} :
    a ∈ rootGroup d N i ↔ N a ⊆ rootWord d i ∧ (N a ∩ cls d i).Nonempty := by
  classical
  unfold rootGroup
  rw [Finset.mem_sdiff,paidMem,paidMem]
  constructor
  · rintro ⟨⟨ne,root⟩,notBase⟩
    refine ⟨root,?_⟩
    by_contra no
    apply notBase
    refine ⟨ne,fun j hj => ?_⟩
    exact (Finset.mem_union.mp (root hj)).elim id (fun ij =>
      (no ⟨j,Finset.mem_inter.mpr ⟨hj,ij⟩⟩).elim)
  · rintro ⟨rs,j,hj⟩
    obtain ⟨jn,jc⟩ := Finset.mem_inter.mp hj
    exact ⟨⟨⟨j,jn⟩,rs⟩,fun hb => (Finset.disjoint_left.mp (baseDisjoint d i)) (hb.2 jn) jc⟩

theorem rootsUnique {i j : Fin k} {a : Fin l}
    (hi : a ∈ rootGroup d N i) (hj : a ∈ rootGroup d N j) :
    cls d i = cls d j := by
  obtain ⟨iSub,p,hp⟩ := (rootGroupMem d N).mp hi
  obtain ⟨jSub,q,hq⟩ := (rootGroupMem d N).mp hj
  obtain ⟨pn,pc⟩ := Finset.mem_inter.mp hp
  obtain ⟨qn,qc⟩ := Finset.mem_inter.mp hq
  have ep := d.track ((memCls d).mp pc).1
  have eq := d.track ((memCls d).mp qc).1
  have iq := (rootWordMem d).mp (iSub qn)
  have jp := (rootWordMem d).mp (jSub pn)
  have iJ : d.β i ≤ d.β j := by rw [eq]; exact iq.elim le_of_lt (fun r => (d.track r).le)
  have jI : d.β j ≤ d.β i := by rw [ep]; exact jp.elim le_of_lt (fun r => (d.track r).le)
  have beq := le_antisymm iJ jI
  have iq' := iq.resolve_left (by rw [← eq,beq]; exact lt_irrefl _)
  have jp' := jp.resolve_left (by rw [← ep,beq]; exact lt_irrefl _)
  exact clsCongr d (d.trans iq' ((memCls d).mp qc).2) (d.trans jp' ((memCls d).mp pc).2)

theorem rootMass (ag : agrees d N u) (mc : mass N u = d.c) (i : Fin k) :
    (((rootGroup d N i).sum u : ℕ) : ℚ) = (cls d i).sum (h d) := by
  have bsub : baseWord d i ⊆ rootWord d i := Finset.subset_union_left
  have thB := betweenThreshold d (Finset.subset_union_left : high d (d.β i) ⊆ baseWord d i) bsub
  have thR := betweenThreshold d ((Finset.subset_union_left : high d (d.β i) ⊆ baseWord d i).trans bsub)
    (show rootWord d i ⊆ rootWord d i from fun _ h => h)
  have B : (credit N u (baseWord d i) : ℚ) = (baseWord d i).sum (h d) :=
    (creditRead d N u ag mc (d.β i) thB).1 (baseClosed d i)
  have R := (creditRead d N u ag mc (d.β i) thR).1 (rootClosed d i)
  have D : (((rootGroup d N i).sum u : ℕ) : ℚ) + (credit N u (baseWord d i) : ℚ) =
      (credit N u (rootWord d i) : ℚ) := by
    exact_mod_cast Finset.sum_sdiff (f:=u) (paidMono N bsub)
  have S : (rootWord d i).sum (h d) = (baseWord d i).sum (h d) + (cls d i).sum (h d) :=
    Finset.sum_union (baseDisjoint d i)
  linarith

noncomputable def rep (C : Pins k) (hc : C ∈ classes d) : Fin k :=
  Classical.choose (classNonempty d hc)

theorem repMem {C : Pins k} (hc : C ∈ classes d) : rep d C hc ∈ C :=
  Classical.choose_spec (classNonempty d hc)

theorem repClass {C : Pins k} (hc : C ∈ classes d) : cls d (rep d C hc) = C :=
  clsMem d hc (repMem d hc)

noncomputable def bunch (C : Pins k) : Finset (Fin l) :=
  if hc : C ∈ classes d then rootGroup d N (rep d C hc) else ∅

theorem bunchSpec {C : Pins k} (hc : C ∈ classes d) :
    bunch d N C = rootGroup d N (rep d C hc) := by simp [bunch,hc]

theorem bunchDisj {C D : Pins k} (hc : C ∈ classes d) (hd : D ∈ classes d) (ne : C ≠ D) :
    Disjoint (bunch d N C) (bunch d N D) := by
  rw [bunchSpec d N hc,bunchSpec d N hd]
  apply Finset.disjoint_left.mpr
  intro a ha hb
  exact ne ((repClass d hc).symm.trans ((rootsUnique d N ha hb).trans (repClass d hd)))

theorem bunchReal {C : Pins k} (hc : C ∈ classes d) : bunch d N C ⊆ realStars N := by
  rw [bunchSpec d N hc]
  exact (Finset.sdiff_subset).trans (paidReal N _)

theorem bunchMass (ag : agrees d N u) (mc : mass N u = d.c) {C : Pins k}
    (hc : C ∈ classes d) : (((bunch d N C).sum u : ℕ) : ℚ) = C.sum (h d) := by
  rw [bunchSpec d N hc,rootMass d N u ag mc,repClass d hc]

noncomputable def classCredit (C X : Pins k) : ℕ := ((bunch d N C) ∩ paidStars N X).sum u

theorem creditPartition (ag : agrees d N u) (mc : mass N u = d.c)
    (whole : (∑ i : Fin k, h d i) = (d.c : ℚ)) (X : Pins k) :
    credit N u X = ∑ C ∈ classes d, classCredit d N u C X := by
  classical
  let G := (classes d).biUnion (bunch d N)
  have d0 : (classes d : Set (Pins k)).PairwiseDisjoint (bunch d N) :=
    fun _ hc _ hd ne => bunchDisj d N hc hd ne
  have gReal : G ⊆ realStars N := by
    intro a ha
    obtain ⟨C,hC,ha⟩ := Finset.mem_biUnion.mp ha
    exact bunchReal d N hC ha
  have gMass : G.sum u = mass N u := by
    unfold G
    rw [Finset.sum_biUnion d0,mc]
    apply Nat.cast_injective (R:=ℚ)
    rw [Nat.cast_sum]
    calc
      _ = ∑ C ∈ classes d, C.sum (h d) :=
        Finset.sum_congr rfl (fun C hc => bunchMass d N u ag mc hc)
      _ = (d.c : ℚ) := by
        have eq := classSum d Finset.univ (h d)
        simpa using eq.symm.trans whole
  let T := (classes d).biUnion (fun C => bunch d N C ∩ paidStars N X)
  have d1 : (classes d : Set (Pins k)).PairwiseDisjoint (fun C => bunch d N C ∩ paidStars N X) :=
    fun _ hc _ hd ne => (bunchDisj d N hc hd ne).mono Finset.inter_subset_left Finset.inter_subset_left
  have Tis : T = G ∩ paidStars N X := by
    apply Finset.ext
    intro a
    simp only [T,G,Finset.mem_biUnion,Finset.mem_inter]
    constructor
    · rintro ⟨C,hC,hc,hp⟩
      exact ⟨⟨C,hC,hc⟩,hp⟩
    · rintro ⟨⟨C,hC,hc⟩,hp⟩
      exact ⟨C,hC,hc,hp⟩
  have leftZero : (realStars N \ G).sum u = 0 := by
    have eq := Finset.sum_sdiff (f:=u) gReal
    change (realStars N \ G).sum u + G.sum u = mass N u at eq
    omega
  have paidLeftZero : (paidStars N X \ T).sum u = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [← leftZero]
    apply Finset.sum_le_sum_of_subset
    rw [Tis]
    intro a ha
    obtain ⟨hp,hn⟩ := Finset.mem_sdiff.mp ha
    exact Finset.mem_sdiff.mpr ⟨paidReal N X hp,fun hg => hn (Finset.mem_inter.mpr ⟨hg,hp⟩)⟩
  have eq := Finset.sum_sdiff (f:=u) (show T ⊆ paidStars N X by rw [Tis]; exact Finset.inter_subset_right)
  change (paidStars N X \ T).sum u + T.sum u = credit N u X at eq
  rw [paidLeftZero,zero_add] at eq
  rw [← eq]
  exact Finset.sum_biUnion d1

theorem creditPositive (ag : agrees d N u) (mc : mass N u = d.c)
    (hn : ∀ i, 0 ≤ h d i) (whole : (∑ i : Fin k, h d i) = (d.c : ℚ)) (X : Pins k) :
    credit N u X = ∑ C ∈ positive d, classCredit d N u C X := by
  rw [creditPartition d N u ag mc whole]
  symm
  apply Finset.sum_subset (fun C hc => ((memPositive d).mp hc).1)
  intro C hc notPos
  have z : C.sum (h d) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    exact le_antisymm (le_of_not_gt (fun hp => notPos ((memPositive d).mpr ⟨hc,i,hi,hp⟩))) (hn i)
  have b := bunchMass d N u ag mc hc
  rw [z] at b
  have bv : (bunch d N C).sum u = 0 := by exact_mod_cast b
  have bound : classCredit d N u C X ≤ (bunch d N C).sum u :=
    Finset.sum_le_sum_of_subset Finset.inter_subset_left
  omega

end Partition

section Bound
variable {k l : ℕ} (d : Sweep k) (N : Fin l → Pins k) (u : Fin l → ℕ)

def absent (C X : Pins k) := ∃ D ∈ classes d, (C,D) ∈ links d ∧ Disjoint D X

noncomputable def capCredit (X C : Pins k) : ℚ := by
  classical
  exact if C ⊆ X then C.sum (h d) - (if absent d C X then 1 else 0)
    else ((Nat.ceil ((C ∩ X).sum (h d)) - 1 : ℕ) : ℚ)

noncomputable def floorCost (X : Pins k) : ℚ :=
  (d.c : ℚ) + ((X.sum d.x : ℕ) : ℚ) - (positive d).sum (capCredit d X)

theorem worseWord (ag : agrees d N u) (mc : mass N u = d.c) {t : ℚ} {B P : Pins k}
    (disj : Disjoint B P) (thB : threshold d t B) (thP : threshold d t (B ∪ P))
    (closedB : closed d B) (openP : ¬closed d (B ∪ P)) {T : Finset (Fin l)}
    (useT : T ⊆ paidStars N (B ∪ P) \ paidStars N B) :
    ((T.sum u : ℕ) : ℚ) < P.sum (h d) := by
  have fB := (creditRead d N u ag mc t thB).1 closedB
  have fP := (creditRead d N u ag mc t thP).2 openP
  rw [Finset.sum_union disj] at fP
  have sdiff : (((paidStars N (B ∪ P) \ paidStars N B).sum u : ℕ) : ℚ) + (credit N u B : ℚ) =
      (credit N u (B ∪ P) : ℚ) := by
    exact_mod_cast Finset.sum_sdiff (f:=u) (paidMono N (Finset.subset_union_left : B ⊆ B ∪ P))
  have le : ((T.sum u : ℕ) : ℚ) ≤ (((paidStars N (B ∪ P) \ paidStars N B).sum u : ℕ) : ℚ) := by
    exact_mod_cast Finset.sum_le_sum_of_subset (f:=u) useT
  linarith

theorem creditBound (ag : agrees d N u) (mc : mass N u = d.c)
    (integ : ∀ i, ∃ n : ℕ, (n : ℚ) = (cls d i).sum (h d))
    (X : Pins k) {C : Pins k} (hc : C ∈ classes d) :
    (classCredit d N u C X : ℚ) ≤ capCredit d X C := by
  classical
  let i := rep d C hc
  have cEq : cls d i = C := repClass d hc
  have ci : i ∈ C := repMem d hc
  have cross := baseDisjoint d i
  rw [cEq] at cross
  have basicT : high d (d.β i) ⊆ baseWord d i := Finset.subset_union_left
  have basicR : baseWord d i ⊆ rootWord d i := Finset.subset_union_left
  have inBase : ∀ {a : Fin l}, a ∈ bunch d N C → a ∉ paidStars N (baseWord d i) := by
    intro a ha
    rw [bunchSpec d N hc] at ha
    exact (Finset.mem_sdiff.mp ha).2
  have onRoot : ∀ {a : Fin l}, a ∈ bunch d N C →
      N a ⊆ rootWord d i ∧ (N a ∩ C).Nonempty := by
    intro a ha
    rw [bunchSpec d N hc] at ha
    have eq := (rootGroupMem d N).mp ha
    rwa [cEq] at eq
  by_cases full : C ⊆ X
  · by_cases isAbsent : absent d C X
    · have hAbsent := isAbsent
      obtain ⟨D,hd,edge,missing⟩ := hAbsent
      have edge' : (cls d i,D) ∈ links d := cEq ▸ edge
      let B := baseWord d i \ D
      have bR : B ⊆ rootWord d i := (Finset.sdiff_subset).trans basicR
      have bHigh : high d (d.β i) ⊆ B := cutHigh d edge'
      have toR : B ∪ C ⊆ rootWord d i := by
        apply Finset.union_subset
        · exact bR
        · rw [← cEq]; exact Finset.subset_union_right
      have bad : ¬closed d (B ∪ C) := by
        intro clos
        obtain ⟨j,hj⟩ := classNonempty d hd
        have ij := lessRep d hc hd ci hj ((linkMem d).mp edge).2.2.1
        have nj : j ∉ B ∪ C := by
          intro jOn
          exact (Finset.mem_union.mp jOn).elim
            (fun b => (Finset.mem_sdiff.mp b).2 hj) (fun c => ij.2 (inClassMutual d hc ci c).2)
        exact nj (clos i j ij.1 (Finset.mem_union_right _ ci))
      have used : bunch d N C ∩ paidStars N X ⊆ paidStars N (B ∪ C) \ paidStars N B := by
        intro a ha
        obtain ⟨ar,ax⟩ := Finset.mem_inter.mp ha
        obtain ⟨ne,sx⟩ := (paidMem N).mp ax
        have rq := (onRoot ar).1
        refine Finset.mem_sdiff.mpr ⟨(paidMem N).mpr ⟨ne,?_⟩,?_⟩
        · intro j hj
          rcases Finset.mem_union.mp (rq hj) with jb | jc
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
              ⟨jb,fun jd => Finset.disjoint_left.mp missing jd (sx hj)⟩)
          · exact Finset.mem_union_right _ (cEq ▸ jc)
        · exact fun hb => inBase ar ((paidMono N Finset.sdiff_subset) hb)
      have strict' := worseWord d N u ag mc (cross.mono_left Finset.sdiff_subset)
        (betweenThreshold d bHigh bR) (betweenThreshold d (bHigh.trans Finset.subset_union_left) toR)
        (cutBaseClosed d edge') bad used
      obtain ⟨n,hn⟩ := integ i
      rw [cEq] at hn
      have lt : classCredit d N u C X < n := by exact_mod_cast hn.symm ▸ strict'
      have le : (((classCredit d N u C X + 1 : ℕ)) : ℚ) ≤ (n : ℚ) := by
        exact_mod_cast Nat.succ_le_of_lt lt
      rw [capCredit,ite_eq_left full,ite_eq_left isAbsent,← hn]
      push_cast at le
      linarith
    · have le : classCredit d N u C X ≤ (bunch d N C).sum u :=
        Finset.sum_le_sum_of_subset Finset.inter_subset_left
      rw [capCredit,ite_eq_left full,ite_eq_right isAbsent,sub_zero,← bunchMass d N u ag mc hc]
      exact_mod_cast le
  · let P := C ∩ X
    rw [capCredit,ite_eq_right full]
    by_cases px : P.Nonempty
    · have disj : Disjoint (baseWord d i) P := cross.mono_right Finset.inter_subset_left
      have toR : baseWord d i ∪ P ⊆ rootWord d i := by
        rw [rootWord,cEq]
        exact Finset.union_subset_union (fun _ h => h) Finset.inter_subset_left
      have notCl : ¬closed d (baseWord d i ∪ P) := by
        intro cl
        obtain ⟨a,ha⟩ := px
        obtain ⟨ac,_⟩ := Finset.mem_inter.mp ha
        apply full
        intro j jc
        have on := cl a j (inClassMutual d hc ac jc).1 (Finset.mem_union_right _ ha)
        exact (Finset.mem_union.mp on).elim (fun jb => (Finset.disjoint_left.mp cross jb jc).elim)
          (fun jp => (Finset.mem_inter.mp jp).2)
      have used : bunch d N C ∩ paidStars N X ⊆ paidStars N (baseWord d i ∪ P) \ paidStars N (baseWord d i) := by
        intro a ha
        obtain ⟨ar,ax⟩ := Finset.mem_inter.mp ha
        obtain ⟨ne,sx⟩ := (paidMem N).mp ax
        refine Finset.mem_sdiff.mpr ⟨(paidMem N).mpr ⟨ne,?_⟩,inBase ar⟩
        intro j hj
        rcases Finset.mem_union.mp ((onRoot ar).1 hj) with jb | jc
        · exact Finset.mem_union_left _ jb
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨cEq ▸ jc,sx hj⟩)
      have bb := worseWord d N u ag mc disj (betweenThreshold d basicT basicR)
        (betweenThreshold d (basicT.trans Finset.subset_union_left) toR)
        (baseClosed d i) notCl used
      have n : classCredit d N u C X < Nat.ceil (P.sum (h d)) := Nat.lt_ceil.mpr bb
      have le : classCredit d N u C X ≤ Nat.ceil (P.sum (h d)) - 1 := by omega
      exact_mod_cast le
    · have z : classCredit d N u C X = 0 := by
        apply Finset.sum_eq_zero
        intro a ha
        obtain ⟨ar,ax⟩ := Finset.mem_inter.mp ha
        obtain ⟨j,hj⟩ := (onRoot ar).2
        obtain ⟨jn,jc⟩ := Finset.mem_inter.mp hj
        exact (px ⟨j,Finset.mem_inter.mpr ⟨jc,((paidMem N).mp ax).2 jn⟩⟩).elim
      rw [z]
      positivity

theorem floorLower (ag : agrees d N u) (hn : ∀ i, 0 ≤ h d i)
    (integ : ∀ i, ∃ n : ℕ, (n : ℚ) = (cls d i).sum (h d))
    (whole : (∑ i : Fin k, h d i) = (d.c : ℚ)) (X : Pins k) :
    floorCost d X ≤ (cost d N u X : ℚ) := by
  have mc := massOfAgree d N u ag
  have creditTotal : (credit N u X : ℚ) ≤ (positive d).sum (capCredit d X) := by
    rw [creditPositive d N u ag mc hn whole]
    push_cast
    exact Finset.sum_le_sum (fun C hc => creditBound d N u ag mc integ X ((memPositive d).mp hc).1)
  have balance : (cost d N u X : ℚ) + (credit N u X : ℚ) =
      ((X.sum d.x : ℕ) : ℚ) + (d.c : ℚ) := by
    exact_mod_cast (costCredit d N u X).trans (congrArg (fun z => X.sum d.x + z) mc)
  unfold floorCost
  linarith

end Bound

section Witness
variable {k : ℕ} (d : Sweep k)

theorem classSumZero (hn : ∀ i, 0 ≤ h d i) {C : Pins k} (hc : C ∈ classes d)
    (np : C ∉ positive d) (Y : Pins k) : (C ∩ Y).sum (h d) = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  have ci := (Finset.mem_inter.mp hi).1
  exact le_antisymm (le_of_not_gt (fun pos => np ((memPositive d).mpr ⟨hc,i,ci,pos⟩))) (hn i)

theorem positiveSum (hn : ∀ i, 0 ≤ h d i) (Y : Pins k) :
    Y.sum (h d) = ∑ C ∈ positive d, (C ∩ Y).sum (h d) := by
  rw [classSum d Y (h d)]
  symm
  exact Finset.sum_subset (fun C hc => ((memPositive d).mp hc).1) (fun _ hc np => classSumZero d hn hc np Y)

noncomputable def picked (X D : Pins k) : Pins k :=
  if near : (D ∩ X).Nonempty then {Classical.choose near}
  else if hd : D ∈ classes d then {rep d D hd} else ∅

theorem pickedInside (X D : Pins k) : picked d X D ⊆ D := by
  unfold picked
  split
  · rename_i h
    exact Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp (Classical.choose_spec h)).1
  · split
    · rename_i hd
      exact Finset.singleton_subset_iff.mpr (repMem d hd)
    · exact Finset.empty_subset _

theorem pickedHit {X D : Pins k} (h : (D ∩ X).Nonempty) : picked d X D ⊆ X := by
  unfold picked
  rw [dite_eq_left h]
  exact Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp (Classical.choose_spec h)).2

theorem pickedNonempty (X : Pins k) {D : Pins k} (hd : D ∈ classes d) :
    (picked d X D).Nonempty := by
  by_cases near : (D ∩ X).Nonempty <;> simp [picked,near,hd]

noncomputable def demands (X C : Pins k) : Pins k :=
  ((classes d).filter (fun D => (C,D) ∈ links d)).biUnion (picked d X)

theorem pickedDemands (X : Pins k) {C D : Pins k} (e : (C,D) ∈ links d) :
    picked d X D ⊆ demands d X C := by
  intro i hi
  exact Finset.mem_biUnion.mpr ⟨D,Finset.mem_filter.mpr ⟨((linkMem d).mp e).2.1,e⟩,hi⟩

theorem demandAt (X C : Pins k) : demands d X C ⊆ X ↔ ¬absent d C X := by
  constructor
  · rintro ok ⟨D,hd,e,disj⟩
    obtain ⟨i,hi⟩ := pickedNonempty d X hd
    exact Finset.disjoint_left.mp disj (pickedInside d X D hi) (ok (pickedDemands d X e hi))
  · intro no i hi
    obtain ⟨D,hd,hi'⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨dc,e⟩ := Finset.mem_filter.mp hd
    have near : (D ∩ X).Nonempty :=
      Finset.not_disjoint_iff_nonempty_inter.mp (fun disj => no ⟨D,dc,e,disj⟩)
    exact pickedHit d near hi'

theorem demandClosed (X : Pins k) {C Y : Pins k} (hc : C ∈ classes d)
    (whole : C ⊆ Y) (cl : closed d Y) : demands d X C ⊆ Y := by
  intro j hj
  obtain ⟨D,hd,js⟩ := Finset.mem_biUnion.mp hj
  obtain ⟨dc,e⟩ := Finset.mem_filter.mp hd
  have jd := pickedInside d X D js
  obtain ⟨i,ic⟩ := classNonempty d hc
  exact cl i j (lessRep d hc dc ic jd ((linkMem d).mp e).2.2.1).1 (whole ic)

noncomputable def classMass (C : Pins k) : ℕ := Nat.ceil (C.sum (h d))

theorem classMassEq (integ : ∀ i, ∃ n : ℕ, (n : ℚ) = (cls d i).sum (h d)) {C : Pins k}
    (hc : C ∈ classes d) : (classMass d C : ℚ) = C.sum (h d) := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨n,hn⟩ := integ i
  rw [← hn,classMass,← hn,Nat.ceil_natCast]

theorem partPositive (hn : ∀ i, 0 ≤ h d i)
    (zero : ∀ i, h d i = 0 → ∀ j, d.R i j → i = j)
    {C P : Pins k} (hc : C ∈ positive d) (pC : P ⊆ C) (pn : P.Nonempty) :
    0 < P.sum (h d) :=
  Finset.sum_pos (fun _ hi => strictPositive d hn zero hc (pC hi)) pn

theorem ceilBelow {z : ℚ} (hz : 0 < z) : ((Nat.ceil z - 1 : ℕ) : ℚ) < z := by
  apply Nat.lt_ceil.mp
  have strict' : 0 < Nat.ceil z := Nat.lt_ceil.mpr (by simpa using hz)
  omega

def firstWord (X C : Pins k) : Pins k :=
  if C ⊆ X then C else if (C ∩ X).Nonempty then C ∩ X else C

theorem firstSub (X C : Pins k) : firstWord X C ⊆ C := by
  unfold firstWord
  split
  · exact fun _ h => h
  · split
    · exact Finset.inter_subset_left
    · exact fun _ h => h

theorem firstNonempty {C : Pins k} (cn : C.Nonempty) (X : Pins k) : (firstWord X C).Nonempty := by
  unfold firstWord
  split
  · exact cn
  · split
    · assumption
    · exact cn

noncomputable def firstWeight (X C : Pins k) : ℕ := by
  classical
  exact if C ⊆ X then
    if absent d C X then classMass d C - 1 else 0
    else Nat.ceil ((C ∩ X).sum (h d)) - 1

noncomputable def secondWord (X C : Pins k) : Pins k := C ∪ demands d X C

noncomputable def secondWeight (X C : Pins k) := classMass d C - firstWeight d X C

def reward (A Y : Pins k) (v : ℕ) := if A ⊆ Y then v else 0

noncomputable def builtCredit (X C Y : Pins k) : ℕ :=
  reward (firstWord X C) Y (firstWeight d X C) + reward (secondWord d X C) Y (secondWeight d X C)

structure FeasibleSweep {k : ℕ} (d : Sweep k) : Prop where
  nonneg : ∀ i, 0 ≤ h d i
  zero : ∀ i, h d i = 0 → ∀ j, d.R i j → i = j
  integ : ∀ i, ∃ n : ℕ, (n : ℚ) = (cls d i).sum (h d)
  total : (∑ i : Fin k, h d i) = (d.c : ℚ)

theorem firstBelow (f : FeasibleSweep d) (X : Pins k) {C : Pins k} (hc : C ∈ positive d) :
    firstWeight d X C < classMass d C := by
  classical
  have mem := ((memPositive d).mp hc).1
  have cm := classMassEq d f.integ mem
  have cn := classNonempty d mem
  have cp := partPositive d f.nonneg f.zero hc (fun _ h => h) cn
  have pos : 0 < classMass d C := by
    have p : 0 < (classMass d C : ℚ) := cm.symm ▸ cp
    exact_mod_cast p
  unfold firstWeight
  split
  · split <;> omega
  · by_cases near : (C ∩ X).Nonempty
    · have hlt := ceilBelow (partPositive d f.nonneg f.zero hc Finset.inter_subset_left near)
      have hle : (C ∩ X).sum (h d) ≤ C.sum (h d) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left (fun i _ _ => f.nonneg i)
      have eq := hlt.trans_le (hle.trans_eq cm.symm)
      exact_mod_cast eq
    · rw [Finset.not_nonempty_iff_eq_empty.mp near]
      simpa using pos

theorem builtLocal (f : FeasibleSweep d) (X Y : Pins k) {C : Pins k} (hc : C ∈ positive d) :
    (builtCredit d X C Y : ℚ) ≤ (C ∩ Y).sum (h d) ∧
      ((builtCredit d X C Y : ℚ) = (C ∩ Y).sum (h d) ↔
        Disjoint C Y ∨ (C ⊆ Y ∧ demands d X C ⊆ Y)) := by
  classical
  have mem := ((memPositive d).mp hc).1
  have cn := classNonempty d mem
  have cm := classMassEq d f.integ mem
  have lt := firstBelow d f X hc
  have ltCast : (firstWeight d X C : ℚ) < (classMass d C : ℚ) := by exact_mod_cast lt
  by_cases full : C ⊆ Y
  · have eq : C ∩ Y = C := Finset.inter_eq_left.mpr full
    have fst := (firstSub X C).trans full
    have notEmpty : ¬Disjoint C Y := by
      obtain ⟨i,hi⟩ := cn
      intro no
      exact Finset.disjoint_left.mp no hi (full hi)
    rw [eq]
    by_cases wants : demands d X C ⊆ Y
    · have whole : secondWord d X C ⊆ Y := Finset.union_subset full wants
      have weights : firstWeight d X C + secondWeight d X C = classMass d C := by
        unfold secondWeight
        omega
      have value : (builtCredit d X C Y : ℚ) = C.sum (h d) := by
        rw [builtCredit,reward,ite_eq_left fst,reward,ite_eq_left whole,weights,cm]
      exact ⟨value.le,⟨fun _ => Or.inr ⟨full,wants⟩,fun _ => value⟩⟩
    · have no : ¬secondWord d X C ⊆ Y := fun w => wants (Finset.subset_union_right.trans w)
      have vb : (builtCredit d X C Y : ℚ) < C.sum (h d) := by
        rw [builtCredit,reward,ite_eq_left fst,reward,ite_eq_right no,add_zero,← cm]
        exact ltCast
      exact ⟨vb.le,⟨fun eq => (vb.ne eq).elim,
        fun h => (h.elim notEmpty (fun p => wants p.2)).elim⟩⟩
  · have no : ¬secondWord d X C ⊆ Y := fun w => full (Finset.subset_union_left.trans w)
    have off : reward (secondWord d X C) Y (secondWeight d X C) = 0 := ite_eq_right no
    rw [builtCredit,off,add_zero]
    by_cases empty : Disjoint C Y
    · have fst : ¬firstWord X C ⊆ Y := by
        obtain ⟨i,hi⟩ := firstNonempty cn X
        exact fun sub => Finset.disjoint_left.mp empty (firstSub X C hi) (sub hi)
      have eq := Finset.disjoint_iff_inter_eq_empty.mp empty
      simp [reward,fst,eq,empty]
    · have yn := Finset.not_disjoint_iff_nonempty_inter.mp empty
      have yp := partPositive d f.nonneg f.zero hc Finset.inter_subset_left yn
      have bound : (reward (firstWord X C) Y (firstWeight d X C) : ℚ) < (C ∩ Y).sum (h d) := by
        by_cases fY : firstWord X C ⊆ Y
        · have notTune : ¬C ⊆ X := by
            intro sub
            exact full (by simpa [firstWord,sub] using fY)
          have nonempty : (C ∩ X).Nonempty := by
            by_contra no
            exact full (by simpa [firstWord,notTune,no] using fY)
          have pt : C ∩ X ⊆ C ∩ Y := by
            intro i hi
            exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hi).1,
              fY (by simpa [firstWord,notTune,nonempty] using hi)⟩
          have lim := (ceilBelow (partPositive d f.nonneg f.zero hc Finset.inter_subset_left nonempty)).trans_le
            (Finset.sum_le_sum_of_subset_of_nonneg pt (fun i _ _ => f.nonneg i))
          simpa [reward,fY,firstWeight,notTune] using lim
        · simpa [reward,fY] using yp
      exact ⟨bound.le,⟨fun eq => (bound.ne eq).elim,
        fun h => (h.elim empty (fun p => full p.1)).elim⟩⟩

theorem builtTarget (f : FeasibleSweep d) (X : Pins k) {C : Pins k} (hc : C ∈ positive d) :
    (builtCredit d X C X : ℚ) = capCredit d X C := by
  classical
  have cm := classMassEq d f.integ ((memPositive d).mp hc).1
  have lt := firstBelow d f X hc
  by_cases full : C ⊆ X
  · by_cases missing : absent d C X
    · have no : ¬secondWord d X C ⊆ X := fun sub =>
        (demandAt d X C).mp (Finset.subset_union_right.trans sub) missing
      have fst : firstWord X C ⊆ X := by simp [firstWord,full]
      have mass1 : 1 ≤ classMass d C := by omega
      rw [builtCredit,reward,ite_eq_left fst,reward,ite_eq_right no,add_zero,firstWeight,
        ite_eq_left full,ite_eq_left missing,capCredit,ite_eq_left full,ite_eq_left missing]
      exact (Nat.cast_sub mass1).trans (by rw [cm]; rfl)
    · have good := (builtLocal d f X X hc).2.mpr (Or.inr ⟨full,(demandAt d X C).mpr missing⟩)
      rw [capCredit,ite_eq_left full,ite_eq_right missing,sub_zero]
      simpa only [Finset.inter_eq_left.mpr full] using good
  · have no : ¬secondWord d X C ⊆ X := fun sub => full (Finset.subset_union_left.trans sub)
    have off : reward (secondWord d X C) X (secondWeight d X C) = 0 := ite_eq_right no
    rw [capCredit,ite_eq_right full,builtCredit,off,add_zero]
    by_cases near : (C ∩ X).Nonempty
    · have fst : firstWord X C ⊆ X := by simp [firstWord,full,near]
      rw [reward,ite_eq_left fst,firstWeight,ite_eq_right full]
    · have empty := Finset.not_nonempty_iff_eq_empty.mp near
      simp [reward,firstWeight,full,empty]

def localTarget (C Y : Pins k) : Prop := Disjoint C Y ∨ C ⊆ Y

theorem classUniform {C Y : Pins k} (hc : C ∈ classes d) (cl : closed d Y) :
    localTarget C Y := by
  classical
  by_cases no : Disjoint C Y
  · exact Or.inl no
  · obtain ⟨i,ic,iy⟩ := Finset.not_disjoint_iff.mp no
    exact Or.inr (fun j jc => cl i j (inClassMutual d hc ic jc).1 iy)

theorem sourcePositive (f : FeasibleSweep d) {C D : Pins k} (edge : (C,D) ∈ links d) :
    C ∈ positive d := by
  obtain ⟨hc,hd,le'⟩ := (linkMem d).mp edge
  obtain ⟨i,hi⟩ := classNonempty d hc
  obtain ⟨j,hj⟩ := classNonempty d hd
  have ij := lessRep d hc hd hi hj le'.1
  have pos : 0 < h d i := by
    by_contra no
    have z := le_antisymm (le_of_not_gt no) (f.nonneg i)
    have eq := f.zero i z j ij.1
    exact ij.2 (eq ▸ d.refl i)
  exact (memPositive d).mpr ⟨hc,i,hi,pos⟩

theorem builtGlobal (f : FeasibleSweep d) (X Y : Pins k) :
    (∑ C ∈ positive d, (builtCredit d X C Y : ℚ)) ≤ Y.sum (h d) ∧
    ((∑ C ∈ positive d, (builtCredit d X C Y : ℚ)) = Y.sum (h d) ↔ closed d Y) := by
  classical
  have hsum := positiveSum d f.nonneg Y
  refine ⟨hsum ▸ Finset.sum_le_sum (fun C hc => (builtLocal d f X Y hc).1),?_⟩
  constructor
  · intro eq
    have eq0 : (∑ C ∈ positive d, ((C ∩ Y).sum (h d) - (builtCredit d X C Y : ℚ))) = 0 := by
      rw [Finset.sum_sub_distrib,eq,← hsum,sub_self]
    have e (C : Pins k) (hc : C ∈ positive d) :
        Disjoint C Y ∨ (C ⊆ Y ∧ demands d X C ⊆ Y) := by
      apply (builtLocal d f X Y hc).2.mp
      have z := (Finset.sum_eq_zero_iff_of_nonneg (fun D hd =>
        sub_nonneg.mpr (builtLocal d f X Y hd).1)).mp eq0 C hc
      linarith
    have whole (i : Fin k) (iy : i ∈ Y) : cls d i ⊆ Y := by
      by_cases pos : cls d i ∈ positive d
      · rcases e (cls d i) pos with disj | good
        · exact (Finset.disjoint_left.mp disj (clsSelf d i) iy).elim
        · exact good.1
      · have z : h d i = 0 := le_antisymm (le_of_not_gt (fun hp =>
          pos ((memPositive d).mpr ⟨clsIn d i,i,clsSelf d i,hp⟩))) (f.nonneg i)
        rw [zeroClass d f.zero z]
        exact Finset.singleton_subset_iff.mpr iy
    refine closedFromLinks d whole (fun C D edge onC => ?_)
    obtain ⟨hc,hd,_⟩ := (linkMem d).mp edge
    obtain ⟨i,ic⟩ := classNonempty d hc
    rcases e C (sourcePositive d f edge) with disj | good
    · exact (Finset.disjoint_left.mp disj ic (onC ic)).elim
    · obtain ⟨j,jp⟩ := pickedNonempty d X hd
      have jy := good.2 (pickedDemands d X edge jp)
      have jd := pickedInside d X D jp
      simpa [clsMem d hd jd] using whole j jy
  · intro cl
    rw [hsum]
    apply Finset.sum_congr rfl
    intro C hc
    apply (builtLocal d f X Y hc).2.mpr
    have cm := ((memPositive d).mp hc).1
    exact (classUniform d cm cl).elim Or.inl (fun onC => Or.inr ⟨onC,demandClosed d X cm onC cl⟩)

noncomputable def witnessSize : ℕ := 2 * (positive d).card

theorem realize (f : FeasibleSweep d) (X : Pins k) :
    ∃ (N : Fin (witnessSize d) → Pins k) (u : Fin (witnessSize d) → ℕ),
      agrees d N u ∧ (cost d N u X : ℚ) = floorCost d X := by
  classical
  let Slot := (↥(positive d)) × Fin 2
  have sz : Fintype.card Slot = Fintype.card (Fin (witnessSize d)) := by
    calc
      Fintype.card Slot = (positive d).card * 2 := by simp [Slot,Fintype.card_fin]
      _ = witnessSize d := Nat.mul_comm _ _
      _ = Fintype.card (Fin (witnessSize d)) := (Fintype.card_fin _).symm
  let equiv := (Fintype.equivOfCardEq sz).symm
  let ns (s : Slot) := if s.2 = 0 then firstWord X s.1.val else secondWord d X s.1.val
  let us (s : Slot) := if s.2 = 0 then firstWeight d X s.1.val else secondWeight d X s.1.val
  let N (a : Fin (witnessSize d)) := ns (equiv a)
  let u (a : Fin (witnessSize d)) := us (equiv a)
  have ne (s : Slot) : (ns s).Nonempty := by
    have cn := classNonempty d ((memPositive d).mp s.1.property).1
    unfold ns
    split
    · exact firstNonempty cn X
    · exact cn.mono Finset.subset_union_left
  have aggregate (Y : Pins k) : credit N u Y = ∑ C ∈ positive d, builtCredit d X C Y := by
    unfold credit paidStars
    rw [Finset.sum_filter]
    calc
      _ = ∑ a : Fin (witnessSize d), reward (N a) Y (u a) := by
        exact Finset.sum_congr rfl (fun a _ => by simp [reward,N,u,ne])
      _ = ∑ s : Slot, reward (ns s) Y (us s) := Fintype.sum_equiv equiv _ _ (by intro a; rfl)
      _ = ∑ C ∈ positive d, builtCredit d X C Y := by
        change (∑ s : (↥(positive d)) × Fin 2, reward (ns s) Y (us s)) = _
        rw [Fintype.sum_prod_type]
        simpa [Fin.sum_univ_two,ns,us,builtCredit] using
          (Finset.sum_coe_sort (s:=positive d) (f:=fun C => builtCredit d X C Y))
  have agQ (Y : Pins k) : (credit N u Y : ℚ) = ∑ C ∈ positive d, (builtCredit d X C Y : ℚ) := by
    rw [aggregate,Nat.cast_sum]
  have mc : mass N u = d.c := by
    have noToll : credit N u Finset.univ = mass N u := by simp [credit,paidStars,mass,realStars]
    have opt := ((builtGlobal d f X Finset.univ).2.mpr
      (fun _ _ _ _ => Finset.mem_univ _))
    rw [← agQ, noToll] at opt
    have eq : (mass N u : ℚ) = (d.c : ℚ) := opt.trans f.total
    exact_mod_cast eq
  have ag : agrees d N u := agreeFromCredit d N u mc
    (fun Y => (agQ Y).trans_le (builtGlobal d f X Y).1)
    (fun Y => by rw [agQ]; exact (builtGlobal d f X Y).2)
  refine ⟨N,u,ag,?_⟩
  have b : (credit N u X : ℚ) = (positive d).sum (capCredit d X) := by
    rw [agQ]
    exact Finset.sum_congr rfl (fun C hc => builtTarget d f X hc)
  have balance : (cost d N u X : ℚ) + (credit N u X : ℚ) =
      ((X.sum d.x : ℕ) : ℚ) + (d.c : ℚ) := by
    exact_mod_cast (costCredit d N u X).trans (congrArg (fun z => X.sum d.x + z) mc)
  unfold floorCost
  linarith

end Witness

end PEqualNP.Outside.L_lib_2740_aux

open PEqualNP.Outside.L_lib_2740_aux in

theorem PEqualNP.Outside.L_lib_2740 : letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ (k c : ℕ) (x w : Fin k → ℕ) (β : Fin k → ℚ) (R : Fin k → Fin k → Prop),
  (∀ i, 0 < w i) → (∀ i, R i i) → (∀ i j z, R i j → R j z → R i z) →
  (∀ i j, R i j → β i = β j) →
  let S := Finset (Fin k)
  let h := fun i => (x i : ℚ) + β i * (w i : ℚ)
  let cost := fun (l : ℕ) (N : Fin l → S) (u : Fin l → ℕ) (X : S) =>
    X.sum x + (Finset.univ.filter (fun a => ¬ N a ⊆ X)).sum u
  let agrees := fun (l : ℕ) (N : Fin l → S) (u : Fin l → ℕ) =>
    let price := fun (t : ℚ) (X : S) =>
      ((cost l N u X : ℕ) : ℚ) +
        t * ((X.sum w : ℕ) : ℚ)
    let menu := fun (t : ℚ) (X : S) => (∀ i, t < β i → i ∈ X) ∧
      (∀ i, β i < t → i ∉ X) ∧ (∀ i j, R i j → i ∈ X → j ∈ X)
    ∀ t X, ((∀ Y, price t X ≤ price t Y) ↔ menu t X) ∧
      (menu t X → price t X = (c : ℚ) + ∑ i, (w i : ℚ) * min 0 (t-β i))
  let cls := fun i => Finset.univ.filter (fun j => R i j ∧ R j i)
  let classes := Finset.univ.image cls
  let pos := Finset.univ.filter (fun i => 0 < h i)
  let ltC := fun (C D : S) => ∃ i ∈ C, ∃ j ∈ D, R i j ∧ ¬ R j i
  let links := (classes ×ˢ classes).filter
    (fun e => ltC e.1 e.2 ∧ ¬ ∃ M ∈ classes, ltC e.1 M ∧ ltC M e.2)
  (∀ i, 0 ≤ h i) → (∀ i, h i = 0 → ∀ j, R i j → i = j) →
    (∀ i, ∃ n : ℕ, (n : ℚ) = (cls i).sum h) → (∑ i, h i) = (c : ℚ) →
    ∀ X : S,
      let paid := fun C : S =>
        if C ⊆ X then C.sum h -
          (if ∃ D ∈ classes, (C,D) ∈ links ∧ Disjoint D X then (1 : ℚ) else 0)
        else ((Nat.ceil ((C ∩ X).sum h) - 1 : ℕ) : ℚ)
      let floorCost := (c : ℚ) + ((X.sum x : ℕ) : ℚ) - (pos.image cls).sum paid
      let size := 2 * (pos.image cls).card
      (∀ (l : ℕ) (N : Fin l → S) (u : Fin l → ℕ), agrees l N u →
        floorCost ≤ ((cost l N u X : ℕ) : ℚ)) ∧
      ∃ (N : Fin size → S) (u : Fin size → ℕ), agrees size N u ∧
        ((cost size N u X : ℕ) : ℚ) = floorCost := by
  classical
  dsimp only
  intro k c x w β R wp rr rt track hn hz ints total X
  let d : Sweep k := {
    c := c
    x := x
    w := w
    β := β
    R := R
    wpos := wp
    refl := rr
    trans := fun {i j z} => rt i j z
    track := fun {i j} => track i j
  }
  have f : FeasibleSweep d := by
    refine ⟨hn,hz,?_,total⟩
    intro i
    obtain ⟨n,eq⟩ := ints i
    refine ⟨n,?_⟩
    convert eq using 1 <;> simp only [cls,h,d] <;> congr!
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let h' (i : Fin k) : ℚ := (x i : ℚ) + β i * (w i : ℚ)
  let cls' (i : Fin k) : Pins k := Finset.univ.filter (fun j => R i j ∧ R j i)
  let classes' := Finset.univ.image cls'
  let pos' : Pins k := Finset.univ.filter (fun i => 0 < h' i)
  let less' (A B : Pins k) := ∃ i ∈ A, ∃ j ∈ B, R i j ∧ ¬R j i
  let links' := (classes' ×ˢ classes').filter (fun e =>
    less' e.1 e.2 ∧ ¬∃ M ∈ classes', less' e.1 M ∧ less' M e.2)
  let paid' (C : Pins k) : ℚ :=
    if C ⊆ X then C.sum h' -
      (if ∃ D ∈ classes', (C,D) ∈ links' ∧ Disjoint D X then 1 else 0)
    else ((Nat.ceil ((C ∩ X).sum h') - 1 : ℕ) : ℚ)
  have clEq : cls d = cls' := by
    funext i
    apply Finset.ext
    intro j
    rw [memCls]
    simp [cls',d]
  have setEq : classes d = classes' := by
    apply Finset.ext
    intro C
    simp only [classes,classes',Finset.mem_image,clEq]
  have linksEq : links d = links' := by
    apply Finset.ext
    rintro ⟨A,B⟩
    rw [linkMem]
    simp only [links',← setEq,Finset.mem_filter,Finset.mem_product,
      immediate,less,strict,less',d,and_assoc]
  have posEq : positive d = pos'.image cls' := by
    apply Finset.ext
    intro C
    simp only [positive,Finset.mem_image,clEq,positivePinMem,pos',Finset.mem_filter,
      Finset.mem_univ,true_and,h',h,d]
  have capEq (C : Pins k) : capCredit d X C = paid' C := by
    simp only [capCredit,paid',h,h',absent,setEq,linksEq,d]
    congr!
  have floorEq : floorCost d X =
      (c : ℚ) + ((X.sum x : ℕ) : ℚ) - (pos'.image cls').sum paid' := by
    unfold floorCost
    rw [posEq]
    congr 1
    exact Finset.sum_congr rfl (fun C _ => capEq C)
  have sizeEq : witnessSize d = 2 * (pos'.image cls').card := by rw [witnessSize,posEq]
  constructor
  · intro l N u a
    have ag : agrees d N u := by
      convert a using 1 <;>
        simp only [agrees,price,cost,targetPrice,menu,threshold,closed,d,and_assoc] <;> congr!
    have lower := floorLower d N u ag f.nonneg f.integ f.total X
    rw [floorEq] at lower
    convert lower using 1 <;> simp only [cost,d] <;> congr!
  · have witness := realize d f X
    rw [floorEq,sizeEq] at witness
    convert witness using 1 <;>
      simp only [agrees,price,cost,targetPrice,menu,threshold,closed,d,and_assoc] <;> congr!
