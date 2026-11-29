import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_lib_3151_aux

open Finset

noncomputable def prob {Ω : Type} [Fintype Ω] (G : Finset Ω) : ℝ :=
  (G.card:ℝ)/(Fintype.card Ω:ℝ)

theorem probNonneg {Ω : Type} [Fintype Ω] (G : Finset Ω) : 0≤prob G := by unfold prob; positivity

theorem probMono {Ω : Type} [Fintype Ω] {S T : Finset Ω} (h : S⊆T) : prob S≤prob T :=
  div_le_div_of_nonneg_right (by exact_mod_cast card_le_card h) (by positivity)

theorem probTop {Ω : Type} [Fintype Ω] [Nonempty Ω] : prob (univ : Finset Ω)=1 := by
  have h : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  simp [prob,h.ne']

theorem probLeOne {Ω : Type} [Fintype Ω] [Nonempty Ω] (G : Finset Ω) : prob G≤1 :=
  (probMono (subset_univ G)).trans_eq probTop

theorem probDiff {Ω : Type} [Fintype Ω] [DecidableEq Ω] {S T : Finset Ω} (h : T⊆S) :
    prob (S\T)=prob S-prob T := by
  unfold prob
  rw [card_sdiff_of_subset h,Nat.cast_sub (card_le_card h),sub_div]

theorem probUnion {ι Ω : Type} [Fintype Ω] [DecidableEq Ω] (I : Finset ι) (G : ι→Finset Ω) :
    prob (I.biUnion G)≤∑ i∈I,prob (G i) := by
  unfold prob
  rw [← sum_div,← Nat.cast_sum]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_biUnion_le) (by positivity)

theorem probProduct {I : Type} [Fintype I] [DecidableEq I] {Ω : I→Type} [∀ i,Fintype (Ω i)]
    (G : ∀ i,Finset (Ω i)) :
    prob (Fintype.piFinset G)=∏ i,prob (G i) := by
  simp only [prob,Fintype.card_piFinset,Fintype.card_pi,Nat.cast_prod,prod_div_distrib]

noncomputable def ev {Ω : Type} [Fintype Ω] (p : Ω→Prop) : Finset Ω :=
  @Finset.filter _ p (Classical.decPred p) univ

theorem evMem {Ω : Type} [Fintype Ω] {p : Ω→Prop} (x : Ω) : x∈ev p ↔ p x := by simp [ev]

theorem evProd {I : Type} [Fintype I] [DecidableEq I] {Ω : I→Type} [∀ i,Fintype (Ω i)]
    (p : (i : I) → Ω i→Prop) :
    prob (ev fun x : ∀ i, Ω i => ∀ i,p i (x i))=∏ i, prob (ev (p i)) := by
  have h : (ev fun x : ∀ i, Ω i => ∀ i,p i (x i))=Fintype.piFinset (fun i => ev (p i)) := by
    ext x
    simp only [evMem,Fintype.mem_piFinset]
  rw [h,probProduct]

theorem unionEvent {ι Ω : Type} [Fintype Ω] [DecidableEq Ω] (I : Finset ι) (p : ι→Ω→Prop) :
    prob (ev fun x => ∃ i∈I, p i x)≤∑ i∈I,prob (ev (p i)) := by
  have a : (ev fun x => ∃ i∈I,p i x)=I.biUnion (fun i => ev (p i)) := by
    ext x
    simp only [evMem,mem_biUnion]
  rw [a]
  exact probUnion _ _

theorem evCompl {Ω : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] (p : Ω→Prop) :
    prob (ev fun x => ¬p x)=1-prob (ev p) := by
  have h : (ev fun x => ¬p x)=univ\ev p := by ext x; simp [evMem]
  rw [h,probDiff (subset_univ _),probTop]

theorem missLower (p : ℝ) (p0 : 0≤p) (p1 : p≤1) (b : ℕ) :
    1-(b:ℝ)*p≤(1-p)^b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ,Nat.cast_succ]
    have x := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr p1)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) b) (sq_nonneg p)]

theorem missUpper (p : ℝ) (p0 : 0≤p) (p1 : p≤1) (b : ℕ) :
    (1-p)^b*(1+(b:ℝ)*p)≤1 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.cast_succ,pow_succ,mul_assoc]
    apply le_trans _ ih
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (sub_nonneg.mpr p1) _)
    nlinarith [mul_nonneg (by positivity : 0≤(b:ℝ)+1) (sq_nonneg p)]

abbrev Coloring (n : ℕ) := Fin n→Fin 3
abbrev Reply (n m : ℕ) := Fin m→Fin n→Bool
abbrev Pairing (n : ℕ) := Fin n→Fin n→Bool

def askBit {n : ℕ} (x : Coloring n) (M : Finset (Fin n)) (u : Fin n) : Prop :=
  ∀ v∈M, v≠u → x v≠x u

def together {n : ℕ} (x : Coloring n) : Pairing n := fun u v => decide (x u=x v)

noncomputable def answers {n m : ℕ} (x : Coloring n) (Z : Fin m→Finset (Fin n)) : Reply n m :=
  fun j u => @decide (askBit x (Z j) u) (Classical.propDecidable _)

def colorClass {n : ℕ} (x : Coloring n) (c : Fin 3) : Finset (Fin n) :=
  univ.filter (fun u => x u=c)

def hitsColor {n : ℕ} (x : Coloring n) (c : Fin 3) (M : Finset (Fin n)) : Prop :=
  (M∩colorClass x c).Nonempty

theorem hitsColorSpec {n : ℕ} (x : Coloring n) (c : Fin 3) (M : Finset (Fin n)) :
    hitsColor x c M ↔ ∃ v∈M,x v=c := by simp [hitsColor,colorClass,Finset.Nonempty]

theorem hitWord {n m : ℕ} (x : Coloring n) (Z : Fin m→Finset (Fin n)) (j : Fin m) (u : Fin n) :
    ((decide (u∈Z j)) || !(answers x Z j u))=true ↔ hitsColor x (x u) (Z j) := by
  have no : (!(answers x Z j u))=true ↔ ¬askBit x (Z j) u := by simp [answers]
  rw [Bool.or_eq_true,decide_eq_true_iff,no,hitsColorSpec]
  unfold askBit
  push Not
  constructor
  · intro h
    rcases h with h|⟨v,hv,_,he⟩
    · exact ⟨u,h,rfl⟩
    · exact ⟨v,hv,he⟩
  · rintro ⟨v,hv,hx⟩
    by_cases h : v=u
    · exact Or.inl (h ▸ hv)
    · exact Or.inr ⟨v,hv,h,hx⟩

noncomputable def decode {n m : ℕ} (Z : Fin m→Finset (Fin n)) (a : Reply n m) : Pairing n :=
  fun u v => decide (∀ j, (decide (u∈Z j) || !(a j u))=(decide (v∈Z j) || !(a j v)))

theorem decodeGood {n m : ℕ} (Z : Fin m→Finset (Fin n)) (x : Coloring n)
    (sep : ∀ a b : Fin 3, a≠b → ∃ j, ¬ (hitsColor x a (Z j) ↔ hitsColor x b (Z j))) :
    decode Z (answers x Z)=together x := by
  funext u v
  unfold decode together
  rw [decide_eq_decide]
  constructor
  · intro all
    by_contra h
    obtain ⟨i,hi⟩ := sep _ _ h
    apply hi
    rw [← hitWord x Z i u,← hitWord x Z i v,all i]
  · intro h j
    have hh : hitsColor x (x u) (Z j) ↔ hitsColor x (x v) (Z j) := by rw [h]
    rw [← hitWord x Z j u,← hitWord x Z j v] at hh
    exact Bool.eq_iff_iff.mpr hh

abbrev Draw (n d : ℕ) := Fin n→Fin (4*2^d)

def sampleMask {n d : ℕ} (f : Draw n d) : Finset (Fin n) := univ.filter (fun v => (f v).val=0)

theorem sampleMiss {n d : ℕ} (C : Finset (Fin n)) :
    prob (ev fun f : Draw n d => ¬(sampleMask f∩C).Nonempty) =
      (1-1/((4*2^d:ℕ):ℝ))^C.card := by
  let D := 4*2^d
  have d0 : 0<D := by unfold D; positivity
  have P (f : Draw n d) :
      (¬(sampleMask f∩C).Nonempty) ↔ ∀ u, u∉C ∨ (f u).val≠0 := by
    simp only [Finset.Nonempty,mem_inter,mem_filter,mem_univ,true_and,sampleMask]
    push Not
    constructor
    · intro h u
      by_cases a : (f u).val=0
      · exact Or.inl (h u a)
      · exact Or.inr a
    · intro h u a m
      exact (h u).elim (fun b => b m) (fun b => b a)
  have e : (ev fun f : Draw n d => ¬(sampleMask f∩C).Nonempty)=
      ev (fun f : Draw n d => ∀ u, u∉C ∨ (f u).val≠0) := by ext f; simp only [evMem,P]
  rw [e,evProd (fun u (j : Fin D) => u∉C ∨ j.val≠0)]
  have unit : (ev fun j : Fin D => j.val≠0).card=D-1 := by
    let z : Fin D := ⟨0,d0⟩
    have h : (ev fun j : Fin D => j.val≠0)=(univ : Finset (Fin D)).erase z := by
      ext j
      simp only [evMem,mem_erase,mem_univ,and_true]
      exact ⟨fun h e => h (congrArg Fin.val e),fun h e => h (Fin.ext e)⟩
    rw [h,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  have per (u : Fin n) : prob (ev fun j : Fin D => u∉C ∨ j.val≠0) =
      if u∈C then 1-1/(D:ℝ) else 1 := by
    by_cases h : u∈C
    · rw [if_pos h]
      have s : (ev fun j : Fin D => u∉C ∨ j.val≠0)=ev (fun j : Fin D => j.val≠0) := by
        ext j; simp [evMem,h]
      rw [s,prob,unit,Fintype.card_fin,Nat.cast_sub (by omega : 1≤D),Nat.cast_one,sub_div]
      have d' : (D:ℝ)≠0 := by exact_mod_cast d0.ne'
      rw [div_self d']
    · rw [if_neg h]
      have s : (ev fun j : Fin D => u∉C ∨ j.val≠0)=(univ : Finset (Fin D)) := by
        ext j; simp [evMem,h]
      letI : Nonempty (Fin D) := ⟨⟨0,d0⟩⟩
      rw [s,probTop]
  simp only [per,← prod_filter,filter_mem_eq_inter,univ_inter,prod_const,D]

theorem sampleSeparate {n d : ℕ} (A B : Finset (Fin n)) (dis : Disjoint A B)
    (lo : 2^d≤A.card) (hi : A.card<2^(d+1)) (small : B.card≤A.card) :
    (1:ℝ)/12 ≤ prob (ev fun f : Draw n d =>
      ¬((sampleMask f∩A).Nonempty ↔ (sampleMask f∩B).Nonempty)) := by
  let P := ev fun f : Draw n d => ¬(sampleMask f∩B).Nonempty
  let Q := ev fun f : Draw n d => ¬(sampleMask f∩(A∪B)).Nonempty
  have sub : Q⊆P := by
    intro f h
    apply (evMem _).mpr
    intro m
    apply (evMem _).mp h
    obtain ⟨v,hv⟩ := m
    exact ⟨v,mem_inter.mpr ⟨(mem_inter.mp hv).1,mem_union_right _ (mem_inter.mp hv).2⟩⟩
  have sep : P\Q⊆ev (fun f : Draw n d =>
      ¬((sampleMask f∩A).Nonempty ↔ (sampleMask f∩B).Nonempty)) := by
    intro f h
    obtain ⟨b,ab⟩ := mem_sdiff.mp h
    have hb := (evMem _).mp b
    have hab : (sampleMask f∩(A∪B)).Nonempty := by
      by_contra h'
      exact ab ((evMem f).mpr h')
    obtain ⟨v,hv⟩ := hab
    obtain ⟨m,c⟩ := mem_inter.mp hv
    rcases mem_union.mp c with a|b
    · exact (evMem _).mpr (fun eq => hb (eq.mp ⟨v,mem_inter.mpr ⟨m,a⟩⟩))
    · exact (hb ⟨v,mem_inter.mpr ⟨m,b⟩⟩).elim
  refine le_trans ?_ (probMono sep)
  let v : ℝ := (2:ℝ)^d
  let p : ℝ := 1/(4*v)
  have vp : 0<v := by unfold v; positivity
  have v1 : 1≤v := by unfold v; exact one_le_pow₀ (by norm_num)
  have p0 : 0≤p := by unfold p; positivity
  have pd : p*v=1/4 := by unfold p; field_simp
  have p1 : p≤1 := by unfold p; exact (div_le_one (by positivity)).mpr (by linarith)
  have b : (B.card:ℝ)*p≤1/2 := by
    have t : (B.card:ℝ)≤2*v := by
      apply le_of_lt
      unfold v
      rw [← pow_succ']
      exact_mod_cast (lt_of_le_of_lt small hi)
    nlinarith [mul_le_mul_of_nonneg_right t p0]
  have aa : (1-p)^A.card≤(1-p)^((2:ℕ)^d) :=
    pow_le_pow_of_le_one (sub_nonneg.mpr p1) (by linarith) lo
  have uu := missUpper p p0 p1 ((2:ℕ)^d)
  push_cast at uu
  change (1-p)^((2:ℕ)^d)*(1+v*p)≤1 at uu
  have ap : (1-p)^A.card≤4/5 := by nlinarith [aa,uu,pd]
  have bp : (1:ℝ)/2≤(1-p)^B.card := by linarith [missLower p p0 p1 B.card]
  rw [probDiff sub]
  change (1:ℝ)/12 ≤ prob (ev fun f : Draw n d => ¬(sampleMask f∩B).Nonempty)-
    prob (ev fun f : Draw n d => ¬(sampleMask f∩(A∪B)).Nonempty)
  rw [sampleMiss,sampleMiss,card_union_of_disjoint dis,pow_add]
  push_cast
  change (1:ℝ)/12 ≤ (1-p)^B.card-(1-p)^A.card*(1-p)^B.card
  have e := mul_le_mul_of_nonneg_right (show (1:ℝ)/5≤1-(1-p)^A.card by linarith)
    (pow_nonneg (sub_nonneg.mpr p1) B.card)
  linarith

abbrev Heights (n : ℕ) := Fin (Nat.log2 n+1)
abbrev BatchDraw (n : ℕ) := (d : Heights n) → Fin 36 → Draw n d.val

instance batchNonempty (n : ℕ) : Nonempty (BatchDraw n) :=
  ⟨fun d _ _ => ⟨0,by positivity⟩⟩

noncomputable def queryIndex (n : ℕ) : Fin (36*(Nat.log2 n+1)) ≃ Heights n × Fin 36 :=
  Fintype.equivOfCardEq (by simp [Fintype.card_prod,Nat.mul_comm])

noncomputable def batchMasks {n : ℕ} (w : BatchDraw n) :
    Fin (36*(Nat.log2 n+1)) → Finset (Fin n) :=
  fun j => sampleMask (w ((queryIndex n j).1) ((queryIndex n j).2))

theorem classDisjoint {n : ℕ} (x : Coloring n) {a b : Fin 3} (h : a≠b) :
    Disjoint (colorClass x a) (colorClass x b) := by
  apply disjoint_left.mpr
  intro v ha hb
  exact h ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)

theorem exactLogScale {n : ℕ} (C : Finset (Fin n)) (non : C.Nonempty) :
    ∃ d : Heights n, 2^d.val≤C.card ∧ C.card<2^(d.val+1) := by
  have c : C.card≤n := by simpa using card_le_card (subset_univ C)
  have p := card_pos.mpr non
  have low : 2^Nat.log2 C.card≤C.card := (Nat.le_log2 p.ne').mp le_rfl
  have logLe := (Nat.le_log2 (show n≠0 by omega)).mpr (low.trans c)
  refine ⟨⟨Nat.log2 C.card, Nat.lt_succ_of_le logLe⟩,?_⟩
  change 2^Nat.log2 C.card≤C.card ∧ C.card<2^(Nat.log2 C.card+1)
  exact ⟨low,Nat.lt_log2_self⟩

theorem badMask {n d : ℕ} {A B : Finset (Fin n)} (dis : Disjoint A B)
    (lo : 2^d≤A.card) (hi : A.card<2^(d+1)) (small : B.card≤A.card) :
    prob (ev fun f : Draw n d => (sampleMask f∩A).Nonempty ↔ (sampleMask f∩B).Nonempty)≤11/12 := by
  have eq := evCompl (fun f : Draw n d => (sampleMask f∩A).Nonempty ↔ (sampleMask f∩B).Nonempty)
  have low := sampleSeparate A B dis lo hi small
  linarith

theorem batchBad {n : ℕ} (d : Heights n) (A B : Finset (Fin n)) (dis : Disjoint A B)
    (lo : 2^d.val≤A.card) (hi : A.card<2^(d.val+1)) (small : B.card≤A.card) :
    prob (ev fun w : BatchDraw n => ∀ j, ((batchMasks w j)∩A).Nonempty ↔ ((batchMasks w j)∩B).Nonempty)≤1/18 := by
  classical
  let P (f : Draw n d.val) := (sampleMask f∩A).Nonempty ↔ (sampleMask f∩B).Nonempty
  let F (i : Heights n) (r : Fin 36→Draw n i.val) : Prop :=
    ∀ h : i=d, ∀ j, P (h ▸ r j)
  have sub : (ev fun w : BatchDraw n => ∀ j, (batchMasks w j∩A).Nonempty ↔ (batchMasks w j∩B).Nonempty)⊆
      ev (fun w : BatchDraw n => ∀ i,F i (w i)) := by
    intro f h
    apply (evMem _).mpr
    intro i e j
    subst i
    have v := ((evMem _).mp h) ((queryIndex n).symm (d,j))
    unfold batchMasks at v
    rw [Equiv.apply_symm_apply] at v
    exact v
  refine (probMono sub).trans ?_
  rw [evProd F]
  have top (i : Heights n) (h : i≠d) :
      prob (ev (F i))=1 := by
    have s : ev (F i)=(univ : Finset (Fin 36→Draw n i.val)) := by
      ext r
      simp [F,h,evMem]
    rw [s]
    letI : Nonempty (Fin 36→Draw n i.val) := ⟨fun _ _ => ⟨0,by positivity⟩⟩
    exact probTop
  rw [← prod_erase_mul _ _ (mem_univ d)]
  have ones : (∏ i ∈ (univ : Finset (Heights n)).erase d, prob (ev (F i)))=1 :=
    prod_eq_one (fun i hi => top i (mem_erase.mp hi).1)
  rw [ones,one_mul]
  have f : (ev (F d)) = ev (fun r : Fin 36→Draw n d.val => ∀ j,P (r j)) := by
    ext r
    simp [F,evMem]
  rw [f,evProd (fun _ : Fin 36 => P)]
  simp only [prod_const,card_univ,Fintype.card_fin]
  exact (pow_le_pow_left₀ (probNonneg _) (badMask dis lo hi small) 36).trans (by norm_num)

def differentPairs : Finset (Fin 3×Fin 3) := univ.filter (fun z => z.1≠z.2)

theorem differentPairsCard : differentPairs.card=6 := by decide +kernel

theorem wrongDecoding {n : ℕ} (x : Coloring n) (surj : Function.Surjective x) :
    prob (ev fun w : BatchDraw n => decode (batchMasks w) (answers x (batchMasks w))≠together x)≤1/3 := by
  classical
  let miss (z : Fin 3×Fin 3) (w : BatchDraw n) :=
    ∀ j, hitsColor x z.1 (batchMasks w j) ↔ hitsColor x z.2 (batchMasks w j)
  have per (z : Fin 3×Fin 3) (h : z∈differentPairs) : prob (ev (miss z))≤1/18 := by
    have ne := (mem_filter.mp h).2
    let A := colorClass x z.1
    let B := colorClass x z.2
    have both (c : Fin 3) : (colorClass x c).Nonempty := by
      obtain ⟨u,hu⟩ := surj c
      exact ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
    by_cases h : B.card≤A.card
    · obtain ⟨d,l,r⟩ := exactLogScale A (both z.1)
      exact batchBad d A B (classDisjoint x ne) l r h
    · obtain ⟨d,l,r⟩ := exactLogScale B (both z.2)
      have e : (ev (miss z))=ev (miss (z.2,z.1)) := by ext w; simp only [evMem,miss]; exact forall_congr' (fun _ => iff_comm)
      rw [e]
      exact batchBad d B A (classDisjoint x ne.symm) l r (by omega)
  have c : (ev fun w : BatchDraw n => decode (batchMasks w) (answers x (batchMasks w))≠together x)⊆
      ev (fun w => ∃ z∈differentPairs,miss z w) := by
    intro w hw
    apply (evMem _).mpr
    by_contra h
    apply (evMem _).mp hw
    apply decodeGood
    intro a b ne
    have hn : ¬ miss (a,b) w := fun v => h ⟨(a,b),mem_filter.mpr ⟨mem_univ _,ne⟩,v⟩
    exact not_forall.mp hn
  calc
    _ ≤ _ := probMono c
    _ ≤ ∑ z∈differentPairs,prob (ev (miss z)) := unionEvent _ _
    _ ≤ ∑ _z∈differentPairs,(1/18:ℝ) := sum_le_sum per
    _ = _ := by norm_num [sum_const,nsmul_eq_mul,differentPairsCard]

def Works {n : ℕ} (m : ℕ) : Prop :=
  ∃ K : ℕ, 0<K ∧
    ∃ (masks : Fin K→Fin m→Finset (Fin n)) (read : Fin K→Reply n m→Pairing n),
      ∀ x : Coloring n, Function.Surjective x →
        2*K≤3*(ev fun k : Fin K => read k (answers x (masks k))=together x).card

theorem upperMasks (n : ℕ) : Works (n:=n) (36*(Nat.log2 n+1)) := by
  classical
  let K := Fintype.card (BatchDraw n)
  let E : Fin K ≃ BatchDraw n := Fintype.equivOfCardEq (by simp [K])
  have k0 : 0<K := Fintype.card_pos
  refine ⟨K,k0,fun j => batchMasks (E j),fun j => decode (batchMasks (E j)),?_⟩
  intro x sx
  let G := fun w : BatchDraw n => decode (batchMasks w) (answers x (batchMasks w))=together x
  have bad := wrongDecoding x sx
  rw [evCompl G] at bad
  have p : (2/3:ℝ)≤prob (ev G) := by linarith
  have pos : 0<(K:ℝ) := by exact_mod_cast k0
  have val := (le_div_iff₀ pos).mp p
  have le : 2*K≤3*(ev G).card := by
    have h : 2*(K:ℝ) ≤ 3*((ev G).card:ℝ) := by linarith
    exact_mod_cast h
  have im : (ev (fun k : Fin K => G (E k))).map E.toEmbedding=ev G := by
    ext w
    simp only [mem_map,Equiv.toEmbedding_apply,evMem]
    constructor
    · rintro ⟨i,h,rfl⟩
      exact h
    · exact fun h => ⟨E.symm w,by simpa using h,E.apply_symm_apply w⟩
  change 2*K≤3*(ev (fun k : Fin K => G (E k))).card
  rw [← card_map E.toEmbedding,im]
  exact le

abbrev Shuffle (n : ℕ) := Equiv.Perm (Fin n)

def imageOf {n : ℕ} (C : Finset (Fin n)) (π : Shuffle n) := C.map π.toEmbedding

theorem uniformFibers {n : ℕ} (B C D : Finset (Fin n)) (same : C.card=D.card) :
    (ev fun p : Shuffle n => imageOf B p=C).card=(ev fun p : Shuffle n => imageOf B p=D).card := by
  obtain ⟨η,hη⟩ := Equiv.Perm.exists_map_finset_eq C D same
  let e : Shuffle n ≃ Shuffle n :=
    { toFun := fun π => π.trans η
      invFun := fun π => π.trans η.symm
      left_inv := fun π => by ext; simp
      right_inv := fun π => by ext; simp }
  have f (π : Shuffle n) : imageOf B (e π)=(imageOf B π).map η.toEmbedding := by
    unfold imageOf
    rw [map_map]
    rfl
  have m : (ev fun p : Shuffle n => imageOf B p=C).map e.toEmbedding=
      ev (fun p : Shuffle n => imageOf B p=D) := by
    ext π
    simp only [mem_map,Equiv.toEmbedding_apply,evMem]
    constructor
    · rintro ⟨p,hp,rfl⟩
      rw [f,hp,hη]
    · intro h
      refine ⟨e.symm π,?_,e.apply_symm_apply π⟩
      apply Finset.map_injective η.toEmbedding
      rw [hη,← f,e.apply_symm_apply]
      exact h
  rw [← m,card_map]

theorem uniformCount {n : ℕ} (B : Finset (Fin n)) (Q : Finset (Finset (Fin n)))
    (each : ∀ C∈Q, C.card=B.card) :
    (ev fun p : Shuffle n => imageOf B p∈Q).card =
      Q.card*(ev fun p : Shuffle n => imageOf B p=B).card := by
  classical
  let S := ev fun p : Shuffle n => imageOf B p∈Q
  have h : S.card=∑ C∈Q,(S.filter (fun p => imageOf B p=C)).card :=
    card_eq_sum_card_fiberwise (fun p hp => (evMem p).mp hp)
  have eq (C : Finset (Fin n)) (hC : C∈Q) : S.filter (fun p => imageOf B p=C)=
      ev (fun p : Shuffle n => imageOf B p=C) := by
    ext p
    simp only [S,mem_filter,evMem]
    exact ⟨And.right,fun e => ⟨e.symm ▸ hC,e⟩⟩
  calc
    _ = _ := h
    _ = ∑ _C∈Q,(ev fun p : Shuffle n => imageOf B p=B).card := by
      apply sum_congr rfl
      intro C m
      rw [eq C m,uniformFibers B C B (each C m)]
    _ = _ := by simp [Nat.nsmul_eq_mul]

theorem uniformImage {n : ℕ} (B : Finset (Fin n)) (Q : Finset (Finset (Fin n)))
    (each : ∀ C∈Q, C.card=B.card) :
    prob (ev fun p : Shuffle n => imageOf B p∈Q)=(Q.card:ℝ)/(n.choose B.card:ℝ) := by
  let V := (univ : Finset (Fin n)).powersetCard B.card
  let M := (ev fun p : Shuffle n => imageOf B p=B).card
  have top : (ev fun p : Shuffle n => imageOf B p∈V)=univ := by
    ext p
    simp [V,evMem,imageOf,mem_powersetCard]
  have h := uniformCount B V (fun _ m => (mem_powersetCard.mp m).2)
  rw [top,card_univ,show V.card=n.choose B.card by simp [V,card_powersetCard]] at h
  change Fintype.card (Shuffle n)=n.choose B.card*M at h
  have m0 : 0 < M := by
    refine card_pos.mpr ⟨Equiv.refl _,(evMem _).mpr ?_⟩
    simp [imageOf]
  have hm : (M:ℝ)≠0 := by exact_mod_cast m0.ne'
  rw [prob,uniformCount B Q each,h]
  change (↑(Q.card*M):ℝ)/(↑(n.choose B.card*M):ℝ)=_
  push_cast
  exact mul_div_mul_right _ _ hm

theorem uniformPoint {n : ℕ} (i : Fin n) (M : Finset (Fin n)) :
    prob (ev fun p : Shuffle n => p i∈M)=(M.card:ℝ)/(n:ℝ) := by
  let Q := M.image (fun v => ({v} : Finset (Fin n)))
  have e : (ev fun p : Shuffle n => p i∈M)=ev (fun p : Shuffle n => imageOf {i} p∈Q) := by
    ext p
    simp [imageOf,Q,evMem]
  rw [e,uniformImage]
  · rw [show Q.card=M.card from card_image_of_injective _ (fun x y h => singleton_injective h),
      card_singleton,Nat.choose_one_right]
  · intro C hC
    obtain ⟨v,_,rfl⟩ := mem_image.mp hC
    simp

def drawHits {n : ℕ} (M B : Finset (Fin n)) (p : Shuffle n) :=
  (imageOf B p ∩ M).Nonempty

theorem chooseMiss {n : ℕ} (M B : Finset (Fin n)) :
    prob (ev fun p : Shuffle n => ¬drawHits M B p) =
      ((n-M.card).choose B.card:ℝ)/(n.choose B.card:ℝ) := by
  let N := (univ : Finset (Fin n))\M
  have e : (ev fun p : Shuffle n => ¬drawHits M B p) =
      ev (fun p : Shuffle n => imageOf B p∈N.powersetCard B.card) := by
    ext p
    simp only [evMem,mem_powersetCard,imageOf,card_map,and_true]
    change ¬ (B.map p.toEmbedding∩M).Nonempty ↔ B.map p.toEmbedding ⊆ N
    simp only [Finset.Nonempty,mem_inter,N,subset_iff,mem_sdiff,mem_univ,true_and]
    push Not
    rfl
  rw [e,uniformImage]
  · simp [N,card_sdiff_of_subset (subset_univ M),card_powersetCard]
  · exact fun C hC => (mem_powersetCard.mp hC).2

theorem chooseHitUpper {n : ℕ} (M B : Finset (Fin n)) :
    prob (ev (drawHits M B))≤(B.card:ℝ)*((M.card:ℝ)/(n:ℝ)) := by
  have e : (ev (drawHits M B))=ev (fun p : Shuffle n => ∃ i∈B,p i∈M) := by
    ext p
    simp only [evMem,drawHits,Finset.Nonempty,mem_inter,imageOf,mem_map,Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨v,⟨u,hu,rfl⟩,hv⟩
      exact ⟨u,hu,hv⟩
    · rintro ⟨v,hv,m⟩
      exact ⟨p v,⟨v,hv,rfl⟩,m⟩
  rw [e]
  apply (unionEvent B _).trans_eq
  simp [uniformPoint,Nat.nsmul_eq_mul]

set_option maxHeartbeats 1000000 in
theorem hyperPower {r n : ℕ} (rn : r≤n) (n0 : 0<n) (b : ℕ) (bn : b≤n) :
    (r.choose b:ℝ) ≤ (n.choose b:ℝ)*((r:ℝ)/(n:ℝ))^b := by
  have np : 0<(n:ℝ) := by exact_mod_cast n0
  let a := (r:ℝ)/(n:ℝ)
  have a0 : 0≤a := by positivity
  have a1 : a≤1 := (div_le_one np).mpr (by exact_mod_cast rn)
  have aN : a*(n:ℝ)=r := div_mul_cancel₀ _ np.ne'
  change (r.choose b:ℝ)≤(n.choose b:ℝ)*a^b
  induction b with
  | zero => simp
  | succ k ih =>
    by_cases rk : r≤k
    · rw [Nat.choose_eq_zero_of_lt (by omega : r<k+1),Nat.cast_zero]
      positivity
    · have R : (r.choose (k+1):ℝ)*(k+1)=(r.choose k:ℝ)*((r:ℝ)-k) := by
        have h : k≤r := by omega
        exact_mod_cast (show r.choose (k+1)*(k+1)=r.choose k*(r-k) from Nat.choose_succ_right_eq r k)
      have N : (n.choose (k+1):ℝ)*(k+1)=(n.choose k:ℝ)*((n:ℝ)-k) := by
        have h : k≤n := by omega
        exact_mod_cast (show n.choose (k+1)*(k+1)=n.choose k*(n-k) from Nat.choose_succ_right_eq n k)
      have zero : 0≤(r:ℝ)-k := sub_nonneg.mpr (by exact_mod_cast (show k≤r by omega))
      have factor : (r:ℝ)-k≤a*((n:ℝ)-k) := by
        have h := mul_nonneg (sub_nonneg.mpr a1) (Nat.cast_nonneg (α:=ℝ) k)
        nlinarith
      apply (mul_le_mul_iff_of_pos_right (show 0<(k:ℝ)+1 by positivity)).mp
      calc
        _ = _ := R
        _ ≤ ((n.choose k:ℝ)*a^k)*((r:ℝ)-k) := mul_le_mul_of_nonneg_right (ih (by omega)) zero
        _ ≤ ((n.choose k:ℝ)*a^k)*(a*((n:ℝ)-k)) :=
          mul_le_mul_of_nonneg_left factor (by positivity)
        _ = ((n.choose k:ℝ)*((n:ℝ)-k))*a^(k+1) := by rw [pow_succ]; ring
        _ = _ := by rw [← N]; ring

theorem chooseMissUpper {n : ℕ} (n0 : 0<n) (M B : Finset (Fin n)) :
    prob (ev (fun p => ¬drawHits M B p))≤
      (1-((M.card:ℝ)/(n:ℝ)))^B.card := by
  have m : M.card≤n := by simpa using card_le_card (subset_univ M)
  have b : B.card≤n := by simpa using card_le_card (subset_univ B)
  have cp : 0<(n.choose B.card:ℝ) := by exact_mod_cast Nat.choose_pos b
  have N : (n:ℝ)≠0 := by exact_mod_cast n0.ne'
  rw [chooseMiss]
  apply (div_le_iff₀ cp).mpr
  have h := hyperPower (r:=n-M.card) (Nat.sub_le _ _) n0 B.card b
  rw [Nat.cast_sub m,sub_div,div_self N] at h
  simpa only [mul_comm] using h

def scatter {n : ℕ} (M : Finset (Fin n)) (B : Fin 4→Finset (Fin n)) (p : Shuffle n) :=
  ¬((∀ i, drawHits M (B i) p) ∨ ∀ i, ¬drawHits M (B i) p)

theorem scatterBound {n b : ℕ} (n0 : 0<n) (M : Finset (Fin n)) (B : Fin 4→Finset (Fin n))
    (sz : ∀ i, (B i).card=b) :
    prob (ev (scatter M B))≤
      4*min ((b:ℝ)*((M.card:ℝ)/(n:ℝ))) (1/((b:ℝ)*((M.card:ℝ)/(n:ℝ)))) := by
  let p := (M.card:ℝ)/(n:ℝ)
  have p0 : 0≤p := by unfold p; positivity
  have nR : 0<(n:ℝ) := by exact_mod_cast n0
  have p1 : p≤1 := by
    apply (div_le_one nR).mpr
    exact_mod_cast (show M.card≤n by simpa using card_le_card (subset_univ M))
  have hit : prob (ev (scatter M B))≤4*((b:ℝ)*p) := by
    have h : (ev (scatter M B))⊆ev (fun σ => ∃ i∈(univ : Finset (Fin 4)),drawHits M (B i) σ) := by
      intro σ h
      simp only [evMem,mem_univ,true_and]
      by_contra e
      apply (evMem σ).mp h
      exact Or.inr (fun i a => e ⟨i,a⟩)
    refine ((probMono h).trans (unionEvent _ _)).trans ?_
    calc
      _ ≤ ∑ _i : Fin 4,(b:ℝ)*p := sum_le_sum (fun i _ => by simpa only [sz,p] using chooseHitUpper M (B i))
      _ = _ := by simp [sum_const,nsmul_eq_mul]
  by_cases hh : (b:ℝ)*p=0
  · simpa [p,hh] using hit
  have bp : 0<(b:ℝ)*p := lt_of_le_of_ne (by positivity) (Ne.symm hh)
  have miss : prob (ev (scatter M B))≤4*(1/((b:ℝ)*p)) := by
    have h : (ev (scatter M B))⊆ev (fun σ => ∃ i∈(univ : Finset (Fin 4)),¬drawHits M (B i) σ) := by
      intro σ h
      simp only [evMem,mem_univ,true_and]
      by_contra e
      apply (evMem σ).mp h
      exact Or.inl (fun i => not_not.mp (fun a => e ⟨i,a⟩))
    refine ((probMono h).trans (unionEvent _ _)).trans ?_
    have each (i : Fin 4) : prob (ev (fun σ => ¬drawHits M (B i) σ))≤1/((b:ℝ)*p) := by
      apply (chooseMissUpper n0 M (B i)).trans
      rw [sz]
      apply (le_div_iff₀ bp).mpr
      have h := missUpper p p0 p1 b
      linarith [pow_nonneg (sub_nonneg.mpr p1) b]
    calc
      _ ≤ ∑ _i : Fin 4,1/((b:ℝ)*p) := sum_le_sum (fun i _ => each i)
      _ = _ := by simp [sum_const,nsmul_eq_mul]
  change prob (ev (scatter M B)) ≤ 4*min ((b:ℝ)*p) (1/((b:ℝ)*p))
  rw [mul_min_of_nonneg _ _ (by norm_num)]
  exact le_min hit miss

noncomputable def dyadCredit (x : ℝ) := if x≤1 then 4-x else 2/x

theorem dyadCreditStep {x : ℝ} (pos : 0<x) :
    min x (1/x)+dyadCredit (2*x)≤dyadCredit x := by
  unfold dyadCredit
  by_cases h : x≤1
  · rw [if_pos h,min_eq_left ((le_div_iff₀ pos).mpr (by nlinarith))]
    split_ifs with a
    · linarith
    · have hx : (1:ℝ)/x≤2 := (div_le_iff₀ pos).mpr (by linarith)
      rw [show (2:ℝ)/(2*x)=1/x by field_simp]
      linarith
  · have o : 1<x := lt_of_not_ge h
    rw [if_neg h,if_neg (by linarith : ¬2*x≤1),
      min_eq_right ((div_le_iff₀ pos).mpr (by nlinarith))]
    field_simp
    <;> ring_nf
    <;> linarith

theorem dyadBound {x : ℝ} (pos : 0<x) (d : ℕ) :
    (∑ i∈range d, min ((2:ℝ)^i*x) (1/((2:ℝ)^i*x)))≤4 := by
  have h : ∀ t, 0<t → (∑ i∈range d,min ((2:ℝ)^i*t) (1/((2:ℝ)^i*t)))≤dyadCredit t := by
    induction d with
    | zero =>
      intro t ht
      simp only [range_zero,sum_empty,dyadCredit]
      split_ifs with a
      · linarith
      · positivity
    | succ d ih =>
      intro t ht
      calc
        _ = min t (1/t)+(∑ i∈range d,min ((2:ℝ)^i*(2*t)) (1/((2:ℝ)^i*(2*t)))) := by
          rw [sum_range_succ']
          simp only [pow_zero,one_mul,pow_succ,mul_assoc]
          ac_rfl
        _ ≤ _ := (add_le_add_right (ih (2*t) (by positivity)) _).trans (dyadCreditStep ht)
  exact (h x pos).trans (by
    unfold dyadCredit
    split_ifs with a
    · linarith
    · exact (div_le_iff₀ pos).mpr (by linarith))

def partIndex {n : ℕ} (b : ℕ) (u : Fin n) : Option (Fin 4) :=
  if h : u.val<4*b then some ⟨u.val/b,by
    have b0 : 0<b := by omega
    exact (Nat.div_lt_iff_lt_mul b0).mpr (by simpa only [mul_comm b] using h)⟩
  else none

def quad {n : ℕ} (b : ℕ) (j : Fin 4) : Finset (Fin n) :=
  univ.filter (fun v => partIndex b v=some j)

theorem quadSlot {n b : ℕ} (room : 4*b<n) (j : Fin 4) (i : Fin b) :
    j.val*b+i.val<n := by
  have h := Nat.mul_le_mul_right b (show j.val≤3 by omega)
  omega

def quadVertex {n b : ℕ} (room : 4*b<n) (j : Fin 4) (i : Fin b) : Fin n :=
  ⟨j.val*b+i.val,quadSlot room j i⟩

theorem quadMark {n b : ℕ} (room : 4*b<n) (j : Fin 4) (i : Fin b) :
    partIndex b (quadVertex room j i)=some j := by
  have h : (quadVertex room j i).val<4*b := by
    have a := Nat.mul_le_mul_right b (show j.val≤3 by omega)
    change j.val*b+i.val<4*b
    omega
  unfold partIndex
  rw [dif_pos h]
  congr 1
  apply Fin.ext
  change (j.val*b+i.val)/b=j.val
  apply Nat.div_eq_of_lt_le (k:=j.val) <;> nlinarith [i.isLt]

theorem quadCard {n b : ℕ} (b0 : 0<b) (room : 4*b<n) (j : Fin 4) :
    (quad (n:=n) b j).card=b := by
  have inject : Function.Injective (quadVertex room j) := by
    intro u v e
    have q := congrArg (fun w : Fin n => w.val) e
    apply Fin.ext
    change j.val*b+u.val=j.val*b+v.val at q
    omega
  have eq : (univ : Finset (Fin b)).image (quadVertex room j)=quad b j := by
    ext u
    simp only [mem_image,mem_univ,true_and,quad,mem_filter]
    constructor
    · rintro ⟨i,rfl⟩
      exact quadMark room j i
    · intro p
      unfold partIndex at p
      split_ifs at p with h
      · have d : u.val/b=j.val := congrArg (fun a : Fin 4 => a.val) (Option.some.inj p)
        refine ⟨⟨u.val % b,Nat.mod_lt _ b0⟩,?_⟩
        apply Fin.ext
        change j.val*b+u.val % b=u.val
        have h := Nat.mod_add_div u.val b
        rw [d] at h
        simpa [add_comm,mul_comm] using h
  rw [← eq,card_image_of_injective _ inject,card_univ,Fintype.card_fin]

def markGroup {n : ℕ} (b : ℕ) (p : Shuffle n) (u : Fin n) := partIndex b (p.symm u)

theorem markMem {n b : ℕ} (p : Shuffle n) (u : Fin n) (j : Fin 4) :
    u∈imageOf (quad b j) p ↔ markGroup b p u=some j := by
  have h : u∈imageOf (quad b j) p ↔ p.symm u∈quad b j := by simp [imageOf]
  rw [h]
  simp [quad,markGroup]

theorem chooseMark {n b : ℕ} (b0 : 0<b) (room : 4*b<n) (p : Shuffle n) (j : Fin 4) :
    ∃ u : Fin n, markGroup b p u=some j := by
  refine ⟨p (quadVertex room j ⟨0,b0⟩),?_⟩
  simp only [markGroup,Equiv.symm_apply_apply,quadMark]

theorem noMark {n b : ℕ} (room : 4*b<n) (p : Shuffle n) :
    ∃ u : Fin n, markGroup b p u=none := by
  refine ⟨p ⟨4*b,room⟩,?_⟩
  simp [markGroup,partIndex]

def tone (r : Bool) (j : Fin 4) : Fin 3 :=
  if (if r then j.val % 2=0 else j.val<2) then 0 else 1

def buddy (r : Bool) (j : Fin 4) : Fin 4 :=
  if r then j+2 else if j.val % 2=0 then j+1 else j-1

theorem tones : ∀ (mode : Bool) (j : Fin 4), tone mode j≠2 ∧ buddy mode j≠j ∧
    tone mode (buddy mode j)=tone mode j := by decide +kernel

theorem toneEnds : ∀ mode : Bool, tone mode 0=0 ∧ tone mode 3=1 := by decide +kernel

def chart {n : ℕ} (b : ℕ) (p : Shuffle n) (mode : Bool) : Coloring n :=
  fun u => (markGroup b p u).elim 2 (tone mode)

theorem chartSurj {n b : ℕ} (b0 : 0<b) (room : 4*b<n) (p : Shuffle n) (mode : Bool) :
    Function.Surjective (chart b p mode) := by
  obtain ⟨u,hu⟩ := chooseMark b0 room p 0
  obtain ⟨v,hv⟩ := chooseMark b0 room p 3
  obtain ⟨w,hw⟩ := noMark room p
  intro c
  fin_cases c
  · exact ⟨u,by simp [chart,hu,(toneEnds mode).1]⟩
  · exact ⟨v,by simp [chart,hv,(toneEnds mode).2]⟩
  · exact ⟨w,by simp [chart,hw]⟩

theorem chartDistinct {n b : ℕ} (b0 : 0<b) (room : 4*b<n) (p : Shuffle n) :
    together (chart b p false) ≠ together (chart b p true) := by
  obtain ⟨u,hu⟩ := chooseMark b0 room p 0
  obtain ⟨v,hv⟩ := chooseMark b0 room p 1
  intro e
  have a := congrFun (congrFun e u) v
  simp [together,chart,hu,hv,tone] at a

theorem chartRest {n b : ℕ} (p : Shuffle n) (mode : Bool) (v : Fin n) :
    chart b p mode v=2 ↔ markGroup b p v=none := by
  cases h : markGroup b p v with
  | none => simp [chart,h]
  | some j => simp [chart,h,(tones mode j).1]

theorem chartTell {n b : ℕ} (M : Finset (Fin n)) (p : Shuffle n) (u : Fin n)
    (notMixed : ¬ scatter M (quad b) p) :
    askBit (chart b p false) M u ↔ askBit (chart b p true) M u := by
  cases hu : markGroup b p u with
  | none =>
    have test (mode : Bool) : askBit (chart b p mode) M u ↔ ∀ v∈M, v≠u → markGroup b p v≠none := by
      have eu := (chartRest p mode u).mpr hu
      simp only [askBit,eu,ne_eq,chartRest]
    rw [test,test]
  | some j =>
    have ht (mode : Bool) : chart b p mode u=tone mode j := by simp [chart,hu]
    rcases not_not.mp notMixed with all|noHits
    · have h (mode : Bool) : ¬ askBit (chart b p mode) M u := by
        obtain ⟨v,hv⟩ := all (buddy mode j)
        obtain ⟨s,t⟩ := mem_inter.mp hv
        have mark := (markMem p v _).mp s
        have ne : v≠u := by
          intro e
          subst v
          exact (tones mode j).2.1 (Option.some.inj (mark.symm.trans hu))
        have same : chart b p mode v=chart b p mode u := by simp [chart,mark,hu,(tones mode j).2.2]
        exact fun g => g v t ne same
      exact ⟨fun e => (h false e).elim,fun e => (h true e).elim⟩
    · have h (mode : Bool) : askBit (chart b p mode) M u := by
        intro v hv _
        have h : markGroup b p v=none := by
          cases mk : markGroup b p v with
          | none => rfl
          | some i =>
            exact (noHits i ⟨v,mem_inter.mpr ⟨(markMem p v i).mpr mk,hv⟩⟩).elim
        rw [(chartRest p mode v).mpr h,ht]
        exact Ne.symm (tones mode j).1
      exact ⟨fun _ => h true,fun _ => h false⟩

noncomputable def successes {n m K : ℕ} (masks : Fin K→Fin m→Finset (Fin n))
    (read : Fin K→Reply n m→Pairing n) (x : Coloring n) :=
  ev fun k => read k (answers x (masks k))=together x

theorem eventSum {Ω : Type} [Fintype Ω] (P : Ω→Prop) [DecidablePred P] :
    ((ev P).card:ℝ) = ∑ x : Ω, if P x then 1 else 0 := by
  have e : ev P = univ.filter P := by ext x; simp [evMem]
  rw [← sum_filter,e,sum_const,nsmul_eq_mul,mul_one]

set_option maxHeartbeats 1500000 in
theorem oneScale {n m K b : ℕ} (b0 : 0<b) (room : 4*b<n)
    (masks : Fin K→Fin m→Finset (Fin n)) (read : Fin K→Reply n m→Pairing n)
    (ok : ∀ x : Coloring n, Function.Surjective x → 2*K≤3*(successes masks read x).card) :
    (K:ℝ)/3≤∑ k : Fin K, ∑ j : Fin m,
      prob (ev (scatter (masks k j) (quad b))) := by
  classical
  let bad (p : Shuffle n) (k : Fin K) (j : Fin m) :=
    if scatter (masks k j) (quad b) p then (1:ℝ) else 0
  have each (p : Shuffle n) : (K:ℝ)/3≤∑ k : Fin K,∑ j : Fin m,bad p k j := by
    let X := successes masks read (chart b p false)
    let Y := successes masks read (chart b p true)
    have a := ok (chart b p false) (chartSurj b0 room p false)
    have c := ok (chart b p true) (chartSurj b0 room p true)
    change 2*K≤3*X.card at a
    change 2*K≤3*Y.card at c
    have d : (X∪Y).card≤K := by simpa using card_le_card (subset_univ (X∪Y))
    have u := card_union_add_card_inter X Y
    have lower : (K:ℝ)/3≤((X∩Y).card:ℝ) := by
      have s : K≤3*(X∩Y).card := by omega
      apply (div_le_iff₀ (by norm_num : (0:ℝ)<3)).mpr
      rw [mul_comm]
      exact_mod_cast s
    refine lower.trans ?_
    let G (k : Fin K) := k∈X∩Y
    have evG : ev G=X∩Y := by ext k; simp [evMem,G]
    rw [← evG,eventSum]
    apply sum_le_sum
    intro k _
    by_cases h : G k
    · have h' : k ∈ X ∧ k ∈ Y := mem_inter.mp h
      have success0 := (evMem k).mp h'.1
      have success1 := (evMem k).mp h'.2
      have sc : ∃ j, scatter (masks k j) (quad b) p := by
        by_contra hn
        have same : answers (chart b p false) (masks k)=answers (chart b p true) (masks k) := by
          funext j u
          unfold answers
          rw [decide_eq_decide]
          exact chartTell _ _ _ (fun g => hn ⟨j,g⟩)
        change read k (answers (chart b p false) (masks k))=together (chart b p false) at success0
        change read k (answers (chart b p true) (masks k))=together (chart b p true) at success1
        rw [same] at success0
        exact chartDistinct b0 room p (success0.symm.trans success1)
      obtain ⟨j,hj⟩ := sc
      rw [if_pos h,← show bad p k j=1 from if_pos hj]
      exact single_le_sum (f:=fun i => bad p k i)
        (fun i _ => by unfold bad; split_ifs <;> norm_num) (mem_univ j)
    · rw [if_neg h]
      exact sum_nonneg (fun j _ => by unfold bad; split_ifs <;> norm_num)
  let C := (Fintype.card (Shuffle n):ℝ)
  have cp : 0<C := by
    unfold C
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Shuffle n))
  have h := sum_le_sum (s:=(univ : Finset (Shuffle n))) (fun p _ => each p)
  have swap : (∑ p : Shuffle n, ∑ k : Fin K,∑ j : Fin m,bad p k j) =
      ∑ k : Fin K,∑ j : Fin m,∑ p : Shuffle n,bad p k j := by
    rw [sum_comm]
    exact sum_congr rfl (fun k _ => sum_comm)
  have sumProb (k : Fin K) (j : Fin m) :
      (∑ p : Shuffle n,bad p k j)=prob (ev (scatter (masks k j) (quad b)))*C := by
    rw [prob,div_mul_cancel₀ _ cp.ne']
    exact (eventSum _).symm
  rw [swap] at h
  simp only [sum_const,nsmul_eq_mul,card_univ,sumProb,← sum_mul] at h
  change C*((K:ℝ)/3)≤(∑ k : Fin K,∑ j : Fin m,prob (ev (scatter (masks k j) (quad b))))*C at h
  rw [mul_comm C] at h
  exact (mul_le_mul_iff_of_pos_right cp).mp h

abbrev LowerScales (n : ℕ) := Fin (1+Nat.log2 ((n-1)/4))

theorem lowerRoom {n : ℕ} (n5 : 5≤n) (d : LowerScales n) : 4*2^d.val<n := by
  have h : 0<(n-1)/4 := by omega
  have le : 2^d.val≤(n-1)/4 := (Nat.le_log2 h.ne').mp (by have := d.isLt; omega)
  have z := Nat.mul_le_mul_left 4 le
  have e := Nat.mod_add_div (n-1) 4
  omega

theorem eachMaskScales {n : ℕ} (n5 : 5≤n) (M : Finset (Fin n)) :
    (∑ d : LowerScales n, prob (ev (scatter M (quad (2^d.val)))))≤16 := by
  let p := (M.card:ℝ)/(n:ℝ)
  have n0 : 0<n := by omega
  have h (d : LowerScales n) :
      prob (ev (scatter M (quad (2^d.val))))≤4*min ((2:ℝ)^d.val*p) (1/((2:ℝ)^d.val*p)) := by
    simpa [p] using scatterBound n0 M (quad (2^d.val)) (fun j => quadCard (by positivity) (lowerRoom n5 d) j)
  refine (sum_le_sum (fun d _ => h d)).trans ?_
  rw [← mul_sum]
  by_cases zero : p=0
  · simp [zero]
  have p0 : 0<p := lt_of_le_of_ne (by unfold p; positivity) (Ne.symm zero)
  have low := dyadBound p0 (1+Nat.log2 ((n-1)/4))
  let f (j : ℕ) := min ((2:ℝ)^j*p) (1/((2:ℝ)^j*p))
  change 4*(∑ i : LowerScales n, f i.val)≤16
  rw [Fin.sum_univ_eq_sum_range f]
  linarith

theorem lowerMasks {n m : ℕ} (n5 : 5≤n) (W : Works (n:=n) m) :
    1+Nat.log2 ((n-1)/4)≤48*m := by
  rcases W with ⟨K,k0,masks,read,ok⟩
  let Q := 1+Nat.log2 ((n-1)/4)
  let a (d : LowerScales n) (k : Fin K) (j : Fin m) :=
    prob (ev (scatter (masks k j) (quad (2^d.val))))
  have l (d : LowerScales n) : (K:ℝ)/3≤∑ k : Fin K,∑ j : Fin m,a d k j :=
    oneScale (by positivity) (lowerRoom n5 d) masks read ok
  have e : (∑ d : LowerScales n,∑ k : Fin K,∑ j : Fin m,a d k j) =
      ∑ k : Fin K,∑ j : Fin m,∑ d : LowerScales n,a d k j := by
    rw [sum_comm]
    exact sum_congr rfl (fun k _ => sum_comm)
  have h := sum_le_sum (s:=(univ : Finset (LowerScales n))) (fun d _ => l d)
  rw [e] at h
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at h
  have endBound : (∑ k : Fin K,∑ j : Fin m,∑ d : LowerScales n,a d k j)≤(K:ℝ)*((m:ℝ)*16) := by
    calc
      _ ≤ ∑ _k : Fin K,∑ _j : Fin m,(16:ℝ) :=
        sum_le_sum (fun k _ => sum_le_sum (fun j _ => eachMaskScales n5 (masks k j)))
      _ = _ := by simp [sum_const,nsmul_eq_mul,Fintype.card_fin]
  have total : (Q:ℝ)*((K:ℝ)/3)≤(K:ℝ)*((m:ℝ)*16) := h.trans endBound
  have kR : 0<(K:ℝ) := by exact_mod_cast k0
  have cancel : (Q:ℝ)/3≤(m:ℝ)*16 := by
    apply (mul_le_mul_iff_of_pos_right kR).mp
    convert total using 1 <;> ring
  have final : (Q:ℝ)≤48*(m:ℝ) := by linarith
  exact_mod_cast final

theorem rawSuccess {n m K : ℕ} (masks : Fin K→Fin m→Finset (Fin n))
    (read : Fin K→Reply n m→Pairing n) (x : Coloring n) :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    (Finset.univ : Finset (Fin K)).filter (fun k =>
      let a := fun (j : Fin m) (u : Fin n) =>
        decide (∀ v ∈ masks k j, v ≠ u → x v ≠ x u)
      read k a = (fun u v => decide (x u = x v))) = successes masks read x := by
  ext k
  simp only [mem_filter,mem_univ,true_and,successes,evMem]
  have a :
      (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
       fun (j : Fin m) (u : Fin n) => decide (∀ v ∈ masks k j, v ≠ u → x v ≠ x u)) =
      answers x (masks k) := by
    funext j u
    unfold answers askBit
    exact decide_eq_decide.mpr Iff.rfl
  have t :
      (letI : ∀ p : Prop, Decidable p := Classical.propDecidable;
        fun u v => decide (x u=x v)) = together x := by
    funext u v
    unfold together
    exact decide_eq_decide.mpr Iff.rfl
  rw [a,t]

end PEqualNP.Outside.L_lib_3151_aux

open PEqualNP.Outside.L_lib_3151_aux in
theorem PEqualNP.Outside.L_lib_3151 : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ n : Nat, 5 ≤ n →
  let V := Fin n
  let P := V → V → Bool
  let works := fun (m : Nat) =>
    ∃ K : Nat, 0 < K ∧
      ∃ (masks : Fin K → Fin m → Finset V) (read : Fin K → (Fin m → V → Bool) → P),
        ∀ x : V → Fin 3, Function.Surjective x →
          let good := (Finset.univ : Finset (Fin K)).filter (fun k =>
            let a := fun (j : Fin m) (u : V) =>
              decide (∀ v ∈ masks k j, v ≠ u → x v ≠ x u)
            read k a = (fun u v => decide (x u = x v)))
          2*K ≤ 3*good.card
  works (36*(Nat.log2 n + 1)) ∧
  ∀ m : Nat, works m → 1 + Nat.log2 ((n-1)/4) ≤ 48*m := by
  intro n n5
  dsimp only
  constructor
  · obtain ⟨K,k0,masks,read,ok⟩ := upperMasks n
    refine ⟨K,k0,masks,read,?_⟩
    intro x h
    rw [rawSuccess masks read x]
    exact ok x h
  · intro m h
    obtain ⟨K,k0,masks,read,ok⟩ := h
    apply lowerMasks n5 (m:=m)
    refine ⟨K,k0,masks,read,?_⟩
    intro x good
    have t := ok x good
    rw [rawSuccess masks read x] at t
    exact t
