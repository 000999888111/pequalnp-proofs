import PEqualNP.Defs

open scoped BigOperators

namespace PEqualNP.Outside.L_lib_3263_aux

section Index

def hits {A : Type} [Fintype A] (x y : A→Bool) : Nat :=
  (Finset.univ.filter (fun i=>x i=y i)).card

theorem momentForm {A : Type} [Fintype A] [DecidableEq A] (t : ℚ) (d : A→Bool) :
    (∑ x : A→Bool,t^hits x d) = (t+1)^Fintype.card A := by
  have val (x : A→Bool) : t^hits x d=∏ i : A,if x i=d i then t else 1 := by
    rw [← Finset.prod_filter,Finset.prod_const]
    rfl
  simp_rw [val]
  rw [← Fintype.prod_sum (fun i (c : Bool)=>if c=d i then t else 1)]
  have s (i : A) : (∑ c : Bool,if c=d i then t else 1)=t+1 := by
    rw [Fintype.sum_bool]
    cases d i <;> simp [add_comm]
  simp only [s,Finset.prod_const,Finset.card_univ]

theorem momentBound {A R : Type} [Fintype A] [DecidableEq A] [Fintype R]
    (encode : (A→Bool)→R) (decode : R→A→Bool) (t : ℚ) (ht : 0≤t) :
    (∑ x : A→Bool,t^hits x (decode (encode x))) ≤ (Fintype.card R:ℚ)*(t+1)^Fintype.card A := by
  classical
  calc
    _ ≤ ∑ x : A→Bool,∑ r : R,t^hits x (decode r) :=
      Finset.sum_le_sum (fun x _=>Finset.single_le_sum (f:=fun r=>t^hits x (decode r))
        (fun _ _=>pow_nonneg ht _) (Finset.mem_univ _))
    _ = _ := by
      rw [Finset.sum_comm]
      simp [momentForm,nsmul_eq_mul]

theorem ratTangent (t : ℚ) (ht : 1≤t) (a b : Nat) :
    t^b*(1+(t-1)*((a:ℚ)-b)) ≤ t^a := by
  have tp : 0<t := zero_lt_one.trans_le ht
  rcases le_total b a with h|h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.cast_add,add_sub_cancel_left,pow_add]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg tp.le _)
    have p := one_add_mul_le_pow (a:=t-1) (by linarith) k
    rwa [show 1+(t-1)=t from by ring,mul_comm (k:ℚ)] at p
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    have tinv : t⁻¹≤1 := inv_le_one_of_one_le₀ ht
    have e : (1:ℚ)+(t⁻¹-1)=t⁻¹ := by ring
    have s := one_add_mul_le_pow (a:=t⁻¹-1) (by have p := inv_nonneg.mpr tp.le; linarith) k
    rw [e] at s
    have le : 1+(t-1)*((a:ℚ)-(a+k:Nat)) ≤ (t⁻¹)^k := by
      apply le_trans _ s
      have h' : (0:ℚ)≤(k:ℚ)*(t+t⁻¹-2) := by
        have n : 0≤t+t⁻¹-2 := by
          rw [show t+t⁻¹-2=(t-1)^2/t from by field_simp; ring]
          positivity
        exact mul_nonneg (by positivity) n
      push_cast
      nlinarith
    apply (mul_le_mul_of_nonneg_left le (pow_nonneg tp.le (a+k))).trans_eq
    rw [pow_add,mul_assoc,← mul_pow,mul_inv_cancel₀ tp.ne',one_pow,mul_one]

theorem sumTangent {X : Type} [Fintype X] (t : ℚ) (ht : 1≤t) (a : X→Nat) (b : Nat)
    (mean : Fintype.card X*b≤∑ x,a x) :
    (Fintype.card X:ℚ)*t^b≤∑ x,t^a x := by
  have em : (Fintype.card X:ℚ)*(b:ℚ)≤∑ x,(a x:ℚ) := by exact_mod_cast mean
  have h : 0≤(t-1)*((∑ x,(a x:ℚ))-(Fintype.card X:ℚ)*b) :=
    mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr em)
  calc
    _ ≤ t^b*((Fintype.card X:ℚ)+(t-1)*((∑ x,(a x:ℚ))-(Fintype.card X:ℚ)*b)) := by
      rw [mul_comm (Fintype.card X:ℚ)]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h) (pow_nonneg (by linarith) _)
    _ = ∑ x,t^b*(1+(t-1)*((a x:ℚ)-b)) := by
      rw [← Finset.mul_sum]
      congr 1
      simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
        Finset.card_univ,nsmul_eq_mul,mul_one]
    _ ≤ _ := Finset.sum_le_sum (fun x _=>ratTangent t ht (a x) b)

theorem evalFiber {A X : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    (i : A) (x : X) :
    ((Finset.univ : Finset (A→X)).filter (fun f=>f i=x)).card =
      Fintype.card X^(Fintype.card A-1) := by
  simpa only [Fintype.piFinset_univ,Finset.card_univ] using
    (Fintype.card_filter_piFinset_const_eq_of_mem (Finset.univ : Finset X) i (Finset.mem_univ x))

theorem tupleScore {X : Type} [Fintype X] [DecidableEq X] (L : Nat) (a : X→Nat) :
    (∑ f : Fin L→X,∑ i : Fin L,a (f i)) =
      L*(Fintype.card X)^(L-1)*(∑ x,a x) := by
  rw [Finset.sum_comm]
  have val (i : Fin L) : (∑ f : Fin L→X,a (f i)) = Fintype.card X^(L-1)*(∑ x,a x) := by
    have h := Finset.sum_fiberwise_eq_sum_filter (Finset.univ : Finset (Fin L→X))
      (Finset.univ : Finset X) (fun f=>f i) (fun f=>a (f i))
    simp only [Finset.mem_univ,Finset.filter_true] at h
    rw [← h,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    have e : (∑ f ∈ (Finset.univ : Finset (Fin L→X)).filter (fun f=>f i=x),a (f i)) =
        ((Finset.univ : Finset (Fin L→X)).filter (fun f=>f i=x)).card*a x := by
      apply Finset.sum_const_nat
      intro f hf
      rw [(Finset.mem_filter.mp hf).2]
    rw [e,evalFiber,Fintype.card_fin]
  simp_rw [val]
  simp [nsmul_eq_mul,mul_assoc]

theorem tupleMoment {X : Type} [Fintype X] [DecidableEq X] (L : Nat) (a : X→Nat) (t : ℚ) :
    (∑ f : Fin L→X,t^(∑ i : Fin L,a (f i))) = (∑ x,t^a x)^L := by
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  rw [← Fintype.prod_sum (fun (_ : Fin L) (x : X)=>t^a x)]
  simp

theorem ratGain {D : Nat} (hd : 2≤D) :
    (2:ℚ) ≤ (((1+1/(D:ℚ))^(D+2))*((1-1/(D:ℚ))^(D-2)))^D := by
  let d : ℚ := D
  let x : ℚ := 1/d
  let p := 1+x
  let m := 1-x
  have d2 : 2≤d := by dsimp [d]; exact_mod_cast hd
  have dp : 0<d := by linarith
  have xp : 0<x := one_div_pos.mpr dp
  have xmax : x≤(1/2:ℚ) := one_div_le_one_div_of_le (by norm_num) d2
  have dx : d*x=1 := by unfold x; field_simp
  have de : D+2=(D-2)+4 := by omega
  have eq : p^(D+2)*m^(D-2)=(p*m)^(D-2)*p^4 := by rw [de,pow_add,mul_pow]; ring
  have xs : (p*m)^(D-2)≥m := by
    have e : p*m=1+(-x^2) := by unfold p m; ring
    rw [e]
    apply le_trans _ (one_add_mul_le_pow (a:=-x^2) (by nlinarith) (D-2))
    have n : ((D-2:Nat):ℚ)≤d := by dsimp [d]; exact_mod_cast Nat.sub_le D 2
    have n' := mul_le_mul_of_nonneg_right n (sq_nonneg x)
    have dx' : d*x^2=x := by linear_combination x*dx
    rw [dx'] at n'
    unfold m
    linarith
  have ps : p^4≥1+4*x := by simpa [p] using one_add_mul_le_pow (a:=x) (by linarith) 4
  have h : p≤p^(D+2)*m^(D-2) := by
    rw [eq]
    apply le_trans _ (mul_le_mul xs ps (by linarith) (by linarith [xs] : 0≤(p*m)^(D-2)))
    unfold p m
    nlinarith [mul_nonneg xp.le (show 0≤1-2*x by linarith)]
  apply le_trans _ (pow_le_pow_left₀ (by dsimp [p]; linarith) h D)
  have z := one_add_mul_le_pow (a:=x) (by linarith) D
  change 1+d*x≤p^D at z
  rw [dx] at z
  norm_num at z
  exact z

theorem indexLower {A : Type} [Fintype A] [DecidableEq A] {D b : Nat} (hd : 2≤D)
    (enc : (A→Bool)→Fin (2^b)) (dec : Fin (2^b)→A→Bool)
    (success : (D+2)*Fintype.card (A→Bool)*Fintype.card A ≤
      2*D*(∑ x : A→Bool,hits x (dec (enc x)))) :
    Fintype.card A≤2*D^2*b := by
  classical
  let q := Fintype.card A
  let X := A→Bool
  let N := Fintype.card X
  let L := 2*D
  let a (x : X) := hits x (dec (enc x))
  let T (f : Fin L→X) := ∑ i,a (f i)
  let B := (D+2)*q
  let p : ℚ := 1+1/(D:ℚ)
  let m : ℚ := 1-1/(D:ℚ)
  let t := p/m
  have mp : 0<m := by
    have h : (2:ℚ)≤D := by exact_mod_cast hd
    have v := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<2) h
    dsimp [m]; linarith
  have ht : 1≤t := by
    apply (le_div_iff₀ mp).mpr
    simp only [one_mul]
    have n : (0:ℚ)≤1/(D:ℚ) := by positivity
    dsimp [p,m]
    linarith
  have pm : p+m=2 := by dsimp [p,m]; ring
  have tm : t*m=p := by dsimp [t]; field_simp
  have sm : (t+1)*m=2 := by rw [add_mul,tm,one_mul,pm]
  have hL : L-1+1=L := by dsimp [L]; omega
  have hn : N=2^q := by simp [N,X,q,Fintype.card_fun]
  have mean : Fintype.card (Fin L→X)*B≤∑ f,T f := by
    rw [Fintype.card_fun,Fintype.card_fin,show (∑ f,T f)=L*N^(L-1)*(∑ x,a x) from tupleScore L a]
    change N^L*B≤_
    conv_lhs => rw [← hL,pow_succ]
    calc
      _ = N^(L-1)*(N*B) := by ring
      _ ≤ N^(L-1)*(L*(∑ x,a x)) := by
        apply Nat.mul_le_mul_left
        dsimp only [L,B]
        simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using success
      _ = _ := by ring
  have h₀ := sumTangent t ht T B mean
  rw [show (∑ f,t^T f)=(∑ x,t^a x)^L from tupleMoment L a t] at h₀
  have hz : (∑ x : X,t^a x) ≤ (2:ℚ)^b*(t+1)^q := by
    have v := momentBound enc dec t (by linarith)
    simpa only [Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] using v
  have h₁ := h₀.trans (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _=>pow_nonneg (by linarith) _)) hz L)
  rw [Fintype.card_fun,Fintype.card_fin] at h₁
  change (N^L:Nat)*(t^B)≤_ at h₁
  push_cast at h₁
  rw [hn] at h₁
  push_cast at h₁
  have le := mul_le_mul_of_nonneg_right h₁ (pow_nonneg mp.le (q*L))
  have expEq : q*L=B+(D-2)*q := by dsimp [L,B]; nlinarith [show D-2+2=D by omega]
  have left : t^B*m^(q*L)=(p^(D+2)*m^(D-2))^q := by
    rw [expEq,pow_add,← mul_assoc,← mul_pow,tm,mul_pow,← pow_mul,← pow_mul]
  have right : ((2:ℚ)^b*(t+1)^q)^L*m^(q*L) = (2:ℚ)^(b*L)*(2:ℚ)^(q*L) := by
    rw [mul_pow,← pow_mul,← pow_mul,mul_assoc,← mul_pow,sm]
  rw [mul_assoc,left,right,← pow_mul] at le
  have h : (p^(D+2)*m^(D-2))^q≤(2:ℚ)^(b*L) := by
    rw [mul_comm (2^ (q*L):ℚ)] at le
    exact le_of_mul_le_mul_right le (by positivity : 0<(2:ℚ)^(q*L))
  have a0 : 0≤(p^(D+2)*m^(D-2))^q := by dsimp [p]; positivity
  have h' := pow_le_pow_left₀ a0 h D
  have hl : ((p^(D+2)*m^(D-2))^q)^D=((p^(D+2)*m^(D-2))^D)^q := by
    rw [← pow_mul,← pow_mul,Nat.mul_comm q D]
  have h'' : ((p^(D+2)*m^(D-2))^D)^q≤(2:ℚ)^(b*L*D) := calc
    _ = ((p^(D+2)*m^(D-2))^q)^D := hl.symm
    _ ≤ _ := h'
    _ = _ := (pow_mul ..).symm
  have g : (2:ℚ)≤(p^(D+2)*m^(D-2))^D := ratGain hd
  have v := (pow_le_pow_left₀ (by norm_num : (0:ℚ)≤2) g q).trans h''
  have out := (pow_le_pow_iff_right₀ (by norm_num : (1:ℚ)<2)).mp v
  dsimp [q,L] at out
  convert out using 1 <;> ring

end Index

section Trees

structure Tree (E : Type) (d : Nat) where
  root : Fin d
  leaf : Fin d→Option E
  l : Fin d→Fin d
  r : Fin d→Fin d
  ordered : ∀ a,leaf a=none → l a<a ∧ r a<a ∧ l a≠r a
  parentCount : ∀ a, ((Finset.univ : Finset (Fin d)).filter
    (fun b=>leaf b=none ∧ (l b=a ∨ r b=a))).card = if a=root then 0 else 1
  leafFrame : ∀ e : E,∃! a,leaf a=some e

def Parents {E : Type} {d : Nat} (T : Tree E d) (a b : Fin d) : Prop :=
  T.leaf b=none ∧ (T.l b=a ∨ T.r b=a)

abbrev Up {E : Type} {d : Nat} (T : Tree E d) := Relation.ReflTransGen (Parents T)

theorem parentLt {E : Type} {d : Nat} (T : Tree E d) {a b : Fin d} (h : Parents T a b) : a<b := by
  obtain ⟨hl,hr,_⟩ := T.ordered b h.1
  exact h.2.elim (fun e=>e▸hl) (fun e=>e▸hr)

theorem upLe {E : Type} {d : Nat} (T : Tree E d) {a b : Fin d} (h : Up T a b) : a≤b := by
  induction h with
  | refl => exact le_rfl
  | tail h p ih => exact ih.trans (parentLt T p).le

theorem parentsUnique {E : Type} {d : Nat} (T : Tree E d) :
    Relator.RightUnique (Parents T) := by
  classical
  intro a b c hb hc
  let F := (Finset.univ : Finset (Fin d)).filter (Parents T a)
  have eq : F.card=(if a=T.root then 0 else 1) := by
    have e : F=(Finset.univ : Finset (Fin d)).filter
        (fun b=>T.leaf b=none ∧ (T.l b=a ∨ T.r b=a)) := by
      ext v; simp [F,Parents]
    rw [e]; exact T.parentCount a
  have le : F.card≤1 := by rw [eq]; split <;> decide
  exact Finset.card_le_one.mp le b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩) c
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩)

theorem parentExists {E : Type} {d : Nat} (T : Tree E d) (a : Fin d) (h : a≠T.root) :
    ∃ b, Parents T a b := by
  have e := T.parentCount a
  rw [if_neg h] at e
  have pos : 0<((Finset.univ : Finset (Fin d)).filter
    (fun b=>T.leaf b=none ∧ (T.l b=a ∨ T.r b=a))).card := by omega
  obtain ⟨b,hb⟩ := Finset.card_pos.mp pos
  exact ⟨b,(Finset.mem_filter.mp hb).2⟩

theorem rootUp {E : Type} {d : Nat} (T : Tree E d) (a : Fin d) : Up T a T.root := by
  induction k : d-a.val using Nat.strong_induction_on generalizing a with
  | ind k ih =>
    by_cases h : a=T.root
    · subst a; exact Relation.ReflTransGen.refl
    · obtain ⟨b,p⟩ := parentExists T a h
      have hb := b.isLt
      have ab : a.val<b.val := parentLt T p
      exact (ih _ (by omega) b rfl).head p

noncomputable def loc {E : Type} {d : Nat} (T : Tree E d) (e : E) : Fin d :=
  Classical.choose (T.leafFrame e)

theorem locLeaf {E : Type} {d : Nat} (T : Tree E d) (e : E) :
    T.leaf (loc T e)=some e := (Classical.choose_spec (T.leafFrame e)).1

theorem locEq {E : Type} {d : Nat} (T : Tree E d) (e : E) {a : Fin d}
    (h : T.leaf a=some e) : loc T e=a := ((Classical.choose_spec (T.leafFrame e)).2 a h).symm

noncomputable def leaves {E : Type} [Fintype E] {d : Nat} (T : Tree E d) (a : Fin d) : Finset E := by
  classical
  exact Finset.univ.filter (fun e=>Up T (loc T e) a)

theorem inLeaves {E : Type} [Fintype E] {d : Nat} (T : Tree E d) (a : Fin d) (e : E) :
    e∈leaves T a ↔ Up T (loc T e) a := by simp [leaves]

theorem leafSize {E : Type} [Fintype E] {d : Nat} (T : Tree E d) (a : Fin d) (e : E)
    (h : T.leaf a=some e) : (leaves T a).card=1 := by
  have e' : leaves T a={e} := by
    ext f
    rw [inLeaves,Finset.mem_singleton]
    constructor
    · intro p
      rcases p.cases_tail with same|⟨b,_,h'⟩
      · exact Option.some.inj ((locLeaf T f).symm.trans (same ▸ h))
      · have hb : T.leaf a=none := h'.1
        rw [h] at hb
        contradiction
    · intro hf
      subst f
      rw [locEq T e h]
  rw [e',Finset.card_singleton]

theorem noSibling {E : Type} {d : Nat} (T : Tree E d) (a b c : Fin d)
    (ab : Parents T b a) (ac : Parents T c a) (ne : b≠c) : ¬Up T b c := by
  intro q
  rcases q.cases_head with eq|⟨j,p,h⟩
  · exact ne eq
  · have eq := parentsUnique T ab p
    subst j
    exact (not_lt_of_ge (upLe T h)) (parentLt T ac)

theorem childLeaves {E : Type} [Fintype E] {d : Nat} (T : Tree E d) (a : Fin d)
    (h : T.leaf a=none) :
    (leaves T a).card=(leaves T (T.l a)).card+(leaves T (T.r a)).card := by
  classical
  have lp : Parents T (T.l a) a := ⟨h,Or.inl rfl⟩
  have rp : Parents T (T.r a) a := ⟨h,Or.inr rfl⟩
  have ne := (T.ordered a h).2.2
  have e : leaves T a=leaves T (T.l a) ∪ leaves T (T.r a) := by
    ext f; simp only [Finset.mem_union,inLeaves]
    constructor
    · intro q
      rcases q.cases_tail with same|⟨b,hb,p⟩
      · have z := locLeaf T f
        rw [← same,h] at z
        contradiction
      · rcases p.2 with eq|eq
        · exact Or.inl (eq.symm ▸ hb)
        · exact Or.inr (eq.symm ▸ hb)
    · intro z
      exact z.elim (fun p=>p.tail lp) (fun p=>p.tail rp)
  rw [e,Finset.card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro f h₁ h₂
  have e₁ := (inLeaves _ _ _).mp h₁
  have e₂ := (inLeaves _ _ _).mp h₂
  rcases Relation.ReflTransGen.total_of_right_unique (parentsUnique T) e₁ e₂ with p|p
  · exact noSibling T a _ _ lp rp ne p
  · exact noSibling T a _ _ rp lp ne.symm p

theorem balanced {E : Type} [Fintype E] {d : Nat} (T : Tree E d) (size : 2≤Fintype.card E) :
    ∃ a, Fintype.card E≤3*(leaves T a).card ∧
      3*(leaves T a).card≤2*Fintype.card E := by
  have select (a : Fin d) (large : Fintype.card E≤3*(leaves T a).card) :
      ∃ b, Fintype.card E≤3*(leaves T b).card ∧ 3*(leaves T b).card≤2*Fintype.card E := by
    induction v : a.val using Nat.strong_induction_on generalizing a with
    | ind v ih =>
      by_cases endP : 3*(leaves T a).card≤2*Fintype.card E
      · exact ⟨a,large,endP⟩
      cases h : T.leaf a with
      | some e => have t := leafSize T a e h; omega
      | none =>
        have sp := childLeaves T a h
        obtain ⟨l,r,_⟩ := T.ordered a h
        by_cases c : Fintype.card E≤3*(leaves T (T.l a)).card
        · exact ih _ (by exact v ▸ (show (T.l a).val<a.val from l)) _ c rfl
        · exact ih _ (by exact v ▸ (show (T.r a).val<a.val from r)) _ (by omega) rfl
  apply select T.root
  have r : leaves T T.root=Finset.univ := by ext e; simp [inLeaves,rootUp]
  rw [r,Finset.card_univ]; omega

structure Machine {E : Type} {d : Nat} (T : Tree E d) (bits seeds : Nat) where
  read : Fin seeds→Fin d→Bool→Fin (2^bits)
  join : Fin seeds→Fin d→Fin (2^bits)→Fin (2^bits)→Fin (2^bits)
  answer : Fin seeds→Fin (2^bits)→Bool
  run : Fin seeds→(E→Bool)→Fin d→Fin (2^bits)
  readOK : ∀ z x a e,T.leaf a=some e → run z x a=read z a (x e)
  joinOK : ∀ z x a,T.leaf a=none → run z x a=join z a (run z x (T.l a)) (run z x (T.r a))

theorem insideRun {E : Type} [Fintype E] {d bits seeds : Nat} {T : Tree E d}
    (M : Machine T bits seeds) (z : Fin seeds) (x y : E→Bool) (a : Fin d)
    (eq : ∀ e∈leaves T a,x e=y e) : M.run z x a=M.run z y a := by
  induction v : a.val using Nat.strong_induction_on generalizing a with
  | ind v ih =>
    cases h : T.leaf a with
    | some e =>
      rw [M.readOK z x a e h,M.readOK z y a e h]
      have p := (inLeaves T a e).mpr (show Up T (loc T e) a from by rw [locEq T e h])
      rw [eq e p]
    | none =>
      rw [M.joinOK z x a h,M.joinOK z y a h]
      have c b (p : Parents T b a) : M.run z x b=M.run z y b := by
        have lt : b.val<a.val := parentLt T p
        apply ih _ (by omega) b _ rfl
        intro e h
        exact eq e ((inLeaves _ _ _).mpr (((inLeaves _ _ _).mp h).tail p))
      rw [c _ ⟨h,Or.inl rfl⟩,c _ ⟨h,Or.inr rfl⟩]

theorem outsideRun {E : Type} [Fintype E] {d bits seeds : Nat} {T : Tree E d}
    (M : Machine T bits seeds) (z : Fin seeds) (x y : E→Bool) (cut : Fin d)
    (eq : ∀ e∉leaves T cut,x e=y e) (msg : M.run z x cut=M.run z y cut) (a : Fin d)
    (top : Up T a cut→a=cut) : M.run z x a=M.run z y a := by
  induction v : a.val using Nat.strong_induction_on generalizing a with
  | ind v ih =>
    by_cases same : a=cut
    · subst a; exact msg
    cases h : T.leaf a with
    | some e =>
      rw [M.readOK z x a e h,M.readOK z y a e h]
      apply congrArg
      apply eq
      intro k
      exact same (top (locEq T e h ▸ (inLeaves _ _ _).mp k))
    | none =>
      rw [M.joinOK z x a h,M.joinOK z y a h]
      have c b (p : Parents T b a) : M.run z x b=M.run z y b := by
        have lt : b.val<a.val := parentLt T p
        apply ih _ (by omega) b _ rfl
        intro h
        rcases h.cases_head with k|⟨j,p',hj⟩
        · exact k
        · have e := parentsUnique T p p'
          subst j
          exact (same (top hj)).elim
      rw [c _ ⟨h,Or.inl rfl⟩,c _ ⟨h,Or.inr rfl⟩]

end Trees

section Dense

abbrev E (n : Nat) := {e : Fin n×Fin n // e.1≠e.2}

noncomputable def links {V : Type} [DecidableEq V] (R : V→V→Prop) (s t : Finset V) : Finset (V×V) := by
  classical
  exact (s ×ˢ t).filter (fun a=>R a.1 a.2)

theorem linkMem {V : Type} [DecidableEq V] (R : V→V→Prop) (s t : Finset V) (x y : V) :
    (x,y)∈links R s t ↔ x∈s ∧ y∈t ∧ R x y := by
  simp only [links,Finset.mem_filter,Finset.mem_product,and_assoc]

noncomputable def deg {V : Type} [DecidableEq V] (R : V→V→Prop) (t : Finset V) (x : V) : Nat := by
  classical
  exact (t.filter (R x)).card

theorem linksRows {V : Type} [DecidableEq V] (R : V→V→Prop) (s t : Finset V) :
    (links R s t).card = ∑ x∈s,deg R t x := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f:=Prod.fst) (t:=s) (fun u hu=>((linkMem R s t _ _).mp hu).1)]
  apply Finset.sum_congr rfl
  intro x hx
  unfold deg
  symm
  apply Finset.card_bij (i:=fun y _=>(x,y))
  · intro y hy
    have p := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨(linkMem R s t x y).mpr ⟨hx,p.1,p.2⟩,rfl⟩
  · intro y _ y' _ eq
    exact congrArg Prod.snd eq
  · rintro ⟨a,b⟩ h
    obtain ⟨p,h'⟩ := Finset.mem_filter.mp h
    change a=x at h'
    subst a
    have z := (linkMem R s t x b).mp p
    exact ⟨b,Finset.mem_filter.mpr ⟨z.2.1,z.2.2⟩,rfl⟩

theorem linksSwap {V : Type} [DecidableEq V] (R : V→V→Prop) (s t : Finset V) :
    (links R s t).card=(links (fun x y=>R y x) t s).card := by
  classical
  apply Finset.card_bij (i:=fun p _=>p.swap)
  · rintro ⟨x,y⟩ h
    exact (linkMem _ _ _ _ _).mpr ⟨((linkMem _ _ _ _ _).mp h).2.1,
      ((linkMem _ _ _ _ _).mp h).1,((linkMem _ _ _ _ _).mp h).2.2⟩
  · intro a ha b hb eq
    exact congrArg Prod.swap eq
  · rintro ⟨x,y⟩ h
    have e := (linkMem _ _ _ _ _).mp h
    exact ⟨(y,x),(linkMem _ _ _ _ _).mpr ⟨e.2.1,e.1,e.2.2⟩,rfl⟩

theorem linkRemove {n : Nat} (R : Fin n→Fin n→Prop) (B : Finset (Fin n)) :
    (links R Finset.univ Finset.univ).card ≤
      (links R (Finset.univ\B) (Finset.univ\B)).card+2*n*B.card := by
  classical
  let C := (Finset.univ : Finset (Fin n))
  let U := C\B
  have h : links R C C ⊆ (links R U U ∪ B ×ˢ C) ∪ C ×ˢ B := by
    rintro ⟨x,y⟩ h
    have v := (linkMem _ _ _ _ _).mp h
    by_cases bx : x∈B
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_product.mpr ⟨bx,v.2.1⟩))))
    by_cases by' : y∈B
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_product.mpr ⟨v.1,by'⟩))
    have x' : x∈U := Finset.mem_sdiff.mpr ⟨v.1,bx⟩
    have y' : y∈U := Finset.mem_sdiff.mpr ⟨v.2.1,by'⟩
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl ((linkMem _ _ _ _ _).mpr ⟨x',y',v.2.2⟩))))
  calc
    _ ≤ _ := Finset.card_le_card h
    _ ≤ (links R U U ∪ B ×ˢ C).card+(C ×ˢ B).card := Finset.card_union_le _ _
    _ ≤ ((links R U U).card+(B ×ˢ C).card)+(C ×ˢ B).card :=
      Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ = _ := by simp only [Finset.card_product,C,Finset.card_univ,Fintype.card_fin]; ring

theorem edgeCount (n : Nat) : Fintype.card (E n)=n*(n-1) := by
  classical
  let s := links (fun (x y : Fin n)=>x≠y) Finset.univ Finset.univ
  let e : E n ≃ ↥s := Equiv.subtypeEquivRight (fun u=>by
    rcases u with ⟨x,y⟩
    simp only [s,linkMem,Finset.mem_univ,true_and])
  rw [Fintype.card_congr e,Fintype.card_coe]
  change (links _ _ _).card=_
  rw [linksRows]
  have h (x : Fin n) : deg (fun x y=>x≠y) Finset.univ x=n-1 := by
    calc
      deg (fun x y=>x≠y) Finset.univ x = ((Finset.univ : Finset (Fin n)).erase x).card := by
        unfold deg
        apply congrArg Finset.card
        ext y
        simp only [Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,true_and,and_true]
        exact ne_comm
      _ = _ := by rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
  simp_rw [h]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rfl

def Red {n : Nat} (S : Finset (E n)) (x y : Fin n) : Prop :=
  ∃ h : x≠y,(⟨(x,y),h⟩ : E n)∈S

def Blue {n : Nat} (S : Finset (E n)) (x y : Fin n) : Prop :=
  ∃ h : x≠y,(⟨(x,y),h⟩ : E n)∉S

theorem redExact {n : Nat} (S : Finset (E n)) :
    (links (Red S) Finset.univ Finset.univ).card=S.card := by
  classical
  symm
  apply Finset.card_bij (i:=fun e _=>e.val)
  · intro e he
    exact (linkMem _ _ _ _ _).mpr ⟨Finset.mem_univ _,Finset.mem_univ _,e.property,he⟩
  · intro e _ f _ eq
    exact Subtype.ext eq
  · rintro ⟨x,y⟩ h
    obtain ⟨_,_,p,h⟩ := (linkMem _ _ _ _ _).mp h
    exact ⟨⟨(x,y),p⟩,h,rfl⟩

theorem blueExact {n : Nat} (S : Finset (E n)) :
    (links (Blue S) Finset.univ Finset.univ).card=Fintype.card (E n)-S.card := by
  classical
  have h : Blue S=Red (Finset.univ\S) := by
    funext x y
    apply propext
    simp only [Blue,Red,Finset.mem_sdiff,Finset.mem_univ,true_and]
  rw [h,redExact,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]

theorem topPick {V : Type} [DecidableEq V] (s : Finset V) (f : V→Nat) {k : Nat} (h : k≤s.card) :
    ∃ t⊆s,t.card=k ∧ k*(∑ i∈s,f i)≤s.card*(∑ j∈t,f j) := by
  classical
  obtain ⟨t,ht,ht'⟩ := Finset.exists_subset_card_eq h
  let all := s.powersetCard k
  have ne : all.Nonempty := ⟨t,Finset.mem_powersetCard.mpr ⟨ht,ht'⟩⟩
  obtain ⟨t,ht,opt⟩ := Finset.exists_max_image all (fun t=>∑ j∈t,f j) ne
  obtain ⟨ts,tk⟩ := Finset.mem_powersetCard.mp ht
  have cut (i : V) (his : i∈s\t) (j : V) (hjt : j∈t) : f i≤f j := by
    have hi := Finset.mem_sdiff.mp his
    have jn : i∉t.erase j := fun z=>hi.2 (Finset.mem_erase.mp z).2
    let b := insert i (t.erase j)
    have hb : b⊆s := by
      intro a ha
      rcases Finset.mem_insert.mp ha with e|e
      · exact e.symm ▸ hi.1
      · exact ts (Finset.mem_erase.mp e).2
    have lens : b.card=k := by
      unfold b
      rw [Finset.card_insert_of_notMem jn,Finset.card_erase_add_one hjt,tk]
    have a := opt b (Finset.mem_powersetCard.mpr ⟨hb,lens⟩)
    rw [Finset.sum_insert jn] at a
    have b := Finset.sum_erase_add t f hjt
    omega
  have sum : (s\t).card*(∑ j∈t,f j) ≥ t.card*(∑ i∈s\t,f i) := by
    have e := Finset.sum_le_sum (s:=s\t) (fun i hi=>Finset.sum_le_sum (s:=t) (fun j hj=>cut i hi j hj))
    simpa only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,← Finset.mul_sum] using e
  have se := Finset.sum_sdiff ts (f:=f)
  have ce := Finset.card_sdiff_add_card_eq_card ts
  refine ⟨t,ts,tk,?_⟩
  rw [← tk,← se,← ce]
  nlinarith

theorem maxDeg {n : Nat} (R : Fin n→Fin n→Prop) (U : Finset (Fin n)) (np : 0<n)
    (large : n*n≤4*(links R U U).card) : ∃ p∈U,n≤4*deg R U p := by
  classical
  have un : U.Nonempty := by
    by_contra h
    have e := Finset.not_nonempty_iff_eq_empty.mp h
    rw [e,linksRows,Finset.sum_empty,mul_zero] at large
    exact (Nat.not_le_of_lt (Nat.mul_pos np np)) large
  obtain ⟨p,hp,mx⟩ := Finset.exists_max_image U (deg R U) un
  have d : (links R U U).card≤n*deg R U p := by
    rw [linksRows]
    refine (Finset.sum_le_sum (s:=U) (g:=fun _=>deg R U p) mx).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    exact Nat.mul_le_mul_right _ ((Finset.card_le_univ U).trans_eq (Fintype.card_fin n))
  refine ⟨p,hp,?_⟩
  apply Nat.le_of_mul_le_mul_left (c:=n) _ np
  exact large.trans (by nlinarith)

theorem degFilter {V : Type} [DecidableEq V] (R : V→V→Prop) (U : Finset V) (p : V) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    deg R U p=(U.filter (R p)).card := by
  unfold deg
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter]

theorem enoughDelete {V : Type} [DecidableEq V] (S B : Finset V) (k : Nat) (h : k+B.card≤S.card) :
    ∃ T⊆S\B,T.card=k := by
  apply Finset.exists_subset_card_eq
  have := Finset.card_le_card_sdiff_add_card (s:=S) (t:=B)
  omega

structure Pack {n : Nat} (S : Finset (E n)) (s t u : Fin n) (k : Nat) where
  p : Fin n
  r : Fin n
  pFresh : p∉({s,t,u} : Finset (Fin n))
  rFresh : r∉insert p ({s,t,u} : Finset (Fin n))
  L : Finset (Fin n)
  R : Finset (Fin n)
  A : Finset (Fin n)
  B : Finset (Fin n)
  Lsize : L.card=2*k
  Rsize : R.card=2*k
  Asize : A.card=2*k
  Bsize : B.card=2*k
  Lfresh : ∀ a∈L,a∉insert r (insert p ({s,t,u} : Finset (Fin n)))
  Rfresh : ∀ b∈R,b∉insert r (insert p ({s,t,u} : Finset (Fin n))) ∧ b∉L
  Afresh : ∀ a∈A,a∉insert r (insert p ({s,t,u} : Finset (Fin n))) ∧ a∉L ∧ a∉R
  Bfresh : ∀ b∈B,b∉insert r (insert p ({s,t,u} : Finset (Fin n))) ∧ b∉L ∧ b∉R ∧ b∉A
  Lblue : ∀ a∈L,Blue S p a
  Rblue : ∀ a∈R,Blue S a r
  dense : 2*k*k≤3*(links (Red S) A B).card

set_option maxHeartbeats 900000 in
theorem mkPack {n k : Nat} {S : Finset (E n)} (nn : 131≤n) (kp : 0<k) (kn : 128*k+3≤n)
    (red : n*(n-1)≤3*S.card) (blue : 3*S.card≤2*(n*(n-1))) (s t u : Fin n) :
    Nonempty (Pack S s t u k) := by
  classical
  let C := (Finset.univ : Finset (Fin n))
  let X : Finset (Fin n) := {s,t,u}
  have xc : X.card≤3 := by
    exact (Finset.card_insert_le _ _).trans (by have z := Finset.card_le_two (a:=t) (b:=u); omega)
  have blueAll : n*(n-1)≤3*(links (Blue S) C C).card := by
    rw [blueExact,edgeCount]
    have z : S.card ≤ n*(n-1) := by
      rw [← edgeCount]
      exact Finset.card_le_univ _
    omega
  have nn1 : n-1+1=n := by omega
  have blueRemain (Q : Finset (Fin n)) (hq : Q.card≤4) :
      n*n≤4*(links (Blue S) (C\Q) (C\Q)).card := by
    have cut := linkRemove (Blue S) Q
    have h := Nat.mul_le_mul_left (2*n) hq
    nlinarith [Nat.mul_le_mul_left n (show 100≤n by omega)]
  obtain ⟨p,hp,pd⟩ := maxDeg (Blue S) (C\X) (by omega) (blueRemain X (xc.trans (by decide)))
  let Y := insert p X
  have yc : Y.card≤4 := (Finset.card_insert_le _ _).trans (by omega)
  have bm : n*n≤4*(links (fun x y=>Blue S y x) (C\Y) (C\Y)).card := by
    rw [← linksSwap (Blue S)]
    exact blueRemain Y yc
  obtain ⟨r,hr,rd⟩ := maxDeg _ (C\Y) (by omega) bm
  let Z := insert r Y
  have zc : Z.card≤5 := (Finset.card_insert_le _ _).trans (by omega)
  let src := (C\X).filter (Blue S p)
  let dst := (C\Y).filter (fun a=>Blue S a r)
  have ds : n≤4*src.card := pd
  have dt : n≤4*dst.card := rd
  obtain ⟨L,hL,cL⟩ := enoughDelete src Z (2*k) (by omega)
  let ZL := Z∪L
  have dz : ZL.card≤5+2*k := (Finset.card_union_le _ _).trans (by omega)
  obtain ⟨R,hR,cR⟩ := enoughDelete dst ZL (2*k) (by omega)
  let Q := ZL∪R
  have cq : Q.card≤5+4*k := (Finset.card_union_le _ _).trans (by omega)
  let U := C\Q
  have uc : U.card+Q.card=n := by
    exact (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Q)).trans (by simp [C])
  let a := 2*k
  have au : a≤U.card := by dsimp [a]; omega
  have a64 : 64*a≤n := by dsimp [a]; omega
  have n124 : 124≤n := by omega
  have redU : 3*n*n≤16*(links (Red S) U U).card := by
    have h := linkRemove (Red S) Q
    rw [redExact] at h
    have hh := Nat.mul_le_mul_left (2*n) cq
    have u1 := Nat.mul_le_mul_left n kn
    have u2 := Nat.mul_le_mul_left n n124
    change S.card≤(links (Red S) U U).card+2*n*Q.card at h
    nlinarith
  obtain ⟨A,hA,cA,near⟩ := topPick U (deg (Red S) U) au
  have row : 3*a*n≤16*(links (Red S) A U).card := by
    rw [← linksRows,← linksRows] at near
    have less : U.card≤n := (Finset.card_le_univ U).trans_eq (Fintype.card_fin n)
    have p := Nat.mul_le_mul_right (links (Red S) A U).card less
    have q := Nat.mul_le_mul_left a redU
    apply Nat.le_of_mul_le_mul_left (c:=n) _ (by omega)
    nlinarith
  let V := U\A
  have vcard : V.card+A.card=U.card := Finset.card_sdiff_add_card_eq_card hA
  have aV : a≤V.card := by dsimp [a] at *; omega
  have drop : (links (Red S) A U).card≤(links (Red S) A V).card+a*a := by
    have sub : links (Red S) A U ⊆ links (Red S) A V ∪ A ×ˢ A := by
      rintro ⟨x,y⟩ hy
      have h := (linkMem _ _ _ _ _).mp hy
      by_cases e : y∈A
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_product.mpr ⟨h.1,e⟩))
      · exact Finset.mem_union.mpr (Or.inl ((linkMem _ _ _ _ _).mpr
          ⟨h.1,Finset.mem_sdiff.mpr ⟨h.2.1,e⟩,h.2.2⟩))
    exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans_eq (by rw [Finset.card_product,cA]))
  have redV : a*n≤6*(links (Red S) A V).card := by
    have d := Nat.mul_le_mul_left a a64
    nlinarith
  obtain ⟨B,hB,cB,other⟩ := topPick V (deg (fun x y=>Red S y x) A) aV
  have dense : a*a≤6*(links (Red S) A B).card := by
    rw [← linksRows,← linksRows,← linksSwap (Red S),← linksSwap (Red S)] at other
    have p := Nat.mul_le_mul_right ((links (Red S) A B).card)
      ((Finset.card_le_univ V).trans_eq (Fintype.card_fin n))
    have h := Nat.mul_le_mul_left a redV
    apply Nat.le_of_mul_le_mul_left (c:=n) _ (by omega)
    nlinarith
  refine ⟨⟨p,r,(Finset.mem_sdiff.mp hp).2,(Finset.mem_sdiff.mp hr).2,L,R,A,B,cL,cR,cA,cB,
    fun i hi=>(Finset.mem_sdiff.mp (hL hi)).2,fun i hi=>?_ ,fun i hi=>?_ ,fun i hi=>?_ ,
    fun i hi=>(Finset.mem_filter.mp (Finset.mem_sdiff.mp (hL hi)).1).2,
    fun i hi=>(Finset.mem_filter.mp (Finset.mem_sdiff.mp (hR hi)).1).2,?_⟩⟩
  · have h := (Finset.mem_sdiff.mp (hR hi)).2
    simpa only [ZL,Finset.mem_union,not_or] using h
  · have h := (Finset.mem_sdiff.mp (hA hi)).2
    simp only [Q,ZL,Finset.mem_union,not_or,and_assoc] at h
    exact h
  · have e := Finset.mem_sdiff.mp (hB hi)
    have h := (Finset.mem_sdiff.mp e.1).2
    simp only [Q,ZL,Finset.mem_union,not_or,and_assoc] at h
    exact ⟨h.1,h.2.1,h.2.2,e.2⟩
  · dsimp [a] at dense
    nlinarith

end Dense

section Drawing

inductive Pos (A B : Type)
  | start | terminal | extra | enter | exit
  | left (a : A) | row (a : A) | col (b : B) | right (b : B)

def level {A B : Type} : Pos A B→Fin 8
  | .start => 0
  | .enter | .extra => 1
  | .left _ => 2
  | .row _ => 3
  | .col _ => 4
  | .right _ => 5
  | .exit => 6
  | .terminal => 7

inductive Lines {A B J : Type} (a : J→A) (b : J→B) (j : J) (x : J→Bool) : Pos A B→Pos A B→Prop
  | start : Lines a b j x .start .enter
  | extra : Lines a b j x .start .extra
  | close : Lines a b j x .exit .terminal
  | selectL : Lines a b j x .enter (.left (a j))
  | selectR : Lines a b j x (.right (b j)) .exit
  | followL (i : A) : Lines a b j x (.left i) (.row i)
  | followR (i : B) : Lines a b j x (.col i) (.right i)
  | data (i : J) (yes : x i=true) : Lines a b j x (.row (a i)) (.col (b i))

theorem levels {A B J : Type} {a : J→A} {b : J→B} {j : J} {x : J→Bool}
    {u v : Pos A B} (h : Lines a b j x u v) : level u<level v := by
  cases h <;> simp only [level] <;> decide

theorem linesValue {A B J : Type} (a : J→A) (b : J→B) (j : J) (x : J→Bool)
    (inj : Function.Injective (fun i=>(a i,b i))) :
    Relation.ReflTransGen (Lines a b j x) .start .terminal ∧
      Relation.ReflTransGen (Lines a b j x) .start .extra ↔ x j=true := by
  constructor
  · rintro ⟨le,_⟩
    let Valid : Pos A B→Prop
      | .start | .extra | .enter => True
      | .left i | .row i => i=a j
      | .col l | .right l => ∃ i,a i=a j ∧ b i=l ∧ x i=true
      | .exit | .terminal => x j=true
    have step {u v} (h : Lines a b j x u v) (hf : Valid u) : Valid v := by
      cases h with
      | start => trivial
      | extra => trivial
      | close => exact hf
      | selectL => rfl
      | selectR =>
        obtain ⟨i,hi,hb,yes⟩ := hf
        have e : i=j := inj (Prod.ext hi hb)
        change x j=true
        rwa [← e]
      | followL _ => exact hf
      | followR _ => exact hf
      | data i yes => exact ⟨i,hf,rfl,yes⟩
    have good {v : Pos A B} (p : Relation.ReflTransGen (Lines a b j x) .start v) :
        Valid v := by
      induction p with
      | refl => trivial
      | tail h p ih => exact step p ih
    exact good le
  · intro yes
    refine ⟨?_ ,Relation.ReflTransGen.single Lines.extra⟩
    exact ((((((Relation.ReflTransGen.single Lines.start).tail Lines.selectL).tail
      (Lines.followL _)).tail (Lines.data j yes)).tail (Lines.followR _)).tail Lines.selectR).tail Lines.close

noncomputable def draw {n : Nat} {P : Type} (e : P↪Fin n) (R : P→P→Prop) (k : E n) : Bool := by
  classical
  exact if ∃ a b,k.val=(e a,e b) ∧ R a b then false else true

def Edges {n : Nat} (x : E n→Bool) (a b : Fin n) : Prop :=
  ∃ e : E n,e.val=(a,b) ∧ x e=false

theorem drawEdges {n : Nat} {P : Type} (e : P↪Fin n) (R : P→P→Prop)
    (ne : ∀ a b,R a b→a≠b) (a b : Fin n) :
    Edges (draw e R) a b ↔ ∃ c d,e c=a ∧ e d=b ∧ R c d := by
  classical
  constructor
  · rintro ⟨k,ke,h⟩
    have eq : ∃ c d,k.val=(e c,e d) ∧ R c d := by
      by_contra ht
      simpa only [draw,if_neg ht,Bool.true_eq_false] using h
    obtain ⟨c,d,z,p⟩ := eq
    have f := z.symm.trans ke
    exact ⟨c,d,congrArg Prod.fst f,congrArg Prod.snd f,p⟩
  · rintro ⟨c,d,rfl,rfl,h⟩
    let k : E n := ⟨(e c,e d),fun eq=>ne c d h (e.injective eq)⟩
    exact ⟨k,rfl,by rw [draw,if_pos ⟨c,d,rfl,h⟩]⟩

theorem pathDraw {n : Nat} {P : Type} (e : P↪Fin n) (R : P→P→Prop)
    (ne : ∀ a b,R a b→a≠b) (s t : P) :
    Relation.ReflTransGen (Edges (draw e R)) (e s) (e t) ↔ Relation.ReflTransGen R s t := by
  constructor
  · intro path
    have lift {b : Fin n} (h : Relation.ReflTransGen (Edges (draw e R)) (e s) b) :
        ∃ v,e v=b ∧ Relation.ReflTransGen R s v := by
      induction h with
      | refl => exact ⟨s,rfl,Relation.ReflTransGen.refl⟩
      | @tail a b h k ih =>
        obtain ⟨v,hv,pv⟩ := ih
        obtain ⟨c,d,hc,hd,rr⟩ := (drawEdges e R ne a b).mp k
        have f : v=c := e.injective (hv.trans hc.symm)
        exact ⟨d,hd,pv.tail (f.symm ▸ rr)⟩
    obtain ⟨v,eq,p⟩ := lift path
    exact (e.injective eq) ▸ p
  · intro p
    induction p with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ h ih => exact ih.tail ((drawEdges e R ne _ _).mpr ⟨_,_,rfl,rfl,h⟩)

theorem drawLayer {n : Nat} {P : Type} (e : P↪Fin n) (R : P→P→Prop) (lvl : P→Fin 8)
    (good : ∀ a b,R a b→lvl a<lvl b) :
    ∃ ℓ : Fin n→Fin 8, ∀ a b,Edges (draw e R) a b→ℓ a<ℓ b := by
  classical
  let ℓ (a : Fin n) := if h : ∃ v,e v=a then lvl (Classical.choose h) else 0
  have he (v : P) : ℓ (e v)=lvl v := by
    have h : ∃ u,e u=e v := ⟨v,rfl⟩
    change (if h' : ∃ u,e u=e v then lvl (Classical.choose h') else 0)=lvl v
    rw [dif_pos h]
    exact congrArg lvl (e.injective (Classical.choose_spec h))
  refine ⟨ℓ,fun a b ab=>?_⟩
  have ne (a b : P) (r : R a b) : a≠b := fun eq=>lt_irrefl _ (eq ▸ good a b r)
  obtain ⟨c,d,rfl,rfl,h⟩ := (drawEdges e R ne a b).mp ab
  rw [he,he]; exact good _ _ h

variable {n k : Nat} {S : Finset (E n)} {s t u : Fin n}

noncomputable def matchL (p : Pack S s t u k) : ↥p.A≃↥p.L :=
  Fintype.equivOfCardEq (by rw [Fintype.card_coe,Fintype.card_coe,p.Asize,p.Lsize])

noncomputable def matchR (p : Pack S s t u k) : ↥p.B≃↥p.R :=
  Fintype.equivOfCardEq (by rw [Fintype.card_coe,Fintype.card_coe,p.Bsize,p.Rsize])

noncomputable def place (p : Pack S s t u k) : Pos ↥p.A ↥p.B→Fin n
  | .start => s
  | .terminal => t
  | .extra => u
  | .enter => p.p
  | .exit => p.r
  | .left a => (matchL p a).val
  | .row a => a.val
  | .col b => b.val
  | .right b => (matchR p b).val

theorem placeInj (p : Pack S s t u k) (st : s≠t) (su : s≠u) (tu : t≠u) :
    Function.Injective (place p) := by
  classical
  let back (i : Fin n) : Pos ↥p.A ↥p.B :=
    if i=s then .start else if i=t then .terminal else if i=u then .extra else if i=p.p then .enter
    else if i=p.r then .exit
    else if h : i∈p.L then .left ((matchL p).symm ⟨i,h⟩)
    else if h : i∈p.R then .right ((matchR p).symm ⟨i,h⟩)
    else if h : i∈p.A then .row ⟨i,h⟩
    else if h : i∈p.B then .col ⟨i,h⟩ else .start
  have pf := p.pFresh
  have rf := p.rFresh
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at pf rf
  have lf i (h : i∈p.L) := p.Lfresh i h
  have rr i (h : i∈p.R) := p.Rfresh i h
  have aa i (h : i∈p.A) := p.Afresh i h
  have bb i (h : i∈p.B) := p.Bfresh i h
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at lf rr aa bb
  apply Function.LeftInverse.injective (g:=back)
  intro v
  cases v with
  | start => simp [back,place]
  | terminal => simp [back,place,st.symm]
  | extra => simp [back,place,su.symm,tu.symm]
  | enter => simp [back,place,pf.1,pf.2.1,pf.2.2]
  | exit => simp [back,place,rf.1,rf.2.1,rf.2.2.1,rf.2.2.2]
  | left a =>
    let v := matchL p a
    have e := lf v.val v.property
    have val := (matchL p).symm_apply_apply a
    change back v.val=Pos.left a
    simp [back,e.1,e.2.1,e.2.2.1,e.2.2.2.1,e.2.2.2.2,v.property,v,val]
  | right b =>
    let v := matchR p b
    obtain ⟨e,h⟩ := rr v.val v.property
    have val := (matchR p).symm_apply_apply b
    change back v.val=Pos.right b
    simp [back,e.1,e.2.1,e.2.2.1,e.2.2.2.1,e.2.2.2.2,v.property,h,v,val]
  | row a =>
    obtain ⟨e,h₁,h₂⟩ := aa a.val a.property
    simp [back,place,e.1,e.2.1,e.2.2.1,e.2.2.2.1,e.2.2.2.2,h₁,h₂,a.property]
  | col b =>
    obtain ⟨e,h₁,h₂,h₃⟩ := bb b.val b.property
    simp [back,place,e.1,e.2.1,e.2.2.1,e.2.2.2.1,e.2.2.2.2,h₁,h₂,h₃,b.property]

abbrev Address (p : Pack S s t u k) := ↥(links (Red S) p.A p.B)

def rowAt (p : Pack S s t u k) (j : Address p) : ↥p.A :=
  ⟨j.val.1,((linkMem _ _ _ _ _).mp j.property).1⟩

def colAt (p : Pack S s t u k) (j : Address p) : ↥p.B :=
  ⟨j.val.2,((linkMem _ _ _ _ _).mp j.property).2.1⟩

theorem addrInj (p : Pack S s t u k) : Function.Injective (fun i=>(rowAt p i,colAt p i)) := by
  intro i j h
  apply Subtype.ext
  exact Prod.ext (congrArg (fun a=>a.1.val) h) (congrArg (fun a=>a.2.val) h)

theorem addrRed (p : Pack S s t u k) (i : Address p) (e : E n)
    (eq : e.val=(place p (.row (rowAt p i)),place p (.col (colAt p i)))) :
    e∈S := by
  obtain ⟨ne,mem⟩ := ((linkMem _ _ _ _ _).mp i.property).2.2
  exact (Subtype.ext eq : e=⟨i.val,ne⟩).symm ▸ mem

theorem selectBlueL (p : Pack S s t u k) (i : Address p) (e : E n)
    (eq : e.val=(place p .enter,place p (.left (rowAt p i)))) : e∉S := by
  let a := matchL p (rowAt p i)
  obtain ⟨ne,h⟩ := p.Lblue a.val a.property
  exact (Subtype.ext eq : e=⟨(p.p,a.val),ne⟩).symm ▸ h

theorem selectBlueR (p : Pack S s t u k) (i : Address p) (e : E n)
    (eq : e.val=(place p (.right (colAt p i)),place p .exit)) : e∉S := by
  let b := matchR p (colAt p i)
  obtain ⟨ne,h⟩ := p.Rblue b.val b.property
  exact (Subtype.ext eq : e=⟨(b.val,p.r),ne⟩).symm ▸ h

noncomputable def input (p : Pack S s t u k) (st : s≠t) (su : s≠u) (tu : t≠u)
    (x : Address p→Bool) (j : Address p) : E n→Bool :=
  draw ⟨place p,placeInj p st su tu⟩ (Lines (rowAt p) (colAt p) j x)

theorem inputInside (p : Pack S s t u k) (st : s≠t) (su : s≠u) (tu : t≠u)
    (x : Address p→Bool) (i j : Address p) (e : E n) (h : e∈S) :
    input p st su tu x i e=input p st su tu x j e := by
  classical
  unfold input draw
  have tr (i j : Address p) :
      (∃ a b,e.val=(place p a,place p b) ∧ Lines (rowAt p) (colAt p) i x a b) →
       ∃ a b,e.val=(place p a,place p b) ∧ Lines (rowAt p) (colAt p) j x a b := by
    rintro ⟨a,b,eq,l⟩
    cases l with
    | selectL => exact (selectBlueL p i e eq h).elim
    | selectR => exact (selectBlueR p i e eq h).elim
    | start => exact ⟨_,_,eq,Lines.start⟩
    | extra => exact ⟨_,_,eq,Lines.extra⟩
    | close => exact ⟨_,_,eq,Lines.close⟩
    | followL a => exact ⟨_,_,eq,Lines.followL a⟩
    | followR b => exact ⟨_,_,eq,Lines.followR b⟩
    | data k yes => exact ⟨_,_,eq,Lines.data k yes⟩
  exact if_congr ⟨tr i j,tr j i⟩ rfl rfl

theorem inputOutside (p : Pack S s t u k) (st : s≠t) (su : s≠u) (tu : t≠u)
    (x y : Address p→Bool) (j : Address p) (e : E n) (h : e∉S) :
    input p st su tu x j e=input p st su tu y j e := by
  classical
  unfold input draw
  have tr (x y : Address p→Bool) :
      (∃ a b,e.val=(place p a,place p b) ∧ Lines (rowAt p) (colAt p) j x a b) →
       ∃ a b,e.val=(place p a,place p b) ∧ Lines (rowAt p) (colAt p) j y a b := by
    rintro ⟨a,b,eq,l⟩
    cases l with
    | data k yes => exact (h (addrRed p k e eq)).elim
    | selectL => exact ⟨_,_,eq,Lines.selectL⟩
    | selectR => exact ⟨_,_,eq,Lines.selectR⟩
    | start => exact ⟨_,_,eq,Lines.start⟩
    | extra => exact ⟨_,_,eq,Lines.extra⟩
    | close => exact ⟨_,_,eq,Lines.close⟩
    | followL a => exact ⟨_,_,eq,Lines.followL a⟩
    | followR b => exact ⟨_,_,eq,Lines.followR b⟩
  exact if_congr ⟨tr x y,tr y x⟩ rfl rfl

theorem inputDag (p : Pack S s t u k) (st : s≠t) (su : s≠u) (tu : t≠u)
    (x : Address p→Bool) (j : Address p) :
    ∃ l : Fin n→Fin 8,∀ a b,Edges (input p st su tu x j) a b→l a<l b :=
  drawLayer ⟨place p,placeInj p st su tu⟩ (Lines _ _ j x) level (fun _ _ h=>levels h)

theorem inputValue (p : Pack S s t u k) (st : s≠t) (su : s≠u) (tu : t≠u)
    (x : Address p→Bool) (j : Address p) :
    (Relation.ReflTransGen (Edges (input p st su tu x j)) s t ∧
    Relation.ReflTransGen (Edges (input p st su tu x j)) s u) ↔ x j=true := by
  let e : Pos ↥p.A ↥p.B↪Fin n := ⟨place p,placeInj p st su tu⟩
  let R := Lines (rowAt p) (colAt p) j x
  have ne (a b) (h : R a b) : a≠b := fun eq=>lt_irrefl _ (eq ▸ levels h)
  exact (and_congr (pathDraw e R ne .start .terminal) (pathDraw e R ne .start .extra)).trans
    (linesValue _ _ j x (addrInj p))

end Drawing

section Combine

theorem forceSeed {A : Type} [Fintype A] [DecidableEq A] {D seeds : Nat} (sp : 0<seeds)
    (guess : Fin seeds→(A→Bool)→A→Bool)
    (good : ∀ (x : A→Bool) (i : A),(D+2)*seeds ≤
      2*D*((Finset.univ : Finset (Fin seeds)).filter (fun z=>guess z x i=x i)).card) :
    ∃ z : Fin seeds,(D+2)*Fintype.card (A→Bool)*Fintype.card A ≤
      2*D*(∑ x : A→Bool,hits x (guess z x)) := by
  classical
  let score (z : Fin seeds) := ∑ x : A→Bool,hits x (guess z x)
  let X := (Finset.univ : Finset (A→Bool))
  let I := (Finset.univ : Finset A)
  let Z := (Finset.univ : Finset (Fin seeds))
  let f (z : Fin seeds) (x : A→Bool) (i : A) : Nat := if x i=guess z x i then 1 else 0
  have one (x : A→Bool) (i : A) : (D+2)*seeds ≤ 2*D*(∑ z∈Z,f z x i) := by
    unfold f
    rw [Finset.sum_boole]
    have eq : Z.filter (fun z=>x i=guess z x i)=Z.filter (fun z=>guess z x i=x i) := by
      ext z; simp only [Finset.mem_filter]; exact and_congr_right (fun _=>eq_comm)
    have w := good x i
    rwa [eq]
  have all := Finset.sum_le_sum (s:=X) (fun x _=>Finset.sum_le_sum (s:=I) (fun i _=>one x i))
  have reorder : (∑ x∈X,∑ i∈I,∑ z∈Z,f z x i)=∑ z∈Z,score z := by
    simp_rw [Finset.sum_comm (s:=I) (t:=Z)]
    rw [Finset.sum_comm (s:=X) (t:=Z)]
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro x _
    unfold f hits
    rw [Finset.sum_boole]
    rfl
  simp only [← Finset.mul_sum] at all
  rw [reorder] at all
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,X,I,Finset.card_univ] at all
  obtain ⟨z,_,hz⟩ := Finset.exists_max_image Z score ⟨⟨0,sp⟩,Finset.mem_univ _⟩
  have h : (∑ z∈Z,score z)≤seeds*score z := by
    apply (Finset.sum_le_sum hz).trans_eq
    simp only [Z,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  refine ⟨z,Nat.le_of_mul_le_mul_left ?_ sp⟩
  have res := all.trans (Nat.mul_le_mul_left (2*D) h)
  convert res using 1 <;> ring

def Actual {n : Nat} (s t u : Fin n) (x : E n→Bool) : Prop :=
  Relation.ReflTransGen (Edges x) s t ∧ Relation.ReflTransGen (Edges x) s u

def DAG {n : Nat} (x : E n→Bool) : Prop :=
  ∃ level : Fin n→Fin 8, ∀ a b,Edges x a b→level a<level b

def Advantage {n d bits seeds : Nat} {T : Tree (E n) d} (M : Machine T bits seeds)
    (s t u : Fin n) (D : Nat) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ x : E n→Bool,DAG x →
    (D+2)*seeds≤2*D*((Finset.univ : Finset (Fin seeds)).filter
      (fun z=>M.answer z (M.run z x T.root)=decide (Actual s t u x))).card

theorem actualBit {n k : Nat} {S : Finset (E n)} {s t u : Fin n}
    (p : Pack S s t u k) (st : s≠t) (su : s≠u) (tu : t≠u)
    (w : Address p→Bool) (j : Address p) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    decide (Actual s t u (input p st su tu w j))=w j := by
  classical
  have h := inputValue p st su tu w j
  cases e : w j
  · apply decide_eq_false
    intro yes
    have y := h.mp yes
    rw [e] at y
    contradiction
  · exact decide_eq_true ((h.mpr e))

set_option maxHeartbeats 600000 in
theorem machineBound {n d bits seeds : Nat} {T : Tree (E n) d} (M : Machine T bits seeds)
    (nn : 131≤n) (D : Nat) (D2 : 2≤D) (sp : 0<seeds)
    {s t u : Fin n} (st : s≠t) (su : s≠u) (tu : t≠u) (ok : Advantage M s t u D) :
    ((n-3)/128)^2≤3*D^2*bits := by
  classical
  let k := (n-3)/128
  have kp : 0<k := by dsimp [k]; omega
  have kn : 128*k+3≤n := by dsimp [k]; omega
  have e2 : 2≤Fintype.card (E n) := by
    rw [edgeCount]
    have a : 2≤n-1 := by omega
    exact a.trans (by nlinarith [Nat.mul_le_mul_right (n-1) (show 1≤n by omega)])
  obtain ⟨c,red,blue⟩ := balanced T e2
  let S := leaves T c
  rw [edgeCount] at red blue
  obtain ⟨p⟩ := mkPack nn kp kn (S:=S) red blue s t u
  let A := Address p
  have qsize : 2*k*k≤3*Fintype.card A := by simpa only [A,Fintype.card_coe] using p.dense
  have nz : 0<Fintype.card A := by nlinarith [Nat.mul_pos kp kp]
  let i₀ : A := Classical.choice (Fintype.card_pos_iff.mp nz)
  let frame (x : A→Bool) (i : A) := input p st su tu x i
  let encode (z : Fin seeds) (x : A→Bool) := M.run z (frame x i₀) c
  let repr (z : Fin seeds) (v : Fin (2^bits)) : A→Bool :=
    if h : ∃ x : A→Bool,encode z x=v then Classical.choose h else fun _=>false
  let decode (z : Fin seeds) (v : Fin (2^bits)) (i : A) := M.answer z (M.run z (frame (repr z v) i) T.root)
  have same (z : Fin seeds) (x : A→Bool) (i : A) :
      decode z (encode z x) i=M.answer z (M.run z (frame x i) T.root) := by
    let w := repr z (encode z x)
    have h : ∃ w : A→Bool,encode z w=encode z x := ⟨x,rfl⟩
    have eq : encode z w=encode z x := by
      change encode z (if h' : ∃ w : A→Bool,encode z w=encode z x then Classical.choose h' else fun _=>false)=_
      rw [dif_pos h]
      exact Classical.choose_spec h
    have inside (y : A→Bool) : M.run z (frame y i) c=encode z y :=
      insideRun M z (frame y i) (frame y i₀) c (fun e he=>inputInside p st su tu y i i₀ e he)
    have cut : M.run z (frame w i) c=M.run z (frame x i) c :=
      (inside w).trans (eq.trans (inside x).symm)
    have out := outsideRun M z (frame w i) (frame x i) c
      (fun e he=>inputOutside p st su tu w x i e he) cut T.root
      (fun h=>le_antisymm (upLe T h) (upLe T (rootUp T c)))
    exact congrArg (M.answer z) out
  have correct (x : A→Bool) (i : A) : (D+2)*seeds ≤ 2*D*
      ((Finset.univ : Finset (Fin seeds)).filter (fun z=>decode z (encode z x) i=x i)).card := by
    have h := ok (frame x i) (inputDag p st su tu x i)
    have e : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
        (Finset.univ : Finset (Fin seeds)).filter
          (fun z=>M.answer z (M.run z (frame x i) T.root)=decide (Actual s t u (frame x i)))) =
        Finset.univ.filter (fun z=>decode z (encode z x) i=x i) := by
      ext z
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,same]
      rw [actualBit p st su tu]
    rwa [e] at h
  obtain ⟨z,hz⟩ := forceSeed sp (fun z x i=>decode z (encode z x) i) correct
  have gold := indexLower D2 (encode z) (decode z) hz
  have h := Nat.mul_le_mul_left 3 gold
  change k^2≤3*D^2*bits
  nlinarith

end Combine

end PEqualNP.Outside.L_lib_3263_aux

open PEqualNP.Outside.L_lib_3263_aux in
theorem PEqualNP.Outside.L_lib_3263 :
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ (n D : Nat), 131 ≤ n → 2 ≤ D →
    let V := Fin n
    let E := {e : V × V // e.1 ≠ e.2}
    let k := (n-3)/128
    ∀ s t u : V, s ≠ t → s ≠ u → t ≠ u →
      ∀ (d : Nat) (root : Fin d) (leaf : Fin d → Option E) (l r : Fin d → Fin d),
        (∀ a, leaf a = none → l a < a ∧ r a < a ∧ l a ≠ r a) →
        (∀ a, ((Finset.univ : Finset (Fin d)).filter (fun b =>
          leaf b = none ∧ (l b = a ∨ r b = a))).card = (if a = root then 0 else 1)) →
        (∀ e : E, ∃! a, leaf a = some e) →
        ∀ (bits seeds : Nat), 0 < seeds →
          let W := Fin (2^bits)
          ∀ (read : Fin seeds → Fin d → Bool → W) (join : Fin seeds → Fin d → W → W → W)
            (answer : Fin seeds → W → Bool) (run : Fin seeds → (E → Bool) → Fin d → W),
            (∀ z x a e, leaf a = some e → run z x a = read z a (x e)) →
            (∀ z x a, leaf a = none → run z x a = join z a (run z x (l a)) (run z x (r a))) →
            (∀ x : E → Bool,
              let edge := fun a b : V => ∃ e : E, e.val = (a,b) ∧ x e = false
              (∃ level : V → Fin 8, ∀ a b, edge a b → level a < level b) →
                let actual := Relation.ReflTransGen edge s t ∧ Relation.ReflTransGen edge s u
                (D+2)*seeds ≤ 2*D*((Finset.univ : Finset (Fin seeds)).filter
                  (fun z => answer z (run z x root) = decide actual)).card) →
            k^2 ≤ 3*D^2*bits := by
  intro n D nn D2 V E₀ k s t u st su tu d root leaf l r order parent frame b seeds sp
    W rd jn ans run rdOK jnOK ok
  let T : Tree (E n) d := ⟨root,leaf,l,r,order,by
    intro a
    refine Eq.trans ?_ ((parent a).trans ?_)
    · apply congrArg Finset.card
      ext v
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    · by_cases ha : a=root <;> simp only [ha,ite_true,ite_false],frame⟩
  let M : Machine T b seeds := ⟨rd,jn,ans,run,rdOK,jnOK⟩
  exact machineBound M nn D D2 sp st su tu ok
