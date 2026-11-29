import PEqualNP.Defs

open scoped BigOperators

namespace PEqualNP.Outside.L_meta_69710_aux

section Dual

variable {A : Type}

def back [DecidableEq A] (i : A) : List A→Equiv.Perm A
  | [] => Equiv.refl A
  | j::l => (Equiv.swap i j).trans (back j l)

def ending (i : A) : List A→A
  | [] => i
  | j::l => ending j l

def gain (w : A→A→ℤ) (i : A) : List A→ℤ
  | [] => 0
  | j::l => w j i+gain w j l

theorem backFix [DecidableEq A] (i : A) (l : List A) (a : A) (h : a∉i::l) :
    back i l a=a := by
  induction l generalizing i with
  | nil => rfl
  | cons j l ih =>
    simp only [List.mem_cons,not_or] at h
    change back j l (Equiv.swap i j a)=a
    rw [Equiv.swap_apply_of_ne_of_ne h.1 h.2.1]
    exact ih j (by simp [h])

theorem backStart [DecidableEq A] (i : A) (l : List A) : back i l i=ending i l := by
  induction l generalizing i with
  | nil => rfl
  | cons j l ih =>
    change back j l (Equiv.swap i j i)=ending j l
    rw [Equiv.swap_apply_left,ih]

theorem backDelta [DecidableEq A] [Fintype A] (w : A→A→ℤ)
    (zero : ∀ i,w i i=0) (i j : A) (l : List A) (ne : i≠j) (ni : i∉j::l) :
    (∑ a,w a (back i (j::l) a))-(∑ a,w a (back j l a)) =
      w i (ending j l)+w j i-w j (ending j l) := by
  classical
  rw [← Finset.sum_sub_distrib]
  have val (a : A) : w a (back i (j::l) a)-w a (back j l a) =
      (if a=i then w i (ending j l) else 0)+(if a=j then w j i-w j (ending j l) else 0) := by
    change w a (back j l (Equiv.swap i j a))-w a (back j l a)=_
    by_cases h : a=i
    · subst a
      rw [Equiv.swap_apply_left,backStart,backFix j l i ni,zero,if_pos rfl,if_neg ne,add_zero,sub_zero]
    · by_cases s : a=j
      · subst a
        rw [Equiv.swap_apply_right,backFix j l i ni,backStart,if_neg ne.symm,if_pos rfl,zero_add]
      · rw [Equiv.swap_apply_of_ne_of_ne h s,if_neg h,if_neg s,zero_add,sub_self]
  simp_rw [val]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.sum_ite_eq']
  simp [sub_eq_add_neg,add_assoc]

theorem backGain [DecidableEq A] [Fintype A] (w : A→A→ℤ)
    (zero : ∀ i,w i i=0) (i : A) (l : List A) (nd : (i::l).Nodup) :
    (∑ a,w a (back i l a)) = w i (ending i l)+gain w i l := by
  induction l generalizing i with
  | nil => simp [back,ending,gain,zero]
  | cons j l ih =>
    have ni := (List.nodup_cons.mp nd).1
    have ne : i≠j := fun e=>ni (e.symm ▸ List.mem_cons_self)
    have d := backDelta w zero i j l ne ni
    rw [ih j (List.nodup_cons.mp nd).2] at d
    change _ = w i (ending j l)+(w j i+gain w j l)
    linarith

theorem gainSplit (w : A→A→ℤ) (i j : A) (l r : List A) :
    gain w i (l++j::r)=gain w i (l++[j])+gain w j r := by
  induction l generalizing i with
  | nil => simp [gain]
  | cons a l ih =>
    simp only [List.cons_append,gain,ih,add_assoc]

theorem endSplit (i j : A) (l : List A) : ending i (l++[j])=j := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih => exact ih a

theorem gainBound (w : A→A→ℤ) {M : ℤ} (h : ∀ i j,w i j≤M) (i : A) (l : List A) :
    gain w i l ≤ (l.length:ℤ)*M := by
  induction l generalizing i with
  | nil => simp [gain]
  | cons j l ih =>
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,gain]
    exact (add_le_add (h j i) (ih j)).trans_eq (add_comm _ _)

theorem listSplit (j : A) (l : List A) (h : j∈l) : ∃ p r,l=p++j::r := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with e|e
    · subst a
      exact ⟨[],l,rfl⟩
    · obtain ⟨p,r,eq⟩ := ih e
      exact ⟨a::p,r,congrArg (List.cons a) eq⟩

theorem potentials [DecidableEq A] [Fintype A] (w : A→A→ℤ)
    (zero : ∀ i,w i i=0) (bound : ∃ M : ℤ,0≤M ∧ ∀ i j,w i j≤M)
    (nocycle : ∀ g : Equiv.Perm A,∑ i,w i (g i)≤0) :
    ∃ c : A→ℤ, ∀ i j,c i+w i j≤c j := by
  classical
  obtain ⟨M,mp,mb⟩ := bound
  let Valid (i : A) (z : ℤ) := ∃ l : List A, (i::l).Nodup ∧ z=gain w i l
  have max (i : A) : ∃ c : ℤ, Valid i c ∧ ∀ z,Valid i z → z≤c := by
    apply Int.exists_greatest_of_bdd
    · refine ⟨(Fintype.card A:ℤ)*M,?_⟩
      rintro z ⟨l,hl,rfl⟩
      have h : l.length ≤ Fintype.card A := by have v := hl.length_le_card; simp at v; omega
      exact (gainBound w mb i l).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) mp)
    · exact ⟨0,[],by simp,rfl⟩
  choose c valid best using max
  refine ⟨c,fun i j=>?_⟩
  obtain ⟨l,nd,eq⟩ := valid i
  by_cases ne : i=j
  · subst j; simp [zero]
  by_cases mem : j∈l
  · obtain ⟨l₁,l₂,hl⟩ := listSplit j l mem
    have eq1 : (i::(l₁++[j])).Nodup := by
      apply List.Nodup.sublist _ nd
      rw [hl]
      simpa only [List.cons_append,List.append_assoc,List.singleton_append,List.nil_append] using
        (List.sublist_append_left (i::(l₁++[j])) l₂)
    have eq2 : (j::l₂).Nodup := by
      apply List.Nodup.sublist _ nd
      rw [hl,← List.cons_append]
      exact List.sublist_append_right (i::l₁) _
    have cy := nocycle (back i (l₁++[j]))
    rw [backGain w zero _ _ eq1,endSplit] at cy
    have bst := best j (gain w j l₂) ⟨l₂,eq2,rfl⟩
    rw [eq,hl,gainSplit]
    linarith
  · have neq : j≠i := fun h=>ne h.symm
    have jnd : (j::i::l).Nodup := List.nodup_cons.mpr ⟨by simp [neq,mem],nd⟩
    have b := best j (gain w j (i::l)) ⟨i::l,jnd,rfl⟩
    rw [gain,← eq] at b
    simpa only [add_comm] using b

def total {A : Type} [Fintype A] (M : A→A→Nat) (g : Equiv.Perm A) : Nat := ∑ i,M i (g i)

theorem dual {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (M : A→A→Nat) (D : Nat)
    (h : ∀ g : Equiv.Perm A,total M g≤D) :
    ∃ r c : A→Nat,(∀ i j,M i j≤r i+c j) ∧ (∑ i,r i)+(∑ j,c j)≤D ∧ ∃ j,c j=0 := by
  classical
  obtain ⟨g,_,opt⟩ := Finset.exists_max_image (Finset.univ : Finset (Equiv.Perm A)) (total M) Finset.univ_nonempty
  let B (i j : A) := M i (g j)
  let w (i j : A) : ℤ := (B i j:ℤ)-B i i
  have wz (i : A) : w i i=0 := sub_self _
  have cap : ∃ L : ℤ,0≤L ∧ ∀ i j,w i j≤L := by
    let L : Nat := ∑ a : A,∑ b : A,B a b
    refine ⟨L,by positivity,?_⟩
    intro i j
    have l : B i j≤L :=
      (Finset.single_le_sum (f:=B i) (fun b _=>Nat.zero_le _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f:=fun a=>∑ b,B a b) (fun a _=>Nat.zero_le _) (Finset.mem_univ i))
    have l' : (B i j:ℤ)≤L := by exact_mod_cast l
    have n : (0:ℤ)≤B i i := by positivity
    dsimp only [w]
    omega
  have nc (σ : Equiv.Perm A) : ∑ i,w i (σ i)≤0 := by
    have o := opt (σ.trans g) (Finset.mem_univ _)
    change (∑ i,B i (σ i))≤∑ i,B i i at o
    unfold w
    rw [Finset.sum_sub_distrib]
    exact sub_nonpos.mpr (by exact_mod_cast o)
  obtain ⟨p,hp⟩ := potentials w wz cap nc
  obtain ⟨a,_,low⟩ := Finset.exists_min_image (Finset.univ : Finset A) p Finset.univ_nonempty
  let c₀ (j : A) : ℤ := p j-p a
  have cp (j : A) : 0≤c₀ j := sub_nonneg.mpr (low j (Finset.mem_univ j))
  let r₀ (i : A) : ℤ := (B i i:ℤ)-c₀ i
  have b (i j : A) : (B i j:ℤ)≤r₀ i+c₀ j := by
    have e := hp i j
    dsimp [w,c₀,r₀] at e ⊢
    omega
  have rp (i : A) : 0≤r₀ i := by
    have z := b i a
    have nz : 0≤(B i a:ℤ) := by positivity
    have eq : c₀ a=0 := sub_self _
    rw [eq,add_zero] at z
    exact nz.trans z
  let c (j : A) := (c₀ (g.symm j)).toNat
  let r (i : A) := (r₀ i).toNat
  have rc : (∑ i,r i)+(∑ j,(c₀ j).toNat)= total M g := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have m : (r₀ i : ℤ)+c₀ i=(B i i:ℤ) := sub_add_cancel _ _
    have e : ((r i:Nat):ℤ)+(Int.toNat (c₀ i):ℤ)=(B i i:ℤ) := by
      dsimp only [r]
      rw [Int.toNat_of_nonneg (rp i),Int.toNat_of_nonneg (cp i)]
      exact m
    exact_mod_cast e
  have cc : (∑ j,c j) = ∑ j,(c₀ j).toNat := Equiv.sum_comp g.symm (fun j=>(c₀ j).toNat)
  refine ⟨r,c,fun i j=>?_ ,by rw [cc,rc]; exact h g,⟨g a,?_⟩⟩
  · have z := b i (g.symm j)
    have e : (M i j:ℤ)≤(r i:ℤ)+(c j:ℤ) := by
      dsimp only [B] at z
      rw [g.apply_symm_apply] at z
      dsimp only [r,c]
      rw [Int.toNat_of_nonneg (rp i),Int.toNat_of_nonneg (cp _)]
      exact z
    exact_mod_cast e
  · simp [c,c₀]

end Dual

abbrev Word (n q : Nat) := Fin n→Fin q

def freq {n q : Nat} (x : Word n q) (i : Fin q) : Nat :=
  (Finset.univ.filter (fun t=>x t=i)).card

def table {n q : Nat} (x z : Word n q) (i j : Fin q) : Nat :=
  (Finset.univ.filter (fun t=>x t=i ∧ z t=j)).card

def agree {n q : Nat} (x z : Word n q) (g : Equiv.Perm (Fin q)) : Nat :=
  (Finset.univ.filter (fun t=>x t=g (z t))).card

theorem fiberSum {A B : Type} [Fintype B] [DecidableEq B] (s : Finset A) (f : A→B) :
    (∑ j : B,(s.filter (fun t=>f t=j)).card)=s.card := by
  simpa only [Finset.mem_univ,Finset.filter_true] using
    (Finset.sum_card_fiberwise_eq_card_filter s Finset.univ f)

theorem rowSum {n q : Nat} (x z : Word n q) (i : Fin q) :
    (∑ j,table x z i j)=freq x i := by
  unfold table freq
  simp only [← Finset.filter_filter]
  exact fiberSum _ z

theorem colSum {n q : Nat} (x z : Word n q) (j : Fin q) :
    (∑ i,table x z i j)=freq z j := by
  have e (i : Fin q) : table x z i j=
      ((Finset.univ.filter (fun t=>z t=j)).filter (fun t=>x t=i)).card := by
    unfold table
    apply congrArg Finset.card
    ext t
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,and_comm]
  simp_rw [e]
  exact fiberSum _ x

theorem allRows {n q : Nat} (x : Word n q) : (∑ i,freq x i)=n := by
  simpa only [freq,Finset.card_univ,Fintype.card_fin] using fiberSum Finset.univ x

theorem rowMass {n q : Nat} (x : Word n q) (s : Finset (Fin q)) :
    (∑ i∈s,freq x i) = (Finset.univ.filter (fun t=>x t∈s)).card := by
  exact Finset.sum_card_fiberwise_eq_card_filter _ _ _

theorem sumMatches {n q : Nat} (x z : Word n q) (g : Equiv.Perm (Fin q)) :
    agree x z g = ∑ j,table x z (g j) j := by
  unfold agree
  rw [← fiberSum _ z]
  apply Finset.sum_congr rfl
  intro j _
  unfold table
  apply congrArg Finset.card
  ext t
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨a.trans (congrArg g b),b⟩
  · rintro ⟨a,b⟩
    exact ⟨a.trans (congrArg g b).symm,b⟩

theorem totalMatches {n q : Nat} (x z : Word n q) (g : Equiv.Perm (Fin q)) :
    total (table x z) g=agree x z g.symm := by
  rw [sumMatches,← Equiv.sum_comp g (fun j=>table x z (g.symm j) j)]
  simp [total]

def posRows {q : Nat} (u : Fin q→Nat) : Finset (Fin q) :=
  Finset.univ.filter (fun i=>0<u i)

def Cert {n q : Nat} (x : Word n q) (D : Nat) : Prop :=
  ∃ (v : Nat) (u : Fin q→Nat), v<q ∧ v+(∑ i,u i)≤D ∧
    (∀ i,freq x i≤q*u i+v) ∧ q-v≤∑ i∈posRows u,freq x i

def Accept {n q : Nat} (x : Word n q) (D : Nat) : Prop :=
  ∃ z : Word n q, Function.Surjective z ∧ ∀ g : Equiv.Perm (Fin q),agree x z g≤D

theorem zeroColsBound {n q : Nat} {x z : Word n q} (zs : Function.Surjective z)
    {r c : Fin q→Nat} (bound : ∀ i j,table x z i j≤r i+c j) :
    q-(∑ j,c j)≤∑ i∈posRows r,freq x i := by
  classical
  let Z := Finset.univ.filter (fun j=>c j=0)
  let P := Finset.univ.filter (fun j=>¬c j=0)
  have count : Z.card+P.card=q := by
    simpa only [Z,P,Finset.card_univ,Fintype.card_fin] using
      (Finset.card_filter_add_card_filter_not (s:=(Finset.univ : Finset (Fin q))) (p:=fun j=>c j=0))
  have pos : P.card≤∑ j,c j := by
    rw [Finset.card_eq_sum_ones]
    refine (Finset.sum_le_sum (s:=P) (f:=fun _=>1) (g:=c) fun j hj=>?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>Nat.zero_le _))
    exact Nat.pos_of_ne_zero (Finset.mem_filter.mp hj).2
  have point (j : Fin q) (hj : j∈Z) : 1≤∑ i∈posRows r,table x z i j := by
    have zc := (Finset.mem_filter.mp hj).2
    have eq : ∑ i∈posRows r,table x z i j = ∑ i,table x z i j := by
      apply Finset.sum_filter_of_ne
      intro i _ ne
      have h := bound i j
      rw [zc,add_zero] at h
      exact lt_of_lt_of_le (Nat.pos_of_ne_zero ne) h
    rw [eq,colSum]
    obtain ⟨k,hk⟩ := zs j
    apply Finset.card_pos.mpr
    exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩
  calc
    q-(∑ j,c j) ≤ Z.card := by omega
    _ = ∑ _j∈Z,1 := Finset.card_eq_sum_ones _
    _ ≤ ∑ j∈Z,∑ i∈posRows r,table x z i j := Finset.sum_le_sum point
    _ ≤ ∑ j : Fin q,∑ i∈posRows r,table x z i j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>Nat.zero_le _)
    _ = _ := by rw [Finset.sum_comm]; simp only [rowSum]

theorem capToCert {n q : Nat} (qn : q≤n) (qp : 0<q) {x z : Word n q}
    (zs : Function.Surjective z) {r c : Fin q→Nat} {D : Nat}
    (bound : ∀ i j,table x z i j≤r i+c j) (budget : (∑ i,r i)+(∑ j,c j)≤D) :
    Cert x D := by
  classical
  let s := ∑ j,c j
  let t := s/q
  let v := s % q
  let u (i : Fin q) := r i+t
  have e : q*t+v=s := Nat.div_add_mod _ _
  refine ⟨v,u,Nat.mod_lt _ qp,?_ ,fun i=>?_ ,?_⟩
  · unfold u
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have h : (∑ i,r i)+s≤D := budget
    change v+((∑ i,r i)+q*t)≤D
    omega
  · rw [← rowSum x z i]
    calc
      _ ≤ ∑ j,(r i+c j) := Finset.sum_le_sum (fun j _=>bound i j)
      _ = q*u i+v := by
        rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        change q*r i+s=q*(r i+t)+v
        rw [Nat.mul_add]
        omega
  · by_cases ht : t=0
    · have h : v=s := by rw [ht,mul_zero,zero_add] at e; exact e
      have u' : u=r := by funext i; simp [u,ht]
      rw [h,u']
      exact zeroColsBound zs bound
    · have p : posRows u=Finset.univ := by
        ext i
        have h : 0<u i := Nat.add_pos_right _ (Nat.pos_of_ne_zero ht)
        simp [posRows,h]
      rw [p,allRows]
      omega

theorem acceptCert {n q : Nat} (qn : q≤n) (qp : 0<q) {x : Word n q} {D : Nat} (h : Accept x D) :
    Cert x D := by
  obtain ⟨z,zs,g⟩ := h
  letI : Nonempty (Fin q) := ⟨⟨0,qp⟩⟩
  obtain ⟨r,c,b,bd,_⟩ := dual (table x z) D (fun σ=>by rw [totalMatches]; exact g σ.symm)
  exact capToCert qn qp zs b bd

theorem finiteEmb {A B : Type} [Finite A] [Finite B] (h : Nat.card A≤Nat.card B) :
    Nonempty (A↪B) := by
  letI : Fintype A := Fintype.ofFinite A
  letI : Fintype B := Fintype.ofFinite B
  apply Function.Embedding.nonempty_of_card_le
  simpa only [Nat.card_eq_fintype_card] using h

theorem extendEmb {A B : Type} [Finite A] [Finite B] (S : A→Prop)
    (f : Subtype S↪B) (h : Nat.card A≤Nat.card B) :
    ∃ F : A↪B, ∀ a : Subtype S,F a.val=f a := by
  classical
  let R (b : B) : Prop := b ∈ Set.range f
  have sz : Nat.card (Subtype R)=Nat.card (Subtype S) :=
    (Nat.card_congr (Equiv.ofInjective f f.injective)).symm
  have s : Nat.card (Subtype S)+Nat.card {a // ¬S a}=Nat.card A := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl S)
  have r : Nat.card (Subtype R)+Nat.card {b // ¬R b}=Nat.card B := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl R)
  obtain ⟨g⟩ := finiteEmb (A:={a // ¬S a}) (B:={b // ¬R b}) (by omega)
  let F (a : A) : B := if hs : S a then f ⟨a,hs⟩ else (g ⟨a,hs⟩).val
  have inj : Function.Injective F := by
    intro a b eq
    by_cases ha : S a <;> by_cases hb : S b
    · have e : f ⟨a,ha⟩=f ⟨b,hb⟩ := by simpa [F,ha,hb] using eq
      exact congrArg Subtype.val (f.injective e)
    · have e : f ⟨a,ha⟩=(g ⟨b,hb⟩).val := by simpa [F,ha,hb] using eq
      exact ((g ⟨b,hb⟩).property ⟨⟨a,ha⟩,e⟩).elim
    · have e : f ⟨b,hb⟩=(g ⟨a,ha⟩).val := by simpa [F,ha,hb] using eq.symm
      exact ((g ⟨a,ha⟩).property ⟨⟨b,hb⟩,e⟩).elim
    · have e : (g ⟨a,ha⟩).val=(g ⟨b,hb⟩).val := by simpa [F,ha,hb] using eq
      exact congrArg Subtype.val (g.injective (Subtype.ext e))
  exact ⟨⟨F,inj⟩,fun a=>by simp [F,a.property]⟩

theorem filterNatCard {A : Type} [Fintype A] (P : A→Prop) [DecidablePred P] :
    Nat.card (Subtype P)=(Finset.univ.filter P).card := by
  letI : Fintype (Subtype P) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]

def fee {q : Nat} (v : Nat) (j : Fin q) : Nat := if j.val<v then 1 else 0

theorem feeSum {q v : Nat} (h : v≤q) : (∑ j : Fin q,fee v j)=v := by
  unfold fee
  rw [Finset.sum_boole,Fin.card_filter_val_lt,min_eq_right h]
  rfl

theorem budgetSum {q v : Nat} (h : v≤q) (a : Nat) :
    (∑ j : Fin q,(a+fee v j))=q*a+v := by
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,feeSum h]
  rfl

theorem unpricedCard {q v : Nat} (h : v≤q) :
    Nat.card {j : Fin q // ¬j.val<v}=q-v := by
  classical
  rw [filterNatCard]
  have e := Finset.card_filter_add_card_filter_not
    (s:=(Finset.univ : Finset (Fin q))) (p:=fun j=>j.val<v)
  rw [Fin.card_filter_val_lt,min_eq_right h,Finset.card_univ,Fintype.card_fin] at e
  omega

theorem anchors {n q v : Nat} (qn : q≤n) (vq : v<q) (x : Word n q) (u : Fin q→Nat)
    (enough : q-v≤∑ i∈posRows u,freq x i) :
    ∃ f : Fin q↪Fin n, ∀ j,0<u (x (f j))+fee v j := by
  classical
  have b : Nat.card {j : Fin q // ¬j.val<v} ≤ Nat.card {t : Fin n // 0<u (x t)} := by
    rw [unpricedCard vq.le,filterNatCard,rowMass x (posRows u)] at *
    have e : (Finset.univ.filter (fun t : Fin n=>x t∈posRows u)) =
        Finset.univ.filter (fun t : Fin n=>0<u (x t)) := by ext t; simp [posRows]
    rwa [e] at enough
  obtain ⟨f⟩ := finiteEmb b
  let g : {j : Fin q // ¬j.val<v}↪Fin n := f.trans (Function.Embedding.subtype _)
  obtain ⟨r,rr⟩ := extendEmb _ g (by simpa only [Nat.card_fin] using qn)
  refine ⟨r,fun j=>?_⟩
  by_cases hj : j.val<v
  · simp [fee,hj]
  · have eq : r j=(f ⟨j,hj⟩).val := rr ⟨j,hj⟩
    rw [eq]
    exact ((f ⟨j,hj⟩).property).trans_le (Nat.le_add_right _ _)

abbrev Row {n q : Nat} (x : Word n q) (i : Fin q) := {t : Fin n // x t=i}
abbrev Slots {q : Nat} (u : Fin q→Nat) (v : Nat) (i : Fin q) :=
  Σ j : Fin q, Fin (u i+fee v j)

theorem slotsCard {q v : Nat} (u : Fin q→Nat) (i : Fin q) (h : v≤q) :
    Nat.card (Slots u v i)=q*u i+v := by
  rw [Nat.card_sigma]
  simp only [Nat.card_fin]
  exact budgetSum h _

theorem slotSingle {q v : Nat} (u : Fin q→Nat) (i j : Fin q) :
    Nat.card {p : Slots u v i // p.1=j}=u i+fee v j := by
  let e : {p : Slots u v i // p.1=j} ≃ Fin (u i+fee v j) :=
    { toFun := fun p=> p.property ▸ p.val.2
      invFun := fun k=>⟨⟨j,k⟩,rfl⟩
      left_inv := by rintro ⟨⟨a,k⟩,eq⟩; cases eq; rfl
      right_inv := fun _=>rfl }
  rw [Nat.card_congr e,Nat.card_fin]

theorem rowFill {n q v : Nat} (x : Word n q) (u : Fin q→Nat) (vq : v≤q)
    (cap : ∀ i,freq x i≤q*u i+v)
    (a : Fin q↪Fin n) (aa : ∀ j,0<u (x (a j))+fee v j) (i : Fin q) :
    ∃ E : Row x i↪Slots u v i,
      ∀ j (h : x (a j)=i),(E ⟨a j,h⟩).1=j := by
  classical
  let P (p : Row x i) : Prop := ∃ j,a j=p.val
  let pick (p : Subtype P) : Fin q := p.property.choose
  have hp (p : Subtype P) : a (pick p)=p.val.val := p.property.choose_spec
  let f (p : Subtype P) : Slots u v i :=
    ⟨pick p,⟨0,by have b:=aa (pick p); rw [hp p,p.val.property] at b; exact b⟩⟩
  have inj : Function.Injective f := by
    intro p r eq
    have e : pick p=pick r := congrArg Sigma.fst eq
    apply Subtype.ext
    apply Subtype.ext
    exact (hp p).symm.trans ((congrArg a e).trans (hp r))
  have b : Nat.card (Row x i)≤Nat.card (Slots u v i) := by
    rw [slotsCard _ _ vq]
    exact (filterNatCard (fun t : Fin n=>x t=i)).le.trans (cap i)
  obtain ⟨E,hE⟩ := extendEmb P ⟨f,inj⟩ b
  refine ⟨E,fun j h=>?_⟩
  let p : Subtype P := ⟨⟨a j,h⟩,⟨j,rfl⟩⟩
  have eq : (E p.val).1=pick p := congrArg Sigma.fst (hE p)
  exact eq.trans (a.injective (hp p))

theorem certAccept {n q : Nat} (qn : q≤n) {x : Word n q} {D : Nat} (cert : Cert x D) :
    Accept x D := by
  classical
  obtain ⟨v,u,vq,bu,cap,enough⟩ := cert
  obtain ⟨a,aa⟩ := anchors qn vq x u enough
  choose E hE using rowFill x u vq.le cap a aa
  let z (t : Fin n) : Fin q := (E (x t) ⟨t,rfl⟩).1
  have val (i : Fin q) (t : Row x i) : (E i t).1=z t.val := by
    obtain ⟨t,ht⟩ := t
    subst i
    rfl
  refine ⟨z,fun j=>⟨a j,hE (x (a j)) j rfl⟩,fun g=>?_⟩
  have b (i j : Fin q) : table x z i j≤u i+fee v j := by
    let f : {t : Fin n // x t=i ∧ z t=j}↪{s : Slots u v i // s.1=j} :=
      ⟨fun t=>⟨E i ⟨t.val,t.property.1⟩,(val i ⟨t.val,t.property.1⟩).trans t.property.2⟩,
       fun t r h=>Subtype.ext (congrArg (fun p : Row x i=>p.val) ((E i).injective (congrArg Subtype.val h)))⟩
    have h : Nat.card {t : Fin n // x t=i ∧ z t=j}≤Nat.card {s : Slots u v i // s.1=j} := by
      simp only [Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_embedding f
    exact ((filterNatCard (fun t : Fin n=>x t=i ∧ z t=j)).ge.trans h).trans_eq (slotSingle u i j)
  rw [sumMatches]
  calc
    _ ≤ ∑ j,(u (g j)+fee v j) := Finset.sum_le_sum (fun j _=>b _ _)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,Equiv.sum_comp g u,feeSum vq.le,add_comm]
      exact bu

theorem main {n q : Nat} (q2 : 2≤q) (qn : q≤n) (x : Word n q) (D : Nat) :
    Accept x D ↔ Cert x D :=
  ⟨acceptCert qn (by omega),certAccept qn⟩

end PEqualNP.Outside.L_meta_69710_aux

open PEqualNP.Outside.L_meta_69710_aux in
theorem PEqualNP.Outside.L_meta_69710 :
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ (n q : Nat), 2 ≤ q → q ≤ n →
    let W := Fin n → Fin q
    ∀ (x : W) (D : Nat),
      let a := fun i : Fin q => ((Finset.univ : Finset (Fin n)).filter (fun j => x j = i)).card
      (∃ z : W, Function.Surjective z ∧ ∀ g : Equiv.Perm (Fin q),
        ((Finset.univ : Finset (Fin n)).filter (fun j => x j = g (z j))).card ≤ D) ↔
      ∃ (v : Nat) (u : Fin q → Nat), v < q ∧ v + (Finset.univ : Finset (Fin q)).sum u ≤ D ∧
        (∀ i, a i ≤ q * u i + v) ∧
        q-v ≤ ((Finset.univ : Finset (Fin q)).filter (fun i => 0 < u i)).sum a := by
  intro n q q2 qn W x D a
  have f (i : Fin q) : a i=freq x i := by
    unfold a freq
    apply congrArg Finset.card
    ext t
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  have agreeEq (z : W) (g : Equiv.Perm (Fin q)) :
      letI : ∀ P : Prop, Decidable P := Classical.propDecidable
      ((Finset.univ : Finset (Fin n)).filter (fun j => x j = g (z j))).card = agree x z g := by
    unfold agree
    apply congrArg Finset.card
    ext t
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  have p (u : Fin q→Nat) :
      letI : ∀ P : Prop, Decidable P := Classical.propDecidable
      ((Finset.univ : Finset (Fin q)).filter (fun i=>0<u i))=posRows u := by
    unfold posRows
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  simp only [f,agreeEq,p]
  exact main q2 qn x D
