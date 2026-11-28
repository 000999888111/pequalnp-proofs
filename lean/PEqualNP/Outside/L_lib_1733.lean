import PEqualNP.Defs

/-!
The two permuted copies of a row bank are matched by composing the column
permutations through that bank. Following the matching from a discrepancy
finds an opposite discrepancy, with at most two graph steps per row.
Complements give the smaller of the row and missing-row bounds.

In reverse, use a shortest (hence simple) path. Two alternating sets of
adjacent transpositions on the odd path vertices give just the endpoints
as discrepancies; vertices outside the path pad the row bank.
-/

namespace PEqualNP.Outside.L_lib_1733.Helpers.Forward
open Function

abbrev Rows (n : ℕ) := Finset (Fin n)
abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)
def Good {n : ℕ} (E : Fin n→Fin n→Prop) (p : Perm n) :=
  ∀ i,p i=i ∨ E i (p i)
def image {n : ℕ} (U : Rows n) (p : Perm n) := U.image p
def Diff {n : ℕ} (A B : Rows n) := (A\B)∪(B\A)
def Walk {n : ℕ} (E : Fin n→Fin n→Prop) (k : ℕ) (x y : Fin n) :=
  ∃ d≤k,∃ w : ℕ→Fin n,w 0=x ∧ w d=y ∧ ∀ j<d,E (w j) (w (j+1))

theorem exit {n : ℕ} (A : Rows n) (p : Perm n) (x : Fin n)
    (ha : x∈A) (hb : x∉image A p) :
    ∃ t≤A.card,0<t ∧ (p^[t]) x∉A ∧ ∀ s<t,(p^[s]) x∈A := by
  classical
  let f : ℕ→Fin n := fun t=>(p^[t]) x
  have existsOutside : ∃ t≤A.card,f t∉A := by
    by_contra! all
    have inj : Set.InjOn f (↑(Finset.range (A.card+1)) : Set ℕ) := by
      intro i im j jm eq
      change i∈Finset.range (A.card+1) at im
      change j∈Finset.range (A.card+1) at jm
      have ij (i j : ℕ) (s : i<j) (jB : j≤A.card) (same : f i=f j) : False := by
        have h : j=i+(j-i) := by omega
        have R : (p^[i]) x=(p^[i]) (f (j-i)) := by
          change (p^[i]) x=(p^[j]) x at same
          rw [h] at same
          rw [Function.iterate_add_apply] at same
          exact same
        have h' := (p.injective.iterate i) R
        have P : f ((j-i)-1)∈A := all _ (by omega)
        apply hb
        refine Finset.mem_image.mpr ⟨f ((j-i)-1),P,?_⟩
        have es : j-i=((j-i)-1)+1 := by omega
        have st : f (j-i)=p (f ((j-i)-1)) := by
          rw [es]
          exact Function.iterate_succ_apply' _ _ _
        exact st.symm.trans h'.symm
      rcases lt_trichotomy i j with lt|rfl|gt
      · exact (ij i j lt (by simpa using jm) eq).elim
      · rfl
      · exact (ij j i gt (by simpa using im) eq.symm).elim
    have contained : (Finset.range (A.card+1)).image f⊆A := by
      intro z m
      obtain ⟨i,im,rfl⟩ := Finset.mem_image.mp m
      exact all i (by simpa using im)
    have zz := Finset.card_le_card contained
    rw [Finset.card_image_of_injOn inj,Finset.card_range] at zz
    omega
  obtain ⟨u,ub,uu⟩ := existsOutside
  have exists_any : ∃ t,f t∉A := ⟨u,uu⟩
  let t := Nat.find exists_any
  have min : t≤u := Nat.find_min' exists_any uu
  have bad : f t∉A := Nat.find_spec exists_any
  have pos : 0<t := by
    by_contra! h
    have tz : t=0 := by omega
    exact bad (by simpa [tz,f] using ha)
  exact ⟨t,min.trans ub,pos,bad,fun s sl=>by
    by_contra h
    exact (Nat.not_le_of_lt sl) (Nat.find_min' exists_any h)⟩

theorem compress {n : ℕ} (E : Fin n→Fin n→Prop) (w : ℕ→Fin n) :
    ∀ m, (∀ j<m,w j=w (j+1) ∨ E (w j) (w (j+1))) → Walk E m (w 0) (w m) := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨0,le_rfl,w,rfl,rfl,by simp⟩
  | succ m ih =>
    intro edge
    obtain ⟨d,dl,v,e0,e1,ev⟩ := ih (fun j jl=>edge j (by omega))
    rcases edge m (by omega) with same|run
    · exact ⟨d,by omega,v,e0,e1.trans same,ev⟩
    · let z : ℕ→Fin n := fun j=> if d<j then w (m+1) else v j
      refine ⟨d+1,by omega,z,?_,?_,?_⟩
      · simp [z,e0]
      · simp [z]
      · intro j jl
        by_cases h : j<d
        · have u : ¬d<j := by omega
          have q : ¬d<j+1 := by omega
          simpa [z,u,q] using ev j h
        · have r : j=d := by omega
          subst j
          simpa [z,e1] using run

theorem image_iff {n : ℕ} (U : Rows n) (p : Perm n) (x : Fin n) :
    x∈image U p ↔ p.symm x∈U := by
  classical
  constructor
  · intro h
    obtain ⟨i,im,e⟩ := Finset.mem_image.mp h
    rw [←e,Equiv.symm_apply_apply]
    exact im
  · intro h
    exact Finset.mem_image.mpr ⟨p.symm x,h,p.apply_symm_apply x⟩

theorem image_compl {n : ℕ} (U : Rows n) (p : Perm n) :
    image Uᶜ p=(image U p)ᶜ := by
  ext i
  simp only [image_iff,Finset.mem_compl]

theorem link {n : ℕ} (E : Fin n→Fin n→Prop) (sym : ∀ a b,E a b → E b a)
    (U : Rows n) (p q : Perm n) (pg : Good E p) (qg : Good E q)
    (x : Fin n) (xa : x∈image U p) (xb : x∉image U q) :
    ∃ y,y∈image U q ∧ y∉image U p ∧ Walk E (2*U.card) x y := by
  classical
  let A := image U p
  let tau : Perm n := p.symm.trans q
  have bank : image A tau=image U q := by
    ext i
    rw [image_iff,image_iff,image_iff]
    simp [tau]
  obtain ⟨t,tb,tp,outside,inside⟩ := exit A tau x xa (by rwa [bank])
  let f : ℕ→Fin n := fun d=>(tau^[d]) x
  have step (i : ℕ) : f (i+1)=q (p.symm (f i)) :=
    Function.iterate_succ_apply' _ _ _
  have y : f t∈image U q := by
    rw [←bank]
    have prev : f (t-1)∈A := inside _ (by omega)
    refine Finset.mem_image.mpr ⟨f (t-1),prev,?_⟩
    have er : t-1+1=t := by omega
    change q (p.symm (f (t-1)))=f t
    simpa only [er] using (step (t-1)).symm
  let w : ℕ→Fin n := fun j=> if j % 2=0 then f (j/2) else p.symm (f (j/2))
  have e (j : ℕ) : w j=w (j+1) ∨ E (w j) (w (j+1)) := by
    by_cases b : j % 2=0
    · have m : (j+1) % 2≠0 := by omega
      have d : (j+1)/2=j/2 := by omega
      simp only [w,if_pos b,if_neg m,d]
      have g := pg (p.symm (f (j/2)))
      rw [Equiv.apply_symm_apply] at g
      exact g.elim (fun eq=>Or.inl eq) (fun s=>Or.inr (sym _ _ s))
    · have m : (j+1) % 2=0 := by omega
      have d : (j+1)/2=j/2+1 := by omega
      simp only [w,if_neg b,if_pos m,d,step]
      exact (qg _).elim (fun s=>Or.inl s.symm) Or.inr
  have w0 : w 0=x := by simp [w,f]
  have wt : w (2*t)=f t := by
    have em : (2*t) % 2=0 := by omega
    have ed : (2*t)/2=t := by omega
    simp [w,em,ed]
  have bound : A.card=U.card := Finset.card_image_of_injective U p.injective
  obtain ⟨d,db,z,zx,zy,ze⟩ := compress E w (2*t) (fun j _=>e j)
  refine ⟨f t,y,outside,d,?_,z,zx.trans w0,zy.trans wt,ze⟩
  omega

theorem card_image {n : ℕ} (U : Rows n) (p : Perm n) :
    (image U p).card=U.card := Finset.card_image_of_injective U p.injective

theorem small_link {n k : ℕ} (E : Fin n→Fin n→Prop) (sym : ∀ a b,E a b → E b a)
    (U : Rows n) (p q : Perm n) (sz : U.card=k) (pg : Good E p) (qg : Good E q)
    (x : Fin n) (xa : x∈image U p) (xb : x∉image U q) :
    ∃ y,y∈image U q ∧ y∉image U p ∧ Walk E (2*min k (n-k)) x y := by
  by_cases h : k≤n-k
  · simpa only [sz,min_eq_left h] using link E sym U p q pg qg x xa xb
  · have ne : x∈image Uᶜ q := by rw [image_compl]; exact Finset.mem_compl.mpr xb
    have no : x∉image Uᶜ p := by rw [image_compl]; exact fun m=>(Finset.mem_compl.mp m) xa
    have c : Uᶜ.card=n-k := by rw [Finset.card_compl,sz,Fintype.card_fin]
    obtain ⟨y,yn,yp,w⟩ := link E sym Uᶜ q p qg pg x ne no
    rw [image_compl] at yn yp
    have yo : y∈image U q := by simpa using yp
    exact ⟨y,yo,Finset.mem_compl.mp yn,by simpa only [c,min_eq_right (by omega : n-k≤k)] using w⟩

def Occ {n : ℕ} (E : Fin n→Fin n→Prop) (k : ℕ) (D : Rows n) : Prop :=
  ∃ U p q,U.card=k ∧ Good E p ∧ Good E q ∧ Diff (image U p) (image U q)=D

theorem from_diff {n k : ℕ} (E : Fin n→Fin n→Prop) (sym : ∀ a b,E a b → E b a)
    (U : Rows n) (p q : Perm n) (sz : U.card=k) (pg : Good E p) (qg : Good E q)
    (x : Fin n) (m : x∈Diff (image U p) (image U q)) :
    ∃ y,y∈Diff (image U p) (image U q) ∧ x≠y ∧ Walk E (2*min k (n-k)) x y := by
  rcases Finset.mem_union.mp m with a|b
  · obtain ⟨xin,xout⟩ := Finset.mem_sdiff.mp a
    obtain ⟨y,yin,yout,w⟩ := small_link E sym U p q sz pg qg x xin xout
    refine ⟨y,Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨yin,yout⟩)),?_,w⟩
    exact fun e=>xout (e.symm ▸ yin)
  · obtain ⟨xin,xout⟩ := Finset.mem_sdiff.mp b
    obtain ⟨y,yin,yout,w⟩ := small_link E sym U q p sz qg pg x xin xout
    refine ⟨y,Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨yin,yout⟩)),?_,w⟩
    exact fun e=>xout (e.symm ▸ yin)

theorem pair_near {n k : ℕ} (E : Fin n→Fin n→Prop) (sym : ∀ a b,E a b → E b a)
    (x y : Fin n) (fit : Occ E k {x,y}) : Walk E (2*min k (n-k)) x y := by
  classical
  obtain ⟨U,p,q,sz,pg,qg,eq⟩ := fit
  have yes : x∈Diff (image U p) (image U q) := by rw [eq];simp
  obtain ⟨z,zmem,zneq,walk⟩ := from_diff E sym U p q sz pg qg x yes
  rw [eq,Finset.mem_insert,Finset.mem_singleton] at zmem
  rcases zmem with e|e
  · exact (zneq e.symm).elim
  · exact e ▸ walk

theorem weight_forward {n k : ℕ} (E : Fin n→Fin n→Prop) (sym : ∀ a b,E a b → E b a)
    (c : Fin n→ℕ) (r : ℕ)
    (pairs : ∀ x y,x≠y → Walk E (2*min k (n-k)) x y → r≤c x+c y) :
    ∀ D,Occ E k D → D.Nonempty → r≤D.sum c := by
  classical
  intro D hit non
  obtain ⟨U,p,q,sz,pg,qg,eq⟩ := hit
  obtain ⟨x,xmem⟩ := non
  obtain ⟨y,ym,ne,walk⟩ := from_diff E sym U p q sz pg qg x (eq.symm ▸ xmem)
  have sub : ({x,y}:Rows n)⊆D := by
    intro z zm
    simp at zm
    rcases zm with rfl|rfl
    · exact xmem
    · exact eq ▸ ym
  have le := Finset.sum_le_sum_of_subset_of_nonneg (f:=c) sub (fun _ _ _=>Nat.zero_le _)
  rw [Finset.sum_pair ne] at le
  exact (pairs x y ne walk).trans le

end PEqualNP.Outside.L_lib_1733.Helpers.Forward

namespace PEqualNP.Outside.L_lib_1733.Helpers.Path

def walk {n : Nat} (E : Fin n→Fin n→Prop) (x y : Fin n) (d : Nat) (w : Nat→Fin n) : Prop :=
  w 0=x ∧ w d=y ∧ ∀ j<d,E (w j) (w (j+1))

theorem shortcut {n : Nat} {E : Fin n→Fin n→Prop} {x y : Fin n} {d : Nat} {w : Nat→Fin n}
    (hw : walk E x y d w) {i j : Nat} (ij : i<j) (jd : j≤d) (same : w i=w j) :
    ∃ v : Nat→Fin n,walk E x y (d-(j-i)) v := by
  let e := j-i
  have ed : e≤d := by dsimp [e];omega
  let v (a : Nat) := if a < i then w a else w (a+e)
  refine ⟨v,?_,?_,?_⟩
  · by_cases z : 0 < i
    · simpa [v,z] using hw.1
    · have i0 : i=0 := by omega
      have t : 0+e=j := by dsimp [e];omega
      rw [show v 0=w j by simp [v,z,t],←same,i0,hw.1]
  · have di : ¬ (d-e < i) := by dsimp [e];omega
    change v (d-e)=y
    simp only [v,di,if_false, Nat.sub_add_cancel ed,hw.2.1]
  · intro a ha
    change a<d-e at ha
    by_cases H : a+1 < i
    · have sh : a < i := by omega
      simpa [v,H,sh] using hw.2.2 a (by omega)
    · by_cases h : a < i
      · have eq : a+1=i := by omega
        have t : a+1+e=j := by dsimp [e];omega
        simpa [v,h,H,t,←same,←eq] using hw.2.2 a (by omega)
      · have lt : a+e<d := by omega
        have aa : a+1+e=a+e+1 := by omega
        simpa [v,H,h,aa] using hw.2.2 (a+e) lt

theorem shortest {n : Nat} {E : Fin n→Fin n→Prop} {x y : Fin n} {D : Nat}
    (ex : ∃ d≤D,∃ w,walk E x y d w) :
    ∃ d≤D,∃ w,walk E x y d w ∧ Function.Injective (fun i : Fin (d+1)=>w i.val) := by
  classical
  let Q := fun d : Nat=>∃ w,walk E x y d w
  have q : ∃ d,Q d := by obtain ⟨d,_,w,h⟩ := ex; exact ⟨d,w,h⟩
  obtain ⟨w,h⟩ := Nat.find_spec q
  refine ⟨Nat.find q,?_,w,h,?_⟩
  · obtain ⟨d,dd,w,hw⟩ := ex
    exact (Nat.find_min' q ⟨w,hw⟩).trans dd
  · intro i j eq
    by_contra ne
    have bad {a b : Fin (Nat.find q+1)} (ab : a.val<b.val) (e : w a.val=w b.val) : False := by
      obtain ⟨v,hv⟩ := shortcut h ab (by have := b.isLt;omega) e
      have m := Nat.find_min' q ⟨v,hv⟩
      have al := a.isLt
      have bl := b.isLt
      omega
    have dn : i.val≠j.val := fun v=>ne (Fin.ext v)
    rcases lt_or_gt_of_ne dn with lr|rl
    · exact bad lr eq
    · exact bad rl eq.symm

end PEqualNP.Outside.L_lib_1733.Helpers.Path

namespace PEqualNP.Outside.L_lib_1733.Helpers.Matching
open Function
noncomputable section

def step (d b : Nat) (i : Fin (d+1)) : Fin (d+1) :=
  if h : i.val % 2 = b ∧ i.val < d then ⟨i.val+1,by omega⟩
  else if h : 0 < i.val ∧ (i.val-1) % 2 = b then ⟨i.val-1,by have := i.isLt;omega⟩ else i

theorem step_invol (d b : Nat) (hb : b < 2) : Involutive (step d b) := by
  intro i
  unfold step
  split
  next a =>
    have z : ¬((i.val+1) % 2=b ∧ i.val+1 < d) := by omega
    have s : 0 < i.val+1 ∧ (i.val+1-1) % 2=b := by omega
    simp only [Fin.val_mk,dif_neg z,dif_pos s]
    apply Fin.ext
    simp
  next a =>
    split
    next c =>
      have z : (i.val-1) % 2=b ∧ i.val-1 < d := by have := i.isLt;omega
      simp [z]
      apply Fin.ext
      simp
      omega
    next c => simp [a,c]

def walkStepPerm (d b : Nat) (hb : b < 2) : Equiv.Perm (Fin (d+1)) :=
  (step_invol d b hb).toPerm _

def Ext {m n : Nat} (p : Fin m→Fin n) (σ : Fin m→Fin m) (a : Fin n) : Fin n :=
  if h : ∃ i,p i=a then p (σ (Classical.choose h)) else a

theorem ext_path {m n : Nat} (p : Fin m→Fin n) (inj : Injective p) (σ : Fin m→Fin m) (i : Fin m) :
    Ext p σ (p i)=p (σ i) := by
  unfold Ext
  have h : ∃ j,p j=p i := ⟨i,rfl⟩
  rw [dif_pos h,inj (Classical.choose_spec h)]

theorem ext_out {m n : Nat} (p : Fin m→Fin n) (σ : Fin m→Fin m) (a : Fin n) (h : ¬∃ i,p i=a) :
    Ext p σ a=a := by simp [Ext,h]

def extPerm {m n : Nat} (p : Fin m→Fin n) (inj : Injective p)
    (σ : Fin m→Fin m) (invol : Involutive σ) : Equiv.Perm (Fin n) :=
  (show Involutive (Ext p σ) from by
    intro a
    by_cases h : ∃ i,p i=a
    · obtain ⟨i,rfl⟩ := h
      rw [ext_path p inj,ext_path p inj,invol]
    · rw [ext_out p σ a h,ext_out p σ a h]).toPerm _

def perm {n d : Nat} (p : Fin (d+1)→Fin n) (ip : Injective p) (b : Nat) (hb : b < 2) :
    Equiv.Perm (Fin n) := extPerm p ip (step d b) (step_invol d b hb)

theorem perm_path {n d : Nat} (p : Fin (d+1)→Fin n) (ip : Injective p) (b : Nat) (hb : b < 2) (i : Fin (d+1)) :
    perm p ip b hb (p i)=p (step d b i) := ext_path p ip _ _

theorem perm_out {n d : Nat} (p : Fin (d+1)→Fin n) (ip : Injective p) (b : Nat) (hb : b < 2) (a : Fin n)
    (h : ¬∃ i,p i=a) : perm p ip b hb a=a := ext_out p _ _ h

theorem good {n d : Nat} (E : Fin n→Fin n→Prop) (sym : ∀ x y,E x y→E y x)
    (p : Fin (d+1)→Fin n) (ip : Injective p) (b : Nat) (hb : b < 2)
    (edges : ∀ (i j : Fin (d+1)),j.val=i.val+1→E (p i) (p j)) :
    ∀ x,perm p ip b hb x=x ∨ E x (perm p ip b hb x) := by
  intro x
  by_cases h : ∃ i,p i=x
  · obtain ⟨i,rfl⟩ := h
    rw [perm_path]
    unfold step
    split
    · exact Or.inr (edges _ _ rfl)
    · split
      next q => exact Or.inr (sym _ _ (edges _ _ (by dsimp;omega)))
      next q => exact Or.inl rfl
  · exact Or.inl (perm_out p ip b hb x h)

end
end PEqualNP.Outside.L_lib_1733.Helpers.Matching

namespace PEqualNP.Outside.L_lib_1733.Helpers.Bank
open PEqualNP.Outside.L_lib_1733.Helpers.Matching Function
noncomputable section

def odd (d : Nat) : Finset (Fin (d+1)) := Finset.univ.filter (fun i=>i.val % 2=1)
def oddEmbed (d : Nat) : Fin ((d+1)/2) ↪ Fin (d+1) where
  toFun i := ⟨2*i.val+1,by have := i.isLt;omega⟩
  inj' := by intro i j h; apply Fin.ext; have e := congrArg Fin.val h; dsimp at e; omega

theorem oddEq (d : Nat) : odd d=Finset.univ.map (oddEmbed d) := by
  ext i
  simp only [odd,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
  constructor
  · intro oi
    have z := i.isLt
    exact ⟨⟨i.val/2,by omega⟩,by apply Fin.ext; change 2*(i.val/2)+1=i.val;omega⟩
  · rintro ⟨a,rfl⟩
    change (2*a.val+1) % 2=1
    omega

theorem oddCard (d : Nat) : (odd d).card=(d+1)/2 := by simp [oddEq]

theorem parity0 (d : Nat) (i : Fin (d+1)) :
    (step d 0 i).val % 2=1 ↔ i.val % 2=0 ∧ i.val<d := by
  unfold step
  split
  · rename_i h
    change (i.val+1) % 2=1 ↔ _
    omega
  · rename_i h
    split
    · rename_i j
      change (i.val-1) % 2=1 ↔ _
      omega
    · rename_i j
      omega

theorem parity1 (d : Nat) (i : Fin (d+1)) :
    (step d 1 i).val % 2=1 ↔ 0 < i.val ∧ (i.val % 2=0 ∨ i.val=d) := by
  have le := i.isLt
  unfold step
  split
  · rename_i h
    change (i.val+1) % 2=1 ↔ _
    omega
  · rename_i h
    split
    · rename_i j
      change (i.val-1) % 2=1 ↔ _
      omega
    · rename_i j
      omega

theorem endpoint (d : Nat) (hd : 0<d) (i : Fin (d+1)) :
    (((step d 0 i).val % 2=1 ∧ ¬((step d 1 i).val % 2=1)) ∨
      ((step d 1 i).val % 2=1 ∧ ¬((step d 0 i).val % 2=1))) ↔ i.val=0 ∨ i.val=d := by
  have le := i.isLt
  rw [parity0,parity1]
  omega

def im {n : Nat} (U : Finset (Fin n)) (π : Equiv.Perm (Fin n)) := U.image (fun i=>π i)
def diff {n : Nat} (A B : Finset (Fin n)) := (A\B)∪(B\A)

theorem mem_im {n : Nat} (U : Finset (Fin n)) (π : Equiv.Perm (Fin n)) (a : Fin n) :
    a∈im U π ↔ π.symm a∈U := by
  simp only [im,Finset.mem_image]
  constructor
  · rintro ⟨b,bU,e⟩
    exact (π.symm_apply_eq.mpr e.symm).symm ▸ bU
  · intro h
    exact ⟨π.symm a,h,π.apply_symm_apply a⟩

theorem symm_val {n d : Nat} (p : Fin (d+1)→Fin n) (ip : Injective p) (b : Nat) (hb : b<2) :
    ∀ a,(perm p ip b hb).symm a=(perm p ip b hb) a := by
  intro a
  rfl

theorem small {n d k : Nat} (p : Fin (d+1)→Fin n) (ip : Injective p)
    (hk : k≤n-k) (hd : d≤2*k) (dp : 0<d) :
    ∃ U : Finset (Fin n),U.card=k ∧
      diff (im U (perm p ip 0 (by decide))) (im U (perm p ip 1 (by decide)))=
        {p ⟨0,by omega⟩,p ⟨d,by omega⟩} := by
  classical
  let P : Finset (Fin n) := Finset.univ.image p
  let O : Finset (Fin n) := (odd d).image p
  have pc : P.card=d+1 := by
    simp [P,Finset.card_image_of_injective _ ip]
  have oc : O.card=(d+1)/2 := by rw [show O=(odd d).image p from rfl,Finset.card_image_of_injective _ ip,oddCard]
  have ns : d+1≤n := by calc
    d+1 = P.card := pc.symm
    _ ≤ n := by simpa only [Fintype.card_fin] using Finset.card_le_univ P
  have budget : k-O.card≤(Finset.univ\P).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,oc,pc]
    omega
  obtain ⟨Pad,ps,pad⟩ := Finset.exists_subset_card_eq budget
  have om (i : Fin (d+1)) : p i∈O ↔ i.val % 2=1 := by
    simp only [O,Finset.mem_image,odd,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨j,oj,eq⟩
      exact ip eq ▸ oj
    · exact fun z=>⟨i,z,rfl⟩
  have pz (i : Fin (d+1)) : p i∉Pad := by
    intro m
    exact (Finset.mem_sdiff.mp (ps m)).2 (Finset.mem_image.mpr ⟨i,by simp,rfl⟩)
  have dis : Disjoint O Pad := by
    apply Finset.disjoint_left.mpr
    intro a h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact pz i
  refine ⟨O∪Pad,?_,?_⟩
  · rw [Finset.card_union_of_disjoint dis,pad,oc];omega
  · ext a
    simp only [diff,Finset.mem_union,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,mem_im,symm_val]
    by_cases ex : ∃ i,p i=a
    · obtain ⟨i,rfl⟩ := ex
      simp only [perm_path, pz,or_false,om]
      rw [endpoint d dp]
      constructor
      · rintro (z|z)
        · exact Or.inl (congrArg p (Fin.ext z))
        · exact Or.inr (congrArg p (Fin.ext z))
      · rintro (z|z)
        · exact Or.inl (congrArg Fin.val (ip z))
        · exact Or.inr (congrArg Fin.val (ip z))
    · rw [perm_out _ _ _ _ _ ex,perm_out _ _ _ _ _ ex]
      have z0 : a≠p 0 := fun e=>ex ⟨_,e.symm⟩
      have zd : a≠p ⟨d,by omega⟩ := fun e=>ex ⟨_,e.symm⟩
      simp [z0,zd]
      tauto

end
end PEqualNP.Outside.L_lib_1733.Helpers.Bank

namespace PEqualNP.Outside.L_lib_1733.Helpers.Converse
open PEqualNP.Outside.L_lib_1733.Helpers.Path PEqualNP.Outside.L_lib_1733.Helpers.Bank PEqualNP.Outside.L_lib_1733.Helpers.Matching

theorem occurs_small {n k : ℕ} (smallK : k≤n-k) (E : Fin n→Fin n→Prop)
    (sym : ∀ x y,E x y→E y x) (x y : Fin n) (xy : x≠y)
    (near : ∃ d≤2*k,∃ w : Nat→Fin n,w 0=x ∧ w d=y ∧ ∀ j<d,E (w j) (w (j+1))) :
    ∃ U : Finset (Fin n),∃ π ρ : Equiv.Perm (Fin n),
      U.card=k ∧ (∀ i,π i=i ∨ E i (π i)) ∧ (∀ i,ρ i=i ∨ E i (ρ i)) ∧
      diff (im U π) (im U ρ)={x,y} := by
  obtain ⟨d,bound,w,h,ip⟩ := shortest (E:=E) (x:=x) (y:=y) near
  let p (i : Fin (d+1)) := w i.val
  have dp : 0 < d := by
    by_contra! nd
    have dz : d=0 := by omega
    exact xy (h.1.symm.trans (dz ▸ h.2.1))
  have edge (i j : Fin (d+1)) (z : j.val=i.val+1) : E (p i) (p j) := by
    have l := j.isLt
    change E (w i.val) (w j.val)
    rw [z]
    exact h.2.2 _ (by omega)
  obtain ⟨U,uc,u⟩ := small p ip smallK bound dp
  refine ⟨U,perm p ip 0 (by decide),perm p ip 1 (by decide),uc,
    good E sym p ip 0 (by decide) edge,good E sym p ip 1 (by decide) edge,?_⟩
  exact u.trans (by change {w 0,w d}={x,y};rw [h.1,h.2.1])

end PEqualNP.Outside.L_lib_1733.Helpers.Converse

namespace PEqualNP.Outside.L_lib_1733.Helpers.Close
open PEqualNP.Outside.L_lib_1733.Helpers.Forward

theorem diff_compl {n : ℕ} (A B : Rows n) : Diff Aᶜ Bᶜ = Diff A B := by
  ext z
  simp only [Diff,Finset.mem_union,Finset.mem_sdiff,Finset.mem_compl]
  tauto

theorem converse {n k : ℕ} (E : Fin n→Fin n→Prop) (cap : k≤n) (sym : ∀ a b,E a b→E b a)
    (x y : Fin n) (xy : x≠y) (near : Walk E (2*min k (n-k)) x y) : Occ E k {x,y} := by
  by_cases h : k≤n-k
  · have w : Walk E (2*k) x y := by simpa only [min_eq_left h] using near
    exact PEqualNP.Outside.L_lib_1733.Helpers.Converse.occurs_small h E sym x y xy w
  · have small : n-k≤n-(n-k) := by omega
    have w : Walk E (2*(n-k)) x y := by simpa only [min_eq_right (by omega : n-k≤k)] using near
    obtain ⟨U,p,q,sz,pg,qg,diff⟩ := PEqualNP.Outside.L_lib_1733.Helpers.Converse.occurs_small small E sym x y xy w
    have sz' : Uᶜ.card=k := by rw [Finset.card_compl,sz,Fintype.card_fin];omega
    refine ⟨Uᶜ,p,q,sz',pg,qg,?_⟩
    rw [image_compl,image_compl,diff_compl]
    exact diff

theorem complete {n k : ℕ} (E : Fin n→Fin n→Prop) (cap : k≤n) (sym : ∀ a b,E a b→E b a) :
    (∀ x y,x≠y → (Occ E k {x,y} ↔ Walk E (2*min k (n-k)) x y)) ∧
    ∀ (c : Fin n→ℕ) (r : ℕ),
      (∀ D,Occ E k D → D.Nonempty → r≤D.sum c) ↔
        ∀ x y,x≠y → Walk E (2*min k (n-k)) x y → r≤c x+c y := by
  refine ⟨fun x y ne=>⟨pair_near E sym x y,converse E cap sym x y ne⟩,?_⟩
  intro c r
  constructor
  · intro all x y ne walk
    have b := all {x,y} (converse E cap sym x y ne walk) (by simp)
    rwa [Finset.sum_pair ne] at b
  · exact weight_forward E sym c r

end PEqualNP.Outside.L_lib_1733.Helpers.Close

theorem PEqualNP.Outside.L_lib_1733 :
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ (n k : Nat) (E : Fin n → Fin n → Prop), k ≤ n →
    (∀ x y, E x y → E y x) →
    let good := fun π : Equiv.Perm (Fin n) => ∀ i, π i = i ∨ E i (π i)
    let RowSet := Finset (Fin n)
    let image := fun (U : RowSet) (π : Equiv.Perm (Fin n)) => U.image (fun i => π i)
    let occurs := fun D : RowSet => ∃ U π ρ, U.card = k ∧ good π ∧ good ρ ∧
      (image U π \ image U ρ) ∪ (image U ρ \ image U π) = D
    let near := fun x y : Fin n => ∃ d ≤ 2 * min k (n-k), ∃ w : Nat → Fin n,
      w 0 = x ∧ w d = y ∧ ∀ j < d, E (w j) (w (j+1))
    (∀ x y, x ≠ y → (occurs {x,y} ↔ near x y)) ∧
    ∀ (c : Fin n → Nat) (r : Nat),
      (∀ D : RowSet, occurs D → D.Nonempty → r ≤ D.sum c) ↔
        ∀ x y, x ≠ y → near x y → r ≤ c x + c y := by
  intro n k E cap sym
  simpa only [PEqualNP.Outside.L_lib_1733.Helpers.Forward.Occ,
    PEqualNP.Outside.L_lib_1733.Helpers.Forward.Walk,
    PEqualNP.Outside.L_lib_1733.Helpers.Forward.Good,
    PEqualNP.Outside.L_lib_1733.Helpers.Forward.Diff,
    PEqualNP.Outside.L_lib_1733.Helpers.Forward.image, Finset.ext_iff, Finset.mem_image,
    Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] using
    PEqualNP.Outside.L_lib_1733.Helpers.Close.complete E cap sym
