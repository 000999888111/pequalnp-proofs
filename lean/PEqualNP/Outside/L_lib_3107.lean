import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3107_aux

open Finset

abbrev Word (p : ℕ) := Fin p → Fin p

def reads {p : ℕ} [NeZero p] (q : ℕ) (route : List (Fin p)) (D : Word p → Prop) :=
  ∃ (start : Fin q) (stepAt : ℕ → Fin q → Fin p → Fin q) (reject : Fin q → Prop),
    ∀ x : Word p, D x ↔ reject ((List.range route.length).foldl
      (fun a j => stepAt j a (x (route.getD j 0))) start)

def menu {p : ℕ} [NeZero p] (q R : ℕ) (S : Finset (Fin p)) (limited : Bool) (D : Word p → Prop) :=
  ∃ P : Fin R → Word p → Prop,
    (∀ x, D x ↔ ∃ j, P j x) ∧
    ∀ j, ∃ pre mid post : List (Fin p),
      (∀ v∈pre++post, v∉S) ∧ (∀ v∈mid, v∈S) ∧
      (limited=true → (pre++mid++post).length≤64*(q+1)^2*(p+1)^2) ∧
      reads q (pre++mid++post) (P j)

def scan {p q : ℕ} (f : ℕ → Fin q → Fin p → Fin q) (x : Word p) :
    List (Fin p) → ℕ → Fin q → Fin q
  | [],_,a => a
  | v::l,j,a => scan f x l (j+1) (f j a (x v))

theorem scanLiteral {p q : ℕ} [NeZero p] (f : ℕ → Fin q → Fin p → Fin q) (x : Word p)
    (route : List (Fin p)) (k : ℕ) (a : Fin q) :
    scan f x route k a=(List.range route.length).foldl
      (fun s j => f (k+j) s (x (route.getD j 0))) a := by
  induction route generalizing k a with
  | nil => rfl
  | cons v l ih =>
    simp only [scan,List.length_cons,List.range_succ_eq_map,List.foldl_cons,List.getD_cons_zero,Nat.add_zero,
      List.foldl_map]
    rw [ih]
    congr 1
    funext b j
    have e : k+1+j=k+(j+1) := by omega
    rw [e]
    rfl

theorem scanAppend {p q : ℕ} (f : ℕ → Fin q → Fin p → Fin q) (x : Word p)
    (pre post : List (Fin p)) (j : ℕ) (a : Fin q) :
    scan f x (pre++post) j a=scan f x post (j+pre.length) (scan f x pre j a) := by
  induction pre generalizing j a with
  | nil => simp [scan]
  | cons v l ih =>
    simp only [List.cons_append,scan,List.length_cons,ih]
    rw [show j+1+l.length=j+(l.length+1) by omega]

theorem scanAgree {p q : ℕ} (f : ℕ → Fin q → Fin p → Fin q) {x y : Word p}
    (route : List (Fin p)) (j : ℕ) (a : Fin q) (agree : ∀ v∈route, x v=y v) :
    scan f x route j a=scan f y route j a := by
  induction route generalizing j a with
  | nil => rfl
  | cons v l ih =>
    rw [scan,scan,agree v (List.mem_cons_self ..)]
    exact ih _ _ (fun u m => agree u (List.mem_cons_of_mem _ m))

def mix {p : ℕ} (S : Finset (Fin p)) (x y : Word p) : Word p :=
  fun i => if i∈S then x i else y i

theorem mixNotInj {p : ℕ} (S : Finset (Fin p)) {a b : Word p}
    (aB : Function.Bijective a) (bB : Function.Bijective b)
    (diff : S.image a ≠ S.image b) : ¬ Function.Injective (mix S a b) := by
  intro inj
  have ha : (S.image a).card=S.card := card_image_of_injective _ aB.1
  have hb : (S.image b).card=S.card := card_image_of_injective _ bB.1
  have sub : S.image a⊆S.image b := by
    intro x h
    obtain ⟨i,hi,eq⟩ := mem_image.mp h
    obtain ⟨j,hj⟩ := bB.2 x
    by_cases h : j∈S
    · exact mem_image.mpr ⟨j,h,hj⟩
    · have h' : mix S a b i=mix S a b j := by simp [mix,hi,h,eq,hj]
      exact (h (inj h' ▸ hi)).elim
  exact diff (eq_of_subset_of_card_le sub (by omega))

structure Parts {p q : ℕ} (S : Finset (Fin p)) (D : Word p → Prop) where
  pre : List (Fin p)
  mid : List (Fin p)
  post : List (Fin p)
  outside : ∀ v∈pre++post,v∉S
  inside : ∀ v∈mid,v∈S
  start : Fin q
  move : ℕ → Fin q → Fin p → Fin q
  accept : Fin q → Prop
  correct : ∀ x, D x ↔ accept (scan move x (pre++mid++post) 0 start)

def row {p q : ℕ} {S : Finset (Fin p)} {D : Word p → Prop} (d : Parts (q := q) S D) (x : Word p) :=
  scan d.move x d.pre 0 d.start

def midState {p q : ℕ} {S : Finset (Fin p)} {D : Word p → Prop} (d : Parts (q := q) S D)
    (a : Fin q) (x : Word p) :=
  scan d.move x d.mid d.pre.length a

theorem partsRead {p q : ℕ} {S : Finset (Fin p)} {D : Word p → Prop} (d : Parts (q := q) S D)
    (x : Word p) :
    D x ↔ d.accept (scan d.move x d.post (d.pre.length+d.mid.length) (midState d (row d x) x)) := by
  rw [d.correct,scanAppend,scanAppend]
  simp [row,midState]

theorem spliceRead {p q : ℕ} {S : Finset (Fin p)} {D : Word p → Prop} (d : Parts (q := q) S D)
    (x y : Word p) (ok : D y) (e : midState d (row d y) x=midState d (row d y) y) :
    D (mix S x y) := by
  let z := mix S x y
  have a : row d z=row d y := by
    unfold row
    apply scanAgree
    intro v h
    exact ite_eq_right (d.outside v (List.mem_append_left _ h))
  have b : midState d (row d y) z=midState d (row d y) x := by
    unfold midState
    apply scanAgree
    intro v h
    exact ite_eq_left (d.inside v h)
  have c (s : Fin q) :
      scan d.move z d.post (d.pre.length+d.mid.length) s =
        scan d.move y d.post (d.pre.length+d.mid.length) s := by
    apply scanAgree
    intro v h
    exact ite_eq_right (d.outside v (List.mem_append_right _ h))
  apply (partsRead d z).mpr
  rw [a,b,e,c]
  exact (partsRead d y).mp ok

theorem menuParts {p q R : ℕ} [NeZero p] {S : Finset (Fin p)} {D : Word p → Prop}
    {lim : Bool} (h : menu q R S lim D) :
    ∃ P : Fin R → Word p → Prop, (∀ x,D x ↔ ∃ j,P j x) ∧ ∀ j,Nonempty (Parts (q := q) S (P j)) := by
  obtain ⟨P,all,each⟩ := h
  refine ⟨P,all,fun j => ?_⟩
  obtain ⟨pre,mid,post,out,ins,_,init,f,acc,h⟩ := each j
  refine ⟨⟨pre,mid,post,out,ins,init,f,acc,fun x => ?_⟩⟩
  rw [scanLiteral]
  simpa only [Nat.zero_add] using h x

theorem spareCard {A : Type} [Fintype A] {q : ℕ} (f : A → Fin q) (inj : Function.Injective f)
    (a : Fin q) (fresh : ∀ x, f x≠a) : Fintype.card A≤q-1 := by
  let g : Option A → Fin q := fun b => b.elim a f
  have gi : Function.Injective g := by
    rintro (x|x) (y|y) e
    · rfl
    · exact (fresh y e.symm).elim
    · exact (fresh x e).elim
    · exact congrArg some (inj e)
  have c := Fintype.card_le_of_injective _ gi
  simp only [Fintype.card_option,Fintype.card_fin] at c
  omega

set_option maxHeartbeats 600000 in
theorem menuLower {p q R : ℕ} [NeZero p] {S : Finset (Fin p)} {B : Finset (Word p)}
    {D F : Word p → Prop} {lim : Bool}
    (hq : 6≤q) (perm : ∀ x∈B,Function.Bijective x) (m : menu q R S lim D)
    (covers : ∀ x∈B,D x) (sound : ∀ x,D x→¬F x) (bad : ∀ x,¬Function.Injective x→F x) :
    (B.image (fun x => S.image x)).card≤R*(q*(q-1)) := by
  classical
  obtain ⟨P,all,each⟩ := menuParts m
  let data (j : Fin R) := Classical.choice (each j)
  let I := B.image (fun x => S.image x)
  have witness (i : ↥I) : ∃ x∈B,S.image x=i.val := mem_image.mp i.property
  choose W wb wi using witness
  have chooseReader (i : ↥I) : ∃ j,P j (W i) := (all _).mp (covers _ (wb i))
  choose pick yes using chooseReader
  have distinct {i j : ↥I} (ne : i≠j) : S.image (W i)≠S.image (W j) := by
    intro h
    exact ne (Subtype.ext ((wi i).symm.trans (h.trans (wi j))))
  let key (i : ↥I) : Fin R × Fin q := (pick i,row (data (pick i)) (W i))
  by_cases small : I.card≤q
  · by_cases rr : R=0
    · have ie : I=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i si
        exact (Nat.not_lt_zero (pick ⟨i,si⟩).val) (rr ▸ (pick ⟨i,si⟩).isLt)
      change I.card≤_
      rw [ie]
      simp
    · have e₁ : q*1≤q*(q-1) := Nat.mul_le_mul_left q (by omega)
      have e₂ := Nat.mul_le_mul_right (q*(q-1)) (show 1≤R by omega)
      simp only [Nat.mul_one,Nat.one_mul] at e₁ e₂
      exact small.trans (e₁.trans e₂)
  · have oneRow (j : Fin R) (a : Fin q) :
        Fintype.card {i : ↥I // key i=(j,a)}≤q-1 := by
      let Z := {i : ↥I // key i=(j,a)}
      let step (i : Z) := midState (data j) a (W i.val)
      have r (i : Z) : row (data j) (W i.val)=a := by
        have jEq : pick i.val=j := congrArg Prod.fst i.property
        have e := congrArg Prod.snd i.property
        change row (data (pick i.val)) (W i.val)=a at e
        rwa [jEq] at e
      have acc (i : Z) : P j (W i.val) := by
        have jEq : pick i.val=j := congrArg Prod.fst i.property
        exact Eq.mp (congrArg (fun b => P b (W i.val)) jEq) (yes i.val)
      have denies (i : Z) (l : ↥I) (same : midState (data j) a (W l)=step i) : l=i.val := by
        by_contra ne
        have sh := spliceRead (data j) (W l) (W i.val) (acc i)
        rw [r i] at sh
        exact sound _ ((all _).mpr ⟨j,sh same⟩)
          (bad _ (mixNotInj S (perm _ (wb l)) (perm _ (wb i.val)) (distinct ne)))
      have inj : Function.Injective step := fun i l eq => Subtype.ext (denies l i.val eq)
      have out : ∃ i : ↥I, key i≠(j,a) := by
        by_contra none
        push Not at none
        let allZ (i : ↥I) : Z := ⟨i,none i⟩
        have ai : Function.Injective allZ := fun _ _ e => congrArg Subtype.val e
        have c := Fintype.card_le_of_injective _ (inj.comp ai)
        exact small (by simpa only [Fintype.card_coe,Fintype.card_fin] using c)
      obtain ⟨l,hl⟩ := out
      exact spareCard step inj (midState (data j) a (W l))
        (fun i e => hl ((denies i l e.symm).symm ▸ i.property))
    have cardSplit := Fintype.card_congr (Equiv.sigmaFiberEquiv key)
    rw [Fintype.card_sigma,Fintype.card_coe] at cardSplit
    change I.card≤_
    rw [←cardSplit]
    calc
      _ ≤ ∑ _ : Fin R × Fin q, (q-1) := by
        apply sum_le_sum
        rintro ⟨j,a⟩ _
        exact oneRow j a
      _ = _ := by simp [Fintype.card_prod,Nat.mul_assoc]

abbrev Instr (p q : ℕ) := Fin p × (Fin q → Fin p → Fin q)
abbrev Program (p q : ℕ) := List (Instr p q)

def execute {p q : ℕ} (X : Word p) (L : Program p q) (a : Fin q) :=
  L.foldl (fun s i => i.2 s (X i.1)) a

def supported {p q : ℕ} (S : Finset (Fin p)) (L : Program p q) :=
  ∀ i∈L,i.1∈S

theorem supportedAppend {p q : ℕ} {S : Finset (Fin p)} {L R : Program p q}
    (l : supported S L) (r : supported S R) : supported S (L++R) :=
  fun i m => (List.mem_append.mp m).elim (l i) (r i)

theorem executeAppend {p q : ℕ} (X : Word p) (L R : Program p q) (a : Fin q) :
    execute X (L++R) a=execute X R (execute X L a) := List.foldl_append

def rotate {α : Type} [DecidableEq α] (a b c s : α) : α :=
  if s=a then b else if s=b then c else if s=c then a else s

theorem rotA {α : Type} [DecidableEq α] (a b c : α) : rotate a b c a=b := by simp [rotate]

theorem rotB {α : Type} [DecidableEq α] {a b c : α} (e : b≠a) : rotate a b c b=c := by simp [rotate,e]

theorem rotC {α : Type} [DecidableEq α] {a b c : α} (e : c≠a) (d : c≠b) :
    rotate a b c c=a := by simp [rotate,e,d]

theorem rotOther {α : Type} [DecidableEq α] {a b c s : α} (e : s≠a) (d : s≠b) (f : s≠c) :
    rotate a b c s=s := by simp [rotate,e,d,f]

theorem rotationUndo {α : Type} [DecidableEq α] {a b c : α}
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (s : α) :
    rotate a b c (rotate a c b s)=s := by
  rcases eq_or_ne s a with rfl|aS
  · rw [rotA,rotC ac.symm bc.symm]
  rcases eq_or_ne s b with rfl|bS
  · rw [rotC ab.symm bc,rotA]
  rcases eq_or_ne s c with rfl|cS
  · rw [rotB ac.symm,rotB ab.symm]
  rw [rotOther aS cS bS,rotOther aS bS cS]

theorem rotationComm {α : Type} [DecidableEq α] {a b c u v : α}
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (au : a≠u) (bu : b≠u) (cu : c≠u)
    (av : a≠v) (bv : b≠v) (cv : c≠v) (uv : u≠v) (s : α) :
    rotate a b u (rotate a c v (rotate a u b (rotate a v c s)))=rotate a b c s := by
  rcases eq_or_ne s a with rfl|a'
  · rw [rotA,rotOther av.symm uv.symm bv.symm,rotC av.symm cv.symm,rotA,rotA]
  rcases eq_or_ne s b with rfl|b'
  · rw [rotOther ab.symm bv bc,rotC ab.symm bu,rotA,rotOther ac.symm bc.symm cu,rotB ab.symm]
  rcases eq_or_ne s c with rfl|c'
  · rw [rotC ac.symm cv,rotA,rotOther au.symm cu.symm uv,rotC au.symm bu.symm,rotC ac.symm bc.symm]
  rcases eq_or_ne s u with rfl|u'
  · rw [rotOther au.symm uv cu.symm,rotB au.symm,rotOther ab.symm bc bv,rotB ab.symm,
      rotOther au.symm bu.symm cu.symm]
  rcases eq_or_ne s v with rfl|v'
  · rw [rotB av.symm,rotOther ac.symm cu bc.symm,rotB ac.symm,rotOther av.symm bv.symm uv.symm,
      rotOther av.symm bv.symm cv.symm]
  rw [rotOther a' v' c',rotOther a' u' b',rotOther a' c' v',rotOther a' b' u',rotOther a' b' c']

theorem twoExtra {q : ℕ} {U : Finset (Fin q)} (space : 5≤U.card)
    {a b c : Fin q} (aa : a∈U) (bb : b∈U) (cc : c∈U) :
    ∃ u v, u∈U ∧ v∈U ∧ a≠u ∧ b≠u ∧ c≠u ∧ a≠v ∧ b≠v ∧ c≠v ∧ u≠v := by
  let T : Finset (Fin q) := {a,b,c}
  have sub : T⊆U := by
    intro x h
    simp only [T,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> assumption
  have n : T.card≤3 := (card_insert_le _ _).trans
    (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))
  have e : (U\T).card=U.card-T.card := card_sdiff_of_subset sub
  obtain ⟨u,uh,v,vh,ne⟩ := Finset.one_lt_card.mp (show 2≤(U\T).card by omega)
  have u' := mem_sdiff.mp uh
  have v' := mem_sdiff.mp vh
  refine ⟨u,v,u'.1,v'.1,?_,?_,?_,?_,?_,?_,ne⟩
  all_goals intro h; subst_vars; simp [T] at *

def testAll {p : ℕ} (L : List (Fin p)) (B : Finset (Fin p)) (X : Word p) :=
  ∀ i∈L, X i∈B

theorem testAppend {p : ℕ} (L R : List (Fin p)) (B : Finset (Fin p)) (X : Word p) :
    testAll (L++R) B X ↔ testAll L B X ∧ testAll R B X := by
  constructor
  · exact fun h => ⟨fun i m => h i (List.mem_append_left _ m),fun i m => h i (List.mem_append_right _ m)⟩
  · rintro ⟨a,b⟩ i m
    exact (List.mem_append.mp m).elim (a i) (b i)

def obeys {p q : ℕ} (L : Program p q) (T : Word p → Prop) (f : Fin q → Fin q) :=
  ∀ X a, (T X → execute X L a=f a) ∧ (¬T X → execute X L a=a)

set_option maxHeartbeats 800000 in
theorem controlledRotation {p q : ℕ} {S : Finset (Fin p)} (dummy : Fin p) (dm : dummy∈S)
    {U : Finset (Fin q)} (wU : 5≤U.card) (B : Finset (Fin p))
    (d : ℕ) (L : List (Fin p)) (lS : ∀ i∈L,i∈S) (len : L.length≤2^d)
    (a b c : Fin q) (aU : a∈U) (bU : b∈U) (cU : c∈U) (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    ∃ P : Program p q, supported S P ∧ P.length≤4^d ∧ obeys P (testAll L B) (rotate a b c) := by
  classical
  induction d generalizing L a b c with
  | zero =>
    cases L with
    | nil =>
      refine ⟨[(dummy,fun s _ => rotate a b c s)],?_,by simp,?_⟩
      · intro i m
        rw [List.mem_singleton.mp m]
        exact dm
      · intro X s
        simp [testAll,execute]
    | cons i l =>
      have eq : l=[] := List.length_eq_zero_iff.mp (by simpa using len)
      subst l
      refine ⟨[(i,fun s y => if y∈B then rotate a b c s else s)],?_,by simp,?_⟩
      · intro j m
        rw [List.mem_singleton.mp m]
        exact lS i (List.mem_cons_self ..)
      · intro X s
        constructor
        · intro h
          have h' := h i (List.mem_cons_self ..)
          simp [execute,h']
        · intro h
          have h' : X i∉B := fun m => h (by simpa [testAll] using m)
          simp [execute,h']
  | succ d ih =>
    let L₁ := L.take (2^d)
    let L₂ := L.drop (2^d)
    have eq : L₁++L₂=L := List.take_append_drop _ _
    have h₁ (i : Fin p) (m : i∈L₁) : i∈S := lS _ (eq ▸ List.mem_append_left _ m)
    have h₂ (i : Fin p) (m : i∈L₂) : i∈S := lS _ (eq ▸ List.mem_append_right _ m)
    have n₁ : L₁.length≤2^d := by simp [L₁]
    have n₂ : L₂.length≤2^d := by
      simp [L₂]
      rw [pow_succ] at len
      omega
    obtain ⟨u,v,uU,vU,au,bu,cu,av,bv,cv,uv⟩ := twoExtra wU aU bU cU
    obtain ⟨D,Din,Dlen,Deff⟩ := ih L₂ h₂ n₂ a v c aU vU cU av ac cv.symm
    obtain ⟨C,Cin,Clen,Ceff⟩ := ih L₁ h₁ n₁ a u b aU uU bU au ab bu.symm
    obtain ⟨T,Tin,Tlen,Teff⟩ := ih L₂ h₂ n₂ a c v aU cU vU ac av cv
    obtain ⟨S',Sin,Slen,Seff⟩ := ih L₁ h₁ n₁ a b u aU bU uU ab au bu
    refine ⟨D++C++T++S',supportedAppend (supportedAppend (supportedAppend Din Cin) Tin) Sin,?_,?_⟩
    · simp only [List.length_append,pow_succ]
      omega
    · intro X s
      rw [←eq,testAppend,executeAppend,executeAppend,executeAppend]
      by_cases x₁ : testAll L₁ B X <;> by_cases x₂ : testAll L₂ B X
      · refine ⟨fun _ => ?_,fun no => (no ⟨x₁,x₂⟩).elim⟩
        rw [(Deff _ _).1 x₂,(Ceff _ _).1 x₁,(Teff _ _).1 x₂,(Seff _ _).1 x₁]
        exact rotationComm ab ac bc au bu cu av bv cv uv s
      · refine ⟨fun h => (x₂ h.2).elim,fun _ => ?_⟩
        rw [(Deff _ _).2 x₂,(Ceff _ _).1 x₁,(Teff _ _).2 x₂,(Seff _ _).1 x₁]
        exact rotationUndo ab au bu s
      · refine ⟨fun h => (x₁ h.1).elim,fun _ => ?_⟩
        rw [(Deff _ _).1 x₂,(Ceff _ _).2 x₁,(Teff _ _).1 x₂,(Seff _ _).2 x₁]
        exact rotationUndo ac av cv s
      · refine ⟨fun h => (x₁ h.1).elim,fun _ => ?_⟩
        rw [(Deff _ _).2 x₂,(Ceff _ _).2 x₁,(Teff _ _).2 x₂,(Seff _ _).2 x₁]

def permitted {q : ℕ} (U : Finset (Fin q)) (f : Fin q → Fin q) :=
  f=id ∨ ∃ a∈U,∃ b∈U,∃ c∈U,a≠b ∧ a≠c ∧ b≠c ∧ f=rotate a b c

theorem permittedFix {q : ℕ} {U : Finset (Fin q)} {f : Fin q → Fin q} (h : permitted U f)
    {a : Fin q} (aU : a∉U) : f a=a := by
  rcases h with rfl|⟨b,bU,c,cU,d,dU,_,_,_,rfl⟩
  · rfl
  · exact rotOther (fun e => aU (e.symm ▸ bU)) (fun e => aU (e.symm ▸ cU)) (fun e => aU (e.symm ▸ dU))

theorem moveWithin {q : ℕ} {U : Finset (Fin q)} (space : 5≤U.card)
    {a b : Fin q} (aa : a∈U) (bb : b∈U) :
    ∃ f : Fin q → Fin q, permitted U f ∧ f a=b := by
  by_cases e : a=b
  · exact ⟨id,.inl rfl,e⟩
  · let T : Finset (Fin q) := {a,b}
    have ss : T⊆U := by
      intro i hi
      simp only [T,mem_insert,mem_singleton] at hi
      exact hi.elim (fun h => h.symm ▸ aa) (fun h => h.symm ▸ bb)
    have cn : T.card≤2 := (card_insert_le _ _).trans (by simp)
    have e' : (U\T).card=U.card-T.card := card_sdiff_of_subset ss
    obtain ⟨c,cc⟩ := card_pos.mp (show 0<(U\T).card by omega)
    obtain ⟨cU,cT⟩ := mem_sdiff.mp cc
    have ac : a≠c := fun eq => cT (by simp [T,←eq])
    have bc : b≠c := fun eq => cT (by simp [T,←eq])
    exact ⟨rotate a b c,.inr ⟨a,aa,b,bb,c,cU,e,ac,bc,rfl⟩,rotA _ _ _⟩

theorem depthFor (n : ℕ) (pos : 0<n) : ∃ d : ℕ, n≤2^d ∧ 4^d≤4*n^2 := by
  have enough (k : ℕ) : k+1≤2^k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ]; omega
  have ex : ∃ d : ℕ,n≤2^d := ⟨n,(Nat.le_succ n).trans (enough n)⟩
  let d := Nat.find ex
  have bd : n≤2^d := Nat.find_spec ex
  have up : 2^d≤2*n := by
    cases ed : d with
    | zero => simpa [ed] using (show 1≤2*n by omega)
    | succ k =>
      have small : k<Nat.find ex := by change k<d; rw [ed]; omega
      have n₁ := Nat.find_min ex small
      rw [pow_succ]
      omega
  refine ⟨d,bd,?_⟩
  have e : (4:ℕ)^d=2^d*2^d := by rw [←mul_pow]; rfl
  rw [e]
  exact (Nat.mul_le_mul up up).trans (by ring_nf; exact le_rfl)

theorem controlMove {p q : ℕ} {S : Finset (Fin p)} (side : S.Nonempty)
    {U : Finset (Fin q)} (space : 5≤U.card) (B : Finset (Fin p)) {f : Fin q → Fin q}
    (move : permitted U f) :
    ∃ P : Program p q,supported S P ∧ P.length≤4*(p+1)^2 ∧ obeys P (testAll S.toList B) f := by
  rcases move with rfl|⟨a,aa,b,bb,c,cc,ab,ac,bc,rfl⟩
  · exact ⟨[],fun _ _ => by contradiction,by simp,fun _ _ => ⟨fun _ => rfl,fun _ => rfl⟩⟩
  · obtain ⟨v,vv⟩ := side
    obtain ⟨d,lo,hi⟩ := depthFor (p+1) (by omega)
    have ls : S.toList.length≤2^d := by
      have ss : S.card≤p := by simpa using card_le_univ S
      simp
      omega
    obtain ⟨P,s,l,e⟩ := controlledRotation v vv space B d S.toList
      (fun i m => mem_toList.mp m) ls a b c aa bb cc ab ac bc
    exact ⟨P,s,l.trans hi,e⟩

noncomputable def actBatch {α : Type} {p q : ℕ} (S : Finset (Fin p))
    (A : α → Finset (Fin p)) (f : α → Fin q → Fin q) (X : Word p) (L : List α) (a : Fin q) := by
  classical
  exact L.foldl (fun s i => if testAll S.toList (A i) X then f i s else s) a

theorem batchStep {α : Type} {p q : ℕ} (S : Finset (Fin p))
    (A : α → Finset (Fin p)) (f : α → Fin q → Fin q) (X : Word p)
    (i : α) (L : List α) (a : Fin q) :
    actBatch S A f X (i::L) a=@ite _ (testAll S.toList (A i) X) (Classical.propDecidable _)
      (actBatch S A f X L (f i a)) (actBatch S A f X L a) := by
  by_cases h : testAll S.toList (A i) X <;> simp [actBatch,h]

theorem controlBatch {α : Type} {p q : ℕ} {S : Finset (Fin p)} (side : S.Nonempty)
    {U : Finset (Fin q)} (space : 5≤U.card) (L : List α)
    (A : α → Finset (Fin p)) (f : α → Fin q → Fin q) (move : ∀ i∈L, permitted U (f i)) :
    ∃ P : Program p q,supported S P ∧ P.length≤L.length*(4*(p+1)^2) ∧
      ∀ X a,execute X P a=actBatch S A f X L a := by
  induction L with
  | nil => exact ⟨[],fun _ _ => by contradiction,by simp,fun _ _ => rfl⟩
  | cons i l ih =>
    obtain ⟨I,Is,Il,Ie⟩ := controlMove side space (A i) (move i (List.mem_cons_self ..))
    obtain ⟨P,Ps,Pl,Pe⟩ := ih (fun j m => move _ (List.mem_cons_of_mem _ m))
    refine ⟨I++P,supportedAppend Is Ps,?_,?_⟩
    · rw [List.length_append,List.length_cons,Nat.succ_mul]
      omega
    · intro X a
      rw [batchStep,executeAppend,Pe]
      by_cases h : testAll S.toList (A i) X
      · rw [(Ie X a).1 h,ite_eq_left h]
      · rw [(Ie X a).2 h,ite_eq_right h]

theorem batchNone {α : Type} {p q : ℕ} (S : Finset (Fin p))
    (A : α → Finset (Fin p)) (f : α → Fin q → Fin q) (X : Word p) (L : List α) (a : Fin q)
    (no : ∀ i∈L,¬testAll S.toList (A i) X) : actBatch S A f X L a=a := by
  induction L with
  | nil => rfl
  | cons i l ih =>
    rw [batchStep,ite_eq_right (no i (List.mem_cons_self ..))]
    exact ih (fun j m => no j (List.mem_cons_of_mem _ m))

theorem batchOne {α : Type} {p q : ℕ} (S : Finset (Fin p))
    (A : α → Finset (Fin p)) (f : α → Fin q → Fin q) (X : Word p) (L : List α) (a : Fin q)
    (nd : L.Nodup) {i : α} (mem : i∈L) (yes : testAll S.toList (A i) X)
    (no : ∀ j∈L,j≠i→ ¬testAll S.toList (A j) X) : actBatch S A f X L a=f i a := by
  induction L with
  | nil => simp at mem
  | cons b l ih =>
    rcases List.mem_cons.mp mem with rfl|m
    · rw [batchStep,ite_eq_left yes]
      apply batchNone
      intro j m
      exact no j (List.mem_cons_of_mem _ m) (fun e => (List.nodup_cons.mp nd).1 (e ▸ m))
    · have h : b≠i := fun e => (List.nodup_cons.mp nd).1 (e.symm ▸ m)
      rw [batchStep,ite_eq_right (no b (List.mem_cons_self ..) h)]
      exact ih (List.nodup_cons.mp nd).2 m (fun j m => no j (List.mem_cons_of_mem _ m))

theorem batchFixed {α : Type} {p q : ℕ} (S : Finset (Fin p))
    (A : α → Finset (Fin p)) (f : α → Fin q → Fin q) (X : Word p) (L : List α) (a : Fin q)
    (fix : ∀ i∈L,f i a=a) : actBatch S A f X L a=a := by
  induction L with
  | nil => rfl
  | cons i l ih =>
    rw [batchStep,fix i (List.mem_cons_self ..)]
    simp only [ite_self]
    exact ih (fun j m => fix j (List.mem_cons_of_mem _ m))

def latch {p q : ℕ} (v : Fin p) (f : Fin q → Fin q) : Program p q :=
  [(v,fun s _ => f s)]

theorem latchSupported {p q : ℕ} {S : Finset (Fin p)} {v : Fin p} (h : v∈S) (f : Fin q → Fin q) :
    supported S (latch v f) := by
  intro i hi
  rw [List.mem_singleton.mp hi]
  exact h

theorem latchEffect {p q : ℕ} (X : Word p) (v : Fin p) (f : Fin q → Fin q) (s : Fin q) :
    execute X (latch v f) s=f s := rfl

def saturated {q : ℕ} (a b dead : Fin q) (k : ℕ) :=
  if k=0 then a else if k=1 then b else dead

def countMove {p q : ℕ} (a b dead : Fin q) (v : Fin p) (s : Fin q) (y : Fin p) :=
  if y=v then if s=a then b else dead else s

def countScript {p q : ℕ} (a b dead : Fin q) (v : Fin p) (L : List (Fin p)) : Program p q :=
  L.map (fun x => (x,countMove a b dead v))

theorem saturatedNext {p q : ℕ} (a b dead : Fin q) (ab : a≠b) (ad : a≠dead) (v : Fin p)
    (k : ℕ) : countMove a b dead v (saturated a b dead k) v=saturated a b dead (k+1) := by
  rcases Nat.eq_zero_or_pos k with h|h
  · simp [h,countMove,saturated]
  by_cases one : k=1
  · simp [one,countMove,saturated,ab.symm]
  · simp [saturated,countMove,show k≠0 by omega,one,ad.symm]

theorem countExec {p q : ℕ} (a b dead : Fin q) (ab : a≠b) (ad : a≠dead)
    (v : Fin p) (L : List (Fin p)) (X : Word p) (k : ℕ) :
    execute X (countScript a b dead v L) (saturated a b dead k)=
      saturated a b dead (k+(L.map X).count v) := by
  induction L generalizing k with
  | nil => simp [countScript,execute]
  | cons i l ih =>
    change execute X (countScript a b dead v l)
      (countMove a b dead v (saturated a b dead k) (X i)) = _
    by_cases h : X i=v
    · rw [h,saturatedNext _ _ _ ab ad,ih,List.map_cons,h,List.count_cons_self]
      congr 1
      omega
    · simp only [List.map_cons,List.count_cons_of_ne h]
      have e : countMove a b dead v (saturated a b dead k) (X i)=saturated a b dead k := by
        simp [countMove,h]
      rw [e,ih]

def checkValue {p q : ℕ} (a b dead : Fin q) (v dummy : Fin p) (L : List (Fin p)) :=
  countScript a b dead v L++latch dummy (fun s => if s=dead then dead else a)

theorem checkValueSupported {p q : ℕ} {S : Finset (Fin p)} {a b dead : Fin q}
    {v dummy : Fin p} {L : List (Fin p)} (side : ∀ i∈L,i∈S) (ds : dummy∈S) :
    supported S (checkValue a b dead v dummy L) := by
  apply supportedAppend _ (latchSupported ds _)
  intro i hi
  obtain ⟨j,h,rfl⟩ := List.mem_map.mp hi
  exact side j h

theorem checkValueEffect {p q : ℕ} (a b dead : Fin q) (ab : a≠b) (ad : a≠dead) (bd : b≠dead)
    (v dummy : Fin p) (L : List (Fin p)) (X : Word p) :
    (execute X (checkValue a b dead v dummy L) a=
      (if (L.map X).count v≤1 then a else dead)) ∧ execute X (checkValue a b dead v dummy L) dead=dead := by
  unfold checkValue
  simp only [executeAppend,latchEffect]
  constructor
  · have e : execute X (countScript a b dead v L) a=saturated a b dead ((L.map X).count v) := by
      simpa [saturated] using countExec a b dead ab ad v L X 0
    rw [e]
    generalize (L.map X).count v=k
    by_cases k₀ : k=0
    · simp [k₀,saturated,ad]
    · by_cases k₁ : k=1
      · simp [k₁,saturated,bd]
      · have hk : ¬k≤1 := by omega
        simp [saturated,k₀,k₁,hk]
  · have e := countExec a b dead ab ad v L X 2
    have g : saturated a b dead (2+(L.map X).count v)=dead := by
      rw [saturated,ite_eq_right (by omega),ite_eq_right (by omega)]
    rw [g,show saturated a b dead 2=dead by simp [saturated]] at e
    simp [e]

def checkList {p q : ℕ} (a b dead : Fin q) (dummy : Fin p) (L vals : List (Fin p)) :=
  vals.flatMap (fun v => checkValue a b dead v dummy L)

theorem checkListSpec {p q : ℕ} {S : Finset (Fin p)} (a b dead : Fin q)
    (ab : a≠b) (ad : a≠dead) (bd : b≠dead) (dummy : Fin p) (dm : dummy∈S)
    (L vals : List (Fin p)) (ls : ∀ i∈L,i∈S) :
    let M := checkList a b dead dummy L vals
    supported S M ∧ M.length=vals.length*(L.length+1) ∧
      ∀ X : Word p, execute X M dead=dead ∧
        ((∀ v∈vals,(L.map X).count v≤1) → execute X M a=a) ∧
        ((¬∀ v∈vals,(L.map X).count v≤1) → execute X M a=dead) := by
  induction vals with
  | nil =>
    refine ⟨by simp [checkList,supported],by simp [checkList],fun X => ?_⟩
    simp [checkList,execute]
  | cons v vals ih =>
    dsimp only at ih ⊢
    obtain ⟨sup,len,ef⟩ := ih
    have e : checkList a b dead dummy L (v::vals)=checkValue a b dead v dummy L++checkList a b dead dummy L vals := rfl
    rw [e]
    refine ⟨supportedAppend (checkValueSupported ls dm) sup,?_,fun X => ?_⟩
    · simp [checkValue,countScript,latch,len,Nat.succ_mul]; omega
    · obtain ⟨good,stop⟩ := checkValueEffect a b dead ab ad bd v dummy L X
      have t := ef X
      simp only [executeAppend,good,stop,t.1]
      refine ⟨trivial,?_,?_⟩
      · intro all
        have hv : (L.map X).count v≤1 := all _ (List.mem_cons_self ..)
        rw [ite_eq_left hv]
        exact t.2.1 (fun z hz => all z (List.mem_cons_of_mem _ hz))
      · intro no
        by_cases hv : (L.map X).count v≤1
        · rw [ite_eq_left hv]
          exact t.2.2 (fun p => no (fun z hz => (List.mem_cons.mp hz).elim (fun e => e.symm ▸ hv) (p z)))
        · rw [ite_eq_right hv,t.1]

theorem dedupScript {p q : ℕ} {S : Finset (Fin p)} (a b dead : Fin q)
    (ab : a≠b) (ad : a≠dead) (bd : b≠dead) (s : S.Nonempty) :
    ∃ P : Program p q,supported S P ∧ P.length≤p*(p+1) ∧
      ∀ X : Word p, execute X P dead=dead ∧ (Set.InjOn X (↑S : Set (Fin p)) → execute X P a=a) ∧
        (¬Set.InjOn X (↑S : Set (Fin p)) → execute X P a=dead) := by
  obtain ⟨v,hv⟩ := s
  let vals := (univ : Finset (Fin p)).toList
  let P := checkList a b dead v S.toList vals
  have ⟨s,len,e⟩ := checkListSpec a b dead ab ad bd v hv S.toList vals (fun _ m => mem_toList.mp m)
  refine ⟨P,s,?_,fun X => ?_⟩
  · rw [show P.length=vals.length*(S.toList.length+1) from len]
    have l : S.card≤p := by simpa using card_le_univ S
    simpa [vals] using (Nat.mul_le_mul_left p (Nat.succ_le_succ l))
  · have iff : (∀ u∈vals,(S.toList.map X).count u≤1) ↔ Set.InjOn X (↑S : Set (Fin p)) := by
      rw [show (∀ u∈vals,(S.toList.map X).count u≤1) ↔ ∀ u,(S.toList.map X).count u≤1 by simp [vals],
        ←List.nodup_iff_count_le_one,List.nodup_map_iff_inj_on]
      · simp [Set.InjOn]
      · exact Finset.nodup_toList _
    exact ⟨(e X).1,fun i => (e X).2.1 (iff.mpr i),fun i => (e X).2.2 (fun h => i (iff.mp h))⟩

theorem foldAgree {α β : Type} (L : List α) (f g : β → α → β) (a : β)
    (same : ∀ i∈L,∀ s,f s i=g s i) : L.foldl f a=L.foldl g a := by
  induction L generalizing a with
  | nil => rfl
  | cons b l ih =>
    simp only [List.foldl_cons]
    rw [same b (List.mem_cons_self ..)]
    exact ih _ (fun i m => same i (List.mem_cons_of_mem _ m))

theorem programReads {p q : ℕ} [NeZero p] (L : Program p q) (a : Fin q) (acc : Fin q → Prop)
    (D : Word p → Prop) (law : ∀ X,D X↔acc (execute X L a)) :
    reads q (L.map Prod.fst) D := by
  let dummy : Instr p q := (0,fun s _ => s)
  let item (i : ℕ) := L.getD i dummy
  refine ⟨a,fun i => (item i).2,acc,fun X => ?_⟩
  rw [law X,List.length_map]
  have listEq : (List.range L.length).map item=L := by
    apply List.ext_getElem (by simp)
    intro i hi hh
    rw [List.getElem_map,List.getElem_range]
    exact List.getD_eq_getElem L dummy hh
  have f (i : ℕ) (m : i∈List.range L.length) :
      (L.map Prod.fst).getD i 0=(item i).1 := by
    have h := List.mem_range.mp m
    rw [List.getD_eq_getElem (L.map Prod.fst) 0 (by simpa using h),List.getElem_map]
    exact congrArg Prod.fst (List.getD_eq_getElem L dummy h).symm
  have eq := foldAgree (List.range L.length)
    (fun s i => (item i).2 s (X ((L.map Prod.fst).getD i 0)))
    (fun s i => (item i).2 s (X (item i).1)) a (fun i m s => by rw [f i m])
  rw [eq]
  unfold execute
  have f' := List.foldl_map (f := item) (g := fun s (i : Instr p q) => i.2 s (X i.1))
    (l := List.range L.length) (init := a)
  rw [listEq] at f'
  rw [←f']

theorem permittedInj {q : ℕ} {U : Finset (Fin q)} {f : Fin q → Fin q} (h : permitted U f) :
    Function.Injective f := by
  rcases h with rfl|⟨a,aa,b,bb,c,cc,ab,ac,bc,rfl⟩
  · exact Function.injective_id
  · exact (show Function.LeftInverse (rotate a c b) (rotate a b c) from rotationUndo ac ab bc.symm).injective

theorem testImage {p : ℕ} {S A : Finset (Fin p)} {X : Word p}
    (inj : Set.InjOn X (↑S : Set (Fin p))) (eq : A.card=S.card) :
    testAll S.toList A X ↔ S.image X=A := by
  constructor
  · intro test
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      exact test i (mem_toList.mpr hi)
    · rw [card_image_of_injOn inj,eq]
  · intro e i hi
    exact e ▸ mem_image_of_mem X (mem_toList.mp hi)

theorem batchImage {α : Type} {p q : ℕ} {S : Finset (Fin p)}
    {L : List α} {A : α → Finset (Fin p)} (f : α → Fin q → Fin q)
    (nd : L.Nodup) (sz : ∀ i∈L,(A i).card=S.card)
    (un : ∀ i∈L,∀ j∈L,A i=A j → i=j)
    {X : Word p} (inj : Set.InjOn X (↑S : Set (Fin p))) (a : Fin q)
    {i : α} (im : i∈L) (yes : S.image X=A i) :
    actBatch S A f X L a=f i a := by
  refine batchOne _ _ _ _ _ _ nd im ((testImage inj (sz i im)).mpr yes) ?_
  intro j jm ne hj
  exact ne (un j jm i im (((testImage inj (sz j jm)).mp hj).symm.trans yes))

theorem batchNoImage {α : Type} {p q : ℕ} {S : Finset (Fin p)}
    {L : List α} {A : α → Finset (Fin p)} (f : α → Fin q → Fin q)
    (sz : ∀ i∈L,(A i).card=S.card)
    {X : Word p} (inj : Set.InjOn X (↑S : Set (Fin p))) (a : Fin q)
    (no : ¬∃ i∈L, S.image X=A i) : actBatch S A f X L a=a := by
  apply batchNone
  intro i im h
  exact no ⟨i,im,(testImage inj (sz i im)).mp h⟩

def passes {α : Type} {p q : ℕ} (S : Finset (Fin p)) (L : List α)
    (A : α → Finset (Fin p)) (K : α → Fin q) (X : Word p) (a : Fin q) :=
  Set.InjOn X (↑S : Set (Fin p)) ∧ ∃ i∈L,S.image X=A i ∧ a=K i

def gate {q : ℕ} (mark yes no a : Fin q) := if a=mark then yes else no

theorem phaseBuilder {α : Type} {p q : ℕ} {S : Finset (Fin p)} (side : S.Nonempty)
    {U V : Finset (Fin q)} (usize : 5≤U.card) (vsize : 5≤V.card)
    (a b dead : Fin q) (ab : a≠b) (ad : a≠dead) (bd : b≠dead)
    (au : a∈U) (av : a∈V) (bv : b∈V) (dv : dead∉V)
    (L : List α) (nd : L.Nodup) (A : α → Finset (Fin p)) (K : α → Fin q)
    (sz : ∀ i∈L,(A i).card=S.card) (unique : ∀ i∈L,∀ j∈L,A i=A j→i=j) (ku : ∀ i,K i∈U) :
    ∃ P : Program p q,supported S P ∧ P.length≤2*(L.length*(4*(p+1)^2))+p*(p+1)+2 ∧
      ∀ X s, (passes S L A K X s → execute X P s=a) ∧
        (¬passes S L A K X s → execute X P s=dead) := by
  classical
  have witness := side
  obtain ⟨v,vm⟩ := witness
  have mv (i : α) := moveWithin usize (ku i) au
  choose f fp fm using mv
  obtain ⟨g,gp,gm⟩ := moveWithin vsize av bv
  obtain ⟨C,Cs,Cl,Cexec⟩ := controlBatch side usize L A f (fun i _ => fp i)
  obtain ⟨B,Bs,Bl,Bexec⟩ := controlBatch side vsize L A (fun _ => g) (fun _ _ => gp)
  obtain ⟨Q,Qs,Ql,Qexec⟩ := dedupScript a b dead ab ad bd side
  let G := latch v (gate a a dead)
  let H := latch v (gate b a dead)
  have mapDead (X : Word p) : actBatch S A (fun _ => g) X L dead=dead :=
    batchFixed _ _ _ _ _ _ (fun _ _ => permittedFix gp dv)
  refine ⟨C++G++Q++B++H,?_,?_,?_⟩
  · exact supportedAppend (supportedAppend (supportedAppend (supportedAppend Cs (latchSupported vm _))
      Qs) Bs) (latchSupported vm _)
  · simp only [List.length_append]
    change C.length+1+Q.length+B.length+1≤_
    omega
  · intro X s
    let c := actBatch S A f X L s
    have eq :
        execute X (C++G++Q++B++H) s=gate b a dead (actBatch S A (fun _ => g) X L (execute X Q (gate a a dead c))) := by
      unfold G H c
      rw [executeAppend,executeAppend,executeAppend,executeAppend,latchEffect,latchEffect,Cexec,Bexec]
    have qx := Qexec X
    rw [eq]
    by_cases xi : Set.InjOn X (↑S : Set (Fin p))
    · by_cases has : ∃ i∈L,S.image X=A i
      · obtain ⟨i,im,hi⟩ := has
        have ce : c=f i s := batchImage f nd sz unique xi s im hi
        have fe : ∀ z,actBatch S A (fun _ => g) X L z=g z :=
          fun z => batchImage _ nd sz unique xi z im hi
        have pass : passes S L A K X s ↔ s=K i := by
          constructor
          · rintro ⟨_,j,jm,he,kEq⟩
            rw [unique j jm i im (he.symm.trans hi)] at kEq
            exact kEq
          · exact fun h => ⟨xi,i,im,hi,h⟩
        by_cases same : s=K i
        · have ca : c=a := ce.trans ((congrArg (f i) same).trans (fm i))
          refine ⟨fun _ => ?_,fun no => (no (pass.mpr same)).elim⟩
          rw [ca,show gate a a dead a=a by simp [gate],qx.2.1 xi,fe,gm]
          simp [gate]
        · have ca : c≠a := fun h => same (permittedInj (fp i) (ce.symm.trans (h.trans (fm i).symm)))
          refine ⟨fun t => (same (pass.mp t)).elim,fun _ => ?_⟩
          rw [show gate a a dead c=dead by simp [gate,ca],qx.1,mapDead]
          simp [gate,bd.symm]
      · refine ⟨fun t => (has (by obtain ⟨_,i,h,e,_⟩ := t; exact ⟨i,h,e⟩)).elim,fun _ => ?_⟩
        have eqB (s : Fin q) := batchNoImage (fun _ => g) sz xi s has
        rw [eqB]
        by_cases ca : c=a
        · rw [show gate a a dead c=a by simp [gate,ca],qx.2.1 xi]
          simp [gate,ab]
        · rw [show gate a a dead c=dead by simp [gate,ca],qx.1]
          simp [gate,bd.symm]
    · refine ⟨fun t => (xi t.1).elim,fun _ => ?_⟩
      by_cases ca : c=a
      · rw [show gate a a dead c=a by simp [gate,ca],qx.2.2 xi,mapDead]
        simp [gate,bd.symm]
      · rw [show gate a a dead c=dead by simp [gate,ca],qx.1,mapDead]
        simp [gate,bd.symm]

theorem imageCompl {p : ℕ} (S : Finset (Fin p)) {X : Word p} (bj : Function.Bijective X) :
    (univ\S).image X=univ\(S.image X) := by
  ext a
  constructor
  · intro h
    obtain ⟨i,hi,e⟩ := mem_image.mp h
    apply mem_sdiff.mpr
    refine ⟨mem_univ _,fun j => ?_⟩
    obtain ⟨k,ks,ek⟩ := mem_image.mp j
    have he := bj.1 (ek.trans e.symm)
    exact (mem_sdiff.mp hi).2 (he ▸ ks)
  · intro h
    obtain ⟨i,ei⟩ := bj.2 a
    refine mem_image.mpr ⟨i,mem_sdiff.mpr ⟨mem_univ _,fun hi => ?_⟩,ei⟩
    exact (mem_sdiff.mp h).2 (mem_image.mpr ⟨i,hi,ei⟩)

theorem glueInjective {p : ℕ} (S A : Finset (Fin p)) {X : Word p}
    (inJ : Set.InjOn X (↑S : Set (Fin p))) (outJ : Set.InjOn X (↑(univ\S) : Set (Fin p)))
    (iE : S.image X=A) (oE : (univ\S).image X=univ\A) : Function.Bijective X := by
  have extra (a : Fin p) (h : a∉S) : a∈univ\S := mem_sdiff.mpr ⟨mem_univ _,h⟩
  have no (x y : Fin p) (xs : x∈S) (ys : y∉S) : X x≠X y := by
    intro e
    have first : X x∈A := iE ▸ mem_image_of_mem X xs
    have second : X y∈univ\A := oE ▸ mem_image_of_mem X (extra y ys)
    exact (mem_sdiff.mp second).2 (e ▸ first)
  have inj : Function.Injective X := by
    intro i j e
    by_cases h : i∈S <;> by_cases k : j∈S
    · exact inJ h k e
    · exact (no i j h k e).elim
    · exact (no j i k h e.symm).elim
    · exact outJ (extra i h) (extra j k) e
  exact ⟨inj,Finite.injective_iff_surjective.mp inj⟩

def zeroState {q : ℕ} (hq : 6≤q) : Fin q := ⟨0,by omega⟩
def oneState {q : ℕ} (hq : 6≤q) : Fin q := ⟨1,by omega⟩
def deadState {q : ℕ} (hq : 6≤q) : Fin q := ⟨q-1,by omega⟩

theorem statesDistinct {q : ℕ} (hq : 6≤q) :
    zeroState hq≠oneState hq ∧ zeroState hq≠deadState hq ∧ oneState hq≠deadState hq := by
  refine ⟨?_,?_,?_⟩ <;> intro e <;> have h := congrArg Fin.val e <;>
    simp only [zeroState,oneState,deadState] at h <;> omega

theorem stateList {p q : ℕ} [NeZero p] {S : Finset (Fin p)} (D : Word p → Prop)
    (pre mid post : Program p q) (pu : supported (univ\S) pre) (mi : supported S mid)
    (po : supported (univ\S) post) (l : (pre++mid++post).length≤64*(q+1)^2*(p+1)^2)
    (a : Fin q) (acc : Fin q → Prop)
    (law : ∀ X,D X↔acc (execute X (pre++mid++post) a)) :
    ∃ pre mid post : List (Fin p),
      (∀ v∈pre++post,v∉S) ∧ (∀ v∈mid,v∈S) ∧
      (true=true → (pre++mid++post).length≤64*(q+1)^2*(p+1)^2) ∧
      reads q (pre++mid++post) D := by
  refine ⟨pre.map Prod.fst,mid.map Prod.fst,post.map Prod.fst,?_,?_,?_,?_⟩
  · intro v hm
    rw [←List.map_append] at hm
    obtain ⟨i,im,rfl⟩ := List.mem_map.mp hm
    exact (mem_sdiff.mp (supportedAppend pu po i im)).2
  · intro v hm
    obtain ⟨i,im,rfl⟩ := List.mem_map.mp hm
    exact mi i im
  · intro _
    simpa only [List.length_append,List.length_map] using l
  · simpa only [List.map_append] using programReads (pre++mid++post) a acc D law

set_option maxHeartbeats 1200000 in
theorem compileBank {α : Type} {p q : ℕ} [NeZero p] (hq : 6≤q)
    (S : Finset (Fin p)) (sf : S.Nonempty) (tf : (univ\S).Nonempty)
    (L : List α) (nd : L.Nodup) (A : α → Finset (Fin p)) (R : α → Fin q) (C : α → Fin (q-1))
    (sz : ∀ i∈L,(A i).card=S.card) (unique : ∀ i∈L,∀ j∈L,A i=A j→i=j)
    (distinct : ∀ i∈L,∀ j∈L,R i=R j→C i=C j→i=j) (lcap : L.length≤q*(q-1)) :
    ∃ pre mid post : List (Fin p),
      (∀ v∈pre++post,v∉S) ∧ (∀ v∈mid,v∈S) ∧
      (true=true → (pre++mid++post).length≤64*(q+1)^2*(p+1)^2) ∧
      reads q (pre++mid++post) (fun X => Function.Bijective X ∧ ∃ i∈L,S.image X=A i) := by
  classical
  let T := univ\S
  let B (i : α) := univ\A i
  let a := zeroState hq
  let b := oneState hq
  let d := deadState hq
  let U := (univ : Finset (Fin q))
  let V := U.erase d
  let col (i : α) : Fin q := ⟨(C i).val,by have := (C i).isLt; omega⟩
  obtain ⟨ab,ad,bd⟩ := statesDistinct hq
  have us : 5≤U.card := by simp [U]; omega
  have vs : 5≤V.card := by
    dsimp only [V,U]
    rw [card_erase_of_mem (mem_univ _)]
    simp
    omega
  have av : a∈V := mem_erase.mpr ⟨ad,mem_univ _⟩
  have bv : b∈V := mem_erase.mpr ⟨bd,mem_univ _⟩
  have dv : d∉V := notMem_erase _ _
  have cv (i : α) : col i∈V := by
    refine mem_erase.mpr ⟨fun e => ?_,mem_univ _⟩
    have vv := congrArg Fin.val e
    change (C i).val=q-1 at vv
    have ie := (C i).isLt
    omega
  have cc (i j : α) (eq : col i=col j) : C i=C j :=
    Fin.ext (congrArg (fun z : Fin q => z.val) eq)
  have bs (i : α) (m : i∈L) : (B i).card=T.card := by
    dsimp [B,T]
    rw [card_sdiff_of_subset (subset_univ _),card_sdiff_of_subset (subset_univ _),sz i m]
  have bu (i : α) (im : i∈L) (j : α) (jm : j∈L) (e : B i=B j) : i=j := by
    apply unique i im j jm
    ext t
    have eq := Iff.of_eq (congrArg (fun s : Finset (Fin p) => t∈s) e)
    simp only [B,mem_sdiff,mem_univ,true_and] at eq
    tauto
  have moveR (i : α) := moveWithin us (mem_univ a) (mem_univ (R i))
  choose markR pR vR using moveR
  have moveC (i : α) := moveWithin vs av (cv i)
  choose markC pC vC using moveC
  obtain ⟨P,Ps,Pl,Pe⟩ := controlBatch tf us L B markR (fun i _ => pR i)
  obtain ⟨M,Ms,Ml,Me⟩ := phaseBuilder sf us vs a b d ab ad bd (mem_univ _) av bv dv
    L nd A R sz unique (fun _ => mem_univ _)
  obtain ⟨Q,Qs,Ql,Qe⟩ := controlBatch sf vs L A markC (fun i _ => pC i)
  obtain ⟨W,Ws,Wl,We⟩ := phaseBuilder tf vs vs a b d ab ad bd av av bv dv L nd B col bs bu cv
  let mid := M++Q
  have bound : (P++mid++W).length≤64*(q+1)^2*(p+1)^2 := by
    let cap := (q+1)^2*(p+1)^2
    have lm : L.length≤(q+1)^2 := lcap.trans (by
      simpa only [pow_two] using (Nat.mul_le_mul (show q≤q+1 by omega) (show q-1≤q+1 by omega)))
    have k : L.length*(4*(p+1)^2)≤4*cap := by
      calc
        _ = 4*(L.length*(p+1)^2) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ lm)
    have s : p*(p+1)≤cap := by
      have h := Nat.mul_le_mul (show p≤p+1 by omega) (show p+1≤p+1 by rfl)
      have l : 1≤(q+1)^2 := Nat.succ_le_of_lt (by positivity)
      exact (by simpa only [pow_two] using h : p*(p+1)≤(p+1)^2).trans
        (by simpa using Nat.mul_le_mul_right ((p+1)^2) l)
    have hp : 0<cap := by dsimp [cap]; positivity
    simp only [mid,List.length_append]
    calc
      _ ≤ 64*cap := by omega
      _ = _ := by dsimp [cap]; ring
  have preGood (X : Word p) (i : α) (im : i∈L) (ti : Set.InjOn X (↑T : Set (Fin p)))
      (img : T.image X=B i) : execute X P a=R i := by
    rw [Pe,batchImage markR nd bs bu ti a im img]
    exact vR i
  have colGood (X : Word p) (i : α) (im : i∈L) (si : Set.InjOn X (↑S : Set (Fin p)))
      (img : S.image X=A i) : execute X Q a=col i := by
    rw [Qe,batchImage markC nd sz unique si a im img]
    exact vC i
  have colDead (X : Word p) : execute X Q d=d := by
    rw [Qe]
    exact batchFixed _ _ _ _ _ _ (fun i _ => permittedFix (pC i) dv)
  apply stateList _ P mid W Ps (supportedAppend Ms Qs) Ws bound a (· = a)
  intro X
  let ps := execute X P a
  let ms := execute X Q (execute X M ps)
  rw [executeAppend,executeAppend,show mid=M++Q from rfl,executeAppend]
  change (Function.Bijective X ∧ ∃ i∈L,S.image X=A i) ↔ execute X W ms=a
  constructor
  · rintro ⟨bi,i,im,img⟩
    have ti : Set.InjOn X (↑T : Set (Fin p)) := fun _ _ _ _ e => bi.1 e
    have si : Set.InjOn X (↑S : Set (Fin p)) := fun _ _ _ _ e => bi.1 e
    have ti' : T.image X=B i := by simpa only [T,B,img] using imageCompl S bi
    have p : passes S L A R X ps := ⟨si,i,im,img,preGood X i im ti ti'⟩
    have m : ms=col i := by dsimp only [ms]; rw [(Me X ps).1 p,colGood X i im si img]
    exact (We X ms).1 ⟨ti,i,im,ti',m⟩
  · intro acc
    have tp : passes T L B col X ms := by
      by_contra no
      exact ad (acc.symm.trans ((We X ms).2 no))
    obtain ⟨ti,j,jm,tj,colJ⟩ := tp
    have sp : passes S L A R X ps := by
      by_contra no
      have d' : ms=d := by dsimp only [ms]; rw [(Me X ps).2 no,colDead]
      exact dv ((colJ.symm.trans d') ▸ cv j)
    obtain ⟨si,i,im,img,rowI⟩ := sp
    have rowJ : ps=R j := preGood X j jm ti tj
    have m : ms=col i := by
      dsimp only [ms]
      rw [(Me X ps).1 ⟨si,i,im,img,rowI⟩,colGood X i im si img]
    have eq : i=j := distinct i im j jm (rowI.symm.trans rowJ) (cc i j (m.symm.trans colJ))
    subst j
    exact ⟨glueInjective S (A i) si ti img tj,i,im,img⟩

theorem smallScriptBound (p q : ℕ) : p*(p+1)≤64*(q+1)^2*(p+1)^2 := by
  have h : p*(p+1)≤(p+1)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (Nat.le_succ p)
  have k : 0<64*(q+1)^2 := by positivity
  exact h.trans (by simpa only [one_mul] using
    Nat.mul_le_mul_right ((p+1)^2) (show 1≤64*(q+1)^2 by omega))

theorem emptyMenu {p q R : ℕ} [NeZero p] (hq : 6≤q) (S : Finset (Fin p)) :
    menu q R S true (fun _ => False) := by
  refine ⟨fun _ _ => False,fun _ => ?_,fun _ => ?_⟩
  · simp
  · refine ⟨[],[],[],by simp,by simp,by simp,?_⟩
    exact ⟨zeroState hq,fun _ s _ => s,fun _ => False,fun _ => Iff.rfl⟩

theorem edgeMenu {p q R : ℕ} [NeZero p] (hq : 6≤q) (hr : 0<R)
    {S : Finset (Fin p)} (shape : S=∅ ∨ S=univ) (I : Finset (Finset (Fin p)))
    (hit : ∀ X : Word p,Function.Bijective X → S.image X∈I) :
    menu q R S true (fun X => Function.Bijective X ∧ S.image X∈I) := by
  let a := zeroState hq
  let b := oneState hq
  let d := deadState hq
  obtain ⟨ab,ad,bd⟩ := statesDistinct hq
  obtain ⟨Q,Qs,Ql,Qexec⟩ := dedupScript (S := (univ : Finset (Fin p))) a b d ab ad bd ⟨0,mem_univ _⟩
  have law (X : Word p) : Function.Bijective X ↔ execute X Q a=a := by
    have eq : Set.InjOn X (↑(univ : Finset (Fin p)) : Set (Fin p)) ↔ Function.Injective X := by
      constructor
      · intro ij u v
        exact ij (mem_univ _) (mem_univ _)
      · exact fun inj _ _ _ _ e => inj e
    by_cases h : Set.InjOn X (↑(univ : Finset (Fin p)) : Set (Fin p))
    · exact ⟨fun _ => (Qexec X).2.1 h,fun _ => ⟨eq.mp h,Finite.injective_iff_surjective.mp (eq.mp h)⟩⟩
    · exact ⟨fun no => (h (eq.mpr no.1)).elim,fun no => (ad (no.symm.trans ((Qexec X).2.2 h))).elim⟩
  refine ⟨fun _ X => Function.Bijective X,fun X => ?_,fun _ => ?_⟩
  · exact ⟨fun h => ⟨⟨0,hr⟩,h.1⟩,fun ⟨_,h⟩ => ⟨h,hit X h⟩⟩
  · rcases shape with rfl|rfl
    · have h : supported (univ\∅) Q := by simpa using Qs
      refine stateList _ Q [] [] h (by simp [supported]) (by simp [supported]) ?_ a (· = a) ?_
      · simpa only [List.append_nil] using Ql.trans (smallScriptBound p q)
      · simpa only [List.append_nil] using law
    · refine stateList _ [] Q [] (by simp [supported]) Qs (by simp [supported]) ?_ a (· = a) ?_
      · simpa only [List.append_nil,List.nil_append] using Ql.trans (smallScriptBound p q)
      · simpa only [List.append_nil,List.nil_append] using law

set_option maxHeartbeats 900000 in
theorem menuUpper {p q R : ℕ} [NeZero p] (hq : 6≤q) (S : Finset (Fin p))
    (I : Finset (Finset (Fin p))) (shape : ∀ A∈I,A.card=S.card)
    (bound : I.card≤R*(q*(q-1))) :
    menu q R S true (fun X => Function.Bijective X ∧ S.image X∈I) := by
  classical
  by_cases empty : I=∅
  · have eq : (fun X : Word p => Function.Bijective X ∧ S.image X∈I)=(fun _ => False) := by
      funext X
      simp [empty]
    rw [eq]
    exact emptyMenu hq S
  have non : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr empty
  have rp : 0<R := by
    by_contra hn
    have h : R=0 := by omega
    rw [h,zero_mul] at bound
    exact (by have := card_pos.mpr non; omega)
  by_cases outerSides : S.Nonempty ∧ (univ\S).Nonempty
  · let slot := Fin R × Fin q × Fin (q-1)
    have cardSlot : Fintype.card ↥I≤Fintype.card slot := by
      simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,slot] using bound
    let e : ↥I ↪ slot := ((Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb cardSlot)).trans
      (Fintype.equivFin slot).symm.toEmbedding
    let bank (j : Fin R) := (univ : Finset ↥I).filter (fun i => (e i).1=j)
    let tags (j : Fin R) := (bank j).toList
    have members (j : Fin R) (i : ↥I) : i∈tags j ↔ (e i).1=j := by
      simp [tags,bank]
    have distinct (j : Fin R) (a : ↥I) (am : a∈tags j) (b : ↥I) (bm : b∈tags j)
        (row : (e a).2.1=(e b).2.1) (col : (e a).2.2=(e b).2.2) : a=b := by
      apply e.inj'
      exact Prod.ext (((members j a).mp am).trans ((members j b).mp bm).symm) (Prod.ext row col)
    have size (j : Fin R) : (tags j).length≤q*(q-1) := by
      let r (i : ↥(bank j)) := (e i.val).2
      have inj : Function.Injective r := by
        intro i l eq
        apply Subtype.ext
        exact distinct j i.val (mem_toList.mpr i.property) l.val (mem_toList.mpr l.property)
          (congrArg Prod.fst eq) (congrArg Prod.snd eq)
      have h := Fintype.card_le_of_injective r inj
      simpa [tags,Fintype.card_coe,Fintype.card_prod] using h
    refine ⟨fun j X => Function.Bijective X ∧ ∃ i∈tags j,S.image X=i.val,fun X => ?_,fun j => ?_⟩
    · constructor
      · rintro ⟨b,mem⟩
        let i : ↥I := ⟨S.image X,mem⟩
        exact ⟨(e i).1,b,i,(members _ i).mpr rfl,rfl⟩
      · rintro ⟨j,b,i,_,eq⟩
        exact ⟨b,eq.symm ▸ i.property⟩
    · exact compileBank hq S outerSides.1 outerSides.2 (tags j) (Finset.nodup_toList _)
        Subtype.val (fun i => (e i).2.1) (fun i => (e i).2.2)
        (fun i _ => shape i.val i.property) (fun i _ j _ => Subtype.ext) (distinct j) (size j)
  · have bounds : S=∅ ∨ S=univ := by
      by_cases ss : S.Nonempty
      · right
        have h : ¬(univ\S).Nonempty := fun a => outerSides ⟨ss,a⟩
        have eq := Finset.not_nonempty_iff_eq_empty.mp h
        exact subset_antisymm (subset_univ _) (sdiff_eq_empty_iff_subset.mp eq)
      · exact .inl (Finset.not_nonempty_iff_eq_empty.mp ss)
    apply edgeMenu hq rp bounds I
    intro X bx
    obtain ⟨A,am⟩ := non
    have z := shape A am
    rcases bounds with rfl|rfl
    · have e : A=∅ := card_eq_zero.mp (by simpa using z)
      simpa [e] using am
    · have e : A=univ := eq_of_subset_of_card_le (subset_univ _) (by rw [z])
      have v : univ.image X=(univ : Finset (Fin p)) := by
        ext a
        simp only [mem_univ,iff_true]
        obtain ⟨v,hv⟩ := bx.2 a
        exact mem_image.mpr ⟨v,mem_univ _,hv⟩
      simpa only [e,v] using am

theorem relaxMenu {p q R : ℕ} [NeZero p] {S : Finset (Fin p)} {D : Word p → Prop}
    (m : menu q R S true D) : menu q R S false D := by
  obtain ⟨P,u,all⟩ := m
  refine ⟨P,u,fun j => ?_⟩
  obtain ⟨pre,mid,post,o,i,_,r⟩ := all j
  exact ⟨pre,mid,post,o,i,(fun h => by cases h),r⟩

theorem complete {p : ℕ} [NeZero p] (F : Word p → Prop) (phys : ∀ x,F x ↔ ¬Function.Injective x)
    (q R : ℕ) (S : Finset (Fin p)) (B : Finset (Word p)) (hq : 6≤q)
    (perm : ∀ X∈B,Function.Bijective X) :
    let I := B.image (fun X => S.image X)
    ((∃ D : Word p → Prop, menu q R S false D ∧ (∀ X∈B,D X) ∧ (∀ X,D X→¬F X)) ↔
      I.card≤R*(q*(q-1))) ∧
      (I.card≤R*(q*(q-1)) → menu q R S true (fun X => Function.Bijective X ∧ S.image X∈I)) := by
  classical
  dsimp only
  let I := B.image (fun X => S.image X)
  have upper : I.card≤R*(q*(q-1)) → menu q R S true (fun X => Function.Bijective X ∧ S.image X∈I) := by
    apply menuUpper hq
    intro A m
    obtain ⟨X,h,e⟩ := mem_image.mp m
    rw [←e,card_image_of_injective _ (perm X h).1]
  refine ⟨⟨?_,?_⟩,upper⟩
  · rintro ⟨D,m,cover,sound⟩
    exact menuLower hq perm m cover sound (fun x => (phys x).mpr)
  · intro l
    refine ⟨_,relaxMenu (upper l),fun X h => ⟨perm X h,mem_image_of_mem _ h⟩,fun X h f => ?_⟩
    exact (phys X).mp f h.1.1

def step (a b : Fin 3) : ℤ := if (a.val+1)%3=b.val then 1 else -1

theorem stepCong {a b : Fin 3} (ne : a≠b) :
    step a b ≡ (b.val:ℤ)-(a.val:ℤ) [ZMOD 3] := by
  fin_cases a <;> fin_cases b <;> revert ne <;> decide

theorem stepBound (a b : Fin 3) : -1≤step a b ∧ step a b≤1 := by unfold step; split <;> omega

theorem stepParity (a b : Fin 3) : step a b ≡ 1 [ZMOD 2] := by unfold step; split <;> decide

theorem stepReverse {a b : Fin 3} (h : a≠b) : step b a= -step a b := by
  fin_cases a <;> fin_cases b <;> revert h <;> decide

abbrev Rail := {ab : Fin 3 × Fin 3 // ab.1 ≠ ab.2}

def inner (s : Rail) := s.val.1
def outer (s : Rail) := s.val.2
def baseRail : Rail := ⟨(0,1),by decide⟩
def topRail : Rail := ⟨(1,0),by decide⟩

def bothLegal (a b : Rail) := inner a≠inner b ∧ outer a≠outer b

theorem railEq {a b : Rail} (x : inner a=inner b) (y : outer a=outer b) : a=b :=
  Subtype.ext (Prod.ext x y)

def bottom (h i : ℕ) := 1+i*(h+1)
abbrev C (m h : ℕ) := Fin 5 → Fin (bottom h m+1) → Fin 3

def col {m h : ℕ} (c : C m h) (x y : ℕ) := c (Fin.ofNat 5 x) (Fin.ofNat (bottom h m+1) y)
def live (m h x y : ℕ) := ∀ i<m, ¬(x=2 ∧ bottom h i<y ∧ y<bottom h i+h)

def validPaint {m h : ℕ} (c : C m h) :=
  ∀ x ≤ 4, ∀ y ≤ bottom h m,
    (¬live m h x y → col c x y=0) ∧
    (live m h x y → (x<4 → live m h (x+1) y → col c x y≠col c (x+1) y) ∧
      (y<bottom h m → live m h x (y+1) → col c x y≠col c x (y+1)))

def border {m h : ℕ} (c : C m h) :=
  ∀ x≤4, x≠2 →
    let b : Fin 3 := if x=0 ∨ x=4 then 1 else 0
    let u : Fin 3 := if x=0 ∨ x=4 then 0 else 1
    col c x 0=u ∧ col c x (bottom h m)=b ∧
      ∀ i<m, col c x (bottom h i)=b ∧ col c x (bottom h i+h)=u

def rise {m h : ℕ} (c : C m h) (y : ℕ) :=
  (∑ x ∈ range 2, (step (col c (1+x) y) (col c (2+x) y) -
    step (col c (1+x) (y+h)) (col c (2+x) (y+h)))) +
  (∑ j ∈ range h, (step (col c 3 (y+j)) (col c 3 (y+j+1)) -
    step (col c 1 (y+j)) (col c 1 (y+j+1))))

def admissibleBoard {m n : ℕ} [NeZero m] (w : Fin m → Fin (2*n)) (t : Fin (2*n)) (c : C m (3*n)) :=
  validPaint c ∧ border c ∧ ∀ i<m,
    rise c (bottom (3*n) i) % (6*((2*n:ℕ):ℤ)) =
      (6*((n:ℤ)-(w (Fin.ofNat m i)).val+(t.val:ℤ))) % (6*((2*n:ℕ):ℤ))

def physical {m n : ℕ} [NeZero m] (w : Fin m → Fin (2*n)) :=
  ∃ (c : C m (3*n)) (t : Fin (2*n)),admissibleBoard w t c

theorem bottomStep (h i : ℕ) : bottom h (i+1)=bottom h i+h+1 := by unfold bottom; ring

theorem bottomMono (h : ℕ) : Monotone (bottom h) := by
  intro i j le
  unfold bottom
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _

theorem bottomLt {h i j : ℕ} (ij : i<j) : bottom h i+h<bottom h j := by
  have e := bottomMono h (show i+1≤j by omega)
  rw [bottomStep] at e
  omega

theorem bottomBound {m h i : ℕ} (hi : i<m) (j : ℕ) (hj : j≤h) :
    bottom h i+j<bottom h m := by have := bottomLt (h := h) hi; omega

theorem everyRow {m h y : ℕ} (hy : y≤bottom h m) :
    y=0 ∨ y=bottom h m ∨ ∃ (i : Fin m) (j : Fin (h+1)), y=bottom h i.val+j.val := by
  by_cases z : y=0
  · exact .inl z
  by_cases t : y=bottom h m
  · exact .inr (.inl t)
  right
  right
  let a := (y-1)/(h+1)
  let b := (y-1)%(h+1)
  have hb : b<h+1 := Nat.mod_lt _ (by omega)
  have e := Nat.mod_add_div (y-1) (h+1)
  change b+(h+1)*a=y-1 at e
  rw [Nat.mul_comm (h+1) a] at e
  have ha : a<m := by
    by_contra hn
    have a' : m≤a := by omega
    have g := Nat.mul_le_mul_right (h+1) a'
    unfold bottom at hy t
    omega
  exact ⟨⟨a,ha⟩,⟨b,hb⟩,by change y=bottom h a+b; unfold bottom; omega⟩

theorem rowUnique {m h : ℕ} (i k : Fin m) (j l : Fin (h+1))
    (eq : bottom h i.val+j.val=bottom h k.val+l.val) : i=k ∧ j=l := by
  have ji := j.isLt
  have li := l.isLt
  by_cases s : i=k
  · subst k
    exact ⟨rfl,Fin.ext (by omega)⟩
  · rcases lt_or_gt_of_ne s with q|q
    · have h := bottomLt (h := h) (show i.val < k.val from q)
      omega
    · have h := bottomLt (h := h) (show k.val < i.val from q)
      omega

theorem noHoleColumn {m h x y : ℕ} (nx : x≠2) : live m h x y :=
  fun _ _ z => nx z.1

theorem holeRow {m h : ℕ} (i : Fin m) (j : Fin (h+1)) :
    live m h 2 (bottom h i.val+j.val) ↔ j.val=0 ∨ j.val=h := by
  have ih := i.isLt
  have jh := j.isLt
  constructor
  · intro l
    have z := l i.val ih
    omega
  · intro j' k hk ba
    rcases lt_trichotomy k i.val with ko|ko|ko
    · have v := bottomLt (h := h) ko
      omega
    · subst k
      omega
    · have v := bottomLt (h := h) ko
      omega

theorem outsideHoles {m h : ℕ} : live m h 2 0 ∧ live m h 2 (bottom h m) := by
  constructor
  · intro i hi q
    have := q.2.1
    omega
  · intro i hi q
    have n := bottomLt (h := h) hi
    omega

theorem borderInner {m h : ℕ} {c : C m h} (hc : border c) (i : ℕ) (hi : i<m) :
    col c 1 (bottom h i)=0 ∧ col c 3 (bottom h i)=0 ∧
      col c 1 (bottom h i+h)=1 ∧ col c 3 (bottom h i+h)=1 := by
  have a := (hc 1 (by decide) (by decide)).2.2 i hi
  have b := (hc 3 (by decide) (by decide)).2.2 i hi
  exact ⟨a.1,b.1,a.2,b.2⟩

theorem bareRise {m h : ℕ} {c : C m h} (hc : border c) (hl : validPaint c)
    (i : ℕ) (hi : i<m) :
    rise c (bottom h i) =
      (∑ j ∈ range h, step (col c 3 (bottom h i+j)) (col c 3 (bottom h i+j+1))) -
      (∑ j ∈ range h, step (col c 1 (bottom h i+j)) (col c 1 (bottom h i+j+1))) := by
  obtain ⟨l,r,lt,rt⟩ := borderInner hc i hi
  let a (j : ℕ) := col c 2 (bottom h i+j)
  have z (j : ℕ) (hj : j≤h) (ep : j=0 ∨ j=h) :
      col c 1 (bottom h i+j)≠a j := by
    have ev := bottomBound hi j hj
    have h2 := (holeRow (⟨i,hi⟩ : Fin m) (⟨j,by omega⟩ : Fin (h+1))).mpr ep
    exact ((hl 1 (by decide) (bottom h i+j) ev.le).2 (noHoleColumn (by decide))).1 (by decide) h2
  have nb := z 0 (Nat.zero_le _) (.inl rfl)
  have nt := z h le_rfl (.inr rfl)
  have qb : step (col c 2 (bottom h i)) (col c 1 (bottom h i)) =
      -step (col c 1 (bottom h i)) (col c 2 (bottom h i)) := stepReverse (by simpa [a] using nb)
  have qt : step (col c 2 (bottom h i+h)) (col c 1 (bottom h i+h)) =
      -step (col c 1 (bottom h i+h)) (col c 2 (bottom h i+h)) := stepReverse nt
  have r₀ := r.trans l.symm
  have r₁ := rt.trans lt.symm
  unfold rise
  rw [show (2:ℕ)=Nat.succ 1 by rfl,sum_range_succ]
  simp only [sum_range_one,Nat.add_zero,show (1:ℕ)+1=2 by rfl,show (2:ℕ)+1=3 by rfl,
    r₀,r₁,qb,qt,sum_sub_distrib]
  ring

def laneSum (c : ℕ → Fin 3) (k : ℕ) := ∑ j∈range k,step (c j) (c (j+1))

theorem laneFacts (c : ℕ → Fin 3) (k : ℕ) (proper : ∀ i<k,c i≠c (i+1)) :
    -(k:ℤ)≤laneSum c k ∧ laneSum c k≤(k:ℤ) ∧
    (laneSum c k ≡ (k:ℤ) [ZMOD 2]) ∧ (laneSum c k ≡ ((c k).val:ℤ)-((c 0).val:ℤ) [ZMOD 3]) := by
  induction k with
  | zero => simp [laneSum,Int.ModEq]
  | succ k ih =>
    obtain ⟨low,high,two,three⟩ := ih (fun i hi => proper i (by omega))
    have sd := stepBound (c k) (c (k+1))
    have a := two.add (stepParity (c k) (c (k+1)))
    have b := three.add (stepCong (proper k (by omega)))
    change -(↑(k+1):ℤ) ≤ laneSum c (k+1) ∧ _
    have eq : laneSum c (k+1)=laneSum c k+step (c k) (c (k+1)) := sum_range_succ ..
    rw [eq]
    refine ⟨by omega,by omega,by simpa using a,?_⟩
    convert b using 1
    ring

theorem laneIndex {n : ℕ} (c : ℕ → Fin 3) (proper : ∀ i<3*n,c i≠c (i+1))
    (lo : c 0=0) (hi : c (3*n)=1) :
    ∃ j : Fin n,laneSum c (3*n)=6*(j.val:ℤ)-3*(n:ℤ)+4 := by
  obtain ⟨l,u,two,three⟩ := laneFacts c (3*n) proper
  rw [hi,lo] at three
  change laneSum c (3*n) % 3=1 at three
  unfold Int.ModEq at two
  push_cast at l u two
  let z := (laneSum c (3*n)+3*(n:ℤ)-4)/6
  have z₁ : 0≤z := by dsimp [z]; omega
  have z₂ : z<(n:ℤ) := by dsimp [z]; omega
  exact ⟨⟨z.toNat,by omega⟩,by dsimp [z] at *; omega⟩

theorem scaleSix (a b p : ℤ) :
    (6*a≡6*b [ZMOD 6*p]) ↔ (a≡b [ZMOD p]) := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp h
    apply Int.modEq_iff_dvd.mpr
    refine ⟨k,?_⟩
    have eq : 6*(b-a)=6*(p*k) := by linear_combination hk
    omega
  · intro h
    exact h.mul_left'

def residue {n : ℕ} (k : ℕ) [NeZero n] : Fin n := Fin.ofNat n k

theorem residueEq {n k : ℕ} [NeZero n] (h : k<n) : residue k = (⟨k,h⟩ : Fin n) :=
  Fin.ext (Nat.mod_eq_of_lt h)

def streetOk (h : ℕ) (f : Fin (h+1) → Rail) :=
  f 0=baseRail ∧ f (Fin.last h)=topRail ∧
    ∀ j<h, bothLegal (f (residue j)) (f (residue (j+1)))

abbrev Street (h : ℕ) := {f : Fin (h+1) → Rail // streetOk h f}

def streetWind {h : ℕ} (s : Street h) :=
  laneSum (fun j => inner (s.val (residue j))) h

def hue (a : ℕ) : Fin 3 := Fin.ofNat 3 a

theorem hueNePlus {a r : ℕ} (r₁ : 1≤r) (r₂ : r≤2) : hue a≠hue (a+r) := by
  intro e
  have eq := congrArg Fin.val e
  change a%3=(a+r)%3 at eq
  omega

theorem hueStep (a : ℕ) (r : Fin 2) :
    step (hue a) (hue (a+(r.val+1))) = (if r.val=0 then 1 else -1) := by
  have rl := r.isLt
  unfold step
  change (if (a%3+1)%3=(a+(r.val+1))%3 then (1:ℤ) else -1) = _
  split <;> split <;> omega

def hueRail (a : ℕ) : Rail := ⟨(hue a,hue (a+1)),hueNePlus (by omega) (by omega)⟩

theorem hueBase (a : ℕ) (z : a%3=0) : hueRail a=baseRail := by
  apply railEq <;> apply Fin.ext
  · exact z
  · change (a+1)%3=1; omega

theorem hueRailNePlus (a r : ℕ) (lo : 1≤r) (hi : r≤2) :
    bothLegal (hueRail a) (hueRail (a+r)) := by
  refine ⟨hueNePlus lo hi,?_⟩
  change hue (a+1)≠hue (a+r+1)
  rw [show a+r+1=(a+1)+r by omega]
  exact hueNePlus lo hi

def railTrace (n a t : ℕ) :=
  if t<3*n then hueRail (t+(t-a)) else topRail

theorem traceEnds {n : ℕ} (j : Fin n) :
    railTrace n (3*j.val+1) 0=baseRail ∧
      railTrace n (3*j.val+1) (3*n-1)=baseRail ∧
      railTrace n (3*j.val+1) (3*n)=topRail := by
  have h := j.isLt
  have hi : 0<3*n := by omega
  refine ⟨?_,?_,?_⟩
  · rw [railTrace,ite_eq_left hi]
    simpa only [Nat.zero_sub,Nat.add_zero] using hueBase 0 rfl
  · rw [railTrace,ite_eq_left (by omega)]
    apply hueBase
    omega
  · rw [railTrace,ite_eq_right (by omega)]

theorem traceStep {n a t : ℕ} (h : t+1<3*n) :
    bothLegal (railTrace n a t) (railTrace n a (t+1)) ∧
      step (inner (railTrace n a t)) (inner (railTrace n a (t+1))) =
        (if t<a then 1 else -1) := by
  rw [railTrace,railTrace,ite_eq_left (by omega : t<3*n),ite_eq_left h]
  by_cases ha : t<a
  · have eq : t+1+(t+1-a)=(t+(t-a))+1 := by omega
    rw [eq,ite_eq_left ha]
    exact ⟨hueRailNePlus _ 1 (by omega) (by omega),hueStep _ 0⟩
  · have eq : t+1+(t+1-a)=(t+(t-a))+2 := by omega
    rw [eq,ite_eq_right ha]
    exact ⟨hueRailNePlus _ 2 (by omega) (by omega),hueStep _ 1⟩

theorem traceLast {n : ℕ} (j : Fin n) :
    bothLegal (railTrace n (3*j.val+1) (3*n-1)) (railTrace n (3*j.val+1) (3*n)) ∧
      step (inner (railTrace n (3*j.val+1) (3*n-1))) (inner (railTrace n (3*j.val+1) (3*n)))=1 := by
  rw [(traceEnds j).2.1,(traceEnds j).2.2]
  exact ⟨⟨by decide,by decide⟩,by decide⟩

theorem traceWind {n : ℕ} (j : Fin n) :
    laneSum (fun t => inner (railTrace n (3*j.val+1) t)) (3*n)=6*(j.val:ℤ)-3*(n:ℤ)+4 := by
  let a := 3*j.val+1
  let c (t : ℕ) := inner (railTrace n a t)
  have hub := j.isLt
  have front (k : ℕ) (hk : k<3*n) :
      laneSum c k = if k≤a then (k:ℤ) else 2*(a:ℤ)-(k:ℤ) := by
    induction k with
    | zero => simp [laneSum]
    | succ k ih =>
      have ei : laneSum c (k+1)=laneSum c k+step (c k) (c (k+1)) := sum_range_succ ..
      have ste := (traceStep (a := a) hk).2
      change step (c k) (c (k+1))=(if k<a then 1 else -1) at ste
      rw [ei,ih (by omega),ste]
      split <;> split <;> split <;> omega
  have last : (3*n-1)+1=3*n := by omega
  have ei : laneSum c ((3*n-1)+1)=laneSum c (3*n-1)+step (c (3*n-1)) (c ((3*n-1)+1)) :=
    sum_range_succ ..
  have se : step (c (3*n-1)) (c (3*n))=1 := (traceLast j).2
  have f := front (3*n-1) (by omega)
  rw [last,f,ite_eq_right (by dsimp [a]; omega),se] at ei
  change laneSum c (3*n)=_
  have Z : ((3*n-1:ℕ):ℤ)=3*(n:ℤ)-1 := by omega
  have ac : (a:ℤ)=3*(j.val:ℤ)+1 := by dsimp [a]
  rw [Z,ac] at ei
  omega

def chargeStreet {n : ℕ} (j : Fin n) : Street (3*n) :=
  ⟨fun i => railTrace n (3*j.val+1) i.val,by
    refine ⟨(traceEnds j).1,(traceEnds j).2.2,fun t ht => ?_⟩
    rw [residueEq (show t<3*n+1 by omega),residueEq (show t+1<3*n+1 by omega)]
    change bothLegal (railTrace n (3*j.val+1) t) (railTrace n (3*j.val+1) (t+1))
    by_cases h : t+1<3*n
    · exact (traceStep h).1
    · have eq : t=3*n-1 := by omega
      rw [eq,show (3*n-1)+1=3*n by omega]
      exact (traceLast j).1⟩

theorem chargeWind {n : ℕ} (j : Fin n) :
    streetWind (chargeStreet j)=6*(j.val:ℤ)-3*(n:ℤ)+4 := by
  rw [←traceWind j]
  unfold streetWind laneSum
  apply sum_congr rfl
  intro i hi
  have lt := mem_range.mp hi
  dsimp only
  rw [residueEq (show i<3*n+1 by omega),residueEq (show i+1<3*n+1 by omega)]
  rfl

abbrev Row (m h : ℕ) := Bool ⊕ (Fin m × Fin (h+1))

def rowVal {m h : ℕ} (a : Row m h) : Fin (bottom h m+1) := match a with
  | Sum.inl false => ⟨0,by unfold bottom; omega⟩
  | Sum.inl true => Fin.last (bottom h m)
  | Sum.inr (i,j) => ⟨bottom h i.val + j.val,
    Nat.lt_succ_of_lt (bottomBound i.isLt j.val (Nat.le_of_lt_succ j.isLt))⟩

theorem rowValInj {m h : ℕ} : Function.Injective (rowVal (m := m) (h := h)) := by
  intro a b eq
  have ep := congrArg Fin.val eq
  rcases a with a|⟨a,j⟩ <;> rcases b with b|⟨b,k⟩
  · cases a <;> cases b <;> try rfl
    · change 0=bottom h m at ep
      unfold bottom at ep
      omega
    · change bottom h m=0 at ep
      unfold bottom at ep
      omega
  · have hy := bottomBound b.isLt k.val (Nat.le_of_lt_succ k.isLt)
    cases a
    · change 0=bottom h b.val+k.val at ep
      unfold bottom at ep
      omega
    · change bottom h m=bottom h b.val+k.val at ep
      omega
  · have hy := bottomBound a.isLt j.val (Nat.le_of_lt_succ j.isLt)
    cases b
    · change bottom h a.val+j.val=0 at ep
      unfold bottom at ep
      omega
    · change bottom h a.val+j.val=bottom h m at ep
      omega
  · have he := rowUnique a b j k ep
    exact congrArg Sum.inr (Prod.ext he.1 he.2)

theorem rowValOnto {m h : ℕ} : Function.Surjective (rowVal (m := m) (h := h)) := by
  intro a
  rcases everyRow (Nat.le_of_lt_succ a.isLt) with h0|h1|⟨i,j,hj⟩
  · exact ⟨Sum.inl false,Fin.ext h0.symm⟩
  · exact ⟨Sum.inl true,Fin.ext h1.symm⟩
  · exact ⟨Sum.inr (i,j),Fin.ext hj.symm⟩

noncomputable def rowMap (m h : ℕ) : Row m h ≃ Fin (bottom h m+1) :=
  Equiv.ofBijective rowVal ⟨rowValInj,rowValOnto⟩

theorem rowInverse {m h : ℕ} (a : Row m h) : (rowMap m h).symm (rowVal a)=a :=
  (rowMap m h).symm_apply_apply a

def rowRail {m h : ℕ} (S : Fin m → Street h) : Row m h → Rail
  | Sum.inl false => topRail
  | Sum.inl true => baseRail
  | Sum.inr (i,j) => (S i).val j

def rowMiddle {m h : ℕ} : Row m h → Fin 3
  | Sum.inl false => 0
  | Sum.inl true => 1
  | Sum.inr (_,j) => if j.val=0 then 1 else 0

def rowHue (l r : Rail) (c : Fin 3) (x : Fin 5) : Fin 3 :=
  if x.val=0 then outer l else if x.val=1 then inner l else if x.val=2 then c
  else if x.val=3 then inner r else outer r

noncomputable def fillBoard {m h : ℕ} (L R : Fin m → Street h) : C m h :=
  fun x y => let a := (rowMap m h).symm y; rowHue (rowRail L a) (rowRail R a) (rowMiddle a) x

theorem fillAt {m h : ℕ} (L R : Fin m → Street h) (r : Row m h) (x : ℕ) (hx : x<5) :
    col (fillBoard L R) x (rowVal r).val= rowHue (rowRail L r) (rowRail R r) (rowMiddle r) ⟨x,hx⟩ := by
  have eqFin : Fin.ofNat (bottom h m+1) (rowVal r).val=rowVal r :=
    Fin.ext (Nat.mod_eq_of_lt (rowVal r).isLt)
  have eqx : Fin.ofNat 5 x=(⟨x,hx⟩ : Fin 5) := Fin.ext (Nat.mod_eq_of_lt hx)
  simp only [col,fillBoard,eqFin,eqx,rowInverse]

theorem fillL0 {m h : ℕ} (L R : Fin m → Street h) (r : Row m h) :
    col (fillBoard L R) 0 (rowVal r).val=outer (rowRail L r) := fillAt L R r 0 (by decide)

theorem fillL1 {m h : ℕ} (L R : Fin m → Street h) (r : Row m h) :
    col (fillBoard L R) 1 (rowVal r).val=inner (rowRail L r) := fillAt L R r 1 (by decide)

theorem fillMid {m h : ℕ} (L R : Fin m → Street h) (r : Row m h) :
    col (fillBoard L R) 2 (rowVal r).val=rowMiddle r := fillAt L R r 2 (by decide)

theorem fillR3 {m h : ℕ} (L R : Fin m → Street h) (r : Row m h) :
    col (fillBoard L R) 3 (rowVal r).val=inner (rowRail R r) := fillAt L R r 3 (by decide)

theorem fillR4 {m h : ℕ} (L R : Fin m → Street h) (r : Row m h) :
    col (fillBoard L R) 4 (rowVal r).val=outer (rowRail R r) := fillAt L R r 4 (by decide)

theorem atFirst {m h : ℕ} (i : Fin m) : (rowVal (Sum.inr (i,(0:Fin (h+1))))).val=bottom h i.val := by
  change bottom h i.val+0=_
  omega

theorem atLast {m h : ℕ} (i : Fin m) : (rowVal (Sum.inr (i,Fin.last h))).val=bottom h i.val+h := rfl

theorem railFirst {m h : ℕ} (L : Fin m → Street h) (i : Fin m) :
    rowRail L (Sum.inr (i,(0:Fin (h+1))))=baseRail := (L i).property.1

theorem railLast {m h : ℕ} (L : Fin m → Street h) (i : Fin m) :
    rowRail L (Sum.inr (i,Fin.last h))=topRail := (L i).property.2.1

theorem centerFirst {m h : ℕ} (i : Fin m) :
    rowMiddle (Sum.inr (i,(0:Fin (h+1))))=1 := by simp [rowMiddle]

theorem centerLast {m h : ℕ} (hh : 0<h) (i : Fin m) :
    rowMiddle (Sum.inr (i,Fin.last h))=0 := by simp [rowMiddle,hh.ne']

theorem rowCase {m h : ℕ} (y : ℕ) (hy : y≤bottom h m) :
    ∃ r : Row m h, (rowVal r).val=y := by
  obtain ⟨r,rr⟩ := rowValOnto (⟨y,by omega⟩ : Fin (bottom h m+1))
  exact ⟨r,congrArg Fin.val rr⟩

theorem rowLiveZero {m h : ℕ} (a : Row m h)
    (no : ¬live m h 2 (rowVal a).val) : rowMiddle a=0 := by
  rcases a with b|⟨i,j⟩
  · cases b
    · exact (no outsideHoles.1).elim
    · exact (no outsideHoles.2).elim
  · have ne : j.val≠0 := fun h => no ((holeRow i j).mpr (.inl h))
    simp [rowMiddle,ne]

theorem middleDiff {m h : ℕ} (hh : 0<h) (T : Fin m → Street h) (a : Row m h)
    (ok : live m h 2 (rowVal a).val) : rowMiddle a≠inner (rowRail T a) := by
  rcases a with b|⟨i,j⟩
  · cases b
    · change (0:Fin 3)≠1; decide
    · change (1:Fin 3)≠0; decide
  · rcases (holeRow i j).mp ok with h₀|hj
    · have eq : j=0 := Fin.ext h₀
      subst j
      rw [centerFirst,railFirst]
      decide
    · have eq : j=Fin.last h := Fin.ext hj
      subst j
      rw [centerLast hh,railLast]
      decide

theorem fillBorder {m h : ℕ} (L R : Fin m → Street h) : border (fillBoard L R) := by
  intro x hx nx
  have dis : x=0 ∨ x=1 ∨ x=3 ∨ x=4 := by omega
  have q (r : Row m h) (a : Rail) (hl : rowRail L r=a) (hr : rowRail R r=a) :
      col (fillBoard L R) x (rowVal r).val=if x=0 ∨ x=4 then outer a else inner a := by
    rcases dis with rfl|rfl|rfl|rfl
    · exact (fillL0 L R r).trans (congrArg outer hl)
    · exact (fillL1 L R r).trans (congrArg inner hl)
    · exact (fillR3 L R r).trans (congrArg inner hr)
    · exact (fillR4 L R r).trans (congrArg outer hr)
  refine ⟨q (Sum.inl false) topRail rfl rfl,q (Sum.inl true) baseRail rfl rfl,fun i hi => ?_⟩
  let j : Fin m := ⟨i,hi⟩
  have p := q (Sum.inr (j,0)) baseRail (railFirst L j) (railFirst R j)
  have s := q (Sum.inr (j,Fin.last h)) topRail (railLast L j) (railLast R j)
  rw [atFirst] at p
  rw [atLast] at s
  exact ⟨p,s⟩

theorem stepRows {m h y : ℕ} (hy : y<bottom h m) :
    (∃ k≤m,y=k*(h+1)) ∨ ∃ (i : Fin m) (j : Fin (h+1)),
      j.val<h ∧ y=(rowVal (Sum.inr (i,j))).val := by
  rcases everyRow hy.le with h0|h1|⟨i,j,e⟩
  · exact .inl ⟨0,by omega,by simpa using h0⟩
  · omega
  · by_cases d : j.val<h
    · exact .inr ⟨i,j,d,e⟩
    · have q : y=bottom h i.val+h := by have := j.isLt; omega
      left
      refine ⟨i.val+1,i.isLt,?_⟩
      rw [q]
      unfold bottom
      ring

theorem seamEndRows {m h k : ℕ} (km : k≤m) :
    (k*(h+1)=0 ∨ ∃ i<m, k*(h+1)=bottom h i+h) ∧
      (bottom h k=bottom h m ∨ ∃ i<m, bottom h k=bottom h i) := by
  constructor
  · by_cases s : k=0
    · exact .inl (by simp [s])
    · refine .inr ⟨k-1,by omega,?_⟩
      have e : k-1+1=k := by omega
      have q := bottomStep h (k-1)
      rw [e] at q
      unfold bottom at q ⊢
      omega
  · by_cases s : k=m
    · exact .inl (by rw [s])
    · exact .inr ⟨k,by omega,rfl⟩

theorem fillSeam {m h k x : ℕ} (hh : 0<h) (L R : Fin m → Street h) (km : k≤m) (hx : x≤4) :
    col (fillBoard L R) x (k*(h+1))≠col (fillBoard L R) x (bottom h k) := by
  obtain ⟨u,v⟩ := seamEndRows (h := h) km
  by_cases a : x=2
  · subst x
    have a₀ : col (fillBoard L R) 2 (k*(h+1))=0 := by
      rcases u with e|⟨i,hi,e⟩
      · rw [e]
        exact fillMid L R (Sum.inl false)
      · let j : Fin m := ⟨i,hi⟩
        have g := fillMid L R (Sum.inr (j,Fin.last h))
        rw [atLast,centerLast hh] at g
        exact e.symm ▸ g
    have a₁ : col (fillBoard L R) 2 (bottom h k)=1 := by
      rcases v with e|⟨i,hi,e⟩
      · rw [e]
        exact fillMid L R (Sum.inl true)
      · let j : Fin m := ⟨i,hi⟩
        have g := fillMid L R (Sum.inr (j,0))
        rw [atFirst,centerFirst] at g
        exact e.symm ▸ g
    rw [a₀,a₁]
    decide
  · have p := fillBorder L R x hx a
    let up : Fin 3 := if x=0 ∨ x=4 then 0 else 1
    let down : Fin 3 := if x=0 ∨ x=4 then 1 else 0
    have b₀ : col (fillBoard L R) x (k*(h+1))=up := by
      rcases u with e|⟨i,hi,e⟩
      · rw [e]; exact p.1
      · rw [e]; exact (p.2.2 i hi).2
    have b₁ : col (fillBoard L R) x (bottom h k)=down := by
      rcases v with e|⟨i,hi,e⟩
      · rw [e]; exact p.2.1
      · rw [e]; exact (p.2.2 i hi).1
    rw [b₀,b₁]
    unfold up down
    split <;> simp_all

theorem fillLegal {m h : ℕ} (hh : 2≤h) (L R : Fin m → Street h) :
    validPaint (fillBoard L R) := by
  intro x hx y hy
  obtain ⟨a,ae⟩ := rowCase y hy
  refine ⟨?_,fun l => ⟨?_,?_⟩⟩
  · intro l
    have eq : x=2 := by by_contra n; exact l (noHoleColumn n)
    subst x
    rw [←ae,fillMid]
    exact rowLiveZero a (ae ▸ l)
  · intro xx ll
    rw [←ae] at l ll ⊢
    have cases : x=0 ∨ x=1 ∨ x=2 ∨ x=3 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · rw [fillL0,fillL1]
      exact (rowRail L a).property.symm
    · rw [fillL1,fillMid]
      exact (middleDiff (by omega) L a ll).symm
    · rw [fillMid,fillR3]
      exact middleDiff (by omega) R a l
    · rw [fillR3,fillR4]
      exact (rowRail R a).property
  · intro ylt next
    rcases stepRows ylt with ⟨k,km,e⟩|⟨i,j,jh,e⟩
    · rw [e,show k*(h+1)+1=bottom h k by unfold bottom; ring]
      exact fillSeam (by omega) L R km hx
    · let k : Fin (h+1) := ⟨j.val+1,by omega⟩
      have e' : y+1=(rowVal (Sum.inr (i,k))).val := by
        change y+1=bottom h i.val+(j.val+1)
        change y=bottom h i.val+j.val at e
        omega
      have xne : x≠2 := by
        intro hx
        subst x
        rw [e] at l
        rw [e'] at next
        have p := (holeRow i j).mp l
        have q := (holeRow i k).mp next
        change j.val+1=0 ∨ j.val+1=h at q
        omega
      have resj : residue j.val=j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
      have resk : residue (j.val+1)=k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
      have l' : bothLegal ((L i).val j) ((L i).val k) := by
        have leg := (L i).property.2.2 j.val jh
        rwa [resj,resk] at leg
      have r' : bothLegal ((R i).val j) ((R i).val k) := by
        have leg := (R i).property.2.2 j.val jh
        rwa [resj,resk] at leg
      have link : (rowVal (Sum.inr (i,j))).val+1=(rowVal (Sum.inr (i,k))).val :=
        (congrArg (·+1) e).symm.trans e'
      rw [e,link]
      have d : x=0 ∨ x=1 ∨ x=3 ∨ x=4 := by omega
      rcases d with rfl|rfl|rfl|rfl
      · rw [fillL0,fillL0]; exact l'.2
      · rw [fillL1,fillL1]; exact l'.1
      · rw [fillR3,fillR3]; exact r'.1
      · rw [fillR4,fillR4]; exact r'.2

theorem filledRise {m h : ℕ} (hh : 2≤h) (L R : Fin m → Street h) (i : Fin m) :
    rise (fillBoard L R) (bottom h i.val)=streetWind (R i)-streetWind (L i) := by
  rw [bareRise (fillBorder L R) (fillLegal hh L R) i.val i.isLt]
  have a (k : ℕ) (hk : k≤h) :
      col (fillBoard L R) 3 (bottom h i.val+k)=inner ((R i).val (residue k)) := by
    have u := fillR3 L R (.inr (i,⟨k,by omega⟩))
    rw [residueEq (show k<h+1 by omega)]
    exact u
  have b (k : ℕ) (hk : k≤h) :
      col (fillBoard L R) 1 (bottom h i.val+k)=inner ((L i).val (residue k)) := by
    have u := fillL1 L R (.inr (i,⟨k,by omega⟩))
    rw [residueEq (show k<h+1 by omega)]
    exact u
  unfold streetWind laneSum
  congr 1 <;> apply sum_congr rfl <;> intro k hk <;> have t := mem_range.mp hk
  · dsimp only
    rw [Nat.add_assoc,a k (by omega),a (k+1) (by omega)]
  · dsimp only
    rw [Nat.add_assoc,b k (by omega),b (k+1) (by omega)]

theorem chargeCriterion {n : ℕ} (x t : Fin (2*n)) :
    (∃ i j : Fin n,(j.val:ℤ)-(i.val:ℤ) ≡ (n:ℤ)-(x.val:ℤ)+(t.val:ℤ) [ZMOD ((2*n:ℕ):ℤ)]) ↔ x≠t := by
  have xp := x.isLt
  have tp := t.isLt
  have n₀ : 0<(n:ℤ) := by omega
  push_cast
  constructor
  · rintro ⟨i,j,e⟩ rfl
    have ip := i.isLt
    have jp := j.isLt
    obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp e
    by_cases h : k≤0
    · have b : (2*(n:ℤ))*k≤0 := by
        simpa using mul_le_mul_of_nonneg_left h (show 0≤2*(n:ℤ) by omega)
      omega
    · have b : 2*(n:ℤ)≤(2*(n:ℤ))*k := by
        simpa using mul_le_mul_of_nonneg_left (show 1≤k by omega) (show 0≤2*(n:ℤ) by omega)
      omega
  · intro h
    have ne : x.val≠t.val := fun e => h (Fin.ext e)
    let d : ℤ := if x.val<t.val then (t.val:ℤ)-(x.val:ℤ)-(n:ℤ) else (n:ℤ)-(x.val:ℤ)+(t.val:ℤ)
    have db : -(n:ℤ)<d ∧ d<(n:ℤ) := by dsimp only [d]; split <;> omega
    let i : Fin n := ⟨(-d).toNat,by omega⟩
    let j : Fin n := ⟨d.toNat,by omega⟩
    have eq : (j.val:ℤ)-(i.val:ℤ)=d := by dsimp [i,j]; omega
    refine ⟨i,j,?_⟩
    rw [eq]
    apply Int.modEq_iff_dvd.mpr
    by_cases xt : x.val<t.val
    · exact ⟨1,by simp [d,xt]; ring⟩
    · exact ⟨0,by simp [d,xt]⟩

theorem knownCharge {m n : ℕ} [NeZero m] {w : Fin m → Fin (2*n)} {t : Fin (2*n)}
    {c : C m (3*n)} (ok : admissibleBoard w t c) (i : Fin m) :
    ∃ a b : Fin n,(b.val:ℤ)-(a.val:ℤ) ≡ (n:ℤ)-(w i).val+(t.val:ℤ) [ZMOD ((2*n:ℕ):ℤ)] := by
  let g (x : ℕ) (j : ℕ) := col c x (bottom (3*n) i.val+j)
  have good (x : ℕ) (x₄ : x≤4) (x₂ : x≠2) (lo : g x 0=0) (hi : g x (3*n)=1) :
      ∃ j : Fin n,laneSum (g x) (3*n)=6*(j.val:ℤ)-3*(n:ℤ)+4 := by
    apply laneIndex (g x) _ lo hi
    intro j jh
    have hb := bottomBound i.isLt j (by omega : j≤3*n)
    have x' := ((ok.1 x x₄ _ hb.le).2 (noHoleColumn x₂)).2 hb (noHoleColumn x₂)
    simpa [g,Nat.add_assoc] using x'
  obtain ⟨l,r,l',r'⟩ := borderInner ok.2.1 i.val i.isLt
  obtain ⟨a,ha⟩ := good 1 (by decide) (by decide) (by simpa [g] using l) l'
  obtain ⟨b,hb⟩ := good 3 (by decide) (by decide) (by simpa [g] using r) r'
  have br : rise c (bottom (3*n) i.val)=laneSum (g 3) (3*n)-laneSum (g 1) (3*n) := by
    rw [bareRise ok.2.1 ok.1 _ i.isLt]
    simp only [laneSum,g,Nat.add_assoc]
  have riseEq : rise c (bottom (3*n) i.val)=6*((b.val:ℤ)-(a.val:ℤ)) := by
    rw [br,ha,hb]
    ring
  have tested := ok.2.2 i.val i.isLt
  have conv : Fin.ofNat m i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [riseEq,conv] at tested
  exact ⟨a,b,(scaleSix _ _ _).mp tested⟩

theorem constructBoard {m n : ℕ} [NeZero m] (hn : 0<n)
    (w : Fin m → Fin (2*n)) (t : Fin (2*n)) (missing : ∀ i,t≠w i) :
    ∃ c : C m (3*n), admissibleBoard w t c := by
  classical
  have ex (i : Fin m) := (chargeCriterion (w i) t).mpr (missing i).symm
  choose a b eq using ex
  let L (i : Fin m) := chargeStreet (a i)
  let R (i : Fin m) := chargeStreet (b i)
  have ht : 2≤3*n := by omega
  refine ⟨fillBoard L R,fillLegal ht L R,fillBorder L R,fun j jh => ?_⟩
  let i : Fin m := ⟨j,jh⟩
  have r : rise (fillBoard L R) (bottom (3*n) j)=streetWind (chargeStreet (b i))-streetWind (chargeStreet (a i)) :=
    filledRise ht L R i
  rw [chargeWind,chargeWind] at r
  have s : rise (fillBoard L R) (bottom (3*n) j)=6*((b i).val-(a i).val : ℤ) := by
    rw [r]; ring
  rw [s,show Fin.ofNat m j=i from Fin.ext (Nat.mod_eq_of_lt jh)]
  exact (scaleSix _ _ _).mpr (eq i)

theorem physicalIff {n : ℕ} [NeZero (2*n)] (hn : 0<n) (x : Word (2*n)) :
    physical x ↔ ¬Function.Injective x := by
  classical
  constructor
  · rintro ⟨c,t,ok⟩ inj
    obtain ⟨i,hi⟩ := (Finite.injective_iff_surjective.mp inj) t
    exact ((chargeCriterion _ _).mp (knownCharge ok i)) hi
  · intro h
    have ns : ¬Function.Surjective x := fun s => h (Finite.injective_iff_surjective.mpr s)
    unfold Function.Surjective at ns
    push Not at ns
    obtain ⟨t,mt⟩ := ns
    obtain ⟨c,ok⟩ := constructBoard hn x t (fun i => (mt i).symm)
    exact ⟨c,t,ok⟩

theorem stepUnder (a b : Fin 3) (d : Decidable ((a.val+1)%3=b.val)) :
    @ite ℤ ((a.val+1)%3=b.val) d 1 (-1) = step a b :=
  congrArg (fun D => @ite ℤ ((a.val+1)%3=b.val) D 1 (-1)) (Subsingleton.elim _ _)

end PEqualNP.Outside.L_lib_3107_aux

open PEqualNP.Outside.L_lib_3107_aux

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 2000 in
theorem PEqualNP.Outside.L_lib_3107 :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  ∀ k : Nat,
  let n := k+1
  let p := 2*n
  let m := p
  let V := Fin m
  let h := 3*n
  let bottom := fun (i : Nat) => 1+i*(h+1)
  let fits := fun (holes : Nat) (names : Nat → Nat) =>
    let Y := bottom holes
    let live := fun (x y : Nat) => ∀ i < holes, ¬ (x=2 ∧ bottom i < y ∧ y < bottom i+h)
    let step := fun (a b : Fin 3) => if (a.val+1) % 3 = b.val then (1 : Int) else -1
    let ok := fun (f : Fin 5 → Fin (Y+1) → Fin 3) (name : Nat → Nat) (t : Nat) =>
      let c := fun (x y : Nat) => f (Fin.ofNat 5 x) (Fin.ofNat (Y+1) y)
      (∀ x ≤ 4, ∀ y ≤ Y,
        (¬ live x y → c x y = 0) ∧
        (live x y → (x < 4 → live (x+1) y → c x y ≠ c (x+1) y) ∧
          (y < Y → live x (y+1) → c x y ≠ c x (y+1)))) ∧
      (∀ x ≤ 4, x ≠ 2 →
        let b : Fin 3 := if x=0 ∨ x=4 then 1 else 0
        let u : Fin 3 := if x=0 ∨ x=4 then 0 else 1
        c x 0 = u ∧ c x Y = b ∧ ∀ i < holes, c x (bottom i) = b ∧ c x (bottom i+h) = u) ∧
      (∀ i < holes,
        let y := bottom i
        let rise := (∑ x ∈ Finset.range 2, (step (c (1+x) y) (c (2+x) y) -
            step (c (1+x) (y+h)) (c (2+x) (y+h)))) +
          (∑ j ∈ Finset.range h, (step (c 3 (y+j)) (c 3 (y+j+1)) -
            step (c 1 (y+j)) (c 1 (y+j+1))))
        rise % (6*(p : Int)) = (6*((n : Int) - (name i : Int) + (t : Int))) % (6*(p : Int)))
    ∃ (f : Fin 5 → Fin (Y+1) → Fin 3) (t : Fin p), ok f names t.val
  let F := fun (x : V → Fin p) => fits m (fun i => (x (Fin.ofNat m i)).val)
  let Word := V → Fin p
  let reads := fun (q : Nat) (route : List V) (D : Word → Prop) =>
    ∃ (start : Fin q) (stepAt : Nat → Fin q → Fin p → Fin q) (reject : Fin q → Prop),
      ∀ x : Word, D x ↔ reject ((List.range route.length).foldl
        (fun a j => stepAt j a (x (route.getD j 0))) start)
  let menu := fun (q R : Nat) (S : Finset V) (limited : Bool) (D : Word → Prop) =>
    ∃ P : Fin R → Word → Prop,
      (∀ x, D x ↔ ∃ j, P j x) ∧
      ∀ j, ∃ pre mid post : List V,
        (∀ v ∈ pre ++ post, v ∉ S) ∧ (∀ v ∈ mid, v ∈ S) ∧
        (limited = true → (pre ++ mid ++ post).length ≤ 64*(q+1)^2*(p+1)^2) ∧
        reads q (pre ++ mid ++ post) (P j)
  ∀ (q R : Nat) (S : Finset V) (B : Finset Word), 6 ≤ q →
    (∀ x ∈ B, Function.Bijective x) →
    let images := B.image (fun x => S.image x)
    let cap := R*(q*(q-1))
    ( (∃ D : Word → Prop, menu q R S false D ∧
         (∀ x ∈ B, D x) ∧ (∀ x, D x → ¬ F x)) ↔ images.card ≤ cap ) ∧
    (images.card ≤ cap →
      menu q R S true (fun x => Function.Bijective x ∧ S.image x ∈ images)) := by
  intro k n p m V h bot fits F Word sread smenu q R S B hq perm images cap
  have phys (x : Word) : F x ↔ ¬Function.Injective x := by
    refine Iff.trans ?_ (physicalIff (n := k+1) (by omega) x)
    unfold physical admissibleBoard
    dsimp only [F,fits,bot,h,m,p,n,V]
    refine exists_congr fun f => exists_congr fun t => and_congr Iff.rfl (and_congr ?_ ?_)
    · unfold border
      refine forall_congr' fun a => forall_congr' fun _ => forall_congr' fun _ => ?_
      dsimp only [col,bottom]
      by_cases he : a=0 ∨ a=4
      · simp only [he,ite_true]
      · simp only [he,ite_false]
    · refine forall_congr' fun i => forall_congr' fun _ => ?_
      unfold rise
      dsimp only [col,bottom]
      simp only [stepUnder]
  have out := complete (p := 2*(k+1)) F phys q R S B hq perm
  unfold menu reads at out
  dsimp only at out
  dsimp only [smenu,sread,images,cap]
  convert out using 1
  congr!
  apply imp_congr <;> congr! <;> apply Subsingleton.elim
