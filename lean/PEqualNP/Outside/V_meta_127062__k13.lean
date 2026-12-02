import PEqualNP.Defs
/- SPDX-License-Identifier: Apache-2.0. Packed checker reference: @odinfree, PR #139348. -/
namespace PEqualNP.Outside.V_meta_127062__k13_aux
def a6 (packed width index:Nat):Nat :=
 (packed>>>(width*index))&&&((1<<<width) - 1)
def i6 (parentWidth width packed index:Nat):Nat×Nat :=
 let entry:=a6 packed width index
 (entry&&&((1<<<parentWidth) - 1),entry>>>parentWidth)
def N (start count:Nat) (check:Nat->Bool):Bool :=
 (Nat.rec (motive:=fun _=>Nat->Bool) (fun _=>true)
  (fun _ next i=>check i&&next (i+1)) count) start
theorem y8 {start count i:Nat} {check:Nat->Bool}
  (h:N start count check=true) (lo:start<=i) (hi:i < start+count) :
  check i=true:=by
 induction count generalizing start with
 | zero=>omega
 | succ count ih =>
  change (check start&&N (start+1) count check)=true at h
  rcases Bool.and_eq_true_iff.mp h with ⟨here,rest⟩
  by_cases eq:i=start
  . simpa [eq] using here
  . exact ih rest (by omega) (by omega)
theorem c6 {start left right:Nat} {check:Nat->Bool}
  (a:N start left check=true)
  (b:N (start+left) right check=true) :
  N start (left+right) check=true:=by
 induction left generalizing start with
 | zero=>simpa using b
 | succ left ih =>
  rw [Nat.succ_add]
  change (check start&&N (start+1) (left+right) check)=true
  change (check start&&N (start+1) left check)=true at a
  rcases Bool.and_eq_true_iff.mp a with ⟨here,rest⟩
  exact Bool.and_eq_true_iff.mpr ⟨here,ih rest (by
   simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using b)⟩
def T (base:List Nat) (token:Nat):List Nat :=
 List.rec (motive:=fun _=>Nat->List Nat) (fun _=>[])
  (fun word _ next bits =>
   let tail:=next (bits>>>1)
   if bits&&&1==0 then tail else word::tail) base token
def l3 (base:List Nat) (fuel token:Nat):(Nat×List Nat×List (Nat×Nat×Nat)) :=
 (fuel,T base token,[])
def a0 (w:Nat) (ws:List Nat):List Nat :=
 List.rec [w] (fun a tail next=>if w<=a then w::a::tail else a::next) ws
def e5 (mask token:Nat) (state:(Nat×List Nat×List (Nat×Nat×Nat))):Option (Nat×List Nat×List (Nat×Nat×Nat)) :=
 let (fuel,ws,history):=state
 let keep:=token % 4
 let op:=(token/4) % 3
 let a:=token/(4*3*64)
 let b:=(token/(4*3)) % 64
 if fuel==0||b>=ws.length||(if op==2 then a != b||keep>=2 else a>=b) then none
 else
  let x:=ws.getD a 0
  let y:=ws.getD b 0
  let w:=if op==0 then x&&&y else if op==1 then x|||y else mask^^^x
  if w==0||w==mask||ws.contains w then none
  else
   let rest:=if keep.testBit 0 then ws else ws.erase x
   let rest:=if op==2||keep.testBit 1 then rest else rest.erase y
   some (fuel - 1,a0 w rest,(w,x,y)::history)
def f0 (a b op keep:Nat):Nat:=((a*64+b)*3+op)*4+keep
def Y (mask word:Nat):Bool :=
 let v:=word&&&mask
 v==0||v==mask
def V (mask:Nat) (words:List Nat):Nat :=
 List.rec 0 (fun word _ count=>if Y mask word then count+1 else count) words
def d4 (mask:Nat) (bank:List Nat) (w:Nat):Bool :=
 w==0||w==mask||bank.contains w
def K (mask:Nat) (bank:List Nat) (word:Nat):Prop :=
 word=0\/word=mask\/word ∈ bank
def j3 (mask:Nat) (bank:List Nat) (out:Nat):Prop :=
 (∃ a,K mask bank a/\out=mask^^^a) \/
 (∃ a b,K mask bank a/\K mask bank b /\
  (out=a&&&b\/out=a|||b))
def d7 (mask:Nat) (roots:List Nat):List Nat->Prop
 | []=>True
 | w::ws=>j3 mask roots w/\d7 mask (w::roots) ws
def M (mask:Nat) (roots:List Nat) (target:Nat) (minimum:Nat):Prop :=
 ∀ values,d7 mask roots values ->
  K mask (values++roots) target->minimum<=values.length
def j5 (bounds:List (Nat×List Nat×Nat×Nat)):Prop :=
 ∀ bound ∈ bounds,M bound.1 bound.2.1 bound.2.2.2 bound.2.2.1
theorem Fd (mask:Nat) (word:Nat):word&&&mask&&&mask=word&&&mask:=by
 simp
theorem Fr {mask cut:Nat} (submask:mask&&&cut=cut)
  {roots:List Nat} {out:Nat} (gate:j3 mask roots out) :
  j3 cut (roots.map (·&&&cut)) (out&&&cut):=by
 have av {word:Nat} (ha:K mask roots word) :
   K cut (roots.map (·&&&cut)) (word&&&cut):=by
  rcases ha with rfl | rfl | hm
  . exact Or.inl (by simp)
  . exact Or.inr (Or.inl submask)
  . exact Or.inr (Or.inr (List.mem_map_of_mem hm))
 rcases gate with ⟨a,ha,rfl⟩ | ⟨a,b,ha,hb,eq | eq⟩
 . refine Or.inl ⟨a&&&cut,av ha,?_⟩
   apply Nat.eq_of_testBit_eq
   intro i
   have cutAt:=congrArg (fun n:Nat=>n.testBit i) submask
   simp only [Nat.testBit_and,Nat.testBit_xor] at cutAt ⊢
   cases h:cut.testBit i
   . simp
   . simp [h] at cutAt
     simp [cutAt]
 . subst out
   refine Or.inr ⟨a&&&cut,b&&&cut,av ha,av hb,Or.inl ?_⟩
   apply Nat.eq_of_testBit_eq
   intro i
   simp only [Nat.testBit_and]
   cases cut.testBit i <;> simp
 . subst out
   refine Or.inr ⟨a&&&cut,b&&&cut,av ha,av hb,Or.inr ?_⟩
   apply Nat.eq_of_testBit_eq
   intro i
   simp only [Nat.testBit_and,Nat.testBit_or]
   cases cut.testBit i <;> simp
theorem g5 {mask:Nat} {small big:List Nat} {w:Nat}
  (sub:∀ x ∈ small,K mask big x)
  (av:K mask small w):K mask big w:=by
 rcases av with rfl | rfl | h
 . exact Or.inl rfl
 . exact Or.inr (Or.inl rfl)
 . exact sub w h
theorem W7 {mask:Nat} {small big:List Nat} {out:Nat}
  (sub:∀ x ∈ small,K mask big x)
  (gate:j3 mask small out):j3 mask big out:=by
 rcases gate with ⟨a,ha,rfl⟩ | ⟨a,b,ha,hb,eq⟩
 . exact Or.inl ⟨a,g5 sub ha,rfl⟩
 . exact Or.inr ⟨a,b,g5 sub ha,g5 sub hb,eq⟩
theorem G {bound:(Nat×List Nat×Nat×Nat)} {bounds:List (Nat×List Nat×Nat×Nat)}
  (old:j5 bounds)
  (new:M bound.1 bound.2.1 bound.2.2.2 bound.2.2.1) :
  j5 (bound::bounds):=by
 intro x h
 rcases List.mem_cons.mp h with rfl | h
 . exact new
 . exact old _ h
def j2 (i j:Nat) (word:Nat):Prop :=
 word.testBit i=word.testBit j
theorem Hm {m n:Nat} (f:Nat->Nat)
  (zero:f 0=0) (ones:f m=n)
  (invert:∀ a,f (m^^^a)=n^^^f a)
  (meet:∀ a b,f (a&&&b)=f a&&&f b)
  (join:∀ a b,f (a|||b)=f a|||f b)
  {roots:List Nat} {bank:List Nat}
  (supply:∀ v ∈ roots,K n bank (f v))
  {values:List Nat} (h:d7 m roots values) :
  d7 n bank (values.map f):=by
 have av {bank roots:List Nat} {v:Nat}
   (src:∀ v ∈ roots,K n bank (f v))
   (h:K m roots v):K n bank (f v):=by
  rcases h with rfl | rfl | hv
  . exact Or.inl zero
  . exact Or.inr (Or.inl ones)
  . exact src _ hv
 induction values generalizing roots bank with
 | nil=>trivial
 | cons v vs ih =>
  refine ⟨?_,ih ?_ h.2⟩
  . rcases h.1 with ⟨a,ha,eq⟩ | ⟨a,b,ha,hb,eq | eq⟩
    . exact Or.inl ⟨f a,av supply ha,eq ▸ invert a⟩
    . exact Or.inr ⟨f a,f b,av supply ha,av supply hb,Or.inl (eq ▸ meet a b)⟩
    . exact Or.inr ⟨f a,f b,av supply ha,av supply hb,Or.inr (eq ▸ join a b)⟩
  . intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    . exact Or.inr (Or.inr List.mem_cons_self)
    . exact g5 (fun x hx=>Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)
theorem Ih {m n:Nat} (f:Nat->Nat)
  (zero:f 0=0) (ones:f m=n)
  (invert:∀ a,f (m^^^a)=n^^^f a)
  (meet:∀ a b,f (a&&&b)=f a&&&f b)
  (join:∀ a b,f (a|||b)=f a|||f b)
  {roots bank:List Nat} {goal:Nat} {minimum:Nat}
  (supply:∀ v ∈ roots,K n bank (f v))
  (bound:M n bank (f goal) minimum) :
  M m roots goal minimum:=by
 intro values build hit
 suffices K n (values.map f++bank) (f goal) by
  simpa using bound (values.map f) (Hm f zero ones invert meet join supply build) this
 rcases hit with rfl | rfl | mem
 . exact Or.inl zero
 . exact Or.inr (Or.inl ones)
 . rcases List.mem_append.mp mem with hv | hr
   . exact Or.inr (Or.inr (List.mem_append_left _ (List.mem_map_of_mem hv)))
   . exact g5 (fun w hw=>Or.inr (Or.inr (List.mem_append_right _ hw))) (supply _ hr)
theorem Eu {mask:Nat} {small big values:List Nat}
  (supply:∀ w ∈ small,K mask big w) (build:d7 mask small values) :
  d7 mask big values:=by
 induction values generalizing small big with
 | nil=>trivial
 | cons v vs ih =>
  refine ⟨W7 supply build.1,ih ?_ build.2⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl | hw
  . exact Or.inr (Or.inr List.mem_cons_self)
  . exact g5 (fun x hx=>Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)
def a5 (mask word:Nat):Prop:=word≠0/\word≠mask
def F (isOr:Bool) (a b:Nat):Nat :=
 if isOr then a|||b else a&&&b
theorem B3 (d:Bool) (a b:Nat):F d a b=F d b a:=by
 cases d <;> simp [F,Nat.land_comm,Nat.lor_comm]
variable {mask:Nat} {target:Nat}
def LiveWord (mask:Nat) (target:Nat):Nat->Nat->Finset (Nat)->Prop
 | 0,t,S=>t=0/\S={target}/\a5 mask target
 | k+1,t,S =>
  (∃ (u:Nat) (U:Finset (Nat)) (a:Nat),t=u+1/\S=insert a U/\a5 mask a /\
   (mask^^^a) ∉ insert a U/\LiveWord mask target k u (insert ((mask^^^a)) U)) \/
  (∃ (U:Finset (Nat)) (a b:Nat) (d:Bool),S=insert a (insert b U)/\a5 mask a/\a5 mask b/\a≠b /\
   F d a b ∉ insert a (insert b U)/\LiveWord mask target k t (insert (F d a b) U))
theorem LiveWord.stop {target:Nat} (hp:a5 mask target):LiveWord mask target 0 0 {target}:=⟨rfl,rfl,hp⟩
theorem LiveWord.unary {target:Nat} {k t:Nat} {U:Finset (Nat)} {a:Nat} (ha:a5 mask a)
  (hfresh:(mask^^^a) ∉ insert a U) (tail:LiveWord mask target k t (insert ((mask^^^a)) U)) :
  LiveWord mask target (k+1) (t+1) (insert a U) :=
 Or.inl ⟨t,U,a,rfl,rfl,ha,hfresh,tail⟩
theorem LiveWord.binary {target:Nat} {k t:Nat} {U:Finset (Nat)} {a b:Nat} {d:Bool}
  (ha:a5 mask a) (hb:a5 mask b) (hab:a≠b)
  (hfresh:F d a b ∉ insert a (insert b U)) (tail:LiveWord mask target k t (insert (F d a b) U)) :
  LiveWord mask target (k+1) t (insert a (insert b U)) :=
 Or.inr ⟨U,a,b,d,rfl,ha,hb,hab,hfresh,tail⟩
theorem LiveWord.ind {target:Nat} {motive:∀ (k t:Nat) (S:Finset (Nat)),LiveWord mask target k t S->Prop}
  (stop:∀ (hp:a5 mask target),motive 0 0 {target} (LiveWord.stop hp))
  (unary:∀ {k t:Nat} {U:Finset (Nat)} {a:Nat} (ha:a5 mask a)
   (hfresh:(mask^^^a) ∉ insert a U) (tail:LiveWord mask target k t (insert ((mask^^^a)) U)),
   motive k t (insert ((mask^^^a)) U) tail->motive (k+1) (t+1) (insert a U) (LiveWord.unary ha hfresh tail))
  (binary:∀ {k t:Nat} {U:Finset (Nat)} {a b:Nat} {d:Bool}
   (ha:a5 mask a) (hb:a5 mask b) (hab:a≠b)
   (hfresh:F d a b ∉ insert a (insert b U)) (tail:LiveWord mask target k t (insert (F d a b) U)),
   motive k t (insert (F d a b) U) tail ->
   motive (k+1) t (insert a (insert b U)) (LiveWord.binary ha hb hab hfresh tail))
  {k t:Nat} {S:Finset (Nat)} (h:LiveWord mask target k t S):motive k t S h:=by
 induction k generalizing t S with
 | zero =>
  obtain ⟨rfl,rfl,hp⟩:=h
  exact stop hp
 | succ k ih =>
  rcases h with ⟨u,U,a,rfl,rfl,ha,hf,tail⟩ | ⟨U,a,b,d,rfl,ha,hb,hab,hf,tail⟩
  . exact unary ha hf tail (ih tail)
  . exact binary ha hb hab hf tail (ih tail)
theorem F2 {k t S} (h:LiveWord mask target k t S):∀ a ∈ S,a5 mask a:=by
 induction h using LiveWord.ind with
 | stop hp=>simpa using hp
 | unary ha hf _ ih=>simpa using And.intro ha (fun a h=>ih a (Finset.mem_insert_of_mem h))
 | binary ha hb hab hf _ ih =>
  simp only [Finset.forall_mem_insert]
  exact ⟨ha,hb,fun a h=>ih a (Finset.mem_insert_of_mem h)⟩
theorem l9 {k t S} (h:LiveWord mask target k t S):t<=k/\S.card+t<=k+1:=by
 induction h using LiveWord.ind with
 | stop hp=>simp
 | @unary k t U a ha hf _ ih =>
  have hu:(mask^^^a) ∉ U:=fun hm=>hf (Finset.mem_insert_of_mem hm)
  rw [Finset.card_insert_of_notMem hu] at ih
  have hc:=Finset.card_insert_le a U
  exact ⟨by omega,by omega⟩
 | @binary k t U a b d ha hb hab hf _ ih =>
  have hu:F d a b ∉ U:=fun hm=>hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
  rw [Finset.card_insert_of_notMem hu] at ih
  have h1:=Finset.card_insert_le (a:=a) (s:=insert b U)
  have h2:=Finset.card_insert_le (a:=b) (s:=U)
  exact ⟨by omega,by omega⟩
def f5 (mask:Nat) (ws:List Nat) (w:Nat):Prop :=
 w ∈ ws\/¬a5 mask w
def W4 (mask:Nat) (ws:List Nat) (w:Nat):Prop :=
 (∃ a ∈ ws,a5 mask a/\w=mask^^^a) \/
 ∃ d a b,a ∈ ws/\b ∈ ws/\a5 mask a/\a5 mask b /\
  a≠b/\w=F d a b
theorem Ij {w:List (Nat)} {z:Nat} {k t S} (h:LiveWord mask target k t S)
  (hz:f5 mask w z\/W4 mask w z) (sub:∀ a ∈ S,a ∈ w++[z]) :
  ∃ k' t' S',k'<=k+1/\LiveWord mask target k' t' S'/\∀ a ∈ S',a ∈ w:=by
 by_cases hm:z ∈ S
 . by_cases hw:z ∈ w
   . refine ⟨k,t,S,by omega,h,?_⟩
     intro a ha
     have hu:a ∈ w\/a=z:=by simpa using sub a ha
     rcases hu with hu | rfl
     . exact hu
     . exact hw
   . have hp:=F2 h z hm
     rcases hz with hr | (⟨a,ha,hp',eq⟩ | ⟨d,a,b,ha,hb,pa,pb,hab,eq⟩)
     . exact False.elim ((hr.resolve_left hw) hp)
     . subst z
       let U:=S.erase ((mask^^^a))
       have ht:LiveWord mask target k t (insert ((mask^^^a)) U):=by simpa [U,Finset.insert_erase hm] using h
       have hu:∀ v ∈ U,v ∈ w:=by
        intro v hv
        obtain ⟨hne,hm⟩:=Finset.mem_erase.mp hv
        simpa [hne] using sub v hm
       have hf:(mask^^^a) ∉ insert a U:=by
        intro hh
        rcases Finset.mem_insert.mp hh with eq | u
        . exact hw (eq.symm ▸ ha)
        . exact hw (hu _ u)
       exact ⟨_,_,_,Nat.le_refl _,LiveWord.unary hp' hf ht,by simpa using And.intro ha hu⟩
     . subst z
       let U:=S.erase (F d a b)
       have ht:LiveWord mask target k t (insert (F d a b) U):=by simpa [U,Finset.insert_erase hm] using h
       have hu:∀ v ∈ U,v ∈ w:=by
        intro v hv
        obtain ⟨hne,hm⟩:=Finset.mem_erase.mp hv
        simpa [hne] using sub v hm
       have hf:F d a b ∉ insert a (insert b U):=by
        intro hh
        rcases Finset.mem_insert.mp hh with eq | u
        . exact hw (eq.symm ▸ ha)
        rcases Finset.mem_insert.mp u with eq | u
        . exact hw (eq.symm ▸ hb)
        . exact hw (hu _ u)
       exact ⟨_,_,_,Nat.le_refl _,LiveWord.binary pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
 . refine ⟨k,t,S,by omega,h,?_⟩
   intro a ha
   have hn:a≠z:=fun hh=>hm (hh ▸ ha)
   simpa [hn] using sub a ha
def E (mask word:Nat):Prop:=word&&&mask=word
theorem r5 {bank:List Nat} {word:Nat}
  (all:∀ w ∈ bank,E mask w) (aw:K mask bank word) :
  E mask word:=by
 rcases aw with rfl | rfl | hw
 . simp [E]
 . simp [E]
 . exact all _ hw
theorem C0 {bank:List Nat} {out:Nat}
  (all:∀ w ∈ bank,E mask w) (g:j3 mask bank out) :
  E mask out:=by
 rcases g with ⟨a,ha,rfl⟩ | ⟨a,b,ha,hb,ea | ea⟩
 . have h:=Fr (mask:=mask) (cut:=mask) (by simp)
    (roots:=bank) (out:=mask^^^a) (Or.inl ⟨a,ha,rfl⟩)
   have ma:=r5 all ha
   unfold E at ma ⊢
   apply Nat.eq_of_testBit_eq
   intro i
   have bit:=congrArg (fun n:Nat=>n.testBit i) ma
   simp only [Nat.testBit_and,Nat.testBit_xor] at bit ⊢
   cases hm:mask.testBit i <;> simp_all
 . subst out
   have ma:=r5 all ha
   have mb:=r5 all hb
   simp only [E] at ma mb ⊢
   rw [Nat.land_assoc,mb]
 . subst out
   have ma:=r5 all ha
   have mb:=r5 all hb
   unfold E at ma mb ⊢
   apply Nat.eq_of_testBit_eq
   intro i
   have bitA:=congrArg (fun n:Nat=>n.testBit i) ma
   have bitB:=congrArg (fun n:Nat=>n.testBit i) mb
   simp only [Nat.testBit_and,Nat.testBit_or] at bitA bitB ⊢
   cases hm:mask.testBit i <;> simp_all
def Em (mask:Nat) (bank:List Nat) (out:Nat):Prop :=
 ∃ d a b,a ∈ bank/\b ∈ bank/\a5 mask a/\a5 mask b /\
  a≠b/\out=F d a b
theorem T3 {bank:List Nat}
  (all:∀ w ∈ bank,E mask w) (d:Bool) {a b:Nat}
  (ha:K mask bank a) (hb:K mask bank b) :
  f5 mask bank (F d a b)\/Em mask bank (F d a b):=by
 have c0:f5 mask bank 0:=Or.inr fun h=>h.1 rfl
 have cm:f5 mask bank mask:=Or.inr fun h=>h.2 rfl
 have classify {w:Nat} (hw:K mask bank w) :
   w=0\/w=mask\/w ∈ bank/\a5 mask w:=by
  by_cases zh:w=0
  . exact Or.inl zh
  by_cases mh:w=mask
  . exact Or.inr (Or.inl mh)
  exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh,zh,mh⟩)
 have ma:a&&&mask=a:=r5 all ha
 have mb:b&&&mask=b:=r5 all hb
 have absorbA:a|||mask=mask:=by
  apply Nat.eq_of_testBit_eq
  intro i
  have h:=congrArg (fun n:Nat=>n.testBit i) ma
  simp only [Nat.testBit_and,Nat.testBit_or] at h ⊢
  cases hm:mask.testBit i <;> simp_all
 have absorbB:b|||mask=mask:=by
  apply Nat.eq_of_testBit_eq
  intro i
  have h:=congrArg (fun n:Nat=>n.testBit i) mb
  simp only [Nat.testBit_and,Nat.testBit_or] at h ⊢
  cases hm:mask.testBit i <;> simp_all
 rcases classify ha with rfl | hma | ⟨ha',pa⟩
 . rw [B3]
   cases d
   . exact Or.inl (by simpa [F] using c0)
   . rcases hb with hz | hm | hv
     . exact Or.inl (by simpa [F,hz] using c0)
     . exact Or.inl (by simpa [F,hm] using cm)
     . exact Or.inl (by simpa [F,f5] using
        (Or.inl hv:f5 mask bank b))
 . rw [hma,B3]
   cases d
   . rcases hb with hz | hm | hv
     . exact Or.inl (by simpa [F,hz] using c0)
     . exact Or.inl (by simpa [F,hm] using cm)
     . exact Or.inl (by simpa [F,mb,f5] using
        (Or.inl hv:f5 mask bank b))
   . exact Or.inl (by simpa [F,absorbB] using cm)
 rcases classify hb with rfl | hmb | ⟨hb',pb⟩
 . cases d
   . exact Or.inl (by simpa [F] using c0)
   . exact Or.inl (by simpa [F,f5] using
      (Or.inl ha':f5 mask bank a))
 . rw [hmb]
   cases d
   . exact Or.inl (by simpa [F,ma,f5] using
      (Or.inl ha':f5 mask bank a))
   . exact Or.inl (by simpa [F,absorbA] using cm)
 by_cases eq:a=b
 . subst b
   cases d <;> exact Or.inl (by simpa [F,f5] using
    (Or.inl ha':f5 mask bank a))
 exact Or.inr ⟨d,a,b,ha',hb',pa,pb,eq,rfl⟩
theorem Ex {bank:List Nat} {out:Nat}
  (all:∀ w ∈ bank,E mask w) (gate:j3 mask bank out) :
  f5 mask bank out\/W4 mask bank out:=by
 have c0:f5 mask bank 0:=Or.inr fun h=>h.1 rfl
 have cm:f5 mask bank mask:=Or.inr fun h=>h.2 rfl
 have classify {w:Nat} (hw:K mask bank w) :
   w=0\/w=mask\/w ∈ bank/\a5 mask w:=by
  by_cases zh:w=0
  . exact Or.inl zh
  by_cases mh:w=mask
  . exact Or.inr (Or.inl mh)
  exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh,zh,mh⟩)
 rcases gate with ⟨a,ha,rfl⟩ | ⟨a,b,ha,hb,h | h⟩
 . rcases classify ha with rfl | hma | ⟨hm,hp⟩
   . exact Or.inl (by simpa using cm)
   . exact Or.inl (by simpa [hma] using c0)
   . exact Or.inr (Or.inl ⟨a,hm,hp,rfl⟩)
 . subst out;exact (T3 all false ha hb).imp id Or.inr
 . subst out;exact (T3 all true ha hb).imp id Or.inr
theorem S8 {roots values:List Nat}
  (all:∀ w ∈ roots,E mask w) (builds:d7 mask roots values)
  (hit:K mask (values++roots) target) (p:a5 mask target) :
  ∃ k t S,k<=values.length/\LiveWord mask target k t S/\∀ w ∈ S,w ∈ roots:=by
 have hm:=(hit.resolve_left p.1).resolve_left p.2
 induction values generalizing roots with
 | nil =>
  exact ⟨0,0,{target},Nat.zero_le _,LiveWord.stop p,by simpa using hm⟩
 | cons w ws ih =>
  have next:∀ v ∈ w::roots,E mask v:=by
   intro v hv
   rcases List.mem_cons.mp hv with rfl | hv
   . exact C0 all builds.1
   . exact all _ hv
  have ht:K mask (ws++w::roots) target:=by
   exact Or.inr (Or.inr (by simpa [List.mem_append,List.mem_cons,or_assoc,or_left_comm] using hm))
  obtain ⟨k,t,S,hk,live,sub⟩ :=
   ih next builds.2 ht ((ht.resolve_left p.1).resolve_left p.2)
  have available:∀ v ∈ S,v ∈ roots++[w]:=by
   intro v h
   simpa [or_comm] using sub v h
  obtain ⟨k',t',S',hk',hl,hsub⟩:=Ij live (Ex all builds.1) available
  exact ⟨k',t',S',by simp only [List.length_cons];omega,hl,hsub⟩
theorem y2 {x w:Nat} {ws:List Nat} :
  x ∈ a0 w ws<->x=w\/x ∈ ws:=by
 induction ws with
 | nil=>simp [a0]
 | cons a tail ih =>
  change x ∈ (if w<=a then w::a::tail else a::a0 w tail)<->_
  split <;> simp [ih,or_assoc,or_left_comm]
theorem E9 {w:Nat} {ws:List Nat} (nd:ws.Nodup) (fresh:w ∉ ws) :
  (a0 w ws).Nodup:=by
 induction ws with
 | nil=>simp [a0]
 | cons a tail ih =>
  change (if w<=a then w::a::tail else a::a0 w tail).Nodup
  split
  . exact List.nodup_cons.mpr ⟨fresh,nd⟩
  have hn:=List.nodup_cons.mp nd
  have hnot:w≠a/\w ∉ tail:=by simpa using fresh
  exact List.nodup_cons.mpr ⟨by simp [y2,hnot.1.symm,hn.1],ih hn.2 hnot.2⟩
theorem B2 (w:Nat) (ws:List Nat) :
  (a0 w ws).toFinset=insert w ws.toFinset:=by
 ext x
 simp [y2]
theorem Ez {ws:List Nat} (nd:ws.Nodup) (w:Nat) :
  (ws.erase w).toFinset=ws.toFinset.erase w:=by
 ext x
 simp [nd.mem_erase_iff,and_comm]
theorem x7 {a b op keep:Nat} (hb:b < 64) (ho:op < 3) (hk:keep < 4) :
  f0 a b op keep % 4=keep /\
  f0 a b op keep/4 % 3=op /\
  f0 a b op keep/(4*3*64)=a /\
  f0 a b op keep/(4*3) % 64=b:=by
 unfold f0
 omega
def W (save:Bool) (w:Nat) (ws:List Nat):List Nat :=
 if save then ws else ws.erase w
theorem C3 {ws:List Nat} (nd:ws.Nodup) (save:Bool) (w:Nat) :
  (W save w ws).Nodup:=by
 cases save
 . exact nd.erase _
 . exact nd
theorem y9 (save:Bool) (w:Nat) (ws:List Nat) :
  ∀ v ∈ W save w ws,v ∈ ws:=by
 cases save
 . exact fun _ h=>List.mem_of_mem_erase h
 . exact fun _ h=>h
theorem K8 {ws:List Nat} (nd:ws.Nodup) {w:Nat} {U:Finset Nat}
  (eq:ws.toFinset=insert w U) :
  (W (decide (w ∈ U)) w ws).toFinset=U:=by
 by_cases hw:w ∈ U
 . simp [W,hw,eq,Finset.insert_eq_of_mem hw]
 . simp [W,hw,Ez nd,eq]
theorem Fq {ws:List Nat} (nd:ws.Nodup) {a b:Nat} {U:Finset Nat}
  (ab:a≠b) (eq:ws.toFinset=insert a (insert b U)) :
  (W (decide (b ∈ U)) b (W (decide (a ∈ U)) a ws)).toFinset=U:=by
 have x:decide (a ∈ insert b U)=decide (a ∈ U):=by simp [ab]
 have h:=K8 nd eq
 rw [x] at h
 exact K8 (C3 nd _ _) h
theorem z3 {ws:List Nat} {x:Nat} (h:x ∈ ws) :
  ws.getD (ws.idxOf x) 0=x:=by
 have inb:=List.idxOf_lt_length_iff.mpr h
 simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem inb] using
  List.getElem_idxOf inb
theorem Hl {mask fuel a:Nat} {ws:List Nat}
  {history:List (Nat×Nat×Nat)} {x:Nat} {keep:Nat}
  (ha:a < ws.length) (ha64:a < 64) (hf:fuel≠0) (hk:keep < 2)
  (hx:ws.getD a 0=x) (p:a5 mask (mask^^^x)) (fresh:mask^^^x ∉ ws) :
  e5 mask (f0 a a 2 keep) (fuel,ws,history) =
   some (fuel - 1,a0 (mask^^^x) (W (keep.testBit 0) x ws),
    (mask^^^x,x,x)::history):=by
 obtain ⟨ke,op,aa,bb⟩:=x7 (a:=a) ha64 (by decide:2 < 3) (by omega:keep < 4)
 simp only [e5,ke,op,aa,bb,hx]
 simp [hf,Nat.not_le_of_lt ha,Nat.not_le_of_lt hk,p.1,p.2,fresh,W]
theorem Fj {mask fuel a b:Nat} {ws:List Nat}
  {history:List (Nat×Nat×Nat)} {x y:Nat} {keep:Nat}
  (d:Bool) (hab:a < b) (hb:b < ws.length) (hb64:b < 64)
  (hf:fuel≠0) (hk:keep < 4)
  (hx:ws.getD a 0=x) (hy:ws.getD b 0=y)
  (p:a5 mask (F d x y)) (fresh:F d x y ∉ ws) :
  e5 mask (f0 a b (if d then 1 else 0) keep) (fuel,ws,history) =
   some (fuel - 1,a0 (F d x y)
    (W (keep.testBit 1) y (W (keep.testBit 0) x ws)),
    (F d x y,x,y)::history):=by
 have oh:(if d then 1 else 0) < 3:=by cases d <;> decide
 obtain ⟨ke,op,aa,bb⟩:=x7 (a:=a) hb64 oh hk
 simp only [e5,ke,op,aa,bb,hx,hy]
 cases d <;>
  simp_all [Nat.not_le_of_lt hab,Nat.not_le_of_lt hb,W,F,a5]
def g8 (mask:Nat) (target:Nat) (state:(Nat×List Nat×List (Nat×Nat×Nat))):Prop :=
 state.2.1.Nodup/\∃ k t,k<=state.1/\LiveWord mask target k t state.2.1.toFinset
def I8 (mask:Nat) (state child:(Nat×List Nat×List (Nat×Nat×Nat))):Prop :=
 ∃ a b op keep,a < state.2.1.length /\
  ((a=b/\op=2/\keep < 2) \/
   (a < b/\b < state.2.1.length/\op < 2/\keep < 4)) /\
  e5 mask (f0 a b op keep) state=some child
theorem Et {mask fuel k t:Nat} {x target:Nat} {U:Finset Nat} {ws:List Nat}
  {history:List (Nat×Nat×Nat)}
  (nd:ws.Nodup) (wide:ws.length<=64) (hk:k+1<=fuel)
  (he:ws.toFinset=insert x U) (fresh:mask^^^x ∉ insert x U)
  (tail:LiveWord mask target k t (insert (mask^^^x) U)) :
  ∃ child,I8 mask (fuel,ws,history) child/\g8 mask target child:=by
 let a:=ws.idxOf x
 have xm:x ∈ ws:=by
  rw [← List.mem_toFinset,he]
  simp
 have ha:a < ws.length:=List.idxOf_lt_length_iff.mpr xm
 have hx:ws.getD a 0=x:=z3 xm
 have p:=F2 tail (mask^^^x) (Finset.mem_insert_self _ _)
 let save:=decide (x ∈ U)
 let keep:=if save then 1 else 0
 have keepLt:keep < 2:=by dsimp [keep];split <;> decide
 have keepBit:keep.testBit 0=save:=by
  unfold keep
  cases save <;> decide
 have fn:mask^^^x ∉ ws:=by simpa [← List.mem_toFinset,he] using fresh
 let rest:=W save x ws
 let child:(Nat×List Nat×List (Nat×Nat×Nat)):=(fuel - 1,a0 (mask^^^x) rest,(mask^^^x,x,x)::history)
 refine ⟨child,⟨a,a,2,keep,ha,Or.inl ⟨rfl,rfl,keepLt⟩,?_⟩,?_⟩
 . have eq:=Hl (fuel:=fuel) (history:=history) ha (by omega) (by omega) keepLt hx p fn
   rw [keepBit] at eq
   exact eq
 . refine ⟨E9 (C3 nd save x) (fun h=>fn (y9 save x ws _ h)),
    k,t,by change k<=fuel - 1;omega,?_⟩
   change LiveWord mask target k t (a0 (mask^^^x) rest).toFinset
   rw [B2,K8 nd he]
   exact tail
theorem T1 {mask fuel k t:Nat} {x y target:Nat} {d:Bool} {U:Finset Nat}
  {ws:List Nat} {history:List (Nat×Nat×Nat)}
  (nd:ws.Nodup) (wide:ws.length<=64) (hk:k+1<=fuel)
  (he:ws.toFinset=insert x (insert y U)) (xy:x≠y)
  (ordered:ws.idxOf x < ws.idxOf y) (fresh:F d x y ∉ insert x (insert y U))
  (tail:LiveWord mask target k t (insert (F d x y) U)) :
  ∃ child,I8 mask (fuel,ws,history) child/\g8 mask target child:=by
 let a:=ws.idxOf x
 let b:=ws.idxOf y
 have xm:x ∈ ws:=by rw [← List.mem_toFinset,he];simp
 have ym:y ∈ ws:=by rw [← List.mem_toFinset,he];simp
 have ha:a < ws.length:=List.idxOf_lt_length_iff.mpr xm
 have hb:b < ws.length:=List.idxOf_lt_length_iff.mpr ym
 have hab:a < b:=ordered
 have hx:ws.getD a 0=x:=z3 xm
 have hy:ws.getD b 0=y:=z3 ym
 let v:=F d x y
 have p:=F2 tail v (Finset.mem_insert_self _ _)
 let saveX:=decide (x ∈ U)
 let saveY:=decide (y ∈ U)
 let keep:=(if saveX then 1 else 0)+(if saveY then 2 else 0)
 have fields:keep < 4/\keep.testBit 0=saveX/\keep.testBit 1=saveY:=by
  unfold keep
  cases saveX <;> cases saveY <;> decide
 obtain ⟨keepLt,bx,by'⟩:=fields
 have fn:v ∉ ws:=by simpa [← List.mem_toFinset,he] using fresh
 let rest:=W saveY y (W saveX x ws)
 let child:(Nat×List Nat×List (Nat×Nat×Nat)):=(fuel - 1,a0 v rest,(v,x,y)::history)
 refine ⟨child,⟨a,b,if d then 1 else 0,keep,ha,Or.inr ⟨hab,hb,?_,keepLt⟩,?_⟩,?_⟩
 . cases d <;> decide
 . have eq:=Fj (fuel:=fuel) (history:=history) d hab hb (by omega) (by omega) keepLt hx hy p fn
   rw [bx,by'] at eq
   exact eq
 . refine ⟨E9 (C3 (C3 nd saveX x) saveY y)
    (fun h=>fn (y9 saveX x ws _ (y9 saveY y _ _ h))),k,t,by change k<=fuel - 1;omega,?_⟩
   change LiveWord mask target k t (a0 v rest).toFinset
   rw [B2,Fq nd xy he]
   exact tail
theorem Fi {mask:Nat} {target:Nat} {state:(Nat×List Nat×List (Nat×Nat×Nat))}
  (width:state.2.1.length<=64) (h:g8 mask target state) :
  target ∈ state.2.1\/∃ child,I8 mask state child/\g8 mask target child:=by
 obtain ⟨fuel,ws,history⟩:=state
 obtain ⟨nd,k,t,cap,live⟩:=h
 cases k with
 | zero =>
  obtain ⟨_,eq,_⟩:=live
  left
  change ws.toFinset={target} at eq
  rw [← List.mem_toFinset,eq]
  simp
 | succ k =>
  right
  rcases live with ⟨u,U,x,_,eq,px,fresh,tail⟩ | ⟨U,x,y,d,eq,px,py,xy,fresh,tail⟩
  . exact Et nd width cap eq fresh tail
  have xm:x ∈ ws:=by rw [← List.mem_toFinset,eq];simp
  have ym:y ∈ ws:=by rw [← List.mem_toFinset,eq];simp
  have diff:ws.idxOf x≠ws.idxOf y:=by
   intro same
   apply xy
   rw [← z3 xm,same,z3 ym]
  by_cases h:ws.idxOf x < ws.idxOf y
  . exact T1 nd width cap eq xy h fresh tail
  . have eq':ws.toFinset=insert y (insert x U):=by rw [eq,Finset.insert_comm]
    have fresh':F d y x ∉ insert y (insert x U):=by
     rw [B3 d y x,Finset.insert_comm];exact fresh
    have tail':LiveWord mask target k t (insert (F d y x) U):=by
     rw [B3 d y x];exact tail
    exact T1 nd width cap eq' xy.symm (by omega) fresh' tail'
theorem x8 (base:List Nat) (token:Nat):(T base token).Sublist base:=by
 induction base generalizing token with
 | nil=>exact List.Sublist.slnil
 | cons w ws ih =>
  change (if token&&&1==0 then T ws (token>>>1)
   else w::T ws (token>>>1)).Sublist (w::ws)
  split
  . exact (ih _).cons _
  . exact (ih _).cons₂ _
theorem Hv (base:List Nat) (S:Finset Nat) :
  ∃ token < 2^base.length,(T base token).toFinset=base.toFinset ∩ S:=by
 induction base with
 | nil=>exact ⟨0,by simp,by simp [T]⟩
 | cons w ws ih =>
  obtain ⟨token,htoken,ih⟩:=ih
  let bit:Nat:=if w ∈ S then 1 else 0
  have hbit:bit < 2:=by dsimp [bit];split <;> decide
  let code:=2*token+bit
  have low:code&&&1=bit:=by
   rw [show (1:Nat)=2^1 - 1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
   dsimp [code]
   omega
  have high:code>>>1=token:=by
   rw [Nat.shiftRight_eq_div_pow]
   change code/2=token
   dsimp [code]
   omega
  refine ⟨code,?_,?_⟩
  . simp only [List.length_cons,pow_succ]
    dsimp [code]
    omega
  . change (if code&&&1==0 then T ws (code>>>1)
     else w::T ws (code>>>1)).toFinset=_
    rw [low,high]
    by_cases hw:w ∈ S
    . simp [bit,hw,ih]
    . simp [bit,hw,ih]
theorem H3 {i j k t:Nat} {S:Finset Nat}
  (h:LiveWord mask target k t S) (m:j2 i j mask)
  (all:∀ w ∈ S,j2 i j w):j2 i j target:=by
 induction h using LiveWord.ind with
 | stop=>exact all _ (Finset.mem_singleton_self _)
 | @unary k t U a pa fresh tail ih =>
  apply ih
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | hw
  . simp only [j2,Nat.testBit_xor]
    rw [show mask.testBit i=mask.testBit j from m,
     show a.testBit i=a.testBit j from all a (Finset.mem_insert_self _ _)]
  . exact all _ (Finset.mem_insert_of_mem hw)
 | @binary k t U a b d pa pb ab fresh tail ih =>
  apply ih
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | hw
  . have aa:a.testBit i=a.testBit j:=all a (Finset.mem_insert_self _ _)
    have bb:b.testBit i=b.testBit j:=all b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    cases d <;> simp [j2,F,Nat.testBit_and,Nat.testBit_or,aa,bb]
  . exact all _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))
theorem o8 {i:Nat} (mt:E mask target) (ht:target.testBit i=true) :
  mask.testBit i=true:=by
 have h:=congrArg (fun n:Nat=>n.testBit i) mt
 simpa [Nat.testBit_and,ht] using h
variable {rows:Nat}
def B (rows:Nat):Nat:=2^rows - 1
theorem Bo (v:BitVec rows):(~~~v).toNat=B rows^^^v.toNat:=by
 rw [← BitVec.xor_allOnes,BitVec.toNat_xor,Nat.xor_comm,BitVec.toNat_allOnes]
 rfl
theorem A5 {bank:List Nat} {w:Nat}
  (av:K mask bank w):j3 mask bank w :=
 Or.inr ⟨w,0,av,Or.inl rfl,Or.inr (by simp)⟩
theorem r7 (bank:List (BitVec rows)) (i:Nat) :
  K (B rows) (bank.map BitVec.toNat) (bank.getD i 0).toNat:=by
 rw [List.getD_eq_getElem?_getD]
 cases h:bank[i]? with
 | none=>exact Or.inl rfl
 | some a=>exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))
def p8 (m g:Nat):Nat->Finset (Nat)->Prop
 | 0,s=>g ∈ s
 | n+1,s=>p8 m g n s \/
  (∃ a ∈ s,p8 m g n (insert (m^^^a) s)) \/
  (∃ a ∈ s,∃ b ∈ s,∃ d,p8 m g n (insert (F d a b) s))
theorem C1 {m g:Nat} {n s q} (sub:s ⊆ q) (h:p8 m g n s):p8 m g n q:=by
 induction n generalizing s q with
 | zero=>exact sub h
 | succ n ih =>
  rcases h with h | ⟨a,ha,h⟩ | ⟨a,ha,b,hb,d,h⟩
  . exact Or.inl (ih sub h)
  . exact Or.inr (Or.inl ⟨a,sub ha,ih (Finset.insert_subset_insert _ sub) h⟩)
  . exact Or.inr (Or.inr ⟨a,sub ha,b,sub hb,d,ih (Finset.insert_subset_insert _ sub) h⟩)
abbrev b0 (m a:Nat):Prop:=a&&&m=0\/a&&&m=m
def i1 (m:Nat) (s:Finset (Nat)):=s.filter (b0 m)
def t6 (m:Nat) (s:Finset (Nat)):=s.image fun w=>w&&&m
theorem E1 {m a:Nat} {s:Finset (Nat)} (ha:a ∉ s) :
  (i1 m (insert a s)).card=(i1 m s).card+(if b0 m a then 1 else 0):=by
 by_cases f:b0 m a <;> simp [i1,Finset.filter_insert,f,ha]
theorem Q6 (m a:Nat) (s:Finset (Nat)) :
  (i1 m (insert a s)).card<=(i1 m s).card+(if b0 m a then 1 else 0):=by
 by_cases old:a ∈ s
 . rw [Finset.insert_eq_of_mem old]
   omega
 . rw [E1 old]
theorem u3 (m a:Nat) (s:Finset (Nat)) :
  t6 m (insert a s)=insert (a&&&m) (t6 m s):=Finset.image_insert ..
theorem Bm {mask m:Nat} (sub:mask&&&m=m) (a:Nat) :
  (mask^^^a)&&&m=m^^^(a&&&m):=by
 apply Nat.eq_of_testBit_eq
 intro i
 have h:=congrArg (fun w:Nat=>w.testBit i) sub
 simp only [Nat.testBit_and,Nat.testBit_xor] at h ⊢
 cases he:m.testBit i
 . simp
 . have hm:mask.testBit i=true:=by simpa [he] using h
   simp [hm]
theorem H5 (m a b:Nat) (d:Bool) :
  F d a b&&&m=F d (a&&&m) (b&&&m):=by
 apply Nat.eq_of_testBit_eq
 intro i
 cases d <;> simp only [F,Bool.false_eq_true,ite_false,ite_true,Nat.testBit_and,Nat.testBit_or] <;>
  cases m.testBit i <;> simp
theorem Cd {mask m:Nat} (sub:mask&&&m=m) (a:Nat) :
  b0 m (mask^^^a)<->b0 m a:=by
 unfold b0
 rw [Bm sub]
 constructor <;> intro h
 . rcases h with h | h
   . right
     have hh:=congrArg (fun v=>m^^^v) h
     simpa [← Nat.xor_assoc] using hh
   . left
     have hh:=congrArg (fun v=>m^^^v) h
     simpa [← Nat.xor_assoc] using hh
 . rcases h with h | h <;> simp [h]
theorem Jy {m a b:Nat} {d:Bool} (ha:b0 m a) (hb:b0 m b) :
  b0 m (F d a b):=by
 unfold b0 at *
 rw [H5]
 rcases ha with ha | ha <;> rcases hb with hb | hb <;> cases d <;>
  simp [F,ha,hb]
theorem Ib {m a b:Nat} {d:Bool} (h:b0 m a\/b0 m b) :
  F d a b&&&m=0\/F d a b&&&m=m \/
   F d a b&&&m=a&&&m\/F d a b&&&m=b&&&m:=by
 rw [H5]
 have top1 (x:Nat):m&&&(x&&&m)=x&&&m:=by
  rw [Nat.land_comm x m,← Nat.land_assoc]
  simp
 have top2 (x:Nat):m|||(x&&&m)=m:=by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_or,Nat.testBit_and]
  cases x.testBit i <;> cases m.testBit i <;> rfl
 have right1 (x:Nat):(x&&&m)&&&m=x&&&m:=Fd m x
 have right2 (x:Nat):(x&&&m)|||m=m:=by rw [Nat.lor_comm,top2]
 rcases h with (ha|ha)|(hb|hb) <;> cases d <;>
  simp [F, *,top1,top2,right1,right2]
def e0 (m:Nat) (s:Finset (Nat)):=insert 0 (insert m (t6 m s))
theorem H0 {goal:Nat} {k t s} (run:LiveWord mask goal k t s) (m:Nat) (submask:mask&&&m=m) (properGoal:¬ b0 m goal) :
  ∃ n,n+(i1 m s).card<=k/\p8 m (goal&&&m) n (e0 m s):=by
 induction run using LiveWord.ind with
 | stop =>
  refine ⟨0,?_,?_⟩
  . simp only [i1,Finset.filter_singleton,properGoal,ite_false,Finset.card_empty,
     Nat.add_zero,Nat.le_refl]
  . change goal&&&m ∈ e0 m {goal}
    simp [e0,t6]
 | @unary k t u a pa fresh tail ih =>
  obtain ⟨n,cap,built⟩:=ih
  have nn:(mask^^^a) ∉ u:=fun h=>fresh (Finset.mem_insert_of_mem h)
  rw [E1 nn] at cap
  have card:=Q6 m a u
  have old:a&&&m ∈ e0 m (insert a u):=by simp [e0,u3]
  have sub:e0 m u ⊆ e0 m (insert a u):=by
   exact Finset.insert_subset_insert _ (Finset.insert_subset_insert _ (Finset.image_subset_image (Finset.subset_insert ..)))
  by_cases f:b0 m a
  . have ff:=(Cd submask a).mpr f
    simp only [f,ff,ite_true] at cap card
    refine ⟨n,by omega,C1 ?_ built⟩
    intro w hw
    simp only [e0,u3,Finset.mem_insert] at hw ⊢
    rcases hw with rfl|rfl|rfl|h
    . exact Or.inl rfl
    . exact Or.inr (Or.inl rfl)
    . rcases ff with e|e
      . exact Or.inl e
      . exact Or.inr (Or.inl e)
    . exact Or.inr (Or.inr (Or.inr h))
  . have nf:=mt (Cd submask a).mp f
    simp only [f,nf,ite_false] at cap card
    refine ⟨n+1,by omega,Or.inr (Or.inl ⟨_,old,C1 ?_ built⟩)⟩
    intro w hw
    simp only [e0,u3,Finset.mem_insert] at hw ⊢
    rw [Bm submask] at hw
    tauto
 | @binary k t u a b d pa pb ab fresh tail ih =>
  let v:=F d a b
  obtain ⟨n,cap,built⟩:=ih
  have nn:v ∉ u:=fun h=>fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  change n+(i1 m (insert v u)).card<=k at cap
  rw [E1 nn] at cap
  have ca:=Q6 m a (insert b u)
  have cb:=Q6 m b u
  by_cases simple:b0 m a\/b0 m b
  . have budget:n+(i1 m (insert a (insert b u))).card<=k+1:=by
     by_cases fa:b0 m a <;> by_cases fb:b0 m b <;>
      simp only [fa,fb,ite_true,ite_false] at ca cb simple
     all_goals first | have vf:b0 m v:=Jy fa fb;simp only [vf,ite_true] at cap;omega | omega | tauto
    refine ⟨n,budget,C1 ?_ built⟩
    intro w hw
    simp only [e0,u3,Finset.mem_insert] at hw ⊢
    rcases hw with e|e|e|e
    . exact Or.inl e
    . exact Or.inr (Or.inl e)
    . subst w
      have cases:=Ib (d:=d) simple
      tauto
    . tauto
  . have fa:¬b0 m a:=fun h=>simple (Or.inl h)
    have fb:¬b0 m b:=fun h=>simple (Or.inr h)
    simp only [fa,fb,ite_false] at ca cb
    refine ⟨n+1,by omega,Or.inr (Or.inr ⟨a&&&m,?_,b&&&m,?_,d,C1 ?_ built⟩)⟩
    . simp [e0,u3]
    . simp [e0,u3]
    . intro w hw
      simp only [e0,u3,Finset.mem_insert] at hw ⊢
      rw [H5] at hw
      tauto
theorem k3 {mask:Nat} {bank:List Nat} {v:Nat} :
  d4 mask bank v=true<->K mask bank v:=by
 simp [d4,K,or_assoc]
theorem U3 (mask:Nat) {words:List Nat} (nodup:words.Nodup) :
  V mask words=(i1 mask words.toFinset).card:=by
 induction words with
 | nil=>rfl
 | cons w ws ih =>
  have nd:=List.nodup_cons.mp nodup
  have fresh:w ∉ ws.toFinset:=by simpa using nd.1
  have bool:Y mask w=true<->b0 mask w:=by
   simp [Y,b0]
  change (if Y mask w then V mask ws+1 else V mask ws)=_
  rw [List.toFinset_cons,E1 fresh,ih nd.2]
  by_cases h:b0 mask w
  . simp [h,bool.mpr h]
  . have no:Y mask w=false:=Bool.eq_false_iff.mpr (fun ht=>h (bool.mp ht))
    simp [h,no]
theorem G7 {mask:Nat} {roots first second:List Nat}
  (left:d7 mask roots first)
  (right:d7 mask (first++roots) second) :
  d7 mask roots (first++second):=by
 induction first generalizing roots with
 | nil=>exact right
 | cons w ws ih =>
  refine ⟨left.1,ih left.2 ?_⟩
  have same (bank other vals:List Nat) (perm:bank.Perm other)
    (h:d7 mask bank vals):d7 mask other vals:=by
   induction vals generalizing bank other with
   | nil=>trivial
   | cons v vs ih =>
    exact ⟨W7 (fun x hx=>Or.inr (Or.inr (perm.mem_iff.mp hx))) h.1,
     ih _ _ (perm.cons v) h.2⟩
  exact same _ _ _ (List.perm_middle (a:=w) (l₁:=ws) (l₂:=roots)).symm right
theorem F0 {mask goal n:Nat} {pool:Finset Nat} {bank:List Nat}
  (h:p8 mask goal n pool) (supply:∀ w ∈ pool,K mask bank w) :
  ∃ values,values.length<=n/\d7 mask bank values /\
   K mask (values++bank) goal:=by
 induction n generalizing pool bank with
 | zero=>exact ⟨[],Nat.le_refl _,trivial,supply _ h⟩
 | succ n ih =>
  have add {w:Nat} (g:j3 mask bank w)
    (tail:p8 mask goal n (insert w pool)) :
    ∃ values,values.length<=n+1/\d7 mask bank values /\
     K mask (values++bank) goal:=by
   have growing:∀ v ∈ insert w pool,K mask (w::bank) v:=by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    . exact Or.inr (Or.inr List.mem_cons_self)
    . exact g5 (fun _ hh=>Or.inr (Or.inr (List.mem_cons_of_mem _ hh))) (supply _ hv)
   obtain ⟨values,budget,build,hit⟩:=ih tail growing
   refine ⟨w::values,by simp only [List.length_cons];omega,⟨g,build⟩,?_⟩
   rcases hit with h | h | h
   . exact Or.inl h
   . exact Or.inr (Or.inl h)
   . exact Or.inr (Or.inr (by simp only [List.mem_append,List.mem_cons] at *;tauto))
  rcases h with h | ⟨a,ha,h⟩ | ⟨a,ha,b,hb,d,h⟩
  . obtain ⟨values,cap,build,hit⟩:=ih h supply
    exact ⟨values,by omega,build,hit⟩
  . exact add (Or.inl ⟨a,supply a ha,rfl⟩) h
  . apply add (w:=F d a b) ?_ h
    exact Or.inr ⟨a,b,supply a ha,supply b hb,by cases d <;> simp [F]⟩
def i0 (f:(Fin rows->Bool)):BitVec rows :=
 (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn
theorem k1 (f:(Fin rows->Bool)) (i:Fin rows) :
  (i0 f).getLsbD i.val=f i:=by
 simp only [i0,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,
  List.getD_eq_getElem?_getD,List.getElem?_ofFn]
 simp [i.isLt]
theorem Ho (a b:(Fin rows->Bool)) :
  i0 (fun i=>a i&&b i)=i0 a&&&i0 b:=by
 apply BitVec.eq_of_getLsbD_eq
 intro i hi
 rw [BitVec.getLsbD_and,k1 a ⟨i,hi⟩,k1 b ⟨i,hi⟩,k1 _ ⟨i,hi⟩]
theorem Ic (a b:(Fin rows->Bool)) :
  i0 (fun i=>a i||b i)=i0 a|||i0 b:=by
 apply BitVec.eq_of_getLsbD_eq
 intro i hi
 rw [BitVec.getLsbD_or,k1 a ⟨i,hi⟩,k1 b ⟨i,hi⟩,k1 _ ⟨i,hi⟩]
def v3 (f:(Fin rows->Bool)):Nat:=(i0 f).toNat
def a3 (sourceIndex:Fin rows->Fin rows) (word:Nat):Nat :=
 v3 fun i=>word.testBit (sourceIndex i).val
theorem Hs:v3 (fun _:Fin rows=>false)=0:=by
 have eq:i0 (fun _:Fin rows=>false)=0:=by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [k1 _ ⟨i,hi⟩]
  simp
 simp [v3,eq]
theorem Fs (sourceIndex:Fin rows->Fin rows):a3 sourceIndex 0=0:=by
 simpa [a3] using (Hs (rows:=rows))
theorem He (sourceIndex:Fin rows->Fin rows) (a b:Nat) :
  a3 sourceIndex (a&&&b)=a3 sourceIndex a&&&a3 sourceIndex b:=by
 simp only [a3,Nat.testBit_and,v3,Ho,BitVec.toNat_and]
theorem Hu (sourceIndex:Fin rows->Fin rows) (a b:Nat) :
  a3 sourceIndex (a|||b)=a3 sourceIndex a|||a3 sourceIndex b:=by
 simp only [a3,Nat.testBit_or,v3,Ic,BitVec.toNat_or]
theorem Hg (sourceIndex:Fin rows->Fin rows) (a b:Nat) :
  a3 sourceIndex (a^^^b)=a3 sourceIndex a^^^a3 sourceIndex b:=by
 have eq:i0 (fun i=>(a^^^b).testBit (sourceIndex i).val) =
   i0 (fun i=>a.testBit (sourceIndex i).val) ^^^
   i0 (fun i=>b.testBit (sourceIndex i).val):=by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_xor,k1 _ ⟨i,hi⟩,k1 _ ⟨i,hi⟩,k1 _ ⟨i,hi⟩]
  exact Nat.testBit_xor ..
 simpa only [a3,v3,BitVec.toNat_xor] using congrArg BitVec.toNat eq
theorem z0 (sourceIndex:Fin rows->Fin rows) (word:Nat) (i:Fin rows) :
  (a3 sourceIndex word).testBit i.val=word.testBit (sourceIndex i).val :=
 k1 _ i
theorem F3 (sourceIndex:Fin rows->Fin rows) (word i:Nat) (h:rows<=i) :
  (a3 sourceIndex word).testBit i=false:=by
 apply Nat.testBit_lt_two_pow
 exact Nat.lt_of_lt_of_le (show (i0 _).toNat < 2^rows from BitVec.isLt _)
  (Nat.pow_le_pow_right (by decide) h)
theorem Hf (sourceIndex:Fin rows->Fin rows) (onto:Function.Surjective sourceIndex)
  {a b:Nat} (ba:E (B rows) a) (bb:E (B rows) b)
  (eq:a3 sourceIndex a=a3 sourceIndex b):a=b:=by
 apply Nat.eq_of_testBit_eq
 intro i
 by_cases inside:i < rows
 . obtain ⟨j,h⟩:=onto ⟨i,inside⟩
   have bit:=congrArg (fun w:Nat=>w.testBit j.val) eq
   simpa only [z0,h] using bit
 . have ea:=congrArg (fun w:Nat=>w.testBit i) ba
   have eb:=congrArg (fun w:Nat=>w.testBit i) bb
   simp only [Nat.testBit_and,B,Nat.testBit_two_pow_sub_one,inside,decide_false,
    Bool.and_false] at ea eb
   rw [← ea,← eb]
theorem Ah (goal:Nat) (D D':Finset Nat) (u v w:ℕ) (c:ℕ->ℕ->Bool) (f:ℕ->ℕ->ℕ)
  (hu:u ∈ D) (hv:v ∈ D) (huv:u≠v) (huD:u ∉ D') (hvD:v ∉ D')
  (hsub:∀ x ∈ D',x≠w->x ∈ D)
  (hf:∀ e i,goal.testBit e=true->goal.testBit i=false ->
   f e i ∈ D'/\(f e i).testBit e=true/\(f e i).testBit i=false)
  (hr:∀ e i e' i',goal.testBit e=true->goal.testBit e'=true->goal.testBit i=false->goal.testBit i'=false->f e i=f e' i'->f e i'=f e i)
  (hcu:∀ e i,w.testBit e=true->w.testBit i=false->c e i=true ->
   u.testBit e=true/\u.testBit i=false)
  (hcv:∀ e i,w.testBit e=true->w.testBit i=false->c e i=false ->
   v.testBit e=true/\v.testBit i=false)
  (hc:∀ e i e' i',c e i=c e' i'->c e i'=c e i) :
  ∃ g:ℕ->ℕ->ℕ,
   (∀ e i,goal.testBit e=true->goal.testBit i=false ->
    g e i ∈ D/\(g e i).testBit e=true/\(g e i).testBit i=false) /\
   (∀ e i e' i',goal.testBit e=true->goal.testBit e'=true->goal.testBit i=false->goal.testBit i'=false->g e i=g e' i'->g e i'=g e i):=by
 have hg:∀ e i,goal.testBit e=true->goal.testBit i=false->f e i=w ->
   ((if f e i=w then (cond (c e i) u v) else f e i)=u/\c e i=true) \/
   ((if f e i=w then (cond (c e i) u v) else f e i)=v/\c e i=false):=by
  intro e i _ _ h
  rw [ite_eq_left (h)]
  cases c e i
  . exact Or.inr ⟨rfl,rfl⟩
  . exact Or.inl ⟨rfl,rfl⟩
 refine ⟨fun e i=>if f e i=w then (cond (c e i) u v) else f e i,?_,?_⟩
 . intro e i he hi
   obtain ⟨h1,h2,h3⟩:=hf e i he hi
   show (if f e i=w then (cond (c e i) u v) else f e i) ∈ D /\
    (if f e i=w then (cond (c e i) u v) else f e i).testBit e=true /\
    (if f e i=w then (cond (c e i) u v) else f e i).testBit i=false
   by_cases hw:f e i=w
   . rw [hw] at h2 h3
     rcases hg e i he hi hw with ⟨hx,hcc⟩ | ⟨hx,hcc⟩
     . rw [hx];exact ⟨hu,hcu e i h2 h3 hcc⟩
     . rw [hx];exact ⟨hv,hcv e i h2 h3 hcc⟩
   . rw [ite_eq_right (hw)];exact ⟨hsub _ h1 hw,h2,h3⟩
 . intro e i e' i' he he' hi hi' heq
   show (if f e i'=w then (cond (c e i') u v) else f e i') =
    (if f e i=w then (cond (c e i) u v) else f e i)
   have heq':(if f e i=w then (cond (c e i) u v) else f e i) =
    (if f e' i'=w then (cond (c e' i') u v) else f e' i'):=heq
   by_cases h1:f e i=w
   . by_cases h2:f e' i'=w
     . have h3:f e i'=w:=(hr e i e' i' he he' hi hi' (h1.trans h2.symm)).trans h1
       have hcc:c e i=c e' i':=by
        rcases hg e i he hi h1 with ⟨hx,hx'⟩ | ⟨hx,hx'⟩ <;>
         rcases hg e' i' he' hi' h2 with ⟨hy,hy'⟩ | ⟨hy,hy'⟩
        . rw [hx',hy']
        . exact absurd (hx.symm.trans (heq'.trans hy)) huv
        . exact absurd (hy.symm.trans (heq'.symm.trans hx)) huv
        . rw [hx',hy']
       rw [ite_eq_left (h3),ite_eq_left (h1),hc e i e' i' hcc]
     . exfalso
       rw [ite_eq_right (h2)] at heq'
       have hm:=(hf e' i' he' hi').1
       rcases hg e i he hi h1 with ⟨hx,_⟩ | ⟨hx,_⟩
       . exact huD (by rw [← hx,heq'];exact hm)
       . exact hvD (by rw [← hx,heq'];exact hm)
   . by_cases h2:f e' i'=w
     . exfalso
       rw [ite_eq_right (h1)] at heq'
       have hm:=(hf e i he hi).1
       rcases hg e' i' he' hi' h2 with ⟨hx,_⟩ | ⟨hx,_⟩
       . exact huD (by rw [← hx,← heq'];exact hm)
       . exact hvD (by rw [← hx,← heq'];exact hm)
     . have h1n:(if f e i=w then (cond (c e i) u v) else f e i)=f e i:=ite_eq_right h1
       have h2n:(if f e' i'=w then (cond (c e' i') u v) else f e' i')=f e' i':=ite_eq_right h2
       rw [h1n,h2n] at heq'
       have h3:=hr e i e' i' he he' hi hi' heq'
       have h3n:¬ f e i'=w:=by rw [h3];exact h1
       rw [h1n,ite_eq_right (h3n)]
       exact h3
theorem O1 (u v e i:ℕ) (h1:(u&&&v).testBit e=true) (_h2:(u&&&v).testBit i=false)
  (h3:(!(u.testBit i))=true):u.testBit e=true/\u.testBit i=false:=by
 rw [Nat.testBit_and] at h1
 cases hue:u.testBit e <;> cases hui:u.testBit i <;> simp_all
theorem O2 (u v e i:ℕ) (h1:(u&&&v).testBit e=true) (h2:(u&&&v).testBit i=false)
  (h3:(!(u.testBit i))=false):v.testBit e=true/\v.testBit i=false:=by
 rw [Nat.testBit_and] at h1 h2
 cases hue:u.testBit e <;> cases hui:u.testBit i <;> simp_all
theorem P3 (u v e i:ℕ) (_h1:(u|||v).testBit e=true) (h2:(u|||v).testBit i=false)
  (h3:u.testBit e=true):u.testBit e=true/\u.testBit i=false:=by
 rw [Nat.testBit_or] at h2
 cases hue:u.testBit e <;> cases hui:u.testBit i <;> simp_all
theorem P4 (u v e i:ℕ) (h1:(u|||v).testBit e=true) (h2:(u|||v).testBit i=false)
  (h3:u.testBit e=false):v.testBit e=true/\v.testBit i=false:=by
 rw [Nat.testBit_or] at h1 h2
 cases hue:u.testBit e <;> cases hui:u.testBit i <;> simp_all
def W1 (goal:Nat) (ws:Finset Nat):Prop :=
 ∃ f:Nat->Nat->Nat,
  (∀ e i,goal.testBit e=true->goal.testBit i=false ->
   f e i ∈ ws/\(f e i).testBit e=true/\(f e i).testBit i=false) /\
  (∀ e i e' i',goal.testBit e=true->goal.testBit e'=true ->
   goal.testBit i=false->goal.testBit i'=false->f e i=f e' i'->f e i'=f e i)
theorem Gt {mask goal:Nat} {k:Nat} {S:Finset Nat}
  (live:LiveWord mask goal k 0 S) (tight:S.card=k+1):W1 goal S:=by
 induction k generalizing S with
 | zero =>
  obtain ⟨_,eq,_⟩:=live
  subst S
  exact ⟨fun _ _=>goal,fun _ _ hp hn=>⟨by simp,hp,hn⟩,fun _ _ _ _ _ _ _ _ _=>rfl⟩
 | succ k ih =>
  rcases live with ⟨u,U,a,eq,_⟩ | ⟨U,a,b,op,rfl,pa,pb,ab,fresh,tail⟩
  . omega
  let w:=F op a b
  have wU:w ∉ U:=fun h=>fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  have wA:w≠a:=fun eq=>fresh (Finset.mem_insert.mpr (Or.inl eq))
  have wB:w≠b:=fun eq=>fresh (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl eq)))
  have tailSize:=(l9 tail).2
  change (insert w U).card+0<=k+1 at tailSize
  rw [Finset.card_insert_of_notMem wU] at tailSize
  have paCard:=Finset.card_insert_le a (insert b U)
  have pbCard:=Finset.card_insert_le b U
  have aU:a ∉ U:=by
   intro h
   rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h)] at tight
   omega
  have bU:b ∉ U:=by
   intro h
   rw [Finset.insert_eq_of_mem h] at tight
   have:=Finset.card_insert_le a U
   omega
  obtain ⟨f,hf,hr⟩:=ih tail (by
   change (insert w U).card=k+1
   rw [Finset.card_insert_of_notMem wU]
   omega)
  have keepA:a ∉ insert w U:=by simp [wA.symm,aU]
  have keepB:b ∉ insert w U:=by simp [wB.symm,bU]
  have other:∀ x ∈ insert w U,x≠w->x ∈ insert a (insert b U):=by
   intro x hx hn
   exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((Finset.mem_insert.mp hx).resolve_left hn))
  have ha:a ∈ insert a (insert b U):=Finset.mem_insert_self ..
  have hb:b ∈ insert a (insert b U):=Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
  cases op
  . exact Ah goal _ _ a b w (fun _ i=>!(a.testBit i)) f ha hb ab keepA keepB other hf hr
     (fun e i h1 h2 h3=>O1 a b e i h1 h2 h3) (fun e i h1 h2 h3=>O2 a b e i h1 h2 h3)
     (fun _ _ _ _ h=>h.symm)
  . exact Ah goal _ _ a b w (fun e _=>a.testBit e) f ha hb ab keepA keepB other hf hr
     (fun e i h1 h2 h3=>P3 a b e i h1 h2 h3) (fun e i h1 h2 h3=>P4 a b e i h1 h2 h3)
     (fun _ _ _ _ _=>rfl)
theorem B6 {mask goal:Nat} {k:Nat} {S:Finset Nat}
  (live:LiveWord mask goal k 0 S) {p n:Nat}
  (hp:goal.testBit p=true) (hn:goal.testBit n=false) :
  ∃ w ∈ S,w.testBit p=true/\w.testBit n=false:=by
 induction k generalizing S with
 | zero =>
  obtain ⟨_,rfl,_⟩:=live
  exact ⟨goal,by simp,hp,hn⟩
 | succ k ih =>
  rcases live with ⟨u,U,a,ueq,_⟩ | ⟨U,a,b,op,rfl,pa,pb,ab,fresh,tail⟩
  . omega
  obtain ⟨w,hw,wp,wn⟩:=ih tail
  rcases Finset.mem_insert.mp hw with eq | hU
  . subst w
    cases op
    . by_cases ha:a.testBit n=false
      . exact ⟨a,Finset.mem_insert_self ..,O1 a b p n wp wn (by simp [ha])⟩
      . exact ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
         O2 a b p n wp wn (by cases h:a.testBit n <;> simp_all)⟩
    . by_cases ha:a.testBit p=true
      . exact ⟨a,Finset.mem_insert_self ..,P3 a b p n wp wn ha⟩
      . exact ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
         P4 a b p n wp wn (by cases h:a.testBit p <;> simp_all)⟩
  . exact ⟨w,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU),wp,wn⟩
namespace PackedRect
theorem tb4095 (i:ℕ):(4095:ℕ).testBit i=decide (i < 12):=by
 have e:(4095:ℕ)=2^12 - 1:=by norm_num
 rw [e,Nat.testBit_two_pow_sub_one]
def tb (w e:ℕ):Bool:=!(Nat.beq (Nat.land (Nat.shiftRight w e) 1) 0)
theorem tb_eq (w e:ℕ):tb w e=w.testBit e:=by
 have h:Nat.land (Nat.shiftRight w e) 1=1&&&(w>>>e):=Nat.and_comm _ _
 unfold tb Nat.testBit
 rw [h]
 generalize (1&&&w>>>e)=X
 cases X <;> rfl
def rect (x J:ℕ):ℕ->ℕ
 | 0=>0
 | e+1=>Nat.lor (cond (tb x e) (Nat.shiftLeft J (Nat.mul 12 e)) 0) (rect x J e)
def rectW (x:ℕ):ℕ:=rect x (Nat.xor (Nat.shiftRight x 12) 4095) 12
theorem rect_tb (x J i:ℕ) (hJ:J.testBit i=true):∀ n e:ℕ,e < n->x.testBit e=true ->
  (rect x J n).testBit (12*e+i)=true:=by
 intro n
 induction n with
 | zero=>intro e he;omega
 | succ n ih =>
  intro e he hx
  show ((cond (tb x n) (J<<<(12*n)) 0)|||rect x J n).testBit (12*e+i)=true
  rw [Nat.testBit_or]
  by_cases hen:e=n
  . subst hen
    rw [tb_eq,hx]
    simp [Nat.testBit_shiftLeft,hJ]
  . rw [ih e (by omega) hx]
    simp
theorem rectW_tb (x e i:ℕ) (he:e < 12) (hi:i < 12) (h1:x.testBit e=true)
  (h2:x.testBit (12+i)=false):(rectW x).testBit (12*e+i)=true:=by
 apply rect_tb _ _ _ _ 12 e he h1
 show ((x>>>12)^^^4095).testBit i=true
 rw [Nat.testBit_xor,Nat.testBit_shiftRight,h2,tb4095]
 simp [hi]
def full:ℕ:=0xffffffffffffffffffffffffffffffffffff
theorem full_eq:full=2^144 - 1:=by norm_num [full]
theorem tb_land (a b q:ℕ):(Nat.land a b).testBit q=(a.testBit q&&b.testBit q) :=
 Nat.testBit_and a b q
theorem tb_lor (a b q:ℕ):(Nat.lor a b).testBit q=(a.testBit q||b.testBit q) :=
 Nat.testBit_or a b q
theorem tb_xor (a b q:ℕ):(Nat.xor a b).testBit q=Bool.xor (a.testBit q) (b.testBit q) :=
 Nat.testBit_xor a b q
theorem full_tb (q:ℕ):full.testBit q=decide (q < 144):=by
 rw [full_eq,Nat.testBit_two_pow_sub_one]
theorem land_sub (h a:ℕ) (H:∀ q,h.testBit q=true->a.testBit q=true) :
  Nat.land h a=h:=by
 apply Nat.eq_of_testBit_eq
 intro q
 rw [tb_land]
 cases hh:h.testBit q
 . rfl
 . rw [H q hh];rfl
theorem land_disj (a h:ℕ) (H:∀ q,a.testBit q=true->h.testBit q=true->False) :
  Nat.land a h=0:=by
 apply Nat.eq_of_testBit_eq
 intro q
 rw [tb_land,Nat.zero_testBit]
 cases ha:a.testBit q
 . rfl
 . cases hh:h.testBit q
   . rfl
   . exact (H q ha hh).elim
def orS (x s:ℕ):ℕ:=Nat.lor x (Nat.shiftRight x s)
def orSL (x s:ℕ):ℕ:=Nat.lor x (Nat.shiftLeft x s)
theorem orS_tb (x s q:ℕ):(orS x s).testBit q=(x.testBit q||x.testBit (s+q)):=by
 show (x|||x>>>s).testBit q=_
 rw [Nat.testBit_or,Nat.testBit_shiftRight]
theorem orSL_tb (x s q:ℕ) :
  (orSL x s).testBit q=(x.testBit q||(decide (s<=q)&&x.testBit (q - s))):=by
 show (x|||x<<<s).testBit q=_
 simp only [Nat.testBit_or,Nat.testBit_shiftLeft,ge_iff_le]
theorem orS_ex (k p x n s:ℕ)
  (hx:∀ q,x.testBit q=true->∃ j,j < n/\p.testBit (k*j+q)=true) (q:ℕ)
  (h:(orS x (k*s)).testBit q=true):∃ j,j < n+s/\p.testBit (k*j+q)=true:=by
 rw [orS_tb,Bool.or_eq_true] at h
 rcases h with h | h
 . obtain ⟨j,hj,hp⟩:=hx q h
   exact ⟨j,by omega,hp⟩
 . obtain ⟨j,hj,hp⟩:=hx _ h
   refine ⟨j+s,by omega,?_⟩
   rw [Nat.mul_add,Nat.add_assoc];exact hp
theorem orSL_ex (k p x n s:ℕ)
  (hx:∀ q,x.testBit q=true->∃ j,j < n/\k*j<=q/\p.testBit (q - k*j)=true)
  (q:ℕ) (h:(orSL x (k*s)).testBit q=true) :
  ∃ j,j < n+s/\k*j<=q/\p.testBit (q - k*j)=true:=by
 rw [orSL_tb,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
 rcases h with h | ⟨hs,h⟩
 . obtain ⟨j,hj,hq,hp⟩:=hx q h
   exact ⟨j,by omega,hq,hp⟩
 . obtain ⟨j,hj,hq,hp⟩:=hx _ h
   have e:q - k*(j+s)=q - k*s - k*j:=by rw [Nat.mul_add];omega
   refine ⟨j+s,by omega,?_,?_⟩
   . rw [Nat.mul_add];omega
   . rw [e];exact hp
def rowM:ℕ:=0x1001001001001001001001001001001001
theorem rowM_tb (q:ℕ) (h:rowM.testBit q=true):q < 144/\q % 12=0:=by
 have hlt:q < 144:=by
  by_contra hq
  have h0:rowM.testBit q=false:=by
   apply Nat.testBit_lt_two_pow
   have h1:rowM < 2^144:=by norm_num [rowM]
   have h2:(2:ℕ)^144<=2^q:=Nat.pow_le_pow_right (by norm_num) (by omega)
   omega
  rw [h0] at h
  exact Bool.noConfusion h
 have hall:∀ q:ℕ,q < 144->rowM.testBit q=true->q % 12=0:=by decide +kernel
 exact ⟨hlt,hall q hlt h⟩
def rowsOf (p:ℕ):ℕ:=Nat.land (orS (orS (orS (orS p 6) 3) 1) 1) rowM
def colsOf (p:ℕ):ℕ:=Nat.land (orS (orS (orS (orS p 96) 48) 24) 12) 4095
def hullC (p:ℕ):ℕ :=
 Nat.land (orSL (orSL (orSL (orSL (rowsOf p) 6) 3) 1) 1)
  (orSL (orSL (orSL (orSL (colsOf p) 96) 48) 24) 12)
def hull (p:ℕ):ℕ:=hullC (Nat.land p full)
theorem rowsOf_tb (p q:ℕ) (h:(rowsOf p).testBit q=true) :
  (q < 144/\q % 12=0)/\∃ j,j < 12/\p.testBit (j+q)=true:=by
 unfold rowsOf at h
 rw [tb_land,Bool.and_eq_true] at h
 refine ⟨rowM_tb q h.2,?_⟩
 have h0:∀ q,p.testBit q=true->∃ j,j < 1/\p.testBit (1*j+q)=true :=
  fun q hq=>⟨0,by norm_num,by simpa using hq⟩
 have h1:=orS_ex 1 p _ 1 6 h0
 have h2:=orS_ex 1 p _ _ 3 h1
 have h3:=orS_ex 1 p _ _ 1 h2
 have h4:=orS_ex 1 p _ _ 1 h3
 obtain ⟨j,hj,hp⟩:=h4 q h.1
 exact ⟨j,by omega,by simpa using hp⟩
theorem colsOf_tb (p q:ℕ) (h:(colsOf p).testBit q=true) :
  q < 12/\∃ j,j < 16/\p.testBit (12*j+q)=true:=by
 unfold colsOf at h
 rw [tb_land,Bool.and_eq_true,tb4095,decide_eq_true_eq] at h
 refine ⟨h.2,?_⟩
 have h0:∀ q,p.testBit q=true->∃ j,j < 1/\p.testBit (12*j+q)=true :=
  fun q hq=>⟨0,by norm_num,by simpa using hq⟩
 have h1:=orS_ex 12 p _ 1 8 h0
 have h2:=orS_ex 12 p _ _ 4 h1
 have h3:=orS_ex 12 p _ _ 2 h2
 have h4:=orS_ex 12 p _ _ 1 h3
 obtain ⟨j,hj,hp⟩:=h4 q h.1
 exact ⟨j,by omega,hp⟩
theorem hullC_spec (p:ℕ) (hp:∀ q,p.testBit q=true->q < 144) (q:ℕ)
  (h:(hullC p).testBit q=true) :
  q < 144/\∃ i e',i < 12/\e' < 12/\p.testBit (12*(q/12)+i)=true /\
   p.testBit (12*e'+q % 12)=true:=by
 unfold hullC at h
 rw [tb_land,Bool.and_eq_true] at h
 obtain ⟨hR,hC⟩:=h
 have r0:∀ q,(rowsOf p).testBit q=true ->
   ∃ j,j < 1/\1*j<=q/\(rowsOf p).testBit (q - 1*j)=true :=
  fun q hq=>⟨0,by norm_num,by omega,by simpa using hq⟩
 have r1:=orSL_ex 1 (rowsOf p) _ 1 6 r0
 have r2:=orSL_ex 1 (rowsOf p) _ _ 3 r1
 have r3:=orSL_ex 1 (rowsOf p) _ _ 1 r2
 have r4:=orSL_ex 1 (rowsOf p) _ _ 1 r3
 obtain ⟨j,hj,hjq,hr⟩:=r4 q hR
 obtain ⟨⟨hb,hm⟩,i,hi,hpi⟩:=rowsOf_tb p _ hr
 have c0:∀ q,(colsOf p).testBit q=true ->
   ∃ j,j < 1/\12*j<=q/\(colsOf p).testBit (q - 12*j)=true :=
  fun q hq=>⟨0,by norm_num,by omega,by simpa using hq⟩
 have c1:=orSL_ex 12 (colsOf p) _ 1 8 c0
 have c2:=orSL_ex 12 (colsOf p) _ _ 4 c1
 have c3:=orSL_ex 12 (colsOf p) _ _ 2 c2
 have c4:=orSL_ex 12 (colsOf p) _ _ 1 c3
 obtain ⟨j',hj',hjq',hc⟩:=c4 q hC
 obtain ⟨hlt,e',he',hpe⟩:=colsOf_tb p _ hc
 have e1:i+(q - 1*j)=12*(q/12)+i:=by omega
 have e2:q - 12*j'=q % 12:=by omega
 rw [e1] at hpi
 rw [e2] at hpe
 have hb':=hp _ hpe
 exact ⟨by omega,i,e',hi,by omega,hpi,hpe⟩
theorem hull_spec (p q:ℕ) (h:(hull p).testBit q=true) :
  q < 144/\∃ i e',i < 12/\e' < 12/\p.testBit (12*(q/12)+i)=true /\
   p.testBit (12*e'+q % 12)=true:=by
 have hp:∀ q,(Nat.land p full).testBit q=true->q < 144:=by
  intro q hq
  rw [tb_land,full_tb,Bool.and_eq_true,decide_eq_true_eq] at hq
  exact hq.2
 obtain ⟨h1,i,e',hi,he,ha,hb⟩:=hullC_spec _ hp q h
 rw [tb_land,Bool.and_eq_true] at ha hb
 exact ⟨h1,i,e',hi,he,ha.1,hb.1⟩
def tw:List ℕ->ℕ->ℕ->ℕ
 | [],_,t=>t
 | a::l,o,t=>tw l (Nat.lor o a) (Nat.lor t (Nat.land o a))
def priv (t a:ℕ):ℕ:=hull (Nat.land a (Nat.xor t full))
def hullsOK (t:ℕ):List ℕ->ℕ->Bool
 | [],_=>true
 | a::l,acc=>Nat.beq (Nat.land (priv t a) a) (priv t a) &&
   (Nat.beq (Nat.land acc (priv t a)) 0&&hullsOK t l (Nat.lor acc (priv t a)))
def avOK1 (as:List ℕ):Bool:=hullsOK (tw as 0 0) as 0
def orL:List ℕ->ℕ
 | []=>0
 | a::l=>Nat.lor a (orL l)
def rectOK1 (l:List ℕ):Bool:=avOK1 (l.map rectW)
def IsRect (R:ℕ->Prop):Prop :=
 ∀ e i e' i':ℕ,e < 12->i < 12->e' < 12->i' < 12 ->
  R (12*e+i)->R (12*e'+i')->R (12*e+i')
def Part (zs:List ((ℕ->Prop)×ℕ)):Prop :=
 (∀ z ∈ zs,IsRect z.1) /\
 (∀ z ∈ zs,∀ q,z.1 q->q < 144) /\
 (zs.Pairwise (fun z z'=>∀ q,z.1 q->z'.1 q->False)) /\
 (∀ q,q < 144->∃ z ∈ zs,z.1 q) /\
 (∀ z ∈ zs,∀ q,z.1 q->z.2.testBit q=true)
theorem Part.rect {zs:List ((ℕ->Prop)×ℕ)} (h:Part zs) :
  ∀ z ∈ zs,IsRect z.1:=h.1
theorem Part.disj {zs:List ((ℕ->Prop)×ℕ)} (h:Part zs) :
  zs.Pairwise (fun z z'=>∀ q,z.1 q->z'.1 q->False):=h.2.2.1
theorem Part.cov {zs:List ((ℕ->Prop)×ℕ)} (h:Part zs) :
  ∀ q,q < 144->∃ z ∈ zs,z.1 q:=h.2.2.2.1
theorem Part.sub {zs:List ((ℕ->Prop)×ℕ)} (h:Part zs) :
  ∀ z ∈ zs,∀ q,z.1 q->z.2.testBit q=true:=h.2.2.2.2
theorem pw_forall {α:Type} {R:α->α->Prop} (hs:∀ a b,R a b->R b a) :
  ∀ l:List α,l.Pairwise R->∀ a ∈ l,∀ b ∈ l,a≠b->R a b:=by
 intro l
 induction l with
 | nil=>intro _ a ha;simp at ha
 | cons x l ih =>
  intro h a ha b hb hab
  rw [List.pairwise_cons] at h
  rcases List.mem_cons.mp ha with ha' | ha'
  . rcases List.mem_cons.mp hb with hb' | hb'
    . exact absurd (ha'.trans hb'.symm) hab
    . rw [ha'];exact h.1 b hb'
  . rcases List.mem_cons.mp hb with hb' | hb'
    . rw [hb'];exact hs _ _ (h.1 a ha')
    . exact ih h.2 a ha' b hb' hab
theorem tw_spec (q:ℕ):∀ (as:List ℕ) (o t:ℕ),(tw as o t).testBit q=false ->
  t.testBit q=false/\(o.testBit q=true->∀ a ∈ as,a.testBit q=false) /\
  as.Pairwise (fun a b=>¬ (a.testBit q=true/\b.testBit q=true)):=by
 intro as
 induction as with
 | nil=>intro o t h;exact ⟨h,fun _ a ha=>by simp at ha,List.Pairwise.nil⟩
 | cons a l ih =>
  intro o t h
  obtain ⟨h1,h2,h3⟩:=ih (Nat.lor o a) (Nat.lor t (Nat.land o a)) h
  rw [tb_lor,Bool.or_eq_false_iff,tb_land] at h1
  refine ⟨h1.1,?_,?_⟩
  . intro ho b hb
    rcases List.mem_cons.mp hb with rfl | hb
    . have h4:=h1.2
      rw [ho] at h4
      simpa using h4
    . exact h2 (by rw [tb_lor,ho];rfl) b hb
  . refine List.pairwise_cons.mpr ⟨?_,h3⟩
    intro b hb hab
    have h4:=h2 (by rw [tb_lor,hab.1];simp) b hb
    rw [h4] at hab
    exact Bool.noConfusion hab.2
theorem priv_in {zs:List ((ℕ->Prop)×ℕ)} (hP:Part zs):∀ z ∈ zs,∀ q,
  (priv (tw (zs.map Prod.snd) 0 0) z.2).testBit q=true->z.1 q:=by
 intro z hz q hq
 obtain ⟨hq144,i,e',hi,he',ha,hb⟩:=hull_spec _ q hq
 have key:∀ x,x < 144 ->
   (Nat.land z.2 (Nat.xor (tw (zs.map Prod.snd) 0 0) full)).testBit x=true->z.1 x:=by
  intro x hx hbit
  rw [tb_land,tb_xor,full_tb,Bool.and_eq_true] at hbit
  obtain ⟨hzx,ht⟩:=hbit
  have ht':(tw (zs.map Prod.snd) 0 0).testBit x=false:=by simpa [hx] using ht
  obtain ⟨_,_,hpw⟩:=tw_spec x _ 0 0 ht'
  rw [List.pairwise_map] at hpw
  obtain ⟨z',hz',hzq⟩:=hP.cov x hx
  by_cases hzz:z'=z
  . rw [← hzz];exact hzq
  . exfalso
    exact pw_forall (fun a b h h'=>h ⟨h'.2,h'.1⟩) zs hpw z' hz' z hz hzz
     ⟨hP.sub z' hz' x hzq,hzx⟩
 have h1:=key _ (by omega) ha
 have h2:=key _ (by omega) hb
 have h3:=hP.rect z hz (q/12) i e' (q % 12) (by omega) hi he' (Nat.mod_lt _ (by norm_num))
  h1 h2
 rwa [Nat.div_add_mod] at h3
theorem hullsOK_sound (t:ℕ):∀ (zs:List ((ℕ->Prop)×ℕ)) (acc:ℕ),
  (∀ z ∈ zs,∀ q,(priv t z.2).testBit q=true->z.1 q) ->
  (∀ z ∈ zs,∀ q,z.1 q->z.2.testBit q=true) ->
  zs.Pairwise (fun z z'=>∀ q,z.1 q->z'.1 q->False) ->
  (∀ q,acc.testBit q=true->∀ z ∈ zs,¬ z.1 q) ->
  hullsOK t (zs.map Prod.snd) acc=true:=by
 intro zs
 induction zs with
 | nil=>intros;rfl
 | cons z zs ih =>
  intro acc hh hs hd ha
  rw [List.pairwise_cons] at hd
  have hz:=hh z List.mem_cons_self
  have e1:=land_sub _ _ (fun q hq=>hs z List.mem_cons_self q (hz q hq))
  have e2:=land_disj acc (priv t z.2) (fun q h1 h2=>ha q h1 z List.mem_cons_self (hz q h2))
  have e3:=ih (Nat.lor acc (priv t z.2)) (fun z' hz'=>hh z' (List.mem_cons_of_mem _ hz'))
   (fun z' hz'=>hs z' (List.mem_cons_of_mem _ hz')) hd.2 (fun q hq z' hz' hz'q=>by
    rw [tb_lor,Bool.or_eq_true] at hq
    rcases hq with hq | hq
    . exact ha q hq z' (List.mem_cons_of_mem _ hz') hz'q
    . exact hd.1 z' hz' q (hz q hq) hz'q)
  show (Nat.beq (Nat.land (priv t z.2) z.2) (priv t z.2) &&
   (Nat.beq (Nat.land acc (priv t z.2)) 0 &&
    hullsOK t (zs.map Prod.snd) (Nat.lor acc (priv t z.2))))=true
  rw [e1,e2,e3,Nat.beq_refl]
  rfl
theorem avOK1_sound {zs:List ((ℕ->Prop)×ℕ)} (hP:Part zs) :
  avOK1 (zs.map Prod.snd)=true :=
 hullsOK_sound _ zs 0 (priv_in hP) hP.sub hP.disj (fun q hq=>by simp at hq)
def avOK1Cov (as:List ℕ):Bool :=
 Nat.beq (Nat.land (orL as) full) full&&avOK1 as
theorem orL_tb (q:ℕ):∀ as:List ℕ,(orL as).testBit q=true<->∃ a ∈ as,a.testBit q=true
 | []=>by simp [orL]
 | a::l=>by
  simp only [orL,tb_lor,Bool.or_eq_true,List.mem_cons,exists_eq_or_imp,orL_tb q l]
theorem avOK1Cov_sound {zs:List ((ℕ->Prop)×ℕ)} (hP:Part zs) :
  avOK1Cov (zs.map Prod.snd)=true:=by
 unfold avOK1Cov
 rw [Bool.and_eq_true]
 refine ⟨?_,avOK1_sound hP⟩
 rw [Nat.beq_eq]
 apply Nat.eq_of_testBit_eq
 intro q
 rw [tb_land,full_tb]
 by_cases hq:q < 144
 . obtain ⟨z,hz,hzq⟩:=hP.cov q hq
   have h1:(orL (zs.map Prod.snd)).testBit q=true :=
    (orL_tb q _).mpr ⟨z.2,List.mem_map_of_mem hz,hP.sub z hz q hzq⟩
   simp [hq,h1]
 . simp [hq]
end PackedRect
def f9 (w:(Nat×Nat×Nat)):Nat:=w.1
def p6 (mask target:Nat) (stock:List Nat) (entry:(Nat×Nat×Nat)):Bool :=
 let (w,p,n):=entry
 mask.testBit p&&mask.testBit n&&target.testBit p&&!target.testBit n &&
  (w.testBit p != w.testBit n) &&
  stock.all (fun x=>x==w||x.testBit p==x.testBit n)
theorem R9 {stock:List Nat} {entry:(Nat×Nat×Nat)} {S:Finset Nat} {k t:Nat}
  (ok:p6 mask target stock entry=true)
  (sub:∀ w ∈ S,w ∈ stock) (live:LiveWord mask target k t S) :
  f9 entry ∈ S:=by
 obtain ⟨w,p,n⟩:=entry
 simp only [p6,Bool.and_eq_true] at ok
 obtain ⟨⟨⟨⟨⟨mp,mn⟩,tp⟩,tn⟩,unequal⟩,rest⟩:=ok
 by_contra no
 have all:∀ x ∈ S,j2 p n x:=by
  intro x hx
  have h:=List.all_eq_true.mp rest x (sub x hx)
  have hw:x≠w:=fun e=>no (by simpa [f9,e] using hx)
  simpa [hw,j2] using h
 have agree:=H3 live (mp.trans mn.symm) all
 have falseBit:target.testBit n=false:=by simpa using tn
 simp [j2,tp,falseBit] at agree
theorem Dk {stock:List Nat} {witnesses:List (Nat×Nat×Nat)} {S:Finset Nat} {k t:Nat}
  (ok:witnesses.all (p6 mask target stock)=true)
  (sub:∀ w ∈ S,w ∈ stock) (live:LiveWord mask target k t S) :
  (witnesses.map f9).toFinset ⊆ S:=by
 intro w hw
 obtain ⟨entry,mem,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hw)
 exact R9 (List.all_eq_true.mp ok entry mem) sub live
theorem Eq {stock cutStock:List Nat} {witnesses:List (Nat×Nat×Nat)} {minimum cut prior:Nat}
  (proper:a5 mask target)
  (masked:∀ w ∈ stock,E mask w)
  (ok:witnesses.all (p6 mask target stock)=true)
  (submask:mask&&&cut=cut)
  (cutProper:a5 cut (target&&&cut))
  (supplies:∀ w ∈ stock,K cut cutStock (w&&&cut))
  (known:M cut cutStock (target&&&cut) prior)
  (bound:minimum<=prior+(i1 cut (witnesses.map f9).toFinset).card) :
  M mask stock target minimum:=by
 intro values build hit
 obtain ⟨k,t,S,hk,live,sub⟩:=S8 masked build hit proper
 have subW:=Dk ok sub live
 have subFlat:i1 cut (witnesses.map f9).toFinset ⊆ i1 cut S :=
  Finset.filter_subset_filter _ subW
 have card:=Finset.card_le_card subFlat
 have pf:¬b0 cut target:=by simpa [b0,a5] using cutProper
 obtain ⟨n,budget,built⟩:=H0 live cut submask pf
 have starts:∀ w ∈ e0 cut S,K cut cutStock w:=by
  intro w hw
  simp only [e0,t6,Finset.mem_insert,Finset.mem_image] at hw
  rcases hw with rfl | rfl | ⟨x,hx,rfl⟩
  . exact Or.inl rfl
  . exact Or.inr (Or.inl rfl)
  . exact supplies _ (sub _ hx)
 obtain ⟨ys,len,built',out⟩:=F0 built starts
 have b9:=known ys built' out
 omega
def a4 (stock:List Nat) (codes:List Nat):List (Nat×Nat×Nat) :=
 List.rec [] (fun code _ rest =>
  (stock.getD (code>>>18) 0,(code>>>9)&&&511,code&&&511)::rest) codes
def K7 (mask goal:Nat) (select:Fin rows->Fin rows):Prop :=
 Function.Surjective select/\a3 select mask=mask/\a3 select goal=goal
def D2 (m:(List (Nat×Nat)×List (Nat×Nat))) (w:Nat):Nat :=
 let left:=List.rec 0 (fun (part,n) _ acc=>((w&&&part)<<<n)|||acc) m.1
 let right:=List.rec 0 (fun (part,n) _ acc=>((w&&&part)>>>n)|||acc) m.2
 left|||right
def g3 (f:Nat->Nat):Prop :=
 ∀ w i,(f w).testBit i=true<->∃ j,w.testBit j=true/\(f (2^j)).testBit i=true
theorem T9:g3 (fun _=>0):=by
 simp [g3]
theorem G9 {f g:Nat->Nat} (hf:g3 f) (hg:g3 g) :
  g3 (fun w=>f w|||g w):=by
 intro w i
 change ((f w|||g w).testBit i=true)<->_
 simp only [Nat.testBit_or,Bool.or_eq_true]
 rw [hf w i,hg w i]
 constructor
 . rintro (⟨j,hw,hj⟩ | ⟨j,hw,hj⟩)
   . exact ⟨j,hw,Or.inl hj⟩
   . exact ⟨j,hw,Or.inr hj⟩
 . rintro ⟨j,hw,hj | hj⟩
   . exact Or.inl ⟨j,hw,hj⟩
   . exact Or.inr ⟨j,hw,hj⟩
theorem En (mask n:Nat):g3 (fun w=>(w&&&mask)<<<n):=by
 intro w i
 simp only [Nat.testBit_shiftLeft,Nat.testBit_and,Nat.testBit_two_pow,
  Bool.and_eq_true,decide_eq_true_eq]
 constructor
 . rintro ⟨h,hw,hm⟩
   exact ⟨i-n,hw,h,rfl,hm⟩
 . rintro ⟨j,hw,h,rfl,hm⟩
   exact ⟨h,hw,hm⟩
theorem T2 (mask n:Nat):g3 (fun w=>(w&&&mask)>>>n):=by
 intro w i
 simp only [Nat.testBit_shiftRight,Nat.testBit_and,Nat.testBit_two_pow,
  Bool.and_eq_true,decide_eq_true_eq]
 constructor
 . rintro ⟨hw,hm⟩
   exact ⟨n+i,hw,rfl,hm⟩
 . rintro ⟨j,hw,rfl,hm⟩
   exact ⟨hw,hm⟩
theorem Er (move:(List (Nat×Nat)×List (Nat×Nat))):g3 (D2 move):=by
 obtain ⟨left,right⟩:=move
 unfold D2
 apply G9
 . induction left with
   | nil=>exact T9
   | cons entry rest ih =>
    obtain ⟨part,count⟩:=entry
    exact G9 (En part count) ih
 . induction right with
   | nil=>exact T9
   | cons entry rest ih =>
    obtain ⟨part,count⟩:=entry
    exact G9 (T2 part count) ih
def b8 (move:(List (List (Nat×Nat)×List (Nat×Nat)))) (w:Nat):Nat :=
 (List.rec (motive:=fun _=>Nat->Nat) id
  (fun step _ next w=>next (D2 step w)) move) w
theorem Fk:g3 id:=by
 intro w i
 change w.testBit i=true<->∃ j,w.testBit j=true/\(2^j).testBit i=true
 simp [Nat.testBit_two_pow]
theorem T8 {f g:Nat->Nat} (hf:g3 f) (hg:g3 g) :
  g3 (fun w=>f (g w)):=by
 intro w i
 change (f (g w)).testBit i=true<->∃ j,w.testBit j=true/\(f (g (2^j))).testBit i=true
 rw [hf]
 constructor
 . rintro ⟨j,gj,fj⟩
   obtain ⟨k,wk,gk⟩:=(hg w j).mp gj
   exact ⟨k,wk,(hf (g (2^k)) i).mpr ⟨j,gk,fj⟩⟩
 . rintro ⟨j,wj,h⟩
   obtain ⟨k,gk,fk⟩:=(hf (g (2^j)) i).mp h
   exact ⟨k,(hg w k).mpr ⟨j,wj,gk⟩,fk⟩
theorem F8 (move:(List (List (Nat×Nat)×List (Nat×Nat)))):g3 (b8 move):=by
 induction move with
 | nil=>exact Fk
 | cons op ops ih =>
  change g3 (fun w=>b8 ops (D2 op w))
  exact T8 ih (Er op)
def k7 (axes:List Nat) (offset row:Nat):Nat :=
 offset^^^(List.rec (motive:=fun _=>Nat->Nat) (fun _=>0)
  (fun j _ next i=>(if row.testBit i then 1<<<j else 0)|||next (i+1)) axes) 0
theorem Es (select:Fin rows->Fin rows):g3 (a3 select):=by
 intro w i
 by_cases inside:i < rows
 . let ii:Fin rows:=⟨i,inside⟩
   change (a3 select w).testBit ii.val=true<->_
   rw [z0]
   constructor
   . intro h
     refine ⟨(select ii).val,h,?_⟩
     change (a3 select (2^(select ii).val)).testBit ii.val=true
     rw [z0,Nat.testBit_two_pow]
     simp
   . rintro ⟨j,h,bit⟩
     change (a3 select (2^j)).testBit ii.val=true at bit
     rw [z0,Nat.testBit_two_pow,decide_eq_true_eq] at bit
     exact bit ▸ h
 . rw [F3 _ _ _ (Nat.le_of_not_gt inside)]
   simp [F3 _ _ _ (Nat.le_of_not_gt inside)]
theorem Dg {select:Fin rows->Fin rows} {mask:Nat} {move:(List (List (Nat×Nat)×List (Nat×Nat)))}
  (bounded:E (B rows) mask)
  (basis:∀ i:Fin rows,mask.testBit i.val=true ->
   b8 move (2^i.val)=a3 select (2^i.val))
  {w:Nat} (masked:E mask w):b8 move w=a3 select w:=by
 apply Nat.eq_of_testBit_eq
 intro i
 apply Bool.eq_iff_iff.mpr
 rw [F8,Es]
 have source {j:Nat} (bit:w.testBit j=true) :
   b8 move (2^j)=a3 select (2^j):=by
  have m:mask.testBit j=true:=by
   have eq:=congrArg (fun x:Nat=>x.testBit j) masked
   simpa [Nat.testBit_and,bit] using eq
  have within:j < rows:=by
   have eq:=congrArg (fun x:Nat=>x.testBit j) bounded
   simpa [Nat.testBit_and,B,Nat.testBit_two_pow_sub_one,m] using eq
  exact basis ⟨j,within⟩ m
 constructor <;> rintro ⟨j,hj,hi⟩
 . exact ⟨j,hj,by rwa [← source hj]⟩
 . exact ⟨j,hj,by rwa [source hj]⟩
theorem Fc {select inverse:Fin rows->Fin rows}
  (left:∀ i,inverse (select i)=i) :
  ∀ j:Fin rows,select (inverse j)=j ->
   a3 select (2^j.val)=2^(inverse j).val:=by
 intro j right
 apply Nat.eq_of_testBit_eq
 intro i
 by_cases inside:i < rows
 . let pos:Fin rows:=⟨i,inside⟩
   change (a3 select (2^j.val)).testBit pos.val=_
   rw [z0,Nat.testBit_two_pow,Nat.testBit_two_pow]
   apply (Bool.eq_iff_iff).mpr
   simp only [decide_eq_true_eq]
   constructor
   . intro eq
     have e:j=select pos:=Fin.ext eq
     rw [e,left]
   . intro eq
     have hp:inverse j=pos:=Fin.ext eq
     rw [← hp,right]
 . rw [F3 _ _ _ (Nat.le_of_not_gt inside),Nat.testBit_two_pow]
   have ne:(inverse j).val≠i:=by have:=(inverse j).isLt;omega
   simp [ne]
theorem Dt {select inverse:Fin rows->Fin rows} {mask goal:Nat} {move:(List (List (Nat×Nat)×List (Nat×Nat)))}
  (left:∀ i,inverse (select i)=i)
  (right:∀ i,select (inverse i)=i)
  (bm:E (B rows) mask)
  (gm:E mask goal)
  (basis:∀ i:Fin rows,mask.testBit i.val=true ->
   b8 move (2^i.val)=2^(inverse i).val)
  (sameMask:b8 move mask=mask) (sameGoal:b8 move goal=goal) :
  K7 mask goal select/\∀ w,E mask w->b8 move w=a3 select w:=by
 have agree {w:Nat} (hw:E mask w):b8 move w=a3 select w :=
  Dg bm (fun i h=>(basis i h).trans (Fc left i (right i)).symm) hw
 exact ⟨⟨fun i=>⟨inverse i,right i⟩,(agree (by simp [E])).symm.trans sameMask,
  (agree gm).symm.trans sameGoal⟩,fun _ h=>agree h⟩
theorem W3 {mask w:Nat} (bm:E (B rows) mask)
  (bw:E mask w):E (B rows) w:=by
 unfold E at *
 rw [← bw,Nat.land_assoc,bm,bw]
theorem Dy {mask goal:Nat} {select:Fin rows->Fin rows}
  (auto:K7 mask goal select) (maskBounds:E (B rows) mask)
  {k t:Nat} {S:Finset Nat} (live:LiveWord mask goal k t S)
  (masked:∀ w ∈ S,E mask w) :
  LiveWord mask goal k t (S.image (a3 select)):=by
 let f:=a3 select
 have hmask:f mask=mask:=auto.2.1
 have inj {a b:Nat} (ma:E mask a) (mb:E mask b) :
   f a=f b->a=b :=
  Hf select auto.1 (W3 maskBounds ma) (W3 maskBounds mb)
 have proper {a:Nat} (ma:E mask a) (ha:a5 mask a) :
   a5 mask (f a):=by
  exact ⟨fun eq=>ha.1 (inj ma (by simp [E]) (eq.trans (Fs select).symm)),
   fun eq=>ha.2 (inj ma (by simp [E]) (eq.trans hmask.symm))⟩
 have freshImage {S:Finset Nat} {v:Nat} (hv:v ∉ S) (mv:E mask v)
   (ms:∀ w ∈ S,E mask w):f v ∉ S.image f:=by
  intro hw
  obtain ⟨w,hs,eq⟩:=Finset.mem_image.mp hw
  exact hv (inj (ms w hs) mv eq ▸ hs)
 induction live using LiveWord.ind with
 | stop hp =>
  rw [Finset.image_singleton,auto.2.2]
  exact LiveWord.stop hp
 | @unary k t U a ha fresh tail ih =>
  let v:=mask^^^a
  have ma:=masked a (Finset.mem_insert_self ..)
  have mv:E mask v:=by
   apply C0 (bank:=[a]) (by simpa using ma)
   exact Or.inl ⟨a,Or.inr (Or.inr (by simp)),rfl⟩
  have hnew:∀ w ∈ insert v U,E mask w:=by
   intro w h
   rcases Finset.mem_insert.mp h with rfl | hU
   . exact mv
   . exact masked _ (Finset.mem_insert_of_mem hU)
  have fve:f v=mask^^^f a:=by
   change a3 select (mask^^^a)=_
   rw [Hg,auto.2.1]
  have ht:=ih hnew
  have hf:=freshImage fresh mv masked
  change LiveWord mask goal (k+1) (t+1) ((insert a U).image f)
  rw [Finset.image_insert] at ht hf
  change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
  rw [fve] at ht hf
  rw [Finset.image_insert]
  exact LiveWord.unary (proper ma ha) hf ht
 | @binary k t U a b op pa pb ab fresh tail ih =>
  let v:=F op a b
  have ma:=masked a (Finset.mem_insert_self ..)
  have mb:=masked b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
  have mv:E mask v:=by
   apply C0 (bank:=[a,b]) (by simpa using And.intro ma mb)
   exact Or.inr ⟨a,b,Or.inr (Or.inr (by simp)),Or.inr (Or.inr (by simp)),by
    cases op <;> simp [v,F]⟩
  have hnew:∀ w ∈ insert v U,E mask w:=by
   intro w h
   rcases Finset.mem_insert.mp h with rfl | hU
   . exact mv
   . exact masked _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU))
  have fve:f v=F op (f a) (f b):=by
   cases op
   . exact He ..
   . exact Hu ..
  have ht:=ih hnew
  have hf:=freshImage fresh mv masked
  change LiveWord mask goal (k+1) t ((insert a (insert b U)).image f)
  rw [Finset.image_insert] at ht
  change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
  rw [fve] at ht
  rw [Finset.image_insert,Finset.image_insert,fve] at hf
  rw [Finset.image_insert,Finset.image_insert]
  exact LiveWord.binary (proper ma pa) (proper mb pb) (fun h=>ab (inj ma mb h)) hf ht
def y5 (m:(List (List (Nat×Nat)×List (Nat×Nat)))) (ws:List Nat):List Nat :=
 List.rec [] (fun w _ next=>a0 (b8 m w) next) ws
theorem Gq {m:(List (List (Nat×Nat)×List (Nat×Nat)))} {ws:List Nat} {select:Fin rows->Fin rows}
  (agree:∀ w ∈ ws,b8 m w=a3 select w) :
  (y5 m ws).toFinset=ws.toFinset.image (a3 select):=by
 induction ws with
 | nil=>simp [y5]
 | cons w ws ih =>
  change (a0 (b8 m w) (y5 m ws)).toFinset=_
  rw [B2,ih (fun w hw=>agree _ (List.mem_cons_of_mem _ hw)),
   agree _ List.mem_cons_self,List.toFinset_cons,Finset.image_insert]
def f2 (chart:({ rows:List Nat // rows.length=24 })) (i:Nat):Nat :=
 chart.val.getD i 0
def k0 (w:Nat) (rows:List Nat):Nat :=
 List.rec 0 (fun r _ packed=>((w>>>r)&&&1)|||(packed<<<1)) rows
theorem Ev (w:Nat) (rows:List Nat) (i:Nat) (hi:i < rows.length) :
  (k0 w rows).testBit i=w.testBit (rows.getD i 0):=by
 induction rows generalizing i with
 | nil=>simp at hi
 | cons row rows ih =>
  change (((w>>>row)&&&1)|||(k0 w rows<<<1)).testBit i=_
  rw [Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_shiftLeft]
  cases i with
  | zero=>simp
  | succ i =>
   have lt:i < rows.length:=by simpa using hi
   simp [ih i lt,Nat.testBit_succ]
def d8 (chart:({ rows:List Nat // rows.length=24 })) (w:Nat):Nat:=k0 w chart.val
def d5 (mask goal:Nat) (chart:({ rows:List Nat // rows.length=24 })):Prop :=
 (∀ i:Fin 12,mask.testBit (f2 chart i.val)=true/\goal.testBit (f2 chart i.val)=true) /\
 (∀ i:Fin 12,mask.testBit (f2 chart (12+i.val))=true/\goal.testBit (f2 chart (12+i.val))=false)
def W5 (mask goal:Nat) (chart:Option ({ rows:List Nat // rows.length=24 })):Bool :=
 chart.all fun c=>@decide (d5 mask goal c) (by unfold d5;infer_instance)
theorem Ew {mask goal:Nat} {chart:Option ({ rows:List Nat // rows.length=24 })}
  (ok:W5 mask goal chart=true) (c:({ rows:List Nat // rows.length=24 })) (eq:chart=some c) :
  d5 mask goal c:=by
 subst chart
 unfold d5
 exact of_decide_eq_true ok
theorem v0 (chart:({ rows:List Nat // rows.length=24 })) (w:Nat) {i:Nat} (hi:i < 24) :
  (d8 chart w).testBit i=w.testBit (f2 chart i):=by
 exact Ev w chart.val i (by rw [chart.property];exact hi)
theorem y4 {mask goal:Nat} {chart:({ rows:List Nat // rows.length=24 })}
  (ok:d5 mask goal chart) {i:Nat} (hi:i < 12) :
  mask.testBit (f2 chart i)=true:=(ok.1 ⟨i,hi⟩).1
theorem q0 {mask goal:Nat} {chart:({ rows:List Nat // rows.length=24 })}
  (ok:d5 mask goal chart) {i:Nat} (hi:i < 12) :
  goal.testBit (f2 chart i)=true:=(ok.1 ⟨i,hi⟩).2
theorem y3 {mask goal:Nat} {chart:({ rows:List Nat // rows.length=24 })}
  (ok:d5 mask goal chart) {i:Nat} (hi:i < 12) :
  mask.testBit (f2 chart (12+i))=true:=(ok.2 ⟨i,hi⟩).1
theorem p9 {mask goal:Nat} {chart:({ rows:List Nat // rows.length=24 })}
  (ok:d5 mask goal chart) {i:Nat} (hi:i < 12) :
  goal.testBit (f2 chart (12+i))=false:=(ok.2 ⟨i,hi⟩).2
theorem Dr {mask goal:Nat} {chart:({ rows:List Nat // rows.length=24 })} {ws:List Nat}
  (ok:d5 mask goal chart) (nd:ws.Nodup) (kw:W1 goal ws.toFinset) :
  PackedRect.rectOK1 (ws.map (d8 chart))=true:=by
 obtain ⟨f,good,rectangle⟩:=kw
 let label:=fun p n=>f (f2 chart p) (f2 chart (12+n))
 let part:=fun w=>((fun q:Nat=>q < 144/\label (q/12) (q % 12)=w),
  PackedRect.rectW (d8 chart w))
 have partition:PackedRect.Part (ws.map part):=by
  refine ⟨?_,?_,?_,?_,?_⟩
  . intro z hz
    obtain ⟨w,_,rfl⟩:=List.mem_map.mp hz
    intro p n p' n' hp hn hp' hn' h h'
    have divmod (a b:Nat) (lt:b < 12):(12*a+b)/12=a/\(12*a+b) % 12=b:=by omega
    have h1:=h.2
    have h2:=h'.2
    rw [(divmod p n hn).1,(divmod p n hn).2] at h1
    rw [(divmod p' n' hn').1,(divmod p' n' hn').2] at h2
    refine ⟨by omega,?_⟩
    rw [(divmod p n' hn').1,(divmod p n' hn').2]
    exact (rectangle _ _ _ _ (q0 ok hp) (q0 ok hp') (p9 ok hn)
     (p9 ok hn') (h1.trans h2.symm)).trans h1
  . intro z hz q hq
    obtain ⟨w,_,rfl⟩:=List.mem_map.mp hz
    exact hq.1
  . rw [List.pairwise_map]
    exact List.Pairwise.imp (fun hne q h1 h2=>hne (h1.2.symm.trans h2.2)) nd
  . intro q hq
    have member:=(good _ _ (q0 ok (show q/12 < 12 by omega))
     (p9 ok (Nat.mod_lt q (by decide:0 < 12)))).1
    exact ⟨_,List.mem_map.mpr ⟨_,List.mem_toFinset.mp member,rfl⟩,hq,rfl⟩
  . intro z hz q hq
    obtain ⟨w,_,rfl⟩:=List.mem_map.mp hz
    obtain ⟨bound,same⟩:=hq
    have hp:q/12 < 12:=by omega
    have hn:q % 12 < 12:=Nat.mod_lt _ (by decide)
    have h:=(good _ _ (q0 ok hp) (p9 ok hn)).2
    change (label (q/12) (q % 12)).testBit (f2 chart (q/12))=true /\
     (label (q/12) (q % 12)).testBit (f2 chart (12+q % 12))=false at h
    rw [same] at h
    have bit:=PackedRect.rectW_tb (d8 chart w) (q/12) (q % 12) hp hn
     ((v0 chart w (by omega)).trans h.1)
     ((v0 chart w (by omega)).trans h.2)
    rwa [Nat.div_add_mod] at bit
 have hw:=PackedRect.avOK1_sound partition
 simpa only [PackedRect.rectOK1,List.map_map,Function.comp_def,part] using hw
theorem Hk {goal mask:Nat} {chart:({ rows:List Nat // rows.length=24 })} {ws:List Nat} {fuel:Nat}
  (ok:d5 mask goal chart) (tight:ws.length=fuel+1)
  (viable:g8 mask goal (fuel,ws,[])):PackedRect.rectOK1 (ws.map (d8 chart))=true:=by
 obtain ⟨nd,k,t,cap,live⟩:=viable
 change k<=fuel at cap
 have card:=(l9 live).2
 rw [List.toFinset_card_of_nodup nd] at card
 change ws.length+t<=k+1 at card
 have ht0:t=0:=by omega
 subst ht0
 have hk:ws.toFinset.card=k+1:=by
  have q:ws.toFinset.card=ws.length:=List.toFinset_card_of_nodup nd
  omega
 exact Dr ok nd (Gt live hk)
def L (mask:Nat) (sign:Nat->Bool) (w:Nat):Nat :=
 if sign w then mask^^^w else w
def E5 (mask goal:Nat) (ws:Finset Nat) (sign:Nat->Bool):Prop :=
 ∃ f:Nat->Nat->Nat,
  (∀ e i,mask.testBit e=true->goal.testBit e=true ->
   mask.testBit i=true->goal.testBit i=false ->
   f e i ∈ ws/\(L mask sign (f e i)).testBit e=true /\
    (L mask sign (f e i)).testBit i=false) /\
  (∀ e i e' i',mask.testBit e=true->goal.testBit e=true ->
   mask.testBit e'=true->goal.testBit e'=true ->
   mask.testBit i=true->goal.testBit i=false ->
   mask.testBit i'=true->goal.testBit i'=false ->
   f e i=f e' i'->f e i'=f e i)
theorem B0 (mask goal:Nat) (D D':Finset Nat) (sign sign':Nat->Bool)
  (u v w:Nat) (c:Nat->Nat->Bool) (f:Nat->Nat->Nat)
  (hu:u ∈ D) (hv:v ∈ D) (huv:u≠v) (huD:u ∉ D') (hvD:v ∉ D')
  (hsub:∀ x ∈ D',x≠w->x ∈ D/\sign x=sign' x)
  (hf:∀ e i,mask.testBit e=true->goal.testBit e=true ->
   mask.testBit i=true->goal.testBit i=false ->
   f e i ∈ D'/\(L mask sign' (f e i)).testBit e=true /\
    (L mask sign' (f e i)).testBit i=false)
  (hr:∀ e i e' i',mask.testBit e=true->goal.testBit e=true ->
   mask.testBit e'=true->goal.testBit e'=true ->
   mask.testBit i=true->goal.testBit i=false ->
   mask.testBit i'=true->goal.testBit i'=false ->
   f e i=f e' i'->f e i'=f e i)
  (hcu:∀ e i,mask.testBit e=true->mask.testBit i=true ->
   (L mask sign' w).testBit e=true->(L mask sign' w).testBit i=false ->
   c e i=true->(L mask sign u).testBit e=true/\(L mask sign u).testBit i=false)
  (hcv:∀ e i,mask.testBit e=true->mask.testBit i=true ->
   (L mask sign' w).testBit e=true->(L mask sign' w).testBit i=false ->
   c e i=false->(L mask sign v).testBit e=true/\(L mask sign v).testBit i=false)
  (hc:∀ e i e' i',c e i=c e' i'->c e i'=c e i) :
  E5 mask goal D sign:=by
 have hg:∀ e i,f e i=w ->
   ((if f e i=w then (cond (c e i) u v) else f e i)=u/\c e i=true) \/
   ((if f e i=w then (cond (c e i) u v) else f e i)=v/\c e i=false):=by
  intro e i h
  rw [ite_eq_left h]
  cases c e i
  . exact Or.inr ⟨rfl,rfl⟩
  . exact Or.inl ⟨rfl,rfl⟩
 refine ⟨fun e i=>if f e i=w then (cond (c e i) u v) else f e i,?_,?_⟩
 . intro e i hme he hmi hi
   dsimp only
   obtain ⟨h1,h2,h3⟩:=hf e i hme he hmi hi
   by_cases hw:f e i=w
   . rw [hw] at h2 h3
     rcases hg e i hw with ⟨hx,hcc⟩ | ⟨hx,hcc⟩
     . rw [hx];exact ⟨hu,hcu e i hme hmi h2 h3 hcc⟩
     . rw [hx];exact ⟨hv,hcv e i hme hmi h2 h3 hcc⟩
   . rw [ite_eq_right hw]
     obtain ⟨hmem,hsg⟩:=hsub _ h1 hw
     exact ⟨hmem,by simpa [L,hsg] using h2,by simpa [L,hsg] using h3⟩
 . intro e i e' i' hme he hme' he' hmi hi hmi' hi' heq
   dsimp only at heq ⊢
   have heq':(if f e i=w then (cond (c e i) u v) else f e i) =
     (if f e' i'=w then (cond (c e' i') u v) else f e' i'):=heq
   by_cases h1:f e i=w
   . by_cases h2:f e' i'=w
     . have h3:f e i'=w:=(hr e i e' i' hme he hme' he' hmi hi hmi' hi' (h1.trans h2.symm)).trans h1
       have hcc:c e i=c e' i':=by
        rcases hg e i h1 with ⟨hx,hx'⟩ | ⟨hx,hx'⟩ <;>
         rcases hg e' i' h2 with ⟨hy,hy'⟩ | ⟨hy,hy'⟩
        . rw [hx',hy']
        . exact absurd (hx.symm.trans (heq'.trans hy)) huv
        . exact absurd (hy.symm.trans (heq'.symm.trans hx)) huv
        . rw [hx',hy']
       rw [ite_eq_left h3,ite_eq_left h1,hc e i e' i' hcc]
     . exfalso
       rw [ite_eq_right h2] at heq'
       have hm:=(hf e' i' hme' he' hmi' hi').1
       rcases hg e i h1 with ⟨hx,_⟩ | ⟨hx,_⟩
       . exact huD (by rw [← hx,heq'];exact hm)
       . exact hvD (by rw [← hx,heq'];exact hm)
   . by_cases h2:f e' i'=w
     . exfalso
       rw [ite_eq_right h1] at heq'
       have hm:=(hf e i hme he hmi hi).1
       rcases hg e' i' h2 with ⟨hx,_⟩ | ⟨hx,_⟩
       . exact huD (by rw [← hx,← heq'];exact hm)
       . exact hvD (by rw [← hx,← heq'];exact hm)
     . have h1n:(if f e i=w then (cond (c e i) u v) else f e i)=f e i:=ite_eq_right h1
       have h2n:(if f e' i'=w then (cond (c e' i') u v) else f e' i')=f e' i':=ite_eq_right h2
       rw [h1n,h2n] at heq'
       have h3:=hr e i e' i' hme he hme' he' hmi hi hmi' hi' heq'
       have h3n:¬ f e i'=w:=by rw [h3];exact h1
       rw [h1n,ite_eq_right h3n]
       exact h3
theorem Ji (mask a b e i:Nat) (hme:mask.testBit e=true) (hmi:mask.testBit i=true)
  (h1:(mask^^^(a&&&b)).testBit e=true) (h2:(mask^^^(a&&&b)).testBit i=false)
  (h3:(mask^^^a).testBit e=true) :
  (mask^^^a).testBit e=true/\(mask^^^a).testBit i=false:=by
 simp only [Nat.testBit_xor,Nat.testBit_and,hme,hmi] at h1 h2 h3 ⊢
 cases hai:a.testBit i <;> cases hbi:b.testBit i <;> simp_all
theorem Jj (mask a b e i:Nat) (hme:mask.testBit e=true) (hmi:mask.testBit i=true)
  (h1:(mask^^^(a&&&b)).testBit e=true) (h2:(mask^^^(a&&&b)).testBit i=false)
  (h3:(mask^^^a).testBit e=false) :
  (mask^^^b).testBit e=true/\(mask^^^b).testBit i=false:=by
 simp only [Nat.testBit_xor,Nat.testBit_and,hme,hmi] at h1 h2 h3 ⊢
 cases hae:a.testBit e <;> cases hai:a.testBit i <;> cases hbe:b.testBit e <;> cases hbi:b.testBit i <;> simp_all
theorem Jz (mask a b e i:Nat) (hme:mask.testBit e=true) (hmi:mask.testBit i=true)
  (h1:(mask^^^(a|||b)).testBit e=true) (h2:(mask^^^(a|||b)).testBit i=false)
  (h3:(!(mask^^^a).testBit i)=true) :
  (mask^^^a).testBit e=true/\(mask^^^a).testBit i=false:=by
 simp only [Nat.testBit_xor,Nat.testBit_or,hme,hmi] at h1 h2 h3 ⊢
 cases hae:a.testBit e <;> cases hai:a.testBit i <;> cases hbe:b.testBit e <;> simp_all
theorem Ka (mask a b e i:Nat) (hme:mask.testBit e=true) (hmi:mask.testBit i=true)
  (h1:(mask^^^(a|||b)).testBit e=true) (h2:(mask^^^(a|||b)).testBit i=false)
  (h3:(!(mask^^^a).testBit i)=false) :
  (mask^^^b).testBit e=true/\(mask^^^b).testBit i=false:=by
 simp only [Nat.testBit_xor,Nat.testBit_or,hme,hmi] at h1 h2 h3 ⊢
 cases hae:a.testBit e <;> cases hai:a.testBit i <;> cases hbe:b.testBit e <;> cases hbi:b.testBit i <;> simp_all
theorem Dq {mask goal:Nat} {k t:Nat} {S:Finset Nat}
  (live:LiveWord mask goal k t S) (tight:S.card+t=k+1) :
  ∃ sign:Nat->Bool,E5 mask goal S sign:=by
 induction k generalizing t S with
 | zero =>
  obtain ⟨rfl,rfl,_⟩:=live
  refine ⟨fun _=>false,fun _ _=>goal,?_,fun _ _ _ _ _ _ _ _ _ _ _ _ _=>rfl⟩
  intro e i _ he _ hi
  exact ⟨by simp,by simpa [L] using he,by simpa [L] using hi⟩
 | succ k ih =>
  rcases live with ⟨u,U,a,rfl,rfl,pa,fresh,tail⟩ | ⟨U,a,b,op,rfl,pa,pb,ab,fresh,tail⟩
  . let v:=mask^^^a
    have vU:v ∉ U:=fun h=>fresh (Finset.mem_insert_of_mem h)
    have vA:v≠a:=fun eq=>fresh (Finset.mem_insert.mpr (Or.inl eq))
    have tailSize:=(l9 tail).2
    change (insert v U).card+u<=k+1 at tailSize
    rw [Finset.card_insert_of_notMem vU] at tailSize
    have paCard:=Finset.card_insert_le a U
    have aU:a ∉ U:=by
     intro h
     rw [Finset.insert_eq_of_mem h] at tight
     omega
    rw [Finset.card_insert_of_notMem aU] at tight
    obtain ⟨sign',f',hf',hr'⟩:=ih tail (by
     change (insert v U).card+u=k+1
     rw [Finset.card_insert_of_notMem vU]
     omega)
    let sign:Nat->Bool:=fun x=>if x=a then !sign' v else sign' x
    have aNotIn:a ∉ insert v U:=by simp [vA.symm,aU]
    have flipBit (r:Nat) (mr:mask.testBit r=true) :
      (L mask sign a).testBit r=(L mask sign' v).testBit r:=by
     simp only [L,sign,ite_true,v]
     cases sign' v <;> simp [Nat.testBit_xor,mr]
    refine ⟨sign,fun e i=>if f' e i=v then a else f' e i,?_,?_⟩
    . intro e i hme he hmi hi
      dsimp only
      obtain ⟨h1,h2,h3⟩:=hf' e i hme he hmi hi
      by_cases hv:f' e i=v
      . rw [hv] at h2 h3
        rw [ite_eq_left hv]
        exact ⟨Finset.mem_insert_self ..,by rwa [flipBit e hme],by rwa [flipBit i hmi]⟩
      . rw [ite_eq_right hv]
        have hmem:f' e i ∈ U:=(Finset.mem_insert.mp h1).resolve_left hv
        have hne:f' e i≠a:=fun eq=>aU (eq ▸ hmem)
        exact ⟨Finset.mem_insert_of_mem hmem,
         by simpa [L,sign,hne] using h2,
         by simpa [L,sign,hne] using h3⟩
    . intro e i e' i' hme he hme' he' hmi hi hmi' hi' heq
      dsimp only at heq ⊢
      have hInj:∀ x ∈ insert v U,∀ y ∈ insert v U,
        (if x=v then a else x)=(if y=v then a else y)->x=y:=by
       intro x hx y hy hxy
       by_cases hxv:x=v <;> by_cases hyv:y=v
       . exact hxv.trans hyv.symm
       . rw [ite_eq_left hxv,ite_eq_right hyv] at hxy
         exact absurd (hxy ▸ hy) aNotIn
       . rw [ite_eq_right hxv,ite_eq_left hyv] at hxy
         exact absurd (hxy.symm ▸ hx) aNotIn
       . simpa [hxv,hyv] using hxy
      have eqf:=hInj _ (hf' e i hme he hmi hi).1 _ (hf' e' i' hme' he' hmi' hi').1 heq
      have hstep:=hr' e i e' i' hme he hme' he' hmi hi hmi' hi' eqf
      rw [hstep]
  . let v:=F op a b
    have vU:v ∉ U:=fun h=>fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have vA:v≠a:=fun eq=>fresh (Finset.mem_insert.mpr (Or.inl eq))
    have vB:v≠b:=fun eq=>fresh (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl eq)))
    have tailSize:=(l9 tail).2
    change (insert v U).card+t<=k+1 at tailSize
    rw [Finset.card_insert_of_notMem vU] at tailSize
    have paCard:=Finset.card_insert_le a (insert b U)
    have pbCard:=Finset.card_insert_le b U
    have aU:a ∉ U:=by
     intro h
     rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h)] at tight
     omega
    have bU:b ∉ U:=by
     intro h
     rw [Finset.insert_eq_of_mem h] at tight
     have:=Finset.card_insert_le a U
     omega
    have aNotIn:a ∉ insert v U:=by simp [vA.symm,aU]
    have bNotIn:b ∉ insert v U:=by simp [vB.symm,bU]
    obtain ⟨sign',f',hf',hr'⟩:=ih tail (by
     change (insert v U).card+t=k+1
     rw [Finset.card_insert_of_notMem vU]
     omega)
    let s:=sign' v
    let sign:Nat->Bool:=fun x=>if x=a\/x=b then s else sign' x
    have hsub:∀ x ∈ insert v U,x≠v->x ∈ insert a (insert b U)/\sign x=sign' x:=by
     intro x hx hnv
     have hxU:x ∈ U:=(Finset.mem_insert.mp hx).resolve_left hnv
     have hxa:x≠a:=fun eq=>aU (eq ▸ hxU)
     have hxb:x≠b:=fun eq=>bU (eq ▸ hxU)
     exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxU),by simp [sign,hxa,hxb]⟩
    have ha:a ∈ insert a (insert b U):=Finset.mem_insert_self ..
    have hb:b ∈ insert a (insert b U):=Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
    have hsa:sign a=s:=by simp [sign]
    have hsb:sign b=s:=by simp [sign]
    refine ⟨sign,?_⟩
    cases hs:s with
    | false =>
     have hwa:L mask sign a=a:=by simp [L,hsa,hs]
     have hwb:L mask sign b=b:=by simp [L,hsb,hs]
     have hwv:L mask sign' v=F op a b:=by simp [L,s,hs,v]
     cases op
     . exact B0 mask goal _ _ sign sign' a b v (fun _ i=>!(a.testBit i)) f'
        ha hb ab aNotIn bNotIn hsub hf' hr'
        (fun e i _ _ h1 h2 h3=>by
         rw [hwa];rw [hwv] at h1 h2;exact O1 a b e i h1 h2 h3)
        (fun e i _ _ h1 h2 h3=>by
         rw [hwb];rw [hwv] at h1 h2;exact O2 a b e i h1 h2 h3)
        (fun _ _ _ _ h=>h.symm)
     . exact B0 mask goal _ _ sign sign' a b v (fun e _=>a.testBit e) f'
        ha hb ab aNotIn bNotIn hsub hf' hr'
        (fun e i _ _ h1 h2 h3=>by
         rw [hwa];rw [hwv] at h1 h2;exact P3 a b e i h1 h2 h3)
        (fun e i _ _ h1 h2 h3=>by
         rw [hwb];rw [hwv] at h1 h2;exact P4 a b e i h1 h2 h3)
        (fun _ _ _ _ _=>rfl)
    | true =>
     have hwa:L mask sign a=mask^^^a:=by simp [L,hsa,hs]
     have hwb:L mask sign b=mask^^^b:=by simp [L,hsb,hs]
     have hwv:L mask sign' v=mask^^^F op a b:=by simp [L,s,hs,v]
     cases op
     . exact B0 mask goal _ _ sign sign' a b v (fun e _=>(mask^^^a).testBit e) f'
        ha hb ab aNotIn bNotIn hsub hf' hr'
        (fun e i hme hmi h1 h2 h3=>by
         rw [hwa];rw [hwv] at h1 h2;exact Ji mask a b e i hme hmi h1 h2 h3)
        (fun e i hme hmi h1 h2 h3=>by
         rw [hwb];rw [hwv] at h1 h2;exact Jj mask a b e i hme hmi h1 h2 h3)
        (fun _ _ _ _ _=>rfl)
     . exact B0 mask goal _ _ sign sign' a b v (fun _ i=>!((mask^^^a).testBit i)) f'
        ha hb ab aNotIn bNotIn hsub hf' hr'
        (fun e i hme hmi h1 h2 h3=>by
         rw [hwa];rw [hwv] at h1 h2;exact Jz mask a b e i hme hmi h1 h2 h3)
        (fun e i hme hmi h1 h2 h3=>by
         rw [hwb];rw [hwv] at h1 h2;exact Ka mask a b e i hme hmi h1 h2 h3)
        (fun _ _ _ _ h=>h.symm)
theorem Cl {mask goal:Nat} {chart:({ rows:List Nat // rows.length=24 })}
  {ws:List Nat} {sign:Nat->Bool}
  (ok:d5 mask goal chart) (nd:ws.Nodup) (kw:E5 mask goal ws.toFinset sign) :
  PackedRect.avOK1Cov (ws.map (fun w=>PackedRect.rectW (d8 chart (L mask sign w))))=true:=by
 obtain ⟨f,good,rectangle⟩:=kw
 let label:=fun p n=>f (f2 chart p) (f2 chart (12+n))
 let part:=fun w=>((fun q:Nat=>q < 144/\label (q/12) (q % 12)=w),
  PackedRect.rectW (d8 chart (L mask sign w)))
 have partition:PackedRect.Part (ws.map part):=by
  refine ⟨?_,?_,?_,?_,?_⟩
  . intro z hz
    obtain ⟨w,_,rfl⟩:=List.mem_map.mp hz
    intro p n p' n' hp hn hp' hn' h h'
    have divmod (a b:Nat) (lt:b < 12):(12*a+b)/12=a/\(12*a+b) % 12=b:=by omega
    have h1:=h.2
    have h2:=h'.2
    rw [(divmod p n hn).1,(divmod p n hn).2] at h1
    rw [(divmod p' n' hn').1,(divmod p' n' hn').2] at h2
    refine ⟨by omega,?_⟩
    rw [(divmod p n' hn').1,(divmod p n' hn').2]
    exact (rectangle _ _ _ _ (y4 ok hp) (q0 ok hp) (y4 ok hp') (q0 ok hp')
     (y3 ok hn) (p9 ok hn) (y3 ok hn') (p9 ok hn')
     (h1.trans h2.symm)).trans h1
  . intro z hz q hq
    obtain ⟨w,_,rfl⟩:=List.mem_map.mp hz
    exact hq.1
  . rw [List.pairwise_map]
    exact List.Pairwise.imp (fun hne q h1 h2=>hne (h1.2.symm.trans h2.2)) nd
  . intro q hq
    have hp:q/12 < 12:=by omega
    have hn:q % 12 < 12:=Nat.mod_lt q (by decide)
    have member:=(good _ _ (y4 ok hp) (q0 ok hp) (y3 ok hn) (p9 ok hn)).1
    exact ⟨_,List.mem_map.mpr ⟨_,List.mem_toFinset.mp member,rfl⟩,hq,rfl⟩
  . intro z hz q hq
    obtain ⟨w,_,rfl⟩:=List.mem_map.mp hz
    obtain ⟨bound,same⟩:=hq
    have hp:q/12 < 12:=by omega
    have hn:q % 12 < 12:=Nat.mod_lt _ (by decide)
    have h:=(good _ _ (y4 ok hp) (q0 ok hp) (y3 ok hn) (p9 ok hn)).2
    change (L mask sign (label (q/12) (q % 12))).testBit (f2 chart (q/12))=true /\
     (L mask sign (label (q/12) (q % 12))).testBit (f2 chart (12+q % 12))=false at h
    rw [same] at h
    have bit:=PackedRect.rectW_tb (d8 chart (L mask sign w)) (q/12) (q % 12) hp hn
     ((v0 chart _ (by omega)).trans h.1)
     ((v0 chart _ (by omega)).trans h.2)
    rwa [Nat.div_add_mod] at bit
 have hw:=PackedRect.avOK1Cov_sound partition
 simpa only [List.map_map,Function.comp_def,part] using hw
def A {α:Type} (word:Nat) (cont:Nat->α):α :=
 Nat.rec (cont 0) (fun k _=>cont (k+1)) word
theorem O {α:Type} (word:Nat) (cont:Nat->α) :
  A word cont=cont word:=by cases word <;> rfl
def r8 (words:List Nat) (cont:List Nat->Bool):Bool :=
 (List.rec (motive:=fun _=>(List Nat->Bool)->Bool) (fun k=>k [])
  (fun w _ next k=>A w (fun v=>next (fun rest=>k (v::rest)))) words) cont
theorem A4 (words:List Nat) (cont:List Nat->Bool) :
  r8 words cont=cont words:=by
 induction words generalizing cont with
 | nil=>rfl
 | cons w ws ih =>
  change A w (fun v=>r8 ws (fun rest=>cont (v::rest)))=_
  rw [O,ih]
def u0 (mask:Nat) (stock:List Nat) (fuel:Nat) (forest:(Nat->Nat×Nat))
  (i:Nat):Option (Nat×List Nat×List (Nat×Nat×Nat)) :=
 (Nat.rec (motive:=fun _=>Nat->Option (Nat×List Nat×List (Nat×Nat×Nat))) (fun _=>none)
  (fun _ previous j =>
   let (parent,token):=forest j
   if parent==0 then
    if token < 2^stock.length then some (l3 stock fuel token) else none
   else (previous (parent - 1)).bind (e5 mask token)) (fuel+1)) i
def b5 (directed:Bool) (ws:List Nat):Nat->Nat->Bool :=
 List.rec
  (fun p n=>Nat.beq p 0||Nat.beq n 0)
  (fun w _ rest p n =>
   Nat.beq p 0||Nat.beq n 0 ||
   A (p&&&w) (fun up =>
    A (n&&&w) (fun down =>
     rest up down &&
      A (p^^^up) (fun offP =>
       A (if directed then n else n^^^down) (rest offP))))) ws
theorem t7 {v w:Nat} {i:Nat} (bit:(v^^^(v&&&w)).testBit i=true) :
  v.testBit i=true/\w.testBit i=false:=by
 rw [Nat.testBit_xor,Nat.testBit_and] at bit
 cases hv:v.testBit i <;> cases hw:w.testBit i <;> simp [hv,hw] at bit ⊢
theorem E6 {directed:Bool} {ws:List Nat} {positive negative:Nat}
  (fail:b5 directed ws positive negative=false) :
  ∃ p n,positive.testBit p=true/\negative.testBit n=true /\
   ∀ w ∈ ws,if directed then w.testBit p=true->w.testBit n=true
         else w.testBit p=w.testBit n:=by
 have nonempty {w:Nat} (hn:w≠0):∃ j,w.testBit j=true:=by
  by_contra! all
  apply hn
  apply Nat.eq_of_testBit_eq
  intro i
  simp [all i]
 induction ws generalizing positive negative with
 | nil =>
  change (Nat.beq positive 0||Nat.beq negative 0)=false at fail
  simp only [Bool.or_eq_false_iff] at fail
  obtain ⟨p,hp⟩:=nonempty (w:=positive) (fun eq=>by simp [eq] at fail)
  obtain ⟨n,hn⟩:=nonempty (w:=negative) (fun eq=>by simp [eq] at fail)
  exact ⟨p,n,hp,hn,by simp⟩
 | cons w ws ih =>
  change (Nat.beq positive 0||Nat.beq negative 0 ||
   A (positive&&&w) (fun up =>
    A (negative&&&w) (fun down =>
     b5 directed ws up down &&
      A (positive^^^up) (fun offP =>
       A (if directed then negative else negative^^^down)
        (b5 directed ws offP)))))=false at fail
  simp only [O,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at fail
  rcases fail.2 with on | off
  . obtain ⟨p,n,hp,hn,agree⟩:=ih on
    rw [Nat.testBit_and,Bool.and_eq_true] at hp hn
    refine ⟨p,n,hp.1,hn.1,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | tail
    . simp [hp.2,hn.2]
    . exact agree _ tail
  . obtain ⟨p,n,hp,hn,agree⟩:=ih off
    have hp':=t7 hp
    cases mode:directed
    . have hn':negative.testBit n=true/\w.testBit n=false:=by
       apply t7
       simpa [mode] using hn
      refine ⟨p,n,hp'.1,hn'.1,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | tail
      . simp [hp'.2,hn'.2]
      . simpa [mode] using agree _ tail
    . have hn':negative.testBit n=true:=by simpa [mode] using hn
      refine ⟨p,n,hp'.1,hn',?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | tail
      . simp [hp'.2]
      . simpa [mode] using agree _ tail
theorem A0 {mask goal:Nat} {ws:List Nat} {k t:Nat} {directed:Bool}
  (goalMask:E mask goal) (live:LiveWord mask goal k t ws.toFinset)
  (noNot:directed=true->t=0) :
  b5 directed ws goal (mask^^^goal)=true:=by
 by_contra fail
 have openPair:b5 directed ws goal (mask^^^goal)=false:=by
  cases h:b5 directed ws goal (mask^^^goal) <;> simp_all
 obtain ⟨p,n,hp,hn,agree⟩:=E6 openPair
 have pm:=o8 goalMask hp
 have nm:mask.testBit n=true/\goal.testBit n=false:=by
  rw [Nat.testBit_xor] at hn
  have implied:=fun ht:goal.testBit n=true=>o8 goalMask ht
  cases hm:mask.testBit n <;> cases ht:goal.testBit n <;> simp_all
 cases mode:directed with
 | false =>
  have same:=H3 live (pm.trans nm.1.symm) (fun w hw=>by
   simpa [mode,j2] using agree w (List.mem_toFinset.mp hw))
  simp [j2,hp,nm.2] at same
 | true =>
  have ht:=noNot mode
  subst t
  obtain ⟨w,hw,a,b⟩:=B6 live hp nm.2
  have same:=agree w (List.mem_toFinset.mp hw)
  simp [mode,a,b] at same
def F4 (tags:List (Nat×Nat)) (use:List (Nat×Nat)->Bool):Bool :=
 (List.rec (motive:=fun _=>(List (Nat×Nat)->Bool)->Bool) (fun k=>k [])
  (fun tag _ next k =>
   A tag.1 (fun up=>A tag.2 (fun down =>
    next (fun tail=>k ((up,down)::tail))))) tags) use
theorem Dv (tags:List (Nat×Nat)) (use:List (Nat×Nat)->Bool) :
  F4 tags use=use tags:=by
 induction tags generalizing use with
 | nil=>rfl
 | cons tag rest ih =>
  obtain ⟨a,b⟩:=tag
  change A a (fun up=>A b (fun down =>
   F4 rest (fun tail=>use ((up,down)::tail))))=_
  simp only [O,ih]
def Z (directed:Bool) (full:Nat) (tag:(Nat×Nat)):Nat :=
 if directed then tag.1&&&(tag.2^^^full) else tag.1^^^tag.2
def g6 (acc:(Nat×Nat×Nat)) (column:Nat):(Nat×Nat×Nat) :=
 (acc.1|||column,acc.2.1|||(acc.1&&&column),acc.2.2|||(acc.2.1&&&column))
def y1 (directed:Bool) (full:Nat) (tags:List (Nat×Nat))
  (use:(Nat×Nat×Nat)->Bool):Bool :=
 (List.rec (motive:=fun _=>((Nat×Nat×Nat)->Bool)->Bool) (fun k=>k (0,0,0))
  (fun tag _ more k =>
   A (Z directed full tag) (fun column =>
    more (fun acc =>
     A (acc.1|||column) (fun once =>
      A (acc.2.1|||(acc.1&&&column)) (fun twice =>
       A (acc.2.2|||(acc.2.1&&&column)) (fun thrice=>k (once,twice,thrice)))))))
  tags) use
theorem Du (directed:Bool) (full:Nat) (tags:List (Nat×Nat))
  (use:(Nat×Nat×Nat)->Bool):y1 directed full tags use =
  use (tags.foldr (fun tag acc=>g6 acc (Z directed full tag)) (0,0,0)):=by
 induction tags generalizing use with
 | nil=>rfl
 | cons tag tags ih =>
  change A (Z directed full tag) (fun column =>
   y1 directed full tags (fun acc =>
    A (acc.1|||column) (fun once =>
     A (acc.2.1|||(acc.1&&&column)) (fun twice =>
      A (acc.2.2|||(acc.2.1&&&column)) (fun thrice=>use (once,twice,thrice))))))=_
  simp only [O,ih]
  rfl
def F5 (mask goal:Nat) (directed:Bool) (ws:List Nat) (pairs:List Nat):Bool :=
 pairs.any fun code =>
  let p:=code&&&511
  let n:=code>>>9
  goal.testBit p&&mask.testBit n&&!goal.testBit n &&
   ws.all (fun w=>if directed then !(w.testBit p)||w.testBit n
            else w.testBit p==w.testBit n)
theorem V1 {mask goal:Nat} {ws:List Nat} {pairs:List Nat} {k t:Nat} {directed:Bool}
  (masked:E mask goal) (live:LiveWord mask goal k t ws.toFinset)
  (noNot:directed=true->t=0):F5 mask goal directed ws pairs=false:=by
 apply Bool.eq_false_iff.mpr
 intro close
 obtain ⟨code,_,check⟩:=List.any_eq_true.mp close
 simp only [Bool.and_eq_true,Bool.not_eq_true,List.all_eq_true] at check
 obtain ⟨⟨⟨hp,mn⟩,hn⟩,bank⟩:=check
 have neg:goal.testBit (code>>>9)=false:=by simpa using hn
 cases mode:directed
 . have h:=H3 live ((o8 masked hp).trans mn.symm) (fun w hw=>by
    have pair:=bank _ (List.mem_toFinset.mp hw)
    simpa [mode,j2] using pair)
   simp [j2,hp,neg] at h
 . have ht:=noNot mode
   subst t
   obtain ⟨word,mem,on,off⟩:=B6 live hp neg
   have pair:=bank _ (List.mem_toFinset.mp mem)
   simp [mode,on,off] at pair
def e8 (n op keep:Nat):Nat :=
 (n - (if keep.testBit 0 then 0 else 1) -
  (if op==2||keep.testBit 1 then 0 else 1))+1
def B7 (n fuel token:Nat):Bool :=
 e8 n (token/4 % 3) (token % 4) > (fuel-1)+1
def f4 (ws:List Nat) (op keep x y:Nat):List Nat :=
 W (op==2||keep.testBit 1) y (W (keep.testBit 0) x ws)
def I (mask op x y:Nat):Nat :=
 if Nat.beq op 0 then x&&&y else if Nat.beq op 1 then x|||y else mask^^^x
def T4 (mask:Nat) (state:(Nat×List Nat×List (Nat×Nat×Nat))) (a b op keep x y out:Nat):Option (Nat×List Nat×List (Nat×Nat×Nat)) :=
 let (fuel,ws,history):=state
 if fuel==0||b>=ws.length||(if op==2 then a != b||keep>=2 else a>=b) then none
 else if out==0||out==mask||ws.contains out then none
 else
  some (fuel-1,a0 out (f4 ws op keep x y),(out,x,y)::history)
theorem Di {mask a b op keep:Nat} {state:(Nat×List Nat×List (Nat×Nat×Nat))}
  (hb:b < 64) (hop:op < 3) (hk:keep < 4) :
  let x:=state.2.1.getD a 0
  let y:=state.2.1.getD b 0
  T4 mask state a b op keep x y (I mask op x y) =
   e5 mask (f0 a b op keep) state:=by
 obtain ⟨fuel,ws,history⟩:=state
 obtain ⟨keepEq,opEq,aEq,bEq⟩:=x7 (a:=a) hb hop hk
 simp only [e5,keepEq,opEq,aEq,bEq]
 rfl
def m5 (bank:List (Nat×(Nat×Nat))) (token:Nat):List (Nat×(Nat×Nat)) :=
 (List.rec (motive:=fun _=>Nat->List (Nat×(Nat×Nat))) (fun _=>[])
  (fun tag _ next k =>
   if Nat.beq (k&&&1) 0 then next (k>>>1) else tag::next (k>>>1)) bank) token
def m4 (keep:Bool) (w:Nat) (bank:List (Nat×(Nat×Nat))):List (Nat×(Nat×Nat)) :=
 if keep then bank
 else List.rec [] (fun tag tail next=>if Nat.beq tag.1 w then tail else tag::next) bank
def y6 (tag:(Nat×(Nat×Nat))) (bank:List (Nat×(Nat×Nat))):List (Nat×(Nat×Nat)) :=
 List.rec [tag] (fun old tail next=>if Nat.ble tag.1 old.1 then tag::old::tail else old::next) bank
def t8 (mask full token:Nat) (bank:List (Nat×(Nat×Nat))):List (Nat×(Nat×Nat)) :=
 let keep:=token % 4
 let op:=token/4 % 3
 let x:=bank.getD (token/(4*3*64)) (0,0,0)
 let y:=bank.getD (token/(4*3) % 64) (0,0,0)
 let tag:=(I mask op x.1 y.1,I full op x.2.1 y.2.1,I full op x.2.2 y.2.2)
 y6 tag (m4 (op==2||keep.testBit 1) y.1 (m4 (keep.testBit 0) x.1 bank))
def v1 (mask width:Nat) (root:List (Nat×(Nat×Nat))) (fuel:Nat) (forest:(Nat->Nat×Nat))
  (i:Nat):List (Nat×Nat) :=
 let tags:=(Nat.rec (motive:=fun _=>Nat->List (Nat×(Nat×Nat))) (fun _=>[])
  (fun _ previous j =>
   let (parent,token):=forest j
   if Nat.beq parent 0 then m5 root token
   else t8 mask (B width) token (previous (parent-1))) (fuel+1)) i
 List.rec [] (fun tag _ rest=>tag.2::rest) tags
def H2 (mask:Nat) (ws:List Nat):Bool :=
 (ws.dedup.length==ws.length)&&ws.all (fun w=>w&&&mask==w)
theorem Ej {mask:Nat} {ws:List Nat} (ok:H2 mask ws=true) :
  ws.Nodup/\∀ w ∈ ws,E mask w:=by
 simp only [H2,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
 exact ⟨List.nodup_iff_length_dedup_eq.mpr ok.1,ok.2⟩
theorem Dw (w:Nat) (ws:List Nat) :
  (a0 w ws).length=ws.length+1:=by
 induction ws with
 | nil=>rfl
 | cons a ws ih =>
  change (if w<=a then w::a::ws else a::a0 w ws).length=_
  split <;> simp [ih]
theorem U1 (keep:Bool) (w:Nat) (ws:List Nat) :
  ws.length - (if keep then 0 else 1)<=(W keep w ws).length:=by
 cases keep
 . exact List.le_length_erase
 . simp [W]
theorem Ey {mask token:Nat} {state child:(Nat×List Nat×List (Nat×Nat×Nat))}
  (eval:e5 mask token state=some child)
  (wide:B7 state.2.1.length state.1 token=true) :
  child.2.1.length > child.1+1:=by
 obtain ⟨fuel,ws,history⟩:=state
 let keep:=token % 4
 let op:=token/4 % 3
 let i:=token/(4*3*64)
 let j:=token/(4*3) % 64
 let x:=ws.getD i 0
 let y:=ws.getD j 0
 let z:=if op==0 then x&&&y else if op==1 then x|||y else mask^^^x
 let a:=keep.testBit 0
 let b:=op==2||keep.testBit 1
 let rest:=W b y (W a x ws)
 let bad:Bool:=fuel==0||j>=ws.length||(if op==2 then i != j||keep>=2 else i>=j)
 let stale:Bool:=z==0||z==mask||ws.contains z
 change (if bad then none else if stale then none else
  some (fuel - 1,a0 z rest,(z,x,y)::history))=some child at eval
 by_cases hb:bad=true
 . simp [hb] at eval
 by_cases hs:stale=true
 . simp [hb,hs] at eval
 have eq:(fuel-1,a0 z rest,(z,x,y)::history)=child:=by simpa [hb,hs] using eval
 rw [← eq]
 change (a0 z rest).length > fuel - 1+1
 rw [Dw]
 have h1:=U1 a x ws
 have h2:=U1 b y (W a x ws)
 have h:ws.length - (if a then 0 else 1) - (if b then 0 else 1)+1 > fuel - 1+1 :=
  of_decide_eq_true wide
 dsimp only [rest]
 omega
theorem p5 {ws:List Nat} {x w:Nat} {keep:Bool}
  (nd:ws.Nodup) (h:w ∈ W keep x ws):w ∈ ws/\(keep=true\/w≠x):=by
 cases keep
 . simpa [W,nd.mem_erase_iff,and_comm] using h
 . simpa [W] using h
theorem p3 {ws:List Nat} (nd:ws.Nodup) (keep:Bool) (x:Nat) :
  (W keep x ws).Nodup:=by
 cases keep
 . exact nd.erase x
 . exact nd
theorem Eh {mask token:Nat} {state child:(Nat×List Nat×List (Nat×Nat×Nat))}
  (eval:e5 mask token state=some child)
  (masked:∀ w ∈ state.2.1,E mask w) :
  child.1 < state.1/\∀ w ∈ child.2.1,E mask w:=by
 obtain ⟨fuel,ws,history⟩:=state
 let keep:=token % 4
 let op:=token/4 % 3
 let a:=token/(4*3*64)
 let b:=token/(4*3) % 64
 let x:=ws.getD a 0
 let y:=ws.getD b 0
 let z:=if op==0 then x&&&y else if op==1 then x|||y else mask^^^x
 let rest:=W (op==2||keep.testBit 1) y (W (keep.testBit 0) x ws)
 let bad:Bool:=fuel==0||b>=ws.length||(if op==2 then a != b||keep>=2 else a>=b)
 let stale:Bool:=z==0||z==mask||ws.contains z
 change (if bad then none else if stale then none else
  some (fuel - 1,a0 z rest,(z,x,y)::history))=some child at eval
 by_cases hb:bad=true
 . simp [hb] at eval
 by_cases hs:stale=true
 . simp [hb,hs] at eval
 have eq:(fuel-1,a0 z rest,(z,x,y)::history)=child:=by simpa [hb,hs] using eval
 subst child
 have pos:0 < fuel:=by
  by_contra! h
  have he:fuel=0:=by omega
  simp [bad,he] at hb
 refine ⟨by dsimp;omega,?_⟩
 have read (i:Nat):K mask ws (ws.getD i 0):=by
  simp only [List.getD_eq_getElem?_getD]
  cases h:ws[i]? with
  | none=>exact Or.inl rfl
  | some a=>exact Or.inr (Or.inr (List.mem_of_getElem? h))
 have hm:E mask z:=by
  apply C0 masked
  unfold z
  split
  . exact Or.inr ⟨x,y,read _,read _,Or.inl rfl⟩
  split
  . exact Or.inr ⟨x,y,read _,read _,Or.inr rfl⟩
  . exact Or.inl ⟨x,read _,rfl⟩
 intro w hw
 rcases y2.mp hw with rfl | other
 . exact hm
 . apply masked w
   apply y9 (keep.testBit 0) x ws w
   exact y9 (op==2||keep.testBit 1) y _ w other
def p4 (mask goal:Nat) (width:Nat) (moves:Array (List (List (Nat×Nat)×List (Nat×Nat)))):Prop :=
 ∀ (i:Nat) (m:(List (List (Nat×Nat)×List (Nat×Nat)))),moves[i]?=some m ->
  ∃ select:Fin width->Fin width,K7 mask goal select /\
   ∀ w,E mask w->b8 m w=a3 select w
def C5 (cert:List (((List (List (Nat×Nat)×List (Nat×Nat)))×(Fin width->Fin width)×(Fin width->Fin width)))):Array (List (List (Nat×Nat)×List (Nat×Nat))):=(cert.map Prod.fst).toArray
def R5 {width:Nat} (mask goal:Nat) (entry:((List (List (Nat×Nat)×List (Nat×Nat)))×(Fin width->Fin width)×(Fin width->Fin width))):Prop :=
 let (move,select,inverse):=entry
 (∀ i,inverse (select i)=i)/\(∀ i,select (inverse i)=i) /\
  (mask&&&B width=mask)/\(goal&&&mask=goal) /\
  (∀ i:Fin width,mask.testBit i.val=true ->
   b8 move (2^i.val)=2^(inverse i).val) /\
  b8 move mask=mask/\b8 move goal=goal
def S5 {width:Nat} (mask goal:Nat) (entry:((List (List (Nat×Nat)×List (Nat×Nat)))×(Fin width->Fin width)×(Fin width->Fin width))):Bool :=
 let (move,select,inverse):=entry
 decide ((∀ i,inverse (select i)=i)/\(∀ i,select (inverse i)=i) /\
  (mask&&&B width=mask)/\(goal&&&mask=goal) /\
  (∀ i:Fin width,mask.testBit i.val=true ->
   b8 move (2^i.val)=2^(inverse i).val) /\
  b8 move mask=mask/\b8 move goal=goal)
theorem Da {width:Nat} {mask goal:Nat} {entry:((List (List (Nat×Nat)×List (Nat×Nat)))×(Fin width->Fin width)×(Fin width->Fin width))}
  (ok:S5 mask goal entry=true):R5 mask goal entry:=by
 rcases entry with ⟨move,select,inverse⟩
 unfold R5
 exact of_decide_eq_true ok
theorem S6 {width:Nat} {mask goal:Nat} {cert:List (((List (List (Nat×Nat)×List (Nat×Nat)))×(Fin width->Fin width)×(Fin width->Fin width)))}
  (ok:cert.all (S5 mask goal)=true) :
  p4 mask goal width (C5 cert):=by
 intro i m get
 simp only [C5,List.getElem?_toArray,List.getElem?_map] at get
 cases e:cert[i]? with
 | none=>simp [e] at get
 | some entry =>
  have eq:entry.1=m:=by simpa [e] using get
  rcases entry with ⟨move,select,inverse⟩
  obtain ⟨left,right,bm,gm,basis,mm,mg⟩ :=
   Da (List.all_eq_true.mp ok _ (List.mem_of_getElem? e))
  subst m
  exact ⟨select,Dt left right bm gm basis mm mg⟩
def a7 (mask:Nat) (source:List Nat) (indices:List Nat):List Nat :=
 List.rec [] (fun i _ rest=>(mask&&&source.getD i 0)::rest) indices
theorem R7 {mask:Nat} {stock:List Nat}
  (h:stock.all (fun w=>w&&&mask==w)=true) :
  ∀ w ∈ stock,E mask w:=by
 intro w hw
 exact beq_iff_eq.mp (List.all_eq_true.mp h w hw)
theorem T0 {oldMask:Nat} {old new:List Nat} {rename:Nat->Nat}
  (h:new.all (fun w=>d4 oldMask old (rename w))=true) :
  ∀ w ∈ new,K oldMask old (rename w):=by
 intro w hw
 exact k3.mp (List.all_eq_true.mp h w hw)
abbrev c5:=Nat×List Nat×List (Nat×Nat×Nat)
abbrev a2:=Nat×List Nat×Nat×Nat
abbrev c9:=Nat×List Nat×Nat×Nat×Nat×Nat×List (Nat×Nat)×List (Nat×Nat)
abbrev a9:={ rows:List Nat // rows.length=24 }
abbrev x1:=List (List (Nat×Nat)×List (Nat×Nat))
def k5 {α:Type} (b:Bool) (k:Bool->α):α :=
 Bool.rec (k false) (k true) b
theorem x9 {α:Type} (b:Bool) (k:Bool->α) :
  k5 b k=k b:=by
 cases b <;> rfl
theorem f3 (a b:Nat):Nat.beq a b=(a==b):=rfl
theorem i5 {a b:Nat} (h:a≠b):Nat.beq a b=false :=
 beq_eq_false_iff_ne.mpr h
def b4 (v:Nat) (l:List Nat):Bool :=
 List.rec false (fun x _ next=>if Nat.beq x v then true else next) l
theorem t9 (v:Nat) (l:List Nat):b4 v l=l.contains v:=by
 induction l with
 | nil=>rfl
 | cons x xs ih =>
  change (if Nat.beq x v then true else b4 v xs)=(x::xs).contains v
  rw [ih,List.contains_cons,f3]
  by_cases h:x=v
  . subst h;simp
  . have h1:(x==v)=false:=beq_eq_false_iff_ne.mpr h
    have h2:(v==x)=false:=beq_eq_false_iff_ne.mpr (Ne.symm h)
    simp [h1,h2]
theorem W8 {v:Nat} {l:List Nat}:b4 v l=true<->v ∈ l:=by
 rw [t9,List.contains_iff_mem]
def A6 (mask token:Nat) (state:c5):Option c5 :=
 let (fuel,ws,history):=state
 A (token % 4) fun keep =>
  A ((token/4) % 3) fun op =>
   A (token/(4*3*64)) fun a =>
    A ((token/(4*3)) % 64) fun b =>
     if Nat.beq fuel 0||Nat.ble ws.length b ||
       (if Nat.beq op 2 then !Nat.beq a b||Nat.ble 2 keep else Nat.ble b a) then none
     else
      A (ws.getD a 0) fun x =>
       A (ws.getD b 0) fun y =>
        A (I mask op x y) fun w =>
         if Nat.beq w 0||Nat.beq w mask||b4 w ws then none
         else
          let rest:=W (Nat.beq op 2||keep.testBit 1) y (W (keep.testBit 0) x ws)
          A (fuel - 1) fun f1 =>
           some (f1,a0 w rest,(w,x,y)::history)
theorem Cz (mask token:Nat) (state:c5) :
  A6 mask token state=e5 mask token state:=by
 obtain ⟨fuel,ws,history⟩:=state
 unfold A6 e5
 simp only [O,f3,t9,I,W]
 have hble:∀ p q:Nat,Nat.ble p q=decide (q>=p):=fun p q=>by
  cases h:Nat.ble p q
  . have:¬(p<=q):=fun hle=>by rw [Nat.ble_eq.mpr hle] at h;cases h
    simp [this]
  . have:p<=q:=Nat.ble_eq.mp h
    simp [this]
 have hbne:∀ p q:Nat,(!(p==q))=(p != q):=fun _ _=>rfl
 simp only [hble,hbne]
def d3 (mask:Nat) (stock:List Nat) (fuel:Nat) (forest:Nat->Nat×Nat)
  (i:Nat):Option c5 :=
 (Nat.rec (motive:=fun _=>Nat->Option c5) (fun _=>none)
  (fun _ previous j =>
   let pt:=forest j
   A pt.1 fun parent =>
    A pt.2 fun token =>
     if Nat.beq parent 0 then
      if token < 2^stock.length then some (l3 stock fuel token) else none
     else (previous (parent - 1)).bind (A6 mask token)) (fuel+1)) i
theorem S7 (mask:Nat) (stock:List Nat) (fuel:Nat) (forest:Nat->Nat×Nat)
  (i:Nat):d3 mask stock fuel forest i=u0 mask stock fuel forest i:=by
 have h:∀ d j,
   (Nat.rec (motive:=fun _=>Nat->Option c5) (fun _=>none)
    (fun _ previous j =>
     let pt:=forest j
     A pt.1 fun parent =>
      A pt.2 fun token =>
       if Nat.beq parent 0 then
        if token < 2^stock.length then some (l3 stock fuel token) else none
       else (previous (parent - 1)).bind (A6 mask token)) d) j =
   (Nat.rec (motive:=fun _=>Nat->Option c5) (fun _=>none)
    (fun _ previous j =>
     let (parent,token):=forest j
     if parent==0 then
      if token < 2^stock.length then some (l3 stock fuel token) else none
     else (previous (parent - 1)).bind (e5 mask token)) d) j:=by
  intro d
  induction d with
  | zero=>intro _;rfl
  | succ d ih =>
   intro j
   dsimp only
   rcases forest j with ⟨parent,token⟩
   rw [O,O,f3]
   cases (parent==0)
   . simp only [Bool.false_eq_true,ite_false]
     rw [ih]
     cases (Nat.rec (motive:=fun _=>Nat->Option c5) (fun _=>none)
      (fun _ previous j =>
       let (parent,token):=forest j
       if parent==0 then
        if token < 2^stock.length then some (l3 stock fuel token) else none
       else (previous (parent - 1)).bind (e5 mask token)) d (parent - 1)) with
     | none=>rfl
     | some st=>exact Cz mask token st
   . rfl
 exact h (fuel+1) i
def A7 (mask full token:Nat) (bank:List (Nat×(Nat×Nat))) :
  List (Nat×(Nat×Nat)) :=
 A (token % 4) fun keep =>
  A ((token/4) % 3) fun op =>
   A (token/(4*3*64)) fun a =>
    A ((token/(4*3)) % 64) fun b =>
     let x:=bank.getD a (0,0,0)
     let y:=bank.getD b (0,0,0)
     A (I mask op x.1 y.1) fun w =>
      A (I full op x.2.1 y.2.1) fun u =>
       A (I full op x.2.2 y.2.2) fun d =>
        y6 (w,u,d)
         (m4 (Nat.beq op 2||keep.testBit 1) y.1
          (m4 (keep.testBit 0) x.1 bank))
theorem Db (mask full token:Nat) (bank:List (Nat×(Nat×Nat))) :
  A7 mask full token bank=t8 mask full token bank:=by
 unfold A7 t8
 simp only [O,f3]
def d9 (mask width:Nat) (root:List (Nat×(Nat×Nat))) (fuel:Nat)
  (forest:Nat->Nat×Nat) (i:Nat):List (Nat×Nat) :=
 A (B width) fun full =>
  let tags:=(Nat.rec (motive:=fun _=>Nat->List (Nat×(Nat×Nat))) (fun _=>[])
   (fun _ previous j =>
    let pt:=forest j
    A pt.1 fun parent =>
     A pt.2 fun token =>
      if Nat.beq parent 0 then m5 root token
      else A7 mask full token (previous (parent - 1))) (fuel+1)) i
  List.rec [] (fun tag _ rest=>tag.2::rest) tags
theorem Co (mask width:Nat) (root:List (Nat×(Nat×Nat))) (fuel:Nat)
  (forest:Nat->Nat×Nat) (i:Nat) :
  d9 mask width root fuel forest i=v1 mask width root fuel forest i:=by
 unfold d9 v1
 rw [O]
 dsimp only
 congr 1
 have h:∀ d j,
   (Nat.rec (motive:=fun _=>Nat->List (Nat×(Nat×Nat))) (fun _=>[])
    (fun _ previous j =>
     let pt:=forest j
     A pt.1 fun parent =>
      A pt.2 fun token =>
       if Nat.beq parent 0 then m5 root token
       else A7 mask (B width) token (previous (parent - 1))) d) j =
   (Nat.rec (motive:=fun _=>Nat->List (Nat×(Nat×Nat))) (fun _=>[])
    (fun _ previous j =>
     let (parent,token):=forest j
     if Nat.beq parent 0 then m5 root token
     else t8 mask (B width) token (previous (parent - 1))) d) j:=by
  intro d
  induction d with
  | zero=>intro _;rfl
  | succ d ih =>
   intro j
   dsimp only
   rcases forest j with ⟨parent,token⟩
   rw [O,O]
   cases Nat.beq parent 0
   . simp only [Bool.false_eq_true,ite_false]
     rw [ih,Db]
   . rfl
 exact h (fuel+1) i
def l6 (x s:Nat):Nat :=
 A x fun v=>Nat.lor v (Nat.shiftRight v s)
def l5 (x s:Nat):Nat :=
 A x fun v=>Nat.lor v (Nat.shiftLeft v s)
def Ag (p:Nat):Nat :=
 Nat.land (l6 (l6 (l6 (l6 p 6) 3) 1) 1) PackedRect.rowM
def Af (p:Nat):Nat :=
 Nat.land (l6 (l6 (l6 (l6 p 96) 48) 24) 12) 4095
def D9 (p:Nat):Nat :=
 A (Nat.land p PackedRect.full) fun pf =>
  A (Ag pf) fun rp =>
   A (Af pf) fun cp =>
    Nat.land (l5 (l5 (l5 (l5 rp 6) 3) 1) 1)
         (l5 (l5 (l5 (l5 cp 96) 48) 24) 12)
def E2 (as:List Nat) (o t:Nat) (k:Nat->Nat->Bool):Bool :=
 (List.rec (motive:=fun _=>Nat->Nat->(Nat->Nat->Bool)->Bool)
  (fun o t cont=>cont o t)
  (fun a _ ih o t cont =>
   A (Nat.lor o a) fun o' =>
    A (Nat.lor t (Nat.land o a)) fun t' =>
     ih o' t' cont)
  as) o t k
def C6 (invT:Nat) (as:List Nat) (acc:Nat):Bool :=
 (List.rec (motive:=fun _=>Nat->Bool)
  (fun _=>true)
  (fun a _ ih acc =>
   A (D9 (Nat.land a invT)) fun p =>
    Nat.beq (Nat.land p a) p &&
    Nat.beq (Nat.land acc p) 0 &&
    A (Nat.lor acc p) fun acc'=>ih acc')
  as) acc
def H6 (as:List Nat):Bool :=
 E2 as 0 0 fun o t =>
  Nat.beq (Nat.land o PackedRect.full) PackedRect.full &&
  A (Nat.xor t PackedRect.full) fun invT =>
   C6 invT as 0
def E0 (x J:Nat):Nat->Nat
 | 0=>0
 | e+1 =>
  A (E0 x J e) fun r =>
   if PackedRect.tb x e then Nat.lor (Nat.shiftLeft J (Nat.mul 12 e)) r else r
def q8 (x:Nat):Nat :=
 A x fun v =>
  A (Nat.xor (Nat.shiftRight v 12) 4095) fun J =>
   E0 v J 12
theorem Jh (x s:Nat):l6 x s=PackedRect.orS x s:=by
 simp [l6,PackedRect.orS,O]
theorem Ie (x s:Nat):l5 x s=PackedRect.orSL x s:=by
 simp [l5,PackedRect.orSL,O]
theorem Id (p:Nat):D9 p=PackedRect.hull p:=by
 simp [D9,Ag,Af,PackedRect.hull,PackedRect.hullC,PackedRect.rowsOf,
  PackedRect.colsOf,O,Jh,Ie]
theorem Bn (as:List Nat) (o t:Nat) (k:Nat->Nat->Bool) :
  E2 as o t k=k (Nat.lor o (PackedRect.orL as)) (PackedRect.tw as o t):=by
 induction as generalizing o t with
 | nil =>
  change k o t=k (o|||0) t
  simp
 | cons a l ih =>
  change A (Nat.lor o a) (fun o' =>
   A (Nat.lor t (Nat.land o a)) (fun t'=>E2 l o' t' k))=_
  rw [O,O,ih]
  change k ((o|||a)|||PackedRect.orL l) _ =
   k (o|||(a|||PackedRect.orL l)) _
  rw [Nat.lor_assoc];rfl
theorem W2 (t:Nat) (as:List Nat) (acc:Nat) :
  C6 (Nat.xor t PackedRect.full) as acc=PackedRect.hullsOK t as acc:=by
 induction as generalizing acc with
 | nil=>rfl
 | cons a l ih =>
  change A (D9 (Nat.land a (Nat.xor t PackedRect.full))) (fun p =>
   Nat.beq (Nat.land p a) p&&Nat.beq (Nat.land acc p) 0 &&
   A (Nat.lor acc p) (fun acc'=>C6 (Nat.xor t PackedRect.full) l acc'))=_
  simp only [O,Id,ih,PackedRect.hullsOK,PackedRect.priv,Bool.and_assoc]
theorem Fa (as:List Nat):H6 as=PackedRect.avOK1Cov as:=by
 unfold H6 PackedRect.avOK1Cov PackedRect.avOK1
 rw [Bn,O,W2]
 have h0:Nat.lor 0 (PackedRect.orL as)=PackedRect.orL as:=Nat.zero_or _
 rw [h0]
def D6 (as:List Nat):Bool :=
 E2 as 0 0 fun _ t =>
  A (Nat.xor t PackedRect.full) fun invT=>C6 invT as 0
theorem Hp (as:List Nat):D6 as=PackedRect.avOK1 as:=by
 unfold D6 PackedRect.avOK1
 rw [Bn,O,W2]
theorem Z7 (x J:Nat):∀ n,E0 x J n=PackedRect.rect x J n
 | 0=>rfl
 | n+1=>by
  unfold E0 PackedRect.rect
  rw [O,Z7 x J n]
  cases PackedRect.tb x n <;> simp
theorem C2 (x:Nat):q8 x=PackedRect.rectW x:=by
 simp [q8,PackedRect.rectW,O,Z7]
theorem V0 (w:Nat) (rows:List Nat):k0 w rows < 2^rows.length:=by
 induction rows with
 | nil=>simp [k0]
 | cons r rs ih =>
  change (((w>>>r)&&&1)|||(k0 w rs<<<1)) < 2^(rs.length+1)
  have hb:((w>>>r)&&&1) < 2:=by
   have:((w>>>r)&&&1)<=1:=Nat.and_le_right
   omega
  have hlo:(((w>>>r)&&&1)|||(k0 w rs<<<1)) =
    (k0 w rs)*2+((w>>>r)&&&1):=by
   apply Nat.eq_of_testBit_eq
   intro i
   rw [Nat.testBit_or,Nat.testBit_shiftLeft]
   cases i with
   | zero =>
    simp only [Nat.not_le.mpr (by decide:0 < 1),decide_false,Bool.false_and,Bool.or_false]
    have hm:(k0 w rs*2+((w>>>r)&&&1)) % 2=((w>>>r)&&&1) % 2:=by omega
    simp [Nat.testBit_zero,hm]
   | succ i =>
    have hgt:1<=i+1:=by omega
    have hsub:i+1 - 1=i:=by omega
    have hzero:((w>>>r)&&&1).testBit (i+1)=false:=by
     apply Nat.testBit_lt_two_pow
     have:2<=2^(i+1):=by
      calc 2=2^1:=by rfl
      _<=2^(i+1):=Nat.pow_le_pow_right (by decide) (by omega)
     omega
    have hge:decide (i+1>=1)=true:=decide_eq_true (by omega)
    rw [hzero,Bool.false_or,hge,Bool.true_and,hsub]
    have hdiv:(k0 w rs*2+((w>>>r)&&&1))/2=k0 w rs:=by omega
    rw [Nat.testBit_succ,hdiv]
  rw [hlo,Nat.pow_succ]
  omega
theorem U0 {mask goal:Nat} {c:a9}
  (ok:d5 mask goal c) (w:Nat) :
  d8 c (mask^^^w)=16777215^^^d8 c w:=by
 have h16:(16777215:Nat)=2^24 - 1:=by decide
 apply Nat.eq_of_testBit_eq
 intro i
 rw [Nat.testBit_xor,h16,Nat.testBit_two_pow_sub_one]
 by_cases hi:i < 24
 . rw [v0 c (mask^^^w) hi,v0 c w hi,Nat.testBit_xor,decide_eq_true hi]
   have hm:mask.testBit (f2 c i)=true:=by
    by_cases h12:i < 12
    . exact y4 ok h12
    . have hsub:12+(i - 12)=i:=by omega
      rw [← hsub]
      exact y3 ok (by omega)
   rw [hm]
 . have hge:24<=i:=Nat.le_of_not_lt hi
   have hlt1:d8 c (mask^^^w) < 2^i:=by
    calc d8 c (mask^^^w) < 2^c.val.length:=V0 _ _
    _=2^24:=by rw [c.property]
    _<=2^i:=Nat.pow_le_pow_right (by decide) hge
   have hlt2:d8 c w < 2^i:=by
    calc d8 c w < 2^c.val.length:=V0 _ _
    _=2^24:=by rw [c.property]
    _<=2^i:=Nat.pow_le_pow_right (by decide) hge
   rw [Nat.testBit_lt_two_pow hlt1,Nat.testBit_lt_two_pow hlt2,decide_eq_false hi]
   rfl
def k4 (ws:List Nat) (bit p n accP accN:Nat)
  (k:Nat->Nat->Bool):Bool :=
 (List.rec
  (motive:=fun _=>Nat->Nat->Nat->Nat->Nat->(Nat->Nat->Bool)->Bool)
  (fun _ _ _ ap an cont=>cont ap an)
  (fun w rest ih b p n ap an cont =>
   if Nat.beq p 0||Nat.beq n 0 then cont ap an
   else
    A (p&&&w) fun p1 =>
     A (n&&&w) fun n1 =>
      A (p^^^p1) fun p0 =>
       A (n^^^n1) fun n0 =>
        match b5 false rest p1 n0 with
        | false =>
         match b5 false rest p0 n1 with
         | false=>true
         | true =>
          A (ap|||b) fun ap1 =>
           if !Nat.beq (ap1&&&an) 0 then true
           else A (b+b) fun b2 =>
            ih b2 p1 n1 ap1 an (fun ap2 an2 =>
             if !Nat.beq (ap2&&&an2) 0 then true
             else ih b2 p0 n0 ap2 an2 cont)
        | true =>
         match b5 false rest p0 n1 with
         | false =>
          A (an|||b) fun an1 =>
           if !Nat.beq (ap&&&an1) 0 then true
           else A (b+b) fun b2 =>
            ih b2 p1 n1 ap an1 (fun ap2 an2 =>
             if !Nat.beq (ap2&&&an2) 0 then true
             else ih b2 p0 n0 ap2 an2 cont)
         | true =>
          A (b+b) fun b2 =>
           ih b2 p1 n1 ap an (fun ap2 an2 =>
            if !Nat.beq (ap2&&&an2) 0 then true
            else ih b2 p0 n0 ap2 an2 cont))
  ws) bit p n accP accN k
theorem Cp {mask:Nat} {all:List Nat} {sign:Nat->Bool} {f:Nat->Nat->Nat}
  {ws:List Nat} {idx bit p n ap an:Nat} {cont:Nat->Nat->Bool}
  (hDrop:all.drop idx=ws) (hBit:bit=1<<<idx)
  (hAcc:(∀ j,ap.testBit j=true->sign (all.getD j 0)=false) /\
      (∀ j,an.testBit j=true->sign (all.getD j 0)=true))
  (hAct:∀ p' n',p.testBit p'=true->n.testBit n'=true ->
   f p' n' ∈ ws/\mask.testBit p'=true/\mask.testBit n'=true /\
   (L mask sign (f p' n')).testBit p'=true /\
   (L mask sign (f p' n')).testBit n'=false)
  (hCont:∀ fp fn,
   (∀ j,fp.testBit j=true->sign (all.getD j 0)=false) ->
   (∀ j,fn.testBit j=true->sign (all.getD j 0)=true) ->
   cont fp fn=false) :
  k4 ws bit p n ap an cont=false:=by
 have sepNe {u:Nat} {p' n':Nat} (hmp:mask.testBit p'=true) (hmn:mask.testBit n'=true)
   (h1:(L mask sign u).testBit p'=true)
   (h2:(L mask sign u).testBit n'=false)
   (heq:u.testBit p'=u.testBit n'):False:=by
  cases hs:sign u <;> simp only [L,hs,Bool.false_eq_true,ite_false,ite_true,
   Nat.testBit_xor,hmp,hmn,heq] at h1 h2
  . exact Bool.noConfusion (h1.symm.trans h2)
  . exact Bool.noConfusion (h1.symm.trans h2)
 have noConflict {x y:Nat}
   (hx:∀ j,x.testBit j=true->sign (all.getD j 0)=false)
   (hy:∀ j,y.testBit j=true->sign (all.getD j 0)=true) :
   (!Nat.beq (x&&&y) 0)=false:=by
  have hz:x&&&y=0:=by
   apply Nat.eq_of_testBit_eq
   intro j
   rw [Nat.testBit_and,Nat.zero_testBit]
   cases hxj:x.testBit j
   . rfl
   . cases hyj:y.testBit j
     . rfl
     . exact False.elim (Bool.noConfusion ((hx j hxj).symm.trans (hy j hyj)))
  simp [hz]
 induction ws generalizing idx bit p n ap an cont with
 | nil=>exact hCont ap an hAcc.1 hAcc.2
 | cons w rest ih =>
  change (if Nat.beq p 0||Nat.beq n 0 then cont ap an
   else A (p&&&w) fun p1 =>
    A (n&&&w) fun n1 =>
     A (p^^^p1) fun p0 =>
      A (n^^^n1) fun n0 =>
       match b5 false rest p1 n0 with
       | false =>
        match b5 false rest p0 n1 with
        | false=>true
        | true =>
         A (ap|||bit) fun ap1 =>
          if !Nat.beq (ap1&&&an) 0 then true
          else A (bit+bit) fun b2 =>
           k4 rest b2 p1 n1 ap1 an (fun ap2 an2 =>
            if !Nat.beq (ap2&&&an2) 0 then true
            else k4 rest b2 p0 n0 ap2 an2 cont)
       | true =>
        match b5 false rest p0 n1 with
        | false =>
         A (an|||bit) fun an1 =>
          if !Nat.beq (ap&&&an1) 0 then true
          else A (bit+bit) fun b2 =>
           k4 rest b2 p1 n1 ap an1 (fun ap2 an2 =>
            if !Nat.beq (ap2&&&an2) 0 then true
            else k4 rest b2 p0 n0 ap2 an2 cont)
        | true =>
         A (bit+bit) fun b2 =>
          k4 rest b2 p1 n1 ap an (fun ap2 an2 =>
           if !Nat.beq (ap2&&&an2) 0 then true
           else k4 rest b2 p0 n0 ap2 an2 cont))=false
  by_cases h0:(Nat.beq p 0||Nat.beq n 0)=true
  . simp only [h0,ite_true];exact hCont ap an hAcc.1 hAcc.2
  . simp only [h0,Bool.false_eq_true,ite_false,O]
    have hidxLt:idx < all.length:=by
     by_contra hge
     have:all.drop idx=[]:=List.drop_eq_nil_of_le (Nat.le_of_not_lt hge)
     rw [this] at hDrop;cases hDrop
    have hwEq:all.getD idx 0=w:=by
     have hcons:=List.drop_eq_getElem_cons hidxLt
     rw [hDrop] at hcons
     have:=(List.cons.inj hcons).1
     simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidxLt] using this.symm
    have hDrop':all.drop (idx+1)=rest:=by
     have hcons:=List.drop_eq_getElem_cons hidxLt
     rw [hDrop] at hcons
     exact (List.cons.inj hcons).2.symm
    have hBit2:bit+bit=1<<<(idx+1):=by
     rw [hBit,Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.one_mul,Nat.one_mul,Nat.pow_succ]
     omega
    have bitTest (j:Nat):bit.testBit j=true->j=idx:=by
     intro h
     rw [hBit,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at h
     exact (decide_eq_true_eq.mp h).symm
    have hAct1:∀ p' n',(p&&&w).testBit p'=true->(n&&&w).testBit n'=true ->
      f p' n' ∈ rest/\mask.testBit p'=true/\mask.testBit n'=true /\
      (L mask sign (f p' n')).testBit p'=true /\
      (L mask sign (f p' n')).testBit n'=false:=by
     intro p' n' hp' hn'
     rw [Nat.testBit_and,Bool.and_eq_true] at hp' hn'
     obtain ⟨hmem,hmp,hmn,h1,h2⟩:=hAct p' n' hp'.1 hn'.1
     rcases List.mem_cons.mp hmem with heq | hrest
     . rw [heq] at h1 h2
       exact False.elim (sepNe hmp hmn h1 h2 (hp'.2.trans hn'.2.symm))
     . exact ⟨hrest,hmp,hmn,h1,h2⟩
    have hAct0:∀ p' n',(p^^^(p&&&w)).testBit p'=true->(n^^^(n&&&w)).testBit n'=true ->
      f p' n' ∈ rest/\mask.testBit p'=true/\mask.testBit n'=true /\
      (L mask sign (f p' n')).testBit p'=true /\
      (L mask sign (f p' n')).testBit n'=false:=by
     intro p' n' hp' hn'
     have hp0:=t7 hp'
     have hn0:=t7 hn'
     obtain ⟨hmem,hmp,hmn,h1,h2⟩:=hAct p' n' hp0.1 hn0.1
     rcases List.mem_cons.mp hmem with heq | hrest
     . rw [heq] at h1 h2
       exact False.elim (sepNe hmp hmn h1 h2 (hp0.2.trans hn0.2.symm))
     . exact ⟨hrest,hmp,hmn,h1,h2⟩
    have hSignF (hP:b5 false rest (p&&&w) (n^^^(n&&&w))=false) :
      sign w=false:=by
     obtain ⟨p',n',hp',hn',hall⟩:=E6 hP
     rw [Nat.testBit_and,Bool.and_eq_true] at hp'
     have hn0:=t7 hn'
     obtain ⟨hmem,hmp,hmn,h1,h2⟩:=hAct p' n' hp'.1 hn0.1
     have hfw:f p' n'=w:=by
      rcases List.mem_cons.mp hmem with heq | hrest
      . exact heq
      . exact False.elim (sepNe hmp hmn h1 h2 (by simpa using hall _ hrest))
     rw [hfw] at h1
     cases hs:sign w with
     | false=>rfl
     | true =>
      simp only [L,hs,ite_true,Nat.testBit_xor,hmp,hp'.2] at h1
      simp at h1
    have hSignT (hN:b5 false rest (p^^^(p&&&w)) (n&&&w)=false) :
      sign w=true:=by
     obtain ⟨p',n',hp',hn',hall⟩:=E6 hN
     have hp0:=t7 hp'
     rw [Nat.testBit_and,Bool.and_eq_true] at hn'
     obtain ⟨hmem,hmp,hmn,h1,h2⟩:=hAct p' n' hp0.1 hn'.1
     have hfw:f p' n'=w:=by
      rcases List.mem_cons.mp hmem with heq | hrest
      . exact heq
      . exact False.elim (sepNe hmp hmn h1 h2 (by simpa using hall _ hrest))
     rw [hfw] at h1
     cases hs:sign w with
     | true=>rfl
     | false =>
      simp only [L,hs,Bool.false_eq_true,ite_false] at h1
      rw [hp0.2] at h1;simp at h1
    have runTail {ap1 an1:Nat}
      (h1:(∀ j,ap1.testBit j=true->sign (all.getD j 0)=false) /\
         (∀ j,an1.testBit j=true->sign (all.getD j 0)=true)) :
      k4 rest (bit+bit) (p&&&w) (n&&&w) ap1 an1
       (fun ap2 an2=>if !Nat.beq (ap2&&&an2) 0 then true
        else k4 rest (bit+bit) (p^^^(p&&&w)) (n^^^(n&&&w)) ap2 an2 cont)=false:=by
     apply ih hDrop' hBit2 h1 hAct1
     intro ap2 an2 hap2 han2
     rw [noConflict hap2 han2]
     exact ih hDrop' hBit2 ⟨hap2,han2⟩ hAct0 hCont
    cases hP:b5 false rest (p&&&w) (n^^^(n&&&w)) <;>
     cases hN:b5 false rest (p^^^(p&&&w)) (n&&&w)
    . exact False.elim (Bool.noConfusion ((hSignF hP).symm.trans (hSignT hN)))
    . have hsw:=hSignF hP
      have hAp1:∀ j,(ap|||bit).testBit j=true->sign (all.getD j 0)=false:=by
       intro j hj
       rw [Nat.testBit_or,Bool.or_eq_true] at hj
       rcases hj with hj | hj
       . exact hAcc.1 j hj
       . rw [bitTest j hj,hwEq];exact hsw
      dsimp only
      rw [noConflict hAp1 hAcc.2]
      exact runTail ⟨hAp1,hAcc.2⟩
    . have hsw:=hSignT hN
      have hAn1:∀ j,(an|||bit).testBit j=true->sign (all.getD j 0)=true:=by
       intro j hj
       rw [Nat.testBit_or,Bool.or_eq_true] at hj
       rcases hj with hj | hj
       . exact hAcc.2 j hj
       . rw [bitTest j hj,hwEq];exact hsw
      dsimp only
      rw [noConflict hAcc.1 hAn1]
      exact runTail ⟨hAcc.1,hAn1⟩
    . exact runTail hAcc
def u6 (c:a9)
  (fpMask fnMask:Nat):List Nat->Nat->Nat->(List Nat->Bool)->Bool
 | [],_,_,k=>k []
 | w::rest,idx,ambig,k =>
  if fpMask.testBit idx then
   A (q8 (d8 c w)) fun rw =>
    u6 c fpMask fnMask rest (idx+1) ambig (fun tl=>k (rw::tl))
  else if fnMask.testBit idx then
   A (q8 (16777215^^^d8 c w)) fun rw =>
    u6 c fpMask fnMask rest (idx+1) ambig (fun tl=>k (rw::tl))
  else if Nat.beq ambig 0 then false
  else
   A (d8 c w) fun cw =>
    A (q8 cw) fun rwP =>
     A (q8 (16777215^^^cw)) fun rwN =>
      u6 c fpMask fnMask rest (idx+1) (ambig - 1) (fun tl=>k (rwP::tl)&&k (rwN::tl))
theorem Ck {mask goal:Nat} {c:a9}
  (ok:d5 mask goal c)
  {all xs:List Nat} {idx fpMask fnMask ambig:Nat} {sign:Nat->Bool} {k:List Nat->Bool}
  (hDrop:all.drop idx=xs)
  (hMask:(∀ j,fpMask.testBit j=true->sign (all.getD j 0)=false) /\
   (∀ j,fnMask.testBit j=true->sign (all.getD j 0)=true))
  (hok:u6 c fpMask fnMask xs idx ambig k=true) :
  k (xs.map (fun w=>PackedRect.rectW (d8 c (L mask sign w))))=true:=by
 induction xs generalizing idx ambig k with
 | nil=>exact hok
 | cons w rest ih =>
  have hidxLt:idx < all.length:=by
   by_contra hge
   have:all.drop idx=[]:=List.drop_eq_nil_of_le (Nat.le_of_not_lt hge)
   rw [this] at hDrop;cases hDrop
  have hwEq:all.getD idx 0=w:=by
   have hcons:=List.drop_eq_getElem_cons hidxLt
   rw [hDrop] at hcons
   have:=(List.cons.inj hcons).1
   simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidxLt] using this.symm
  have hDrop':all.drop (idx+1)=rest:=by
   have hcons:=List.drop_eq_getElem_cons hidxLt
   rw [hDrop] at hcons
   exact (List.cons.inj hcons).2.symm
  unfold u6 at hok
  cases hfp:fpMask.testBit idx
  . cases hfn:fnMask.testBit idx
    . simp only [hfp,hfn,Bool.false_eq_true,ite_false] at hok
      cases ambig with
      | zero=>simp at hok
      | succ ambig =>
       have hnz:Nat.beq (ambig+1) 0=false:=i5 (Nat.succ_ne_zero ambig)
       simp only [hnz,Bool.false_eq_true,ite_false,O,C2] at hok
       have r:=ih hDrop' hok
       rcases Bool.and_eq_true_iff.mp r with ⟨rP,rN⟩
       cases hs:sign w
       . simpa [L,hs] using rP
       . simpa [L,hs,U0 ok w] using rN
    . simp only [hfp,hfn,Bool.false_eq_true,ite_false,ite_true,O,C2] at hok
      have hs:sign w=true:=by rw [← hwEq];exact hMask.2 idx hfn
      simpa [L,hs,U0 ok w] using ih hDrop' hok
  . simp only [hfp,ite_true,O,C2] at hok
    have hs:sign w=false:=by rw [← hwEq];exact hMask.1 idx hfp
    simpa [L,hs] using ih hDrop' hok
def u4 (mask goal:Nat) (c:a9) (ws:List Nat):Bool :=
 k4 ws 1 goal (mask^^^goal) 0 0 (fun fp fn =>
  if !Nat.beq (fp&&&fn) 0 then true
  else u6 c fp fn ws 0 4 (fun rws=>!H6 rws))
theorem R6 {mask goal fuel:Nat} {c:a9} {ws:List Nat}
  (goalMask:E mask goal) (ok:d5 mask goal c)
  {k t:Nat} (tight:ws.length+t=fuel+1)
  (nd:ws.Nodup) (hkLe:k<=fuel) (live:LiveWord mask goal k t ws.toFinset) :
  u4 mask goal c ws=false:=by
 have card:=(l9 live).2
 rw [List.toFinset_card_of_nodup nd] at card
 change ws.length+t<=k+1 at card
 have hk:ws.toFinset.card+t=k+1:=by
  have q:ws.toFinset.card=ws.length:=List.toFinset_card_of_nodup nd
  omega
 obtain ⟨sign,skw⟩:=Dq live hk
 have rectTrue:=Cl ok nd skw
 obtain ⟨f,hf,_⟩:=skw
 have negInfo {x:Nat} (hx:(mask^^^goal).testBit x=true) :
   mask.testBit x=true/\goal.testBit x=false:=by
  rw [Nat.testBit_xor] at hx
  have imp:=fun ht:goal.testBit x=true=>o8 goalMask ht
  cases hm:mask.testBit x <;> cases ht:goal.testBit x <;> simp_all
 unfold u4
 apply Cp (all:=ws) (sign:=sign) (f:=f) (idx:=0) (by simp) (by rfl)
  ⟨fun j h=>by simp at h,fun j h=>by simp at h⟩
 . intro p' n' hp' hn'
   have pm:=o8 goalMask hp'
   have nm:=negInfo hn'
   have fspec:=hf p' n' pm hp' nm.1 nm.2
   exact ⟨List.mem_toFinset.mp fspec.1,pm,nm.1,fspec.2.1,fspec.2.2⟩
 . intro fp fn hfp hfn
   have hz:fp&&&fn=0:=by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and,Nat.zero_testBit]
    cases h1:fp.testBit j
    . rfl
    . cases h2:fn.testBit j
      . rfl
      . exact False.elim (Bool.noConfusion ((hfp j h1).symm.trans (hfn j h2)))
   simp only [hz,Nat.beq_refl,Bool.not_true,Bool.false_eq_true,ite_false]
   apply Bool.eq_false_iff.mpr
   intro hbad
   have contra:=Ck ok (all:=ws) (idx:=0) (by simp) ⟨hfp,hfn⟩ hbad
   simp [Fa,rectTrue] at contra
def q1 (p:Nat) (ws:List Nat) (rem:Nat):Nat :=
 List.rec rem (fun w _ next=>if w.testBit p then next&&&w else next) ws
theorem S2 (p n:Nat) (ws:List Nat) (rem:Nat) :
  (q1 p ws rem).testBit n=true <->
   rem.testBit n=true/\∀ w ∈ ws,w.testBit p=true->w.testBit n=true:=by
 induction ws with
 | nil=>simp [q1]
 | cons w ws ih =>
  change (if w.testBit p then q1 p ws rem&&&w else q1 p ws rem).testBit n=true<->_
  cases hp:w.testBit p
  . simp only [Bool.false_eq_true,ite_false,ih,List.mem_cons,forall_eq_or_imp,hp,
     false_implies,true_and]
  . simp only [ite_true,Nat.testBit_and,Bool.and_eq_true,ih,List.mem_cons,forall_eq_or_imp,
     hp,true_implies]
    tauto
def q2 (p:Nat) (ws:List Nat) (rem:Nat):Nat :=
 List.rec rem (fun w _ next=>if w.testBit p then next else next^^^(next&&&w)) ws
theorem Dp (p n:Nat) (ws:List Nat) (rem:Nat) :
  (q2 p ws rem).testBit n=true <->
   rem.testBit n=true/\∀ w ∈ ws,w.testBit p=false->w.testBit n=false:=by
 induction ws with
 | nil=>simp [q2]
 | cons w ws ih =>
  change (if w.testBit p then q2 p ws rem
   else q2 p ws rem^^^(q2 p ws rem&&&w)).testBit n=true<->_
  cases hp:w.testBit p
  . simp only [Bool.false_eq_true,ite_false,List.mem_cons,forall_eq_or_imp,hp,true_implies]
    constructor
    . intro h
      have ⟨h1,h2⟩:=t7 h
      exact ⟨(ih.mp h1).1,h2,(ih.mp h1).2⟩
    . intro ⟨hr,hwn,hall⟩
      have h1:=ih.mpr ⟨hr,hall⟩
      rw [Nat.testBit_xor,Nat.testBit_and,h1,hwn]
      rfl
  . simp only [ite_true,ih,List.mem_cons,forall_eq_or_imp,hp,Bool.true_eq_false,
     false_implies,true_and]
def v2 (ws:List Nat) (goal neg:Nat):Nat->Nat->Nat->(Nat×Nat)
 | 0,bp,bn=>(bp,bn)
 | p+1,bp,bn =>
  if goal.testBit p then
   A (q1 p ws neg) fun miss =>
    if Nat.beq miss 0 then v2 ws goal neg p bp bn
    else v2 ws goal neg p (bp|||(1<<<p)) (bn|||miss)
  else v2 ws goal neg p bp bn
def B4 (ws:List Nat) (bp bn:Nat):Nat->Bool
 | 0=>false
 | p+1 =>
  (bp.testBit p&&!Nat.beq (q2 p ws bn) 0)||B4 ws bp bn p
def u7 (mask goal:Nat) (ws:List Nat):Bool :=
 let (bp,bn):=v2 ws goal (mask^^^goal) 64 0 0
 B4 ws bp bn 64
theorem Cf {mask goal:Nat} (goalMask:E mask goal)
  {k t:Nat} {S:Finset Nat} (live:LiveWord mask goal k t S) (ht1:t=1)
  {p1 n1 p2 n2:Nat}
  (hp1:goal.testBit p1=true) (hmn1:mask.testBit n1=true) (hn1:goal.testBit n1=false)
  (hdir1:∀ w ∈ S,w.testBit p1=true->w.testBit n1=true)
  (hp2:goal.testBit p2=true) (hmn2:mask.testBit n2=true) (hn2:goal.testBit n2=false)
  (hdir2:∀ w ∈ S,w.testBit p2=true->w.testBit n2=true) :
  ∃ w ∈ S,w.testBit p1=false/\w.testBit n2=true:=by
 induction live using LiveWord.ind with
 | stop _=>omega
 | @unary k u U a ha hfresh tail _ =>
  have hu:u=0:=by omega
  subst hu
  obtain ⟨w1,hw1,w1p,w1n⟩:=B6 tail hp1 hn1
  have hw1eq:w1=mask^^^a:=by
   rcases Finset.mem_insert.mp hw1 with rfl | hU
   . rfl
   . have h:=hdir1 w1 (Finset.mem_insert_of_mem hU) w1p
     rw [h] at w1n;cases w1n
  subst hw1eq
  obtain ⟨w2,hw2,w2p,w2n⟩:=B6 tail hp2 hn2
  have hw2eq:w2=mask^^^a:=by
   rcases Finset.mem_insert.mp hw2 with rfl | hU
   . rfl
   . have h:=hdir2 w2 (Finset.mem_insert_of_mem hU) w2p
     rw [h] at w2n;cases w2n
  subst hw2eq
  have hmp1:=o8 goalMask hp1
  rw [Nat.testBit_xor,hmp1] at w1p
  rw [Nat.testBit_xor,hmn2] at w2n
  have hap1:a.testBit p1=false:=by cases h:a.testBit p1 <;> simp_all
  have han2:a.testBit n2=true:=by cases h:a.testBit n2 <;> simp_all
  exact ⟨a,Finset.mem_insert_self _ _,hap1,han2⟩
 | @binary k u U a b d ha hb hab hfresh tail ih =>
  have hmono {p n:Nat} (hd:∀ w ∈ insert a (insert b U),w.testBit p=true->w.testBit n=true) :
    ∀ w ∈ insert (F d a b) U,w.testBit p=true->w.testBit n=true:=by
   intro w hw hwp
   rcases Finset.mem_insert.mp hw with rfl | hU
   . have ha':=hd a (Finset.mem_insert_self _ _)
     have hb':=hd b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
     cases d
     . simp only [F,Bool.false_eq_true,ite_false,Nat.testBit_and,Bool.and_eq_true] at hwp ⊢
       exact ⟨ha' hwp.1,hb' hwp.2⟩
     . simp only [F,ite_true,Nat.testBit_or,Bool.or_eq_true] at hwp ⊢
       exact hwp.imp ha' hb'
   . exact hd w (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU)) hwp
  obtain ⟨w,hw,hwp1,hwn2⟩:=ih ht1 (hmono hdir1) (hmono hdir2)
  rcases Finset.mem_insert.mp hw with rfl | hU
  . cases d
    . simp only [F,Bool.false_eq_true,ite_false,Nat.testBit_and,
       Bool.and_eq_false_iff,Bool.and_eq_true] at hwp1 hwn2
      rcases hwp1 with ha1 | hb1
      . exact ⟨a,Finset.mem_insert_self _ _,ha1,hwn2.1⟩
      . exact ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),hb1,hwn2.2⟩
    . simp only [F,ite_true,Nat.testBit_or,
       Bool.or_eq_false_iff,Bool.or_eq_true] at hwp1 hwn2
      rcases hwn2 with ha2 | hb2
      . exact ⟨a,Finset.mem_insert_self _ _,hwp1.1,ha2⟩
      . exact ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),hwp1.2,hb2⟩
  . exact ⟨w,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU),hwp1,hwn2⟩
theorem z9 (ws:List Nat) (goal neg:Nat) :
  ∀ k bp bn,
   (∀ p,bp.testBit p=true->goal.testBit p=true /\
    ∃ n,neg.testBit n=true/\∀ w ∈ ws,w.testBit p=true->w.testBit n=true) ->
   (∀ n,bn.testBit n=true->neg.testBit n=true /\
    ∃ p,goal.testBit p=true/\∀ w ∈ ws,w.testBit p=true->w.testBit n=true) ->
   let r:=v2 ws goal neg k bp bn
   (∀ p,r.1.testBit p=true->goal.testBit p=true /\
    ∃ n,neg.testBit n=true/\∀ w ∈ ws,w.testBit p=true->w.testBit n=true) /\
   (∀ n,r.2.testBit n=true->neg.testBit n=true /\
    ∃ p,goal.testBit p=true/\∀ w ∈ ws,w.testBit p=true->w.testBit n=true)
 | 0,bp,bn,hbp,hbn=>⟨hbp,hbn⟩
 | p+1,bp,bn,hbp,hbn=>by
  unfold v2
  cases hgp:goal.testBit p
  . simp only [Bool.false_eq_true,ite_false]
    exact z9 ws goal neg p bp bn hbp hbn
  . simp only [ite_true,O]
    cases hmz:Nat.beq (q1 p ws neg) 0
    . simp only [Bool.false_eq_true,ite_false]
      have hnz:q1 p ws neg≠0:=fun h=>by rw [h] at hmz;cases hmz
      have hex:∃ n,(q1 p ws neg).testBit n=true:=by
       by_contra! hall
       exact hnz (Nat.eq_of_testBit_eq fun i=>by simp [hall i])
      apply z9 ws goal neg p
      . intro q hq
        rw [Nat.testBit_or,Bool.or_eq_true] at hq
        rcases hq with hq | hq
        . exact hbp q hq
        . have hqp:q=p:=by
           rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hq
           exact (decide_eq_true_eq.mp hq).symm
          subst q
          obtain ⟨n,hn⟩:=hex
          exact ⟨hgp,n,(S2 p n ws neg).mp hn⟩
      . intro n hn
        rw [Nat.testBit_or,Bool.or_eq_true] at hn
        rcases hn with hn | hn
        . exact hbn n hn
        . have ⟨hneg,hall⟩:=(S2 p n ws neg).mp hn
          exact ⟨hneg,p,hgp,hall⟩
    . simp only [ite_true]
      exact z9 ws goal neg p bp bn hbp hbn
theorem R8 (ws:List Nat) (bp bn:Nat) :
  ∀ k,B4 ws bp bn k=true ->
   ∃ p n,bp.testBit p=true/\bn.testBit n=true /\
    ∀ w ∈ ws,w.testBit p=false->w.testBit n=false
 | 0,h=>by cases h
 | p+1,h=>by
  unfold B4 at h
  rw [Bool.or_eq_true] at h
  rcases h with h1 | h2
  . rw [Bool.and_eq_true,Bool.not_eq_true'] at h1
    have hnz:q2 p ws bn≠0:=fun heq=>by rw [heq] at h1;cases h1.2
    have hex:∃ n,(q2 p ws bn).testBit n=true:=by
     by_contra! hall
     exact hnz (Nat.eq_of_testBit_eq fun i=>by simp [hall i])
    obtain ⟨n,hn⟩:=hex
    have ⟨hbn,hall⟩:=(Dp p n ws bn).mp hn
    exact ⟨p,n,h1.1,hbn,hall⟩
  . exact R8 ws bp bn p h2
theorem R3 {mask goal:Nat} {ws:List Nat} {k:Nat}
  (goalMask:E mask goal) (live:LiveWord mask goal k 1 ws.toFinset) :
  u7 mask goal ws=false:=by
 apply Bool.eq_false_iff.mpr
 intro hfail
 unfold u7 at hfail
 have hspec:=z9 ws goal (mask^^^goal) 64 0 0
  (fun _ h=>by simp at h) (fun _ h=>by simp at h)
 obtain ⟨p1,n2,hbp1,hbn2,hno⟩:=R8 ws _ _ 64 hfail
 obtain ⟨hp1,n1,hneg1,hdir1⟩:=hspec.1 p1 hbp1
 obtain ⟨hneg2,p2,hp2,hdir2⟩:=hspec.2 n2 hbn2
 have negInfo {x:Nat} (hx:(mask^^^goal).testBit x=true) :
   mask.testBit x=true/\goal.testBit x=false:=by
  rw [Nat.testBit_xor] at hx
  have imp:=fun ht:goal.testBit x=true=>o8 goalMask ht
  cases hm:mask.testBit x <;> cases ht:goal.testBit x <;> simp_all
 have ⟨hmn1,hgn1⟩:=negInfo hneg1
 have ⟨hmn2,hgn2⟩:=negInfo hneg2
 obtain ⟨w,hw,hwp1,hwn2⟩:=Cf goalMask live rfl
  hp1 hmn1 hgn1 (fun w hw=>hdir1 w (List.mem_toFinset.mp hw))
  hp2 hmn2 hgn2 (fun w hw=>hdir2 w (List.mem_toFinset.mp hw))
 have hbad:=hno w (List.mem_toFinset.mp hw) hwp1
 rw [hbad] at hwn2
 cases hwn2
def c8:Nat->List Nat->List Nat
 | _,[]=>[]
 | 0,_::xs=>xs
 | k+1,x::xs=>x::c8 k xs
theorem j6 {ws:List Nat} {k:Nat} (nd:ws.Nodup) (hk:k < ws.length) :
  c8 k ws=ws.erase (ws.getD k 0):=by
 induction ws generalizing k with
 | nil=>simp at hk
 | cons w ws ih =>
  obtain ⟨hnotin,nd'⟩:=List.nodup_cons.mp nd
  cases k with
  | zero=>simp [c8,List.erase_cons_head]
  | succ k =>
   have hk':k < ws.length:=by simpa using hk
   have hmem:ws.getD k 0 ∈ ws:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk']
    exact List.getElem_mem hk'
   have hne:w≠ws.getD k 0:=fun h=>hnotin (h ▸ hmem)
   have hne_beq:(w==ws.getD k 0)=false:=beq_eq_false_iff_ne.mpr hne
   simp only [c8,List.getD_cons_succ,List.erase_cons,hne_beq,Bool.false_eq_true,ite_false]
   rw [ih nd' hk']
theorem E8 {ws:List Nat} {a b:Nat} (hab:a < b) :
  (c8 b ws).getD a 0=ws.getD a 0:=by
 induction ws generalizing a b with
 | nil=>simp [c8]
 | cons w ws ih =>
  cases b with
  | zero=>omega
  | succ b =>
   cases a with
   | zero=>rfl
   | succ a =>
    simp only [c8,List.getD_cons_succ]
    exact ih (by omega)
theorem o7 {ws:List Nat} {k:Nat} (hk:k < ws.length) :
  (c8 k ws).length+1=ws.length:=by
 induction ws generalizing k with
 | nil=>simp at hk
 | cons w ws ih =>
  cases k with
  | zero=>simp [c8]
  | succ k =>
   simp only [c8,List.length_cons]
   have:=ih (by simpa using hk)
   omega
theorem U2 {ws:List Nat} {k:Nat} (nd:ws.Nodup) (hk:k < ws.length) :
  (c8 k ws).Nodup:=by
 rw [j6 nd hk]
 exact nd.erase _
def k6 (ws:List Nat) (a b:Nat) (kl kr:Bool):List Nat :=
 if kl then
  if kr then ws else c8 b ws
 else
  if kr then c8 a ws else c8 a (c8 b ws)
theorem T5 {ws:List Nat} {a b op keep:Nat} (nd:ws.Nodup)
  (ha:a < ws.length) (hb:b < ws.length)
  (hlegal:(a=b/\op=2)\/(a < b/\op < 2)) :
  k6 ws a b (keep.testBit 0) (op==2||keep.testBit 1) =
   f4 ws op keep (ws.getD a 0) (ws.getD b 0):=by
 unfold k6 f4
 rcases hlegal with ⟨rfl,rfl⟩ | ⟨hab,hop⟩
 . simp only [beq_self_eq_true,Bool.true_or,ite_true,W]
   cases keep.testBit 0
   . exact j6 nd ha
   . rfl
 . have hop2:(op==2)=false:=i5 (by omega)
   simp only [hop2,Bool.false_or]
   cases keep.testBit 0 <;> cases keep.testBit 1
   . simp only [Bool.false_eq_true,ite_false,W]
     have hlen:a < (c8 b ws).length:=by
      have:=o7 hb;omega
     have hndB:=U2 nd hb
     rw [j6 hndB hlen,E8 hab,j6 nd hb]
     exact List.erase_comm (ws.getD b 0) (ws.getD a 0)
   . simp only [Bool.false_eq_true,ite_false,ite_true,W]
     exact j6 nd ha
   . simp only [Bool.false_eq_true,ite_false,ite_true,W]
     exact j6 nd hb
   . simp only [ite_true,W]
theorem x3 {cm:Nat} {ws:List Nat} {k:Nat} (hk:k < ws.length) :
  V cm (c8 k ws)+(if Y cm (ws.getD k 0) then 1 else 0)=V cm ws:=by
 induction ws generalizing k with
 | nil=>simp at hk
 | cons w ws ih =>
  cases k with
  | zero =>
   change V cm ws+(if Y cm w then 1 else 0) =
    if Y cm w then V cm ws+1 else V cm ws
   cases Y cm w <;> simp
  | succ k =>
   have hk':k < ws.length:=by simpa using hk
   have:=ih hk'
   change (if Y cm w then V cm (c8 k ws)+1 else V cm (c8 k ws)) +
    (if Y cm (ws.getD k 0) then 1 else 0) =
    if Y cm w then V cm ws+1 else V cm ws
   cases Y cm w <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> omega
def Q:Nat->Nat->Nat
 | 0,_=>0
 | n+1,x=>(x&&&1)+Q n (x>>>1)
def o6 (x:Nat):Nat:=(0x4332322132212110>>>(x<<<2))&&&7
theorem q3:∀ x < 16,o6 x=Q 4 x:=by decide
def o5 (x:Nat):Nat :=
 o6 (x&&&15)+o6 ((x>>>4)&&&15)+o6 ((x>>>8)&&&15)
theorem u1 (a b x:Nat):Q (a+b) x=Q a x+Q b (x>>>a):=by
 induction a generalizing x with
 | zero=>simp [Q]
 | succ a ih =>
  rw [Nat.succ_add]
  change (x&&&1)+Q (a+b) (x>>>1)=(x&&&1)+Q a (x>>>1)+Q b (x>>>(a+1))
  rw [ih (x>>>1)]
  have hsh:(x>>>1)>>>a=x>>>(a+1):=by
   rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
     Nat.div_div_eq_div_mul,← Nat.pow_add,Nat.add_comm]
  rw [hsh]
  omega
theorem E7 (i:Nat):(1:Nat).testBit (i+1)=false:=by
 rw [Nat.testBit_succ];simp
theorem r6 (n x:Nat):Q n (x&&&B n)=Q n x:=by
 induction n generalizing x with
 | zero=>rfl
 | succ n ih =>
  change ((x&&&B (n+1))&&&1)+Q n ((x&&&B (n+1))>>>1) =
   (x&&&1)+Q n (x>>>1)
  have h1:(x&&&B (n+1))&&&1=x&&&1:=by
   apply Nat.eq_of_testBit_eq;intro i
   simp only [Nat.testBit_and]
   cases i with
   | zero=>simp [B,Nat.testBit_two_pow_sub_one]
   | succ i=>simp [E7]
  have h2:(x&&&B (n+1))>>>1=(x>>>1)&&&B n:=by
   apply Nat.eq_of_testBit_eq;intro i
   simp only [Nat.testBit_shiftRight,Nat.testBit_and,B,Nat.testBit_two_pow_sub_one]
   have:(1+i < n+1)<->(i < n):=by omega
   simp [this]
  rw [h1,h2,ih]
theorem Ht (n:Nat):Q n 0=0:=by
 induction n with
 | zero=>rfl
 | succ n ih=>change (0&&&1)+Q n (0>>>1)=0;simpa using ih
theorem K9 {n m x:Nat} (hnm:n<=m) (hx:x < 2^n):Q m x=Q n x:=by
 obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le hnm
 rw [u1]
 have hz:x>>>n=0:=by rw [Nat.shiftRight_eq_div_pow];exact Nat.div_eq_of_lt hx
 rw [hz,Ht,Nat.add_zero]
theorem I9 {x:Nat} (hx:x < 4096):o5 x=Q 12 x:=by
 unfold o5
 have h0:x&&&15 < 16:=Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
 have h1:(x>>>4)&&&15 < 16:=Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
 have h2:(x>>>8)&&&15 < 16:=Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
 rw [q3 _ h0,q3 _ h1,q3 _ h2]
 have hf4:B 4=15:=by decide
 rw [← hf4,r6,r6,r6]
 have h12:Q 12 x=Q 4 x+Q 8 (x>>>4):=u1 4 8 x
 have h8:Q 8 (x>>>4)=Q 4 (x>>>4)+Q 4 ((x>>>4)>>>4):=u1 4 4 (x>>>4)
 have hsh:(x>>>4)>>>4=x>>>8:=by
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul]
 rw [h12,h8,hsh]
 omega
theorem S9 (n x:Nat) :
  Q (n+1) x=Q n x+(if x.testBit n then 1 else 0):=by
 rw [u1 n 1 x]
 change Q n x+(((x>>>n)&&&1)+0)=_
 rw [Nat.add_zero]
 congr 1
 rw [Nat.and_one_is_mod,Nat.testBit_eq_decide_div_mod_eq,Nat.shiftRight_eq_div_pow]
 have hm:(x/2^n) % 2=0\/(x/2^n) % 2=1:=by omega
 rcases hm with h | h <;> simp [h]
def x0 (x:Nat):Nat :=
 if Nat.blt x 16 then o6 x
 else o6 (x&&&15)+o6 ((x>>>4)&&&15)+o6 ((x>>>8)&&&15)+o6 ((x>>>12)&&&15)
theorem Ii {x:Nat} (hx:x < 65536):x0 x=Q 16 x:=by
 unfold x0
 cases hlt:Nat.blt x 16
 . simp only [Bool.false_eq_true,ite_false]
   have h0:x&&&15 < 16:=Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
   have h1:(x>>>4)&&&15 < 16:=Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
   have h2:(x>>>8)&&&15 < 16:=Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
   have h3:(x>>>12)&&&15 < 16:=Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
   rw [q3 _ h0,q3 _ h1,q3 _ h2,q3 _ h3]
   have hf4:B 4=15:=by decide
   rw [← hf4,r6,r6,r6,r6]
   have h16:Q 16 x=Q 4 x+Q 12 (x>>>4):=u1 4 12 x
   have h12:Q 12 (x>>>4)=Q 4 (x>>>4)+Q 8 ((x>>>4)>>>4):=u1 4 8 (x>>>4)
   have h8:Q 8 (x>>>8)=Q 4 (x>>>8)+Q 4 ((x>>>8)>>>4):=u1 4 4 (x>>>8)
   have hsh1:(x>>>4)>>>4=x>>>8:=by
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul]
   have hsh2:(x>>>8)>>>4=x>>>12:=by
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul]
   rw [h16,h12,hsh1,h8,hsh2]
   omega
 . simp only [ite_true]
   have h16:x < 16:=Nat.blt_eq.mp hlt
   rw [q3 _ h16,K9 (by omega:4<=16) h16]
theorem Q9:∀ n x,(∀ j,n<=j->x.testBit j=false)->x < 2^n
 | 0,x,h=>by
  have hx:x=0:=Nat.eq_of_testBit_eq fun j=>by rw [h j (Nat.zero_le _),Nat.zero_testBit]
  omega
 | n+1,x,h=>by
  have hd:x/2 < 2^n:=Q9 n (x/2) fun j hj=>by
   have:=h (j+1) (by omega)
   simpa [Nat.testBit_succ] using this
  rw [Nat.pow_succ]
  omega
def g7 (v:Nat):List (Nat×Nat)->Option Nat
 | []=>none
 | (w,d)::rest=>if Nat.beq w v then some d else g7 v rest
theorem A3 {v d:Nat} {xs:List (Nat×Nat)}
  (h:g7 v xs=some d):(v,d) ∈ xs:=by
 induction xs with
 | nil=>cases h
 | cons p tl ih =>
  obtain ⟨w,dp⟩:=p
  unfold g7 at h
  cases heq:Nat.beq w v
  . simp only [heq,Bool.false_eq_true,ite_false] at h
    exact List.mem_cons_of_mem _ (ih h)
  . simp only [heq,ite_true,Option.some.injEq] at h
    have hw:w=v:=Nat.beq_eq.mp heq
    subst hw;subst h;exact List.mem_cons_self
def u8 (cm:Nat) (cstock:List Nat) (revAcc:List (Nat×Nat×Nat)) :
  List (Nat×Nat×Nat)->(List (Nat×Nat×Nat)->Bool)->Bool
 | [],k=>k revAcc
 | (w,a,b)::rest,k =>
  A (w&&&cm) fun vw =>
   if Nat.beq vw 0||Nat.beq vw cm||b4 vw cstock then
    u8 cm cstock revAcc rest k
   else
    A (a&&&cm) fun va =>
     A (b&&&cm) fun vb =>
      u8 cm cstock ((vw,va,vb)::revAcc) rest k
theorem Dd {cm:Nat} {cstock:List Nat} {revAcc hist:List (Nat×Nat×Nat)}
  {k:List (Nat×Nat×Nat)->Bool}
  (h:u8 cm cstock revAcc hist k=true) :
  ∃ rev,k rev=true:=by
 induction hist generalizing revAcc with
 | nil=>exact ⟨revAcc,h⟩
 | cons e rest ih =>
  obtain ⟨w,a,b⟩:=e
  unfold u8 at h
  simp only [O] at h
  split at h
  . exact ih h
  . exact ih h
def d6 (deps:List (Nat×Nat)) (m:Nat):Prop :=
 ∀ k d,(k,d) ∈ deps->m.testBit k=true->∀ j,d.testBit j=true->m.testBit j=true
theorem u5 {deps:List (Nat×Nat)}:d6 deps 0:=by
 intro k d _ hk;simp at hk
theorem A1 {deps:List (Nat×Nat)} {m1 m2:Nat}
  (h1:d6 deps m1) (h2:d6 deps m2) :
  d6 deps (m1|||m2):=by
 intro k d hmem hk j hj
 rw [Nat.testBit_or,Bool.or_eq_true] at hk ⊢
 rcases hk with hk1 | hk2
 . exact Or.inl (h1 k d hmem hk1 j hj)
 . exact Or.inr (h2 k d hmem hk2 j hj)
def w9 (cm:Nat) (cstock:List Nat) (idx:Nat) (built:List (Nat×Nat)):Prop :=
 idx<=16 /\
 ∃ deps:List (Nat×Nat),
  (∀ p ∈ deps,p.1 < idx) /\
  (∀ p ∈ built,(∀ j,idx<=j->p.2.testBit j=false)/\d6 deps p.2) /\
  ∀ m,d6 deps m ->
   ∃ r:List Nat,
    d7 cm cstock r /\
    r.length<=Q idx m /\
    ∀ w d,(w,d) ∈ built->(∀ j,d.testBit j=true->m.testBit j=true)->w ∈ r
theorem Hn (cm:Nat) (cstock:List Nat):w9 cm cstock 0 []:=by
 refine ⟨Nat.zero_le _,[],(fun _ h=>by cases h),(fun _ h=>by cases h),?_⟩
 intro m _
 exact ⟨[],trivial,Nat.zero_le _,(fun _ _ h=>by cases h)⟩
theorem W6 {cm:Nat} {cstock:List Nat} {idx:Nat} {built:List (Nat×Nat)}
  {vw va vb da db:Nat}
  (hOk:w9 cm cstock idx built) (hIdx:idx < 16)
  (hDaHi:∀ j,idx<=j->da.testBit j=false)
  (hDbHi:∀ j,idx<=j->db.testBit j=false)
  (hDaA:(K cm cstock va/\da=0)\/(va,da) ∈ built)
  (hDbA:(vw=cm^^^va/\db=0) \/
      ((vw=(va&&&vb)\/vw=(va|||vb))/\((K cm cstock vb/\db=0)\/(vb,db) ∈ built))) :
  w9 cm cstock (idx+1) ((vw,da|||db|||(1<<<idx))::built):=by
 obtain ⟨_,deps,hDepsLt,hBuilt,hRep⟩:=hOk
 let dNew:=da|||db|||(1<<<idx)
 let deps':=(idx,dNew)::deps
 have hDaCl:d6 deps da:=by
  rcases hDaA with ⟨_,rfl⟩ | hm
  . exact u5
  . exact (hBuilt _ hm).2
 have hDbCl:d6 deps db:=by
  rcases hDbA with ⟨_,rfl⟩ | ⟨_,⟨_,rfl⟩ | hm⟩
  . exact u5
  . exact u5
  . exact (hBuilt _ hm).2
 have hNewHi:∀ j,idx+1<=j->dNew.testBit j=false:=by
  intro j hj
  simp only [dNew,Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow]
  rw [hDaHi j (by omega),hDbHi j (by omega)]
  have hne:idx≠j:=by omega
  simp [hne]
 have hNewCl:d6 deps' dNew:=by
  intro k d hmem hk j hj
  rcases List.mem_cons.mp hmem with hhead | htl
  . cases hhead;exact hj
  . have hkLt:k < idx:=hDepsLt (k,d) htl
    simp only [dNew,Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,
     Bool.or_eq_true] at hk ⊢
    have hne:idx≠k:=by omega
    simp only [hne,decide_false,Bool.false_eq_true,or_false] at hk
    rcases hk with hka | hkb
    . exact Or.inl (Or.inl (hDaCl k d htl hka j hj))
    . exact Or.inl (Or.inr (hDbCl k d htl hkb j hj))
 refine ⟨by omega,deps',?_,?_,?_⟩
 . intro p hp
   rcases List.mem_cons.mp hp with rfl | htl
   . omega
   . have:=hDepsLt p htl;omega
 . intro p hp
   rcases List.mem_cons.mp hp with rfl | htl
   . exact ⟨hNewHi,hNewCl⟩
   . obtain ⟨hHi,hCl⟩:=hBuilt p htl
     refine ⟨fun j hj=>hHi j (by omega),?_⟩
     intro k d hmem hk j hj
     rcases List.mem_cons.mp hmem with hhead | hdtl
     . cases hhead
       rw [hHi idx (Nat.le_refl _)] at hk;cases hk
     . exact hCl k d hdtl hk j hj
 . intro m hmCl'
   have hmCl:d6 deps m:=fun k d htl=>hmCl' k d (List.mem_cons_of_mem _ htl)
   obtain ⟨r,hrBuilt,hrLen,hrMem⟩:=hRep m hmCl
   cases hbit:m.testBit idx
   . refine ⟨r,hrBuilt,?_,?_⟩
     . rw [S9,hbit];exact hrLen
     . intro w d hmem hsub
       rcases List.mem_cons.mp hmem with hhead | htl
       . cases hhead
         have hdBit:dNew.testBit idx=true:=by
          simp only [dNew,Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,decide_true,Bool.or_true]
         have:=hsub idx hdBit
         rw [hbit] at this;cases this
       . exact hrMem w d htl hsub
   . have hNewSub:∀ j,dNew.testBit j=true->m.testBit j=true :=
      hmCl' idx dNew List.mem_cons_self hbit
     have hVaAv:K cm (r++cstock) va:=by
      rcases hDaA with ⟨hav,_⟩ | hmem
      . exact g5 (fun u hu=>Or.inr (Or.inr (List.mem_append_right _ hu))) hav
      . have hsub:∀ j,da.testBit j=true->m.testBit j=true:=fun j hj =>
         hNewSub j (by simp only [dNew,Nat.testBit_or,hj,Bool.true_or,Bool.or_true])
        exact Or.inr (Or.inr (List.mem_append_left _ (hrMem va da hmem hsub)))
     have hGate:j3 cm (r++cstock) vw:=by
      rcases hDbA with ⟨hNot,_⟩ | ⟨hBin,hDbCase⟩
      . exact Or.inl ⟨va,hVaAv,hNot⟩
      . have hVbAv:K cm (r++cstock) vb:=by
         rcases hDbCase with ⟨hav,_⟩ | hmem
         . exact g5 (fun u hu=>Or.inr (Or.inr (List.mem_append_right _ hu))) hav
         . have hsub:∀ j,db.testBit j=true->m.testBit j=true:=fun j hj =>
            hNewSub j (by simp only [dNew,Nat.testBit_or,hj,Bool.true_or,Bool.or_true])
           exact Or.inr (Or.inr (List.mem_append_left _ (hrMem vb db hmem hsub)))
        exact Or.inr ⟨va,vb,hVaAv,hVbAv,hBin⟩
     have hOne:d7 cm (r++cstock) [vw]:=⟨hGate,trivial⟩
     refine ⟨r++[vw],G7 hrBuilt hOne,?_,?_⟩
     . rw [List.length_append,List.length_singleton,S9,hbit];exact Nat.add_le_add_right hrLen 1
     . intro w d hmem hsub
       rcases List.mem_cons.mp hmem with hhead | htl
       . cases hhead;exact List.mem_append_right _ List.mem_cons_self
       . exact List.mem_append_left _ (hrMem w d htl hsub)
def k8 (cm:Nat) (cstock:List Nat) (idx:Nat) (built:List (Nat×Nat)) :
  List (Nat×Nat×Nat)->(List (Nat×Nat)->Bool)->Bool
 | [],k=>k built
 | (vw,va,vb)::rest,k =>
  match g7 vw built with
  | some _=>k8 cm cstock idx built rest k
  | none =>
   let daOpt:Option Nat :=
    if Nat.beq va 0||Nat.beq va cm||b4 va cstock then some 0
    else g7 va built
   match daOpt with
   | none=>k8 cm cstock idx built rest k
   | some da =>
    if Nat.blt idx 16&&Nat.beq vw (cm^^^va) then
     A (da|||(1<<<idx)) fun d =>
      k8 cm cstock (idx+1) ((vw,d)::built) rest k
    else
     let dbOpt:Option Nat :=
      if Nat.beq vb 0||Nat.beq vb cm||b4 vb cstock then some 0
      else g7 vb built
     match dbOpt with
     | none=>k8 cm cstock idx built rest k
     | some db =>
      if Nat.blt idx 16&&(Nat.beq vw (va&&&vb)||Nat.beq vw (va|||vb)) then
       A (da|||db|||(1<<<idx)) fun d =>
        k8 cm cstock (idx+1) ((vw,d)::built) rest k
      else k8 cm cstock idx built rest k
theorem Eg {cm:Nat} {cstock:List Nat} {idx:Nat} {built:List (Nat×Nat)}
  {revPhist:List (Nat×Nat×Nat)} {k:List (Nat×Nat)->Bool}
  (hOk:w9 cm cstock idx built)
  (hRun:k8 cm cstock idx built revPhist k=true) :
  ∃ idx' built',w9 cm cstock idx' built'/\k built'=true:=by
 induction revPhist generalizing idx built with
 | nil=>exact ⟨idx,built,hOk,hRun⟩
 | cons entry rest ih =>
  obtain ⟨vw,va,vb⟩:=entry
  unfold k8 at hRun
  cases hvw:g7 vw built
  . simp only [hvw] at hRun
    have hAvEq:∀ v,(Nat.beq v 0||Nat.beq v cm||b4 v cstock)=d4 cm cstock v:=by
     intro v;simp [d4,t9,f3,Bool.or_assoc]
    have hDaCase:∀ da,(if Nat.beq va 0||Nat.beq va cm||b4 va cstock then some 0 else g7 va built)=some da ->
      (∀ j,idx<=j->da.testBit j=false)/\((K cm cstock va/\da=0)\/(va,da) ∈ built):=by
     intro da hda
     cases hav:(Nat.beq va 0||Nat.beq va cm||b4 va cstock)
     . simp only [hav,Bool.false_eq_true,ite_false] at hda
       have hm:=A3 hda
       obtain ⟨_,_,_,hB,_⟩:=hOk
       exact ⟨(hB _ hm).1,Or.inr hm⟩
     . simp only [hav,ite_true,Option.some.injEq] at hda
       subst hda
       exact ⟨fun _ _=>Nat.zero_testBit _,Or.inl ⟨k3.mp ((hAvEq va).symm.trans hav),rfl⟩⟩
    cases hda:(if Nat.beq va 0||Nat.beq va cm||b4 va cstock then some 0 else g7 va built)
    . simp only [hda] at hRun;exact ih hOk hRun
    . rename_i da
      simp only [hda] at hRun
      obtain ⟨hDaHi,hDaA⟩:=hDaCase da hda
      cases hnot:(Nat.blt idx 16&&Nat.beq vw (cm^^^va))
      . simp only [hnot,Bool.false_eq_true,ite_false] at hRun
        have hDbCase:∀ db,(if Nat.beq vb 0||Nat.beq vb cm||b4 vb cstock then some 0 else g7 vb built)=some db ->
          (∀ j,idx<=j->db.testBit j=false)/\((K cm cstock vb/\db=0)\/(vb,db) ∈ built):=by
         intro db hdb
         cases hav:(Nat.beq vb 0||Nat.beq vb cm||b4 vb cstock)
         . simp only [hav,Bool.false_eq_true,ite_false] at hdb
           have hm:=A3 hdb
           obtain ⟨_,_,_,hB,_⟩:=hOk
           exact ⟨(hB _ hm).1,Or.inr hm⟩
         . simp only [hav,ite_true,Option.some.injEq] at hdb
           subst hdb
           exact ⟨fun _ _=>Nat.zero_testBit _,Or.inl ⟨k3.mp ((hAvEq vb).symm.trans hav),rfl⟩⟩
        cases hdb:(if Nat.beq vb 0||Nat.beq vb cm||b4 vb cstock then some 0 else g7 vb built)
        . simp only [hdb] at hRun;exact ih hOk hRun
        . rename_i db
          simp only [hdb] at hRun
          obtain ⟨hDbHi,hDbA⟩:=hDbCase db hdb
          cases hbin:(Nat.blt idx 16&&(Nat.beq vw (va&&&vb)||Nat.beq vw (va|||vb)))
          . simp only [hbin,Bool.false_eq_true,ite_false] at hRun;exact ih hOk hRun
          . simp only [hbin,ite_true,O] at hRun
            have ⟨hLtB,hEqB⟩:=(Bool.and_eq_true _ _).mp hbin
            have hEqOr:vw=(va&&&vb)\/vw=(va|||vb):=by
             rcases (Bool.or_eq_true _ _).mp hEqB with h1 | h2
             . exact Or.inl (Nat.beq_eq.mp h1)
             . exact Or.inr (Nat.beq_eq.mp h2)
            exact ih (W6 hOk (Nat.blt_eq.mp hLtB) hDaHi hDbHi hDaA (Or.inr ⟨hEqOr,hDbA⟩)) hRun
      . simp only [hnot,ite_true,O] at hRun
        have ⟨hLtB,hEqB⟩:=(Bool.and_eq_true _ _).mp hnot
        have hStep:=W6 (vb:=0) (db:=0) hOk (Nat.blt_eq.mp hLtB) hDaHi (fun _ _=>Nat.zero_testBit _)
         hDaA (Or.inl ⟨Nat.beq_eq.mp hEqB,rfl⟩)
        have hor0:da|||0|||(1<<<idx)=da|||(1<<<idx):=by
         apply Nat.eq_of_testBit_eq;intro j;simp [Nat.testBit_or]
        rw [hor0] at hStep
        exact ih hStep hRun
  . simp only [hvw] at hRun;exact ih hOk hRun
def t3 (cm:Nat) (cstock:List Nat) (built:List (Nat×Nat)) :
  Nat->Nat->Nat->Nat->List (Nat×Nat)->List Nat ->
  (Nat->Nat->Nat->List (Nat×Nat)->Bool)->Bool
 | _,fc,fmask,nsm,ns,[],cont=>cont fc fmask nsm ns
 | j,fc,fmask,nsm,ns,w::rest,cont =>
  A (w&&&cm) fun v =>
   if Nat.beq v 0||Nat.beq v cm then
    A (fc+1) fun fc' =>
     A (fmask|||(1<<<j)) fun fm' =>
      t3 cm cstock built (j+1) fc' fm' nsm ns rest cont
   else if b4 v cstock then
    t3 cm cstock built (j+1) fc fmask nsm ns rest cont
   else
    match g7 v built with
    | none=>false
    | some d =>
     A (nsm|||(1<<<j)) fun nsm' =>
      t3 cm cstock built (j+1) fc fmask nsm' ((j,d)::ns) rest cont
def B5 (ws:List Nat) (history:List (Nat×Nat×Nat)) (cuts:List a2)
  (k:List c9->Bool):Bool :=
 (List.rec (motive:=fun _=>(List c9->Bool)->Bool)
  (fun c=>c [])
  (fun bound _ next c =>
   let (cm,cstock0,b9,_goal):=bound
   r8 cstock0 fun cstock =>
    u8 cm cstock [] history fun revPhist =>
     k8 cm cstock 0 [] revPhist fun built =>
      t3 cm cstock built 0 0 0 0 [] ws fun fc fmask nsm ns =>
       next fun tl=>c ((cm,cstock,b9,fc,fmask,nsm,ns,built)::tl))
  cuts) k
def j1 (mask target:Nat) (ws:List Nat) (pc:c9):Prop :=
 let (cm,cstock,b9,pfc,pfmask,nsm,pns,built):=pc
 M cm cstock (target&&&cm) b9 /\
 mask&&&cm=cm /\
 (target&&&cm)≠0/\(target&&&cm)≠cm /\
 pfc=V cm ws /\
 (∀ j,j < ws.length->pfmask.testBit j=Y cm (ws.getD j 0)) /\
 (∃ idx,w9 cm cstock idx built) /\
 (∀ j,j < ws.length->d4 cm cstock (ws.getD j 0&&&cm)=false ->
  nsm.testBit j=true/\∃ d,(j,d) ∈ pns/\(ws.getD j 0&&&cm,d) ∈ built) /\
 (∀ p ∈ pns,∃ v,(v,p.2) ∈ built) /\
 (∀ j d1 d2,(j,d1) ∈ pns->(j,d2) ∈ pns->d1=d2)
theorem Do {cm:Nat} {cstock all rest:List Nat} {built:List (Nat×Nat)}
  {j fc fmask nsm:Nat} {ns:List (Nat×Nat)}
  {cont:Nat->Nat->Nat->List (Nat×Nat)->Bool}
  (hDrop:all.drop j=rest)
  (hFc:fc+V cm rest=V cm all)
  (hFmLt:∀ i,i < j->fmask.testBit i=Y cm (all.getD i 0))
  (hFmGe:∀ i,j<=i->fmask.testBit i=false)
  (hNs:∀ i,i < j->d4 cm cstock (all.getD i 0&&&cm)=false ->
   nsm.testBit i=true/\∃ d,(i,d) ∈ ns/\(all.getD i 0&&&cm,d) ∈ built)
  (hNsB:∀ p ∈ ns,p.1 < j/\∃ v,(v,p.2) ∈ built)
  (hNsUniq:∀ i d1 d2,(i,d1) ∈ ns->(i,d2) ∈ ns->d1=d2)
  (hRun:t3 cm cstock built j fc fmask nsm ns rest cont=true) :
  ∃ fc' fmask' nsm' ns',
   fc'=V cm all /\
   (∀ i,i < all.length->fmask'.testBit i=Y cm (all.getD i 0)) /\
   (∀ i,i < all.length->d4 cm cstock (all.getD i 0&&&cm)=false ->
    nsm'.testBit i=true/\∃ d,(i,d) ∈ ns'/\(all.getD i 0&&&cm,d) ∈ built) /\
   (∀ p ∈ ns',∃ v,(v,p.2) ∈ built) /\
   (∀ i d1 d2,(i,d1) ∈ ns'->(i,d2) ∈ ns'->d1=d2) /\
   cont fc' fmask' nsm' ns'=true:=by
 induction rest generalizing j fc fmask nsm ns with
 | nil =>
  have hjGe:all.length<=j:=List.drop_eq_nil_iff.mp hDrop
  exact ⟨fc,fmask,nsm,ns,by simpa [V] using hFc,
   fun i hi=>hFmLt i (by omega),fun i hi=>hNs i (by omega),
   fun p hp=>(hNsB p hp).2,hNsUniq,hRun⟩
 | cons w tail ih =>
  have hjLt:j < all.length:=by
   by_contra hge
   have:all.drop j=[]:=List.drop_eq_nil_of_le (Nat.le_of_not_lt hge)
   rw [this] at hDrop;cases hDrop
  have hwEq:all.getD j 0=w:=by
   have hcons:=List.drop_eq_getElem_cons hjLt
   rw [hDrop] at hcons
   have:=(List.cons.inj hcons).1
   simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hjLt] using this.symm
  have hDrop':all.drop (j+1)=tail:=by
   have hcons:=List.drop_eq_getElem_cons hjLt
   rw [hDrop] at hcons
   exact (List.cons.inj hcons).2.symm
  unfold t3 at hRun
  rw [O] at hRun
  have hFlEq:(Nat.beq (w&&&cm) 0||Nat.beq (w&&&cm) cm)=Y cm w:=by
   simp [Y,f3]
  cases hfl:(Nat.beq (w&&&cm) 0||Nat.beq (w&&&cm) cm)
  . have hmf:Y cm w=false:=hFlEq.symm.trans hfl
    have hFc':fc+V cm tail=V cm all:=by
     have hstep:V cm (w::tail)=V cm tail:=by
      change (if Y cm w then V cm tail+1 else V cm tail)=_
      simp [hmf]
     omega
    have hFmLt':∀ i,i < j+1->fmask.testBit i=Y cm (all.getD i 0):=by
     intro i hi
     by_cases heq:i=j
     . subst heq;rw [hFmGe i (Nat.le_refl _),hwEq,hmf]
     . exact hFmLt i (by omega)
    have hFmGe':∀ i,j+1<=i->fmask.testBit i=false:=fun i hi=>hFmGe i (by omega)
    simp only [hfl,Bool.false_eq_true,ite_false] at hRun
    cases hmem:b4 (w&&&cm) cstock
    . simp only [hmem,Bool.false_eq_true,ite_false] at hRun
      cases hlu:g7 (w&&&cm) built
      . simp only [hlu] at hRun;cases hRun
      . rename_i d
        simp only [hlu,O] at hRun
        have hInB:(w&&&cm,d) ∈ built:=A3 hlu
        apply ih hDrop' hFc' hFmLt' hFmGe' _ _ _ hRun
        . intro i hi hav
          by_cases heq:i=j
          . subst heq
            refine ⟨by rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow];simp,
             d,List.mem_cons_self,by rwa [hwEq]⟩
          . obtain ⟨hb,d',hm1,hm2⟩:=hNs i (by omega) hav
            exact ⟨by rw [Nat.testBit_or,hb];rfl,d',List.mem_cons_of_mem _ hm1,hm2⟩
        . intro p hp
          rcases List.mem_cons.mp hp with rfl | htl
          . exact ⟨by omega,w&&&cm,hInB⟩
          . have ⟨h1,h2⟩:=hNsB p htl;exact ⟨by omega,h2⟩
        . intro i d1 d2 h1 h2
          rcases List.mem_cons.mp h1 with h1e | h1t <;> rcases List.mem_cons.mp h2 with h2e | h2t
          . cases h1e;cases h2e;rfl
          . cases h1e;have:=(hNsB _ h2t).1;omega
          . cases h2e;have:=(hNsB _ h1t).1;omega
          . exact hNsUniq i d1 d2 h1t h2t
    . simp only [hmem,ite_true] at hRun
      apply ih hDrop' hFc' hFmLt' hFmGe' _ (fun p hp=>⟨by have:=(hNsB p hp).1;omega,(hNsB p hp).2⟩) hNsUniq hRun
      intro i hi hav
      by_cases heq:i=j
      . subst heq
        rw [hwEq] at hav
        have:d4 cm cstock (w&&&cm)=true:=by
         unfold d4;rw [← t9,hmem];simp
        rw [this] at hav;cases hav
      . exact hNs i (by omega) hav
  . have hmf:Y cm w=true:=hFlEq.symm.trans hfl
    simp only [hfl,ite_true,O] at hRun
    have hFc':(fc+1)+V cm tail=V cm all:=by
     have hstep:V cm (w::tail)=V cm tail+1:=by
      change (if Y cm w then V cm tail+1 else V cm tail)=_
      simp [hmf]
     omega
    have hFmLt':∀ i,i < j+1->(fmask|||(1<<<j)).testBit i=Y cm (all.getD i 0):=by
     intro i hi
     rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow]
     by_cases heq:i=j
     . subst heq;rw [hwEq,hmf];simp
     . have hne:j≠i:=fun h=>heq h.symm
       simp [hne,hFmLt i (by omega)]
    have hFmGe':∀ i,j+1<=i->(fmask|||(1<<<j)).testBit i=false:=by
     intro i hi
     rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow]
     have hne:j≠i:=by omega
     simp [hne,hFmGe i (by omega)]
    have hNs':∀ i,i < j+1->d4 cm cstock (all.getD i 0&&&cm)=false ->
      nsm.testBit i=true/\∃ d,(i,d) ∈ ns/\(all.getD i 0&&&cm,d) ∈ built:=by
     intro i hi hav
     by_cases heq:i=j
     . subst heq
       rw [hwEq] at hav
       have:d4 cm cstock (w&&&cm)=true:=by
        rw [k3]
        have h01:w&&&cm=0\/w&&&cm=cm:=by
         have h':=(Bool.or_eq_true _ _).mp hfl
         exact h'.imp Nat.beq_eq.mp Nat.beq_eq.mp
        rcases h01 with h0 | h1
        . exact Or.inl h0
        . exact Or.inr (Or.inl h1)
       rw [this] at hav;cases hav
     . exact hNs i (by omega) hav
    exact ih hDrop' hFc' hFmLt' hFmGe' hNs'
     (fun p hp=>⟨by have:=(hNsB p hp).1;omega,(hNsB p hp).2⟩) hNsUniq hRun
theorem Dl {mask target:Nat} {ws:List Nat} {history:List (Nat×Nat×Nat)}
  {cuts:List a2} {k:List c9->Bool}
  (hKnown:j5 cuts)
  (hValid:∀ c ∈ cuts,mask&&&c.1=c.1/\target&&&c.1=c.2.2.2 /\
   c.2.2.2≠0/\c.2.2.2≠c.1)
  (hRun:B5 ws history cuts k=true) :
  ∃ pcs,(∀ pc ∈ pcs,j1 mask target ws pc)/\k pcs=true:=by
 induction cuts generalizing k with
 | nil=>exact ⟨[],(fun _ h=>by cases h),hRun⟩
 | cons b bs ih =>
  obtain ⟨cm,cstock,b9,goal⟩:=b
  have hKnB:M cm cstock goal b9:=hKnown _ List.mem_cons_self
  have hValB:=hValid _ List.mem_cons_self
  dsimp only at hValB
  have hKnBs:j5 bs:=fun c hc=>hKnown c (List.mem_cons_of_mem _ hc)
  have hValBs:∀ c ∈ bs,mask&&&c.1=c.1/\target&&&c.1=c.2.2.2 /\
    c.2.2.2≠0/\c.2.2.2≠c.1:=fun c hc=>hValid c (List.mem_cons_of_mem _ hc)
  change r8 cstock (fun cs =>
   u8 cm cs [] history fun revPhist =>
    k8 cm cs 0 [] revPhist fun built =>
     t3 cm cs built 0 0 0 0 [] ws fun fc fmask nsm ns =>
      B5 ws history bs fun tl =>
       k ((cm,cs,b9,fc,fmask,nsm,ns,built)::tl))=true at hRun
  rw [A4] at hRun
  obtain ⟨revPhist,hBuild⟩:=Dd hRun
  obtain ⟨idx',built,hDepOk,hProj⟩:=Eg (Hn cm cstock) hBuild
  obtain ⟨fc,fmask,nsm,ns,hfc,hfm,hns,hnsB,hnsU,hRest⟩:=Do (all:=ws) (j:=0)
   (by simp) (by simp) (fun _ h=>by omega) (fun _ _=>by simp)
   (fun _ h=>by omega) (fun _ h=>by cases h) (fun _ _ _ h=>by cases h) hProj
  obtain ⟨tl,htlValid,hk⟩:=ih hKnBs hValBs hRest
  refine ⟨(cm,cstock,b9,fc,fmask,nsm,ns,built)::tl,?_,hk⟩
  intro pc hpc
  rcases List.mem_cons.mp hpc with rfl | hmem
  . refine ⟨?_,hValB.1,?_,?_,hfc,hfm,⟨idx',hDepOk⟩,hns,hnsB,hnsU⟩
    . rw [hValB.2.1];exact hKnB
    . rw [hValB.2.1];exact hValB.2.2.1
    . rw [hValB.2.1];exact hValB.2.2.2
  . exact htlValid pc hmem
def p7 (a b:Nat) (kl kr:Bool):List (Nat×Nat)->Nat->Nat
 | [],acc=>acc
 | (j,d)::rest,acc =>
  if (!kl&&Nat.beq j a)||(!kr&&Nat.beq j b) then p7 a b kl kr rest acc
  else p7 a b kl kr rest (acc|||d)
theorem Dz {a b:Nat} {kl kr:Bool} {pns:List (Nat×Nat)} {idx:Nat}
  {deps:List (Nat×Nat)} {acc:Nat}
  (hAccHi:∀ j,idx<=j->acc.testBit j=false)
  (hAccCl:d6 deps acc)
  (hPns:∀ p ∈ pns,(∀ j,idx<=j->p.2.testBit j=false)/\d6 deps p.2) :
  let m:=p7 a b kl kr pns acc
  (∀ j,idx<=j->m.testBit j=false) /\
  d6 deps m /\
  (∀ j,acc.testBit j=true->m.testBit j=true) /\
  (∀ p ∈ pns,(kl=true\/p.1≠a)->(kr=true\/p.1≠b) ->
   ∀ j,p.2.testBit j=true->m.testBit j=true):=by
 induction pns generalizing acc with
 | nil=>exact ⟨hAccHi,hAccCl,fun _ h=>h,fun _ h=>by cases h⟩
 | cons p tl ih =>
  obtain ⟨pj,pd⟩:=p
  have ⟨hpHi,hpCl⟩:=hPns (pj,pd) List.mem_cons_self
  have hTl:∀ q ∈ tl,(∀ j,idx<=j->q.2.testBit j=false)/\d6 deps q.2 :=
   fun q hq=>hPns q (List.mem_cons_of_mem _ hq)
  unfold p7
  cases hskip:((!kl&&Nat.beq pj a)||(!kr&&Nat.beq pj b))
  . simp only [hskip,Bool.false_eq_true,ite_false]
    have hOrHi:∀ j,idx<=j->(acc|||pd).testBit j=false:=fun j hj=>by
     rw [Nat.testBit_or,hAccHi j hj,hpHi j hj];rfl
    have hOrCl:d6 deps (acc|||pd):=A1 hAccCl hpCl
    obtain ⟨h1,h2,h3,h4⟩:=ih hOrHi hOrCl hTl
    refine ⟨h1,h2,fun j hj=>h3 j (by simp [Nat.testBit_or,hj]),?_⟩
    intro q hq hka hkb j hj
    rcases List.mem_cons.mp hq with rfl | hqtl
    . exact h3 j (by simp [Nat.testBit_or,hj])
    . exact h4 q hqtl hka hkb j hj
  . simp only [hskip,ite_true]
    obtain ⟨h1,h2,h3,h4⟩:=ih hAccHi hAccCl hTl
    refine ⟨h1,h2,h3,?_⟩
    intro q hq hka hkb j hj
    rcases List.mem_cons.mp hq with rfl | hqtl
    . simp only [Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq] at hskip
      rcases hskip with ⟨hkl,hja⟩ | ⟨hkr,hjb⟩
      . rcases hka with h | h <;> simp_all
      . rcases hkb with h | h <;> simp_all
    . exact h4 q hqtl hka hkb j hj
def j8 (idx:Nat):List (Nat×Nat)->Nat
 | []=>0
 | (j,d)::rest=>if Nat.beq j idx then d else j8 idx rest
theorem S1 {i:Nat} {pns:List (Nat×Nat)} :
  j8 i pns=0\/(i,j8 i pns) ∈ pns:=by
 induction pns with
 | nil=>exact Or.inl rfl
 | cons p tl ih =>
  obtain ⟨j,d⟩:=p
  unfold j8
  cases heq:Nat.beq j i
  . simp only [heq,Bool.false_eq_true,ite_false]
    exact ih.imp id (List.mem_cons_of_mem _)
  . simp only [heq,ite_true]
    have hji:j=i:=Nat.beq_eq.mp heq
    subst hji;exact Or.inr List.mem_cons_self
theorem Dx {i d:Nat} {pns:List (Nat×Nat)}
  (hUniq:∀ k d1 d2,(k,d1) ∈ pns->(k,d2) ∈ pns->d1=d2)
  (hMem:(i,d) ∈ pns):j8 i pns=d:=by
 induction pns with
 | nil=>cases hMem
 | cons p tl ih =>
  obtain ⟨j,dp⟩:=p
  unfold j8
  cases heq:Nat.beq j i
  . simp only [heq,Bool.false_eq_true,ite_false]
    rcases List.mem_cons.mp hMem with hhd | htl
    . cases hhd;simp at heq
    . exact ih (fun k d1 d2 h1 h2=>hUniq k d1 d2 (List.mem_cons_of_mem _ h1) (List.mem_cons_of_mem _ h2)) htl
  . simp only [heq,ite_true]
    have hji:j=i:=Nat.beq_eq.mp heq
    subst hji
    exact hUniq j dp d List.mem_cons_self hMem
theorem Cn {mask cm op x y:Nat} (hSub:mask&&&cm=cm) (hOp:op<=2) :
  (op=2/\(I mask op x y&&&cm)=cm^^^(x&&&cm)) \/
  (op=0/\(I mask op x y&&&cm)=(x&&&cm)&&&(y&&&cm)) \/
  (op=1/\(I mask op x y&&&cm)=(x&&&cm)|||(y&&&cm)):=by
 rcases (show op=0\/op=1\/op=2 by omega) with rfl | rfl | rfl
 . right;left;refine ⟨rfl,?_⟩
   apply Nat.eq_of_testBit_eq;intro i
   simp only [I,Nat.beq_refl,ite_true,Nat.testBit_and]
   cases x.testBit i <;> cases y.testBit i <;> cases cm.testBit i <;> rfl
 . right;right;refine ⟨rfl,?_⟩
   apply Nat.eq_of_testBit_eq;intro i
   simp only [I,show Nat.beq 1 0=false by rfl,Nat.beq_refl,Bool.false_eq_true,
    ite_false,ite_true,Nat.testBit_and,Nat.testBit_or]
   cases x.testBit i <;> cases y.testBit i <;> cases cm.testBit i <;> rfl
 . left;refine ⟨rfl,?_⟩
   apply Nat.eq_of_testBit_eq;intro i
   have hmc:(mask&&&cm).testBit i=cm.testBit i:=congrArg (fun z=>z.testBit i) hSub
   rw [Nat.testBit_and] at hmc
   simp only [I,show Nat.beq 2 0=false by rfl,show Nat.beq 2 1=false by rfl,
    Bool.false_eq_true,ite_false,Nat.testBit_and,Nat.testBit_xor]
   cases hm:mask.testBit i <;> cases hx:x.testBit i <;> cases hc:cm.testBit i <;> simp_all
def x2 (cfuel a b:Nat) (kl kr:Bool) (out:Nat)
  (pc:c9):Bool :=
 let (cm,cstock,b9,pfc,pfmask,nsm,pns,built):=pc
 A (out&&&cm) fun ov =>
  k5 (Nat.beq ov 0||Nat.beq ov cm) fun outFlat =>
   let dropA:=if !kl&&pfmask.testBit a then 1 else 0
   let dropB:=if !kr&&pfmask.testBit b then 1 else 0
   let childFc:=pfc+(if outFlat then 1 else 0) - dropA - dropB
   A (cfuel - childFc) fun remaining =>
    if Nat.blt remaining b9 then
     k5 (outFlat||b4 ov cstock) fun outInStock =>
      if Nat.beq nsm 0 then
       if outInStock then true
       else Nat.blt (1+remaining) b9
      else
       A (p7 a b kl kr pns 0) fun mRest =>
        if outInStock then
         Nat.blt (x0 mRest+remaining) b9
        else
         match g7 ov built with
         | some dOv=>Nat.blt (x0 (mRest|||dOv)+remaining) b9
         | none =>
          let da:=j8 a pns
          let db:=j8 b pns
          Nat.blt (x0 (mRest|||da|||db)+1+remaining) b9
    else false
theorem E3 {mask target cfuel a b op:Nat} {kl kr:Bool}
  {out x y:Nat} {ws:List Nat} {history:List (Nat×Nat×Nat)}
  {pc:c9}
  (hNd:ws.Nodup) (ha:a < ws.length) (hb:b < ws.length)
  (hDistinct:(a=b/\kr=true)\/a < b)
  (hOp:op<=2)
  (hOutEqW:out=I mask op (ws.getD a 0) (ws.getD b 0))
  (hValid:j1 mask target ws pc)
  (hViable:g8 mask target (cfuel,out::k6 ws a b kl kr,(out,x,y)::history)) :
  x2 cfuel a b kl kr out pc=false:=by
 obtain ⟨cm,cstock,b9,pfc,pfmask,nsm,pns,built⟩:=pc
 obtain ⟨hKnown,hSub,hNz,hNf,hPfc,hPfmask,⟨idx,hDepOk⟩,hPns,hPnsB,hPnsU⟩:=hValid
 let rest:=k6 ws a b kl kr
 let cws:=out::rest
 obtain ⟨cNd,k,t,hkFuel,hLive⟩:=hViable
 change k<=cfuel at hkFuel
 change LiveWord mask target k t cws.toFinset at hLive
 apply Bool.eq_false_iff.mpr
 intro hc
 unfold x2 at hc
 simp only [O,x9] at hc
 have hChildFc:pfc+(if (Nat.beq (out&&&cm) 0||Nat.beq (out&&&cm) cm) then 1 else 0) -
   (if !kl&&pfmask.testBit a then 1 else 0) - (if !kr&&pfmask.testBit b then 1 else 0) =
   V cm cws:=by
  have hFlOut:(Nat.beq (out&&&cm) 0||Nat.beq (out&&&cm) cm)=Y cm out:=by
   simp [Y,f3]
  have hCwsFc:V cm cws=V cm rest+(if Y cm out then 1 else 0):=by
   change (if Y cm out then V cm rest+1 else V cm rest)=_
   cases Y cm out <;> simp
  rw [hFlOut,hCwsFc,hPfc,hPfmask a ha,hPfmask b hb]
  have hRestFc:V cm rest+(if !kl&&Y cm (ws.getD a 0) then 1 else 0) +
    (if !kr&&Y cm (ws.getD b 0) then 1 else 0)=V cm ws:=by
   unfold rest k6
   rcases hDistinct with ⟨rfl,rfl⟩ | hab
   . cases kl
     . simp only [Bool.false_eq_true,ite_false,ite_true,Bool.not_false,Bool.not_true,
        Bool.true_and,Bool.false_and,Nat.add_zero]
       exact x3 ha
     . simp
   . cases kl <;> cases kr
     . simp only [Bool.false_eq_true,ite_false,Bool.not_false,Bool.true_and]
       have ha':a < (c8 b ws).length:=by have:=o7 hb;omega
       have h1:=x3 (cm:=cm) ha'
       rw [E8 hab] at h1
       have h2:=x3 (cm:=cm) hb
       omega
     . simp only [Bool.false_eq_true,ite_false,ite_true,Bool.not_false,Bool.not_true,
        Bool.true_and,Bool.false_and,Nat.add_zero]
       exact x3 ha
     . simp only [Bool.false_eq_true,ite_false,ite_true,Bool.not_false,Bool.not_true,
        Bool.true_and,Bool.false_and,Nat.add_zero]
       exact x3 hb
     . simp
  omega
 rw [hChildFc] at hc
 split at hc <;> try contradiction
 rename_i hRemLt
 have hPn:¬b0 cm target:=fun h=>h.elim hNz hNf
 obtain ⟨n,hn,hBuild⟩:=H0 hLive cm hSub hPn
 rw [← U3 cm cNd] at hn
 change n+V cm cws<=k at hn
 have hOutEq:(Nat.beq (out&&&cm) 0||Nat.beq (out&&&cm) cm||b4 (out&&&cm) cstock) =
   d4 cm cstock (out&&&cm):=by
  simp [d4,t9,f3,Bool.or_assoc]
 have hRestMem:∀ w ∈ rest,∃ j,j < ws.length/\ws.getD j 0=w/\(kl=true\/j≠a)/\(kr=true\/j≠b):=by
  intro w hwRest
  have hRestEq:rest=W kr (ws.getD b 0) (W kl (ws.getD a 0) ws):=by
   unfold rest k6
   rcases hDistinct with ⟨rfl,rfl⟩ | hab
   . cases kl <;> simp [W,j6 hNd ha]
   . cases kl <;> cases kr
     . simp only [Bool.false_eq_true,ite_false,W]
       have ha':a < (c8 b ws).length:=by have:=o7 hb;omega
       rw [j6 (U2 hNd hb) ha',E8 hab,j6 hNd hb]
       exact List.erase_comm (ws.getD b 0) (ws.getD a 0)
     . simp [W,j6 hNd ha]
     . simp [W,j6 hNd hb]
     . simp [W]
  rw [hRestEq] at hwRest
  have hRight:=p5 (p3 hNd kl (ws.getD a 0)) hwRest
  have hLeft:=p5 hNd hRight.1
  obtain ⟨j,hjLt,hjEq⟩:=List.mem_iff_getElem.mp hLeft.1
  have hAt:ws.getD j 0=w:=by
   simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hjLt] using hjEq
  exact ⟨j,hjLt,hAt,
   hLeft.2.imp id (fun hne heq=>hne (heq ▸ hAt).symm),
   hRight.2.imp id (fun hne heq=>hne (heq ▸ hAt).symm)⟩
 have hFinish:∀ r:List Nat,d7 cm cstock r ->
   r.length+(cfuel - V cm cws) < b9 ->
   (∀ w ∈ cws,K cm (r++cstock) (w&&&cm))->False:=by
  intro r hRBuilt hLen hSupCws
  have hSupply:∀ w ∈ e0 cm cws.toFinset,K cm (r++cstock) w:=by
   intro w hw
   simp only [e0,t6,Finset.mem_insert,Finset.mem_image,List.mem_toFinset] at hw
   rcases hw with rfl | rfl | ⟨v,hv,rfl⟩
   . exact Or.inl rfl
   . exact Or.inr (Or.inl rfl)
   . exact hSupCws v hv
  obtain ⟨ys,hy,hBuilt,hAvail⟩:=F0 hBuild hSupply
  have hBoth:=G7 hRBuilt hBuilt
  have hHit:K cm ((r++ys)++cstock) (target&&&cm) :=
   g5 (fun v hv=>Or.inr (Or.inr (by
    simpa [List.mem_append,or_assoc,or_left_comm,or_comm] using hv))) hAvail
  have hEnough:=hKnown (r++ys) hBoth hHit
  simp only [List.length_append] at hEnough
  omega
 have hGateOut:∀ r:List Nat,
   K cm (r++cstock) (ws.getD a 0&&&cm) ->
   K cm (r++cstock) (ws.getD b 0&&&cm) ->
   j3 cm (r++cstock) (out&&&cm):=by
  intro r hA hB
  rw [hOutEqW]
  rcases Cn (x:=ws.getD a 0) (y:=ws.getD b 0) hSub hOp with
   ⟨_,heq⟩ | ⟨_,heq⟩ | ⟨_,heq⟩
  . exact Or.inl ⟨ws.getD a 0&&&cm,hA,heq⟩
  . exact Or.inr ⟨ws.getD a 0&&&cm,ws.getD b 0&&&cm,hA,hB,Or.inl heq⟩
  . exact Or.inr ⟨ws.getD a 0&&&cm,ws.getD b 0&&&cm,hA,hB,Or.inr heq⟩
 cases hnsm:Nat.beq nsm 0
 . simp only [hnsm,Bool.false_eq_true,ite_false] at hc
   obtain ⟨hIdxLe,deps,_,hBuilt,hRep⟩:=hDepOk
   have hPnsSpec:∀ p ∈ pns,(∀ j,idx<=j->p.2.testBit j=false)/\d6 deps p.2:=by
    intro p hp
    obtain ⟨v,hv⟩:=hPnsB p hp
    exact hBuilt (v,p.2) hv
   obtain ⟨hMrHi,hMrCl,_,hMrSub⟩:=Dz (a:=a) (b:=b) (kl:=kl) (kr:=kr)
    (acc:=0) (fun _ _=>Nat.zero_testBit _) u5 hPnsSpec
   have hPopEq:∀ m,(∀ j,idx<=j->m.testBit j=false)->Q idx m<=x0 m:=by
    intro m hmHi
    have hLtIdx:m < 2^idx:=Q9 idx m hmHi
    have hLt16:m < 65536:=Nat.lt_of_lt_of_le hLtIdx (Nat.pow_le_pow_right (by omega) hIdxLe)
    rw [Ii hLt16,K9 hIdxLe hLtIdx]
   have hRestSup:∀ {m:Nat} {r:List Nat},(∀ j,(p7 a b kl kr pns 0).testBit j=true->m.testBit j=true) ->
     (∀ w d,(w,d) ∈ built->(∀ j,d.testBit j=true->m.testBit j=true)->w ∈ r) ->
     ∀ w ∈ rest,K cm (r++cstock) (w&&&cm):=by
    intro m r hMrM hrMem w hwRest
    obtain ⟨j,hjLt,hjAt,hKa,hKb⟩:=hRestMem w hwRest
    cases hav:d4 cm cstock (w&&&cm)
    . obtain ⟨d,hdPns,hdB⟩:=(hPns j hjLt (by rwa [hjAt])).2
      have hSubD:∀ q,d.testBit q=true->m.testBit q=true:=fun q hq =>
       hMrM q (hMrSub (j,d) hdPns hKa hKb q hq)
      have hInR:(w&&&cm) ∈ r:=by
       rw [← hjAt];exact hrMem (ws.getD j 0&&&cm) d hdB hSubD
      exact Or.inr (Or.inr (List.mem_append_left _ hInR))
    . exact g5 (fun u hu=>Or.inr (Or.inr (List.mem_append_right _ hu))) (k3.mp hav)
   cases hois:(Nat.beq (out&&&cm) 0||Nat.beq (out&&&cm) cm||b4 (out&&&cm) cstock)
   . simp only [hois,Bool.false_eq_true,ite_false] at hc
     cases hlu:g7 (out&&&cm) built
     . simp only [hlu] at hc
       have hLt:=Nat.blt_eq.mp hc
       let da:=j8 a pns
       let db:=j8 b pns
       have hDaProps:(∀ j,idx<=j->da.testBit j=false)/\d6 deps da:=by
        rcases S1 (i:=a) (pns:=pns) with hz | hm
        . exact ⟨fun _ _=>by simp only [da,hz];exact Nat.zero_testBit _,by simp only [da,hz];exact u5⟩
        . exact hPnsSpec (a,da) hm
       have hDbProps:(∀ j,idx<=j->db.testBit j=false)/\d6 deps db:=by
        rcases S1 (i:=b) (pns:=pns) with hz | hm
        . exact ⟨fun _ _=>by simp only [db,hz];exact Nat.zero_testBit _,by simp only [db,hz];exact u5⟩
        . exact hPnsSpec (b,db) hm
       let mTot:=p7 a b kl kr pns 0|||da|||db
       have hTotHi:∀ j,idx<=j->mTot.testBit j=false:=fun j hj=>by
        simp only [mTot,Nat.testBit_or,hMrHi j hj,hDaProps.1 j hj,hDbProps.1 j hj];rfl
       have hTotCl:d6 deps mTot :=
        A1 (A1 hMrCl hDaProps.2) hDbProps.2
       obtain ⟨r,hRBuilt,hRLen,hRMem⟩:=hRep mTot hTotCl
       have hWireAv:∀ i (hi:i < ws.length) (d:Nat),d=j8 i pns ->
         (∀ q,d.testBit q=true->mTot.testBit q=true) ->
         K cm (r++cstock) (ws.getD i 0&&&cm):=by
        intro i hi d hdEq hSubD
        cases hav:d4 cm cstock (ws.getD i 0&&&cm)
        . obtain ⟨d',hdPns,hdB⟩:=(hPns i hi hav).2
          have heq:d=d':=hdEq.trans (Dx hPnsU hdPns)
          subst heq
          exact Or.inr (Or.inr (List.mem_append_left _ (hRMem _ d hdB hSubD)))
        . exact g5 (fun u hu=>Or.inr (Or.inr (List.mem_append_right _ hu))) (k3.mp hav)
       have hAvA:=hWireAv a ha da rfl (fun q hq=>by simp only [mTot,Nat.testBit_or,hq,Bool.true_or,Bool.or_true])
       have hAvB:=hWireAv b hb db rfl (fun q hq=>by simp only [mTot,Nat.testBit_or,hq,Bool.true_or,Bool.or_true])
       have hOne:d7 cm (r++cstock) [out&&&cm]:=⟨hGateOut r hAvA hAvB,trivial⟩
       have hPop:=hPopEq mTot hTotHi
       have hLenBnd:(r++[out&&&cm]).length+(cfuel - V cm cws) < b9:=by
        rw [List.length_append,List.length_singleton]
        exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_trans hRLen hPop) 1) _) hLt
       refine hFinish (r++[out&&&cm]) (G7 hRBuilt hOne) hLenBnd ?_
       intro w hw
       rcases List.mem_cons.mp hw with rfl | hwR
       . exact Or.inr (Or.inr (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)))
       . exact g5 (fun u hu=>Or.inr (Or.inr (by
          rcases List.mem_append.mp hu with hr | hc'
          . exact List.mem_append_left _ (List.mem_append_left _ hr)
          . exact List.mem_append_right _ hc')))
          (hRestSup (fun q hq=>by simp only [mTot,Nat.testBit_or,hq,Bool.true_or,Bool.or_true]) hRMem w hwR)
     . rename_i dOv
       simp only [hlu] at hc
       have hLt:=Nat.blt_eq.mp hc
       have hOvB:(out&&&cm,dOv) ∈ built:=A3 hlu
       obtain ⟨hOvHi,hOvCl⟩:=hBuilt _ hOvB
       let mTot:=p7 a b kl kr pns 0|||dOv
       have hTotHi:∀ j,idx<=j->mTot.testBit j=false:=fun j hj=>by
        simp only [mTot,Nat.testBit_or,hMrHi j hj,hOvHi j hj];rfl
       have hTotCl:d6 deps mTot:=A1 hMrCl hOvCl
       obtain ⟨r,hRBuilt,hRLen,hRMem⟩:=hRep mTot hTotCl
       have hPop:=hPopEq mTot hTotHi
       have hLenBnd:r.length+(cfuel - V cm cws) < b9 :=
        Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans hRLen hPop) _) hLt
       refine hFinish r hRBuilt hLenBnd ?_
       intro w hw
       rcases List.mem_cons.mp hw with rfl | hwR
       . exact Or.inr (Or.inr (List.mem_append_left _ (hRMem _ dOv hOvB (fun q hq=>by simp only [mTot,Nat.testBit_or,hq,Bool.true_or,Bool.or_true]))))
       . exact hRestSup (fun q hq=>by simp only [mTot,Nat.testBit_or,hq,Bool.true_or,Bool.or_true]) hRMem w hwR
   . simp only [hois,ite_true] at hc
     have hLt:=Nat.blt_eq.mp hc
     obtain ⟨r,hRBuilt,hRLen,hRMem⟩:=hRep _ hMrCl
     have hPop:=hPopEq _ hMrHi
     have hLenBnd:r.length+(cfuel - V cm cws) < b9 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans hRLen hPop) _) hLt
     refine hFinish r hRBuilt hLenBnd ?_
     intro w hw
     rcases List.mem_cons.mp hw with rfl | hwR
     . exact g5 (fun u hu=>Or.inr (Or.inr (List.mem_append_right _ hu)))
        (k3.mp (hOutEq.symm.trans hois))
     . exact hRestSup (fun _ h=>h) hRMem w hwR
 . simp only [hnsm,ite_true] at hc
   have hNsm0:nsm=0:=Nat.beq_eq.mp hnsm
   have hAllWsAv:∀ j,j < ws.length->K cm cstock (ws.getD j 0&&&cm):=by
    intro j hj
    cases hav:d4 cm cstock (ws.getD j 0&&&cm)
    . have hbit:=(hPns j hj hav).1
      rw [hNsm0,Nat.zero_testBit] at hbit;cases hbit
    . exact k3.mp hav
   cases hois:(Nat.beq (out&&&cm) 0||Nat.beq (out&&&cm) cm||b4 (out&&&cm) cstock)
   . simp only [hois,Bool.false_eq_true,ite_false] at hc
     have hLt:=Nat.blt_eq.mp hc
     have hOne:d7 cm ([]++cstock) [out&&&cm] :=
      ⟨hGateOut [] (by simpa using hAllWsAv a ha) (by simpa using hAllWsAv b hb),trivial⟩
     refine hFinish [out&&&cm] (by simpa using hOne) (by simp only [List.length_singleton];omega) ?_
     intro w hw
     rcases List.mem_cons.mp hw with rfl | hwR
     . exact Or.inr (Or.inr (List.mem_append_left _ List.mem_cons_self))
     . obtain ⟨j,hjLt,hjAt,_,_⟩:=hRestMem w hwR
       rw [← hjAt]
       exact g5 (fun u hu=>Or.inr (Or.inr (List.mem_append_right _ hu))) (hAllWsAv j hjLt)
   . refine hFinish [] trivial (by simp only [List.length_nil,Nat.zero_add];exact Nat.blt_eq.mp hRemLt) ?_
     intro w hw
     rcases List.mem_cons.mp hw with rfl | hwR
     . simpa using k3.mp (hOutEq.symm.trans hois)
     . obtain ⟨j,hjLt,hjAt,_,_⟩:=hRestMem w hwR
       rw [← hjAt];simpa using hAllWsAv j hjLt
def B9 {α:Type}:List α->Nat->Option α
 | [],_=>none
 | a::_,0=>some a
 | _::tl,n+1=>B9 tl n
theorem El {α:Type} {xs:List α} {n:Nat} {a:α}
  (h:B9 xs n=some a):a ∈ xs:=by
 induction xs generalizing n with
 | nil=>cases h
 | cons x tl ih =>
  cases n with
  | zero=>cases h;exact List.mem_cons_self
  | succ n=>exact List.mem_cons_of_mem _ (ih h)
def x6 (cuts:Array a2)
  (entryBits emask:Nat):Nat->Nat->List a2
 | 0,_=>[]
 | k+1,r =>
  let code:=r&&&emask
  if Nat.beq code 0 then []
  else match cuts[code - 1]? with
     | none=>x6 cuts entryBits emask k (r>>>entryBits)
     | some b=>b::x6 cuts entryBits emask k (r>>>entryBits)
def i4 (cuts:Array a2)
  (packed nodeW entryBits maxK i:Nat):List a2 :=
 x6 cuts entryBits (B entryBits) maxK (a6 packed nodeW i)
theorem Cq {cuts:Array a2}
  {entryBits emask maxK r:Nat} {b:a2}
  (hb:b ∈ x6 cuts entryBits emask maxK r) :
  b ∈ cuts.toList:=by
 induction maxK generalizing r with
 | zero=>cases hb
 | succ k ih =>
  unfold x6 at hb
  dsimp only at hb
  split at hb
  . cases hb
  . split at hb
    . exact ih hb
    next b' hget =>
     rcases List.mem_cons.mp hb with rfl | htl
     . exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? hget)
     . exact ih htl
theorem Dc {cuts:Array a2}
  {packed nodeW entryBits maxK i:Nat} {b:a2}
  (hb:b ∈ i4 cuts packed nodeW entryBits maxK i) :
  b ∈ cuts.toList :=
 Cq hb
def m0 (mask goal:Nat) (sample:Nat×Nat):Bool :=
 N 0 sample.2 fun idx =>
  let code:=a6 sample.1 18 idx
  let p:=code&&&511
  let n:=code>>>9
  goal.testBit p&&mask.testBit n&&!goal.testBit n&&Nat.blt p 64&&Nat.blt n 64
def g4 (sample:Nat×Nat) (w:Nat) (t:Nat×Nat):Prop :=
 (∀ idx < sample.2,
  t.1.testBit idx=w.testBit ((a6 sample.1 18 idx)&&&511) /\
  t.2.testBit idx=w.testBit ((a6 sample.1 18 idx)>>>9)) /\
 t.1 < 2^sample.2/\t.2 < 2^sample.2
def e9 (sample:Nat×Nat) (ws:List Nat) (bank:List (Nat×(Nat×Nat))):Prop :=
 List.Forall₂ (fun w e=>e.1=w/\g4 sample w e.2) ws bank
def V2 (sample:Nat×Nat) (w u d:Nat):Bool :=
 Nat.blt u (1<<<sample.2)&&Nat.blt d (1<<<sample.2) &&
 N 0 sample.2 fun idx =>
  let code:=a6 sample.1 18 idx
  (u.testBit idx==w.testBit (code&&&511)) &&
  (d.testBit idx==w.testBit (code>>>9))
def o9 (sample:Nat×Nat):List Nat->List (Nat×(Nat×Nat))->Bool
 | [],[]=>true
 | w::ws,(rw,u,d)::ts =>
  Nat.beq rw w&&V2 sample w u d&&o9 sample ws ts
 | _,_=>false
theorem Cu {sample:Nat×Nat} {stock:List Nat}
  {root:List (Nat×(Nat×Nat))} (h:o9 sample stock root=true) :
  e9 sample stock root:=by
 induction stock generalizing root with
 | nil =>
  cases root with
  | nil=>exact List.Forall₂.nil
  | cons _ _=>simp [o9] at h
 | cons w ws ih =>
  cases root with
  | nil=>simp [o9] at h
  | cons e ts =>
   obtain ⟨rw,u,d⟩:=e
   simp only [o9,V2,Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq,
    Nat.shiftLeft_eq,Nat.one_mul] at h
   obtain ⟨⟨hrw,⟨⟨hu,hd⟩,htb⟩⟩,hrest⟩:=h
   refine List.Forall₂.cons ⟨hrw,⟨?_,hu,hd⟩⟩ (ih hrest)
   intro idx hidx
   have hAt:=y8 htb (i:=idx) (Nat.zero_le _) (by simpa using hidx)
   simp only [Bool.and_eq_true,beq_iff_eq] at hAt
   exact hAt
theorem U9 {mask goal:Nat} {sample:Nat×Nat} {op x y:Nat} {xs ys:Nat×Nat}
  (goalMask:E mask goal) (hSamp:m0 mask goal sample=true)
  (hx:g4 sample x xs) (hy:g4 sample y ys) :
  g4 sample (I mask op x y)
   (I (B sample.2) op xs.1 ys.1,I (B sample.2) op xs.2 ys.2):=by
 have hFullLt:B sample.2 < 2^sample.2:=by
  unfold B;have:1<=2^sample.2:=Nat.one_le_two_pow;omega
 rcases hx with ⟨hxB,hx1,hx2⟩
 rcases hy with ⟨hyB,hy1,hy2⟩
 unfold I
 cases hop0:Nat.beq op 0
 . cases hop1:Nat.beq op 1
   . simp only [Bool.false_eq_true,ite_false]
     refine ⟨?_,Nat.xor_lt_two_pow hFullLt hx1,Nat.xor_lt_two_pow hFullLt hx2⟩
     intro idx hidx
     have hAt:=y8 hSamp (i:=idx) (Nat.zero_le _) (by simpa using hidx)
     simp only [Bool.and_eq_true] at hAt
     have hmp:mask.testBit ((a6 sample.1 18 idx)&&&511)=true:=o8 goalMask hAt.1.1.1.1
     have hmn:mask.testBit ((a6 sample.1 18 idx)>>>9)=true:=hAt.1.1.1.2
     have hfm:(B sample.2).testBit idx=true:=by
      simp [B,Nat.testBit_two_pow_sub_one,hidx]
     simp only [Nat.testBit_xor,hmp,hmn,hfm,(hxB idx hidx).1,(hxB idx hidx).2,and_self]
   . simp only [Bool.false_eq_true,ite_false,ite_true]
     refine ⟨?_,Nat.or_lt_two_pow hx1 hy1,Nat.or_lt_two_pow hx2 hy2⟩
     intro idx hidx
     simp only [Nat.testBit_or,(hxB idx hidx).1,(hxB idx hidx).2,(hyB idx hidx).1,(hyB idx hidx).2,and_self]
 . simp only [ite_true]
   refine ⟨?_,Nat.lt_of_le_of_lt Nat.and_le_left hx1,Nat.lt_of_le_of_lt Nat.and_le_left hx2⟩
   intro idx hidx
   simp only [Nat.testBit_and,(hxB idx hidx).1,(hxB idx hidx).2,(hyB idx hidx).1,(hyB idx hidx).2,and_self]
theorem Dj {sample:Nat×Nat} {stock:List Nat}
  {root:List (Nat×(Nat×Nat))} (h:e9 sample stock root) (tok:Nat) :
  e9 sample (T stock tok) (m5 root tok):=by
 induction h generalizing tok with
 | nil=>exact List.Forall₂.nil
 | cons he _ ih =>
  change e9 sample
   (if (tok&&&1==0) then T _ (tok>>>1) else _::T _ (tok>>>1))
   (if Nat.beq (tok&&&1) 0 then m5 _ (tok>>>1) else _::m5 _ (tok>>>1))
  rw [f3]
  cases (tok&&&1==0)
  . exact List.Forall₂.cons he (ih (tok>>>1))
  . exact ih (tok>>>1)
theorem S0 {sample:Nat×Nat} (keep:Bool) (w:Nat) {ws:List Nat}
  {bank:List (Nat×(Nat×Nat))} (h:e9 sample ws bank) :
  e9 sample (W keep w ws) (m4 keep w bank):=by
 cases keep with
 | true=>exact h
 | false =>
  induction h with
  | nil=>exact List.Forall₂.nil
  | @cons a b l1 l2 hab hl ih =>
   unfold W m4
   simp only [Bool.false_eq_true,ite_false,List.erase_cons]
   change e9 sample (if (a==w) then l1 else a::l1.erase w)
    (if Nat.beq b.1 w then l2 else b::m4 false w l2)
   rw [hab.1,f3]
   cases (a==w)
   . exact List.Forall₂.cons hab ih
   . exact hl
theorem Cv {sample:Nat×Nat} {z:Nat} {tag:Nat×(Nat×Nat)}
  (ht:tag.1=z/\g4 sample z tag.2) {ws:List Nat} {bank:List (Nat×(Nat×Nat))}
  (h:e9 sample ws bank) :
  e9 sample (a0 z ws) (y6 tag bank):=by
 induction h with
 | nil=>exact List.Forall₂.cons ht List.Forall₂.nil
 | @cons a b l1 l2 hab hl ih =>
  change e9 sample (if z<=a then z::a::l1 else a::a0 z l1)
   (if Nat.ble tag.1 b.1 then tag::b::l2 else b::y6 tag l2)
  rw [ht.1,hab.1]
  by_cases hle:z<=a
  . have hb:Nat.ble z a=true:=Nat.ble_eq.mpr hle
    simp only [hle,ite_true,hb]
    exact List.Forall₂.cons ht (List.Forall₂.cons hab hl)
  . have hb:Nat.ble z a=false:=by
     cases h0:Nat.ble z a
     . rfl
     . exact False.elim (hle (Nat.ble_eq.mp h0))
    simp only [hle,ite_false,hb,Bool.false_eq_true]
    exact List.Forall₂.cons hab ih
theorem y7 {α β:Type} {R:α->β->Prop} {l1:List α} {l2:List β}
  {d1:α} {d2:β} (h:List.Forall₂ R l1 l2) {i:Nat} (hi:i < l1.length) :
  R (l1.getD i d1) (l2.getD i d2):=by
 induction h generalizing i with
 | nil=>simp at hi
 | cons hab _ ih =>
  cases i with
  | zero=>exact hab
  | succ i=>exact ih (by simpa using hi)
theorem Cw {mask goal fuel:Nat} {sample:Nat×Nat} {stock:List Nat}
  {root:List (Nat×(Nat×Nat))} {forest:Nat->Nat×Nat}
  (goalMask:E mask goal) (hSamp:m0 mask goal sample=true)
  (hRoot:e9 sample stock root) :
  ∀ {i:Nat} {s:c5},
   u0 mask stock fuel forest i=some s ->
   List.Forall₂ (g4 sample) s.2.1 (v1 mask sample.2 root fuel forest i):=by
 let goT:Nat->Nat->Option c5:=fun d =>
  Nat.rec (motive:=fun _=>Nat->Option c5) (fun _=>none)
   (fun _ previous j =>
    let (parent,token):=forest j
    if parent==0 then
     if token < 2^stock.length then some (l3 stock fuel token) else none
    else (previous (parent - 1)).bind (e5 mask token)) d
 let goB:Nat->Nat->List (Nat×(Nat×Nat)):=fun d =>
  Nat.rec (motive:=fun _=>Nat->List (Nat×(Nat×Nat))) (fun _=>[])
   (fun _ previous j =>
    let (parent,token):=forest j
    if Nat.beq parent 0 then m5 root token
    else t8 mask (B sample.2) token (previous (parent - 1))) d
 have hStep:∀ d i s,goT d i=some s->e9 sample s.2.1 (goB d i):=by
  intro d
  induction d with
  | zero=>intro i s h;cases h
  | succ d ih =>
   intro i s h
   let parent:=(forest i).1
   let token:=(forest i).2
   change (if parent==0 then
     if token < 2^stock.length then some (l3 stock fuel token) else none
    else (goT d (parent - 1)).bind (e5 mask token))=some s at h
   change e9 sample s.2.1 (if Nat.beq parent 0 then m5 root token
    else t8 mask (B sample.2) token (goB d (parent - 1)))
   rw [f3]
   cases hp0:(parent==0)
   . simp only [hp0,Bool.false_eq_true,ite_false] at h ⊢
     cases hprev:goT d (parent - 1) with
     | none=>simp [hprev] at h
     | some ps =>
      rw [hprev] at h
      simp only [Option.bind_some] at h
      have hPM:=ih (parent - 1) ps hprev
      obtain ⟨pf,pws,ph⟩:=ps
      unfold e5 at h
      dsimp only at h
      let keep:=token % 4
      let op:=(token/4) % 3
      let a:=token/(4*3*64)
      let b:=(token/(4*3)) % 64
      let xw:=pws.getD a 0
      let yw:=pws.getD b 0
      let zw:=if op==0 then xw&&&yw else if op==1 then xw|||yw else mask^^^xw
      let bad:Bool:=pf==0||b>=pws.length||(if op==2 then a != b||keep>=2 else a>=b)
      let stale:Bool:=zw==0||zw==mask||pws.contains zw
      let rest:=W (op==2||keep.testBit 1) yw (W (keep.testBit 0) xw pws)
      change (if bad then none else if stale then none else
       some (pf - 1,a0 zw rest,(zw,xw,yw)::ph))=some s at h
      by_cases hbad:bad=true
      . simp [hbad] at h
      . simp only [hbad,Bool.false_eq_true,ite_false] at h
        have hnb:¬(b>=pws.length):=by
         intro hge;apply hbad;simp [bad,hge]
        have hbLt:b < pws.length:=by omega
        have haLt:a < pws.length:=by
         cases hop2:(op==2)
         . have hna:¬(a>=b):=by
            intro hge;apply hbad;simp [bad,hop2,hge]
           omega
         . have hab:(a != b)=false:=by
            cases hab0:(a != b)
            . rfl
            . exfalso;apply hbad;simp [bad,hop2,hab0]
           have:a=b:=by simpa [bne_iff_ne] using hab
           omega
        by_cases hst:stale=true
        . simp [hst] at h
        . simp only [hst,Bool.false_eq_true,ite_false,Option.some.injEq] at h
          subst h
          have hxM:=y7 (d1:=0) (d2:=(0,0,0)) hPM haLt
          have hyM:=y7 (d1:=0) (d2:=(0,0,0)) hPM hbLt
          dsimp only at hxM hyM
          unfold t8
          dsimp only
          have hGateEq:I mask op xw yw=zw:=by
           simp only [I,f3,zw]
          have hTag:=U9 (op:=op) goalMask hSamp hxM.2 hyM.2
          have hk1:=S0 (keep.testBit 0) xw hPM
          have hk2:=S0 (op==2||keep.testBit 1) yw hk1
          change e9 sample (a0 zw rest)
           (y6 (I mask op ((goB d (parent - 1)).getD a (0,0,0)).1 ((goB d (parent - 1)).getD b (0,0,0)).1,
            I (B sample.2) op ((goB d (parent - 1)).getD a (0,0,0)).2.1 ((goB d (parent - 1)).getD b (0,0,0)).2.1,
            I (B sample.2) op ((goB d (parent - 1)).getD a (0,0,0)).2.2 ((goB d (parent - 1)).getD b (0,0,0)).2.2)
            (m4 (op==2||keep.testBit 1) ((goB d (parent - 1)).getD b (0,0,0)).1
             (m4 (keep.testBit 0) ((goB d (parent - 1)).getD a (0,0,0)).1 (goB d (parent - 1)))))
          rw [hxM.1,hyM.1]
          exact Cv ⟨hGateEq,hGateEq ▸ hTag⟩ hk2
   . simp only [hp0,ite_true] at h ⊢
     split at h
     . simp only [Option.some.injEq] at h
       subst h
       exact Dj hRoot token
     . cases h
 intro i s hs
 have hBM:=hStep (fuel+1) i s hs
 unfold v1
 have hRecMap:∀ l:List (Nat×(Nat×Nat)),
   List.rec [] (fun (tag:Nat×(Nat×Nat)) _ rest=>tag.2::rest) l=l.map Prod.snd:=by
  intro l;induction l with
  | nil=>rfl
  | cons _ _ ih=>exact congrArg (_::·) ih
 rw [hRecMap]
 have hMap:∀ {l1:List Nat} {l2:List (Nat×(Nat×Nat))},
   e9 sample l1 l2->List.Forall₂ (g4 sample) l1 (l2.map Prod.snd):=by
  intro l1 l2 hF
  induction hF with
  | nil=>exact List.Forall₂.nil
  | cons he _ ih=>exact List.Forall₂.cons he.2 ih
 exact hMap hBM
theorem l7 {α:Type} {P:α->Bool} {xs:List α} {i j:Nat}
  (hij:i < j) (hj:j < xs.length)
  (hPi:P xs[i]=true) (hPj:P xs[j]=true) :
  2<=(xs.filter P).length:=by
 induction xs generalizing i j with
 | nil=>simp at hj
 | cons x xs ih =>
  cases i with
  | zero =>
   cases j with
   | zero=>omega
   | succ j =>
    have hj':j < xs.length:=by simpa using hj
    simp only [List.getElem_cons_zero] at hPi
    simp only [List.getElem_cons_succ] at hPj
    simp only [List.filter_cons,hPi,ite_true,List.length_cons]
    have hm:xs[j] ∈ xs.filter P:=List.mem_filter.mpr ⟨List.getElem_mem hj',hPj⟩
    have hpos:=List.length_pos_of_mem hm
    omega
  | succ i =>
   cases j with
   | zero=>omega
   | succ j =>
    have h2:=ih (by omega) (by simpa using hj) hPi hPj
    simp only [List.filter_cons]
    cases P x <;> simp <;> omega
theorem F1 {α:Type} {P:α->Bool} {xs:List α} {i j k:Nat}
  (hij:i < j) (hjk:j < k) (hk:k < xs.length)
  (hPi:P xs[i]=true) (hPj:P xs[j]=true) (hPk:P xs[k]=true) :
  3<=(xs.filter P).length:=by
 induction xs generalizing i j k with
 | nil=>simp at hk
 | cons x xs ih =>
  cases i with
  | zero =>
   cases j with
   | zero=>omega
   | succ j =>
    cases k with
    | zero=>omega
    | succ k =>
     simp only [List.getElem_cons_zero] at hPi
     simp only [List.getElem_cons_succ] at hPj hPk
     simp only [List.filter_cons,hPi,ite_true,List.length_cons]
     have h2:=l7 (by omega) (by simpa using hk) hPj hPk
     omega
  | succ i =>
   cases j with
   | zero=>omega
   | succ j =>
    cases k with
    | zero=>omega
    | succ k =>
     have h3:=ih (by omega) (by omega) (by simpa using hk) hPi hPj hPk
     simp only [List.filter_cons]
     cases P x <;> simp <;> omega
theorem z8 (directed:Bool) {w:Nat} {t:Nat×Nat}
  (h1:t.1 < 2^w) (h2:t.2 < 2^w) :
  Z directed (B w) t < 2^w:=by
 have hFullLt:B w < 2^w:=by
  unfold B;have:1<=2^w:=Nat.one_le_two_pow;omega
 cases directed
 . exact Nat.xor_lt_two_pow h1 h2
 . exact Nat.lt_of_le_of_lt Nat.and_le_left h1
theorem R4 (directed:Bool) (w idx:Nat) (tags:List (Nat×Nat))
  (hLt:∀ t ∈ tags,t.1 < 2^w/\t.2 < 2^w) :
  let res:=tags.foldr (fun tag acc=>g6 acc (Z directed (B w) tag)) (0,0,0)
  let cnt:=(tags.filter (fun tag=>(Z directed (B w) tag).testBit idx)).length
  res.1 < 2^w/\res.2.1 < 2^w/\res.2.2 < 2^w /\
  (res.1.testBit idx=true<->1<=cnt) /\
  (res.2.1.testBit idx=true<->2<=cnt) /\
  (res.2.2.testBit idx=true<->3<=cnt):=by
 induction tags with
 | nil =>
  have hpos:0 < 2^w:=Nat.two_pow_pos w
  simp [hpos]
 | cons t ts ih =>
  have hts:=ih (fun x hx=>hLt x (List.mem_cons_of_mem _ hx))
  dsimp only at hts
  obtain ⟨ht1,ht2⟩:=hLt t List.mem_cons_self
  have hcLt:=z8 directed ht1 ht2
  dsimp only
  rw [List.foldr_cons]
  set prev:=ts.foldr (fun tag acc=>g6 acc (Z directed (B w) tag)) (0,0,0)
  dsimp only [g6]
  refine ⟨Nat.or_lt_two_pow hts.1 hcLt,
      Nat.or_lt_two_pow hts.2.1 (Nat.lt_of_le_of_lt Nat.and_le_left hts.1),
      Nat.or_lt_two_pow hts.2.2.1 (Nat.lt_of_le_of_lt Nat.and_le_left hts.2.1),?_,?_,?_⟩
  . simp only [Nat.testBit_or,Bool.or_eq_true,List.filter_cons]
    cases hb:(Z directed (B w) t).testBit idx
    . simp only [Bool.false_eq_true,ite_false,or_false];exact hts.2.2.2.1
    . simp
  . simp only [Nat.testBit_or,Nat.testBit_and,List.filter_cons]
    have h1:=hts.2.2.2.1
    have h2:=hts.2.2.2.2.1
    cases hb:(Z directed (B w) t).testBit idx
    . simp only [Bool.and_false,Bool.or_false,Bool.false_eq_true,ite_false];exact h2
    . simp only [Bool.and_true,Bool.or_eq_true,ite_true,List.length_cons]
      rw [h2,h1]
      constructor
      . rintro (h | h) <;> omega
      . intro h;exact Or.inr (by omega)
  . simp only [Nat.testBit_or,Nat.testBit_and,List.filter_cons]
    have h2:=hts.2.2.2.2.1
    have h3:=hts.2.2.2.2.2
    cases hb:(Z directed (B w) t).testBit idx
    . simp only [Bool.and_false,Bool.or_false,Bool.false_eq_true,ite_false];exact h3
    . simp only [Bool.and_true,Bool.or_eq_true,ite_true,List.length_cons]
      rw [h3,h2]
      constructor
      . rintro (h | h) <;> omega
      . intro h;exact Or.inr (by omega)
theorem R0 {sample:Nat×Nat} {w:Nat} {t:Nat×Nat} {directed:Bool}
  {idx:Nat} (hidx:idx < sample.2) (hTM:g4 sample w t)
  (hOff:(Z directed (B sample.2) t).testBit idx=false) :
  let code:=a6 sample.1 18 idx
  let p:=code&&&511
  let n:=code>>>9
  (if directed then !w.testBit p||w.testBit n else w.testBit p==w.testBit n)=true:=by
 have ⟨hp,hn⟩:=hTM.1 idx hidx
 have hfm:(B sample.2).testBit idx=true:=by
  simp [B,Nat.testBit_two_pow_sub_one,hidx]
 cases directed
 . simp only [Z,Bool.false_eq_true,ite_false,Nat.testBit_xor,hp,hn] at hOff ⊢
   revert hOff
   cases w.testBit ((a6 sample.1 18 idx)&&&511) <;>
    cases w.testBit ((a6 sample.1 18 idx)>>>9) <;> decide
 . simp only [Z,ite_true,Nat.testBit_and,Nat.testBit_xor,hp,hn,hfm] at hOff ⊢
   revert hOff
   cases w.testBit ((a6 sample.1 18 idx)&&&511) <;>
    cases w.testBit ((a6 sample.1 18 idx)>>>9) <;> decide
theorem Cj {mask goal a b op keep:Nat} {sample:Nat×Nat}
  {ws:List Nat} {tags:List (Nat×Nat)} {directed:Bool}
  {fuel:Nat} {history:List (Nat×Nat×Nat)} {child:c5}
  (masked:E mask goal) (hSamp:m0 mask goal sample=true)
  (nd:ws.Nodup) (ha:a < ws.length) (hb:b < ws.length)
  (hLegal:(a=b/\op=2/\keep < 2)\/(a < b/\op < 2/\keep < 4))
  (hTags:List.Forall₂ (g4 sample) ws tags)
  (viable:g8 mask goal child)
  (hChildForm:child=(fuel - 1,
   a0 (I mask op (ws.getD a 0) (ws.getD b 0))
    (f4 ws op keep (ws.getD a 0) (ws.getD b 0)),
   (I mask op (ws.getD a 0) (ws.getD b 0),ws.getD a 0,ws.getD b 0)::history))
  (hDir:directed=true->child.2.1.length=child.1+1) :
  let full:=B sample.2
  let cnt:=tags.foldr (fun tag acc=>g6 acc (Z directed full tag)) (0,0,0)
  let xs:=tags.getD a (0,0)
  let ys:=tags.getD b (0,0)
  let cx:=Z directed full xs
  let cy:=Z directed full ys
  let up:=I full op xs.1 ys.1
  let down:=I full op xs.2 ys.2
  let br:=cnt.2.2|||Z directed full (up,down)
  let kl:=keep.testBit 0
  let kr:=op==2||keep.testBit 1
  let restMask :=
   if kl then (if kr then br|||cnt.2.1|||cnt.1 else br|||cnt.2.1|||(cnt.1^^^(cnt.1&&&cy)))
   else (if kr then br|||cnt.2.1|||(cnt.1^^^(cnt.1&&&cx))
      else br|||(cnt.2.1^^^(cnt.2.1&&&cx&&&cy))|||(cnt.1^^^(cnt.1&&&(cx|||cy))))
  (!Nat.beq restMask full)=false:=by
 intro full cnt xs ys cx cy up down br kl kr restMask
 apply Bool.eq_false_iff.mpr
 intro hNeq
 have hNeq':restMask≠full:=fun heq=>by rw [heq,Nat.beq_refl] at hNeq;cases hNeq
 have hLenEq:ws.length=tags.length:=hTags.length_eq
 have haT:a < tags.length:=by omega
 have hbT:b < tags.length:=by omega
 have hAllLt:∀ t ∈ tags,t.1 < 2^sample.2/\t.2 < 2^sample.2:=by
  have hF:∀ {l1 l2},List.Forall₂ (g4 sample) l1 l2 ->
    ∀ t ∈ l2,t.1 < 2^sample.2/\t.2 < 2^sample.2:=by
   intro l1 l2 hF
   induction hF with
   | nil=>intro _ h;cases h
   | cons hab _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | htl
    . exact hab.2
    . exact ih x htl
  exact hF hTags
 have hTMa:g4 sample (ws.getD a 0) xs:=y7 hTags ha
 have hTMb:g4 sample (ws.getD b 0) ys:=y7 hTags hb
 have hTMout:g4 sample (I mask op (ws.getD a 0) (ws.getD b 0)) (up,down) :=
  U9 masked hSamp hTMa hTMb
 have hCnt0:=R4 directed sample.2 0 tags hAllLt
 have hc1Lt:cnt.1 < 2^sample.2:=hCnt0.1
 have hc2Lt:cnt.2.1 < 2^sample.2:=hCnt0.2.1
 have hc3Lt:cnt.2.2 < 2^sample.2:=hCnt0.2.2.1
 have hcxLt:cx < 2^sample.2:=z8 directed hTMa.2.1 hTMa.2.2
 have hcyLt:cy < 2^sample.2:=z8 directed hTMb.2.1 hTMb.2.2
 have hbrLt:br < 2^sample.2 :=
  Nat.or_lt_two_pow hc3Lt (z8 directed hTMout.2.1 hTMout.2.2)
 have hRestLt:restMask < 2^sample.2:=by
  dsimp only [restMask]
  cases kl <;> cases kr
  . exact Nat.or_lt_two_pow
     (Nat.or_lt_two_pow hbrLt (Nat.xor_lt_two_pow hc2Lt (Nat.lt_of_le_of_lt Nat.and_le_left (Nat.lt_of_le_of_lt Nat.and_le_left hc2Lt))))
     (Nat.xor_lt_two_pow hc1Lt (Nat.lt_of_le_of_lt Nat.and_le_left hc1Lt))
  . exact Nat.or_lt_two_pow (Nat.or_lt_two_pow hbrLt hc2Lt)
     (Nat.xor_lt_two_pow hc1Lt (Nat.lt_of_le_of_lt Nat.and_le_left hc1Lt))
  . exact Nat.or_lt_two_pow (Nat.or_lt_two_pow hbrLt hc2Lt)
     (Nat.xor_lt_two_pow hc1Lt (Nat.lt_of_le_of_lt Nat.and_le_left hc1Lt))
  . exact Nat.or_lt_two_pow (Nat.or_lt_two_pow hbrLt hc2Lt) hc1Lt
 have hex:∃ idx < sample.2,restMask.testBit idx=false:=by
  by_contra! hall
  apply hNeq'
  apply Nat.eq_of_testBit_eq
  intro idx
  by_cases hlt:idx < sample.2
  . have ht:=hall idx hlt
    have hfm:full.testBit idx=true:=by simp [full,B,Nat.testBit_two_pow_sub_one,hlt]
    rw [hfm]
    cases hrb:restMask.testBit idx
    . exact False.elim (ht hrb)
    . rfl
  . have hfm:full.testBit idx=false:=by simp [full,B,Nat.testBit_two_pow_sub_one,hlt]
    have hrm:restMask.testBit idx=false :=
     Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hRestLt (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [hfm,hrm]
 obtain ⟨idx,hidx,hOff⟩:=hex
 have hAt:=y8 hSamp (i:=idx) (Nat.zero_le _) (by simpa using hidx)
 simp only [Bool.and_eq_true] at hAt
 obtain ⟨⟨⟨⟨hp,hmn⟩,hgn⟩,_⟩,_⟩:=hAt
 have hSpec:=R4 directed sample.2 idx tags hAllLt
 let P:(Nat×Nat)->Bool:=fun t=>(Z directed full t).testBit idx
 have hC1:cnt.1.testBit idx=true<->1<=(tags.filter P).length:=hSpec.2.2.2.1
 have hC2:cnt.2.1.testBit idx=true<->2<=(tags.filter P).length:=hSpec.2.2.2.2.1
 have hC3:cnt.2.2.testBit idx=true<->3<=(tags.filter P).length:=hSpec.2.2.2.2.2
 have hbrOff:br.testBit idx=false:=by
  dsimp only [restMask] at hOff
  cases hkl:kl <;> cases hkr:kr <;>
   simp only [hkl,hkr,Bool.false_eq_true,ite_true,ite_false,Nat.testBit_or,Bool.or_eq_false_iff] at hOff <;>
   exact hOff.1.1
 have hOutOff:(Z directed full (up,down)).testBit idx=false:=by
  simp only [br,Nat.testBit_or,Bool.or_eq_false_iff] at hbrOff
  exact hbrOff.2
 have hC3Off:cnt.2.2.testBit idx=false:=by
  simp only [br,Nat.testBit_or,Bool.or_eq_false_iff] at hbrOff
  exact hbrOff.1
 have hCntLe2:(tags.filter P).length<=2:=by
  by_contra hgt
  have:=hC3.mpr (by omega)
  rw [this] at hC3Off;cases hC3Off
 have hWsOff:∀ j < ws.length,(kl=true\/j≠a)->(kr=true\/j≠b) ->
   (Z directed full (tags.getD j (0,0))).testBit idx=false:=by
  intro j hj hja hjb
  have hjT:j < tags.length:=by omega
  have hgetEq:∀ k (hk:k < tags.length),tags.getD k (0,0)=tags[k]:=by
   intro k hk;simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk]
  by_contra htrue
  have hPj:P tags[j]=true:=by
   rw [← hgetEq j hjT];cases h0:P (tags.getD j (0,0)) <;> simp_all [P]
  have h1:1<=(tags.filter P).length :=
   List.length_pos_of_mem (List.mem_filter.mpr ⟨List.getElem_mem hjT,hPj⟩)
  have hC1T:cnt.1.testBit idx=true:=hC1.mpr h1
  dsimp only [restMask] at hOff
  cases hkl:kl <;> cases hkr:kr <;>
   simp only [hkl,hkr,ite_true,ite_false,Bool.false_eq_true,Nat.testBit_or,
    Nat.testBit_xor,Nat.testBit_and,Bool.or_eq_false_iff,hC1T] at hOff hja hjb
  ·
   have hab:a < b:=by
    rcases hLegal with ⟨_,rfl,_⟩ | ⟨hab,_,_⟩
    . simp [kr] at hkr
    . exact hab
   have hneqA:j≠a:=hja.resolve_left (by decide)
   have hneqB:j≠b:=hjb.resolve_left (by decide)
   have hcxOrCy:(cx.testBit idx||cy.testBit idx)=true:=by
    have h:=hOff.2
    revert h
    cases cx.testBit idx <;> cases cy.testBit idx <;> decide
   have h2or:2<=(tags.filter P).length:=by
    rcases Bool.or_eq_true _ _ |>.mp hcxOrCy with hPa | hPb
    . have hPa':P tags[a]=true:=by rwa [← hgetEq a haT]
      rcases Nat.lt_or_gt_of_ne hneqA with hlt | hgt
      . exact l7 hlt haT hPj hPa'
      . exact l7 hgt hjT hPa' hPj
    . have hPb':P tags[b]=true:=by rwa [← hgetEq b hbT]
      rcases Nat.lt_or_gt_of_ne hneqB with hlt | hgt
      . exact l7 hlt hbT hPj hPb'
      . exact l7 hgt hjT hPb' hPj
   have hC2T:cnt.2.1.testBit idx=true:=hC2.mpr h2or
   have hcxAndCy:cx.testBit idx=true/\cy.testBit idx=true:=by
    have h:=hOff.1.2
    rw [hC2T] at h
    revert h
    cases cx.testBit idx <;> cases cy.testBit idx <;> decide
   have hPa':P tags[a]=true:=by rw [← hgetEq a haT];exact hcxAndCy.1
   have hPb':P tags[b]=true:=by rw [← hgetEq b hbT];exact hcxAndCy.2
   have h3:3<=(tags.filter P).length:=by
    rcases Nat.lt_or_gt_of_ne hneqA with hja' | haj'
    . exact F1 hja' hab hbT hPj hPa' hPb'
    . rcases Nat.lt_or_gt_of_ne hneqB with hjb' | hbj'
      . exact F1 haj' hjb' hbT hPa' hPj hPb'
      . exact F1 hab hbj' hjT hPa' hPb' hPj
   omega
  ·
   have hneqA:j≠a:=hja.resolve_left (by decide)
   have hPa:cx.testBit idx=true:=by
    have h:=hOff.2;revert h;cases cx.testBit idx <;> decide
   have hPa':P tags[a]=true:=by rwa [← hgetEq a haT]
   have h2:2<=(tags.filter P).length:=by
    rcases Nat.lt_or_gt_of_ne hneqA with hlt | hgt
    . exact l7 hlt haT hPj hPa'
    . exact l7 hgt hjT hPa' hPj
   have hC2T:=hC2.mpr h2
   rw [hC2T] at hOff;simp at hOff
  ·
   have hneqB:j≠b:=hjb.resolve_left (by decide)
   have hPb:cy.testBit idx=true:=by
    have h:=hOff.2;revert h;cases cy.testBit idx <;> decide
   have hPb':P tags[b]=true:=by rwa [← hgetEq b hbT]
   have h2:2<=(tags.filter P).length:=by
    rcases Nat.lt_or_gt_of_ne hneqB with hlt | hgt
    . exact l7 hlt hbT hPj hPb'
    . exact l7 hgt hjT hPb' hPj
   have hC2T:=hC2.mpr h2
   rw [hC2T] at hOff;simp at hOff
  ·
   simp at hOff
 let out:=I mask op (ws.getD a 0) (ws.getD b 0)
 let bank:=f4 ws op keep (ws.getD a 0) (ws.getD b 0)
 have hReject:F5 mask goal directed (out::bank) [a6 sample.1 18 idx]=true:=by
  apply List.any_eq_true.mpr
  refine ⟨a6 sample.1 18 idx,List.mem_cons_self,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨
   Bool.and_eq_true_iff.mpr ⟨hp,hmn⟩,hgn⟩,List.all_eq_true.mpr ?_⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl | later
  . exact R0 hidx hTMout hOutOff
  . have rightMem:=p5 (p3 nd kl (ws.getD a 0)) later
    have leftMem:=p5 nd rightMem.1
    obtain ⟨j,hj,heq⟩:=List.mem_iff_getElem.mp leftMem.1
    have atJ:ws.getD j 0=w:=by
     simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj] using heq
    have hja:kl=true\/j≠a:=leftMem.2.imp id (fun hne heq'=>hne (by rw [← atJ,heq']))
    have hjb:kr=true\/j≠b:=rightMem.2.imp id (fun hne heq'=>hne (by rw [← atJ,heq']))
    have hTMj:g4 sample w (tags.getD j (0,0)):=by
     rw [← atJ];exact y7 hTags hj
    exact R0 hidx hTMj (hWsOff j hj hja hjb)
 rw [hChildForm] at viable hDir
 obtain ⟨cnd,ck,ct,ccap,clive⟩:=viable
 have same:(out::bank).toFinset=(a0 out bank).toFinset:=by
  ext w;simp only [List.mem_toFinset,List.mem_cons,y2]
 have hOpen:=V1 (pairs:=[a6 sample.1 18 idx]) (directed:=directed) masked
  (show LiveWord mask goal ck ct (out::bank).toFinset by rwa [same])
  (fun hd=>by
   have hlen:=hDir hd
   have hcard:=(l9 clive).2
   rw [List.toFinset_card_of_nodup cnd] at hcard
   change ck<=fuel - 1 at ccap
   change (a0 out bank).length+ct<=ck+1 at hcard
   change (a0 out bank).length=fuel - 1+1 at hlen
   omega)
 exact Bool.noConfusion (hReject.symm.trans hOpen)
def q9 (mask goal:Nat) (chart:Option a9)
  (cut:Bool) (state:c5):Bool :=
 let (fuel,ws,_):=state
 A ws.length fun n =>
  Nat.blt (fuel+1) n ||
   (!b4 goal ws &&
    (Nat.beq fuel 0 ||
     cut ||
     A (mask^^^goal) fun neg =>
      if Nat.beq n (fuel+1) then
       !b5 true ws goal neg ||
       chart.any (fun c=>!D6 (ws.map (fun w=>q8 (d8 c w))))
      else
       !b5 false ws goal neg ||
       (if Nat.beq n fuel then
         !b5 true ws goal neg &&
         (chart.any (fun c=>u4 mask goal c ws)||u7 mask goal ws)
        else if Nat.beq (n+1) fuel then
         !b5 true ws goal neg &&
         u7 mask goal ws &&
         chart.any (fun c=>u4 mask goal c ws)
        else false)))
theorem R1 {mask goal:Nat} {chart:Option a9}
  {cut:Bool} {state:c5}
  (masked:E mask goal) (chartOK:∀ c,chart=some c->d5 mask goal c)
  (viable:g8 mask goal state) (noCut:cut=false) :
  q9 mask goal chart cut state=false:=by
 obtain ⟨fuel,ws,history⟩:=state
 have ⟨nd,k,t,cap,live⟩:=viable
 change k<=fuel at cap
 have card:=(l9 live).2
 rw [List.toFinset_card_of_nodup nd] at card
 change ws.length+t<=k+1 at card
 have fit:Nat.blt (fuel+1) ws.length=false:=by
  apply Bool.eq_false_iff.mpr;intro h;have:=Nat.blt_eq.mp h;omega
 unfold q9
 dsimp only
 simp only [O,fit,noCut,Bool.false_or]
 by_cases hz:fuel=0
 . have kz:k=0:=by omega
   subst k
   obtain ⟨_,eq,_⟩:=live
   have hm:b4 goal ws=true:=W8.mpr (List.mem_toFinset.mp (by rw [eq];simp))
   simp [hm]
 . have hz':Nat.beq fuel 0=false:=i5 hz
   simp only [hz',Bool.false_or]
   have hinner :
     (if Nat.beq ws.length (fuel+1) then
       !b5 true ws goal (mask^^^goal) ||
       chart.any (fun c=>!D6 (ws.map (fun w=>q8 (d8 c w))))
      else
       !b5 false ws goal (mask^^^goal) ||
       (if Nat.beq ws.length fuel then
        !b5 true ws goal (mask^^^goal) &&
        (chart.any (fun c=>u4 mask goal c ws)||u7 mask goal ws)
       else if Nat.beq (ws.length+1) fuel then
        !b5 true ws goal (mask^^^goal) &&
        u7 mask goal ws &&
        chart.any (fun c=>u4 mask goal c ws)
       else false))=false:=by
    cases htight:Nat.beq ws.length (fuel+1)
    . simp only [Bool.false_eq_true,ite_false]
      have sep:=A0 (directed:=false) masked live (fun h=>by cases h)
      simp only [sep,Bool.not_true,Bool.false_or]
      cases hEq:Nat.beq ws.length fuel
      . simp only [Bool.false_eq_true,ite_false]
        cases hEq2:Nat.beq (ws.length+1) fuel
        . rfl
        . simp only [ite_true]
          have hwf2:ws.length+1=fuel:=Nat.beq_eq.mp hEq2
          cases hdir:b5 true ws goal (mask^^^goal)
          . simp only [Bool.not_false,Bool.true_and]
            have htPos:1<=t:=by
             by_contra h0
             have ht0:t=0:=by omega
             have hd:=A0 (directed:=true) masked live (fun _=>ht0)
             rw [hd] at hdir;cases hdir
            rcases (show t=1\/t=2 by omega) with rfl | rfl
            . rw [R3 masked live];rfl
            . cases hc:chart with
              | none=>simp
              | some c =>
               simp only [Option.any_some]
               rw [R6 masked (chartOK c hc) (by dsimp;omega) nd cap live]
               simp
          . simp
      . simp only [ite_true]
        have hwf:ws.length=fuel:=Nat.beq_eq.mp hEq
        cases hdir:b5 true ws goal (mask^^^goal)
        . simp only [Bool.not_false,Bool.true_and]
          have ht1:t=1:=by
           by_cases ht0:t=0
           . have hd:=A0 (directed:=true) masked live (fun _=>ht0)
             rw [hd] at hdir;cases hdir
           . omega
          subst ht1
          rw [R3 masked live,Bool.or_false]
          cases hc:chart with
          | none=>rfl
          | some c =>
           simp only [Option.any_some]
           exact R6 masked (chartOK c hc) (by omega) nd cap live
        . simp
    . simp only [ite_true]
      have hwf:ws.length=fuel+1:=Nat.beq_eq.mp htight
      have ht0:t=0:=by omega
      have hk:k=fuel:=by omega
      have dir:=A0 (directed:=true) masked live (fun _=>ht0)
      simp only [dir,Bool.not_true,Bool.false_or]
      cases hc:chart with
      | none=>rfl
      | some c =>
       simp only [Option.any_some,Bool.not_eq_false']
       have htightChart:=Hk (chartOK c hc) hwf ⟨nd,k,t,cap,live⟩
       simpa [Hp,C2,PackedRect.rectOK1,List.map_map,Function.comp_def] using htightChart
   rw [hinner]
   simp
def i2 (index data indexWidth sizeBits tokenBits destBits autoBits:Nat)
  (parent:Nat):List (Nat×Nat×Nat) :=
 let entry:=a6 index indexWidth parent
 let size:=entry&&&B sizeBits
 if Nat.beq size 0 then []
 else
  let offset:=entry>>>sizeBits
  let width:=tokenBits+destBits+autoBits
  let tokMask:=B tokenBits
  let dstMask:=B destBits
  let slice:=(data>>>(width*offset))&&&B (width*size)
  (Nat.rec (motive:=fun _=>Nat->List (Nat×Nat×Nat)) (fun _=>[])
   (fun _ next s =>
    A (s&&&tokMask) fun tok =>
     A ((s>>>tokenBits)&&&dstMask) fun dst =>
      A ((s>>>(tokenBits+destBits))&&&B autoBits) fun auto =>
       (tok,dst,auto)::next (s>>>width))
   size) slice
def Dh (tok:Nat) (bucket:List (Nat×Nat×Nat)):Option (Nat×Nat) :=
 List.rec none (fun e _ next=>if Nat.beq e.1 tok then some (e.2.1,e.2.2) else next) bucket
def e4 (count:Nat) (states:Nat->Option c5)
  (moves:Array x1)
  (bucket:List (Nat×Nat×Nat)) (token:Nat)
  (cfuel:Nat) (sortedWs:List Nat):Bool :=
 match Dh token bucket with
 | none=>false
 | some (destination,auto) =>
  Nat.blt destination count &&
   match states destination with
   | none=>false
   | some saved =>
    Nat.beq saved.1 cfuel &&
     if Nat.beq auto 0 then saved.2.1==sortedWs
     else match moves[auto - 1]? with
        | none=>false
        | some m=>saved.2.1==y5 m sortedWs
theorem S4 {mask goal:Nat} {width count:Nat}
  {states:Nat->Option c5}
  {moves:Array x1}
  {bucket:List (Nat×Nat×Nat)} {token cfuel:Nat} {sortedWs:List Nat}
  (bounds:E (B width) mask)
  (valid:p4 mask goal width moves)
  (masked:∀ w ∈ sortedWs,E mask w)
  (ok:e4 count states moves bucket token cfuel sortedWs=true)
  {k t:Nat} (live:LiveWord mask goal k t sortedWs.toFinset) :
  ∃ i saved,i < count/\states i=some saved/\saved.1=cfuel /\
   LiveWord mask goal k t saved.2.1.toFinset:=by
 unfold e4 at ok
 split at ok
 . contradiction
 next destination auto _ =>
  have hd:=Nat.blt_eq.mp (Bool.and_eq_true_iff.mp ok).1
  have finish:=(Bool.and_eq_true_iff.mp ok).2
  cases eq:states destination with
  | none=>simp [eq] at finish
  | some saved =>
   simp only [eq,Bool.and_eq_true,Nat.beq_eq] at finish
   obtain ⟨hf,last⟩:=finish
   refine ⟨destination,saved,hd,eq,hf,?_⟩
   split at last
   . have same:saved.2.1=sortedWs:=beq_iff_eq.mp last
     rwa [same]
   . split at last
     . contradiction
     next m hm =>
      obtain ⟨select,auto,agree⟩:=valid _ _ hm
      have same:saved.2.1=y5 m sortedWs:=beq_iff_eq.mp last
      rw [same,Gq (fun w hw=>agree w (masked w hw))]
      exact Dy auto bounds live (fun w hw=>masked _ (List.mem_toFinset.mp hw))
def A2 (b:List (Nat×Nat×Nat)) (am bm:Nat)
  (k:List (Nat×Nat×Nat)->Nat->Nat->Bool):Bool :=
 (List.rec (motive:=fun _=>Nat->Nat->(List (Nat×Nat×Nat)->Nat->Nat->Bool)->Bool)
  (fun am bm c=>c [] am bm)
  (fun e _ next am bm c =>
   A e.1 fun tok =>
    A e.2.1 fun dst =>
     A e.2.2 fun auto =>
      A (am|||(1<<<(tok/768))) fun am' =>
       A (bm|||(1<<<((tok/12) % 64))) fun bm' =>
        next am' bm' fun tl aF bF=>c ((tok,dst,auto)::tl) aF bF) b) am bm k
theorem Cm {b:List (Nat×Nat×Nat)} {am bm:Nat}
  {k:List (Nat×Nat×Nat)->Nat->Nat->Bool}
  (h:A2 b am bm k=true) :
  ∃ aF bF,k b aF bF=true:=by
 induction b generalizing am bm k with
 | nil=>exact ⟨am,bm,h⟩
 | cons e es ih =>
  obtain ⟨tok,dst,auto⟩:=e
  change A tok (fun tok=>A dst (fun dst=>A auto (fun auto =>
   A (am|||(1<<<(tok/768))) (fun am' =>
    A (bm|||(1<<<((tok/12) % 64))) (fun bm' =>
     A2 es am' bm' (fun tl aF bF=>k ((tok,dst,auto)::tl) aF bF))))))=true at h
  simp only [O] at h
  exact ih h
def l0 (needN needT:Bool) (full:Nat) :
  List Nat->List (Nat×Nat)->List (Nat×(Nat×Nat)×Nat×Nat)
 | [],_=>[]
 | w::wr,t::tr =>
  (w,t,if needN then Z false full t else 0,
      if needT then Z true full t else 0)::l0 needN needT full wr tr
 | w::wr,[]=>(w,(0,0),0,0)::l0 needN needT full wr []
def l8 (needN needT:Bool) (full:Nat) :
  List Nat->List (Nat×Nat)->(List (Nat×(Nat×Nat)×Nat×Nat)->Bool)->Bool
 | [],_,c=>c []
 | w::wr,t::tr,c =>
  if needN then
   A (t.1^^^t.2) fun cn =>
    if needT then
     A (t.1&&&(t.2^^^full)) fun ct =>
      l8 needN needT full wr tr fun tl=>c ((w,t,cn,ct)::tl)
    else
     l8 needN needT full wr tr fun tl=>c ((w,t,cn,0)::tl)
  else
   if needT then
    A (t.1&&&(t.2^^^full)) fun ct =>
     l8 needN needT full wr tr fun tl=>c ((w,t,0,ct)::tl)
   else
    l8 needN needT full wr tr fun tl=>c ((w,t,0,0)::tl)
 | w::wr,[],c=>l8 needN needT full wr [] fun tl=>c ((w,(0,0),0,0)::tl)
theorem Ek (needN needT:Bool) (full:Nat) (ws:List Nat) (tags:List (Nat×Nat))
  (k:List (Nat×(Nat×Nat)×Nat×Nat)->Bool) :
  l8 needN needT full ws tags k=k (l0 needN needT full ws tags):=by
 induction ws generalizing tags k with
 | nil=>rfl
 | cons w wr ih =>
  cases tags with
  | nil =>
   unfold l8 l0
   exact ih [] _
  | cons t tr =>
   unfold l8 l0
   cases needN <;> cases needT <;>
    simp only [Bool.false_eq_true,ite_true,ite_false,O,Z] <;>
    exact ih tr _
theorem Dn (needN needT:Bool) (full:Nat) (ws:List Nat) (tags:List (Nat×Nat)) :
  (l0 needN needT full ws tags).length=ws.length:=by
 induction ws generalizing tags with
 | nil=>rfl
 | cons w wr ih=>cases tags <;> simp [l0,ih]
theorem T7 (needN needT:Bool) (full:Nat) {ws:List Nat} {tags:List (Nat×Nat)}
  (hLen:ws.length=tags.length) {i:Nat} (hi:i < ws.length) :
  (l0 needN needT full ws tags).getD i (0,(0,0),0,0) =
   (ws.getD i 0,tags.getD i (0,0),
    if needN then Z false full (tags.getD i (0,0)) else 0,
    if needT then Z true full (tags.getD i (0,0)) else 0):=by
 induction ws generalizing tags i with
 | nil=>simp at hi
 | cons w wr ih =>
  cases tags with
  | nil=>simp at hLen
  | cons t tr =>
   cases i with
   | zero=>rfl
   | succ i=>exact ih (by simpa using hLen) (by simpa using hi)
abbrev e6:=Nat×Nat×List Nat
def Z6:Nat->Nat->List Nat
 | 0,_=>[]
 | n+1,s =>
  if Nat.beq s 0 then []
  else A (s&&&0xfffffffffffff) fun lo =>
   A (s>>>52) fun hi=>lo::Z6 n hi
def V3 (s:Nat):e6 :=
 if Nat.blt s 0x1000000000000000 then (s,10000,[])
 else A (s&&&0xfffffffffffff) fun lo =>
  A (s>>>52) fun hi=>(lo,52,Z6 64 hi)
def H1 (st:e6) (k:Nat):Option e6 :=
 let (cur,left,rem):=st
 A (cur>>>k) fun c' =>
  A (left - k) fun l' =>
   if Nat.blt l' 10 then
    match rem with
    | []=>some (c',10000,[])
    | hd::tl =>
     A (c'|||(hd<<<l')) fun c2 =>
      A (l'+52) fun l2=>some (c2,l2,tl)
   else some (c',l',rem)
abbrev D1 :=
 Nat->Nat->Nat->Nat->(Nat×Nat)->(Nat×Nat) ->
 Nat->Nat->Nat->Nat->Nat->Nat->e6->Option e6
def C4 (doGate:D1)
  (a x:Nat) (xs:Nat×Nat) (cxN cxT binRet:Nat) :
  Nat->List (Nat×(Nat×Nat)×Nat×Nat)->e6->Option e6
 | _,[],s=>some s
 | b,(y,ys,cyN,cyT)::rest,s =>
  match doGate a b x y xs ys cxN cxT cyN cyT 0 binRet s with
  | none=>none
  | some s1 =>
   match doGate a b x y xs ys cxN cxT cyN cyT 1 binRet s1 with
   | none=>none
   | some s2 =>
    C4 doGate a x xs cxN cxT binRet (b+1) rest s2
def z1 (doGate:D1) (unRet binRet:Nat) :
  Nat->List (Nat×(Nat×Nat)×Nat×Nat)->e6->Option e6
 | _,[],s=>some s
 | a,(x,xs,cxN,cxT)::rest,s =>
  match (if Nat.beq unRet 0 then some s else doGate a a x x xs xs cxN cxT cxN cxT 2 unRet s) with
  | none=>none
  | some s1 =>
   match C4 doGate a x xs cxN cxT binRet (a+1) rest s1 with
   | none=>none
   | some s2=>z1 doGate unRet binRet (a+1) rest s2
theorem Fm {doGate:D1}
  {a x:Nat} {xs:Nat×Nat} {cxN cxT binRet startB:Nat} {s0 sEnd:e6}
  {entries:List (Nat×(Nat×Nat)×Nat×Nat)} {off:Nat}
  (hLoop:C4 doGate a x xs cxN cxT binRet startB entries s0=some sEnd)
  (hOff:off < entries.length) :
  ∃ sA sB sC,
   let e:=entries.getD off (0,(0,0),0,0)
   doGate a (startB+off) x e.1 xs e.2.1 cxN cxT e.2.2.1 e.2.2.2 0 binRet sA=some sB /\
   doGate a (startB+off) x e.1 xs e.2.1 cxN cxT e.2.2.1 e.2.2.2 1 binRet sB=some sC:=by
 induction entries generalizing startB s0 off with
 | nil=>simp at hOff
 | cons e rest ih =>
  obtain ⟨y,ys,cyN,cyT⟩:=e
  unfold C4 at hLoop
  split at hLoop
  . cases hLoop
  . rename_i s1 h0
    split at hLoop
    . cases hLoop
    . rename_i s2 h1
      cases off with
      | zero=>exact ⟨s0,s1,s2,by simpa using h0,by simpa using h1⟩
      | succ off =>
       obtain ⟨sA,sB,sC,hg0,hg1⟩:=ih hLoop (by simpa using hOff)
       exact ⟨sA,sB,sC,
        by simpa [show startB+1+off=startB+(off+1) by omega] using hg0,
        by simpa [show startB+1+off=startB+(off+1) by omega] using hg1⟩
theorem Fl {doGate:D1}
  {unRet binRet startA:Nat} {s0 sEnd:e6}
  {entries:List (Nat×(Nat×Nat)×Nat×Nat)}
  (hLoop:z1 doGate unRet binRet startA entries s0=some sEnd) :
  (∀ a,a < entries.length->unRet≠0 ->
   ∃ sA sB,
    let e:=entries.getD a (0,(0,0),0,0)
    doGate (startA+a) (startA+a) e.1 e.1 e.2.1 e.2.1 e.2.2.1 e.2.2.2 e.2.2.1 e.2.2.2 2 unRet sA=some sB) /\
  (∀ a b,a < b->b < entries.length ->
   ∃ sA sB sC,
    let ea:=entries.getD a (0,(0,0),0,0)
    let eb:=entries.getD b (0,(0,0),0,0)
    doGate (startA+a) (startA+b) ea.1 eb.1 ea.2.1 eb.2.1 ea.2.2.1 ea.2.2.2 eb.2.2.1 eb.2.2.2 0 binRet sA=some sB /\
    doGate (startA+a) (startA+b) ea.1 eb.1 ea.2.1 eb.2.1 ea.2.2.1 ea.2.2.2 eb.2.2.1 eb.2.2.2 1 binRet sB=some sC):=by
 induction entries generalizing startA s0 with
 | nil=>constructor <;> (intro a;simp)
 | cons e rest ih =>
  obtain ⟨x,xs,cxN,cxT⟩:=e
  unfold z1 at hLoop
  split at hLoop
  . cases hLoop
  . rename_i s1 hu
    split at hLoop
    . cases hLoop
    . rename_i s2 hbLoop
      obtain ⟨ihU,ihB⟩:=ih hLoop
      constructor
      . intro a ha hun
        cases a with
        | zero =>
         have hnz:Nat.beq unRet 0=false:=i5 hun
         exact ⟨s0,s1,by simpa [hnz] using hu⟩
        | succ a =>
         obtain ⟨sA,sB,h⟩:=ihU a (by simpa using ha) hun
         exact ⟨sA,sB,by simpa [show startA+1+a=startA+(a+1) by omega] using h⟩
      . intro a b hab hb
        cases a with
        | zero =>
         cases b with
         | zero=>omega
         | succ b =>
          obtain ⟨sA,sB,sC,h0,h1⟩:=Fm hbLoop (off:=b) (by simpa using hb)
          exact ⟨sA,sB,sC,
           by simpa [show startA+1+b=startA+(b+1) by omega] using h0,
           by simpa [show startA+1+b=startA+(b+1) by omega] using h1⟩
        | succ a =>
         cases b with
         | zero=>omega
         | succ b =>
          obtain ⟨sA,sB,sC,h0,h1⟩:=ihB a b (by omega) (by simpa using hb)
          exact ⟨sA,sB,sC,
           by simpa [show startA+1+a=startA+(a+1) by omega,
                show startA+1+b=startA+(b+1) by omega] using h0,
           by simpa [show startA+1+a=startA+(a+1) by omega,
                show startA+1+b=startA+(b+1) by omega] using h1⟩
def x4 (mask goal:Nat) (chart:Option a9)
  (full:Nat) (ws:List Nat) (history:List (Nat×Nat×Nat))
  (pc0 pc1:Option c9) (restCuts:List c9)
  (extBits extMask:Nat)
  (bucket:List (Nat×Nat×Nat)) (hasLinkAB:Bool)
  (refFn:List (Nat×Nat×Nat)->Nat->Nat->List Nat->Bool)
  (cfuel a b op x y out:Nat)
  (keep:Nat) (kl kr:Bool) (restMask:Nat) (s:e6):Option e6 :=
 if !Nat.beq restMask full then
  some s
 else
  let rest:=k6 ws a b kl kr
  if hasLinkAB&&A (f0 a b op keep) (fun tok=>refFn bucket tok cfuel (a0 out rest)) then
   some s
  else
   match pc0 with
   | none =>
    if q9 mask goal chart false (cfuel,out::rest,(out,x,y)::history)
    then some s else none
   | some c0 =>
    if Nat.beq (s.1&&&1) 0 then
     if x2 cfuel a b kl kr out c0
     then H1 s 1 else none
    else if Nat.beq (s.1&&&2) 0 then
     match pc1 with
     | none=>none
     | some c1 =>
      if x2 cfuel a b kl kr out c1
      then H1 s 2 else none
    else
     let h:=(s.1>>>2)&&&extMask
     let ok :=
      if Nat.beq h 0 then
       q9 mask goal chart false (cfuel,out::rest,(out,x,y)::history)
      else
       match B9 restCuts (h - 1) with
       | none=>false
       | some pc=>x2 cfuel a b kl kr out pc
     if ok then H1 s (2+extBits) else none
def B1 (mask goal:Nat) (chart:Option a9)
  (full:Nat) (ws:List Nat) (history:List (Nat×Nat×Nat))
  (pc0 pc1:Option c9) (restCuts:List c9)
  (extBits extMask:Nat)
  (bucket:List (Nat×Nat×Nat)) (linkAM linkBM:Nat)
  (refFn:List (Nat×Nat×Nat)->Nat->Nat->List Nat->Bool)
  (cfuel nc1 nc2 nc3 tc1 tc2 tc3:Nat)
  (needN needT dM1 d0 dP1:Bool)
  (a b x y:Nat) (xs ys:Nat×Nat) (cxN cxT cyN cyT op retains:Nat) (s:e6):Option e6 :=
 A (I mask op x y) fun out =>
  if Nat.beq out 0||Nat.beq out mask||b4 out ws then some s
  else
   A (I full op xs.1 ys.1) fun up =>
    A (I full op xs.2 ys.2) fun down =>
     k5 (linkAM.testBit a&&linkBM.testBit b) fun hasLinkAB =>
      let go (brN brT:Nat):Option e6 :=
       let chk:=x4 mask goal chart full ws history
        pc0 pc1 restCuts extBits extMask bucket hasLinkAB refFn cfuel a b op x y out
       if Nat.beq op 2 then
        let r0:=if d0 then brT|||tc2|||(tc1^^^(tc1&&&cxT)) else brN|||nc2|||(nc1^^^(nc1&&&cxN))
        match chk 0 false true r0 s with
        | none=>none
        | some s1 =>
         if Nat.blt 1 retains then
          let r1:=if dP1 then brT|||tc2|||tc1 else brN|||nc2|||nc1
          chk 1 true true r1 s1
         else some s1
       else
        let r0:=if dM1 then brT|||(tc2^^^(tc2&&&cxT&&&cyT))|||(tc1^^^(tc1&&&(cxT|||cyT)))
             else brN|||(nc2^^^(nc2&&&cxN&&&cyN))|||(nc1^^^(nc1&&&(cxN|||cyN)))
        match chk 0 false false r0 s with
        | none=>none
        | some s1 =>
         if Nat.blt 1 retains then
          let r1:=if d0 then brT|||tc2|||(tc1^^^(tc1&&&cyT)) else brN|||nc2|||(nc1^^^(nc1&&&cyN))
          match chk 1 true false r1 s1 with
          | none=>none
          | some s2 =>
           if Nat.blt 2 retains then
            let r2:=if d0 then brT|||tc2|||(tc1^^^(tc1&&&cxT)) else brN|||nc2|||(nc1^^^(nc1&&&cxN))
            match chk 2 false true r2 s2 with
            | none=>none
            | some s3 =>
             if Nat.blt 3 retains then
              let r3:=if dP1 then brT|||tc2|||tc1 else brN|||nc2|||nc1
              chk 3 true true r3 s3
             else some s3
           else some s2
         else some s1
      if needN then
       A (nc3|||(up^^^down)) fun brN =>
        if needT then
         A (tc3|||(up&&&(down^^^full))) fun brT=>go brN brT
        else go brN 0
      else
       if needT then
        A (tc3|||(up&&&(down^^^full))) fun brT=>go 0 brT
       else go 0 0
def G6 (pcs:List c9)
  (k:Option c9->Option c9->List c9->Bool):Bool :=
 match pcs with
 | []=>k none none []
 | [c0]=>k (some c0) none []
 | c0::c1::rc=>k (some c0) (some c1) rc
theorem Df {mask target:Nat} {ws:List Nat} {pcs:List c9}
  {k:Option c9->Option c9->List c9->Bool}
  (hValid:∀ pc ∈ pcs,j1 mask target ws pc)
  (hRun:G6 pcs k=true) :
  ∃ pc0 pc1 rc,
   (∀ c,pc0=some c->j1 mask target ws c) /\
   (∀ c,pc1=some c->j1 mask target ws c) /\
   (∀ c ∈ rc,j1 mask target ws c) /\
   k pc0 pc1 rc=true:=by
 cases pcs with
 | nil =>
  exact ⟨none,none,[],(fun _ h=>by cases h),(fun _ h=>by cases h),(fun _ h=>by cases h),hRun⟩
 | cons c0 tl =>
  cases tl with
  | nil =>
   exact ⟨some c0,none,[],
    (fun _ h=>by cases h;exact hValid c0 List.mem_cons_self),
    (fun _ h=>by cases h),(fun _ h=>by cases h),hRun⟩
  | cons c1 rc =>
   exact ⟨some c0,some c1,rc,
    (fun _ h=>by cases h;exact hValid c0 List.mem_cons_self),
    (fun _ h=>by cases h;exact hValid c1 (List.mem_cons_of_mem _ List.mem_cons_self)),
    (fun _ hc=>hValid _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))),hRun⟩
def z7 (mask goal:Nat) (chart:Option a9)
  (cuts:List a2) (extBits extMask stream:Nat)
  (bucket:List (Nat×Nat×Nat))
  (refFn:List (Nat×Nat×Nat)->Nat->Nat->List Nat->Bool)
  (state:c5) (sample:(Nat×Nat))
  (tags:List (Nat×Nat)):Bool :=
 let (fuel,ws,history):=state
 A ws.length fun n =>
 k5 (Nat.beq (n - 1) fuel) fun dM1 =>
 k5 (Nat.beq n fuel) fun d0 =>
 k5 (Nat.beq (n+1) fuel) fun dP1 =>
 k5 (!dM1) fun needN =>
 k5 (dM1||d0||dP1) fun needT =>
 Nat.ble n 64&&!b4 goal ws &&
  F4 tags fun tags =>
   A (B sample.2) fun full =>
    let run (normal tight:Nat×Nat×Nat):Bool :=
     A (fuel - 1) fun cfuel =>
      l8 needN needT full ws tags fun entries =>
       A2 bucket 0 0 fun bucket linkAM linkBM =>
        B5 ws history cuts fun preCuts =>
         G6 preCuts fun pc0 pc1 restCuts =>
          let doGate:=B1 mask goal chart full
           ws history pc0 pc1 restCuts extBits extMask
           bucket linkAM linkBM refFn
           cfuel normal.1 normal.2.1 normal.2.2 tight.1 tight.2.1 tight.2.2
           needN needT dM1 d0 dP1
          let unRet:=if n > fuel then 0 else if d0 then 1 else 2
          let binRet:=if n > fuel then 1 else if d0 then 3 else 4
          (z1 doGate unRet binRet 0 entries (V3 stream)).isSome
    if needN then
     y1 false full tags fun normal =>
      if needT then y1 true full tags fun tight=>run normal tight
      else run normal (0,0,0)
    else
     if needT then y1 true full tags fun tight=>run (0,0,0) tight
     else run (0,0,0) (0,0,0)
def e7 (mask goal:Nat) (chart:Option a9)
  (nodeCuts:Nat->List a2) (extBits extMask:Nat) (streams:Array Nat)
  (count:Nat) (states:Nat->Option c5)
  (moves:Array x1)
  (buckets:Nat->List (Nat×Nat×Nat))
  (sample:(Nat×Nat)) (tags:Nat->List (Nat×Nat)) (i:Nat):Bool :=
 match states i with
 | none=>false
 | some (fuel,ws,history)=>r8 ws fun forced =>
   H2 mask forced &&
   z7 mask goal chart (nodeCuts i) extBits extMask (streams.getD i 0)
    (buckets (i+1)) (e4 count states moves)
    (fuel,forced,history) sample (tags i)
theorem Ce {ws:List Nat} {a b op keep out:Nat}
  (nd:ws.Nodup) (ha:a < ws.length) (hb:b < ws.length)
  (hLegal:(a=b/\op=2/\keep < 2)\/(a < b/\op < 2/\keep < 4))
  (hOut:out ∉ ws) :
  (a0 out (f4 ws op keep (ws.getD a 0) (ws.getD b 0))).length =
   e8 ws.length op keep:=by
 have hlenIns:(a0 out (f4 ws op keep (ws.getD a 0) (ws.getD b 0))).length =
   (f4 ws op keep (ws.getD a 0) (ws.getD b 0)).length+1:=by
  have hnd:(f4 ws op keep (ws.getD a 0) (ws.getD b 0)).Nodup :=
   p3 (p3 nd _ _) _ _
  have hnot:out ∉ f4 ws op keep (ws.getD a 0) (ws.getD b 0):=fun hm =>
   hOut (p5 nd (p5 (p3 nd _ _) hm).1).1
  have hcard:=List.toFinset_card_of_nodup (E9 hnd hnot)
  rw [B2,Finset.card_insert_of_notMem (by simpa [List.mem_toFinset] using hnot),
    List.toFinset_card_of_nodup hnd] at hcard
  exact hcard.symm
 rw [hlenIns]
 have hKeptEq:=T5 (keep:=keep) nd ha hb
  (hLegal.imp (fun h=>⟨h.1,h.2.1⟩) (fun h=>⟨h.1,h.2.1⟩))
 rw [← hKeptEq]
 unfold k6 e8
 have tbSmall:(0:Nat).testBit 0=false/\(0:Nat).testBit 1=false /\
   (1:Nat).testBit 0=true/\(1:Nat).testBit 1=false /\
   (2:Nat).testBit 0=false/\(2:Nat).testBit 1=true /\
   (3:Nat).testBit 0=true/\(3:Nat).testBit 1=true:=by decide
 rcases hLegal with ⟨rfl,rfl,hk⟩ | ⟨hab,hop,hk⟩
 . rcases (show keep=0\/keep=1 by omega) with rfl | rfl
   . simp only [tbSmall,beq_self_eq_true,Bool.true_or,Bool.false_eq_true,ite_true,ite_false,o7 ha]
     omega
   . simp only [tbSmall,beq_self_eq_true,Bool.true_or,ite_true]
     omega
 . have hop2:(op==2)=false:=i5 (by omega)
   rcases (show keep=0\/keep=1\/keep=2\/keep=3 by omega) with rfl | rfl | rfl | rfl
   . have hbl:=o7 hb
     have ha':a < (c8 b ws).length:=by omega
     simp only [tbSmall,hop2,Bool.false_or,Bool.false_eq_true,ite_false,o7 ha']
     omega
   . simp only [tbSmall,hop2,Bool.false_or,Bool.false_eq_true,ite_true,ite_false,o7 hb]
     omega
   . simp only [tbSmall,hop2,Bool.false_or,Bool.false_eq_true,ite_true,ite_false,o7 ha]
     omega
   . simp only [tbSmall,hop2,Bool.false_or,ite_true]
     omega
theorem Ch {mask goal:Nat} {chart:Option a9}
  {full:Nat}
  {ws:List Nat} {history:List (Nat×Nat×Nat)}
  {pc0 pc1:Option c9} {restCuts:List c9}
  {extBits extMask:Nat}
  {bucket:List (Nat×Nat×Nat)} {hasLinkAB:Bool}
  {refFn:List (Nat×Nat×Nat)->Nat->Nat->List Nat->Bool}
  {fuel a b op keep:Nat} {child:c5}
  {restMask:Nat} {s s':e6}
  (nd:ws.Nodup) (ha:a < ws.length) (hb:b < ws.length)
  (hLegal:(a=b/\op=2/\keep < 2)\/(a < b/\op < 2/\keep < 4))
  (masked:E mask goal) (chartOK:∀ c,chart=some c->d5 mask goal c)
  (hPc0:∀ c,pc0=some c->j1 mask goal ws c)
  (hPc1:∀ c,pc1=some c->j1 mask goal ws c)
  (hRestCuts:∀ c ∈ restCuts,j1 mask goal ws c)
  (viable:g8 mask goal child)
  (hNotStale:(I mask op (ws.getD a 0) (ws.getD b 0)==0 ||
   I mask op (ws.getD a 0) (ws.getD b 0)==mask ||
   ws.contains (I mask op (ws.getD a 0) (ws.getD b 0)))=false)
  (hChildForm:child=(fuel - 1,
   a0 (I mask op (ws.getD a 0) (ws.getD b 0)) (f4 ws op keep (ws.getD a 0) (ws.getD b 0)),
   (I mask op (ws.getD a 0) (ws.getD b 0),ws.getD a 0,ws.getD b 0)::history))
  (hEarly:(!Nat.beq restMask full)=false)
  (hChk:x4 mask goal chart full
   ws history pc0 pc1 restCuts extBits extMask bucket hasLinkAB refFn
   (fuel - 1) a b op
   (ws.getD a 0) (ws.getD b 0) (I mask op (ws.getD a 0) (ws.getD b 0))
   keep (keep.testBit 0) (op==2||keep.testBit 1) restMask s=some s') :
  refFn bucket (f0 a b op keep) child.1 child.2.1=true:=by
 let x:=ws.getD a 0
 let y:=ws.getD b 0
 let out:=I mask op x y
 let rest:=k6 ws a b (keep.testBit 0) (op==2||keep.testBit 1)
 have hLegalShort:(a=b/\op=2)\/(a < b/\op < 2) :=
  hLegal.imp (fun h=>⟨h.1,h.2.1⟩) (fun h=>⟨h.1,h.2.1⟩)
 have hKeptEq:rest=f4 ws op keep x y :=
  T5 (keep:=keep) nd ha hb hLegalShort
 have hDistinct:(a=b/\(op==2||keep.testBit 1)=true)\/a < b:=by
  rcases hLegalShort with ⟨rfl,rfl⟩ | ⟨hab,_⟩
  . exact Or.inl ⟨rfl,by simp⟩
  . exact Or.inr hab
 have hOutNotInWs:out ∉ ws:=by
  intro hmem
  have hc:ws.contains out=true:=List.contains_iff_mem.mpr hmem
  change (out==0||out==mask||ws.contains out)=false at hNotStale
  rw [hc] at hNotStale;simp at hNotStale
 have hUnsortedViable:g8 mask goal (fuel - 1,out::rest,(out,x,y)::history):=by
  rw [hChildForm] at viable
  obtain ⟨cnd,ck,ct,ccap,clive⟩:=viable
  have hSameSet:(out::rest).toFinset=(a0 out (f4 ws op keep x y)).toFinset:=by
   rw [hKeptEq];ext w;simp only [List.mem_toFinset,List.mem_cons,y2]
  have hRestNd:rest.Nodup:=by
   rw [hKeptEq];exact p3 (p3 nd _ _) _ _
  have hOutNotRest:out ∉ rest:=by
   intro hmem;rw [hKeptEq] at hmem
   exact hOutNotInWs (p5 nd (p5 (p3 nd _ _) hmem).1).1
  exact ⟨List.nodup_cons.mpr ⟨hOutNotRest,hRestNd⟩,ck,ct,ccap,by rwa [hSameSet]⟩
 unfold x4 at hChk
 rw [hEarly] at hChk
 simp only [Bool.false_eq_true,ite_false,O] at hChk
 have hLocOff:q9 mask goal chart false
   (fuel - 1,out::rest,(out,x,y)::history)=false :=
  R1 masked chartOK hUnsortedViable rfl
 dsimp only [out,x,y,rest] at hLocOff
 cases href:(hasLinkAB&&refFn bucket (f0 a b op keep) (fuel - 1)
   (a0 (I mask op (ws.getD a 0) (ws.getD b 0))
    (k6 ws a b (keep.testBit 0) (op==2||keep.testBit 1))))
 . rw [href] at hChk
   simp only [Bool.false_eq_true,ite_false] at hChk
   cases pc0 with
   | none=>rw [hLocOff] at hChk;cases hChk
   | some c0 =>
    dsimp only at hChk
    split at hChk
    . have h0:=E3 nd ha hb hDistinct (by rcases hLegalShort with ⟨_,h⟩ | ⟨_,h⟩ <;> omega) rfl (hPc0 c0 rfl) hUnsortedViable
      rw [h0] at hChk;cases hChk
    . split at hChk
      . cases pc1 with
        | none=>cases hChk
        | some c1 =>
         have h1:=E3 nd ha hb hDistinct (by rcases hLegalShort with ⟨_,h⟩ | ⟨_,h⟩ <;> omega) rfl (hPc1 c1 rfl) hUnsortedViable
         dsimp only at hChk;rw [h1] at hChk;cases hChk
      . split at hChk
        . rw [hLocOff] at hChk;cases hChk
        . cases hget:B9 restCuts (((s.1>>>2)&&&extMask) - 1) with
          | none=>simp [hget] at hChk
          | some pc =>
           have hpc:=E3 nd ha hb hDistinct (by rcases hLegalShort with ⟨_,h⟩ | ⟨_,h⟩ <;> omega) rfl (hRestCuts pc (El hget)) hUnsortedViable
           simp only [hget,hpc] at hChk;cases hChk
 . have hr2:=((Bool.and_eq_true _ _).mp href).2
   rw [hChildForm]
   dsimp only [out,x,y,rest] at hKeptEq
   change refFn bucket (f0 a b op keep) (fuel - 1)
    (a0 (I mask op (ws.getD a 0) (ws.getD b 0))
     (f4 ws op keep (ws.getD a 0) (ws.getD b 0)))=true
   rwa [hKeptEq] at hr2
theorem E4 {mask goal:Nat} {chart:Option a9}
  {sample:Nat×Nat}
  {ws:List Nat} {tags:List (Nat×Nat)} {history:List (Nat×Nat×Nat)}
  {pc0 pc1:Option c9} {restCuts:List c9}
  {extBits extMask:Nat}
  {bucket:List (Nat×Nat×Nat)} {linkAM linkBM:Nat}
  {refFn:List (Nat×Nat×Nat)->Nat->Nat->List Nat->Bool}
  {fuel nc1 nc2 nc3 tc1 tc2 tc3 a b op keep retains:Nat} {s sEnd:e6}
  {needN needT:Bool}
  {xs ys:Nat×Nat} {cxN cxT cyN cyT:Nat}
  {child:c5}
  (nd:ws.Nodup) (ha:a < ws.length) (hb:b < ws.length)
  (hLegal:(a=b/\op=2/\keep < 2)\/(a < b/\op < 2/\keep < 4))
  (hFuelPos:0 < fuel)
  (hkRet:keep < retains)
  (hRetBound:(op=2->ws.length<=fuel)/\(op < 2->keep > 0->ws.length<=fuel))
  (masked:E mask goal) (chartOK:∀ c,chart=some c->d5 mask goal c)
  (hSamp:m0 mask goal sample=true)
  (hTags:List.Forall₂ (g4 sample) ws tags)
  (hNeedN:needN=!(Nat.beq (ws.length - 1) fuel))
  (hNeedT:needT=(Nat.beq (ws.length - 1) fuel||Nat.beq ws.length fuel||Nat.beq (ws.length+1) fuel))
  (hXs:xs=tags.getD a (0,0)) (hYs:ys=tags.getD b (0,0))
  (hNorm:needN=true ->
   (nc1,nc2,nc3)=tags.foldr (fun tag acc=>g6 acc (Z false (B sample.2) tag)) (0,0,0) /\
   cxN=Z false (B sample.2) (tags.getD a (0,0)) /\
   cyN=Z false (B sample.2) (tags.getD b (0,0)))
  (hTight:needT=true ->
   (tc1,tc2,tc3)=tags.foldr (fun tag acc=>g6 acc (Z true (B sample.2) tag)) (0,0,0) /\
   cxT=Z true (B sample.2) (tags.getD a (0,0)) /\
   cyT=Z true (B sample.2) (tags.getD b (0,0)))
  (hPc0:∀ c,pc0=some c->j1 mask goal ws c)
  (hPc1:∀ c,pc1=some c->j1 mask goal ws c)
  (hRestCuts:∀ c ∈ restCuts,j1 mask goal ws c)
  (viable:g8 mask goal child)
  (hNotStale:(I mask op (ws.getD a 0) (ws.getD b 0)==0 ||
   I mask op (ws.getD a 0) (ws.getD b 0)==mask ||
   ws.contains (I mask op (ws.getD a 0) (ws.getD b 0)))=false)
  (hChildForm:child=(fuel - 1,
   a0 (I mask op (ws.getD a 0) (ws.getD b 0)) (f4 ws op keep (ws.getD a 0) (ws.getD b 0)),
   (I mask op (ws.getD a 0) (ws.getD b 0),ws.getD a 0,ws.getD b 0)::history))
  (hGate:B1 mask goal chart (B sample.2)
   ws history pc0 pc1 restCuts extBits extMask bucket linkAM linkBM refFn
   (fuel - 1) nc1 nc2 nc3 tc1 tc2 tc3
   needN needT (Nat.beq (ws.length - 1) fuel) (Nat.beq ws.length fuel) (Nat.beq (ws.length+1) fuel)
   a b (ws.getD a 0) (ws.getD b 0) xs ys cxN cxT cyN cyT op retains s=some sEnd) :
  refFn bucket (f0 a b op keep) child.1 child.2.1=true:=by
 have tbSmall:(0:Nat).testBit 0=false/\(0:Nat).testBit 1=false /\
   (1:Nat).testBit 0=true/\(1:Nat).testBit 1=false /\
   (2:Nat).testBit 0=false/\(2:Nat).testBit 1=true /\
   (3:Nat).testBit 0=true/\(3:Nat).testBit 1=true:=by decide
 have hOutNotInWs:I mask op (ws.getD a 0) (ws.getD b 0) ∉ ws:=by
  intro hmem
  have hc:ws.contains (I mask op (ws.getD a 0) (ws.getD b 0))=true :=
   List.contains_iff_mem.mpr hmem
  rw [hc] at hNotStale;simp at hNotStale
 have hNotStaleNat:(Nat.beq (I mask op (ws.getD a 0) (ws.getD b 0)) 0 ||
   Nat.beq (I mask op (ws.getD a 0) (ws.getD b 0)) mask ||
   b4 (I mask op (ws.getD a 0) (ws.getD b 0)) ws)=false:=by
  rw [t9,f3,f3];exact hNotStale
 subst hXs hYs
 unfold B1 at hGate
 simp only [O,x9,hNotStaleNat,Bool.false_eq_true,ite_false] at hGate
 let full:=B sample.2
 let up:=I full op (tags.getD a (0,0)).1 (tags.getD b (0,0)).1
 let down:=I full op (tags.getD a (0,0)).2 (tags.getD b (0,0)).2
 let brN0:=if needN then nc3|||(up^^^down) else 0
 let brT0:=if needT then tc3|||(up&&&(down^^^full)) else 0
 let hasL:=linkAM.testBit a&&linkBM.testBit b
 have hGate' :
   (let chk:=x4 mask goal chart full ws history
     pc0 pc1 restCuts extBits extMask bucket hasL refFn (fuel - 1) a b op
     (ws.getD a 0) (ws.getD b 0) (I mask op (ws.getD a 0) (ws.getD b 0))
    if Nat.beq op 2 then
     let r0:=if Nat.beq ws.length fuel then brT0|||tc2|||(tc1^^^(tc1&&&cxT))
          else brN0|||nc2|||(nc1^^^(nc1&&&cxN))
     match chk 0 false true r0 s with
     | none=>none
     | some s1 =>
      if Nat.blt 1 retains then
       let r1:=if Nat.beq (ws.length+1) fuel then brT0|||tc2|||tc1
            else brN0|||nc2|||nc1
       chk 1 true true r1 s1
      else some s1
    else
     let r0:=if Nat.beq (ws.length - 1) fuel then
           brT0|||(tc2^^^(tc2&&&cxT&&&cyT))|||(tc1^^^(tc1&&&(cxT|||cyT)))
          else brN0|||(nc2^^^(nc2&&&cxN&&&cyN))|||(nc1^^^(nc1&&&(cxN|||cyN)))
     match chk 0 false false r0 s with
     | none=>none
     | some s1 =>
      if Nat.blt 1 retains then
       let r1:=if Nat.beq ws.length fuel then brT0|||tc2|||(tc1^^^(tc1&&&cyT))
            else brN0|||nc2|||(nc1^^^(nc1&&&cyN))
       match chk 1 true false r1 s1 with
       | none=>none
       | some s2 =>
        if Nat.blt 2 retains then
         let r2:=if Nat.beq ws.length fuel then brT0|||tc2|||(tc1^^^(tc1&&&cxT))
              else brN0|||nc2|||(nc1^^^(nc1&&&cxN))
         match chk 2 false true r2 s2 with
         | none=>none
         | some s3 =>
          if Nat.blt 3 retains then
           let r3:=if Nat.beq (ws.length+1) fuel then brT0|||tc2|||tc1
                else brN0|||nc2|||nc1
           chk 3 true true r3 s3
          else some s3
        else some s2
      else some s1)=some sEnd:=by
  cases hnn:needN <;> cases hnt:needT <;>
   simp only [hnn,hnt,Bool.false_eq_true,ite_true,ite_false,O,brN0,brT0] at hGate ⊢ <;>
   exact hGate
 have hFinish:∀ (directed:Bool) (rm:Nat) (s0 s1:e6)
   (hC:x4 mask goal chart full ws history pc0 pc1 restCuts extBits extMask
    bucket hasL refFn (fuel - 1) a b op (ws.getD a 0) (ws.getD b 0)
    (I mask op (ws.getD a 0) (ws.getD b 0)) keep (keep.testBit 0) (op==2||keep.testBit 1) rm s0=some s1)
   (hDir:directed=true->e8 ws.length op keep=fuel)
   (hNeed:if directed then needT=true else needN=true)
   (hRm:rm =
    let brc:=if directed then brT0 else brN0
    let c1:=if directed then tc1 else nc1
    let c2:=if directed then tc2 else nc2
    let cx:=if directed then cxT else cxN
    let cy:=if directed then cyT else cyN
    let kl:=keep.testBit 0
    let kr:=op==2||keep.testBit 1
    if kl then (if kr then brc|||c2|||c1 else brc|||c2|||(c1^^^(c1&&&cy)))
    else (if kr then brc|||c2|||(c1^^^(c1&&&cx))
       else brc|||(c2^^^(c2&&&cx&&&cy))|||(c1^^^(c1&&&(cx|||cy))))),
   refFn bucket (f0 a b op keep) child.1 child.2.1=true:=by
  intro directed rm s0 s1 hC hDir hNeed hRm
  have hBase:=Cj (directed:=directed) masked hSamp nd ha hb hLegal hTags
   viable hChildForm (fun hd=>by
    rw [hChildForm]
    change (a0 (I mask op (ws.getD a 0) (ws.getD b 0))
     (f4 ws op keep (ws.getD a 0) (ws.getD b 0))).length=fuel - 1+1
    rw [Ce nd ha hb hLegal hOutNotInWs,hDir hd]
    omega)
  have hE:(!Nat.beq rm full)=false:=by
   rw [hRm]
   cases directed with
   | false =>
    simp only [Bool.false_eq_true,ite_false] at hNeed ⊢
    obtain ⟨hCnt,hcx,hcy⟩:=hNorm hNeed
    have hbr:brN0=(tags.foldr (fun tag acc=>g6 acc (Z false full tag)) (0,0,0)).2.2 |||
      Z false full (up,down):=by
     dsimp only [full];rw [← hCnt];simp [brN0,hNeed,Z]
    have hc1:nc1=(tags.foldr (fun tag acc=>g6 acc (Z false full tag)) (0,0,0)).1:=by
     dsimp only [full];rw [← hCnt]
    have hc2:nc2=(tags.foldr (fun tag acc=>g6 acc (Z false full tag)) (0,0,0)).2.1:=by
     dsimp only [full];rw [← hCnt]
    simpa only [hbr,hc1,hc2,hcx,hcy,full,up,down] using hBase
   | true =>
    simp only [ite_true] at hNeed ⊢
    obtain ⟨hCnt,hcx,hcy⟩:=hTight hNeed
    have hbr:brT0=(tags.foldr (fun tag acc=>g6 acc (Z true full tag)) (0,0,0)).2.2 |||
      Z true full (up,down):=by
     dsimp only [full];rw [← hCnt];simp [brT0,hNeed,Z,full]
    have hc1:tc1=(tags.foldr (fun tag acc=>g6 acc (Z true full tag)) (0,0,0)).1:=by
     dsimp only [full];rw [← hCnt]
    have hc2:tc2=(tags.foldr (fun tag acc=>g6 acc (Z true full tag)) (0,0,0)).2.1:=by
     dsimp only [full];rw [← hCnt]
    simpa only [hbr,hc1,hc2,hcx,hcy,full,up,down] using hBase
  exact Ch nd ha hb hLegal masked chartOK hPc0 hPc1 hRestCuts viable hNotStale hChildForm hE hC
 rcases hLegal with ⟨rfl,rfl,hk⟩ | ⟨hab,hop,hk⟩
 . simp only [Nat.beq_refl,ite_true] at hGate'
   have hLeF:ws.length<=fuel:=hRetBound.1 rfl
   have hNN:needN=true:=by rw [hNeedN];simp [i5 (show ws.length - 1≠fuel by omega)]
   split at hGate'
   . cases hGate'
   . rename_i s1 h0
     rcases (show keep=0\/keep=1 by omega) with rfl | rfl
     . exact hFinish (Nat.beq ws.length fuel) _ s s1
        (by simpa only [beq_self_eq_true,Bool.true_or,tbSmall] using h0)
        (fun hd=>by have:=Nat.beq_eq.mp hd;simp only [e8,beq_self_eq_true,Bool.true_or,Bool.false_eq_true,tbSmall,ite_true,ite_false];omega)
        (by cases hd:Nat.beq ws.length fuel <;> simp [hNeedT,hNN,hd])
        (by cases Nat.beq ws.length fuel <;> simp [tbSmall])
     . rw [Nat.blt_eq.mpr hkRet] at hGate';simp only [ite_true] at hGate'
       exact hFinish (Nat.beq (ws.length+1) fuel) _ s1 sEnd
        (by simpa only [beq_self_eq_true,Bool.true_or,tbSmall] using hGate')
        (fun hd=>by have:=Nat.beq_eq.mp hd;simp only [e8,beq_self_eq_true,Bool.true_or,tbSmall,ite_true];omega)
        (by cases hd:Nat.beq (ws.length+1) fuel <;> simp [hNeedT,hNN,hd])
        (by cases Nat.beq (ws.length+1) fuel <;> simp [tbSmall])
 . have hop2:Nat.beq op 2=false:=i5 (by omega)
   have hop2b:(op==2)=false:=hop2
   simp only [hop2,Bool.false_eq_true,ite_false] at hGate'
   split at hGate'
   . cases hGate'
   . rename_i s1 h0
     rcases (show keep=0\/keep=1\/keep=2\/keep=3 by omega) with rfl | rfl | rfl | rfl
     . exact hFinish (Nat.beq (ws.length - 1) fuel) _ s s1
        (by simpa only [hop2b,Bool.false_or,tbSmall] using h0)
        (fun hd=>by have:=Nat.beq_eq.mp hd;simp only [e8,hop2b,Bool.false_or,Bool.false_eq_true,tbSmall,ite_false];omega)
        (by cases hd:Nat.beq (ws.length - 1) fuel <;> simp [hNeedN,hNeedT,hd])
        (by cases Nat.beq (ws.length - 1) fuel <;> simp [tbSmall,hop2b])
     . have hLeF:=hRetBound.2 hop (by omega)
       have hNN:needN=true:=by rw [hNeedN];simp [i5 (show ws.length - 1≠fuel by omega)]
       rw [Nat.blt_eq.mpr (by omega:1 < retains)] at hGate';simp only [ite_true] at hGate'
       split at hGate';· cases hGate'
       rename_i s2 h1
       exact hFinish (Nat.beq ws.length fuel) _ s1 s2
        (by simpa only [hop2b,Bool.false_or,tbSmall] using h1)
        (fun hd=>by have:=Nat.beq_eq.mp hd;simp only [e8,hop2b,Bool.false_or,Bool.false_eq_true,tbSmall,ite_true,ite_false];omega)
        (by cases hd:Nat.beq ws.length fuel <;> simp [hNeedT,hNN,hd])
        (by cases Nat.beq ws.length fuel <;> simp [tbSmall,hop2b])
     . have hLeF:=hRetBound.2 hop (by omega)
       have hNN:needN=true:=by rw [hNeedN];simp [i5 (show ws.length - 1≠fuel by omega)]
       rw [Nat.blt_eq.mpr (by omega:1 < retains)] at hGate';simp only [ite_true] at hGate'
       split at hGate';· cases hGate'
       rw [Nat.blt_eq.mpr (by omega:2 < retains)] at hGate';simp only [ite_true] at hGate'
       split at hGate';· cases hGate'
       rename_i s3 h2
       exact hFinish (Nat.beq ws.length fuel) _ _ s3
        (by simpa only [hop2b,Bool.false_or,tbSmall] using h2)
        (fun hd=>by have:=Nat.beq_eq.mp hd;simp only [e8,hop2b,Bool.false_or,Bool.false_eq_true,tbSmall,ite_true,ite_false];omega)
        (by cases hd:Nat.beq ws.length fuel <;> simp [hNeedT,hNN,hd])
        (by cases Nat.beq ws.length fuel <;> simp [tbSmall,hop2b])
     . have hLeF:=hRetBound.2 hop (by omega)
       have hNN:needN=true:=by rw [hNeedN];simp [i5 (show ws.length - 1≠fuel by omega)]
       rw [Nat.blt_eq.mpr (by omega:1 < retains)] at hGate';simp only [ite_true] at hGate'
       split at hGate';· cases hGate'
       rw [Nat.blt_eq.mpr (by omega:2 < retains)] at hGate';simp only [ite_true] at hGate'
       split at hGate';· cases hGate'
       rw [Nat.blt_eq.mpr (by omega:3 < retains)] at hGate';simp only [ite_true] at hGate'
       exact hFinish (Nat.beq (ws.length+1) fuel) _ _ sEnd
        (by simpa only [hop2b,Bool.false_or,tbSmall] using hGate')
        (fun hd=>by have:=Nat.beq_eq.mp hd;simp only [e8,hop2b,Bool.false_or,tbSmall,ite_true];omega)
        (by cases hd:Nat.beq (ws.length+1) fuel <;> simp [hNeedT,hNN,hd])
        (by cases Nat.beq (ws.length+1) fuel <;> simp [tbSmall,hop2b])
theorem Ei {mask goal:Nat} {chart:Option a9}
  {cuts:List a2} {extBits extMask stream:Nat}
  {bucket:List (Nat×Nat×Nat)}
  {refFn:List (Nat×Nat×Nat)->Nat->Nat->List Nat->Bool}
  {state child:c5}
  {sample:(Nat×Nat)} {tags:List (Nat×Nat)} {a b op keep:Nat}
  (checked:z7 mask goal chart cuts extBits extMask stream bucket refFn state sample tags=true)
  (ha:a < state.2.1.length)
  (legal:(a=b/\op=2/\keep < 2) \/
   (a < b/\b < state.2.1.length/\op < 2/\keep < 4))
  (eval:e5 mask (f0 a b op keep) state=some child)
  (masked:E mask goal) (chartOK:∀ c,chart=some c->d5 mask goal c)
  (hSamp:m0 mask goal sample=true)
  (hTags:List.Forall₂ (g4 sample) state.2.1 tags)
  (hKnown:j5 cuts)
  (hCutsValid:∀ c ∈ cuts,mask&&&c.1=c.1/\goal&&&c.1=c.2.2.2 /\
   c.2.2.2≠0/\c.2.2.2≠c.1)
  (viable:g8 mask goal child) (nd:state.2.1.Nodup) :
  refFn bucket (f0 a b op keep) child.1 child.2.1=true:=by
 have fuelPos:0 < state.1:=by
  obtain ⟨f,w,h⟩:=state
  change 0 < f
  by_contra hf
  have hf0:f=0:=by omega
  simp [e5,hf0] at eval
 obtain ⟨fuel,ws,history⟩:=state
 dsimp only at ha legal eval nd fuelPos hTags
 have hLenEq:ws.length=tags.length:=hTags.length_eq
 have hbLt:b < ws.length:=by
  rcases legal with ⟨rfl,_,_⟩ | ⟨_,hb,_,_⟩ <;> omega
 have hopLt:op < 3:=by
  rcases legal with ⟨_,rfl,_⟩ | ⟨_,_,hop,_⟩ <;> omega
 have hkLt:keep < 4:=by
  rcases legal with ⟨_,_,hk⟩ | ⟨_,_,_,hk⟩ <;> omega
 have narrow:B7 ws.length fuel (f0 a b op keep)=false:=by
  apply Bool.eq_false_iff.mpr
  intro h
  have tooMany:=Ey eval h
  obtain ⟨cnd,ck,ct,ccap,clive⟩:=viable
  have card:=(l9 clive).2
  rw [List.toFinset_card_of_nodup cnd] at card
  omega
 have tbSmall:(0:Nat).testBit 0=false/\(0:Nat).testBit 1=false /\
   (1:Nat).testBit 0=true/\(1:Nat).testBit 1=false /\
   (2:Nat).testBit 0=false/\(2:Nat).testBit 1=true /\
   (3:Nat).testBit 0=true/\(3:Nat).testBit 1=true:=by decide
 unfold z7 at checked
 simp only [O,x9,Dv,Bool.and_eq_true,Nat.ble_eq] at checked
 set dM1:=Nat.beq (ws.length - 1) fuel
 set d0:=Nat.beq ws.length fuel
 set dP1:=Nat.beq (ws.length+1) fuel
 set needN:=!dM1
 set needT:=dM1||d0||dP1
 set full:=B sample.2
 obtain ⟨⟨hWidth,_⟩,hRunBranch⟩:=checked
 let normVal:=if needN then tags.foldr (fun tag acc=>g6 acc (Z false full tag)) (0,0,0) else (0,0,0)
 let tightVal:=if needT then tags.foldr (fun tag acc=>g6 acc (Z true full tag)) (0,0,0) else (0,0,0)
 have hBktRun:A2 bucket 0 0 (fun bucket linkAM linkBM =>
   B5 ws history cuts (fun preCuts =>
    G6 preCuts (fun pc0 pc1 restCuts =>
     let doGate:=B1 mask goal chart full
      ws history pc0 pc1 restCuts extBits extMask
      bucket linkAM linkBM refFn
      (fuel - 1) normVal.1 normVal.2.1 normVal.2.2 tightVal.1 tightVal.2.1 tightVal.2.2
      needN needT dM1 d0 dP1
     let unRet:=if ws.length > fuel then 0 else if d0 then 1 else 2
     let binRet:=if ws.length > fuel then 1 else if d0 then 3 else 4
     (z1 doGate unRet binRet 0 (l0 needN needT full ws tags) (V3 stream)).isSome)))=true:=by
  cases hnn:needN <;> cases hnt:needT <;>
   simp only [hnn,hnt,Bool.false_eq_true,ite_true,ite_false,Du,
    O,Ek,normVal,tightVal] at hRunBranch ⊢ <;>
   exact hRunBranch
 obtain ⟨linkAM,linkBM,hPreRun⟩:=Cm hBktRun
 obtain ⟨preCuts,hPreValid,hUnpackRun⟩:=Dl hKnown hCutsValid hPreRun
 obtain ⟨pc0,pc1,restCuts,hPc0,hPc1,hRestCuts,hLoop⟩:=Df hPreValid hUnpackRun
 have hEntLen:(l0 needN needT full ws tags).length=ws.length :=
  Dn needN needT full ws tags
 have fields:=Di (mask:=mask) (state:=(fuel,ws,history))
  (a:=a) (b:=b) (op:=op) (keep:=keep) (by omega) hopLt hkLt
 have direct:=fields.trans eval
 have hChildEq :
   let x:=ws.getD a 0
   let y:=ws.getD b 0
   let out:=I mask op x y
   (out==0||out==mask||ws.contains out)=false /\
   child=(fuel - 1,a0 out (f4 ws op keep x y),(out,x,y)::history):=by
  dsimp only
  unfold T4 at direct
  dsimp only at direct
  have hbad:(fuel==0||b>=ws.length ||
    (if op==2 then a != b||keep>=2 else a>=b))=false:=by
   rcases legal with ⟨rfl,rfl,hk⟩ | ⟨hab,hb,hop,_⟩
   . have:fuel≠0:=by omega
     have:¬a>=ws.length:=by omega
     have:¬keep>=2:=by omega
     simp_all
   . have:fuel≠0:=by omega
     have:¬b>=ws.length:=by omega
     have:op≠2:=by omega
     have:¬a>=b:=by omega
     simp_all
  simp only [hbad,Bool.false_eq_true,ite_false] at direct
  cases hst:(I mask op (ws.getD a 0) (ws.getD b 0)==0 ||
    I mask op (ws.getD a 0) (ws.getD b 0)==mask ||
    ws.contains (I mask op (ws.getD a 0) (ws.getD b 0)))
  . simp only [hst,Bool.false_eq_true,ite_false,Option.some.injEq] at direct
    exact ⟨rfl,direct.symm⟩
  . simp only [hst,ite_true] at direct
    cases direct
 obtain ⟨hNotStale,hChildForm⟩:=hChildEq
 obtain ⟨sEnd,hLoopSome⟩:=Option.isSome_iff_exists.mp hLoop
 obtain ⟨hLoopU,hLoopB⟩:=Fl (startA:=0) hLoopSome
 have hEa:=T7 needN needT full hLenEq ha
 have hEb:=T7 needN needT full hLenEq hbLt
 rcases legal with ⟨rfl,rfl,hk⟩ | ⟨hab,hb,hop,hk⟩
 . have hfit:e8 ws.length 2 keep<=fuel:=by
    obtain ⟨ke,oe,_,_⟩:=x7 (a:=a) (by omega:a < 64) (by decide:2 < 3) hkLt
    have h:e8 ws.length 2 keep<=fuel - 1+1:=by
     simpa [B7,ke,oe] using narrow
    omega
   have hLeF:ws.length<=fuel:=by
    simp only [e8,beq_self_eq_true,Bool.true_or,ite_true,Nat.sub_zero] at hfit
    rcases (show keep=0\/keep=1 by omega) with rfl | rfl <;> simp [tbSmall] at hfit <;> omega
   have hkRet:keep < (if ws.length > fuel then 0 else if d0 then 1 else 2):=by
    simp only [e8,beq_self_eq_true,Bool.true_or,ite_true,Nat.sub_zero] at hfit
    split
    . omega
    . split
      . have hwf:ws.length=fuel:=Nat.beq_eq.mp ‹_›
        rcases (show keep=0\/keep=1 by omega) with rfl | rfl <;> simp [tbSmall] at hfit <;> omega
      . exact hk
   obtain ⟨sA,sB,hg⟩:=hLoopU a (by omega) (by omega)
   simp only [Nat.zero_add,hEa] at hg
   exact E4 nd ha ha (Or.inl ⟨rfl,rfl,hk⟩) fuelPos hkRet
    ⟨fun _=>hLeF,fun h=>by omega⟩
    masked chartOK hSamp hTags rfl rfl rfl rfl
    (fun hn=>by have hn':needN=true:=hn;simp [normVal,hn',full])
    (fun ht=>by have ht':needT=true:=ht;simp [tightVal,ht',full])
    hPc0 hPc1 hRestCuts viable hNotStale hChildForm hg
 . have hfit:e8 ws.length op keep<=fuel:=by
    obtain ⟨ke,oe,_,_⟩:=x7 (a:=a) (by omega:b < 64) hopLt hkLt
    have hop2:(op==2)=false:=i5 (by omega)
    have h:e8 ws.length op keep<=fuel - 1+1:=by
     simpa [B7,ke,oe,hop2] using narrow
    omega
   have hRetB:keep > 0->ws.length<=fuel:=by
    intro hkp
    have hop2:(op==2)=false:=i5 (by omega)
    simp only [e8,hop2,Bool.false_or] at hfit
    rcases (show keep=1\/keep=2\/keep=3 by omega) with rfl | rfl | rfl <;>
     simp [tbSmall] at hfit <;> omega
   have hkRet:keep < (if ws.length > fuel then 1 else if d0 then 3 else 4):=by
    have hop2:(op==2)=false:=i5 (by omega)
    simp only [e8,hop2,Bool.false_or] at hfit
    have hlen:2<=ws.length:=by omega
    split
    . rcases (show keep=0\/keep=1\/keep=2\/keep=3 by omega) with rfl | rfl | rfl | rfl <;>
       simp [tbSmall] at hfit <;> omega
    . split
      . have hwf:ws.length=fuel:=Nat.beq_eq.mp ‹_›
        rcases (show keep=0\/keep=1\/keep=2\/keep=3 by omega) with rfl | rfl | rfl | rfl <;>
         simp [tbSmall] at hfit <;> omega
      . exact hk
   obtain ⟨sA,sB,sC,hg0,hg1⟩:=hLoopB a b hab (by omega)
   cases op with
   | zero =>
    simp only [Nat.zero_add,hEa,hEb] at hg0
    exact E4 nd ha hb (Or.inr ⟨hab,hop,hk⟩) fuelPos hkRet
     ⟨fun h=>by omega,fun _=>hRetB⟩
     masked chartOK hSamp hTags rfl rfl rfl rfl
     (fun hn=>by have hn':needN=true:=hn;simp [normVal,hn',full])
     (fun ht=>by have ht':needT=true:=ht;simp [tightVal,ht',full])
     hPc0 hPc1 hRestCuts viable hNotStale hChildForm hg0
   | succ o =>
    cases o with
    | zero =>
     simp only [Nat.zero_add,hEa,hEb] at hg1
     exact E4 nd ha hb (Or.inr ⟨hab,hop,hk⟩) fuelPos hkRet
      ⟨fun h=>by omega,fun _=>hRetB⟩
      masked chartOK hSamp hTags rfl rfl rfl rfl
      (fun hn=>by have hn':needN=true:=hn;simp [normVal,hn',full])
      (fun ht=>by have ht':needT=true:=ht;simp [tightVal,ht',full])
      hPc0 hPc1 hRestCuts viable hNotStale hChildForm hg1
    | succ _=>omega
theorem Ds {mask goal:Nat} {width fuel count:Nat}
  {stock:List Nat} {chart:Option a9}
  {nodeCuts:Nat->List a2} {extBits extMask:Nat} {streams:Array Nat}
  {forest:(Nat->Nat×Nat)} {moves:Array x1}
  {buckets:Nat->List (Nat×Nat×Nat)} {sample:(Nat×Nat)}
  {root:List (Nat×(Nat×Nat))}
  (maskBounds:E (B width) mask)
  (goalMask:E mask goal)
  (chartOK:∀ c,chart=some c->d5 mask goal c)
  (hSamp:m0 mask goal sample=true)
  (hRootTags:e9 sample stock root)
  (hNodeKnown:∀ i,j5 (nodeCuts i))
  (hNodeCutsValid:∀ i,∀ c ∈ nodeCuts i,mask&&&c.1=c.1 /\
   goal&&&c.1=c.2.2.2/\c.2.2.2≠0/\c.2.2.2≠c.1)
  (autos:p4 mask goal width moves)
  (verified:N 0 count (e7 mask goal chart nodeCuts extBits extMask streams count
   (d3 mask stock fuel forest) moves buckets sample
   (d9 mask sample.2 root fuel forest))=true) :
  ∀ cap i saved,i < count->u0 mask stock fuel forest i=some saved ->
   saved.1=cap->∀ k t,k<=cap->¬LiveWord mask goal k t saved.2.1.toFinset:=by
 have hTF:d3 mask stock fuel forest=u0 mask stock fuel forest :=
  funext (S7 mask stock fuel forest)
 have hTTF:d9 mask sample.2 root fuel forest=v1 mask sample.2 root fuel forest :=
  funext (Co mask sample.2 root fuel forest)
 rw [hTF,hTTF] at verified
 intro cap
 induction cap using Nat.strong_induction_on with
 | ind cap ih =>
  intro i s iBound stateEq sFuel k t kBound live
  rcases s with ⟨remaining,words,history⟩
  let s:c5:=(remaining,words,history)
  let states:=u0 mask stock fuel forest
  change states i=some s at stateEq
  have checked:=y8 verified (Nat.zero_le i) (by simpa using iBound)
  change e7 mask goal chart nodeCuts extBits extMask streams count states moves buckets sample
   (v1 mask sample.2 root fuel forest) i=true at checked
  simp only [e7,stateEq,A4,Bool.and_eq_true] at checked
  obtain ⟨nd,masked⟩:=Ej checked.1
  have ok:=checked.2
  have viable:g8 mask goal s:=⟨nd,k,t,sFuel ▸ kBound,live⟩
  have hTagsI:=Cw goalMask hSamp hRootTags stateEq
  have scanned:=ok
  unfold z7 at scanned
  simp only [O,x9,Bool.and_eq_true,Nat.ble_eq] at scanned
  have wide:words.length<=64:=scanned.1.1
  have absent:=scanned.1.2
  rcases Fi wide viable with hit | ⟨child,possible,cv⟩
  . have hmem:b4 goal words=true:=W8.mpr hit
    change (!b4 goal words)=true at absent
    rw [hmem] at absent;simp at absent
  obtain ⟨a,b,op,keep,ha,legal,eval⟩:=possible
  have r:=Ei ok ha legal eval goalMask chartOK hSamp hTagsI (hNodeKnown i) (hNodeCutsValid i) cv nd
  have ⟨less,cm⟩:=Eh eval masked
  have below:child.1 < cap:=sFuel ▸ less
  obtain ⟨_,k',t',fits,clive⟩:=cv
  obtain ⟨j,dest,bound,restore,fuelEq,tail⟩ :=
   S4 maskBounds autos cm r clive
  exact ih child.1 below j dest bound restore fuelEq k' t' fits tail
def b6 (cm:Nat):List Nat->Nat
 | []=>0
 | w::ws=>(if Y cm w then 1 else 0)+2*b6 cm ws
theorem Ea (cm:Nat) (stock:List Nat):b6 cm stock < 2^stock.length:=by
 induction stock with
 | nil=>simp [b6]
 | cons w ws ih =>
  change (if Y cm w then 1 else 0)+2*b6 cm ws < 2^(ws.length+1)
  rw [Nat.pow_succ]
  cases Y cm w <;> simp <;> omega
theorem Cr (cm:Nat) (stock:List Nat) (token:Nat) :
  V cm (T stock token)=Q stock.length (token&&&b6 cm stock):=by
 induction stock generalizing token with
 | nil=>rfl
 | cons w ws ih =>
  have hbit0:(token&&&b6 cm (w::ws))&&&1 =
    if (token&&&1==0) then 0 else if Y cm w then 1 else 0:=by
   have hm:b6 cm (w::ws) % 2=if Y cm w then 1 else 0:=by
    change ((if Y cm w then 1 else 0)+2*b6 cm ws) % 2=_
    cases Y cm w <;> simp <;> omega
   rw [Nat.and_one_is_mod,Nat.and_one_is_mod]
   have htb:(token&&&b6 cm (w::ws)) % 2=(token % 2)&&&(b6 cm (w::ws) % 2):=by
    rw [← Nat.and_one_is_mod,← Nat.and_one_is_mod,← Nat.and_one_is_mod]
    apply Nat.eq_of_testBit_eq;intro i
    simp only [Nat.testBit_and]
    cases i with
    | zero=>simp
    | succ i=>simp [E7]
   rw [htb,hm]
   have ht2:token % 2=0\/token % 2=1:=by omega
   rcases ht2 with h0 | h1
   . rw [h0];simp
   . rw [h1];cases Y cm w <;> decide
  have hshr:(token&&&b6 cm (w::ws))>>>1=(token>>>1)&&&b6 cm ws:=by
   apply Nat.eq_of_testBit_eq;intro i
   simp only [Nat.testBit_shiftRight,Nat.testBit_and]
   have hm:(b6 cm (w::ws)).testBit (1+i)=(b6 cm ws).testBit i:=by
    change ((if Y cm w then 1 else 0)+2*b6 cm ws).testBit (1+i)=_
    rw [Nat.add_comm 1 i,Nat.testBit_succ]
    have hdiv:((if Y cm w then 1 else 0)+2*b6 cm ws)/2=b6 cm ws:=by
     cases Y cm w <;> simp <;> omega
    rw [hdiv]
   rw [hm]
  change V cm (if token&&&1==0 then T ws (token>>>1) else w::T ws (token>>>1)) =
   ((token&&&b6 cm (w::ws))&&&1)+Q ws.length ((token&&&b6 cm (w::ws))>>>1)
  rw [hbit0,hshr,← ih (token>>>1)]
  cases (token&&&1==0)
  . simp only [Bool.false_eq_true,ite_false]
    change (if Y cm w then V cm (T ws (token>>>1))+1 else V cm (T ws (token>>>1)))=_
    cases Y cm w <;> simp <;> omega
  . simp
def A9 (stock:List Nat) :
  List a2->(List (Nat×Nat)->Bool)->Bool
 | [],k=>k []
 | b::bs,k =>
  A (b6 b.1 stock) fun fm =>
   A9 stock bs fun rest=>k ((fm,b.2.2.1)::rest)
def i3 (fuel token:Nat) (rmasks:List (Nat×Nat)):Bool :=
 List.rec false (fun rm _ later =>
  Nat.blt (fuel - o5 (token&&&rm.1)) rm.2||later) rmasks
theorem Cx {mask goal:Nat} {stock:List Nat}
  {bounds:List a2} {k:List (Nat×Nat)->Bool}
  (hKnown:j5 bounds)
  (hValid:∀ b ∈ bounds,mask&&&b.1=b.1/\goal&&&b.1=b.2.2.2 /\
   b.2.2.2≠0/\b.2.2.2≠b.1)
  (hAvail:∀ b ∈ bounds,∀ w ∈ stock,K b.1 b.2.1 (w&&&b.1))
  (hRun:A9 stock bounds k=true) :
  ∃ rmasks,
   (∀ rm ∈ rmasks,∃ b ∈ bounds,rm.1=b6 b.1 stock/\rm.2=b.2.2.1) /\
   k rmasks=true:=by
 induction bounds generalizing k with
 | nil=>exact ⟨[],(fun _ h=>by cases h),hRun⟩
 | cons b bs ih =>
  unfold A9 at hRun
  simp only [O] at hRun
  have hKn':j5 bs:=fun x hx=>hKnown x (List.mem_cons_of_mem _ hx)
  have hVal':∀ c ∈ bs,mask&&&c.1=c.1/\goal&&&c.1=c.2.2.2 /\
    c.2.2.2≠0/\c.2.2.2≠c.1:=fun c hc=>hValid c (List.mem_cons_of_mem _ hc)
  have hAv':∀ c ∈ bs,∀ w ∈ stock,K c.1 c.2.1 (w&&&c.1) :=
   fun c hc=>hAvail c (List.mem_cons_of_mem _ hc)
  obtain ⟨rms,hrms,hk⟩:=ih hKn' hVal' hAv' hRun
  refine ⟨(b6 b.1 stock,b.2.2.1)::rms,?_,hk⟩
  intro rm hrm
  rcases List.mem_cons.mp hrm with rfl | htl
  . exact ⟨b,List.mem_cons_self,rfl,rfl⟩
  . obtain ⟨c,hc,h1,h2⟩:=hrms rm htl
    exact ⟨c,List.mem_cons_of_mem _ hc,h1,h2⟩
theorem Cg {mask goal fuel token:Nat}
  {stock:List Nat} {bounds:List a2} {rmasks:List (Nat×Nat)}
  (hLen:stock.length<=12) (hNd:stock.Nodup)
  (hKnown:j5 bounds)
  (hValid:∀ b ∈ bounds,mask&&&b.1=b.1/\goal&&&b.1=b.2.2.2 /\
   b.2.2.2≠0/\b.2.2.2≠b.1)
  (hAvail:∀ b ∈ bounds,∀ w ∈ stock,K b.1 b.2.1 (w&&&b.1))
  (hRms:∀ rm ∈ rmasks,∃ b ∈ bounds,rm.1=b6 b.1 stock/\rm.2=b.2.2.1)
  (hViable:g8 mask goal (l3 stock fuel token)) :
  i3 fuel token rmasks=false:=by
 induction rmasks with
 | nil=>rfl
 | cons rm rms ih =>
  change (Nat.blt (fuel - o5 (token&&&rm.1)) rm.2||i3 fuel token rms)=false
  rw [ih (fun x hx=>hRms x (List.mem_cons_of_mem _ hx)),Bool.or_false]
  apply Bool.eq_false_iff.mpr
  intro hlt
  have hlt':fuel - o5 (token&&&rm.1) < rm.2:=Nat.blt_eq.mp hlt
  obtain ⟨b,hb,hfm,hlo⟩:=hRms rm List.mem_cons_self
  obtain ⟨cm,cstock,b9,cgoal⟩:=b
  dsimp only at hfm hlo
  have hValB:=hValid _ hb
  dsimp only at hValB
  obtain ⟨hSub,hGoalEq,hNz,hNf⟩:=hValB
  obtain ⟨cNd,k,t,hkFuel,hLive⟩:=hViable
  change (T stock token).Nodup at cNd
  change k<=fuel at hkFuel
  change LiveWord mask goal k t (T stock token).toFinset at hLive
  have hPn:¬b0 cm goal:=by
   unfold b0;rw [hGoalEq];exact fun h=>h.elim hNz hNf
  obtain ⟨n,hn,hBuild⟩:=H0 hLive cm hSub hPn
  rw [← U3 cm cNd] at hn
  change n+V cm (T stock token)<=k at hn
  have hSupply:∀ w ∈ e0 cm (T stock token).toFinset,K cm cstock w:=by
   intro w hw
   simp only [e0,t6,Finset.mem_insert,Finset.mem_image,List.mem_toFinset] at hw
   rcases hw with rfl | rfl | ⟨v,hv,rfl⟩
   . exact Or.inl rfl
   . exact Or.inr (Or.inl rfl)
   . exact hAvail _ hb v ((x8 stock token).subset hv)
  obtain ⟨ys,hy,hBuilt,hAvGoal⟩:=F0 hBuild hSupply
  rw [hGoalEq] at hAvGoal
  have hEnough:b9<=ys.length:=hKnown _ hb ys hBuilt hAvGoal
  have hXlt:token&&&b6 cm stock < 2^stock.length :=
   Nat.lt_of_le_of_lt Nat.and_le_right (Ea cm stock)
  have hPow:2^stock.length<=4096:=by
   have:2^stock.length<=2^12:=Nat.pow_le_pow_right (by omega) hLen
   omega
  have hPop:o5 (token&&&b6 cm stock)=V cm (T stock token):=by
   rw [I9 (by omega),K9 hLen hXlt,Cr]
  rw [hfm,hlo,hPop] at hlt'
  omega
theorem Y2:∀ n {a b:Nat},(∀ i < n,a.testBit i=true->b.testBit i=true) ->
  Q n a<=Q n b
 | 0,_,_,_=>Nat.le_refl 0
 | n+1,a,b,h=>by
  change (a&&&1)+Q n (a>>>1)<=(b&&&1)+Q n (b>>>1)
  have h0:a&&&1<=b&&&1:=by
   have ha:(a&&&1)=0\/(a&&&1)=1:=by
    have:=Nat.and_le_right (n:=a) (m:=1);omega
   rcases ha with ha0 | ha1
   . omega
   . have hta:a.testBit 0=true:=by
      rw [Nat.testBit_zero,← Nat.and_one_is_mod,ha1];rfl
     have htb:=h 0 (by omega) hta
     rw [Nat.testBit_zero,← Nat.and_one_is_mod] at htb
     have hb1:b&&&1=1:=by
      have:=Nat.and_le_right (n:=b) (m:=1)
      cases hb0:(b&&&1==1) <;> simp_all <;> omega
     omega
  have htl:Q n (a>>>1)<=Q n (b>>>1):=by
   apply Y2 n
   intro i hi ha
   rw [Nat.testBit_shiftRight] at ha ⊢
   exact h (1+i) (by omega) ha
  omega
theorem R2 {fuel tok fullTok:Nat} {rmasks:List (Nat×Nat)}
  (hTokLt:tok < 4096) (hFullLt:fullTok < 4096)
  (hSub:∀ i < 12,tok.testBit i=true->fullTok.testBit i=true)
  (hClosed:i3 fuel tok rmasks=true) :
  i3 fuel fullTok rmasks=true:=by
 induction rmasks with
 | nil=>cases hClosed
 | cons rm rms ih =>
  change (Nat.blt (fuel - o5 (tok&&&rm.1)) rm.2||i3 fuel tok rms)=true at hClosed
  change (Nat.blt (fuel - o5 (fullTok&&&rm.1)) rm.2||i3 fuel fullTok rms)=true
  rw [Bool.or_eq_true] at hClosed ⊢
  rcases hClosed with h1 | h2
  . left
    have hlt:fuel - o5 (tok&&&rm.1) < rm.2:=Nat.blt_eq.mp h1
    have hT1:tok&&&rm.1 < 4096:=Nat.lt_of_le_of_lt Nat.and_le_left hTokLt
    have hT2:fullTok&&&rm.1 < 4096:=Nat.lt_of_le_of_lt Nat.and_le_left hFullLt
    rw [I9 hT1] at hlt
    rw [Nat.blt_eq,I9 hT2]
    have hle:Q 12 (tok&&&rm.1)<=Q 12 (fullTok&&&rm.1):=by
     apply Y2 12
     intro i hi hb
     rw [Nat.testBit_and,Bool.and_eq_true] at hb ⊢
     exact ⟨hSub i hi hb.1,hb.2⟩
    omega
  . exact Or.inr (ih h2)
def j0 (witnesses:List (Nat×Nat×Nat)) :
  List (Nat×(Nat×Nat))->(List (Bool×Nat×Nat)×Nat)
 | []=>([],0)
 | (w,u,d)::rest =>
  let (tail,suf):=j0 witnesses rest
  let cov:=u^^^d
  let isReq:=witnesses.any (fun e=>Nat.beq (f9 e) w)
  ((isReq,cov,suf)::tail,cov|||suf)
def A8 (witnesses:List (Nat×Nat×Nat)) :
  List (Nat×(Nat×Nat))->(List (Bool×Nat×Nat)->Nat->Bool)->Bool
 | [],k=>k [] 0
 | (w,u,d)::rest,k =>
  A (u^^^d) fun cov =>
   k5 (witnesses.any (fun e=>Nat.beq (f9 e) w)) fun isReq =>
    A8 witnesses rest fun tail suf =>
     A (cov|||suf) fun sufAll =>
      k ((isReq,cov,suf)::tail) sufAll
theorem Dm (witnesses:List (Nat×Nat×Nat)) (root:List (Nat×(Nat×Nat)))
  (k:List (Bool×Nat×Nat)->Nat->Bool) :
  A8 witnesses root k =
   k (j0 witnesses root).1 (j0 witnesses root).2:=by
 induction root generalizing k with
 | nil=>rfl
 | cons e rest ih =>
  obtain ⟨w,u,d⟩:=e
  unfold A8 j0
  simp only [O,x9,ih]
def x5 (fuel full:Nat) (rmasks:List (Nat×Nat))
  (leaf:Nat->Bool) :
  List (Bool×Nat×Nat)->Nat->Nat->Nat->Nat->Bool
 | [],tok,_,_,_=>leaf tok
 | (isReq,cov,sufAfter)::rest,tok,bit,chosenCov,len =>
  (A (tok|||bit) fun tok1 =>
   A (len+1) fun len1 =>
    (Nat.blt (fuel+1) len1||i3 fuel tok1 rmasks) ||
    A (chosenCov|||cov) fun cov1 =>
     x5 fuel full rmasks leaf rest tok1 (bit<<<1) cov1 len1) &&
  (isReq ||
   !Nat.beq (chosenCov|||sufAfter) full ||
   x5 fuel full rmasks leaf rest tok (bit<<<1) chosenCov len)
def f6 (mask goal:Nat) (chart:Option a9)
  (bounds:List a2) (witnesses:List (Nat×Nat×Nat))
  (reference:Nat->c5->Bool) (stock:List Nat) (fuel:Nat)
  (sample:Nat×Nat) (root:List (Nat×(Nat×Nat))):Bool :=
 A9 stock bounds fun rmasks =>
  A (B sample.2) fun full =>
   i3 fuel 0 rmasks ||
   A8 witnesses root fun items _ =>
    x5 fuel full rmasks
     (fun token =>
      let state:=l3 stock fuel token
      q9 mask goal chart false state||reference token state)
     items 0 1 0 0
theorem Cs {sample:Nat×Nat} {witnesses:List (Nat×Nat×Nat)}
  {ws:List Nat} {bank:List (Nat×(Nat×Nat))}
  (hBM:e9 sample ws bank) :
  (j0 witnesses bank).2 < 2^sample.2 /\
  ∀ (remTok idx:Nat),idx < sample.2 ->
   ∀ v ∈ T ws remTok,
    v.testBit ((a6 sample.1 18 idx)&&&511)≠v.testBit ((a6 sample.1 18 idx)>>>9) ->
    (j0 witnesses bank).2.testBit idx=true:=by
 induction hBM with
 | nil =>
  refine ⟨Nat.two_pow_pos _,fun _ _ _ _ hv=>by cases hv⟩
 | @cons w e ws ts he htl ih =>
  obtain ⟨rw,u,d⟩:=e
  obtain ⟨hrw,hTM⟩:=he
  have hcovLt:u^^^d < 2^sample.2:=Nat.xor_lt_two_pow hTM.2.1 hTM.2.2
  unfold j0
  dsimp only
  refine ⟨Nat.or_lt_two_pow hcovLt ih.1,?_⟩
  intro remTok idx hidx v hv hsep
  rw [Nat.testBit_or,Bool.or_eq_true]
  change v ∈ (if (remTok&&&1==0) then T ws (remTok>>>1) else w::T ws (remTok>>>1)) at hv
  cases hb:(remTok&&&1==0)
  . simp only [hb,Bool.false_eq_true,ite_false,List.mem_cons] at hv
    rcases hv with hvw | htlV
    . subst hvw
      left
      rw [Nat.testBit_xor,(hTM.1 idx hidx).1,(hTM.1 idx hidx).2]
      revert hsep
      cases v.testBit ((a6 sample.1 18 idx)&&&511) <;>
       cases v.testBit ((a6 sample.1 18 idx)>>>9) <;> decide
    . exact Or.inr (ih.2 (remTok>>>1) idx hidx v htlV hsep)
  . simp only [hb,ite_true] at hv
    exact Or.inr (ih.2 (remTok>>>1) idx hidx v hv hsep)
theorem Ci {fuel:Nat} {sample:Nat×Nat}
  {rmasks:List (Nat×Nat)} {witnesses:List (Nat×Nat×Nat)} {leaf:Nat->Bool}
  {fullTok:Nat}
  (hFullLt:fullTok < 4096)
  (hNoCut:i3 fuel fullTok rmasks=false) :
  ∀ {ws:List Nat} {bank:List (Nat×(Nat×Nat))} {remTok tok pos chosenCov len:Nat},
   e9 sample ws bank ->
   ws.Nodup ->
   remTok < 2^ws.length ->
   tok < 2^pos ->
   pos+ws.length<=12 ->
   tok|||(remTok<<<pos)=fullTok ->
   len+(T ws remTok).length<=fuel+1 ->
   (∀ x ∈ ws,witnesses.any (fun e=>Nat.beq (f9 e) x)=true->x ∈ T ws remTok) ->
   chosenCov < 2^sample.2 ->
   (∀ idx < sample.2,chosenCov.testBit idx=true \/
    ∃ v ∈ T ws remTok,
     v.testBit ((a6 sample.1 18 idx)&&&511)≠v.testBit ((a6 sample.1 18 idx)>>>9)) ->
   x5 fuel (B sample.2) rmasks leaf
    (j0 witnesses bank).1 tok (1<<<pos) chosenCov len=true ->
   leaf fullTok=true:=by
 intro ws
 induction ws with
 | nil =>
  intro bank remTok tok pos chosenCov len hBM _ hRemLt _ _ hEq _ _ _ _ hRun
  cases hBM with
  | nil =>
   have hr0:remTok=0:=by simp at hRemLt;omega
   subst hr0
   simp only [Nat.zero_shiftLeft,Nat.or_zero] at hEq
   subst hEq
   exact hRun
 | cons w ws ih =>
  intro bank remTok tok pos chosenCov len hBM hNd hRemLt hTokLt hPosLe hEq hLenLe hReq hCovLt hCov hRun
  cases hBM with
  | @cons _ e _ ts he htl =>
   obtain ⟨rw,u,d⟩:=e
   obtain ⟨hrw,hTM⟩:=he
   dsimp only at hrw hTM
   subst rw
   obtain ⟨hwNotIn,hWsNd⟩:=List.nodup_cons.mp hNd
   unfold j0 at hRun
   dsimp only at hRun
   unfold x5 at hRun
   rw [Bool.and_eq_true] at hRun
   have hShiftBit:(1<<<pos)<<<1=1<<<(pos+1):=by
    rw [← Nat.shiftLeft_add]
   have hRemShrLt:remTok>>>1 < 2^ws.length:=by
    rw [Nat.shiftRight_eq_div_pow,Nat.pow_one]
    simp only [List.length_cons,Nat.pow_succ] at hRemLt
    omega
   cases hbit:(remTok&&&1==0)
   ·
    have hRun1:=hRun.1
    simp only [O,Bool.or_eq_true] at hRun1
    have hremMod:remTok % 2=1:=by
     rw [← Nat.and_one_is_mod]
     have:=Nat.and_le_right (n:=remTok) (m:=1)
     have hne:remTok&&&1≠0:=fun h0=>by rw [h0] at hbit;cases hbit
     omega
    have hTok1Lt:tok|||(1<<<pos) < 2^(pos+1):=by
     apply Nat.or_lt_two_pow (Nat.lt_of_lt_of_le hTokLt (Nat.pow_le_pow_right (by decide) (by omega)))
     rw [Nat.shiftLeft_eq,Nat.one_mul]
     exact Nat.pow_lt_pow_right (by decide) (by omega)
    have hEq1:(tok|||(1<<<pos))|||((remTok>>>1)<<<(pos+1))=fullTok:=by
     rw [← hEq]
     apply Nat.eq_of_testBit_eq
     intro i
     simp only [Nat.testBit_or,Nat.testBit_shiftLeft]
     by_cases hlt:i < pos
     . have h2:¬(i>=pos+1):=by omega
       have h3:¬(i>=pos):=by omega
       simp [h2,h3]
     . by_cases heqp:i=pos
       . subst heqp
         have h2:¬(i>=i+1):=by omega
         have hr0:remTok.testBit 0=true:=by rw [Nat.testBit_zero,hremMod];rfl
         simp [h2,hr0]
       . have hge1:i>=pos+1:=by omega
         have hge0:i>=pos:=by omega
         have h1off:(1:Nat).testBit (i - pos)=false:=by
          have hs:i - pos=(i - pos - 1)+1:=by omega
          rw [hs];exact E7 _
         have hsub:i - pos=1+(i - (pos+1)):=by omega
         have hshr:(remTok>>>1).testBit (i - (pos+1))=remTok.testBit (i - pos):=by
          rw [Nat.testBit_shiftRight,← hsub]
         simp [hge1,hge0,h1off,hshr]
    have hTok1Sub:∀ i < 12,(tok|||(1<<<pos)).testBit i=true->fullTok.testBit i=true:=by
     intro i _ hi
     rw [← hEq1,Nat.testBit_or,hi];rfl
    have hTok1_4096:tok|||(1<<<pos) < 4096:=by
     have:2^(pos+1)<=2^12:=Nat.pow_le_pow_right (by decide) (by simp at hPosLe;omega)
     omega
    have hCut1:i3 fuel (tok|||(1<<<pos)) rmasks=false:=by
     cases hc:i3 fuel (tok|||(1<<<pos)) rmasks
     . rfl
     . have:=R2 hTok1_4096 hFullLt hTok1Sub hc
       rw [hNoCut] at this;cases this
    have hRwCons:T (w::ws) remTok=w::T ws (remTok>>>1):=by
     change (if (remTok&&&1==0) then T ws (remTok>>>1) else w::T ws (remTok>>>1))=_
     simp only [hbit,Bool.false_eq_true,ite_false]
    rw [hRwCons] at hLenLe hReq hCov
    have hLen1:len+1+(T ws (remTok>>>1)).length<=fuel+1:=by
     simp only [List.length_cons] at hLenLe;omega
    have hNoWide:Nat.blt (fuel+1) (len+1)=false:=by
     cases hb0:Nat.blt (fuel+1) (len+1)
     . rfl
     . have:=Nat.blt_eq.mp hb0;omega
    rcases hRun1 with hBad | hRun1
    . rw [hNoWide,hCut1] at hBad;simp at hBad
    have hReq1:∀ x ∈ ws,witnesses.any (fun e=>Nat.beq (f9 e) x)=true ->
      x ∈ T ws (remTok>>>1):=by
     intro x hx hrx
     have hmem:=hReq x (List.mem_cons_of_mem _ hx) hrx
     rcases List.mem_cons.mp hmem with rfl | htlM
     . exact False.elim (hwNotIn hx)
     . exact htlM
    have hCov1Lt:chosenCov|||(u^^^d) < 2^sample.2 :=
     Nat.or_lt_two_pow hCovLt (Nat.xor_lt_two_pow hTM.2.1 hTM.2.2)
    have hCov1:∀ idx < sample.2,(chosenCov|||(u^^^d)).testBit idx=true \/
      ∃ v ∈ T ws (remTok>>>1),
       v.testBit ((a6 sample.1 18 idx)&&&511)≠v.testBit ((a6 sample.1 18 idx)>>>9):=by
     intro idx hidx
     rcases hCov idx hidx with hc | ⟨v,hv,hsep⟩
     . left;rw [Nat.testBit_or,hc];rfl
     . rcases List.mem_cons.mp hv with rfl | htlV
       . left
         rw [Nat.testBit_or,Nat.testBit_xor,(hTM.1 idx hidx).1,(hTM.1 idx hidx).2]
         have hne:(v.testBit ((a6 sample.1 18 idx)&&&511) ^^
           v.testBit ((a6 sample.1 18 idx)>>>9))=true:=by
          revert hsep
          cases v.testBit ((a6 sample.1 18 idx)&&&511) <;>
           cases v.testBit ((a6 sample.1 18 idx)>>>9) <;> decide
         rw [hne,Bool.or_true]
       . exact Or.inr ⟨v,htlV,hsep⟩
    rw [hShiftBit] at hRun1
    exact ih htl hWsNd hRemShrLt hTok1Lt (by simp at hPosLe;omega) hEq1 hLen1 hReq1 hCov1Lt hCov1 hRun1
   ·
    have hRun0:=hRun.2
    have hRwSkip:T (w::ws) remTok=T ws (remTok>>>1):=by
     change (if (remTok&&&1==0) then T ws (remTok>>>1) else w::T ws (remTok>>>1))=_
     simp only [hbit,ite_true]
    rw [hRwSkip] at hLenLe hReq hCov
    have hNotReq:witnesses.any (fun e=>Nat.beq (f9 e) w)=false:=by
     cases hr:witnesses.any (fun e=>Nat.beq (f9 e) w)
     . rfl
     . have hmem:=hReq w List.mem_cons_self hr
       exact False.elim (hwNotIn ((x8 ws (remTok>>>1)).subset hmem))
    have hSuf:=Cs (witnesses:=witnesses) htl
    have hCovFull:chosenCov|||(j0 witnesses ts).2=B sample.2:=by
     apply Nat.eq_of_testBit_eq
     intro idx
     by_cases hidx:idx < sample.2
     . have hfm:(B sample.2).testBit idx=true:=by
        simp [B,Nat.testBit_two_pow_sub_one,hidx]
       rw [hfm,Nat.testBit_or]
       rcases hCov idx hidx with hc | ⟨v,hv,hsep⟩
       . simp [hc]
       . rw [hSuf.2 (remTok>>>1) idx hidx v hv hsep];simp
     . have hfm:(B sample.2).testBit idx=false:=by
        simp [B,Nat.testBit_two_pow_sub_one,hidx]
       have hlt:chosenCov|||(j0 witnesses ts).2 < 2^sample.2 :=
        Nat.or_lt_two_pow hCovLt hSuf.1
       have hrb:(chosenCov|||(j0 witnesses ts).2).testBit idx=false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
       rw [hfm,hrb]
    rw [hNotReq,hCovFull,Nat.beq_refl] at hRun0
    simp only [Bool.not_true,Bool.false_or] at hRun0
    have hremMod0:remTok % 2=0:=by
     rw [← Nat.and_one_is_mod];exact beq_iff_eq.mp hbit
    have hTokLt1:tok < 2^(pos+1) :=
     Nat.lt_of_lt_of_le hTokLt (Nat.pow_le_pow_right (by decide) (by omega))
    have hEq0:tok|||((remTok>>>1)<<<(pos+1))=fullTok:=by
     rw [← hEq]
     apply Nat.eq_of_testBit_eq
     intro i
     simp only [Nat.testBit_or,Nat.testBit_shiftLeft]
     by_cases hlt:i < pos
     . have h1:¬(i>=pos+1):=by omega
       have h2:¬(i>=pos):=by omega
       simp [h1,h2]
     . by_cases heqp:i=pos
       . subst heqp
         have h1:¬(i>=i+1):=by omega
         have hr0:remTok.testBit 0=false:=by rw [Nat.testBit_zero,hremMod0];rfl
         simp [h1,hr0]
       . have hge1:i>=pos+1:=by omega
         have hge0:i>=pos:=by omega
         have hsub:i - pos=1+(i - (pos+1)):=by omega
         have hshr:(remTok>>>1).testBit (i - (pos+1))=remTok.testBit (i - pos):=by
          rw [Nat.testBit_shiftRight,← hsub]
         simp [hge1,hge0,hshr]
    have hReq0:∀ x ∈ ws,witnesses.any (fun e=>Nat.beq (f9 e) x)=true ->
      x ∈ T ws (remTok>>>1):=fun x hx hrx=>hReq x (List.mem_cons_of_mem _ hx) hrx
    rw [hShiftBit] at hRun0
    exact ih htl hWsNd hRemShrLt hTokLt1 (by simp at hPosLe;omega) hEq0 hLenLe hReq0 hCovLt hCov hRun0
theorem Fb {mask goal:Nat} {width fuel count:Nat}
  {stock:List Nat} {chart:Option a9}
  {nodeCuts:Nat->List a2} {extBits extMask:Nat} {streams:Array Nat}
  {forest:(Nat->Nat×Nat)} {moves:Array x1}
  {buckets:Nat->List (Nat×Nat×Nat)} {sample:(Nat×Nat)}
  {root:List (Nat×(Nat×Nat))}
  {bounds:List a2} {witnesses:List (Nat×Nat×Nat)}
  (maskBounds:E (B width) mask)
  (goalMask:E mask goal) (proper:a5 mask goal)
  (chartOK:∀ c,chart=some c->d5 mask goal c)
  (hSamp:m0 mask goal sample=true)
  (hRootTags:o9 sample stock root=true)
  (autos:p4 mask goal width moves)
  (stockMasked:∀ w ∈ stock,E mask w) (stockNd:stock.Nodup)
  (hStockLen:stock.length<=12)
  (essential:witnesses.all (p6 mask goal stock)=true)
  (known:j5 bounds)
  (cutsValid:∀ b ∈ bounds,mask&&&b.1=b.1 /\
   goal&&&b.1=b.2.2.2/\b.2.2.2≠0/\b.2.2.2≠b.1)
  (cutsAvail:∀ b ∈ bounds,∀ w ∈ stock,K b.1 b.2.1 (w&&&b.1))
  (hNodeSub:∀ i,∀ b ∈ nodeCuts i,b ∈ bounds)
  (rootCheck:f6 mask goal chart bounds witnesses
   (fun t s=>e4 count (d3 mask stock fuel forest) moves (buckets 0) t s.1 s.2.1)
   stock fuel sample root=true)
  (nodeCheck:N 0 count (e7 mask goal chart nodeCuts extBits extMask streams
   count (d3 mask stock fuel forest) moves buckets sample
   (d9 mask sample.2 root fuel forest))=true) :
  M mask stock goal (fuel+1):=by
 have hTF:d3 mask stock fuel forest=u0 mask stock fuel forest :=
  funext (S7 mask stock fuel forest)
 rw [hTF] at rootCheck
 intro values build hit
 by_contra! small
 obtain ⟨k,t,S,hk,live,sub⟩:=S8 stockMasked build hit proper
 have included:S ⊆ stock.toFinset:=fun w hw=>List.mem_toFinset.mpr (sub w hw)
 obtain ⟨token,tokenBound,eq⟩:=Hv stock S
 rw [Finset.inter_eq_right.mpr included] at eq
 let state:=l3 stock fuel token
 have eq':state.2.1.toFinset=S:=eq
 have fits:k<=fuel:=by omega
 have v:g8 mask goal state:=⟨(x8 stock token).nodup stockNd,k,t,fits,by rwa [eq']⟩
 have hBM:=Cu hRootTags
 unfold f6 at rootCheck
 obtain ⟨rmasks,hRms,hRootBody⟩:=Cx known cutsValid cutsAvail rootCheck
 simp only [O,Dm,Bool.or_eq_true] at hRootBody
 have hCutOff:=Cg hStockLen stockNd known cutsValid cutsAvail hRms v
 have hTok4096:token < 4096:=by
  have:2^stock.length<=2^12:=Nat.pow_le_pow_right (by decide) hStockLen
  omega
 have hZeroCut:i3 fuel 0 rmasks=false:=by
  cases hz:i3 fuel 0 rmasks
  . rfl
  . have:=R2 (by decide) hTok4096 (fun i _ h=>by simp at h) hz
    rw [hCutOff] at this;cases this
 rcases hRootBody with h0 | hRootBody
 . rw [hZeroCut] at h0;cases h0
 have hLenLe:0+(T stock token).length<=fuel+1:=by
  have hc:=(l9 live).2
  have hndR:(T stock token).Nodup:=(x8 stock token).nodup stockNd
  have hcard:(T stock token).toFinset.card=(T stock token).length :=
   List.toFinset_card_of_nodup hndR
  have hseq:(T stock token).toFinset=S:=eq'
  rw [← hseq,hcard] at hc
  omega
 have hReqOk:∀ x ∈ stock,witnesses.any (fun e=>Nat.beq (f9 e) x)=true ->
   x ∈ T stock token:=by
  intro x _ hrx
  obtain ⟨e,heMem,hweq⟩:=List.any_eq_true.mp hrx
  have hw:f9 e=x:=Nat.beq_eq.mp hweq
  rw [← hw,← List.mem_toFinset]
  change f9 e ∈ state.2.1.toFinset
  rw [eq']
  exact R9 (List.all_eq_true.mp essential e heMem) sub live
 have hCovOk:∀ idx < sample.2,(0:Nat).testBit idx=true \/
   ∃ w ∈ T stock token,
    w.testBit ((a6 sample.1 18 idx)&&&511)≠w.testBit ((a6 sample.1 18 idx)>>>9):=by
  intro idx hidx
  right
  have hAt:=y8 hSamp (i:=idx) (Nat.zero_le _) (by simpa using hidx)
  simp only [Bool.and_eq_true] at hAt
  obtain ⟨⟨⟨⟨hp,hmn⟩,hgn⟩,_⟩,_⟩:=hAt
  by_contra! hall
  have hReject:F5 mask goal false (T stock token) [a6 sample.1 18 idx]=true:=by
   apply List.any_eq_true.mpr
   refine ⟨a6 sample.1 18 idx,List.mem_cons_self,?_⟩
   refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨
    Bool.and_eq_true_iff.mpr ⟨hp,hmn⟩,hgn⟩,List.all_eq_true.mpr ?_⟩
   intro w hw
   simp [hall w hw]
  have hOpen:=V1 (pairs:=[a6 sample.1 18 idx]) (directed:=false) goalMask
   (show LiveWord mask goal k t (T stock token).toFinset by
    change LiveWord mask goal k t state.2.1.toFinset;rwa [eq']) (fun h=>by cases h)
  exact Bool.noConfusion (hReject.symm.trans hOpen)
 have checked:=Ci (tok:=0) (pos:=0) (chosenCov:=0) (len:=0)
  hTok4096 hCutOff hBM stockNd tokenBound (by decide)
  (by omega) (by simp) hLenLe hReqOk (Nat.two_pow_pos _) hCovOk hRootBody
 have openRoot:=R1 goalMask chartOK v rfl
 change (q9 mask goal chart false state ||
  e4 count (u0 mask stock fuel forest) moves (buckets 0) token state.1 state.2.1)=true at checked
 simp only [openRoot,Bool.false_or] at checked
 have finish:=Ds maskBounds goalMask chartOK hSamp hBM
  (fun i b hb=>known b (hNodeSub i b hb))
  (fun i b hb=>cutsValid b (hNodeSub i b hb)) autos nodeCheck
 have still:LiveWord mask goal k t state.2.1.toFinset:=by rwa [eq']
 have stateMask:∀ w ∈ state.2.1,E mask w:=by
  intro w hw
  exact stockMasked _ ((x8 stock token).subset hw)
 obtain ⟨i,s,hi,restore,cap,plan⟩:=S4 maskBounds autos stateMask checked still
 exact finish fuel i s hi restore cap k t fits plan
theorem j7 {bs:List a2} {packed nodeW entryBits maxK:Nat} :
  ∀ i,∀ b ∈ i4 bs.toArray packed nodeW entryBits maxK i,b ∈ bs:=by
 intro i b hb
 simpa using Dc hb
theorem De {stock:List Nat} (h:(stock.dedup.length==stock.length)=true):stock.Nodup :=
 List.nodup_iff_length_dedup_eq.mpr (beq_iff_eq.mp h)
def f7 (m g width:Nat) (chart:Option a9) (sample:Nat×Nat)
  (st:List Nat) (root:List (Nat×(Nat×Nat)))
  (w:List (Nat×Nat×Nat)) (bs:List a2):Bool :=
 r8 st fun st' =>
  Nat.beq (m&&&B width) m&&Nat.beq (g&&&m) g &&
  (!Nat.beq g 0&&!Nat.beq g m)&&W5 m g chart &&
  m0 m g sample&&o9 sample st' root &&
  st'.all (fun x=>Nat.beq (x&&&m) x)&&Nat.beq st'.dedup.length st'.length &&
  Nat.ble st'.length 12&&w.all (p6 m g st') &&
  bs.all (fun b =>
   Nat.beq (m&&&b.1) b.1&&Nat.beq (g&&&b.1) b.2.2.2 &&
   !Nat.beq b.2.2.2 0&&!Nat.beq b.2.2.2 b.1 &&
   r8 b.2.1 fun csk =>
    st'.all (fun x=>A (x&&&b.1) fun v=>Nat.beq v 0||Nat.beq v b.1||b4 v csk))
theorem Cy {m g width:Nat} {chart:Option a9} {sample:Nat×Nat}
  {st:List Nat} {root:List (Nat×(Nat×Nat))}
  {w:List (Nat×Nat×Nat)} {bs:List a2}
  (h:f7 m g width chart sample st root w bs=true) :
  E (B width) m/\E m g/\a5 m g /\
  (∀ c,chart=some c->d5 m g c)/\m0 m g sample=true /\
  o9 sample st root=true/\(∀ x ∈ st,E m x)/\st.Nodup /\
  st.length<=12/\w.all (p6 m g st)=true /\
  (∀ b ∈ bs,m&&&b.1=b.1/\g&&&b.1=b.2.2.2/\b.2.2.2≠0/\b.2.2.2≠b.1) /\
  (∀ b ∈ bs,∀ x ∈ st,K b.1 b.2.1 (x&&&b.1)):=by
 unfold f7 at h
 rw [A4] at h
 have ⟨h1,hBs⟩:=(Bool.and_eq_true _ _).mp h
 have ⟨h2,hW⟩:=(Bool.and_eq_true _ _).mp h1
 have ⟨h3,hLen⟩:=(Bool.and_eq_true _ _).mp h2
 have ⟨h4,hNd⟩:=(Bool.and_eq_true _ _).mp h3
 have ⟨h5,hStM⟩:=(Bool.and_eq_true _ _).mp h4
 have ⟨h6,hRT⟩:=(Bool.and_eq_true _ _).mp h5
 have ⟨h7,hSmp⟩:=(Bool.and_eq_true _ _).mp h6
 have ⟨h8,hCh⟩:=(Bool.and_eq_true _ _).mp h7
 have ⟨h9,hPr⟩:=(Bool.and_eq_true _ _).mp h8
 have ⟨hM,hG⟩:=(Bool.and_eq_true _ _).mp h9
 have hPr':a5 m g:=by
  have ⟨h0,hm⟩:=(Bool.and_eq_true _ _).mp hPr
  exact ⟨fun e=>by simp [e] at h0,fun e=>by simp [e] at hm⟩
 have hBs1:∀ b ∈ bs,m&&&b.1=b.1/\g&&&b.1=b.2.2.2/\b.2.2.2≠0/\b.2.2.2≠b.1:=by
  intro b hb
  have hx:=List.all_eq_true.mp hBs b hb
  have ⟨hA,_⟩:=(Bool.and_eq_true _ _).mp hx
  have ⟨hB,h4'⟩:=(Bool.and_eq_true _ _).mp hA
  have ⟨hC,h3'⟩:=(Bool.and_eq_true _ _).mp hB
  have ⟨h1',h2'⟩:=(Bool.and_eq_true _ _).mp hC
  exact ⟨Nat.beq_eq.mp h1',Nat.beq_eq.mp h2',fun e=>by simp [e] at h3',fun e=>by simp [e] at h4'⟩
 have hBs2:∀ b ∈ bs,∀ x ∈ st,K b.1 b.2.1 (x&&&b.1):=by
  intro b hb x hx
  have hbb:=(Bool.and_eq_true _ _).mp (List.all_eq_true.mp hBs b hb)
  have hca:=hbb.2
  rw [A4] at hca
  have hcx:=List.all_eq_true.mp hca x hx
  rw [O] at hcx
  have hcx':d4 b.1 b.2.1 (x&&&b.1)=true:=by
   simpa only [d4,t9,f3,Bool.or_assoc] using hcx
  exact k3.mp hcx'
 exact ⟨Nat.beq_eq.mp hM,Nat.beq_eq.mp hG,hPr',Ew hCh,hSmp,hRT,
  R7 (by simpa only [f3] using hStM),
  De (by simpa only [f3] using hNd),
  Nat.ble_eq.mp hLen,hW,hBs1,hBs2⟩
theorem c7 {a b:Bool} (h:(a&&b)=true):a=true:=((Bool.and_eq_true _ _).mp h).1
theorem b3 {a b:Bool} (h:(a&&b)=true):b=true:=((Bool.and_eq_true _ _).mp h).2
theorem m6 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):a=true:=c7 (c7 h)
theorem m7 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):b=true:=b3 (c7 h)
theorem m8 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):c=true:=c7 (b3 h)
theorem k9 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):d=true:=b3 (b3 h)
def b7 (mask:Nat) (move:(List (List (Nat×Nat)×List (Nat×Nat)))) (word:Nat):Nat :=
 b8 move (word&&&mask)
def y0 (mask:Nat) (move:(List (List (Nat×Nat)×List (Nat×Nat)))):Nat->Nat->Bool :=
 Nat.rec (fun _=>true) (fun i next occupied =>
  if mask.testBit i then
   A (b8 move (2^i)) (fun col =>
    Nat.beq (col&&&occupied) 0&&A (occupied|||col) next)
  else next occupied)
theorem T6 (mask:Nat) (move:(List (List (Nat×Nat)×List (Nat×Nat)))):g3 (b7 mask move):=by
 apply T8 (F8 move)
 simpa using T2 mask 0
theorem F6 (mask:Nat) (move:(List (List (Nat×Nat)×List (Nat×Nat)))) (i:Nat) :
  b7 mask move (2^i)=if mask.testBit i then b8 move (2^i) else 0:=by
 have select:2^i&&&mask=if mask.testBit i then 2^i else 0:=by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases same:i=j
  . subst j
    simp only [Nat.testBit_and,Nat.testBit_two_pow,decide_true,Bool.true_and]
    cases mask.testBit i <;> simp
  . cases h:mask.testBit i <;> simp [Nat.testBit_and,Nat.testBit_two_pow,same,h]
 rw [b7,select]
 split
 . rfl
 . apply Nat.eq_of_testBit_eq
   intro j
   apply Bool.eq_iff_iff.mpr
   rw [F8]
   simp
theorem Ct {mask:Nat} {move:(List (List (Nat×Nat)×List (Nat×Nat)))} {n:Nat} {occupied:Nat}
  (ok:y0 mask move n occupied=true) :
  (∀ j < n,∀ b,(b7 mask move (2^j)).testBit b=true->occupied.testBit b=false) /\
  (∀ j < n,∀ k < n,∀ b,(b7 mask move (2^j)).testBit b=true ->
   (b7 mask move (2^k)).testBit b=true->j=k):=by
 induction n generalizing occupied with
 | zero=>simp
 | succ n ih =>
  let col:=b8 move (2^n)
  change (if mask.testBit n then A col (fun w =>
   Nat.beq (w&&&occupied) 0&&A (occupied|||w) (y0 mask move n))
   else y0 mask move n occupied)=true at ok
  cases active:mask.testBit n
  . simp [active,O] at ok
    obtain ⟨existing,unique⟩:=ih ok
    have dead:b7 mask move (2^n)=0:=by simp [F6,active]
    refine ⟨?_,?_⟩
    . intro j hj b h
      by_cases same:j=n
      . simp [same,dead] at h
      . exact existing j (by omega) b h
    . intro j hj k hk b a c
      by_cases e:j=n
      . simp [e,dead] at a
      by_cases e':k=n
      . simp [e',dead] at c
      exact unique j (by omega) k (by omega) b a c
  . simp only [active,ite_true,O,Bool.and_eq_true] at ok
    have disjoint:=Nat.beq_eq.mp ok.1
    obtain ⟨existing,unique⟩:=ih ok.2
    have colEq:b7 mask move (2^n)=col:=by simp [F6,active,col]
    have old {j b:Nat} (hj:j < n) (h:(b7 mask move (2^j)).testBit b=true) :
      occupied.testBit b=false/\col.testBit b=false:=by
     simpa [Nat.testBit_or,Bool.or_eq_false_iff] using existing j hj b h
    refine ⟨?_,?_⟩
    . intro j hj b h
      by_cases same:j=n
      . rw [same,colEq] at h
        have bit:=congrArg (fun w=>Nat.testBit w b) disjoint
        simpa [Nat.testBit_and,h] using bit
      . exact (old (by omega) h).1
    . intro j hj k hk b a c
      by_cases e:j=n
      . by_cases e':k=n
        . exact e.trans e'.symm
        . rw [e,colEq,(old (by omega) c).2] at a
          contradiction
      by_cases e':k=n
      . rw [e',colEq,(old (by omega) a).2] at c
        contradiction
      exact unique j (by omega) k (by omega) b a c
theorem Eo {mask:Nat} {move:(List (List (Nat×Nat)×List (Nat×Nat)))} {width:Nat}
  (bounded:E (B width) mask) (checked:y0 mask move width 0=true) :
  (∀ a b,b7 mask move (a&&&b)=b7 mask move a&&&b7 mask move b) /\
  (∀ a b,b7 mask move (a|||b)=b7 mask move a|||b7 mask move b) /\
  (∀ a b,b7 mask move (a^^^b)=b7 mask move a^^^b7 mask move b):=by
 let f:=b7 mask move
 have lin:=T6 mask move
 have uniq {j k i:Nat} (hj:(f (2^j)).testBit i=true) (hk:(f (2^k)).testBit i=true):j=k:=by
  have within {m:Nat} (a:(f (2^m)).testBit i=true):m < width:=by
   by_contra! big
   have eq:=congrArg (fun w=>Nat.testBit w m) bounded
   have zero:mask.testBit m=false:=by
    simpa [E,B,Nat.testBit_and,Nat.testBit_two_pow_sub_one,show ¬m < width by omega] using eq.symm
   simp [f,F6,zero] at a
  exact (Ct checked).2 j (within hj) k (within hk) i hj hk
 refine ⟨?_,?_,?_⟩
 . intro a b
   apply Nat.eq_of_testBit_eq;intro i
   apply Bool.eq_iff_iff.mpr
   rw [Nat.testBit_and,Bool.and_eq_true,lin,lin,lin]
   constructor
   . rintro ⟨j,hj,h⟩
     rw [Nat.testBit_and,Bool.and_eq_true] at hj
     exact ⟨⟨j,hj.1,h⟩,⟨j,hj.2,h⟩⟩
   . rintro ⟨⟨j,hj,q⟩,⟨k,hk,r⟩⟩
     have same:=uniq q r
     subst k
     exact ⟨j,by simp [Nat.testBit_and,hj,hk],q⟩
 . intro a b
   apply Nat.eq_of_testBit_eq;intro i
   apply Bool.eq_iff_iff.mpr
   rw [lin (a|||b) i,Nat.testBit_or,Bool.or_eq_true,lin a i,lin b i]
   simp only [Nat.testBit_or,Bool.or_eq_true]
   constructor
   . rintro ⟨j,(left | right),same⟩
     . exact Or.inl ⟨j,left,same⟩
     . exact Or.inr ⟨j,right,same⟩
   . rintro (⟨j,left,same⟩ | ⟨j,right,same⟩)
     . exact ⟨j,Or.inl left,same⟩
     . exact ⟨j,Or.inr right,same⟩
 . intro a b
   apply Nat.eq_of_testBit_eq;intro i
   have l:=lin a i
   have r:=lin b i
   have v:=lin (a^^^b) i
   cases pa:(f a).testBit i <;> cases pb:(f b).testBit i
   . rw [Nat.testBit_xor,pa,pb]
     apply Bool.eq_false_iff.mpr
     intro yes
     obtain ⟨j,hj,h⟩:=v.mp yes
     have disj:a.testBit j=true\/b.testBit j=true:=by
      rw [Nat.testBit_xor] at hj
      cases aj:a.testBit j <;> cases bj:b.testBit j <;> simp [aj,bj] at hj ⊢
     rcases disj with da | db
     . have:=l.mpr ⟨j,da,h⟩
       change (f a).testBit i=true at this
       simp [pa] at this
     . have:=r.mpr ⟨j,db,h⟩
       change (f b).testBit i=true at this
       simp [pb] at this
   . rw [Nat.testBit_xor,pa,pb]
     apply v.mpr
     obtain ⟨j,hj,h⟩:=r.mp pb
     have notA:a.testBit j=false:=Bool.eq_false_iff.mpr (fun yes=>by
      have:=l.mpr ⟨j,yes,h⟩
      change (f a).testBit i=true at this
      simp [pa] at this)
     exact ⟨j,by simp [Nat.testBit_xor,notA,hj],h⟩
   . rw [Nat.testBit_xor,pa,pb]
     apply v.mpr
     obtain ⟨j,hj,h⟩:=l.mp pa
     have notB:b.testBit j=false:=Bool.eq_false_iff.mpr (fun yes=>by
      have:=r.mpr ⟨j,yes,h⟩
      change (f b).testBit i=true at this
      simp [pb] at this)
     exact ⟨j,by simp [Nat.testBit_xor,hj,notB],h⟩
   . rw [Nat.testBit_xor,pa,pb]
     apply Bool.eq_false_iff.mpr
     intro yes
     obtain ⟨j,hj,h⟩:=v.mp yes
     obtain ⟨a',ha,q⟩:=l.mp pa
     obtain ⟨b',hb,r⟩:=r.mp pb
     have ea:=uniq h q
     have eb:=uniq h r
     rw [← ea] at ha
     rw [← eb] at hb
     simp [Nat.testBit_xor,ha,hb] at hj
def F7 (width mask goal oldMask oldGoal:Nat) (stock old:List Nat) (move:(List (List (Nat×Nat)×List (Nat×Nat)))):Bool :=
 Nat.beq (mask&&&B width) mask&&y0 mask move width 0 &&
  Nat.beq (b7 mask move mask) oldMask&&Nat.beq (b7 mask move goal) oldGoal &&
  stock.all (fun w=>d4 oldMask old (b7 mask move w))
theorem Ep {width mask goal oldMask oldGoal:Nat} {stock old:List Nat} {min:Nat}
  (move:(List (List (Nat×Nat)×List (Nat×Nat)))) (origin:M oldMask old oldGoal min)
  (ok:F7 width mask goal oldMask oldGoal stock old move=true) :
  M mask stock goal min:=by
 simp only [F7,Bool.and_eq_true,Nat.beq_eq] at ok
 obtain ⟨⟨⟨⟨bounded,unique⟩,masks⟩,goals⟩,supply⟩:=ok
 obtain ⟨andG,orG,xorG⟩:=Eo bounded unique
 have zero:b7 mask move 0=0:=by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [T6]
  simp
 apply Ih (b7 mask move) zero masks (fun w=>by rw [xorG,masks]) andG orG (T0 supply)
 rwa [goals]
def f8 (stages:Array (List (Nat×Nat)×List (Nat×Nat))) (indices:List Nat):(List (List (Nat×Nat)×List (Nat×Nat))) :=
 List.rec [] (fun i _ rest=>stages[i]?.getD ([],[])::rest) indices
def g9 {rows:Nat} (bank:List (BitVec rows)) (g:PEqualNP.CircuitLowerBounds.Gate) :
  BitVec rows :=
 let args:=g.inputs.map fun i=>bank.getD i 0
 match g.op with
 | PEqualNP.CircuitLowerBounds.GateOp.and=>args.foldr (·&&&·) (BitVec.allOnes rows)
 | PEqualNP.CircuitLowerBounds.GateOp.or=>args.foldr (·|||·) 0
 | PEqualNP.CircuitLowerBounds.GateOp.not=>~~~(args.headD 0)
 | _=>0
def l4 {rows:Nat} (bank:List (BitVec rows)) (g:PEqualNP.CircuitLowerBounds.Gate) :
  List (BitVec rows) :=
 bank++[g9 bank g]
theorem B8 {rows:Nat} (bank:List (BitVec rows)) (i:Nat) (k:Nat) :
  (bank.getD k 0).getLsbD i=(bank.map fun w=>w.getLsbD i).getD k false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 cases bank[k]? <;> simp
theorem Hq {rows:Nat} (xs:List (BitVec rows)) (i:Fin rows) :
  (xs.foldr (·&&&·) (BitVec.allOnes rows)).getLsbD i.val=(xs.map fun w=>w.getLsbD i.val).all id:=by
 induction xs with
 | nil=>simp [i.isLt]
 | cons a t ih=>simp only [List.foldr_cons,BitVec.getLsbD_and,List.map_cons,List.all_cons,id_eq,ih]
theorem Ig {rows:Nat} (xs:List (BitVec rows)) (i:Fin rows) :
  (xs.foldr (·|||·) 0).getLsbD i.val=(xs.map fun w=>w.getLsbD i.val).any id:=by
 induction xs with
 | nil=>simp
 | cons a t ih=>simp only [List.foldr_cons,BitVec.getLsbD_or,List.map_cons,List.any_cons,id_eq,ih]
theorem Gr {rows:Nat} (bank:List (BitVec rows)) (i:Fin rows)
  (g:PEqualNP.CircuitLowerBounds.Gate)
  (hop:g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
   PEqualNP.CircuitLowerBounds.GateOp.or,
   PEqualNP.CircuitLowerBounds.GateOp.not}:Set PEqualNP.CircuitLowerBounds.GateOp)) :
  (g9 bank g).getLsbD i.val =
   g.op.eval (g.inputs.map fun k=>(bank.map fun w=>w.getLsbD i.val).getD k false):=by
 obtain ⟨op,ins⟩:=g
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
 rcases hop with rfl | rfl | rfl
 . simp only [g9,PEqualNP.CircuitLowerBounds.GateOp.eval,Hq,List.map_map]
   congr 1
   apply List.map_congr_left
   intro k _
   exact B8 bank i.val k
 . simp only [g9,PEqualNP.CircuitLowerBounds.GateOp.eval,Ig,List.map_map]
   congr 1
   apply List.map_congr_left
   intro k _
   exact B8 bank i.val k
 . simp only [g9,PEqualNP.CircuitLowerBounds.GateOp.eval,BitVec.getLsbD_not,i.isLt,
    decide_true,Bool.true_and]
   cases ins with
   | nil=>simp
   | cons k _=>simp only [List.map_cons,List.headD_cons,B8]
theorem Fo {rows:Nat} (bank:List (BitVec rows)) (i:Fin rows)
  (gs:List PEqualNP.CircuitLowerBounds.Gate)
  (hfan:∀ g ∈ gs,g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
   PEqualNP.CircuitLowerBounds.GateOp.or,
   PEqualNP.CircuitLowerBounds.GateOp.not}:Set PEqualNP.CircuitLowerBounds.GateOp) /\
   g.inputs.length<=2) :
  (gs.foldl l4 bank).map (fun w=>w.getLsbD i.val) =
   gs.foldl (fun w g=>w++[g.op.eval (g.inputs.map fun k=>w.getD k false)])
    (bank.map fun w=>w.getLsbD i.val):=by
 induction gs generalizing bank with
 | nil=>rfl
 | cons g gs ih =>
  simp only [List.foldl_cons]
  have hstep:(l4 bank g).map (fun w=>w.getLsbD i.val) =
    (bank.map fun w=>w.getLsbD i.val) ++
     [g.op.eval (g.inputs.map fun k=>(bank.map fun w=>w.getLsbD i.val).getD k false)]:=by
   simp only [l4,List.map_append,List.map_cons,List.map_nil,
    Gr bank i g (hfan g List.mem_cons_self).1]
  rw [ih (l4 bank g) (fun g' hg'=>hfan g' (List.mem_cons_of_mem _ hg')),hstep]
theorem Fp {rows:Nat} (bank:List (BitVec rows))
  (g:PEqualNP.CircuitLowerBounds.Gate)
  (hop:g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
   PEqualNP.CircuitLowerBounds.GateOp.or,
   PEqualNP.CircuitLowerBounds.GateOp.not}:Set PEqualNP.CircuitLowerBounds.GateOp))
  (hlen:g.inputs.length<=2) :
  j3 (B rows) (bank.map BitVec.toNat) (g9 bank g).toNat:=by
 obtain ⟨op,ins⟩:=g
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
 have zeroAv:K (B rows) (bank.map BitVec.toNat) 0:=Or.inl rfl
 have maskAv:K (B rows) (bank.map BitVec.toNat) (B rows) :=
  Or.inr (Or.inl rfl)
 rcases hop with rfl | rfl | rfl
 . cases ins with
   | nil=>exact A5 (by simpa [g9,B] using maskAv)
   | cons a t =>
    cases t with
    | nil=>exact A5 (by simpa [g9] using r7 bank a)
    | cons b t =>
     cases t with
     | nil =>
      exact Or.inr ⟨_,_,r7 bank a,r7 bank b,
       Or.inl (by simp [g9,BitVec.toNat_and])⟩
     | cons c t=>simp at hlen
 . cases ins with
   | nil=>exact A5 (by simpa [g9] using zeroAv)
   | cons a t =>
    cases t with
    | nil=>exact A5 (by simpa [g9] using r7 bank a)
    | cons b t =>
     cases t with
     | nil =>
      exact Or.inr ⟨_,_,r7 bank a,r7 bank b,
       Or.inr (by simp [g9,BitVec.toNat_or])⟩
     | cons c t=>simp at hlen
 . cases ins with
   | nil=>exact Or.inl ⟨0,zeroAv,by simpa [g9] using Bo (0:BitVec rows)⟩
   | cons a _=>exact Or.inl ⟨_,r7 bank a,by simpa [g9] using Bo (bank.getD a 0)⟩
theorem Hr {rows:Nat} (bank:List (BitVec rows))
  (gs:List PEqualNP.CircuitLowerBounds.Gate)
  (hfan:∀ g ∈ gs,g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
   PEqualNP.CircuitLowerBounds.GateOp.or,
   PEqualNP.CircuitLowerBounds.GateOp.not}:Set PEqualNP.CircuitLowerBounds.GateOp) /\
   g.inputs.length<=2) :
  ∃ vs,vs.length=gs.length/\d7 (B rows) (bank.map BitVec.toNat) vs /\
   ∀ v ∈ gs.foldl l4 bank,v.toNat ∈ vs++bank.map BitVec.toNat:=by
 induction gs generalizing bank with
 | nil=>exact ⟨[],rfl,trivial,fun _ h=>List.mem_map_of_mem h⟩
 | cons g gs ih =>
  let v:=g9 bank g
  have hg:=hfan g List.mem_cons_self
  obtain ⟨xs,len,build,sub⟩:=ih (l4 bank g) (fun g' hg'=>hfan g' (List.mem_cons_of_mem _ hg'))
  have eq:(l4 bank g).map BitVec.toNat=bank.map BitVec.toNat++[v.toNat]:=by
   simp [l4,v]
  rw [eq] at build
  refine ⟨v.toNat::xs,by simp [len],⟨Fp bank g hg.1 hg.2,Eu ?_ build⟩,?_⟩
  . intro u hu;exact Or.inr (Or.inr (by simpa [or_comm] using hu))
  . intro u hu;have m:=sub u hu;rw [eq] at m
    simpa [List.mem_append,or_assoc,or_left_comm,or_comm] using m
def m3 (p:Nat->Bool):Nat->Nat->Bool
 | 0,s=>p s
 | k+1,s=>m3 p k s&&m3 p k (s+2^k)
theorem S3 {p:Nat->Bool} {k s i:Nat}
  (h:m3 p k s=true) (lo:s<=i) (hi:i < s+2^k):p i=true:=by
 induction k generalizing s with
 | zero =>
  have e:i=s:=by omega
  simpa [m3,e] using h
 | succ k ih =>
  simp only [m3,Bool.and_eq_true] at h
  by_cases hlt:i < s+2^k
  . exact ih h.1 lo hlt
  . exact ih h.2 (by omega) (by rw [Nat.pow_succ] at hi;omega)
theorem Gs {m1 m2 g1 g2 min:Nat} {b1 b2:List Nat}
  (hm:m1=m2) (hb:b1=b2) (hg:g1=g2)
  (h:M m1 b1 g1 min):M m2 b2 g2 min:=by
 subst hm;subst hb;subst hg;exact h
theorem Fn {n:Nat} (raw:List (BitVec (2^n))) (goal:BitVec (2^n))
  (f:(Fin n->Bool)->Bool)
  (hRaw:m3 (fun r=>(raw.map fun v=>v.getLsbD r)==List.ofFn fun j:Fin n=>r.testBit j.val) n 0=true)
  (hGoal:m3 (fun r=>goal.getLsbD r==f (fun j:Fin n=>r.testBit j.val)) n 0=true)
  (C:PEqualNP.CircuitLowerBounds.Circuit)
  (hfan:PEqualNP.MetaComplexity.FanInTwo C)
  (hev:∀ x,C.eval (List.ofFn x)=f x) :
  (C.gates.foldl l4 raw).getD C.output 0=goal:=by
 apply BitVec.eq_of_getLsbD_eq
 intro j hj
 let y:Fin n->Bool:=fun k=>j.testBit k.val
 have hbank:raw.map (fun v=>v.getLsbD j)=List.ofFn y :=
  beq_iff_eq.mp (S3 hRaw (Nat.zero_le j) (Nat.zero_add _ ▸ hj))
 have hfg:goal.getLsbD j=f y :=
  beq_iff_eq.mp (S3 hGoal (Nat.zero_le j) (Nat.zero_add _ ▸ hj))
 have hbits:=Fo raw ⟨j,hj⟩ C.gates hfan
 have hevj:(C.wires (List.ofFn y)).getD C.output false=f y:=hev y
 change (C.gates.foldl (fun w g=>w++[g.op.eval (g.inputs.map fun k=>w.getD k false)])
  (List.ofFn y)).getD C.output false=f y at hevj
 rw [← hbank,← hbits] at hevj
 rw [hfg,← hevj,← B8]
theorem If {n:Nat} (raw:List (BitVec (2^n))) (goal:BitVec (2^n)) (min:Nat)
  (f:(Fin n->Bool)->Bool)
  (hRaw:m3 (fun r=>(raw.map fun v=>v.getLsbD r)==List.ofFn fun j:Fin n=>r.testBit j.val) n 0=true)
  (hGoal:m3 (fun r=>goal.getLsbD r==f (fun j:Fin n=>r.testBit j.val)) n 0=true)
  (claim:M (B (2^n)) (raw.map BitVec.toNat) goal.toNat min)
  (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize n f t):min<=t:=by
 obtain ⟨C,hfan,hsz,hev⟩:=h
 obtain ⟨vs,len,built,sub⟩:=Hr raw C.gates hfan
 let eb:=C.gates.foldl l4 raw
 have same:eb.getD C.output 0=goal:=Fn raw goal f hRaw hGoal C hfan hev
 have av:K (B (2^n)) (vs++raw.map BitVec.toNat) goal.toNat:=by
  rw [← same,List.getD_eq_getElem?_getD]
  cases h:eb[C.output]? with
  | none=>exact Or.inl rfl
  | some v=>exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
 have lb:=claim vs built av
 have hs:C.gates.length<=t:=hsz
 omega
def Gu:(List (Nat×Nat)×List (Nat×Nat)):=([(0xa5a5a5a5a5a5a5a5,0),(0xa0a0a0a0a0a0a0a,3)],[(0x5050505050505050,3)])
def Gv:(List (Nat×Nat)×List (Nat×Nat)):=([(0xc3c3c3c3c3c3c3c3,0),(0xc0c0c0c0c0c0c0c,2)],[(0x3030303030303030,2)])
def Gw:(List (Nat×Nat)×List (Nat×Nat)):=([(0xf00ff00ff00ff00f,0),(0xf000f000f000f0,4)],[(0xf000f000f000f00,4)])
def Gx:(List (Nat×Nat)×List (Nat×Nat)):=([(0xff0000ffff0000ff,0),(0xff000000ff00,8)],[(0xff000000ff0000,8)])
def Gy:(List (Nat×Nat)×List (Nat×Nat)):=([(0x5555555555555555,1)],[(0xaaaaaaaaaaaaaaaa,1)])
def Gz:(List (Nat×Nat)×List (Nat×Nat)):=([(0xff00ff00ff00ff,8)],[(0xff00ff00ff00ff00,8)])
def Ha:(List (Nat×Nat)×List (Nat×Nat)):=([(0x9999999999999999,0),(0x2222222222222222,1)],[(0x4444444444444444,1)])
def Hb:(List (Nat×Nat)×List (Nat×Nat)):=([(0xf0f0f0f0f0f0f0f,4)],[(0xf0f0f0f0f0f0f0f0,4)])
def Hc:(List (Nat×Nat)×List (Nat×Nat)):=([(0xcc33cc33cc33cc33,0),(0xcc00cc00cc00cc,6)],[(0x3300330033003300,6)])
def Hd:(List (Nat×Nat)×List (Nat×Nat)):=([(0x3333333333333333,2)],[(0xcccccccccccccccc,2)])
def g0:Array (List (Nat×Nat)×List (Nat×Nat)):=#[Gu,Gv,Gw,Gx,Gy,Gz,Ha,Hb,Hc,Hd]
theorem j9 {m g w:Nat}:p4 m g w #[]:=fun _ _ h=>by simp at h
theorem i7:j5 []:=fun _ h=>False.elim (List.not_mem_nil h)
def H4:Nat->List a2:=fun _=>[]
theorem Y0 {bs:List a2}:∀ i,∀ b ∈ H4 i,b ∈ bs:=fun _ _ h=>False.elim (List.not_mem_nil h)
theorem Y1 {m t:Nat} (h:(!(t==0)&&!(t==m))=true):a5 m t:=by
 have ⟨h1,h2⟩:=(Bool.and_eq_true _ _).mp h
 exact ⟨fun e=>by simp [e] at h1,fun e=>by simp [e] at h2⟩
theorem k2 {w m g om og min:Nat} {st old:List Nat}
  (mv:List (List (Nat×Nat)×List (Nat×Nat))) (o:M om old og min)
  (h:F7 w m g om og st old mv=true:=by decide +kernel):M m st g min :=
 Ep (width:=w) mv o h
theorem m9 {m t min cut cg prior:Nat} {st cs:List Nat} (w:List (Nat×Nat×Nat))
  (kn:M cut cs cg prior)
  (h:((!(t==0)&&!(t==m))&&st.all (fun x=>x&&&m==x)&&w.all (p6 m t st)&&(m&&&cut==cut)&&(!((t&&&cut)==0)&&!((t&&&cut)==cut))&&st.all (fun x=>d4 cut cs (x&&&cut))&&(t&&&cut==cg))=true:=by decide +kernel)
  (hb:min<=prior+(i1 cut (w.map f9).toFinset).card:=by decide +kernel) :
  M m st t min:=by
 have ⟨h0,hcg⟩:=(Bool.and_eq_true _ _).mp h
 have ⟨h1,h6⟩:=(Bool.and_eq_true _ _).mp h0
 have ⟨h2,h5⟩:=(Bool.and_eq_true _ _).mp h1
 have ⟨h3,h4⟩:=(Bool.and_eq_true _ _).mp h2
 have ⟨h7,h8⟩:=(Bool.and_eq_true _ _).mp h3
 have ⟨h9,h10⟩:=(Bool.and_eq_true _ _).mp h7
 have e:cg=t&&&cut:=(beq_iff_eq.mp hcg).symm
 exact Eq (witnesses:=w) (cut:=cut) (Y1 h9) (R7 h10) h8 (beq_iff_eq.mp h4) (Y1 h5) (T0 (old:=cs) h6) (e ▸ kn) hb
theorem i9 {m g width fuel count:Nat} {st:List Nat}
  {chart:Option a9}
  {nodeCuts:Nat->List a2}
  {extBits extMask:Nat} {streams:Array Nat}
  {forest:Nat->Nat×Nat} {moves:Array x1}
  {buckets:Nat->List (Nat×Nat×Nat)} {sample:Nat×Nat}
  {root:List (Nat×(Nat×Nat))}
  {bs:List a2} {w:List (Nat×Nat×Nat)}
  (autos:p4 m g width moves) (kn:j5 bs)
  (hSub:∀ i,∀ b ∈ nodeCuts i,b ∈ bs)
  (rc:f6 m g chart bs w (fun t s=>e4 count (d3 m st fuel forest) moves (buckets 0) t s.1 s.2.1) st fuel sample root=true)
  (nc:N 0 count (e7 m g chart nodeCuts extBits extMask streams count (d3 m st fuel forest) moves buckets sample (d9 m sample.2 root fuel forest))=true)
  (h:f7 m g width chart sample st root w bs=true:=by decide +kernel) :
  M m st g (fuel+1):=by
 obtain ⟨hM,hG,hPr,hCh,hSmp,hRT,hStM,hNd,hLen,hW,hBs1,hBs2⟩:=Cy h
 exact Fb hM hG hPr hCh hSmp hRT autos hStM hNd hLen hW kn hBs1 hBs2 hSub rc nc
def a8:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]
def o3:=0xa000a
def w7:=0x20008
def t4:=a7 o3 a8 [1,4]
def Kb:=(o3,t4,4,w7)
def Bp:List a2:=[]
def L0:Option a9:=some ⟨[3,17,3,3,3,3,3,3,3,3,3,3,19,19,19,19,19,19,19,19,19,19,19,19],rfl⟩
def J0:=(0x984402110980c0203,4)
def Q7:=[(0x80008,0x3,0xa),(0xa0000,0xc,0xa)]
def Y3:=i2 0x1 0x3 2 1 2 1 1
def Bq:=i6 1 3 0x6
def Z8:=d3 o3 t4 3 Bq
def Jk:=e7 o3 w7 L0 H4 0 0 #[] 1 Z8 #[] Y3 J0 (d9 o3 4 Q7 3 Bq)
def O3:=0xf0000
def Br:=0x60000
def V4:=a7 O3 a8 [0,1]
def D7:=(O3,V4,4,Br)
def O4:=0x220022
def Bt:=0x20020
def V5:=a7 O4 a8 [2,4]
def Bs:=(O4,V5,4,Bt)
def O6:=0x330000
def Bu:=0x120000
def V6:=a7 O6 a8 [0,2]
def O5:=(O6,V6,4,Bu)
def O7:=0x550000
def Bv:=0x140000
def V7:=a7 O7 a8 [1,2]
def D8:=(O7,V7,4,Bv)
def O8:=0xa000a00
def Bx:=0x2000800
def V8:=a7 O8 a8 [1,4]
def Bw:=(O8,V8,4,Bx)
def P0:=0xf000000
def By:=0x6000000
def V9:=a7 P0 a8 [0,1]
def O9:=(P0,V9,4,By)
def P1:=0x22002200
def Bz:=0x2002000
def W0:=a7 P1 a8 [2,4]
def Kc:=(P1,W0,4,Bz)
def o4:=0x50500000
def w8:=0x40100000
def t5:=a7 o4 a8 [1,3]
def u2:=(o4,t5,4,w8)
def Ca:List a2:=[]
def N9:Option a9:=some ⟨[20,20,20,20,20,20,20,20,20,20,20,20,22,28,22,22,22,22,22,22,22,22,22,22],rfl⟩
def K6:=(0xe0782c1e0e0502c14,4)
def Q8:=[(0x40400000,0xc,0x5),(0x50000000,0xc,0xa)]
def Z5:=i2 0x1 0x3 2 1 2 1 1
def Cb:=i6 1 3 0x6
def Ae:=d3 o4 t5 3 Cb
def Jx:=e7 o4 w8 N9 H4 0 0 #[] 1 Ae #[] Z5 K6 (d9 o4 4 Q8 3 Cb)
def P2:=0xf000f
def Cc:=0x6000c
def G8:=a7 P2 a8 [0,1,4]
def Kd:=(P2,G8,5,Cc)
def L1:=0x330033
def Aj:=0x120030
def U4:=a7 L1 a8 [0,2,4]
def Ai:=(L1,U4,5,Aj)
def L2:=0x550055
def Al:=0x140054
def F9:=a7 L2 a8 [1,2,4]
def Ak:=(L2,F9,5,Al)
def L3:=0xaa00aa
def Am:=0x200a8
def G0:=a7 L3 a8 [1,2,4]
def Jl:=(L3,G0,5,Am)
def n3:=0xff0000
def v5:=0x160000
def r9:=a7 n3 a8 [0,1,2]
def L5:=(n3,r9,7,v5)
def L4:List a2:=[D7,O5,D8]
def J1:Option a9:=some ⟨[17,18,20,17,17,17,17,17,17,17,17,17,23,23,23,23,23,23,23,23,23,23,23,23],rfl⟩
def H7:=(0xb0502a14080502c120984820120a8442611,8)
def P5:=[(0xaa0000,0x3,0x4b),(0xcc0000,0x1c,0x99),(0xf00000,0xe0,0xd2)]
def W9:=i2 0x30cb00e8701 0x281c1b1528ca840545620098a33882363e8b142c0f8604c10100007 7 3 11 3 3
def An:=i6 3 14 0x3154039415402658a20104038
def Y4:=d3 n3 r9 6 An
def Ft (i:Fin 64):Fin 64:=Fin.ofNat 64 (k7 [0,2,1,3,4,5] 0 i.val)
def Eb (i:Fin 64):Fin 64:=Fin.ofNat 64 (k7 [0,2,1,3,4,5] 0 i.val)
def Fu (i:Fin 64):Fin 64:=Fin.ofNat 64 (k7 [1,0,2,3,4,5] 0 i.val)
def Ec (i:Fin 64):Fin 64:=Fin.ofNat 64 (k7 [1,0,2,3,4,5] 0 i.val)
def Fv (i:Fin 64):Fin 64:=Fin.ofNat 64 (k7 [2,0,1,3,4,5] 0 i.val)
def Ed (i:Fin 64):Fin 64:=Fin.ofNat 64 (k7 [1,2,0,3,4,5] 0 i.val)
def Fw (i:Fin 64):Fin 64:=Fin.ofNat 64 (k7 [1,2,0,3,4,5] 0 i.val)
def Ee (i:Fin 64):Fin 64:=Fin.ofNat 64 (k7 [2,0,1,3,4,5] 0 i.val)
def J2:=C5 (([((f8 g0 [1]),Ft,Eb),((f8 g0 [6]),Fu,Ec),((f8 g0 [0,1]),Fv,Ed),((f8 g0 [6,1]),Fw,Ee)]):List (((List (List (Nat×Nat)×List (Nat×Nat)))×(Fin 64->Fin 64)×(Fin 64->Fin 64))))
set_option maxHeartbeats 0 in
theorem Ik:p4 n3 v5 64 J2:=S6 (by decide +kernel)
def Il:=e7 n3 v5 J1 (i4 L4.toArray 0x22116506916d1 9 3 3) 1 1 (#[0x4f,0x5bc0,0x19,0x3587,0x1,0x4,0]:Array Nat) 7 Y4 J2 W9 H7 (d9 n3 8 P5 6 An)
def L6:=0xf000f00
def Ao:=0x6000c00
def U5:=a7 L6 a8 [0,1,4]
def Jm:=(L6,U5,5,Ao)
def L7:=0x33003300
def Aq:=0x2003000
def G1:=a7 L7 a8 [0,2,4]
def Ap:=(L7,G1,5,Aq)
def L9:=0x33330000
def Ar:=0x2120000
def G2:=a7 L9 a8 [0,2,3]
def L8:=(L9,G2,5,Ar)
def M1:=0x50505050
def As:=0x40105050
def G3:=a7 M1 a8 [1,3,4]
def M0:=(M1,G3,5,As)
def n4:=0x55550000
def v6:=0x44140000
def s4:=a7 n4 a8 [1,2,3]
def D3:=(n4,s4,6,v6)
def M2:List a2:=[D8,u2]
def J4:Option a9:=some ⟨[18,20,18,18,18,18,18,18,18,18,18,18,22,28,22,22,22,22,22,22,22,22,22,22],rfl⟩
def H8:=(0xe0782c1e0e05020140b0482012,6)
def P6:=[(0x44440000,0x33,0x12),(0x50500000,0x3c,0x3a),(0x55000000,0x30,0x28)]
def X0:=i2 0x1 0x7 2 1 3 1 1
def At:=i6 1 4 0xe
def Y5:=d3 n4 s4 5 At
def In:=e7 n4 v6 J4 (i4 M2.toArray 0x9 4 2 2) 0 0 (#[0x145f]:Array Nat) 1 Y5 #[] X0 H8 (d9 n4 6 P6 5 At)
def M3:=0xaa00aa00
def Au:=0x200a800
def U6:=a7 M3 a8 [1,2,4]
def Jn:=(M3,U6,5,Au)
def n5:=0xf0f00000
def v7:=0x40100000
def s5:=a7 n5 a8 [0,1,3]
def D4:=(n5,s5,6,v7)
def M4:List a2:=[u2]
def J5:Option a9:=some ⟨[20,20,20,20,20,20,20,20,20,20,20,20,31,31,31,31,31,31,31,31,31,31,31,31],rfl⟩
def H9:=(0xf878381e0b07838140b0502a14,6)
def P7:=[(0xa0a00000,0x0,0x21),(0xc0c00000,0x38,0x2a),(0xf0000000,0x38,0x34)]
def X1:=i2 0x61 0x7881628007 4 2 11 1 1
def Av:=i6 2 12 0xc5101c
def Y6:=d3 n5 s5 5 Av
def Fx (i:Fin 64):Fin 64:=Fin.ofNat 64 (k7 [0,3,2,1,4,5] 0 i.val)
def Ef (i:Fin 64):Fin 64:=Fin.ofNat 64 (k7 [0,3,2,1,4,5] 0 i.val)
def J6:=C5 (([((f8 g0 [8]),Fx,Ef)]):List (((List (List (Nat×Nat)×List (Nat×Nat)))×(Fin 64->Fin 64)×(Fin 64->Fin 64))))
set_option maxHeartbeats 0 in
theorem Ip:p4 n5 v7 64 J6:=S6 (by decide +kernel)
def Iq:=e7 n5 v7 J5 (i4 M4.toArray 0x5 2 2 1) 0 0 (#[0xff00,0x30]:Array Nat) 2 Y6 J6 X1 H9 (d9 n5 6 P7 5 Av)
def M6:=0xff000000
def Aw:=0x46000000
def U7:=a7 M6 a8 [0,1,2]
def M5:=(M6,U7,5,Aw)
def M7:=0xff00ff
def Ax:=0x1600fc
def G4:=a7 M7 a8 [0,1,2,4]
def Jo:=(M7,G4,8,Ax)
def n6:=0x33333333
def v8:=0x2123030
def s6:=a7 n6 a8 [0,2,3,4]
def Jp:=(n6,s6,7,v8)
def M8:List a2:=[Ai,Ap,L8]
def J8:Option a9:=some ⟨[4,17,4,4,4,4,4,4,4,4,4,4,29,29,29,29,29,29,29,29,29,29,29,29],rfl⟩
def I0:=(0xe86430190486438140a850380c0a8140004,8)
def P8:=[(0x22222222,0xe2,0xaa),(0x30303030,0x1f,0x9e),(0x33003300,0xe4,0xf4),(0x33330000,0xf8,0xde)]
def X2:=i2 0x19 0x71400f 3 1 10 1 1
def Ay:=i6 2 12 0xc5103c
def Y7:=d3 n6 s6 6 Ay
def Is:=e7 n6 v8 J8 (i4 M8.toArray 0x3499 9 3 3) 1 1 (#[0x140a1aae6db,0xa4c]:Array Nat) 2 Y7 #[] X2 I0 (d9 n6 8 P8 6 Ay)
def n7:=0x55555555
def v9:=0x44145454
def s7:=a7 n7 a8 [1,2,3,4]
def Jq:=(n7,s7,8,v9)
def M9:List a2:=[D3,Ak,M0,u2]
def J9:Option a9:=some ⟨[2,4,2,2,2,2,2,2,2,2,2,2,22,28,22,22,22,22,22,22,22,22,22,22],rfl⟩
def I1:=(0xe0782c1e0e068301a0e05020140c0482c120e030100c040282c06000100002,14)
def P9:=[(0x44444444,0x3ccd,0x1044),(0x50505050,0x3336,0x3a64),(0x55005500,0x3c38,0x2eb8),(0x55550000,0x3fc0,0x3fe4)]
def X3:=i2 0x13100002431100405e2c3002c54291000003001 0x2c0ac932524cc0a31424cc0c9302ccc483251a4b05930100a906203cc94e31934c50701f0c03c200904020000f 9 4 12 5 1
def Az:=i6 5 17 0xc401325098c84c5032608331418a28cc1264a801f0c961a4c0a054400f080484020201e0
def Y8:=d3 n7 s7 7 Az
def Iu:=e7 n7 v9 J9 (i4 M9.toArray 0xd10a05028020000000026500000000a345a2d1 9 3 3) 1 1 (#[0x2778f,0x2c7d7d8dec,0x1b6c6f637b,0x1818b,0,0,0,0x156ce63,0,0,0,0,0xc33,0x58d6c00,0x1415b,0x580081b,0x1f676da95aa]:Array Nat) 17 Y8 #[] X3 I1 (d9 n7 14 P9 7 Az)
def N0:=0xf0f0f0f0
def Bb:=0x4010f0f0
def G5:=a7 N0 a8 [0,1,3,4]
def Ba:=(N0,G5,7,Bb)
def n8:=0xff00ff00
def w0:=0x4600fc00
def s8:=a7 n8 a8 [0,1,2,4]
def Jr:=(n8,s8,9,w0)
def N1:List a2:=[Jm,Ap,Jn,M5,Bw,O9,Kc]
def K0:Option a9:=some ⟨[10,12,25,10,10,10,10,10,10,10,10,10,31,31,31,31,31,31,31,31,31,31,31,31],rfl⟩
def I2:=(0xf8783a1e0e078361e0e068361a040683a190d86430190486410190f83c3a0f0d83c380d04834380c04030360b0482c100a,22)
def Q0:=[(0xaa00aa00,0x7fe6,0x356ba6),(0xcc00cc00,0x3f8387,0x252284),(0xf000f000,0x3c03f8,0x3a4350),(0xff000000,0x3ffc00,0x3f73d4)]
def X4:=i2 0xbd10002d8f6a1000598a95c000a40d10a8434019f0cf065ce000960c98e444000900c68c001143890c30c0000008030001f840007d0baa0000e817308000000de46e0b608000ca76408000000c42000308568e00000000015c6ac15318001444a010002785306961000250520400047080000000000002190e920000001c84dc40003609a8400068132118840006012e1000000058200015080004c40000000942000000000090200023080000004410000bac06c001 0x56328370305c631556293a33136330113146e01e6d0105463453629043146292c5862b526294b621426202332b1d31f1931b153150f3146b01f6a013690110200867008660300e00835030416200d6203e3146292c4a6213f620343260c3146101e020085f0085e030330240b0084f9345b6345b92c5cc384e6285a32858c38493140a008320244f630313305601c5192c486201c31d093145401d530115192c406204f92c5592d5292c506204e32647314300261b01108008489343e0284892c406202f326460262e324466282d3304bc384a92c4962a476282c3324503244024076202b6264000e3e0084292c416213f6202a326063143d019020083ac3814314390083232831629103143701e2b62028314270083201c3192c2f314260082e0242e6282f6282d0302b6201092c28620273292631d3692c3562534620333293031d2c3152a31429009250082292c23c38219301f01c1c6341c92c1dc381b328183341892c19c381702815c381433204330120100d92c0962907620100110d92c0992c0792c0492c1192d0f92c0e62b0c6200b32b0a31f0831d063140502b03026020086c92d6892c6562b6462763621606205d32b593275731f4d31d4c31b433153c3143b02b38027240262001f1e01b1a0131600f13009010080000f 13 5 12 7 1
def Bc:=i6 7 19 0x3db40436c968101fd2027a40474c9601008ce061998ac0b1381621032598407b0b1001008be06178cac0e1c5a92cb665168c9c0e1c5831f020395a4b6700ed3011a72593a4b28b104e92c9e64d38c74098d81c3889259118aa24964862888c51180ca20124431503258f5885e807406207a010f8065e98a0102b03870e4021c8138101e6f258958952b10253294a038ca4b1898ea56285ac50b80c1698aa562056628940252b10263294c63a98021281301c38432588a4c1080f8101c3e036070e0dc961c32836026070e0bc96180282e01e070e0a19914009020204a4b410089092c04c560a4b06b100232b0463e0a4b0498e8292c0e628080ac1496040260401008020080780
def Y9:=d3 n8 s8 8 Bc
def D0:=e7 n8 w0 K0 (i4 N1.toArray 0x76067036036076076006036006256065256056256065036076076067076067067756765076076036067067026017067067007076067567067067017067067076017076576007675076067007067076265765076036005006076075056076057065076067076076765056076007036006076057057657056756657065005075067067007457567457457036576006765745056765567475067007007057457067457076075000 12 4 3) 1 1 (#[0,0x484,0x4a055,0x1d54000,0x212,0x3f5500,0xdab0000,0x186,0x1b6d8000,0x18b6,0x1f6d8880,0x15e800,0xbfb0000,0xc1,0xa1ed80,0x3738a6b2,0x6c6,0x5b13b59,0x36a,0xd5400083840,0x350a3e11c,0x384e85a,0x6d5801803860,0x1b6d80180,0x1a0,0x30191a,0xc030144a308,0x36db18c18c,0xd30,0x5c81c,0x1bb02aa060,0xcd8255,0x1c30aa000640,0x6aa00620,0x110,0x255140,0xd99b,0x6366dad9b6,0x6db6c6,0x36a,0x350,0x6db6dad999f,0xc666d6d35a,0xd8d,0x36d33199893,0x1b56c2,0x1b1,0xdb6c8,0x6db35adb6b,0xdb664,0x193,0x32c6b,0x1b6c00,0xc66cc66db,0x6c6d808,0x9b5b,0x50d7db76464fb3637fb,0xcdb69b5b633ea,0xd8db1acd24,0x142aa00080,0xdb33198,0x2c600a1,0x112,0x3b33594e19,0xd98,0x1741eb,0x34a6a8591,0xdb660000020,0x142a840,0x3698c691,0x36d89,0xdb60040,0xc88,0x1adb6d81a24,0x34c2f8936,0x6c048c2,0x15000a45,0xdb6198,0x2b6c180,0x60a,0xd98d98db6b36,0x6d86d,0x3186b4a,0x182,0x66b0,0x362c6db312,0xd926b,0x55b6d666f67e6c6dcce,0x186be580,0x2ab230300c00,0x2b6c00c0,0x194,0x51204a,0x9960c315,0x19606b,0xda,0x1599898,0x1c055,0xdad0000,0x31822a80e1,0x5205318d8800,0xe19b0602d,0x66c0db,0xda,0,0x58540,0xa0a8a8,0x336b60,0x1b01b6008,0x15540100,0x449b35b]:Array Nat) 111 Y9 #[] X4 I2 (d9 n8 22 Q0 8 Bc)
def n9:=0xffff0000
def w3:=0x46160000
def s9:=a7 n9 a8 [0,1,2,3]
def Js:=(n9,s9,9,w3)
def N2:List a2:=[L5,D3,D4,L8,M5,D7,O9]
def K1:Option a9:=some ⟨[17,18,20,17,17,17,17,17,17,17,17,17,31,31,31,31,31,31,31,31,31,31,31,31],rfl⟩
def I3:=(0xf8783a1e0e0782c1e0e068301a0e86436190c06438140b05020140b0482612098442011,16)
def Q1:=[(0xaaaa0000,0x383,0xc306),(0xcccc0000,0xfc0c,0x912e),(0xf0f00000,0xf070,0xfa68),(0xff000000,0xff80,0xefc0)]
def X5:=i2 0xc40000b9aa9300008900816400590051420f01 0x3d884d62024ca443143e4b086290d880d6201cca423142188086202e4b0a6252588073140d880362011880231445881031b38c54c314180a4501304020000f 8 3 12 5 1
def Bd:=i6 5 17 0x18802636192c798a85881a628192c3b129d880ec40831438148404c2c402620198a08020201e0
def Z0:=d3 n9 s9 8 Bd
def Ix:=e7 n9 w3 K1 (i4 N2.toArray 0x17263000247621374063214004231003241000127000126000027000027000372000327074312000231000031004321000312000321 24 4 6) 3 7 (#[0x70e1d5,0x2aa7538c600,0x70a5871a9,0x2,0xc1ce49547,0x2aa71af539c6f18d59ceb58c00,0xce1a55,0x46a34119d0,0x8,0x6aa00,0x3190e55,0x63154038,0x162ce748d3a,0xe2ce4954b,0x155590b11ab3861c610f07,0xb43186ccf3a4e,0x2a001430e3,0xbd6ad19ce00]:Array Nat) 18 Z0 #[] X5 I3 (d9 n9 16 Q1 8 Bd)
def o0:=0xf2f2f2f2
def w4:=0x4212f0f0
def t0:=a7 o0 a8 [0,1,2,3,4]
def Jt:=(o0,t0,10,w4)
def N3:List a2:=[Ba,D4,M0,Bs,u2]
def K2:Option a9:=some ⟨[4,17,4,4,4,4,4,4,4,4,4,4,31,31,31,31,31,31,31,31,31,31,31,31],rfl⟩
def I4:=(0x3e1e0e878381e0b8782c1e0e86438190a86412190e0502c140a8502e110b0442a11008443e0f0e83c2e0f0483c120e0e034120d0e030120c0b0181206008140204,29)
def Q2:=[(0xa2a2a2a2,0xf1fec2,0x1ab37f57),(0xc0c0c0c0,0x1f001f0c,0x13059408),(0xf0f0f0f0,0x1f0e1fff,0x1fefdca8),(0xf200f200,0x1ff01ff0,0x1cd81bf4),(0xf2f20000,0x1fffe000,0x1fefdca8)]
def X6:=i2 0x21e8000000000021c186860e600020c1818c000000202200020017e8de2c00000007805d460000000721800000000007185ba66e040006d85b410001b216b89aa20000000000000000000000001a620001a41678d82e00000005e90000000000000000005c140005b85683598562200016010000000570800056094c600000005284000518942200000004f880004f05363000118f0001142440800000010e14114000000000000000003e94f623d04f213b880003b04ea10000e813984000390400032380000000c422f8cba22d880002d04ae32b040002a840002a04a420000a210000a010000000270800026848e600008c100000000000882000000000006900000000190800018085e100005a20000581000056113140000000000000000000000000000000000038a00ec001 0x2930e5458708b62143b101bccd49264a3831d0598a2a18814ec48a992c4318a2980a4900323701105004293d108ec62366294f98f2798c06a6509e92c4fe1c274c9068038a2c384b4962498c90ac407733227993118c946663a093145081928009938024526244cb10210c50a804a9801d190088200212d25883620321948c4c740e6289501e2218c24a4b122628600292180ca400440c0108d32446b1a228cc1158708bf444481217d8d4fe63c7e6242d99a1fa4b0ff8707d3182d01421f0e10d2648592c42312a0d880ec664593292718d108c640a628820324080d200064f8024583341018e1e80d0f20387792c3b18a1d40a4e80227300838b181b30e0d12605f62031b181ba4b0c46606cc3833c96179880cf2585d62034496199880c264c5c3140f808854020c72586293030b1217a4c0b66385e92c2eb1016e4b0bf8705c6242d0081bf0e0db2646b92c353131a5894cac486462030199164c50b00645301a2080c8740443001c140080e18e158070a40502c01c293121524c0a66681b31c2881a0ac0709f2584e314268149300449601047c38149940a00704ec6847c3813194114c50880381e01c1f80e0fc0a093870489322349610d8c884c40413291d18f068c7426628400291d80f0f8074460383d0081db120e80906d87029624113100c0cc050630279301a98e0d64b06d870266241a0080b0c905e6282f930184980b8c5058c482792c13c960958804ac402992c14313099880486281e01d0900408b0e03ec481e3181c61c0de4c8672583262518b100b4cc8566342a3191198c084c50400641d0290e01306c06834032110080c19a05c0d02ac480e00c0918e048c60200481031c07194050cd0266481131c07818034060178700a93204c960218940ec40063320298a0100c80604a0200d55e1c2aa4cd4b264a392d4dc9626989d2ec4a9462049999a3ccc91c6568c3274418a9ecc50f0066720323801595c0a4aa04e5001b2500d0f006472026190110b007830024020100001f 14 5 12 8 1
def Be:=i6 8 20 0xc38019330192ca6620a8624a7029a693201f44a492d01c389c0329c0269cc389d92c9e3249d0129c92c01627016209801d986250192c9501e95620013330192c9031490011903320132b016348d32701f4489c388a0248931501c387c9327c92c7c6257c6207c0327c01a7c0197cc387d92c7e3187d0127c314010347901c790330192c7331473029730117300873032016307102b01c385892c6e93258c386c92c58626586255892c6692c6762066624586205892c63930616246133258c385a92c5d6205d6245a92c5b0105a31458032580290101c56027019305133451624520345101b0192c4b3144b0294b0114b0084b01a01c383d9323dc384792c3d3144501c446323d6203d3293d0293d0283f01d3d0083d019016243a0243a01301c381a9321ac383492c350103492c1a6251a6201a9302e9302f3142e3321a6242c31a1a3191a92c246262492c276202462025314243181ac38223141a0321a6241e3181e0291a0261a01a1a0191a01101334170341700f01624153340d3240d3181231c0d31c100300d3280e0180d00901c38029320292c0262502620023320231402032020250200d020080101f00
def Z1:=d3 o0 t0 9 Be
def v4:=e7 o0 w4 K2 (i4 N3.toArray 0x1505028141609445540a08ac4e2128b058140a050282511089c41a0a0502825110502814aa550281411050281411589c414128b058140a0944a25713880a0502868582c128944a250a0b04a25028b058250a0945825160b00814160502825128944a2c128b04a25713880a05028684a2c160b0282c160b05825028944a2c160b058251289458140a0944a250a0944a2c128b04a2c16050082c160942825128944a25128944a25128b0582c128b0582516094582c128b0282c128b0282c160b0d802 9 3 3) 1 1 (#[0,0x51528207,0x502850000,0xaaa00000,0x281428000,0x2c0a160030c0,0x281428000,0x2c2ac0000c0,0x2aa800000,0x5aac0003180,0x28a140000,0x5815600000,0xa050a0020201000,0x50285102000,0x284055,0xaaa0120000,0xa855,0x50285108000,0x140a3600,0xa154040000,0xa228a80000,0x155b0000,0x50285002040200,0x500154000,0x5080aa0,0x14235688,0xa154000,0x160028d600,0x140051500,0x284051500,0x1456c0,0x361540,0x2c0028d600,0x8142c606000,0x10041,0x28b6642,0x5a62635b16,0x18c,0x56c0180,0xc4,0x28a3600,0xb5b0000,0x2c0180b1b1818,0x2c02035b0000,0x140a3600,0x2b006860000,0x1600296,0x110,0x140a3000,0xb0ab0000,0x28155000,0xaac6606606300,0xaac660660,0x1448,0xa041,0x5001515000,0x40a3400000,0xb028586060800c0c0,0xb0000298cb,0x581636400000,0x144081599,0x585580c0000,0x586b6030060,0xd8db600,0x1b0d580c030,0x1440000a25,0x580029963000,0xa00000a425,0x2814600,0x20,0x80014658c00,0x514,0xa00000a425,0xaac18030000,0xc006d86b5,0x1b001b6c000,0xd800db600,0xd800db600,0x96101b7b451afa,0x4b0dbda22afa,0xb0080ab0306003060,0xd8301ab0000,0x155b0000,0x2c3015600,0x280000014425,0x2800aa08100020,0x2800a14000,0x3462a84,0x583015600,0x8c51ac6606180,0x8c51ac618,0x548,0x56c0180,0x198,0xc4,0x2a210,0x150855000,0x2ab6000,0x3055000,0x240,0x2c2ac0018,0x2b69848,0xa62635b16,0x60,0x1b50000,0x361ab0000,0x5862db0001980,0x15580660000,0x4041,0x3000b560000,0x2c0296,0x985400000,0x2c30828c8b0000c180,0x2c82cc6c000000,0x18006db435,0x36001b6c000,0xd8006c3600,0x1b000db600,0x12c10da3b451afa,0x4b0dbda22afa,0x2c002ac1806030060,0x16001a1b0000,0x1b001ab0000,0x28a9318c61,0x8142c6181818,0x40b1a00,0x22,0x21201,0xb00c000581b,0x12c21168d61abc,0x25821168d6d0bc,0x585ab0ab401,0xaaa01200900,0x16ab19819803180,0xa2851040840,0xb028d6a350001,0x1028590060c006060,0x8001802c10d,0xbd4,0x10809d42,0x2c0a16004060c00,0xb02858060c0,0x59002902c00600c0,0x100a8515,0x1400515000,0x502851041040,0x15541200880,0xa050a400020800,0x30db0d6a00,0xb1ad15617dfdffb,0xb0b5618855a0,0x10a8155,0x284055000,0xaaa01200900,0x520a2a4000020400,0xaa86c1981,0x155806601980,0x800160d,0xa,0x9081,0x12d06b561abc,0x12d06b561abc,0x2c558550001,0x9148b000c0c00c300,0x240851d22,0x800a8515,0x284055000,0x2ab0000,0x20,0xaaa01201080,0x5205211400020040,0xdb46a000]:Array Nat) 172 Z1 #[] X6 I4 (d9 o0 29 Q2 9 Be)
def o1:=0xff550000
def w5:=0x46140000
def t1:=a7 o1 a8 [0,1,2,3]
def Ju:=(o1,t1,9,w5)
def N4:List a2:=[D3,M5,D8,O9,u2]
def K3:Option a9:=some ⟨[18,20,25,18,18,18,18,18,18,18,18,18,31,31,31,31,31,31,31,31,31,31,31,31],rfl⟩
def I5:=(0xf8783a1e0e078361e0b078381a0d8682c1a0e86436190c06420190e85038140b05020140d84830120b0482012,20)
def Q3:=[(0xaa000000,0xf00,0xd2c88),(0xcc440000,0xff00f,0x9b42a),(0xf0500000,0xf80f0,0xed8e2),(0xff000000,0xfff00,0xf6ecc)]
def X7:=i2 0xae1000aa2000a8100094a0000009218668410007e37c17a17056e10006c10006a10006626410000005e35c10005820005610005224850000000004230004013c2000000382000361000000000000322000228030001 0x700208d8a5b0093432453258898acf3109b620266563cc7c698a3502666024c8044d3102c92c5cc4064c5088149201d1801061881649817620560682d880b3102992c3ac4255880518a280291001094ca1181222c38432601c020f61c1d92c0c62815880c4961a6203126011880b0149b92c32c4a5d884ab1003314278704a4c08b180fc3817258158805c960462012060164b023100d92c18c4a2988041958731b0c62a0cc5010133792d63258c18ad7b13ad62554c429d8813195a43274063e7cc6ce18a943142003e3804c08040000f 12 5 12 6 1
def Bf:=i6 6 18 0x43892d0404b6026c8c934012c8047292c058ac162705882e625064c2b034ad884192ca00a6862004cac132894c9c10248f0e2193084c7c131b070e1d92c74c54192c55881a625564c18621540a5662054c501c38464c116304407c1c383c04c192c09894292c2d880203024cac231b08c54292c1188043140809820080403c0
def Z2:=d3 o1 t1 8 Bf
def Ja:=e7 o1 w5 K3 (i4 N4.toArray 0x2301c12b01c02316302306302c02302312b02c02c02c00c02c06c01c02b16311d0ec02b0e502ca6366cae106302312b02c02c02514c00115c02b02b11d12b85d16302b16311d0231630e5b1900300515912b159001 12 3 4) 2 3 (#[0,0x175d700,0x98b9980,0x5d37180d730,0x660,0x186,0xcccdb33076dc,0x40d750,0x4e90d0,0x119,0x2e98c000,0x347,0x1450cc00,0x5d30030,0x24c676a1d999a86661c7,0x6b9a60c0,0x840874183300,0x5143300,0x1453300,0xe73731404,0x33330ccccc6,0x1a334c139,0x20,0x128189,0xa0,0x126186b98c6,0x108,0x4cc34c6263327,0xcccccccccccccc660d373b34cc,0x319a6b34c97,0x334c7698c9997,0x199801a31,0x10e004c333000,0xa299800,0x20d75404,0xd0e,0x2619a6670000,0xa29980,0x30cc35,0x66a127,0x6aa04,0x199a800c0,0x4322a8021,0x119855,0xc95400,0x9731a0c,0x154c0100,0x2a114619800,0x6119855,0x28247,0xaa66000,0x26e998800,0xcc145,0x660d4c0,0x3a6106,0x2198aa042,0x514cc00]:Array Nat) 57 Z2 #[] X7 I5 (d9 o1 20 Q3 8 Bf)
def o2:=0xf0ff0000
def w6:=0x40160000
def t2:=a7 o2 a8 [0,1,3,2]
def Jv:=(o2,t2,9,w6)
def N6:List a2:=[L5,D4,D7,O5,D8,u2]
def K4:Option a9:=some ⟨[17,18,20,17,17,17,17,17,17,17,17,17,31,31,31,31,31,31,31,31,31,31,31,31],rfl⟩
def I6:=(0x3e1e0e878381e0b078261e0e0502a14080502c120984820120e8442a11098442011,15)
def Q4:=[(0xa0aa0000,0xf,0x652e),(0xc0cc0000,0x7c70,0x4c62),(0xf0000000,0x7c00,0x7208),(0xf0f00000,0x7f80,0x7b4c)]
def X8:=i2 0x284000009c65288c007cdd2000006c80000192001270000000102000f138400344b206801 0x6588576204cca44314670e0f6290d881792c34c74231430ca1202854071192c3d881192c39880f92c39881392c49899062034c50c02624038600824ca0802818ca036200e4b0492c08c51b92c68c9d831558c5140272c074a0131c03c500904020000f 10 4 12 5 1
def Bg:=i6 5 17 0x92c0993870e3262a192cb98a04072a04e192c6313324b22c40c92c731038c51804cc01d080984ca10050800f0994180243258292c198a08020201e0
def Z3:=d3 o2 t2 8 Bg
def Jc:=e7 o2 w6 K4 (i4 N6.toArray 0x1994328c66a0ad41a22023000e8015005c007401580d5004c03b0052802b005d59980d601a50b4a04d443a800e006204c40c68011 15 3 5) 2 3 (#[0x444,0x3973467119,0x8a0e9899,0x12,0xaa60080,0x1450cc80181038b,0x140a19881c,0x3b8a28041d600,0x1dc051400,0x7755000,0xd70eddd4cc57533cc43,0x28cd30c,0x514cc0,0xee338c69a52,0xd4b8,0x321,0xa6600380,0x1a81,0x1450cc00,0x2698000,0xa28664800060,0x1450cc00,0xe5cd18c19,0x2c7b22aa7,0x108098c30cc380b,0x3319d653a,0x170a00328cb3,0x7575ceec80]:Array Nat) 28 Z3 #[] X8 I6 (d9 o2 15 Q4 8 Bg)
def q5:=0xffffffff
def z5:=0x4616fcfc
def u9:=a7 q5 a8 [0,1,2,3,4]
def N7:List a2:=[Jt,Ju,Jv,Jr,Js,Jo,Jq,L5,Jp,Ba,D3,D4,Kd,Ai,Ak,Jl,L8,M0,Kb,D7,Bs,O5,Bw,u2]
def K5:Option a9:=some ⟨[2,4,17,2,2,2,2,2,2,2,2,2,31,31,31,31,31,31,31,31,31,31,31,31],rfl⟩
def I7:=(0xf8783a1e0e078361e0c0782e1e0b0783e1a0e068361a0c0682c1a08068101a0e86438190d86430190b8642a190986420190486438140b8502c140a85020140005030120b04826120e8442a11098442011008443e0f0e83c360f0b83c3e0e0e038380d04834380c0c030100c0d82c120b04828100a0b81c2c060a8140205000140204000100203008080002,62)
def Q5:=[(0xaaaaaaaa,0xff803fe632e4,0x3550aea87bf23ad6),(0xcccccccc,0x3fff0001c1f83f07,0x25d42a30c9702300),(0xf0f0f0f0,0x3f80007e01ffc3f8,0x39e4cc78b1bd0380),(0xff00ff00,0x3fffff8001fffc00,0x3e79f0c121dffc00),(0xffff0000,0x3ffffffffe000000,0x3ffeff7dfdfda380)]
def X9:=i2 0xa4560000000014805a3460000000014569a1f60000000014345a0d6d012e7f4b3e899e38cecaa760200009d70ce7a0000139649ca08000271c600009c60cd9cc0001358700004d29e661b31ab00004c2a00001306200000000260452f0900004b99400012e2200004b806585f2a4f94b3800025283292100004a30e4f9127a1000049e064c1925e19283800000000000092420000248c32387000000000000122e590b600000000120e490130000000011fe200000000000011fc10000000023bde00008ee0800023b0519bf8c3500000000117e48bd100000000000008b92456b22a8715028a6144b40000000008912c470c0001114487c743d8400010f410000000000000000000000000000010e8686578000000010c8100000000000010c6100000000218830a8e000000002144709c3838b4189c000105c30000416080001056182438000000000000000041184000103a600000000000000000000040b1e01de00008060800020104ffe50000000000000ff457f14bf6900000000000003f589f9c8fcc1000000001f904fb2b7d80be994000000007d113e5980000f8a67c40bdf18000000007bd080001ef02f6e500003d91400000000000000001eb880000000000001eac6f50378ce3c29c0000f081000000001df4eef8177b0bb925dc42000077008000000000000768400001d9840000000000001d942000000003b205d59c0000000000001d488000000000000000000000748500001d146e881000000001d084000000003a0840000e80173d180001cf02e5ce718b386ac0000e181000038584000000007005b7f840000de4d6f1080001bacc00006ea0800000000dd02000036e30000000006d6300000000000006d5080001b50200006c4800000000000006c0200001afc200006bc1b5d8400000000000035d040000d721000000001aa22000000000000000000000000034fa4000000000000000000000d30700000000000000000000034b84000000000000000000000d2c10000343bc00000000000000001a18200000000000000000cf6b67a0b2dfd9492ca0200003268c0000c86a6401800018f46c5ee62e0b158c0000c449000030f8d87440000000030c140000c18c60b0800018282000060908000000000000606180000000000005f77afa0c0000000000002f88c0000000000002f6140000000000002f39400000000000000001798200005d0b000000000000000002e518000000005c7180000000000005c60ae2080000000000002e1840000b6cd000000000000000005b5080000000000005b40ad528000000000000000016a4200005a4280000000000005a022c559610c000058212be180000000057a1000000000000000002b99d5c82ae2156d2000000000ad6200002b40c000000005670800000000ac450000000015804abe10000000000000abc100002ae840000aae654c5aa1294f0ca761000029b140000a56b52a080001494a000052408000148c2a38751a128b8d4582a2820000286214284000050620000140889f860000000013ec20000000027a1d3cc200004f01a7784000000004ed10000000009d810000271a5380600004de126c1800009ae1000000001350600004d30a6904000099484c908000131c400004c60a618d30829821000000000000098010000000012f8400004b73a59912c8200004b012559400009522000025404000094e14a228000000009402000024f840000000049d10000000009381000024c8d245090cb4850a410d204200004800800011f468dee0000000011b06000046538000000008be6000022f05164a000000000000116028a080000000000000000044a3000011242000000002240511c20000000022304000087c800000000000008725000021c050dc200004360800010c0c84e9000021304000084634220800000000840241f08000107820000000000000000000004192a091d034a818140a12038d008a80023fb29fd0400007f023f708000000007e833ed380000fac47d223e809f384f9447c813e309ee1c00007b4200001ec08f5c200003d419e984f4827a213d009e784f3447981000000000000000003cb080000f18a78063bf080000ef8277a100001dd880000000000000000000007741000000000000000003ad69d50c000075213a711d20c00007404000000000e7c2738300001cd840000000039a080000000072a500000000000007281000000000e4c27241000000000e442000038c29bebcdb226c8800001b108d842000035659aa080000692b00001a2140000686100001a08800000000340080000000066ab000000000cc48000033008000000000000324600000c8c20000322098d9cc6826321318098b0800006282000000000c4c26203305580000c1020000000000000c0c20000000000000000000002f4780000bcc200000000178880000000000000000000005c6e00000000000005c412e109700400005be12de080000b7045b6100000000000005b22000016c0400005ae1000000000000058d1000000000b1425881000000000b0c200002c2080000add656c12b5080000000000002b4080000acc200002ac38000000000000000000000aac200002a531456ca1880000000014284a1025004000013e1000000000000013d0800000000000013b8c000000002741936209ac2000026818000099c24cc126411318498824c2126008000097c2000000000000000004b452524000000000000000000000000004a02000012784928a000024908000000000000000012404000048e1240391a308b10000000001131889044388000010d0800004321000010c040000426520b400000828240c42050800000000406200001010400003ecc00000fa8400003e811f020f784000000001ec18f41079c23cc100000000077903ba100000000076c400001da08ec08000000001cd580000728600001c908e404000038e1000000000000000001c510df1c6f4237810000000006ec200001b91000000000000000000db886b160000000000000000035611a6280000694200001a31000000000344100000000068423366000000000000033410000000000000000019908000064120000000000000000031e1000000000624c2e9516a50000059c6000016418000056562aa41486800000000000013f4800004f0600001391800004b96258200000958400002541000000000000024e3000000000000022f01132000000000000010f2000000000216400000000000000000105300000410200000f3880000000000000eb4000003a821d020000000000000000000000000000000000000000000369c00000000000000000000000000000033d619c10000000003342000000000000000000000000000000000000000be785d10000000000b71800002d0600000000000002c460000000005788000000000000000002a4c00000000000000000000009698000025041242089484388000000000000041900000000000000000000001003000003f8400000fa20000000001cd400000000000001c060dc20000000001b040000000003318000000000000000000000000006030000000000bc2000002e8400000b6200000000000000000000002c0c125e000000000000000000901047080000000000000000000001144000003960000000000000000000000000000000000000000000000002e580cd400700001 0x9b2c384b2496a4324b10d4c5681a6273d93109c0188093064e3d631f17018d89a0c543086289cac384e4318a429880f606281820084b0310a41988138c65286831f40b18d9eb8c54dfc62849601b1e90098b7803c4cc01218000847f49621918a4f58c426fc62024a1928b68c6c2fc6289c201f4e0009257a4b520925886262b40a3139ea9884df4c404923271e818f8b60c6c4c862a17c3144df01326eb0e1370c629026203d418a05e802137925895862147d31026d8cad0c063e81031b3d218a9bd8c509200363cc01316b00789880242f0010956c3947c61c217a4dd01d2667a292d37a49612398cc794c562d462713031085d98812a925885a62937931000f0c5038401095292d47b49621618ad018c4e7a062137831026c0c9879003e03a0084d961c26aa4cd2a125a8f292c455319a1598ad014c4e79e6213773101900cccbe466448c3271e318f8b48c6c4bc62a1743144d7009253b0e13512588446354d03149f99894dd8c4063e33d2f819e2668ca42e46285ee63c2f601e26a30e0f38c426ea62031e19e97a8cf02e06289a601e4d200926830e0f346283c40110b700417a01213358706e831412e004265807135587094c92c4d13102108ca501064e99e31d4ce18d9f80c64f3062a6e631431d01e97980f091404e99801d4ca00d8f0804c5a001e25a0090b600426424b1290c4080631a3cb18a0ef80a477802216a0084c6496251988077c6526e431424400d0b380384b001094a92d4a24962100cad00864e98e31d3ca18a9b88c5090c04e98a01d1dd0098b2803c4ac0121680084a1496a3d24b1078c568026273c93109b8188090864e3b831f16418d8948c542c8628984c3849e4962000c98f206283b40354bc00e8ec80442c401097a6284be19425f24c12f4648980c3849d4960ed0cd52fc66297831d36f18a120809858c01c25000849c4961b7188090064c2c431a0b318a25c30f12d864896c6344ba496a5ca4b0a34c4e94062149b31025b8cad2d464e83831f3ff18d9e38c54db462847e01a1d80098b0803849c01093e92d49a496261988106c6567fc3274c118f9e28c54dac62847c0274bb00fa5a007475c0262ba00f12600485800212ade887f69313c44969b524b08e8c6215e62049219525880d11fc0606d231423900c85700212bd8707f462536831011c0c942b462895c0364ad01a24880782b12589546304ab7a2253b0f906926a7f293136749617918f88dcc6215662049919f2480ca92a403c9420122f131e253b0e0fc8c4a6cc62031c19e9780cf02a862891e01e4a43149b2988128c65215231423d192250a4b0ff4c626c862023c198a500ca42a062891c01e49c4961b1988057063424a31448b008a3d24b1278c5678662136231024e8cad26c6523ac31f15a18d8920c5429c62892a01f48a009a4cb0e0d84c4014c31449800f1fc1894d80c4046c3250a518a24a007922402492ac3c49402017780f1249e88922c3e49061c247a4f92392627ea92c48d31f1fb9894c8cc407ee32533818a17700f8a1c06a3aa01d0a40042458cd12298789120404b27a225830fd2b187c950c384a649f252a4cd28926493e93149a49822998fd0f8c668326293fc3139fa1894f08c426bc62031a19f9758cf8a1866a4ba33323b19391a8c9475063e2ac31b12318a8518c5125c07c92c03549300fa4600792200268f8c383c14969aea4b074cc562aa62712231085118811d466a8e232b46518fa4298a4d70c401423144840149ada4b0280c408fe92c35a31004f8c511c003c90492c4813159e01884d64c403a431f15418d8908c5427862890002b47e014a37807d18c0266b0c3812049684ea4b0d5d25804031435649604e18811f18708a49333bf4969aaa4b0c64c665d46321d13158a9989c47cc42136620478199a370cad18863e8b431b47b00f23d00491e18706a892c09a3102360ca91dc0546a692c0993102350ca91d12586a462009818a23480791d58708e69324513199df1884d44c406303332e91990e80c7c54863623a31509618a235807d19c03c8bc01346a1a023800d11a98708d29324683101de8c50ba006412a0084717a2237b0f91b98708da93e3934961de1880b9c67c50a3351cf19484a0c511b007c8d603546701a22e0048e380108c863445d00822e8c91195e888c6c3e46261c1a824b1184c7c8c06351cf31522f9898348c4062e33e28419a88e0c5117806a8b802a45a61c1a7a4b116405469662009318a1c7007921987090693347d49923ca4b1138c668766273ba3109a51880c546665ca33228319492d8c9c73863e29431b11b18a8490c511d80668e402946600fa2d804d16001e8ae00945261c20ba4d8ee52587e663244c3102228c742446287e463044b31022a0071128c408a001c45001a22930e0ee125889262044418e8480c5114406a89e01d44a01aa2630e112d25a89292c4163150478c5112004c88ac384444962219899108c4082a32a3b718a08d00211558708a692d44e49620c18ad050c5476c62044d1959f80c9911c6284660271a600fa23004d10402223200908e00421f8070ed462811a0083b449621d0c7423062887a01d43c00e21d24b10e4c4c8706203b318a08c00210f925a87692c4133159d918808c404e34a01f43700888b802422c01085ef443b03100d10c74228628866030432012218b0e0ebc6283420110890040d018a50b866085a32442f7a221530f909187084493e41a49620b98f8eb8c405c833e19f18e8440c510b00245c633c42a61c1d68c50c5007a5c403c087004208a4c104804884e92c3ac18a20800c509805233c01108600421230e0d7cc404fe33519d18e8428c50e3803c5c233c42261c1d58c50c4c07a5c003c19c008842002107c06083a93041e3101d50c5107003a33601108300420d30e0ea4c404f833519a18e8410c5105d87082c314415008840802104866882203419600e20830f064063832a01c4357a221a30fd0c187c856c3842949f21424cd09526284692c42131f21018cd06cc6283262041819fa0a0cf904c6667623153a818a18900fcb7c07c4f603525a019a07809c8c003634601318f0088a4803c4580121000084077a21fdb0e0e9d2587de6203e818e88a8c541fc62881833440a61c1fd24b0e98c408123363ee18a1f380441f80107cc6293e500e203bd10fe587074a92c3f331f1f69880b7867c7c831d07d18a2030048b740908066283fd61c200a4b1000c547486203ec18a1ff80a4f8c0220f80083fd61e1c70070fd80387ec0343fb7a21fd30f8fe587074692c3f231f1dd9880b7067c4f23353e218e83d8c50fe006a7ee02a3f700f1fa8074fcd8707e492c3f100883d0020fbde887dcc3e3ed61c1f624c4eed2585b633e27819a83c8c50fac07c6460263e67a21eea4b04506287c263c3e67a21f28040f80c407c0c3c3e161e1ef988044c0107baf443e87a21f3b0f8f918707c69313e24961ef18f8854c4c7b86203a218a18880f89dc06a4b203222f0130890021035e88816c3f40861f202b0e101127e8049333fe4989fe24b4fd12587426203f019f1f50c50c3c07e5b203e27601a92b80cc8b804e31c01f3e90099ed80444440120f00083d17a21e230e4f058707609363a74990c618a4520c4a2206210773101cc0cc8e3063c7b06343d60191eab0e0f012587a86363af3151d3189862c63a28e31907618a1e980d8e5c04c7160120754961e8bd10efd87077293e3ae49b1d2a4c8b60c7c31462914631283a1880e7c67c72c33238a18f1e80078b5cc9079c92c3ab31a1e698a0b5869072a0303910121e598a05146307120103c361c1e4a4b0ea8c6c7486323c83151e38ca462463a28631907318a1ca00c8f180547100123c49281e1b0f0ea526874693039319819c00a0ef405077a0343c17a21e030f8efd87077093e3b449916a98f89ccc6a31062914131288798841c8c4073c33e38718f1df00d4ef00527760113b961c1dc24b0edc63a0e23143b50141da24b0ecc63a0e031432301816a0cf0b4c678760f443af61f1d730e0eb527c75893135f4961d598f8ea8c627526202d219f1380cd41bc62873a03e3900131c90094e4003470c0123a77a21d330f8e958707489313a34961688cf89bc66a74431d06e18a1cfb0e0e7925873a62a10e18a8368c50e4404c7380122d019e13700d0e61e8872ec3e39661c1caa4f8e5126272692c3903151c91880b3c67c4da33506c18a1c880f8e4003a71e01238e0041c480a0e31e88716c3e38a61c1c424c4e1d25870c62a38519f1c20c98c3807c4d803500300419200a0f65e887aec3f3d261f1e7b0e0f3127e7949333c54989e124b4ee925876c63e3b23191d898acea0c5474262630d19f9668cf89ac66a4ac33322d1938c68c7c61063a28031910c18a8350c50e8007e73603e39a0199cc809ce3404c7060123820079bd30e0da925a6ba92c22c31388598841a4c4068232733618f9960c6cd70c400d031435b4960339880df804c6fa92c3683109ac98808ac63621431506618a1be00acd0003666a01332b0079ac30e042525a0ca92c3574961bc989807c6286f4c383764999b3a4b4d552586186332cc319115189c420c420c862034919999f8c9ccd063e65431b37800f16598f0c2cc7a59463c33e1929bb30e0d992586ea62030a19e9648cf0dd063a0c631433d01299d0064d952586e431d06218a1ab24b0184c406dc92c3633101148c6841c6286660113644969b124b0dc0c4045032736f18f9b68c7441862a0c031433c0139b6007ccc802665000f05f4961b480d0b20c786ac92c36331482f1880da9e886d0c3e36761c1b324f8d952646c893136249816398f8994c6a44e62505d31019d8c94d8407c6c003535f0071ac30e01712586a633535b49602d9880d680526b0c382c649902d24b0d5c0546ac01235361c1a924c8b14c640b262034d0071a68cd0d758706b89333594991aaa4b0c24c6658863226431492a989c414c420b06203481999a20c9ccc463e64e31b32518a9aa00ccd440526a001f34f00d9a7004cd3001e69600934961c1a424b015cc4068e02a33a0131a30078d112580ac62034300f161a4f0cf925858463c26319a1a0bd10d0187c67ec3833d49f19e24c4ced25858263e26231a82a9880c8c62867403e33900f19c0020ccc65065e6203367a219ab0f8cd187066493133149619818f8cb8c4c61033e26119a8820c50ca4050658f4432b61f19530e0ca126264e92c3254961920c7414c62864602638061c1bfa4ccded2646ee92c3733199b8989cdacc4a6bc62134a3101838cccafc6644c032925419390f8c6c40862a0a43143450199a1009ccdc03665a0133260079910024c7d87a632c3830c4960c198a8c1866c60632a30b49617b0070c7de88638c3831e49618998d4c28c4030431e31c62418d8040c6587061292c1813151810ca8c6006a62e01d31600897f00705f4638628c483134a40be0c70bf403862231c31000e0bd98a0bf065061c01c30b49618630e0c2927a61292c3051951840074c1987060a31430049618030e0bf9278606c383024961809898bfcc405fa32a2fc18a19030e0c7527a63492d31549618918acc3cc4e61a6213073100bd0c78c100545f601e2f849897924b4ba92585c862b2de31396c1884b30c4057c32b2b818f9568c50bc58705ee92c2e131a9659880af466a5583142ab31017bb0e0b5cc425946202aa18a17b0048be18705e092c2f53101700ca4b7464e5e831b2d618a9648c50af005256e0132a9004178b0f0bc58705906202a818a1778078bb40245de93c2ed49e17930e0bc12785b86252c73101538c50bb803c5d80122c64961531880b14c4054a3142e800f1520020a8c6285d00342ea49616a9884b10c4056c31f2a218a17480a4b9c03e5cc0132e361e170a4f0b8d8705a83142b20089508020b858705a63142b10089500020b918705c493c2e031e1690c50ac002253e00829e18a16f30e0b7527a5b892c2d131016d8c50b6802253a00829c31016ba4b0b4cc685a003029b31016a24f0b4cc785a093c2d861c16b24f4b552585a462a2d13131578c74a6862859e0262ce009165a4c4b192585326202983101618c94b2d87059092c2ca31015d8ca4a5c6285840252c849e16324b0a58c4058a0292c349616124f0b312585926312c73109621880ae863e52a3142c100d960004caf527857ac382bb18a15d98f0af987057863c2ba18a15a24b0ac4668568c382b249e15898f0ae187056e93d2b649615a9898accc4056032a2af18a15624c4a99258538621299310155a4b0aad8705306202ac61c15424b0aa8c4054032929718a15424f0a78c4a54801e2a401a15324b0a6cc4252c6202a5014951807ca8527854063c29e49614e30e0a6d25853062029949614b98c4a58c4055a92c2a93189539884a88c4053e31f29d18d94d0c54a546285f292c2f33189759884b94c405be31f2d918d9668c54afc62857201f2ae00994a00209a8c404ea6212693100808c50a3c63051e62812a49614498809a062851492d2884961491884a44c404fc32b27a1939480c7ca386364e831526718a146807ca3003a2f20131000041331880a246521fe31428a49894424c09f0c524f262526531007f0c50a1c03c4e66212643100bc0c7c3f462850a01f2840099391880a052584fa62027118a0ba80443f00104fa93028249894024c09fd2584fc63127c3101380c505d00221f600827a49893ca4b09bcc404f031427700887d00209d52584e492c27149813700409d12624e692c27031513798985cc63a1f231426d01313600489992584d46212693101340c743e06284cc9300f7310131807099cc4a4ca62126431007b0c509880364c201328b3129431884a0cc404f631f27618d9358c549806282e40130f500412f00409552584a632a25c00892800709646384b001c24f19412aa4b094d2584a46262513101280ca893c6284ba92d25b49612d18ac95cc4e4ac621254310127007891de88474c3822c49610f0ca883465041801c21d1951058ca087065441432824a018124b0e08e125845662021b00f1048070868c6c4106342477a211bb0e08a925843232a207194103007091065040a01c20419412024b08f4c4045231423c61c12124b08a0c4048232a23f19410c007880c03847a63420219411e30f08046504006341ff00e0ff0ca08e40683fa6341fc19411d3d108e187c46ec3822749610b8ca87ec65046c03521201411a007084405046401c19500e1178c7084005042a01c20f1941130c7089402044831c22300811498a088802044231c22300e11330e089526444892c22231291098808b1e88456c3e22a61c11424c489d25844001021a7a210e80c0871870434f4421449610a30e0879e88436c3e21961c10c24c485d25842c63e215313109988084867c4223321951951080c9883c628410c382004960fb18807d4c403e862020b01210524b07f8c403e631420861c0fea4b07e0c423e46201f131010124b0810c403e03142024980ff80a08018703fc9321fd4960f798807f00523f0c381f50120fa24b07c4c403ecc381f34990f924b07c0c4a3de62020d61c10624cc82526440e92c206319902989c80cc4a4026211fb3100fd0ccc7e464e32a31f1b418d8fb8c547b8628498f4424b61f92430f891987048a93f24349991f24c48ed25a46a92c23331f91898cc8c0c5645c62722d31090f988083803c3da01c1e57a20e9b0e06ed26436092c1a231b0c618804fc6341e83141cb3240f518d07292783d0c381d24960e698f4724c783ce6361ba3130d7988068465431631413e00707980206b98703409421e57a20e8b0e072127c3729321ad4960cf98d8628c4030633e13d18d0790c5079002438e6481b63120ce0cd07886503040481e049e0ef98a07786503b6c3c1d661c0ee24b06e0c643b462a1ac3100cd8cd87646543123141d801489e00383c40103acc3c1b74980cd18d075405038c93c1d37a20e930f874587038a93e1ab4960c4188060467c2f033513b18d0780c5074006a39e0291cd7a40e224b072987038c92c1c33100cc8ca861c62827400e0ef0040e124b066066838292c1c661e0e024b071187038292c1c161e0e1b0f070987038092c1cb61e8e4b0f072187038e93d1c54960db18986fcc4032e32a18618a09c80383b801032433419419a0ddbd106e987c372c381b84988dba4b06d8c7c36a6201931950d20ca46d063c30a31418001f0bb80d46cc03a1da0081ae7a20d73d105fcc7c360f441af61f0d6b0e06b126235692c19131508198805f867c2ec33513718d0358c506a807c3520261a80088d21890681e8833233c1a07a20cb0cc06606782fa03c1941920ccb0f0660c7832c9301943180d13d1068587c33ec3819e4988cea4b0670c7c33663119a3100cb8cf865464c32631a19218c8c88c505f007c2e803519001307600203acc4030e63c0ea3100c3b0f0631e88316c3e18a61c0c4a4c462125830c63e18531308198805ec67c2e63350e918a0bfa4b05f46682fec3817d31e0c1b0e060927a30292c1803130bf18805f06542f63141754980bca4c45e12582ee6261763100ba0ca85cc6283d6f441e961f8f330f878d8703c293f1dd4998eba4c475125a39c92c1cc31f8df18f86f4c663786271b23130d8988469cc4034c33f1a51998d18cac63c65431c32718d18a8c20c505e807c2e403513600707400205a9e882aac3814849609f98a85b80202da03216c61c0aa24b051cc4027c31e16a7a20a9b0e051925827a62a1671940b300a05892582b862014518a0afa4b056cc4028831415a61c0b224b050cc402c632a16119409e0c785800542bc0281590080ae18d056c6682b00101591940ac24c05698782ae01014f18e0a700405346382a201015101a0a7b0e053926429a92c1423100a600a4555e882a8c3e15361c0a0a4b04ecc542a40351500088a58040514c5028832814200e0a43d1051d87c28cc381434988a0a4b04e8c78274c3c13800809fbd104f987c27ac3813c49889da4b04e4c7c26e6201707a20b7b0fc5ad87c2d2c3816849f8b2a4cc5752622ac92d14a4960a498ac500c4026c31e1307a209130e045526622092d10b49607a18a835866419632613261c090a4b0428c401e631e0d50130650068481e88212c381307a208fb0e04212581e462a0e719f06a0cc832464c03a01c12e19406800904b065025400c0b3496092988041c62819e01a0c800709230e04a525820c6201281950938ca03c463c1a60320c700d09298d04918781fc6400e019e0690cc0481e88240f4402001408f0cc0489e88242c3e11f61c087a4b44152581fa6340f03150730cf837866018c32611d01a88e007446863823031c0fb1a00760c7037407818a01811431408a3d1044cc7c1b803011592807d0d004486381b603c0eb49a07524d04424a021ec380f932007498a036867821c04a00300e0868030425e88212f4401f01408398a03dd2681b263010b7a208530f842187020c93110549607b18d039467c1b03300d1193082007440c01a1fe92c10131007c0c503fd2601ee6200fc49807c18943dcc402006250fe31087e98803ec63e1f431b0f918a87b0c503acc401de63c0ea310077b0f03900781d6f440ea49607a3d103cd87c1e4c380f149887824b03b8c7c1da62606b3100760ca83a46281c603e0e431e073b0e03992581ca6200e318f06800983840201b292c0df00886e0c703652581c092d0de49606e98ac36cc4e1b46210d83100678ca033c0381acf440d561f06a30e034d2621a492c0d131006800f833806219a01e0c8194065bd1032987c192c380c749886324b0314c54268f4413361f898b0f84bd87025a93f12b49989324c448d25a23692c11931f88b98cc458c5622262710c31088118803d46681d031e0e201f06b80c033004c18801a0bb61c057a4b428925811462b07f31383b98841a4c4006e33101b1938068c6c284c4018232906818a05024b019cc4017e0260be4960569884278c4017a32b08918f83f0c6c1d862a0cc31402301280d006c03001e158c3909d61c03aa4b4195258176c380b9499855a4b426d25812263308831583e989c1d0c420c86200511998268cc806464e01631b0b961c05524b02e0c401083290b718e83d0c6418c62806c03101400c854a4b02d463a0c431409c49603098802cc01c15092d0a7496059188020c6560f83270b118f8398c5418062803002701000c805003c2b1e880be92c0ae01a0563d102712580bc620012192857bd102b587c156c380aa49f054a4c82a126214e93008231483d9894174c4009833e03419880b8c9429807c14a0350a400f04eb0e017125806663109919a85024b016cc4004a32509f01484eb0e016925809663209c00904cb0e02612640b262004a19904b8c9425403c12a0340a261c050a4cc27926413692c090319846189c1c8c420b06200501998248cc80ec64e06232500918d84d00cc25805212801f093004848b0e024125810262a07131003d0c9823c62806003100500684680702312580e062008a7a2044b0f822187010e93e086498842a4b0210c7c1066310823100408cf81bc62809003e02f01880400341fde880fcc3e07d61c03e24c41ed2580dc62007a19f03c8c5011c07c05c03100400683abd101d5e880eef4407661f03a30e01cd2620e492c07131f03818c81bcc540dc62604619f0168cc401c6320da03e06c01303580381958700be92d05c49601618c419d2580b6620024192832b0e016925808a63205e49603098800446320bef4405e49802e30e016d2640b492c04431901598941640520d2c3806849983324c81912580c66330623138301894174c420b062004f1998218cc80e864e05432501618d82b80cc15804e0aa01b05400782980240a4c6004a3300283180120cc01458700a092c04f3100138cc005464c00c31a02301800a009801403409692c045310025a4b0110c4008232504a014822a4b0110c40080325042008020a4b0100c4009a92c04c310824988012063e08e31b04618a8218c500fc04a07c01b03d00781da4b00e8c4007201e03361c01624b004866006a01003361c015a4b00a4c6404a33202018a01900440b187005692c0283190120cc804464c03e314029496014188009802004a92c02431001024b007cc4003c32603761c01b24cc0d125a06292c03031981798ac0b8c4e05a62102a3100138cc808c06404402b010013010807c07401002433001119800924b0044c40036f4401a61f00cb0e006126202e92c01631000a8cf805007c026031010018007807801003401af4400c61f005b0e002926201292c008315003988001867c00a03e00401300180203098701809330bc49905d24b02d8c661686270b03128519884248c4011c33308b1938400c7c1e06360d431505218a02700cc0f006407002701c012807006c00801e9ccc384e2499a6d24c93592589926334c4313a59989521cc428ac620440199a1b0c9d03863e7b431b38118a9908c50be806652603225f014926809c7b00362e2013135007861802400401000001f 17 5 13 11 1
def Bh:=i6 11 24 0x61c00161c4e4318ce4194ce349980100fce00094e00134df4964db61c4dc318cdc195cdb49900161c4d71934d80094d749600161c4ca61c4d200f4d20094d23104ca61c4d018ecca18dcca61c4cd00ecca00e4cb00dcca3198014964c818ecc54964c600ecc53138013104b461c4c218fcb461c4bc198cbc4984bd1924bd18ecbc00fcb4496cb54964b561e4b8195cb531a4b6193cb500ecb43128017a248801a4b161fc8861c4ad01b4ad01a4ad61f4887a24a93184aa00f4a961c48861c4a749f488499c88314ca3194ca34994884964a0194ca0498c88315c9b195c9b49649c194c9b49848861c49800f49801f48801ac8861e49402049400fc887a248d61f48d61c48d49f48d498c8d31f48d00f48819a48b61e489020489009c8831080161c457314c84014c84499c5749647e315c7e015c7e49647f014c7e49945761c47a00f47a00947a49645761c477015477019c5761c473496474499473014c577a246701a47061f46761c46749f46701f46701ac6761c46849946831046801a46700fc577a245c31a46461f45c61c45c31f45c31ac5c31345c01ac5c19245d01545c009c5761c459015459007c57004c5731000161c44100e454496c4161c44f01ac4f01a45000ec4f496441195c4161c448496c4801ac4a49644801344818a441009c4161c442496442313442310442008c4119980100e43f496c3700ec3c00e43c496437496438313438310438008c371938017a240f61fc0f01843201243261c43161f40f7a242c19842d19242d00942c61c40f61c42a49f40f499c0f496426014c26498c0f61c42449640f61c42231f40f319c0f01841f31041c49841d00ec1c318c0f61c41a31040f19fc0f61c41518a415008c1519f40f199c0f19a41101a41161e410013c0f18f8017a23db19a40c61fbdb61c40919b40961f3db7a240600940661c3db49fbdb314403499bdb4963ff3153ff014bff498bdb61e3fd496bdb7a23f561f3f561c3f501abf500f3f501a3f600ebf54963db61c3f14963f1008bf119f3db7a23eb61f3eb61c3eb498beb01f3eb18a3db009bdb7a23dc61f3dc7a23e50083e561c3dc498bdc4963dc61e3df61e3e03103df31f3dc7a23dd3103dc008bdb18d8017a238231a3d861fb820193d661c3d331b3d301b3d361f3827a23d000f3d061c3824963cd3143cd49fb823143cb499b824963c63153c6194bc60153c6498b829283c361e3c3496b827a23bb61f3bb61c3bb01abbb01a3bd014bbb008bbb49638261c3b74963b718ebb731f3820143b54963b318ebb3319382315b827a23a961f3a961c3a949f3a9498ba931f3a9318ba93103a93153827a23a261f3a261c3a2498ba24963a218eba231338201fb8261c39c49639c31539c00939c01f382019b82013b827a238e61f38e61c38e49f38e498b8e49638e31038e01f38e00eb8e00938e00438e0133827a238461f38461c384014389498b8449638431538419f384193384009382007b8218a80161c322499b2201337e49637c015b7c49932261c37831337900f37849632261c37431037418eb74319b2218eb72313b2231036c18fb6c49636e18eb6c00fb6c312b227a235f01a36961f35f61c35f49f35f49935f498b5f314b6349835f01f35f01ab5f00735f310b2261c34b499b4b49635a014b5a49934b61c35601535600935649634b019b4b61c352499352014b4b00fb4b00db4b009b4b19a34d007b4b004b4b31032261c34649634601534600f346019b2249634300f343013b227a233861f33861c33849633e49f338498b3849633801f33800f33800433800db227a232e61f32e61c32e194333498b2e49632e31f32e31032f31332e009b227a232761f32761c327014329498b27496327007b2249632318eb23013323004b2218a00161c2fb7a231e49631e49eafb62431b00831b496afb61c31601ab1600eb16008b164962fb6243134a4313315afb18e31000e310313afb00e30e310afb61c30849630b49eb0849630800eb083102fb61c30518a3050152fb61c2fc4962fc3132fc61c3003102fc49e2fe1952fc18a2fc00f2fb01980149629461c2f461c2f60092f63102f418daf4318a9461c2ec61c2f149e2ec49e2ef00f2ec49e2ed0092ec310a944962e6014ae601a2e800fae6009ae631029461c2e061c2e349e2e061c2e131e2e018fa9461c2da49eada4962da18a2da008ada18da9461c2ce4962d749eace4962ce49e2d331e2d33152ce3132ce49e2d00132ce0092ce18aa944962c061c2ca3102ca318ac049e2c8310ac04962c5014ac53102c04962c349e2c200dac0009ac018a29461c2ba61c2bd31e2ba31e2bb18a2ba00fa9461c2af49eaaf4962af3132af61c2b43102af49e2b131e2b11952af18a2af009a9449629561c2aa61c2ab3102aa318a9549e2a8310a954962a3014aa301a2a400faa331029549e2a031e2a018fa9549629e18da9561c29b49629b18aa95496296310298318a9631029618a295004294019001310a8c31028c18fa8c31428f18da8c00fa8c00ea8c312a60498a87194a8949828700f287310a6000fa84009a84310260498a7c49628149827c49627c318a7c49827d31027c18fa60498a7749627718a277008a7718da60496275498a6c49626c49627249827131526c31326c00826e01326c00926c18aa60310a6831026818ea68312a61498266310a6131026100e26300da61009a6118a26001480100825e496a4e008a5c49624e315a4e18e25800e258313a4e310a4e49625531024e49624f31324f31024f19524f18a24f00f24e0138017a21ed61f9ed01824a61c24961f1ed7a224761c1ed49f9ed1942444999ed49623f19523f49624019423f4989ed31a23d61e23c4969ed7a223601a23961f23661c23601aa364961ed00e23431f9ed00e2323199ed3159ed18e22f3139ed3109ed7a222061f22061c220314229498a2049622061c22149922149622100e223312a213102210082203101ed7a220f01821d61c21c61f20f7a221a61c20f498a0f49620f31f20f31320f61c21431020f19f20f19920f19320f18a20f00f1ed61c1ee4999ee01220b49620a4991ee61c2084961ee3199ee3139ee3102043129ee4982023109ee61c1fc0141ff4991fc4961fc0149fc3101ee1999ee1939ee61c1f818a9ee61c1ef0121f54961f44991ef4961ef3101f13129ef3101ef18a1ee00e1ed00d8017a217231a1ea61f97261c1e731b1e761f1727a21e40091e461c1721941e249f97249e1e03141de1941de4999724961d861e1db3151d81951d80149d849897261e1d50141d54969727a21cf61f1cf61c1cf01a9cf0149cf4961727a41cd31f97261e9bf61c1ca61e1bf61c1bf49e9bf61e1c64961bf61c1c461e1c061c1c061e1c14961c03101bf31f1723199723139727a21b361f1b361c1b34989b34961b331f1b33101b318f1b300e9b33131723109727a21a861f1a87a21ae61c1a84989a84961a801f1a80131a80089a831017219f9721999723121a41959727a219061f1907a21a061c19049899049619031f19031899031019061e19831e19819f19049819619319031819418d19018c99018a19001319019517219397218a9727a218561f18561c18549898549618561e18731f18531318518a17261c17b49e97b49617b31317b61c17f31017b31e17d19517b18a17b01f17249897349617331317331017349817519517318a17301a9720098017a213661f93600816e01916d61c16c61f1367a216a61c13649f93619416601416649993649615e19515e49616219415e01515e49615f01415e49893631a15b19a15b61e1571941594981580081574969367a214b61f14b61c14b01a94b01a15100894b61c14c49914c49614c01494c00814b4961363159367a214161f14161c14131414419414449894100e1424961413101367a213761f13761c13749893749613761e13a31f13700813831013718f1360078017a20c461f8c461c13261f0c47a213061c0c419412e49f8c419412c4998c400612a4961271951271941274988c431a12561e1244968c47a211c61f11c7a212061c11c19811e01a91c00e91c4960c418e11a31f8c418e1183198c43158c49281127a211331f11318e1123138c492810d61c10d02510d00610d3108c47a210361f1037a210961c10331410749890349610300e9030069033100c43101013128f64980ff3108f63100f64980fc18f8f618d8f618a8f63128f73100f718a0f619a0c47a20e961f0e961c0e94988e94960e961e0ef31f0e93130e91950e97a20ea4960ea18a0e918f0c461c0e34960e33100e331e0e418f0e301f0c40080e14968d80088df4960d83158d818e0dc3138d83108d84960d93100d80180c47a20cd61f0cd61c0cd4988cd4960cd3100cd01f0cd00e0cf0188cd00f0cd0130c47a20c561f0c561c0c51940c84988c54960c53150c500d0c400480161c0021948c14998020130bf4960bd1958bd49900261c0bb49600261c0b73100b718e8b731980218e8b53138020070b33100b118f8b13128027a20a401a0ae61f0a47a20ac61c0a449f0a44990a44988a44980a401f0a401a8a400f0a431080261c09349989349609f01489f49909361c09c00909c49609301989361c09749909719289701489301a09500f89300489331000261c08f49608f18a08f19980200e08d49608c1938027a208161f08161c08149f08149888149608131f08131888131008119f08118f8027a207961f07961c07949887949607919f07918a07918d8027a206b61f06b7a207561c06b49886b49606b31f06b31906b31506b31306b01f06b01306b00706b18a80261c05349985349606749905361c0654960533198533138533100613128537a205e49805e31085361c05949905949605901485931005301985301385300d85300785300485318a00261c04f49604f31004f01980249603d31083d49604a01484a31003d18f83d18d83d18a83d49604431004418a03d00804249604031004001283d00d83d00783d01900249603931003900f03901380261c01d49981d00803549681d61c03200883249601d31981d31581d31381d31081d61c02b49602b31001d49602831002819901d00802649602431002401901d01581d00f81d49601e31001e19301e00401d0128027a200f61f00f61c00f49880f49600f31000f19f00f01f00f01880f49601131001101800f00f00f00d8027a200361f00361c00349880349600331500331000319f00301f00301300300400300780200400100f800
def Z4:=d3 q5 u9 11 Bh
def a1:=e7 q5 z5 K5 (i4 N7.toArray 0x40a0620000000000036d5000000000000e95000000000050aa8000000000310488000000000001a930000000000a22b30000000000032680000000000000280000000000036d5000000000000e95000000000060aa80000000000098620000000000010280000000007206680000000000004e8000000000000504000000000761268000000000e61a740000000000001930000000000012b800000003171126c0000005de82599300000000e41610c000000000088d93000000028408ab700000024e208eac000000000038db80000000187189b800000000e4409830000000000312d50000000007092a8000000001778eb30000000121a92680000000000004880000000000010280000000000312d5000000000a392a8000000000078e7500000000009aad50000000000001d8000000000004ed5000000027239115000000000a2566800000000037a2b3000000009533c73000000000000eb3000000000000eb30000000000b0e750000000f1699df5000000000409d030000000000004c300000008381d08c00000000091b2f4000000000020d93000000000e61a74000000000070d93000000001811a6c000000030208e6c00000062c824d94000000000000293000000000071a7400000b9d480d09300000000006129700000062e710e6c000000000022af40000092ae4a39130000005eaa4e073000000001723113000000000e5127400000000000927800000000120926c0000000244a39130000000000ae073000000000005473000000000624c7800000000003106c00000049ee51a74000000000000a540000000041a488c00000000121926c000000000051274000000000002a74000000000000593000000001360b14000000000000193000000000001274000000000000193000000000000193000000000098b1400000bd0e6205930000000000056780000000000a9313000000000001254000000000722a5400000000071848c00000000004118200000bc984a391300000000004b2f40000000002231130000000000651130000000058a39130000000000001930000000000002930000000000c0a6c00000000000184c00000000000311400000000070cd1400000000005511300000000000044400000000121cd54000000000000a540000000041a488c0000000000c508c000000000004f1400000000001628c000000000000184000000001360b14000000000000274000000000003274000000000000674000000001360b14000000026a20a54000000000002a74000000000004f1400000000000627400000000005267400000000000509300000bd0e6091930000000000013140000000000056740000000000057130000000000a9a74000000000061254000000000005654000000000d25d380000000000012540000000000025b800000000154929300000019840de5400000000003519700000000000019300000002f211e6c00000bc8e30926c0000000000004830000000007206a80000000000025930001515c784d08c00000000f7622b40000000269c508c00000000000267400000000004b27400000000e62244c0000002c831552c0000000000692b6002f288c44acd2c00000000124cc8c00000bc8959b1220000000000026930000001cc28d46900000000004ac550000000000b0ab7000000000cc24530000000000a9e93000000000000ab3002a7310614ac530000001d0120d2200000002e931293000000014921a9300000002ea2269300000002e9a111300000001892511300000002e2a25130000000017a9e9300000000007a27500000000e1492680000000000224280000002c811610c000135a49811aac00000000c41599300000002af35a6c00000002af359930000000161160cc0000006107b128c00000000159591300000000159591300000002af9591300000000074058400000c41e825a8c00000000e41610c000009bd32312ac00000055e625993000000000003eb8000000000009a4c000007b8339208c00000000000c88c0000005ea82599300000001281608c000137a432312ac00000000123599300000abc81359930000000000055f8000000000f386b800000000073064c0000091c97ad19300000000e11c88c0000002c622552c00000002682559400000000548a6ac0000000000002780000000002c112c00000abc91621330000000000055f80000000000055f80000000000aa9f8000000000f0a89800000000071902c0000b4106165854000000000000a95000000000021ad30000000000002b4000000000000295000005986160ad3000000000004ed40000000000002b400000000e8206d3000000001148d93000000000001ad30000000001312760000000000006b4000000000051ad300000000e1c0eb30000069cc408d95000000000002593000000000049193000000001348b140000000000025930000000000026740000000000026740000000000026930000000000026740000000000526740000005ce6225930000000000002b4000000000002593000000000088933000000008360933000000001358a340000000000002330000000000002b40000000000006d300000000133893400000000e60c6690000000000889330000b20c22b4314000000000088ab30000000000042d40000000000002b40000000000052b7000000001408eb3000000000055133000000000000ab30000000000012b300000a10614e0530001438c37c0ad30000000282aaed7000000000000ab300000312e71053300000000e6090490000c5a46141056000000000050ab60000003469312d50000000000636b60000000000036b60000000000032b60000000000036350000003162344750000000014392b60000000000036b600000024e14589500000bd45825a6c0001549c7814eccbd56941c829b076000000000d48eb600000001a9312b60000000000692b60000000000686b60000000013258750000000000012d50000000147358750001318838252cc00000048d32307505e51388359912c0000006114232c200000003069b055002f6a28e19889500000000129a5840000000000a309300000050e6491930000000000506930000001cc1610690000000000206b600000000152304900000000009c455000000104188ea9000000000022668000000001724d2800000000131451500000000818d50900012398648b2a90000049c78a0acc0000001c629c6ac00000024f36589500000aa4e3c0acc00000000009daac00000002b814ecc00000000079daac00000a9c739248c00000000e11912c0000000015a09960000000000032350000000000692b6000000000002ad5000000000023269000000000004e350000000002246a90000000007aa456000000000f692b600000bc9249b2c2000000001814ecc0000000000002330000a49cc408c5600000001a41a6d50000069c41892a900000001819c454000000000e60a93000000000e09274000000001150a93000000000e50e93000000000a2267400000024e48b475000000001160a93000000000002a930000000000052b300000000000259300000b9d040a6930000000000a0a760000000000002330000000000002760000000000002d30000000000002d3000000000090933000000000004593000000000000a760000000000026930000000007346690000000011488f500000000e609049000000000820462000000246225915000000000cb09b50000000000059150000000000002b60000000000304620000000000205160000000000459b500000000003d51600000000000044400000002a7222760000006222a926c000000000018595000000250720983000000001325875000000000925915000000000025915000000001325875000000000004c750000000007310750000000000312b60000000000004c30000018838b208c0000000018a9a6c00000062221d66c00000b1d01ab09300000c1c8288e6c0000000149a926800000002d2a926c000000000020eb80000000000518830000004502ac88c00000000131c88c00000002359248c00000001271848c0000000000411820000003122a92680000000000656680000000000c0a6c0000000000019820000000000b328800000000000566800000000005566800000000000004400000025020c88c00000000000608c0000000000c504c00000000000018400000024e8206b40000000013090ec00000000073326900000000004c88c00000000099048c0000004523a9c8c0000000000000830000000000392b600000000e6232c2000000024718956000000000004eb60000049cc4184560000000000a926800000000131591500000001241d9150000049c820d0760000001c418b47500000024e1259b5000000001524e34000000558248e760000001c81b347500000054e62259300000a9c8308a7600000000004cc550001489c352259300000000e6089240000000000104f6000000000004e350000000000992b6000000000004ed5000000000004ed5000000014638a6900000000003d4560000000011a4ab300000000e48a5b500000000c489ea90000006123092cb00000000183c4550000000006b10f500000000122587500000000123d875000000012490aa70000000124088f500000bcab36104900000000009c45500000000000269300000304f12546900000000000048200000000040bce80000000000404f3000000000000a7800000b846b130f3000000000050a570000000000209b8000130b083b9c58000000000c45cf40000000000050980000000000012540000000000611b8000000010c21c5800000000081289800000000170cc5800000008274309800184186e790ab400011186e790ab494504186ec154f40000000000a4cf6001830a504a88f60000000081aa0f60000000011154f700000a902314d870000000128610470000000000000f6000000250408c47001c8204f77d26c0000004481aa0ec00000000040a0ec000006a8e4abd1600000bb11339058000000000001e9300000059447dce80000000148990670000000000020980000000000410f80000004944a8cf6000000014822c67000000008140c470000000000010e80000000027221930000000000030f30000000000002b80000000002c5e6c00000000181c597000000102311d0c00000059e4620f40000000000004f3000000001315e4c000000000003257000000000060a54000000000000257000000000020a980000001c5490c8c000000000061d140000000000a488c000000000000254000000000060a540000000000612540000000008391820000003d07b128c00000000083da8c00000000081488c0000000107bda6c00000000081488c0000001c811490c000000000001ed4000000000094597000000000048a54000000000011e3400000004921d8f40000820c27658540000000014790f60000005458bc66c05d682046299d96000009228723056000000000038acc000000001338acc000000007411ecc0000000000130f6000000018710637000000000c3c4540000000000050f6000000306821c56000000000021d16000000202c392f600000056283904c000000204121c6c00000002283904c000000205619c8c000000000cb50e8000000000001c8c0000000008391820000000000056370000000c413b2d700000011823d0760000000000000f6000000010121c62000000582723e8c0000000000b9e6c000000000822cec0000000000410ec0000000081b20ec00000000040a0ec00000051843bd160000003083ba0f80000000288390580000000000048f40000003d44bd90700000a4583410e20000000000020980000000000020980000000000410f8000000024c20cf6000000018822ce3000000000021de80000000000c10f3000000000000278000000000002098000000000419d18000000000002098000000000b40c98000000026fa48e8000000000000098000000000000298000000000000298000000018821c58000000000002098000000000002098000000000f20518000000000000298000009bc8138ed800000002b423cf60000000288260e200000abd1820cf600000002af258e8000000000000018000000000820f070000000008910e20000000008090e3000000000822c67000000000441c62000000000001293000000182fa105300000048247d05300000000000029300000000000569300000000553e1f300000001e43a2b80000000000004e20000000000011b8000000000005678000000000120b1300000000003d05300000000e19905800000000e40d0530000000000a8678000000000009c82000000000000498000000000a2044f00000000c4089f80000000000984980000000000234380000000000abc980000000000acc980000000007088980000000000a869300000000004e0530000000000a0ab30000000000c0ab300000000e40d45300000050817d662000000001899c5500000004f899055000000000000aaf000000026a0bc5500000000f32485500000000009d8550000000000a0ab30000000012ad0530000000000b0ab300000000013905500000000000568f00000000f520662000000000a3d8550000000000204e20000000015912620000001c3598898000000000001c82000000000004c5500000000e124c5500000000133d855000000000009c82000000000009c820000000000311b800000002ea21a54000000000002b130000001d8495d140000000000519d80000000000002b40000000000002d3000000000001ab400000001a61a6b600000049c9234e800000001233d516000000000075057000000000001a95000000000005af5000000000001af80000000000baad5000000000e55ce8000000000000ce8000000008360a8b00000002a4189730000000000a9a930000000000a99f4000000000c189ab0000000000020f400000005e825cf40000000183389b80000000000056f40000000015312f40000000000a99f40000000000055f4000000000005473000000027278cf40000051a641c8f4000000000000274000000000001254000000000151254000000000000b14000000000000274000000000000a74000000000001a740000000000012540000000582bc8f400000000752628b0000005c62ab28b00000002a409e9300000002a60929300000002e3089b800000000000567400000002a710693002f10b124988f50000000061b128b00000045ac10eab00000058c1250f5000000000038eb400000059a450cf50000052481a8a870000000000030f60000000000032350000000000692b6000000000002ab6000000000002ad5000000000061d330000000009244f50000000009090470000000003c128b0000000000056930000000000002b400000000151e1ab0000000000058f4000000dc953be930000000007a8e780000000015b9f1300000000032628b000000001509e93000000000f712870000000001a90470000005c83ae28b000000000020693000000000000693000179453322cf5000000000609167000000001820e8b000000000020d730000000000002930000000000001f40000000000c0dab0000000000000f400000002ef250f3000000000038db8000000000005e930000000000001f4000000000038e780000000000002930000000000011b80000000000002980000000000002740000000000002930000000000002740000000000002540000000000b9f1300000002e32628b00000000002069300000002efa92870000005e419916700000000041868b0000000000000530000000000000f4000000000008dab0000000000092870000000000000f4000000000068cf800000000005128700000000000904700000000000116700000000020ac870000061c414106b000000001620ab300000000045a2b30000000017b0ab3000000001620ab300000030c3a897300000050815a2760000000000b22b30000005c2725513000000000001e78000000000062c73000000000000e750000000000b0eb30000000000b55130000005ecb222b30000000000b0eb3000000000000e750000000000b0eb30000000000b55130000000000c0eb30000000147354730000000000ae0730000000000002b400000024820e1530000002d04a0af80000000000ae05300000000000545700000000000031300000000000567400000312ec104f3000000000000ab300104186e7a8973000000000011275000000000000ab3000000016418ab30000005d6a25913000000000000473000000000005453000000016cb8b130000000000002b300000000e32545300000001ea25ae80000000000002f30000000000be0530000050c33411620000051c414116300000002cb222b30000000161a9c530000000001c2c540000000000aae930000000000a9e740000000000a9e93000000000001e93000000000001e93000000000000693000000000000693000000000089d330000005c880d0f3000000000912eb3000158b07422c53000000000000ab30000000014156d30000000000022b7000000000000eb30000000000c5453000000000000ab3000000000005693000000000000a750001749881a9c5300000000070ac5500000045640a13300000000040d71302d261dc813d713000000000002e78000000000002e78000000000025313000000000039197000000000000278000000000000278000000000000278000000000001e78000000000039278000000000000278000000000000278000000000005e780000000000001b80000000000b85b80000000000001b8000000000000313000000000000713000000000000193000000000001e78000000000409f1300000000115853300000002671453500000c104158eb600000000009c4550000000000b4c9500000000009d8750000a4988790ab3000000000000a7500000c28445c475000000022491e9500000024c4088f500000a3c813a2f6000000000002cf700000012f438a780000000000048f400000002f63a2b30022c20ef4a9c53000000000000278000000000001e780000004881a8cf6000000302822ce30000000007c545300000000153e0530000000015a1c53000000000000ab3000000000004df8000000000001e78000000000004c5500000006a720973000000000609c820000003061162cb0000000181161750000000000c4ed50000000000006760000000013305f60000003061161cb0000000308204f60000005428790f6000000006c38ad80000000000049f60000000003b1f150000002881919f60000000266205f60000000000049f6000000000004c75000000000f19eb8000000000092ad50000000000911f600000000c419f1500000518351e0f6000000000004d380000000000011d8000000000024dd80000000000026740000000000026930000000000491b80000004d47ba49800000000000249800000000009b85800000a1892bd8f300000000004cc980000000000026540000000000491b80000000000026980000000000025b8000000000002674000000000002654000000001749f13000000000c490f80000000061709380000000018104f60000000018106b60000000006206b6000000000004ab6000000000004ad50000000000906b60000000000a1d33000000249390ac7000000103111ea9000000000005716000000000004d750000000000a92760000000000056760000000000ba713000000000006275000000000000316000000000004c55000000000004c5500000000002553600000000415a48700000010611610b00000000061557300000002ef122b300000c0c3530a6b00018b568124d0b00000b85e4aa0f3000000000018715000000010311e7800000001e7c22b300000061e45a2f5000000000078eb300000000007a2b3000000000fc22750000003c9530f13000000282619f150000000000057130000000000a9b13000000014438713000000001412098000000001530b130000000008153130000000284a88f70000000000057130000000000013130000000000a931300000b9882660f3000000000005573000000012816175000000000f3a2750000003c815a2b30000049cc4186b8000000000015ab8000000000005ab80000000000c52b30000000000062b30000000189c1eb30000000262c597500000002e93e2750000000262c5975000000000038ab30000000271488f500000c202315aab0000000271309750000000008258f500000002d311c9500000000009107500000002d231c7500000a984126267000000000004c5500000002270cc5500000024c1208f5000000000000053000000000438a780000000000003130000000000013130000000007260530000000000055f80000000000792b80000000000c0ab3000000000004c55000000000004c5500000002b23926200000000003905500000000065888700000998838e2ab000000000005573000000000000ab70000000000c0eb30000000000062b30000000000002b30000005471be26b0000000000c5573000000000001f130000000000c46ab000000000005653000000000004c550000031029a9d730000000007222b700000002a730b130000000267309750000000000002b30000000000055730030938c3530a6b0000000000001b8000000000001b1300000000000025400000000003e1130000000000019d80000000000002b40000000000002d30000000000036d50000000012734e800000000003d9150000000000000e80000000000aa298000000000001a950000000000012b4000000000001a950000000000a9b13000000001139a95000000000039a950000000000002b4000000000000295000000000001ab80000002488387150000000000061760000000000002330000000000002d70000000000002d30000000000002d300000000003e133000000000000313000000008159e6900000000c20ac8700000000072206b000000001214d750000000083aad1300000000000545300000001eb155130000000000c4c5500000000000186b000000000001168000000000001c440000000000010570000000000012780000000000b8e780000000017c2c730000000000c4d1500000001eb25d15000000000000eb3000000000f255130000000000c4d15000000000001cc3000000000040c98000000000000278000000000000f13000000001420e780000000000a9117000000000000f1300000002f520f13000000000001278000000000a20f130000000000992f8000000000000e78000000000000313000175a8e309313000000018b41058000000001520b130000000000bd453000000000000278000000000c58b1300000000141626800000000000547300000000e1b90530000000000992f8000000000000098000000000000298000000000005713000000000051278000000000000313000000000000713000000000020f130000000003090e20000000000204550000005d8498ab8000000000004c5500000000c40ac750000000000ba5130000000018491130000003c8b0d513000000000020518000000000000eb80000093c57a91930000000000255180000000000002b800000000000dc980000000000bd6780000000000006b80000000017192780000000000002b8000000000b190380000004cc408ed80000000000162b3000000000000ab700000000030e2b30000000000027130000000000c0ab3000000000000ab300000b988ba8453000000622822c75000000000004c550000000000992d5000000000099055000000000004c7500000b84e4c4c5500000000000045500000000009a07500000024241cf15000000000004c5500000002578ac750000000000c5453000000000002eb3000005a4c13905500000000040a163000000000004c75000000000004c55000000000002c750000000016392a800000000003889500000000e4c5663000000000004c75000000000099075000000000001c75000000000049078000000000a256630000000455391930000000000413020000000000654530000000000a8a64000000000004c98000000000309c8200000000813c475000000000098d1500000024e120af500000000000cc550000000000984550000000000090e2000000000000ab7000000000005713000000000004d750000000303aa26b0000005d0725453000000000020f1300000000000545700000000000031300000002ec38b13000000000000eb80000000000162b3000000000004c55000000000099055000000000065453000000000002c75000000000005713000000000005713000000000004c550000000018aa26b0000000000023150000000000055730000000000221630000000017aa313000000001320515000000001244d750000001c24aad1300000000000610b000000000000e78000000000000278000000000000313000000000000118000000000000313000000000001e78000000000002f150000000000006b80000000000c2eb3000000000004c550000000000b5708000000000099ab8000000000001975000000000005713000000000004c550000000018aa26b000000000005713000000000005713000000000004c550000000018a9a6b0000000000056780000000000c4d15000000000005513000000000004d1500000000000551300000001e725513000000000001ccb000000000005518000000000001b15000000000020ab7000000000001b1500000000000571300000000001071500000000005a315000000000001b150000000000002b80000000000057130000000000049150000000000022b8000000000001ab80000002cc409f1500000000c41e2ab000000000005573000000000000ab700000000001e2b300000000003a71300000000000031300000000000cc550000000000055730000000000055730000000000062b3000000000000ab30000001881a9d730000000000010e2000000000000482 60 5 12) 4 15 (#[0x9247,0xe1c3aaa,0x14412cb062d0388e875132e3c,0x70c00140a0300200080,0x70c0014128000700,0xa000a01c7002000,0x5000500e3808100010,0x10c08e070c00200b00000,0x140a1400000000,0x10c08e0e1802c1000000,0x39600501400407000,0x70c1428080e000000,0x28014038e0041000,0x10c74b1c351c750c004f531c743430000,0x515284b103a38e07570f260b,0x500010e0050a0000,0x704a0e10e47547,0x15470c00000,0xaa386000000,0x500002055,0xa050a00004001c0,0x28142800100800e00b0,0x2181421801c0b000000,0x28141c300080200000,0x2aa80000800801c0,0x70c1494000e1000002c,0x1450a000080801c0,0x8601d0386000480c0000,0x387255,0x54470c3940e3d320e1659,0x14847061c300000,0x15470c40c00000,0xaa3862000000,0x2a38e18b05800000000,0x103860000155,0x21e960047472d47,0x2a8e1800000,0x2a8e1800000,0x2a8e18000,0x10f4b001472d047,0x2a8e18000000,0x2a8e18000000,0xa1869074180c181,0x3030e43430655016191,0x10d45810d1c20007,0x21a18619018000000060700,0x5860a2a1c0001c0000,0x50c00000470543,0x4754322080000000,0x30c21c86a2107,0xaa1862000000,0x1860aa00000,0x5229030c0000004200,0xc302aa000,0x21860000004755,0x1c70c3007555000,0xe8e39238790e596790c58e4b8e0e238e4992c9,0x12c08e070c804780000000,0x14828b0f0c0020700000,0x11c8238f0b0c0020300000,0x90741163a3aa,0x140014038e02000,0xa050a0004001c0,0x43d2c047472d47,0x551c300000,0x551c300000,0x551c3000,0x15254860e240607,0x2a4181951c391060587,0x2a96180008380,0x28140619001800020070,0x72c0014150e00000,0x86010e00028a18000,0x474391d30621e420b,0xa2281860000,0xaa386000000,0x501003a840c3000105810,0x54470c383899742c388f,0x229e85a9a58038000e00,0x50281c320100100000,0x502838640200200000,0x1c7051438080100000e01c,0x387141cb5,0x140a030c801c0000200b0,0x10c08e070c00000200b0,0xe1a0c18e86960d0c7060685c183c11c7434b14c43,0xa0505860000020700,0x548354861a40cb072078611d3070c30c72c5,0x1a0c18e0686386181a78e586186,0xc86a064320d43a01c19,0x1c31d0c1c32d286a862c0018,0x283481951c391060587,0x70c5860e5a191c35434000,0xa0c1a9830e0c341818b0650c72b832c189a1870c71e2c78f43,0x21850c074748965aa787,0x32401870e0b00,0x15434923824181,0x154b0c00008700,0xa414470c800000000,0x43010c0e218286aa68e07a5a1963a1969,0xe38618e2c4183094a21,0x30cb47a1a80e0e0001,0x14a90d20e240607,0x15470c00010180,0xa40a420e180000000,0x708e861e3961a19000,0x14431c1a838320b0b1736187263c316,0x70c00140a000070008,0x4300011c01c30000b00580,0x548354861a80618a40c702cb3c2d30cf47471c47,0x4302381c32000000000,0x21a0c1a5a1a7819686a1a783434181a9885c18606386063839,0x4702382c321200000000,0xa05018601c00000000,0x21a0c1a831e0d06064c19161866c38b0e867860c32e98386586,0x2a8618080c0000020700,0x1430c320300000c1600e0e000,0xc308b070124,0x28a030c800c000020070,0x48618b1e1860c0c707064c58f2e1861c1a954a8a3a,0x5b104b2c38e3969e265c80b0f07,0x386000a094000060080,0x58e000a09400000,0x4302383864000000000,0x39e00512c287000000,0x3860a2a1c00000000,0x72c00a0a87000000,0x10c8e0d42d0d3d4d0c86110ca3848e0717,0x31c78386596038606386a86031e4419,0x10c0000a1430000,0x10c022c07a1860000070e000,0x21811d50c0000,0x2180000b40e1860000,0x430004305861800001c80380,0x10c001450c0000,0x8607200002d0381860000,0x86a68686830696185961a0d5c0b2c23c70f1cf1c1c71c5839b,0x4300870001450c0000,0x8612005a0e18600000000,0x1525091c7530c3a7916964ae441c3c9,0x140a0e5863c00000000,0x140014581c3000,0x1d1c875218e3a060f261960e41c071,0x281406190060000800e00,0x723a183aa1aba5a18390c8964c3c30606581,0xaa18640c070000085800,0x387141cf2d2d,0x280801d420618000105810,0x86001808606180000601c0,0x4303002180c3000,0x1d1c1a386122c407,0xaa3860800000,0x10c430c30000060,0x2a86180060000,0x8625861800003010e0300,0xa186931063c22c7160e1,0x15470c008000,0x30c747a3a80580e001,0x4723860d0e21e420b,0x51430c00040,0xaa38600005800,0x8e408e2c061e180000000,0x38e5862c1931c181ea441,0x144f0721be41a0991736871c792c98b,0x218000030021801860000,0x5021c508618000040,0x4300096030c0008700300,0x474391c3068710f22cb207,0x502a186000010e40,0x8e4082393018786000005800,0xa000e2840c300000000,0x910c18186000060b0001c010,0x2187a04b11c01,0x14200750818600004010,0x282050186000,0x2070e96030c001203000000,0x22071d1c,0x28b047160e1800080000,0x54470c39e41c4a2d0e1,0xe3828a00000,0x14749471d2c74f250b21849916470f21,0x2805804470160e180400000,0x1d1c871d112a1d3c58b063a403871,0x43008700002d01860000,0x5000a030c0000870100,0x29028303030c000000380,0x551c700007,0x61a1a180e039000,0x11caa4710e1,0x28b011c58070c000000,0x54470c3a641c5503858f,0xa047061c300000,0x7471d2470f23c872cb4c964316390e439071,0x12c8002238f00e18000000,0x754b1c3854910f,0x1c7474747840b000980,0x165a96aa008e3a3aa08e2c260f038,0x140a14002000000,0x70c03a28580038000000,0xa00501440008000,0xa200a02800,0x1414288010000000,0x280140a20008000,0xe181c1282807080000,0x51528470962c1d2c169e263cf170e387,0x500010e0050a0000,0x2aa80100200000,0x500292800,0x140a140022c0000e00,0x860508616001e00700000,0xa050b0c4010039000000,0x2aa80002000400e00,0x9402a810800001c,0x1450a001000400e00,0xa05058600021c200000,0x1554008,0x1d1d0ca2c58e522d21c181,0xa08140e2830e78b,0x2a8619018200000020700,0x2828a9010000000,0x504aa000,0x50c0000047050747,0x747430e87163942d21c381,0xc30aa00000,0x148a40c3100001c004200,0xc30000a85,0x115743d8d3c0d870e13000b1603e0,0xa0001000a01c70000,0x30c0aa000,0x281426184781c0802c800000,0x28144c308f03810059000000,0xe3828a071e0100800003802c,0x5102197364c4b2c18b40e0f1d4787,0x811c0e0300180000000,0x60300547047,0x286a860e1cb0381,0x140a14002087000000,0x1618001002c700c283860000,0x143154d0cb2d471d430c168e3a0b86000783c,0x30c0aa000,0xe1800600e880000000,0x1638000e00280a0000,0x386003014280000000,0x280020014038e0000,0x10c74f1c353571c76c34351c7500b02c0000,0x2c72d1d4b1d4b1d41c780,0x14a1d438690e59624060b,0x238472c11cb488eaa793,0x551c35470d238384870e07,0x51140c30c800c000020070,0xb1c1c00a0a8b000000,0x23802c00028a180e000,0x14005070c000,0x1d28b1d1618e459e3887160e0f,0x144201420618000103810,0xa05030c00000,0xe08e8721a1838592c8f,0x14140c3000400,0x71c1c32c18751691eaa24d503018971,0x21811c0e187800001300580,0x10c08e070c060030000000,0x1c31d0d0c982c00c2e1c32d0600ca3a1a0c07a39b,0xaa7860081c04c0e00b0000,0x51141cb0c00000,0x2cb3cf0c0e0726070000110010,0x1940e161e1c2c51c,0x28a130c207023c01640000,0x13d3db0c58b098072e035430607060000e1,0x700e180c3800c0802023c01020b00130108,0xe180028142c020380040,0x101a2c43c41c07405a64143a1,0x60e058180b2c030b0f1c34d48e1c70e90d0b2c8e,0xc2c1e20870e8470e16981a51d0351472,0x16000a0a8b0003800200e4c00100e0f,0x38000001410540000,0x1600034aa01c0,0x228823870e1c0,0x105545848070e07038700,0x43008b0001450c0780385c0e03001301c0e01c36,0x1c70005114580f00b84c00805870038101607,0xe3814283c1604000001c00,0x28140e1901c0070082c08009007900213,0xa00010014011c70000,0x1c7070db0f1d2690e8e58974741c0e2459,0xa050b0c207020000000,0x288a061840e048020000,0x551c310000000,0x71cb2c308498400000001e0,0x1940e07870b251c,0x28a1e1840e04802c80000,0x51c30c8b0180f0e0300000000,0x280805081861001c1612002608107810382c1607,0x50285861004801c80000,0x288a0e1800000,0x25aa8b2405a393470e1c1d2c5ab838f1cf0e,0x472e390993c7a3d0e2cb10b,0xb1c1e28545800000000e0,0x38e0a282c021c0203800e00,0x1c705142c08000,0x171c828a8b00000260f038402c0380f039016070,0x58e2c0260f038000a408a003800,0x50008f05010c300e458000e405812600701,0x5004380b140540000000,0x1c7072c3161d34b916a6388b46cf0f164721c9e79,0x1df1d71e030261b52d450896000407,0x115743d6d3c038709800162c0,0xe3828a0f00870084c003802c,0x52000050e0701c7082c20b08048107841e04,0x23a98eba38b160f004800000,0x59696963a38e38001309078f0,0x1960c18e1c31c111251,0x10c08e070c00000000,0x21811c0e180000,0x610c430c30000000,0x860e86180000,0x43418306180d1cb0e3a8e58e4720c10e87,0x10c0142380000,0x86152c00000e00,0x28a070c4000000,0x218863860000000,0x3cf53c35d0d1c74751d1c582c584c980000,0x21a8686001c0e1c154783d71696986806259,0x2c32c1830e38707160c1544a,0x1618028940387000000,0x2814070c40000,0x1451c300000,0x6185500e1c000002c03c0,0x1e1825500581c380000,0xf0c95416070e00000000,0xb0c0164c0005150001001c380f0,0xc71639658a948f28e8e483830479,0x289678b238710e4207,0xe180aa00,0x1c30aa00000,0x28a38600000,0x551c30000000,0x514b0c00021c20004100,0xe180aa000,0xe83a586003001c800c00,0x1c31c71c328315b551e1c250e2d31644b965830f,0x2c3072c70c00600900000,0x868e3860182400000000,0xb0c0060b5c0e3860003002c8130780480c0007,0x28040a12c300000870100,0x28141c3100000,0x1451c300,0x38623a180603000c00b000,0x10c5430000700,0xe183a860000,0x2c38e160700e8e39e8f474591db5324b9,0x25a2ca8e3d4211c988707,0x2c30029280700,0x2905071c2c32000008000,0x2c79683c54a0e1c387,0x2a38e18000000,0x28a38600000000,0x9860051500e1c00b000f0,0x2cb0c0000011441500981cb8f001c,0x2590201c1e28823886000058000,0x1140e28e18000000,0x430009305014302c000c0070e03c0782c,0xc30305ab96ba5a3ca9a9920e1c70964f3c39,0x4c305150e1c02c00f00000,0x107531c51d4000058b0b8f0,0xf0c00a2a01c380000b0,0x109443849,0xa38820b,0x14814381c1c30000400010161058498f0,0x23a98ea3a80058b0b8f00000,0x914f2cb21d1cb1c71c7,0x11c38e2d0238e2c59714c9961932789e8f,0x288a0638610018200000,0xa08000508e15000,0x5002838e00,0x71c1c00a0283820380040,0xb4400400b3c03038e1e18800,0x7440803a0f0c4580000,0xb4001000b1c01c310078,0xe1c2c700c7059679e9ae18638b3c30c355555,0x707061c31c3861838e5a616786196a9540b865a89,0x4300000281c701a1800,0x1400501400,0xa9920b834b2c1862c74d0e4b2c71d49b1e7c79638e3c6187,0x70a58e11e260,0xc28186444471d,0x391d0c1c7574f430e9a18698e1c58b24327880b,0x18061822471d,0x72a1838e9eb68186065a38b960e5311c0e8b,0x38e0e19e0c3863c98b0c42060b0ca5c9,0x10d060d50686a6869e21870c18447060c16862c8e1,0x3a39031d0d218679e06b8618618a4c2c55061c30d86165870b,0x10c06861801c000,0x1c31c1830e1864cb831e18310d259e6d2d0306067c0659,0x3a3a5860080c01000000,0x58658e3860301806000008800,0x3a0e82c3080060800000,0x18e1c30d5c4f0c3435325a1b0d2cb12c5870e4711c1,0x1c300e180c301800c1600300c010060130784,0x78600003001411d4580018080,0xa2a50f0180c71c108e2c,0x218000028381a1800,0x43028430001803000000,0x86050860601c00030060,0xa050a00002000,0x50aa000,0x10c020000b41c30c0000,0xa0028186000,0x28600000e80186180000,0x50014030c000,0x280050430c000,0x2800a12d400010e000,0x140470aa8000,0xa0000a80a8000,0x10c001406860000000,0xa000150a8000,0xaa1800c0c58006060000380,0x43871c421650,0x500000a8470a8000,0x8005038e03430000000,0x10d060d9d0d5c0db434193060c861933e4786196590618351c31d701cf1c321830865961cc683,0x10d060d50686831e068e18e165871c32183087083,0x171c0000e0f00510a4c058038080,0x1d00e80c30800c0e018016020003c,0x5f104b2c18b0e02c7289971e2c71cd87,0xe181428100600000,0x5000500e38800801c0,0x38e000a05070080040,0x21811c1c30300605802c00000,0x38e0050141c020380040,0xe0a14040700800000,0x741e39220b4,0xe380140a0e0101c380040,0x13065830cf864070c7062c7971e38e39b0c3a92954a,0x5860000300502818080e0010e0f,0x71c1c073c4c7870d7060d458641612,0x2c300001800a082a0e004,0x2800280e1864004000,0xa000a01830c4000800380,0x140000500c0e381862000,0x1404014071c0c310000000,0x140040140c01c70b0c4000,0xc0e38586088aa0000,0x1400200a0181c70b0c4000,0xc0e3818643c0c4b2c30000,0x10c0000600f098025806071c2c30300018,0x131c0000e0b0078029022838008,0x483a018e396586d861a0e586197034874d3d105,0x63818e5ae181cb0c30c30c02690d0c78638e5961b619ea067861,0xa0d0ca186161c7063818e1d,0x18320,0x10c1860e1a9ea6472162,0x787061870c80e1832cb064d06a,0x280,0x11d0e06596068e3961c71cf0c311c38474f218310614a13,0x18a386040c000,0x2006071c1860180ca18600240c,0x74701867818e8e18651d1c31415438e0c1d0b172c3913,0x2c19e0c1a0c3a8704c72,0x30aa0388000,0x8141c071ca186008000160,0x11d0e068360c873e8cb83069a606181868e5960c30e796596188e1c08e9e8683,0xc302a801c8,0x2d307865cd8b0d306450303c38e1,0xe18255000,0x430300602180c3030060000,0x2180c471c3030600000000,0x3a0400e858620180000,0x21a7a5a1a9861a38181a192c40ba391c1c1c1,0xe1807800180403860181860600180184c010b8b0,0xa0855,0x1d00401d058620180000,0x5448a930591c30e1ca039e,0x163838000e00280a0e08,0xb471c71c0004480410700,0x58e07000050283804,0xc35500001c00,0x58e00701428384038000,0x4c72e0007801c16070007148045070008,0x5a01c7038e00041120100e0,0x163800e00e00050283804,0x30c2a8000380,0x1d007000810002c03a0180c0c3100018,0x1400001508e14000,0x14219311c30e3c1cf172c2c8b0e0f,0x163801c050a0e0000e08,0x434f57430350b432988e07458e47047071,0x8e41e238e265c4b2c18b23870a,0x78e0b16000140a0e00,0x58e00700a141c2078000,0x1638b000001c0f0380380a4205070008,0x1e382c58003800140a0e00,0xea8638e5967b618639618618e98f05251117,0xe3a3a3a00b00f0900,0x28e8e8e000,0xa18e863861800431c32c30,0x10d434300431d0aa1a12c,0x701871cb12510e2c32d2,0x140,0x10d50c010cb42a3a8e11c,0x88e8e860000d2d0,0x280,0xa0,0x10d4b43003d1d0000,0x10d0c31d0c70c30c350c31c70c30c30c30000a1863ae1967a61962c,0x61a186810cb4b3c71d1ca6,0x1400142c0c3201c04000,0x10c53d0c168e3a1865a6a38ea1860000,0xa21960c8e1c43908707,0x30c02a800,0x18615400000,0x5140c3100000,0x618055,0xaa1860000000,0x5008508618000043840,0x140a061880000,0xe08e8721a1838b2590b,0x304aa000,0x52000828700606188000,0x50008705010c302c000,0xe38386187a43c872c2c991,0x30c95400000,0x223a3a069686000,0x60954000,0x550c4000,0x1480003828b01806188000,0x151d2d3d0c00000,0xa18e863861a8638e19e196186a18e386186180000,0x1c31c1831c32c18618eb86196581a6186a52114870c33e3cd867aa3c9,0x5000501c1864004000,0x280028580c3201c04000,0x10c53d0c268e3a1865aea38ea5860000,0x868618e863861861a8618e386186186180001430c71c32cf2c32c0b0,0x186861a02196a2cf471d1c8e,0x5000200a0581c70f0c4000,0x4314f432cb51c750c302d1c7400c30000,0x10d060d430cb2c0c350c32cb030c8e1c28a1c830a28f07,0x1c064743071c50c350c30b1c52c352c307164f28a0f,0x140d430c36c0d4f0c30c3c30e58f038e0e38b29898ba61eb8b0b,0xc0d1d54000,0x225a5a18061a8e3a86181e1a8e3a9e180000,0x60955400,0x50d47400,0x153d0c71d4b2d430c71d4b2d430c00000000,0x2863a18e18600b042410c70cb0c0f0,0xe383865830e0f25221,0x2c32c18354838e1c438b0621,0x2a8e18000400,0x1451c300,0x586005140380,0x145038600200,0x1c300945000,0x10d4343000e070e0869a0b8550d160b3d6c,0x38e38e58638706516068abaa7a78a1c98128b,0x1d1c74310307168ea92d2,0x1c31c71c328f15755061c250e1cb0e59126a1,0x10c1c7473c344a7a8b82c5a8954d522,0x86a9a181e0387160e9e8160000b0,0x386383063867830c31c7063c186183291b1257d51d1c4345352e1868c5970cb1649355,0x5000501d30c8008000202c06003c,0x500a386000,0x43008f0001342c30c000000e1c060,0x1400141c4c3202c04000201c06003c,0x140008070160a1e01c7130c4000,0x218a9a182d1c74b0cb5d471d4b0c00e0001e3c060180,0x431534302cb51c750c307a38e807860000,0x1960c3a5a2c71d2647a795240391d32b9,0x186015400e0300000,0xc30aa00c0000000380,0x61825500380c00000,0x18601540030,0x1864aa0701800000000,0x8186084b5500380c0007021160f,0x61812a801c0600000,0x1450c300000,0x1602c2c7060c3a3b6a6931c74591e9e5d49,0x38b1cb0f03a659e0c549,0x2823838600000,0x142000a03070c000,0x2c302aa00c0000070,0x8030f0c10445500382c0e0b060,0x11400045070c000,0x50008f05010c302c009800708700e0b060,0x6183268eba3a63a3ca9216161c8e4f3c59,0x618aa80000700000,0x112d2d034f4300780038700,0xb0c0aa800000070,0x552c3100000038,0x290000b051e0304c310000403840e1060,0xa9ea696860580387000000,0x55540380,0x7001cb1c700639e0955555,0x28141619003808000000,0x1410000a11c2a0000,0x1c702850100e00040200,0x140a14800100e02000,0x1d10200e82c310000000,0x89290ca3a58e58e5929e48030e4c9,0x150014781c165060eb93,0xc300060152280b001c0009840e0f,0x1500008a22801001c,0x50002000a088a2000,0x5012a800,0x11c021c000514301c00000b0382c060,0x892383168e9e3963ae4c8e483c2c3899,0x28140c3081c082000000,0x381030c0915401e0726000b021007,0x2822c14061810e0200000,0x28a282c71c7,0x28a0b1c714b1c,0x7441d033c30800c100002c,0x528b541c31c32838320f01d541cb031d31c3,0x51140c70c40000,0x281c50c705431c30c,0x391d43872a183932e0c3a932c32c83874f523cb96783,0x11c21a8606a5913c74f52c,0x18038e86a0e1861868b,0xe883a2786216000,0x2584750c1d53213cb4f50c,0x2a00611c38e1c3,0x528750e1a90e1c3145858a870e3c30b,0x163838014050380100e00,0x1d1000396016880200f00,0x1638380140a0e00,0x1d10740cb0c800800000,0x528b550b2c31c3542c31c3283a60e0ca067860678f07,0x554752cb1cb3c3283838321c19307,0x70c03a5,0x2943a90e1ca0c9831ea2c38b1ea1c70c32e4c5867a,0x15430d50d4861830c30650707061c18f51e1960c32c58f,0x981a1d2c35c7a961c7431d0c7,0x14a3d0470e59658ea478f140e26,0x58e0e0003800a082a0e04,0x2c70700282507000e0080,0xe883a16187001000000,0x280141c705864004000,0x723a870e540e5071d4b2cb0c1c58f160c,0x3a01007430c0000b2000,0xe18a1860001600,0xe1814b1c30c0000,0xa000a070c30000480580,0x1c8e82d3c1cf45860ea6160c,0xaa786a8e180010b00,0x30c00141c30c0000,0x28a071c54b1c,0x28a58604384000040,0x3a20401d030c4098083c2c0,0x12963921cb1c9638b0c47932c24b1c71c3963c793,0x3a20002001d0030c400b0,0x11d0e2d1c30647088b2c8f0b,0x1451c300000,0x502a186000010e40,0x1c755,0x3871d099e2a5070b458b,0x74c200b0380e784061e18802c4,0x5002806386404000,0xaa186000400,0x1d1c750c31c7ae031c831d4f00c30c5a16593030583,0xb4b072d0c3d261e16871c19707,0x502280c0c400040e030,0x58a8796071c7,0xe8ea58eaa3a59e400,0x70062aa80e7961a9,0xe1894073d4581c32d432c,0x2c3471d0d1c7400167a186861,0x600c0,0x30c326a87070d4780b10,0x38383863870c387164c30c1ada95528787165c786195,0x1859e550e2cf1d0618e98e,0x186064d4078e8b11c,0x723a18191c543d0c4753574336592c2259,0x218a8024,0x10c00f20000b41c30c0000,0x218008e030c000,0x2180011c030c000,0x94b259e470e3872645807,0x22a18020,0x15430,0xa286180000,0x1864d5160b1d4780407,0x43001c3896030c000078480c0,0x43023818600000c0,0x92c4b1e8306191c1c1c39,0x204701800000,0x1900,0x62c3160c34a5503838728b,0x181860e8e8e911694747,0x1c3858e018e0b2cf3c34c30c70b3c30c355555,0x707061c31c3861838e596067861aa9541c261aa29,0x1c300000072c280c30c020,0x218008e0061800,0x21800238061800,0x7031cb3c30c0e586186a14aa80e396586986daaae19,0x861a1825a65ae1c71d3c96,0xc28186444471d,0x128e18a38e7a618651cf0c350b0b21c30698180b,0x70c39e0c39e0d32c71c0d70cb032c30d31c0c3030c351111,0x486186286986b8621860658e0e39624f14238b,0x7016070e0003c70580d5155,0xe18b0782c380054544c7160c0d4,0x70c005451cb0314,0x160016780351c471d,0x20430c8e38e3a594968e5a,0x1284c5120b8861a8e78e39ea50b2d4969e3a,0x58a81c70b4cf1c,0x3018600030954008,0x4419435238679e4c31cb0c0985871475c0c31cb1c3,0x2195c4d1cf161aa392d10e0c303,0x183071,0x382c1cf0cb20743434,0x55470c50c7000,0x430b4381d1cf16000,0x43002c5a98e071c315c0618e0f16123c183c,0x70c0a82c31cf032c04c0c0,0x165145a63871e38e5ae0c1863a,0xe1815058e781960262e0,0x10d0cf0d3d34b0c864592391cba07,0x2430c71c061c892ca1,0x1112c98648b1e19418e1871c9163cb861c7,0x301860060000e02505,0xe903063961800f030,0x12c07069e1809818,0x6070c00161d06218000,0x1290d40a4c4082cb40e070d4a3c351e863a,0x219040e3a0161a8f0d1e865a,0x10c8200e3a0161aa4865a,0x8832459750618f3c39164c19ed94b0c1861c31c98e3a,0x1a4d0d269b3ea18350679e431d5c70c30e3869c590cb0c865831e3,0x185a09833c32d21a19e1c2e87,0xc30c0181a0c401e0b00e000,0x440b838e2cb4c724d9f28b063863cf,0x16160c0c2c185969a61e81861c71e7ae51c71c350f11c73d,0x25161470c00101c,0xb0c000e0d0620000,0xa070c0004418e0c2c3,0x54014183860000,0x40120001343c32cb1c2e031c7,0x2002780d2c70031c7,0x451c30218639e1a5948ea65a,0x20004f00d2c70031c7,0x541c8e1810c31cb0d148e9e5a,0x4a0512594b2c30b886196786a5071d438e96a63a,0x241d0e782cb48eaa,0x1860b00e042550008,0xc30e086a002c0,0x618035,0x5a16865a38638e00,0x90c31c72161c89290b,0x3c0070e2780d4cb0b86596070900,0x1400280c303845808000,0x186000055,0x1861c2c10d43,0x30c0700d43,0x700e7818e5a035000,0xc30e0d43000000,0xb030c581a860702e13003c0070,0x12789e5d0b2d0e4c71c7,0x16028470c004418e0c3c3,0x80740e7a032cb000,0x2814280000,0x1c1861c1a800000,0x90694c19e78585870e39,0x540380,0x554b51c71d532c8907802400,0x1d1d4b1d5431d52cb3cf0d30c31d4b3c30c300000,0x383830e3870c3071cf3c0d30c352968b4b2d54b41c2e1aa169,0x70c00000396140618600200,0x860008e0186000,0x1551d550c35473c30c3000054b1c73cb0d30cb02c30,0xc1a543a63968eb8b1e0e,0x2800100500c0e381862000,0x4a38628eda678619474c30c549e4ba2c2c1c30678180b,0x90c31435c36c310c3030e9639658ea960e3a624f13c2393,0x7016070e0003c70580c2a0a155,0x1c32e0f0587000151628544c7160c0d4,0x70e385c1d28708c430d2ca58b7d472d2d4d1ca78f6d49ea6a,0x1553d471c70c8905812014f4cb0c170,0xc0618000c255000,0x2aa386448120a39e0c260b5470cb0603032c,0x3868e7a1a39e8b1610b60084985c7470d1c181,0x1602887870e1c,0x3870c30c2cb3d4b50d5406168a1c1c3a6439690ea1,0xe0e0c38679f0c30e1c7930c3061658e8e16da961a296a3a3886a868aea1c38f268c30c8b549755,0x1c0e18030000b012385,0x16160c4c6c1871c79eb8e18b167d183071cb4b073c1c31e71c3451d4d34b0f3c431c74345ad,0x1c1c1898d83071d34c2cb030ca2cb5c79ea862c747114b1c71d5f4f,0xe0e0c4c6c1838ebe258865165ae4f63434c70b0f52cf,0x860058b0000962618609700e0f0380c048070781c060,0xe180078e030c90000c0002c0,0x2180013c030c8b0000c001c07030,0x12964b4c31eaa91c3875523870e458307879,0x1450c3021c200002c0080,0x186003810954000,0x1d07430c0720300e406001800,0x58b0c3071c351d43550e1e0e8a2c2c39163a458e38b0f,0x161801e3c2df018618240b81c180b205c0e0c0213260303607007,0x50014061811602000001c,0xc303800804b2a80000,0x4c266c387062cb2c58721d23d25961c7438eae4f3d,0x2814064380400000000,0x180c30004108e55000580,0x3030c30963a8e8ea3a8e8e80f0000,0x491c8e,0x3d3c7472cf51d0c82c2e0ea39638e981c21b013,0xa00028038e200100380,0xe8074161840060800000,0x1551c72071554189862c9b1e3cba8e38e0c4cb1e2c,0x38e0e19e0ca44830194c8750e8e45a9,0x1c31d0d0c010d44c587038701cb3c344b061,0x1d1d3c3008000010580,0x3a20e859e1880000,0x161961861880002101c1c00f0,0x741d07862000004202c,0x863a7ae1882a1a5070ea2c12454553,0xb2d4b0cf43013023aa3a0038,0x586583065a1a783432cb434f12618308a60c381c3870e38e1,0x160160f2ca48ea38e,0x180c30018043960a3860000,0x70c743430183c4b0d0d430162868684d40c,0x15470c010180200000,0x288a0e18803000,0x161800c0aa02003800,0x5140e184006080000,0x30c0060b0ea18080000,0xe0c3860618e1832cb0c343434b50d1c70c0cf0c34c3,0x21a0c1a0c583066df0c58f0e38706183130f2e0d0c728e5418e,0x10c08e070c0600b00c00c0000,0x1c1c1947a1871d1ca8602d0654c5b5743,0x21a0c1830c181a18e0639418b1e0c983218b0cb170750e387,0xb4b51c32c832838303163c0c072cb51d301d71c3,0xe0e0d1c3a1c70d3caea181320c83a91cb2d543,0x71c7002cf49,0x3863a1a1830c41871e08e3a18a6861cb259658302597,0xb4196aa470ca4c0e0c583c072cb51c301d71c3,0x6a470cf3c596386182c0c38e981863ae3864a50a1b,0x3a3923a90ca3c0c1ca60c23a52c89,0x1d00e83c3082c0182000000,0x390c074b200c00e543060b,0x444b161954386196c0e18323c98306b9,0x70c000602550000,0x580280e07aa618000,0x10c00c30a8625a7a18698161a18e8e3a18e39,0x6184343000060b003800,0x1244,0x280478540e386280d31c2e122c582c,0x8610cb2c308678658081c1c012070,0x142a38614b0c700,0x1c31d0d0d0c34350c060b078014743541c,0x386155073d40100070e0b0,0x303063c18b0cb1e0c9868643068ba1aa01871c70e39,0x104301a18186543434,0x70c2a5860e18658000,0x2aa386a18e00000,0x10c278e3862986380002416170,0x2861a1861886186186000,0x4311c8002a587,0x21823902a187,0xc32c328e8e2c00000,0xe00606386190343434,0x4308ea188696000,0x2188e454b0e000,0xe0f10c0e1312c81c062ab8b,0x1c063961864743434000,0x68b10c1a1870c306861c30c30c2ca8b0c71e1a6,0x10c0010cb058610c070cb09848f0e1e07,0x2811615018e18a033c700180c,0x860009e383862981863848b2e160b0,0x7018e1818e1862c5432c32c,0x70e3a183830ea864258191,0x430034350c0186a784c0e1c582c,0x380c430383c4b2038e03aa98b,0x10c0e1c01a7a174313406b60b00b00,0x3863a60c1863c1831c31cf060d1b1c3165c58e194950620cb4c9,0x8600b1613d01a181a03570980c1c381c,0x2380e5812d034310c0d3c,0x10c0e6d5c7019e8e030cf09164c1600002c,0x81d074,0x1c30c002a4a00c160,0x294a0c70ca3c4060b,0x551c3103000000,0x3a1074167864040c00000,0x74743283070610ea5a41,0x747491d52c31d24a2c8310716418f21,0x748042107480b3c3100180000,0x5808081c71d0d0cf0c2d343570c30c,0x28021c058a02a2020000,0x10c0013d10c1d15c01c38b26160b0,0x383a1a1871c35534f43086218320e4b12c72c3a07,0x151d1c000,0x90c4928e58e03039,0x1cb1c750c59620c74b1430e4309,0x63860c19259429411,0xb150070b1c,0x180c301255000,0x1d1d0ca0c1c18475241,0x58e5a3a1871c860c590c25a3894f,0x1d1d491d4b2a64328b23c8307164b9061,0x5aa072cf1c000,0x1474750e388e58873c593,0x78603c301861c0060800580300182c207020,0x1c751d540002c013d541,0x28000a00e39003804000,0x108600600200072801c743,0x1c300e843000180c001800,0xe181450180b006000000,0x1400a02840081000,0x144014051008,0x284004014140800,0x500281420040800,0x10c06001600e50430000,0xa21e23b60c38e0c160e530f261962e,0x5000020050070c4000,0x386000a0501800403000,0xa05038e00100000,0x5000501e388000580,0x16964796aa470ca3c0e0c585c072cb51cf01d31c3,0x1c304aa003c4002c0e00,0x140050078e200100580,0xa001403c71000400e160,0xf1c12a80b10003800,0x140028078e200100580,0x1d21e2c72c30260600000,0x5865a1a19618638e861864c0e030430d0d50c1886030d800cb2c30c71d40cf50d70c3,0x50280c32007060800081c26041603c0,0x44470e193606255161861e4cf86506b9,0x2800281420010400,0x9486a108210b2d01e1aa8750e8e7a,0x86135000d0c35b4b0e4b0d70e1e1a1a3863a58e39,0xc30060218860b00f003800,0xc300e00c045860c2c303800c06003083c,0x71d470cb431e0b04354308000,0x21811c0e180c0060180180000,0x3863a1a1870582186868310c03828e8681a81c,0x2a8e1808008000000,0x58600522800003800,0x14503864004000000,0x4300392c187860000000,0x31c583865960386063863c34c7861a1a186a1a1a,0x21804c9810cb0b9618431e18e7960241c6c1cf07,0x70e380e03a43451ea4350d1c2c3516a96a,0x1290d440840cb2d098f0d4a1c350e8e7a,0xe1c701d218e08450686a90d1c2c3551696a,0x948628f108b820638e9b26161a86aa0d25a,0x38638e5865863961961830c0d303061c30cf0c0cf1e21d154aa0c17,0xe431c705260e0844f54ba90d1ca2c351696a,0x86293040e3a170786a2c3516867a48a2295b,0x16196868659638639ea1a638658e18e7a18e1870780861a1aa1b6a18310c0617060061f,0x5a58e8e96a3a19078f01d474c71c3038000,0xe80741e1841600c1000000,0xb03070c1e0f54382c060e3a9,0x583816543023a39,0x58e5a3a58e3a3865c1e08e3a9a8610000,0xe8074161840060800000,0x2aa5862c1554187861c0380ea5863830f1c1c,0x618700a45000005800,0x2863a871c86386185861c34c1ae863a18f0c306586,0x140a0e3880080b00000,0x10d060cae1871e0c1860c0c983431ca832c430e18185a83,0x3864322c41830c80638651c71c1a,0x43031470c10c30186386186a1862c1cb0cf50c30d43472d0d4,0xe18e38306183060cdbe18b263861863c18b0d74524185a3069,0x141a9063ca40c1830ea0c58b26a1860c30e1c58e3a,0x21a5a980c3430c34b4f430d72c3430d1c31d3c71c800070,0x618e197061c30c310c71d0c0d0d0618e1864c30c30d0c30c0c3670cb106586961c67c18e38638f0c30c90cf36a5a0c,0x5483520c99418183061d418f1e5d4b2cb0c30e1c78e3a,0x193658e086b830cf0cb1c0e18ef9e58b430694c8e8002,0xe8e86390e90c16506023a4c30b0f,0x142281c30c000004000,0x7441d0b0c32003040c00401e0,0x1c0c3002292801600,0x6180302914016101c000,0xe1860001c160c00f045211400e0b0983c161,0x700160618222a8001e0,0x1106291c351472499b1c70c18e3860cf9433cf0e18f386b861830c32558b0e1961870e19618b0e3,0x9486a0a4c446c10b2d3e5c3c352870d0e8e7a,0xc02d0069a7863690d4f0b1638e0c18e1d70ea07,0x71c30c72c1818302c71e189874a482c97,0xc300600300291400e01,0x1860c430620f058380000000,0x3a1d4863a42c314781823a165c313,0x508281c06180002000,0xe00c3042550000,0x18600c0a45003840000,0xc2c18a40e1c8321cb,0x52050e13030c80705807830400002070583c16170,0x701600c3042550000,0x3930e2c328f0c307167c306d92254497,0x14747438b2cb2871c791cb13,0x2d30b016197361c2d4c38e387aa3c0a,0x38002825030020700080,0x596111d31d487a,0x11d0e0682e0cf3c2cb03475165a60db5430b1c391f0b1c71ca,0x283261a39e1956cb0c5c3871c5a,0x1421c,0x304aa001c4,0xe1800600e80b43030100000,0x3c70001c00512c02a0e004,0x700180a20a818100000,0x504aa000,0x1caa47000,0xb1c0007000a082a0e004,0x17063b62839654c3be59658639e20e968f039e164f07,0x16180000c005042a1c000c0084,0x38ea3aa80b04355100f004c,0x104a03853c300082c,0x1400a2382880020080,0x2502a802080000,0x2801412880020080,0x250e14f0c0102c0000,0x2c72c38b079525a5264871c3822,0x2c700003800a082a0e004,0x502838e008000000,0x4a0148a0000,0x511d70ea163c0c0e2621407,0x1c304155002c0,0x1c30055,0xa00141c7001000,0x70c000148a000,0x1c30029140000000,0x145070c8008000000,0x5860071e8310c0000000,0x50100a0a5864004000040e0480,0x140a070c8008000000,0x8eaa1c94b2c2871e4c1c73602e,0x2c707002827a8b00070204c,0x2aa84580001c1000,0x11d40029140000,0xa80011e0000e0b0382c0452045,0xa050a00001c1000,0xa020007141450f0c90020b040000,0x51471c753c0611312c2c8f1607,0xa8000001445,0x2a0a070c0000000,0x23909951659ea38717071c38236,0x520290280002000,0x2a00148a0000,0xa40000a420a901607007040000,0x148000e290280002000,0x9871659e397365160c70cf9038950f,0x1c58396580e0ea87279,0x21803c000218586180070381801201c060,0x500142c30400600401c060,0x14005070c000,0x140141c3000,0x3c73c3873c71c71d3071cb0cf0e1c383551d4c554b22d2c90e39301ae6c20c83,0x700000e85039e58034b,0xa000014054000,0x2c5a432cb10582114d4a431c3a8e78ea39e8ea,0x22a25071c328e8e3874c71c3128965871e39,0x3860072600025a8aa96a0aa073c70b84354351c3,0x10058b0218611c2618e38240078,0xe8e3aa8ea186515c6c18752d12c588743d3d31e0c49,0xb00e38658601e03435,0x3d0c00144743002c00,0x14005070c000,0x7471d5472471d073c70ca2b9b03830ea964b4c38b1,0x1d1c471d41c3280e0c7542c70f5,0x11c008b00012c23a58a68eae8611d3c3610d3d7d43,0x100002784c309638031c7,0x7471d5238ea0e38650c9303830e9744b2c38f1,0x8002182c308e031c702400b0,0x130c30030cb2c30e170f0f3600aa86838e4,0xe00018e161801a035,0x860070000a2860000,0xe8e3aa8e48e3a0e386514cb81c18754b2c4b2c38f1,0x23800096000008e968ea628611d3c2e869e16d43,0x10900001e840c1658e13031c7,0x848a90e0e391c340cb93218ed86a50b2d48e9e5a,0x14b5550c71c70d0d1c33d1c30c30c0b0001,0x3a3aa586390638e838e18744340d0e2ca167930383,0xe8ea58638e8e1942c1c18e50f0b,0xe8e0638e870ca3c0e0c754470b0cb,0x12965860f10cb5c35071d438e96a63a1525914a,0x80480001a1e182cb1c26031c7,0x7471d5472471d071c3289e4c0e0c74b14b12c38b1,0xe1c071c38688f51d0c745aa6a,0x1d1c91c750e1940e0c74f44c70b5,0x23a38010e043800000a68e86ae28612d3d2d3c3617d43,0x109004d0f0cb2c70b80c71c0000,0xb1c702400b238,0x10071c4f5038354cb1cb01c54b2d,0x1c7028500058000e00800,0x14000807051e01c70b0c4000,0x5a0083c0b4980e386200e0000,0x1d1c91d52cf1d324a2c3c41c5879261,0x169648b0e25a98e0e794381e,0x140107829301c70c400041601c0,0x280801d42c1878640981c1000010580f0070,0xa0200b020700a4c0c039e188000,0x9838e382d52cb533d403d57,0x1d1c87098a97363c1cb8c18f96961d20396,0xe380028141c020700080,0x5000200a0181c70b0c4000,0x2d00402d01e386201c0000,0x2c700380a02a0e080000,0x7403a030c2003038060001808002c,0x16963a396a3a400751cf1c70c1c826005c,0x28000a00e38800400e00,0xf0c14014f0c56d2c392d5c3898ea9e3a5a39,0x22218b1d073c5870,0x3059702260c3318e0747077cd8f1e5a92c8e8,0x61803014500b01003800,0x3860071e0002810aa9a8aa072c70b854351c3,0x252c4b1c72cb1cf1caa863863a61858303031,0x38e586082aa001c0,0x1c30055,0x3a0753c31c753c0e961961a6596586030180,0xe0e86861c754f5343096258b20e44f0e870b,0x70c0264c2380b2c3571c700b2c2d8e030cf0d73cf3c30240600c07c,0x500002005001470c4000,0xc06a18ea10d54f405800,0x2490e,0x8e0071e3682c308e84d5d00e1c02c,0x89a184753d1c007002c580,0x280202818620000000,0x3a3a18620000840000b0,0x6383261e797223875029698b,0xa00143c3103802c0800,0x28a38600000,0xc300381002a808,0xe181cf500001c58000800,0x3860102a808,0xc30381009412d40000,0x58600302a808001c00,0xa283861004100000,0x70c2a804,0x30c0e042550080000,0x50ae1c790db060c130621c968,0x1c390e21c32860c806,0xe180aa0160,0xc3004743,0x18601d43000,0x30c00aa80704,0xc301c26a182c1e0,0x1618603827a860000,0x30c055407000000,0xc304155001c0,0x30c0155,0x618704f50c05800000,0x28442aa,0x886184b1c31c7000,0x6180d4300001c0,0x1d1d0c74b0cb2c0000,0x16258614c70c71c000900f0,0xc301c10d430000,0x186073c70c000840000b0,0x2a8e000,0x3a3a194183a48587161,0x243124a39e382c839,0x61861c392520e9411,0x472395501,0x2218611d4b400,0xaa18620200000,0x1420a030606188000800,0x16965a8e192d4470ca0e79307062c1cf060e1,0x74743283071611d4910b,0x1d1c7491d4b290ca2c8f20c1c587070e1,0xe070059030c048aa0004,0x2d2cb51c32cad9264b54470ca0eb8f07062c1d31e0e1,0x71cb03aa848aa,0x458910e2ca8b0e38f,0x1030c01603c20211c55000487,0x20c300380200055,0x28142c3081c08200000,0x51470c00008,0x510b0ae2c78721b65060c0e1306,0x1c30c07012d43,0xa000400a0030c4000,0x14000002801862000,0xc304155003800,0xa00020050030c4000,0x30c385827a860000,0x5010010038a0a0618800008090,0x71c0c3008155,0x186082aa00e2c0,0x8e01c588e0308e84f400,0x2c002580c298e0638e4800f0,0x30c07010d43,0x160c302ba180784c000070,0x12964b2960e38e1,0x9472386188e03961c0f,0x551c3103000000,0x3a10380e80c18586200c0000,0x16965a8e196496a28e1941d30607062c1d3279e0e1,0x200d0c054f4038702c,0x50087142186000021c202c,0x5818608aa00e0001e1,0xe8e39238e48e9e59486516441838b2cb0e2cb0e1,0x74380420f074b80b4c3100180000,0x2d2c92cb54d315c70cb54c51c328f03b60e0c593cf03ae0e1,0x1c0081c0606182108aa00b0382c0e1,0x2070e09a0309683d5d0000,0x145160618800000001c00,0x71cf0e1a60c18b030f1c5962cb87495360f3c93,0x1818600008aa00b0381,0x550c310000000,0x40c320eb8e13080b003c00000,0x20070e0680c27a14d0002c,0x8e03810c0612d13d,0xa1000038a0b06106188000,0x2c0c3045500784000070,0x5202040e103a8b01840c310000082c20210,0x1c0e0002c01e40e0c3012055,0x7058b470ae380cf3c901300000,0x881d,0x91167a42c71c7,0x1eb8879625860026130e022001c,0xb1c0a28000,0x1c703807000288a0e04,0xc30700288a0e04,0x544f0c78740e1c898e1658b,0x1cf058028450b020700807,0x227a5a008e1a070a11d,0x5202014780e986000202c0c0,0xa0a0e1800400,0xa0028a000,0xaa586000081c38004000,0x38eaa1c0000b1000384000,0x819e8e180068214b4315,0x2a86180002c1000207000,0x40700,0x200400838,0x38e081c4f4740e25a61a580e152d,0x38e3c0014828580081c00080,0x200e5a386003a80e53d0d5,0xa0500c3005804000800e00,0x1602021e5a81c71d53,0xa001160a02186078013021c060,0x2800438280861816000,0x1016070e000142e109a7a15,0x26381c5800a1250700003c00,0x1404000e282852c30040000,0x80480001e80c1658e13031c7,0xe8e3aa8e508e3a8386514c07061d174b2c438f1,0x2000f404b4534070e000,0x280142821c040000,0x28001001401862000,0x2c186115400784000070,0xa169686154f4340381c380,0x1547000,0x1d5,0x40d0c23a9e80d4b5,0x8380000,0x7150700b,0x100cb406006a11d1c390d5,0x28a0a400e00002000,0x28a030c000800200e00,0x1000,0x41d0aa1547,0x2c705250700e00e00,0x450e3834706800,0x107810020b07,0x400019680c006a11d1c390d5,0xa050a400e00002000,0x50280c30002000800e00,0x3aa78e0b000]:Array Nat) 1255 Z4 #[] X9 I7 (d9 q5 62 Q5 11 Bh)
def Bi:=0xffffffffffffffff
def Jw:=0x5717ffff4616fcfc
def U8:=a7 Bi a8 [0,1,2,3,4,5]
set_option maxHeartbeats 0 in
theorem Hw:N 0 64 D0=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem Hh:N 64 47 D0=true:=by decide +kernel
theorem Fy:N 0 111 D0=true:=(@c6 0 64 47 D0 Hw Hh)
set_option maxHeartbeats 0 in
theorem Hx:N 0 64 v4=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem Hi:N 64 64 v4=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem Fz:N 128 44 v4=true:=by decide +kernel
theorem Ga:N 0 172 v4=true:=(@c6 0 64 108 v4 Hx (@c6 64 64 44 v4 Hi Fz))
set_option maxHeartbeats 0 in
theorem Hy:N 0 57 Ja=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem Hz:N 0 28 Jc=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem Je:f6 q5 z5 K5 N7 (a4 u9 [277532,1061385,537117,15391,801814]) (fun t s=>e4 1255 Z4 #[] (X9 0) t s.1 s.2.1) u9 11 I7 Q5=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem Ia:N 0 64 a1=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem Hj:N 64 64 a1=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem Gb:N 128 64 a1=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem Gc:N 192 64 a1=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem Gd:N 256 64 a1=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem Ge:N 320 64 a1=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem Gf:N 384 64 a1=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem Gg:N 448 64 a1=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem Gh:N 512 64 a1=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem Gi:N 576 64 a1=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem Gj:N 640 64 a1=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem Gk:N 704 64 a1=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem Gl:N 768 64 a1=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem Gm:N 832 64 a1=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem Gn:N 896 64 a1=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem Go:N 960 64 a1=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem Fe:N 1024 64 a1=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem Ff:N 1088 64 a1=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem Fg:N 1152 64 a1=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem Fh:N 1216 39 a1=true:=by decide +kernel
theorem Gp:N 0 1255 a1=true:=(@c6 0 640 615 a1 (@c6 0 320 320 a1 (@c6 0 128 192 a1 (@c6 0 64 64 a1 Ia Hj) (@c6 128 64 128 a1 Gb (@c6 192 64 64 a1 Gc Gd))) (@c6 320 128 192 a1 (@c6 320 64 64 a1 Ge Gf) (@c6 448 64 128 a1 Gg (@c6 512 64 64 a1 Gh Gi)))) (@c6 640 320 295 a1 (@c6 640 128 192 a1 (@c6 640 64 64 a1 Gj Gk) (@c6 768 64 128 a1 Gl (@c6 832 64 64 a1 Gm Gn))) (@c6 960 128 167 a1 (@c6 960 64 64 a1 Go Fe) (@c6 1088 64 103 a1 Ff (@c6 1152 64 39 a1 Fg Fh)))))
set_option maxHeartbeats 0 in
theorem i8:(((f7 o3 w7 64 L0 J0 t4 Q7 (a4 t4 [8723,270849]) Bp&&(f7 o4 w8 64 N9 K6 t5 Q8 (a4 t5 [15388,277526]) Ca&&f7 n3 v5 64 J1 H7 r9 P5 (a4 r9 [10261,272406,534544]) L4))&&(f7 n4 v6 64 J4 H8 s4 P6 (a4 s4 [15388,272400,539670]) M2&&(f7 n5 v7 64 J5 H9 s5 P7 (a4 s5 [15391,277532,539670]) M4&&f7 n6 v8 64 J8 I0 s6 P8 (a4 s6 [274973,799241,12824,534556]) M8)))&&((f7 n7 v9 64 J9 I1 s7 P9 (a4 s7 [15388,272400,792604,539670]) M9&&(f7 n8 w0 64 K0 I2 s8 Q0 (a4 s8 [277532,799241,537117,15391]) N1&&f7 n9 w3 64 K1 I3 s9 Q1 (a4 s9 [15391,277532,537117,801814]) N2))&&((f7 o0 w4 64 K2 I4 t0 Q2 (a4 t0 [537117,1061385,15391,277532,801814]) N3&&f7 o1 w5 64 K3 I5 t1 Q3 (a4 t1 [277532,537117,801814,15391]) N4)&&(f7 o2 w6 64 K4 I6 t2 Q4 (a4 t2 [15391,277532,796688,539670]) N6&&f7 q5 z5 64 K5 I7 u9 Q5 (a4 u9 [277532,1061385,537117,15391,801814]) N7))))=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem j4:(((f6 o3 w7 L0 Bp (a4 t4 [8723,270849]) (fun t s=>e4 1 Z8 #[] (Y3 0) t s.1 s.2.1) t4 3 J0 Q7&&(f6 o4 w8 N9 Ca (a4 t5 [15388,277526]) (fun t s=>e4 1 Ae #[] (Z5 0) t s.1 s.2.1) t5 3 K6 Q8&&f6 n3 v5 J1 L4 (a4 r9 [10261,272406,534544]) (fun t s=>e4 7 Y4 J2 (W9 0) t s.1 s.2.1) r9 6 H7 P5))&&(f6 n4 v6 J4 M2 (a4 s4 [15388,272400,539670]) (fun t s=>e4 1 Y5 #[] (X0 0) t s.1 s.2.1) s4 5 H8 P6&&(f6 n5 v7 J5 M4 (a4 s5 [15391,277532,539670]) (fun t s=>e4 2 Y6 J6 (X1 0) t s.1 s.2.1) s5 5 H9 P7&&f6 n6 v8 J8 M8 (a4 s6 [274973,799241,12824,534556]) (fun t s=>e4 2 Y7 #[] (X2 0) t s.1 s.2.1) s6 6 I0 P8)))&&((f6 n7 v9 J9 M9 (a4 s7 [15388,272400,792604,539670]) (fun t s=>e4 17 Y8 #[] (X3 0) t s.1 s.2.1) s7 7 I1 P9&&(f6 n8 w0 K0 N1 (a4 s8 [277532,799241,537117,15391]) (fun t s=>e4 111 Y9 #[] (X4 0) t s.1 s.2.1) s8 8 I2 Q0&&f6 n9 w3 K1 N2 (a4 s9 [15391,277532,537117,801814]) (fun t s=>e4 18 Z0 #[] (X5 0) t s.1 s.2.1) s9 8 I3 Q1))&&(f6 o0 w4 K2 N3 (a4 t0 [537117,1061385,15391,277532,801814]) (fun t s=>e4 172 Z1 #[] (X6 0) t s.1 s.2.1) t0 9 I4 Q2&&(f6 o1 w5 K3 N4 (a4 t1 [277532,537117,801814,15391]) (fun t s=>e4 57 Z2 #[] (X7 0) t s.1 s.2.1) t1 8 I5 Q3&&f6 o2 w6 K4 N6 (a4 t2 [15391,277532,796688,539670]) (fun t s=>e4 28 Z3 #[] (X8 0) t s.1 s.2.1) t2 8 I6 Q4))))=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem q7:(((N 0 1 Jk&&N 0 1 Jx)&&(N 0 7 Il&&N 0 1 In))&&((N 0 2 Iq&&N 0 2 Is)&&(N 0 17 Iu&&N 0 18 Ix)))=true:=by decide +kernel
theorem q4:M o3 t4 w7 4:=i9 (j9 (m:=o3) (g:=w7) (w:=64)) (i7) Y0 (c7 (m6 j4)) (c7 (m6 q7)) (c7 (m6 i8))
theorem z4:M O3 V4 Br 4:=k2 (w:=64) (f8 g0 [0,1,2,3,4,5]) q4
theorem N5:M O4 V5 Bt 4:=k2 (w:=64) (f8 g0 [1]) q4
theorem D5:M O6 V6 Bu 4:=k2 (w:=64) (f8 g0 [6,2,3,4,5]) q4
theorem z6:M O7 V7 Bv 4:=k2 (w:=64) (f8 g0 [2,3,4,5]) q4
theorem Bj:M O8 V8 Bx 4:=k2 (w:=64) (f8 g0 [5]) q4
theorem N8:M P0 V9 By 4:=k2 (w:=64) (f8 g0 [0,1,2,3,4,7,5]) q4
theorem Bk:M P1 W0 Bz 4:=k2 (w:=64) (f8 g0 [1,5]) q4
theorem q6:M o4 t5 w8 4:=i9 (j9 (m:=o4) (g:=w8) (w:=64)) (i7) Y0 (c7 (b3 (m6 j4))) (b3 (m6 q7)) (c7 (b3 (m6 i8)))
theorem O0:M P2 G8 Cc 5:=m9 (a4 G8 [271376,532993,9235]) z4
theorem Z9:M L1 U4 Aj 5:=k2 (w:=64) (f8 g0 [1]) O0
theorem Aa:M L2 F9 Al 5:=m9 (a4 F9 [10262,272400,527382]) z6
theorem Ab:M L3 G0 Am 5:=m9 (a4 G0 [8723,532993,270869]) N5
theorem C7:M n3 r9 v5 7:=i9 Ik (G (G (G (i7) z6) D5) z4) j7 (b3 (b3 (m6 j4))) (c7 (m7 q7)) (b3 (b3 (m6 i8)))
theorem Im:M L6 U5 Ao 5:=k2 (w:=64) (f8 g0 [5]) O0
theorem Ac:M L7 G1 Aq 5:=m9 (a4 G1 [274973,537097,12824]) Bk
theorem C8:M L9 G2 Ar 5:=m9 (a4 G2 [12824,274973,534556]) D5
theorem J3:M M1 G3 As 5:=m9 (a4 G3 [530460,15388,277526]) q6
theorem C9:M n4 s4 v6 6:=i9 (j9 (m:=n4) (g:=v6) (w:=64)) (G (G (i7) q6) z6) j7 (c7 (m7 j4)) (b3 (m7 q7)) (c7 (m7 i8))
theorem Io:M M3 U6 Au 5:=k2 (w:=64) (f8 g0 [5]) Ab
theorem z2:M n5 s5 v7 6:=i9 Ip (G (i7) q6) j7 (c7 (b3 (m7 j4))) (c7 (m8 q7)) (c7 (b3 (m7 i8)))
theorem J7:M M6 U7 Aw 5:=k2 (w:=64) (f8 g0 [6,8,2,9]) C8
theorem Ir:M M7 G4 Ax 8:=m9 (a4 G4 [272406,795137,534544,10261]) C7
theorem It:M n6 s6 v8 7:=i9 (j9 (m:=n6) (g:=v8) (w:=64)) (G (G (G (i7) C8) Ac) Z9) j7 (b3 (b3 (m7 j4))) (b3 (m8 q7)) (b3 (b3 (m7 i8)))
theorem Iv:M n7 s7 v9 8:=i9 (j9 (m:=n7) (g:=v9) (w:=64)) (G (G (G (G (i7) q6) J3) Aa) C9) j7 (c7 (m8 j4)) (c7 (k9 q7)) (c7 (m8 i8))
theorem Ad:M N0 G5 Bb 7:=m9 (a4 G5 [794143,15391,277532,539670]) z2
theorem Iw:M n8 s8 w0 9:=i9 (j9 (m:=n8) (g:=w0) (w:=64)) (G (G (G (G (G (G (G (i7) Bk) N8) Bj) J7) Io) Ac) Im) j7 (c7 (b3 (m8 j4))) Fy (c7 (b3 (m8 i8)))
theorem Iy:M n9 s9 w3 9:=i9 (j9 (m:=n9) (g:=w3) (w:=64)) (G (G (G (G (G (G (G (i7) N8) z4) J7) C8) z2) C9) C7) j7 (b3 (b3 (m8 j4))) (b3 (k9 q7)) (b3 (b3 (m8 i8)))
theorem Iz:M o0 t0 w4 10:=i9 (j9 (m:=o0) (g:=w4) (w:=64)) (G (G (G (G (G (i7) q6) N5) J3) z2) Ad) j7 (c7 (k9 j4)) Ga (m6 (k9 i8))
theorem Jb:M o1 t1 w5 9:=i9 (j9 (m:=o1) (g:=w5) (w:=64)) (G (G (G (G (G (i7) q6) N8) z6) J7) C9) j7 (c7 (b3 (k9 j4))) Hy (m7 (k9 i8))
theorem Jd:M o2 t2 w6 9:=i9 (j9 (m:=o2) (g:=w6) (w:=64)) (G (G (G (G (G (G (i7) q6) z6) D5) z4) z2) C7) j7 (b3 (b3 (k9 j4))) Hz (m8 (k9 i8))
theorem Jf:M q5 u9 z5 12:=i9 (j9 (m:=q5) (g:=z5) (w:=64)) (G (G (G (G (G (G (G (G (G (G (G (G (G (G (G (G (G (G (G (G (G (G (G (G (i7) q6) Bj) D5) N5) z4) q4) J3) C8) Ab) Aa) Z9) O0) z2) C9) Ad) It) C7) Iv) Ir) Iy) Iw) Jd) Jb) Iz) j7 Je Gp (k9 (k9 i8))
theorem Jg:M Bi U8 Jw 13:=m9 (a4 U8 [291387,1072703,553533,31807,818230,1341468]) Jf
theorem b9:∀ t:ℕ,PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x:Fin 6->Bool=>(6275766077621730556:ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t->13<=t:=by
 intro t h
 let raw:List (BitVec 64):=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]
 let goal:BitVec 64:=0x5717ffff4616fcfc
 have root:M (B 64) (raw.map BitVec.toNat) goal.toNat 13 :=
  Gs (by decide +kernel) (by decide +kernel) (by decide +kernel) Jg
 exact If (n:=6) raw goal 13 _ (by decide +kernel) (by decide +kernel) root t h
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def Bl:Circuit:=⟨[⟨.and,[3,4]⟩,⟨.and,[0,4]⟩,⟨.and,[1,4]⟩,⟨.and,[2,7]⟩,⟨.not,[6]⟩,⟨.and,[2,10]⟩,⟨.or,[1,5]⟩,⟨.or,[8,9]⟩,⟨.or,[7,11]⟩,⟨.or,[12,14]⟩,⟨.and,[13,14]⟩,⟨.not,[16]⟩,⟨.and,[15,17]⟩],18⟩
end PEqualNP.Outside.V_meta_127062__k13_aux
open PEqualNP.Outside.V_meta_127062__k13_aux in
theorem PEqualNP.Outside.V_meta_127062__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6275766077621730556 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6275766077621730556 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t := by
  exact ⟨⟨Bl, by simp [Bl, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩, b9⟩
